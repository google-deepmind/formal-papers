module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Topology.Instances.AddCircle
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Monoid

/-!
# Non-Lacunary Semigroups and Furstenberg's Diophantine Theorem

This module develops multiplicative independence of positive integers, non-lacunary subsemigroups
of `ℕ+`, Furstenberg's multiplicative gap and consecutive-ratio theorem, and Furstenberg's
Diophantine theorem on closed multiplicatively invariant subsets of the unit additive circle
`UnitAddCircle = ℝ ⧸ ℤ`, proved elementarily via Boshernitzan's (1994) argument under standard
Lean axioms.

## Main declarations

- `Nat.IsMultiplicativelyIndependent`: multiplicative independence $p^m = q^n \Rightarrow m = n = 0$
  on `ℕ`, with `Nat.isMultiplicativelyIndependent_iff_irrational_log_div_log`,
  `Nat.IsMultiplicativelyIndependent.pow_left_right`, and concrete witnesses
  (`Nat.isMultiplicativelyIndependent_two_three`, `Nat.not_isMultiplicativelyIndependent_one_left`,
  `Nat.not_isMultiplicativelyIndependent_pow_self`).
- `Subsemigroup.IsNonLacunary`: non-lacunary subsemigroups $\Sigma \le \mathbb{N}_+$ containing a
  multiplicatively independent pair, characterized via
  `Subsemigroup.isNonLacunary_iff_not_subset_powers`, together with the constructors
  `Subsemigroup.mulGenPNat`, `Subsemigroup.powSemigroup`, `Subsemigroup.congrOneSemigroup`, and
  `Subsemigroup.gtSemigroup`.
- `Subsemigroup.IsNonLacunary.exists_mem_Ioo_mul` and
  `Subsemigroup.isNonLacunary_iff_tendsto_nth_ratio`: Furstenberg's multiplicative gap lemma and
  consecutive-ratio limit characterization.
- `UnitAddCircle.eq_univ_of_isClosed_mul_invariant_of_zero_mem_closure`,
  `UnitAddCircle.sub_eq_univ_of_isClosed_infinite_mul_invariant`,
  `UnitAddCircle.eq_univ_or_finite_of_isClosed_mul_invariant`,
  `UnitAddCircle.dense_mul_of_isNonLacunary_of_irrational`, and
  `UnitAddCircle.exists_rat_coprime_mem_of_isClosed_mul_invariant`: Furstenberg's Diophantine
  theorem (closed $\Sigma$-invariant subsets of `UnitAddCircle` are either `Set.univ` or finite
  subsets of rational points, irrational orbits are dense, and every nonempty closed
  $\Sigma$-invariant subset contains a rational point whose denominator is coprime to all of
  $\Sigma$).

## References

* Nikos Frantzikinakis, Bernard Host, Bryna Kra, *Bohr recurrence and density of non-lacunary
  semigroups of $\mathbb{N}$*, arXiv:2406.01353 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

/-! ### Multiplicative independence of natural numbers -/

namespace Nat

/-- Two natural numbers `p, q : ℕ` are *multiplicatively independent* if `1 ≤ p`, `1 ≤ q`, and
`p ^ m = q ^ n` for `m, n : ℕ` implies `m = 0 ∧ n = 0` (which in particular forces `2 ≤ p` and
`2 ≤ q`). -/
def IsMultiplicativelyIndependent (p q : ℕ) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ ∀ m n : ℕ, p ^ m = q ^ n → m = 0 ∧ n = 0

/-- Definitional equality for `Nat.IsMultiplicativelyIndependent`. -/
lemma isMultiplicativelyIndependent_def (p q : ℕ) :
    IsMultiplicativelyIndependent p q =
      (1 ≤ p ∧ 1 ≤ q ∧ ∀ m n : ℕ, p ^ m = q ^ n → m = 0 ∧ n = 0) := rfl

/-- Characterization of `Nat.IsMultiplicativelyIndependent p q`. -/
lemma isMultiplicativelyIndependent_iff {p q : ℕ} :
    IsMultiplicativelyIndependent p q ↔
      1 ≤ p ∧ 1 ≤ q ∧ ∀ m n : ℕ, p ^ m = q ^ n → m = 0 ∧ n = 0 := Iff.rfl

/-- Multiplicative independence is symmetric. -/
theorem IsMultiplicativelyIndependent.symm {p q : ℕ}
    (h : IsMultiplicativelyIndependent p q) : IsMultiplicativelyIndependent q p :=
  ⟨h.2.1, h.1, fun m n hmn ↦ (h.2.2 n m hmn.symm).symm⟩

/-- Every left entry of a multiplicatively independent pair satisfies `2 ≤ p`. -/
theorem IsMultiplicativelyIndependent.two_le_left {p q : ℕ}
    (h : IsMultiplicativelyIndependent p q) : 2 ≤ p := by
  by_contra hlt
  have hp1 : p = 1 := by have := h.1; omega
  have h10 := h.2.2 1 0 (by simp [hp1])
  omega

/-- Every right entry of a multiplicatively independent pair satisfies `2 ≤ q`. -/
theorem IsMultiplicativelyIndependent.two_le_right {p q : ℕ}
    (h : IsMultiplicativelyIndependent p q) : 2 ≤ q :=
  h.symm.two_le_left

/-- `p` and `q` are multiplicatively independent iff `2 ≤ p`, `2 ≤ q`, and `p ^ m ≠ q ^ n` for all
positive exponents `m ≥ 1`, `n ≥ 1`. -/
theorem isMultiplicativelyIndependent_iff_two_le_and_pow_ne {p q : ℕ} :
    IsMultiplicativelyIndependent p q ↔
      2 ≤ p ∧ 2 ≤ q ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → p ^ m ≠ q ^ n := by
  refine ⟨fun h ↦ ⟨h.two_le_left, h.two_le_right, fun m n hm _ hpow ↦ ?_⟩, ?_⟩
  · have := (h.2.2 m n hpow).1; omega
  · rintro ⟨hp, hq, hne⟩
    refine ⟨by omega, by omega, fun m n hpow ↦ ?_⟩
    by_cases hm : m = 0
    · subst hm
      refine ⟨rfl, ?_⟩
      by_contra hn
      have hgt : 1 < q ^ n := one_lt_pow₀ (by omega : 1 < q) hn
      simp at hpow; omega
    · by_cases hn : n = 0
      · subst hn
        have hgt : 1 < p ^ m := one_lt_pow₀ (by omega : 1 < p) hm
        simp at hpow; omega
      · exact (hne m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hpow).elim

/-- Two natural numbers `p, q` are multiplicatively independent iff `2 ≤ p`, `2 ≤ q`, and
`Real.log p / Real.log q` is irrational. -/
theorem isMultiplicativelyIndependent_iff_irrational_log_div_log {p q : ℕ} :
    IsMultiplicativelyIndependent p q ↔
      2 ≤ p ∧ 2 ≤ q ∧ Irrational (Real.log p / Real.log q) := by
  rw [isMultiplicativelyIndependent_iff_two_le_and_pow_ne]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ ?_
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [irrational_iff_ne_rational]
  constructor
  · intro hne a b hb hrat
    have hmul : (b : ℝ) * Real.log (p : ℝ) = (a : ℝ) * Real.log (q : ℝ) := by
      have hdiv := congrArg (fun x : ℝ ↦ (b : ℝ) * x * Real.log (q : ℝ)) hrat
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      field_simp [hbR, hlogq.ne'] at hdiv
      linarith
    have ha : a ≠ 0 := by
      intro ha0; subst ha0
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have : (b : ℝ) * Real.log (p : ℝ) = 0 := by simpa using hmul
      exact (mul_ne_zero hbR hlogp.ne') this
    have habs : ((b.natAbs : ℝ) * Real.log (p : ℝ)) = (a.natAbs : ℝ) * Real.log (q : ℝ) := by
      have h1 := congrArg abs hmul
      simp only [abs_mul, abs_of_pos hlogp, abs_of_pos hlogq] at h1
      simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using h1
    have hpowR : ((p ^ b.natAbs : ℕ) : ℝ) = ((q ^ a.natAbs : ℕ) : ℝ) := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (p ^ b.natAbs : ℕ)))
        (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (q ^ a.natAbs : ℕ)))
      simpa [Real.log_pow] using habs
    have hpow : p ^ b.natAbs = q ^ a.natAbs := Nat.cast_injective hpowR
    exact hne b.natAbs a.natAbs (Int.natAbs_pos.mpr hb) (Int.natAbs_pos.mpr ha) hpow
  · intro hirr m n hm hn hpow
    have hlog := congrArg (fun k : ℕ ↦ Real.log (k : ℝ)) hpow
    simp only [Nat.cast_pow, Real.log_pow] at hlog
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : Real.log (p : ℝ) / Real.log (q : ℝ) = ((n : ℤ) : ℝ) / ((m : ℤ) : ℝ) := by
      push_cast; field_simp [hlogq.ne', hmR]; linarith
    exact hirr (n : ℤ) (m : ℤ) (Int.ofNat_ne_zero.mpr (by omega)) hrat

/-- Positive powers of multiplicatively independent numbers remain multiplicatively independent. -/
theorem IsMultiplicativelyIndependent.pow_left_right {p q a b : ℕ}
    (h : IsMultiplicativelyIndependent p q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsMultiplicativelyIndependent (p ^ a) (q ^ b) := by
  refine ⟨Nat.one_le_pow a p h.1, Nat.one_le_pow b q h.2.1, fun m n hpow ↦ ?_⟩
  rw [← pow_mul, ← pow_mul] at hpow
  obtain ⟨ham, hbn⟩ := h.2.2 (a * m) (b * n) hpow
  exact ⟨(mul_eq_zero.mp ham).resolve_left (by omega),
    (mul_eq_zero.mp hbn).resolve_left (by omega)⟩

/-- Positive non-vacuity witness: `2` and `3` are multiplicatively independent. -/
theorem isMultiplicativelyIndependent_two_three : IsMultiplicativelyIndependent 2 3 := by
  rw [isMultiplicativelyIndependent_iff_two_le_and_pow_ne]
  refine ⟨by omega, by omega, fun m n hm _ hpow ↦ ?_⟩
  have h2dvd : 2 ∣ 3 ^ n := hpow ▸ dvd_pow_self 2 (by omega)
  have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  omega

/-- Negative witness: `1` is not multiplicatively independent from any `q : ℕ`. -/
theorem not_isMultiplicativelyIndependent_one_left (q : ℕ) :
    ¬ IsMultiplicativelyIndependent 1 q :=
  fun h ↦ by have := h.two_le_left; omega

/-- Negative witness: `p` and `p ^ k` are not multiplicatively independent for `k ≥ 1`. -/
theorem not_isMultiplicativelyIndependent_pow_self (p k : ℕ) (_hk : 1 ≤ k) :
    ¬ IsMultiplicativelyIndependent p (p ^ k) := fun h ↦ by
  have h1 := (h.2.2 k 1 (by simp)).2
  omega

end Nat

/-! ### Non-lacunary subsemigroups of `ℕ+` -/

namespace Subsemigroup

/-- A subsemigroup `S : Subsemigroup ℕ+` is *non-lacunary* if it contains two multiplicatively
independent elements `p, q ∈ S`. -/
def IsNonLacunary (S : Subsemigroup ℕ+) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ)

/-- Definitional equality for `Subsemigroup.IsNonLacunary`. -/
lemma isNonLacunary_def (S : Subsemigroup ℕ+) :
    S.IsNonLacunary = (∃ p ∈ S, ∃ q ∈ S, Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ)) := rfl

/-- Characterization of `Subsemigroup.IsNonLacunary S`. -/
lemma isNonLacunary_iff {S : Subsemigroup ℕ+} :
    S.IsNonLacunary ↔ ∃ p ∈ S, ∃ q ∈ S, Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ) :=
  Iff.rfl

/-- Non-lacunarity is upward-closed under inclusion of subsemigroups. -/
theorem IsNonLacunary.mono {S₁ S₂ : Subsemigroup ℕ+} (h : S₁.IsNonLacunary) (hle : S₁ ≤ S₂) :
    S₂.IsNonLacunary :=
  let ⟨p, hp, q, hq, hpq⟩ := h; ⟨p, hle hp, q, hle hq, hpq⟩

private lemma pnat_pow_mem_of_pos (S : Subsemigroup ℕ+) {s : ℕ+} (hs : s ∈ S) {k : ℕ}
    (hk : 1 ≤ k) : s ^ k ∈ S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simpa using hs
  | succ m ih => rw [pow_succ]; exact S.mul_mem (ih (Nat.succ_pos m)) hs

/-- Every non-lacunary subsemigroup of `ℕ+` is infinite. -/
theorem IsNonLacunary.infinite {S : Subsemigroup ℕ+} (h : S.IsNonLacunary) :
    (S : Set ℕ+).Infinite := by
  obtain ⟨p, hp, _, _, hpq⟩ := h
  have hp2 : 2 ≤ (p : ℕ) := hpq.two_le_left
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ p ^ (n + 1)) ?_ fun n ↦
    pnat_pow_mem_of_pos S hp (Nat.succ_pos n)
  intro m n hmn
  have hcast : (p : ℕ) ^ (m + 1) = (p : ℕ) ^ (n + 1) := by exact_mod_cast hmn
  have heq := Nat.pow_right_injective hp2 hcast
  omega

/-- Positive witness: the top subsemigroup `⊤ : Subsemigroup ℕ+` is non-lacunary. -/
theorem isNonLacunary_top : (⊤ : Subsemigroup ℕ+).IsNonLacunary :=
  ⟨⟨2, by omega⟩, trivial, ⟨3, by omega⟩, trivial, Nat.isMultiplicativelyIndependent_two_three⟩

/-- A subsemigroup `S : Subsemigroup ℕ+` is non-lacunary if and only if it is not contained in the
powers `{a ^ k | k : ℕ}` of any single element `a : ℕ+`. -/
theorem isNonLacunary_iff_not_subset_powers (S : Subsemigroup ℕ+) :
    S.IsNonLacunary ↔ ¬ ∃ a : ℕ+, ∀ s ∈ S, ∃ k : ℕ, s = a ^ k := by
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩ ⟨a, ha⟩
    obtain ⟨m, hpm⟩ := ha p hp
    obtain ⟨n, hqn⟩ := ha q hq
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hp2 := hpq.two_le_left
      subst hm0; simp only [pow_zero] at hpm; rw [hpm] at hp2; simp at hp2
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hq2 := hpq.two_le_right
      subst hn0; simp only [pow_zero] at hqn; rw [hqn] at hq2; simp at hq2
    have hpow : (p : ℕ) ^ n = (q : ℕ) ^ m := by
      have : p ^ n = q ^ m := by rw [hpm, hqn, ← pow_mul, ← pow_mul, mul_comm]
      exact_mod_cast this
    have := (hpq.2.2 n m hpow).1; omega
  · intro hnot
    by_contra hnl
    apply hnot
    by_cases hall1 : ∀ s ∈ S, s = 1
    · exact ⟨1, fun s hs ↦ ⟨0, by rw [hall1 s hs, pow_zero]⟩⟩
    · push Not at hall1
      obtain ⟨s₀, hs₀_mem, hs₀_ne1⟩ := hall1
      have hs₀_pos : 0 < (s₀ : ℕ) := s₀.pos
      have hs₀_ge2 : 2 ≤ (s₀ : ℕ) := by
        have : (s₀ : ℕ) ≠ 1 := fun h1 ↦ hs₀_ne1 (Subtype.ext h1)
        omega
      let Pfac : Finset ℕ := (s₀ : ℕ).primeFactors
      have hS_ne : Pfac.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      let e₀ : ℕ := Pfac.gcd (s₀ : ℕ).factorization
      have he₀_pos : 0 < e₀ := by
        obtain ⟨p₀, hp₀⟩ := hS_ne
        have hfp : (s₀ : ℕ).factorization p₀ ≠ 0 :=
          Finsupp.mem_support_iff.mp hp₀
        exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨p₀, hp₀, hfp⟩)
      let rNat : ℕ := ∏ p ∈ Pfac, p ^ ((s₀ : ℕ).factorization p / e₀)
      have hrNat_pos : 0 < rNat := Finset.prod_pos fun p hp ↦
        Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
      let r : ℕ+ := ⟨rNat, hrNat_pos⟩
      have hs₀_eq : (s₀ : ℕ) = rNat ^ e₀ := by
        calc (s₀ : ℕ) = (s₀ : ℕ).factorization.prod (· ^ ·) :=
              (Nat.prod_factorization_pow_eq_self hs₀_pos.ne').symm
          _ = ∏ p ∈ Pfac, p ^ (s₀ : ℕ).factorization p := rfl
          _ = ∏ p ∈ Pfac, (p ^ ((s₀ : ℕ).factorization p / e₀)) ^ e₀ := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              rw [← pow_mul, Nat.div_mul_cancel (Finset.gcd_dvd hp)]
          _ = rNat ^ e₀ :=
              Finset.prod_pow Pfac e₀ (fun p ↦ p ^ ((s₀ : ℕ).factorization p / e₀))
      have hgcd_r : Pfac.gcd (fun p ↦ (s₀ : ℕ).factorization p / e₀) = 1 := by
        obtain ⟨p₀, hp₀⟩ := hS_ne
        have hfp : (s₀ : ℕ).factorization p₀ ≠ 0 :=
          Finsupp.mem_support_iff.mp hp₀
        exact Finset.gcd_div_eq_one hp₀ hfp
      have hfac_r : ∀ p : ℕ, rNat.factorization p = (s₀ : ℕ).factorization p / e₀ := by
        intro p
        have hmul : e₀ * rNat.factorization p = (s₀ : ℕ).factorization p := by
          have := congrArg (fun n : ℕ ↦ n.factorization p) hs₀_eq
          simpa [Nat.factorization_pow] using this.symm
        exact Nat.eq_div_of_mul_eq_right he₀_pos.ne' hmul
      refine ⟨r, fun s hs ↦ ?_⟩
      by_cases hs1 : s = 1
      · exact ⟨0, by rw [hs1, pow_zero]⟩
      · have hs_ge2 : 2 ≤ (s : ℕ) := by
          have : (s : ℕ) ≠ 1 := fun h1 ↦ hs1 (Subtype.ext h1)
          have := s.pos; omega
        have hnotind : ¬ Nat.IsMultiplicativelyIndependent (s : ℕ) (s₀ : ℕ) :=
          fun hind ↦ hnl ⟨s, hs, s₀, hs₀_mem, hind⟩
        rw [Nat.isMultiplicativelyIndependent_iff_two_le_and_pow_ne] at hnotind
        push Not at hnotind
        obtain ⟨a, b, ha1, hb1, hpow⟩ := hnotind hs_ge2 hs₀_ge2
        have ha_dvd : a ∣ b * e₀ := by
          have h1 : ∀ p ∈ Pfac, a ∣ b * e₀ * ((s₀ : ℕ).factorization p / e₀) := by
            intro p hp
            have hfp : a * (s : ℕ).factorization p = b * (s₀ : ℕ).factorization p := by
              have := congrArg (fun n : ℕ ↦ n.factorization p) hpow
              simpa [Nat.factorization_pow] using this
            have hmul : b * (s₀ : ℕ).factorization p =
                b * e₀ * ((s₀ : ℕ).factorization p / e₀) := by
              rw [mul_assoc, Nat.mul_div_cancel' (Finset.gcd_dvd hp)]
            exact ⟨(s : ℕ).factorization p, by linarith⟩
          have hdvd_gcd : a ∣ Pfac.gcd (fun p ↦ b * e₀ * ((s₀ : ℕ).factorization p / e₀)) :=
            Finset.dvd_gcd h1
          rw [Finset.gcd_mul_left, hgcd_r, mul_one, normalize_eq] at hdvd_gcd
          exact hdvd_gcd
        obtain ⟨k, hk⟩ := ha_dvd
        refine ⟨k, Subtype.ext ?_⟩
        have hpow_eq : (s : ℕ) ^ a = (rNat ^ k) ^ a := by
          calc (s : ℕ) ^ a = (s₀ : ℕ) ^ b := hpow
            _ = (rNat ^ e₀) ^ b := by rw [hs₀_eq]
            _ = rNat ^ (b * e₀) := by rw [← pow_mul, mul_comm]
            _ = rNat ^ (a * k) := by rw [hk]
            _ = (rNat ^ k) ^ a := by rw [← pow_mul, mul_comm]
        exact Nat.pow_left_injective (by omega : a ≠ 0) hpow_eq

/-- The subsemigroup of `ℕ+` consisting of all products `p ^ m * q ^ n` with `m, n : ℕ+`. -/
def mulGenPNat (p q : ℕ+) : Subsemigroup ℕ+ where
  carrier := {s : ℕ+ | ∃ m n : ℕ+, s = p ^ (m : ℕ) * q ^ (n : ℕ)}
  mul_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
    simp only [PNat.add_coe, pow_add]
    ring

/-- Membership characterization of `Subsemigroup.mulGenPNat p q`. -/
@[simp, grind =] lemma mem_mulGenPNat_iff {p q s : ℕ+} :
    s ∈ mulGenPNat p q ↔ ∃ m n : ℕ+, s = p ^ (m : ℕ) * q ^ (n : ℕ) := Iff.rfl

/-- If `p, q : ℕ+` are multiplicatively independent, then `mulGenPNat p q` is non-lacunary. -/
theorem isNonLacunary_mulGenPNat {p q : ℕ+}
    (hpq : Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ)) :
    (mulGenPNat p q).IsNonLacunary := by
  refine ⟨p ^ 2 * q, ⟨2, 1, by simp⟩, p * q ^ 2, ⟨1, 2, by simp⟩, ?_⟩
  refine ⟨Nat.one_le_iff_ne_zero.mpr (PNat.ne_zero _),
    Nat.one_le_iff_ne_zero.mpr (PNat.ne_zero _), fun m n hpow ↦ ?_⟩
  simp only [PNat.mul_coe, PNat.pow_coe] at hpow
  have h1 : (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m = (p : ℕ) ^ n * (q : ℕ) ^ (2 * n) := by
    simpa [mul_pow, ← pow_mul, mul_comm] using hpow
  have hp0 : (p : ℕ) ≠ 0 := p.ne_zero
  have hq0 : (q : ℕ) ≠ 0 := q.ne_zero
  rcases le_or_gt n (2 * m) with hle | hlt
  · have hqle : m ≤ 2 * n := by
      by_contra hgt
      have hgt' : 2 * n < m := by omega
      have hpl : (p : ℕ) ^ n ≤ (p : ℕ) ^ (2 * m) := Nat.pow_le_pow_right p.pos hle
      have hql : (q : ℕ) ^ (2 * n) < (q : ℕ) ^ m :=
        Nat.pow_lt_pow_right (by have := hpq.two_le_right; omega) hgt'
      have : (p : ℕ) ^ n * (q : ℕ) ^ (2 * n) < (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m :=
        calc (p : ℕ) ^ n * (q : ℕ) ^ (2 * n)
            < (p : ℕ) ^ n * (q : ℕ) ^ m := Nat.mul_lt_mul_of_pos_left hql (Nat.pow_pos p.pos)
          _ ≤ (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m := Nat.mul_le_mul_right _ hpl
      omega
    have hmul : (p : ℕ) ^ n * (q : ℕ) ^ m * (p : ℕ) ^ (2 * m - n) =
        (p : ℕ) ^ n * (q : ℕ) ^ m * (q : ℕ) ^ (2 * n - m) := by
      calc (p : ℕ) ^ n * (q : ℕ) ^ m * (p : ℕ) ^ (2 * m - n)
          = (p : ℕ) ^ (n + (2 * m - n)) * (q : ℕ) ^ m := by rw [pow_add]; ring
        _ = (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m := by rw [Nat.add_sub_of_le hle]
        _ = (p : ℕ) ^ n * (q : ℕ) ^ (2 * n) := h1
        _ = (p : ℕ) ^ n * (q : ℕ) ^ (m + (2 * n - m)) := by rw [Nat.add_sub_of_le hqle]
        _ = (p : ℕ) ^ n * (q : ℕ) ^ m * (q : ℕ) ^ (2 * n - m) := by rw [pow_add]; ring
    have hcancel : (p : ℕ) ^ (2 * m - n) = (q : ℕ) ^ (2 * n - m) :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hp0) (pow_ne_zero m hq0)) hmul
    obtain ⟨hpm, hqn⟩ := hpq.2.2 _ _ hcancel
    omega
  · have hqlt : 2 * n < m := by
      by_contra hle'
      have hpl : (p : ℕ) ^ (2 * m) < (p : ℕ) ^ n :=
        Nat.pow_lt_pow_right (by have := hpq.two_le_left; omega) hlt
      have hql : (q : ℕ) ^ m ≤ (q : ℕ) ^ (2 * n) := Nat.pow_le_pow_right q.pos (by omega)
      have : (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m < (p : ℕ) ^ n * (q : ℕ) ^ (2 * n) :=
        calc (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m
            < (p : ℕ) ^ n * (q : ℕ) ^ m := Nat.mul_lt_mul_of_pos_right hpl (Nat.pow_pos q.pos)
          _ ≤ (p : ℕ) ^ n * (q : ℕ) ^ (2 * n) := Nat.mul_le_mul_left _ hql
      omega
    have hmul : (p : ℕ) ^ (2 * m) * (q : ℕ) ^ (2 * n) * (q : ℕ) ^ (m - 2 * n) =
        (p : ℕ) ^ (2 * m) * (q : ℕ) ^ (2 * n) * (p : ℕ) ^ (n - 2 * m) := by
      calc (p : ℕ) ^ (2 * m) * (q : ℕ) ^ (2 * n) * (q : ℕ) ^ (m - 2 * n)
          = (p : ℕ) ^ (2 * m) * (q : ℕ) ^ (2 * n + (m - 2 * n)) := by rw [pow_add]; ring
        _ = (p : ℕ) ^ (2 * m) * (q : ℕ) ^ m := by rw [Nat.add_sub_of_le hqlt.le]
        _ = (p : ℕ) ^ n * (q : ℕ) ^ (2 * n) := h1
        _ = (p : ℕ) ^ (2 * m + (n - 2 * m)) * (q : ℕ) ^ (2 * n) := by rw [Nat.add_sub_of_le hlt.le]
        _ = (p : ℕ) ^ (2 * m) * (q : ℕ) ^ (2 * n) * (p : ℕ) ^ (n - 2 * m) := by rw [pow_add]; ring
    have hcancel : (q : ℕ) ^ (m - 2 * n) = (p : ℕ) ^ (n - 2 * m) :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)) hmul
    obtain ⟨hpm, hqn⟩ := hpq.2.2 _ _ hcancel.symm
    omega

/-- The subsemigroup of `ℓ`-th powers of elements of `S`. -/
def powSemigroup (S : Subsemigroup ℕ+) (ℓ : ℕ+) : Subsemigroup ℕ+ where
  carrier := {s : ℕ+ | ∃ t ∈ S, s = t ^ (ℓ : ℕ)}
  mul_mem' := by
    rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    exact ⟨t₁ * t₂, S.mul_mem ht₁ ht₂, (mul_pow t₁ t₂ (ℓ : ℕ)).symm⟩

/-- Membership characterization of `Subsemigroup.powSemigroup S ℓ`. -/
@[simp, grind =] lemma mem_powSemigroup_iff {S : Subsemigroup ℕ+} {ℓ s : ℕ+} :
    s ∈ S.powSemigroup ℓ ↔ ∃ t ∈ S, s = t ^ (ℓ : ℕ) := Iff.rfl

/-- Passing to `ℓ`-th powers preserves non-lacunarity. -/
theorem IsNonLacunary.powSemigroup {S : Subsemigroup ℕ+} (h : S.IsNonLacunary) (ℓ : ℕ+) :
    (S.powSemigroup ℓ).IsNonLacunary := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  exact ⟨p ^ (ℓ : ℕ), ⟨p, hp, rfl⟩, q ^ (ℓ : ℕ), ⟨q, hq, rfl⟩, by
    simpa [PNat.pow_coe] using hpq.pow_left_right ℓ.pos ℓ.pos⟩

/-- The subsemigroup of elements of `S` congruent to `1` modulo `m`. -/
def congrOneSemigroup (S : Subsemigroup ℕ+) (m : ℕ+) : Subsemigroup ℕ+ where
  carrier := {s ∈ S | (s : ℕ) ≡ 1 [MOD (m : ℕ)]}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨S.mul_mem ha hb, by simpa only [PNat.mul_coe, mul_one] using ha1.mul hb1⟩

/-- Membership characterization of `Subsemigroup.congrOneSemigroup S m`. -/
@[simp, grind =] lemma mem_congrOneSemigroup_iff {S : Subsemigroup ℕ+} {m s : ℕ+} :
    s ∈ S.congrOneSemigroup m ↔ s ∈ S ∧ (s : ℕ) ≡ 1 [MOD (m : ℕ)] := Iff.rfl

/-- If `S` contains multiplicatively independent elements coprime to `m`, then
`S.congrOneSemigroup m` is non-lacunary (via Euler's totient theorem). -/
theorem IsNonLacunary.congrOneSemigroup {S : Subsemigroup ℕ+} {m : ℕ+}
    (h : ∃ p ∈ S, ∃ q ∈ S,
      Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ) ∧
        Nat.Coprime (p : ℕ) (m : ℕ) ∧ Nat.Coprime (q : ℕ) (m : ℕ)) :
    (S.congrOneSemigroup m).IsNonLacunary := by
  obtain ⟨p, hp, q, hq, hpq, hpm, hqm⟩ := h
  have hφ : 1 ≤ Nat.totient (m : ℕ) := Nat.totient_pos.mpr m.pos
  refine ⟨p ^ Nat.totient (m : ℕ),
    ⟨pnat_pow_mem_of_pos S hp hφ, by simpa [PNat.pow_coe] using Nat.ModEq.pow_totient hpm⟩,
    q ^ Nat.totient (m : ℕ),
    ⟨pnat_pow_mem_of_pos S hq hφ, by simpa [PNat.pow_coe] using Nat.ModEq.pow_totient hqm⟩, ?_⟩
  simpa [PNat.pow_coe] using hpq.pow_left_right hφ hφ

/-- If `S` is non-lacunary and every element of `S` is coprime to `m`, then
`S.congrOneSemigroup m` is non-lacunary. -/
theorem IsNonLacunary.congrOneSemigroup_of_coprime {S : Subsemigroup ℕ+} (h : S.IsNonLacunary)
    {m : ℕ+} (hcop : ∀ s ∈ S, Nat.Coprime (s : ℕ) (m : ℕ)) :
    (S.congrOneSemigroup m).IsNonLacunary := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  exact IsNonLacunary.congrOneSemigroup ⟨p, hp, q, hq, hpq, hcop p hp, hcop q hq⟩

/-- If every element of `S` is coprime to `m` and `c` is coprime to every element of
`S.congrOneSemigroup m`, then `c` is coprime to every element of `S`. -/
theorem coprime_of_coprime_congrOneSemigroup {S : Subsemigroup ℕ+} {m : ℕ+} {c : ℕ}
    (hcopm : ∀ s ∈ S, Nat.Coprime (s : ℕ) (m : ℕ))
    (hcopc : ∀ t ∈ S.congrOneSemigroup m, Nat.Coprime c (t : ℕ)) :
    ∀ s ∈ S, Nat.Coprime c (s : ℕ) := by
  intro s hs
  have hφ : 0 < Nat.totient (m : ℕ) := Nat.totient_pos.mpr m.pos
  have hmem : s ^ Nat.totient (m : ℕ) ∈ S.congrOneSemigroup m :=
    ⟨pnat_pow_mem_of_pos S hs hφ,
      by simpa [PNat.pow_coe] using Nat.ModEq.pow_totient (hcopm s hs)⟩
  have hpow := hcopc (s ^ Nat.totient (m : ℕ)) hmem
  rw [PNat.pow_coe, Nat.coprime_pow_right_iff hφ] at hpow
  exact hpow

/-- The subsemigroup of elements of `S` strictly exceeding `N : ℕ`. -/
def gtSemigroup (S : Subsemigroup ℕ+) (N : ℕ) : Subsemigroup ℕ+ where
  carrier := {s ∈ S | N < (s : ℕ)}
  mul_mem' := by
    rintro a b ⟨ha, haN⟩ ⟨hb, _⟩
    exact ⟨S.mul_mem ha hb, lt_of_lt_of_le haN (Nat.le_mul_of_pos_right _ b.pos)⟩

/-- Membership characterization of `Subsemigroup.gtSemigroup S N`. -/
@[simp, grind =] lemma mem_gtSemigroup_iff {S : Subsemigroup ℕ+} {N : ℕ} {s : ℕ+} :
    s ∈ S.gtSemigroup N ↔ s ∈ S ∧ N < (s : ℕ) := Iff.rfl

/-- Restricting a non-lacunary subsemigroup to elements strictly greater than `N` preserves
non-lacunarity. -/
theorem IsNonLacunary.gtSemigroup {S : Subsemigroup ℕ+} (h : S.IsNonLacunary) (N : ℕ) :
    (S.gtSemigroup N).IsNonLacunary := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have hp2 : 2 ≤ (p : ℕ) := hpq.two_le_left
  have hq2 : 2 ≤ (q : ℕ) := hpq.two_le_right
  have hpN : N < (p : ℕ) ^ (N + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self N)
      ((Nat.lt_two_pow_self (n := N + 1)).le.trans (Nat.pow_le_pow_left hp2 (N + 1)))
  have hqN : N < (q : ℕ) ^ (N + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self N)
      ((Nat.lt_two_pow_self (n := N + 1)).le.trans (Nat.pow_le_pow_left hq2 (N + 1)))
  refine ⟨p ^ (N + 1), ⟨pnat_pow_mem_of_pos S hp (Nat.succ_pos N), by simpa using hpN⟩,
    q ^ (N + 1), ⟨pnat_pow_mem_of_pos S hq (Nat.succ_pos N), by simpa using hqN⟩, ?_⟩
  simpa [PNat.pow_coe] using hpq.pow_left_right (Nat.succ_pos N) (Nat.succ_pos N)

/-! ### Furstenberg's Lemma IV.1: multiplicative gaps and consecutive ratios -/

private lemma exists_finset_approx_of_irrational {θ δ : ℝ} (hθ : Irrational θ) (hδ : 0 < δ)
    (_hδhalf : δ < 1 / 2) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ r : ℝ,
      ∃ k ∈ Finset.Icc 1 L, ∃ m : ℤ, 0 < (m : ℝ) + (k : ℝ) * θ - r ∧
        (m : ℝ) + (k : ℝ) * θ - r < δ := by
  have hord : ∀ n : ℕ, 1 ≤ n → n • (θ : UnitAddCircle) ≠ 0 := by
    have h0 : addOrderOf (θ : UnitAddCircle) = 0 := by
      rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
      exact hθ
    exact addOrderOf_eq_zero_iff'.mp h0
  have hdense_all :
      ∀ x : UnitAddCircle, Dense (Set.range fun n : ℕ ↦ x + n • (θ : UnitAddCircle)) :=
    ((AddCircle.minimal_rotation_tfae (θ : UnitAddCircle)).out 1 3).mp hord
  have hdense : Dense (Set.range fun n : ℕ ↦ (θ : UnitAddCircle) + n • (θ : UnitAddCircle)) :=
    hdense_all (θ : UnitAddCircle)
  let U : ℕ → Set UnitAddCircle := fun n ↦
    Metric.ball ((θ : UnitAddCircle) + n • (θ : UnitAddCircle)) (δ / 2)
  have hcover : (Set.univ : Set UnitAddCircle) ⊆ ⋃ n : ℕ, U n := by
    intro y _
    obtain ⟨_, hyn, ⟨n, rfl⟩⟩ :=
      hdense.inter_open_nonempty (Metric.ball y (δ / 2)) Metric.isOpen_ball
        ⟨y, Metric.mem_ball_self (half_pos hδ)⟩
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (by simpa [dist_comm] using hyn)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hcover
  let L : ℕ := F.sup id + 1
  refine ⟨L, Nat.succ_pos _, fun r ↦ ?_⟩
  have hmem : ((r + δ / 2 : ℝ) : UnitAddCircle) ∈ ⋃ n ∈ F, U n := hF (Set.mem_univ _)
  obtain ⟨n, hnF, hball⟩ := Set.mem_iUnion₂.mp hmem
  let k : ℕ := n + 1
  have hk_mem : k ∈ Finset.Icc 1 L :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos n, Nat.succ_le_succ (Finset.le_sup (f := id) hnF)⟩
  have hpt :
      (θ : UnitAddCircle) + n • (θ : UnitAddCircle) = (((k : ℝ) * θ : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]
    congr 1; push_cast [k]; ring
  rw [Metric.mem_ball, dist_eq_norm, hpt, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq] at hball
  simp only [inv_one, one_mul, mul_one] at hball
  let m : ℤ := round ((r + δ / 2) - (k : ℝ) * θ)
  have habs : |(m : ℝ) + (k : ℝ) * θ - (r + δ / 2)| < δ / 2 := by
    have h1 : (m : ℝ) + (k : ℝ) * θ - (r + δ / 2) =
        -((r + δ / 2 - (k : ℝ) * θ) - (round ((r + δ / 2) - (k : ℝ) * θ) : ℝ)) := by
      simp only [m]; abel
    rw [h1, abs_neg]; exact hball
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  exact ⟨k, hk_mem, m, by linarith, by linarith⟩

/-- **Furstenberg's multiplicative gap lemma**: if `S : Subsemigroup ℕ+` is non-lacunary and
`0 < ε`, then there exists `M > 0` such that every `X ≥ M` admits `s ∈ S` with
`X < s < (1 + ε) * X`. -/
theorem IsNonLacunary.exists_mem_Ioo_mul {S : Subsemigroup ℕ+} (h : S.IsNonLacunary) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ X : ℝ, M ≤ X → ∃ s ∈ S, X < ((s : ℕ) : ℝ) ∧ ((s : ℕ) : ℝ) < (1 + ε) * X := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have hp2 : 2 ≤ (p : ℕ) := hpq.two_le_left
  have hq2 : 2 ≤ (q : ℕ) := hpq.two_le_right
  have hpR : (1 : ℝ) < (p : ℕ) := by exact_mod_cast (by omega : 1 < (p : ℕ))
  have hqR : (1 : ℝ) < (q : ℕ) := by exact_mod_cast (by omega : 1 < (q : ℕ))
  have hlogp : 0 < Real.log (p : ℕ) := Real.log_pos hpR
  have hlogq : 0 < Real.log (q : ℕ) := Real.log_pos hqR
  have hθ : Irrational (Real.log (p : ℕ) / Real.log (q : ℕ)) :=
    (Nat.isMultiplicativelyIndependent_iff_irrational_log_div_log.mp hpq).2.2
  let δ : ℝ := min (1 / 4) (Real.log (1 + ε) / (2 * Real.log (q : ℕ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (Real.log_pos (by linarith)) (by positivity))
  have hδ_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_log : δ * Real.log (q : ℕ) < Real.log (1 + ε) := by
    have hle : δ ≤ Real.log (1 + ε) / (2 * Real.log (q : ℕ)) := min_le_right _ _
    have h1 : δ * Real.log (q : ℕ) ≤ Real.log (1 + ε) / 2 := by
      have := mul_le_mul_of_nonneg_right hle hlogq.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hlogq.ne'] at this
    linarith [Real.log_pos (by linarith : (1 : ℝ) < 1 + ε)]
  obtain ⟨L, hL1, happrox⟩ := exists_finset_approx_of_irrational hθ hδ_pos hδ_half
  let M : ℝ := ((p : ℕ) : ℝ) ^ L * ((q : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun X hMX ↦ ?_⟩
  have hX_pos : 0 < X := hM_pos.trans_le hMX
  let r : ℝ := Real.log X / Real.log (q : ℕ)
  obtain ⟨k, hk_mem, m, hm_lo, hm_hi⟩ := happrox r
  obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk_mem
  have hm_ge1 : (1 : ℤ) ≤ m := by
    have hlogX : Real.log M ≤ Real.log X := Real.log_le_log hM_pos hMX
    have hlogM : Real.log M = (L : ℝ) * Real.log (p : ℕ) + Real.log (q : ℕ) := by
      dsimp [M]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 : (k : ℝ) * Real.log (p : ℕ) + Real.log (q : ℕ) ≤ Real.log X := by
      have hkL_R : (k : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hkL
      nlinarith [hlogp]
    have h2 : (k : ℝ) * (Real.log (p : ℕ) / Real.log (q : ℕ)) + 1 ≤ r := by
      dsimp [r]; rw [le_div_iff₀ hlogq]
      have hmul : ((k : ℝ) * (Real.log (p : ℕ) / Real.log (q : ℕ)) + 1) * Real.log (q : ℕ) =
          (k : ℝ) * Real.log (p : ℕ) + Real.log (q : ℕ) := by field_simp [hlogq.ne']
      rw [hmul]; exact h1
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
    have : (1 : ℤ) < m := Int.cast_lt.mp (by simpa using hm_gt1)
    omega
  let s : ℕ+ := p ^ k * q ^ m.toNat
  have hs_mem : s ∈ S :=
    S.mul_mem (pnat_pow_mem_of_pos S hp hk1)
      (pnat_pow_mem_of_pos S hq (by omega : 1 ≤ m.toNat))
  have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by
    have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hlog_s : Real.log ((s : ℕ) : ℝ) =
      (k : ℝ) * Real.log (p : ℕ) + (m : ℝ) * Real.log (q : ℕ) := by
    simp only [s, PNat.mul_coe, PNat.pow_coe, Nat.cast_mul, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hm_cast]
  have hlog_lo : Real.log X < Real.log ((s : ℕ) : ℝ) := by
    have h := mul_lt_mul_of_pos_right hm_lo hlogq
    have hrq : r * Real.log (q : ℕ) = Real.log X := div_mul_cancel₀ _ hlogq.ne'
    have hkp : (k : ℝ) * (Real.log (p : ℕ) / Real.log (q : ℕ)) * Real.log (q : ℕ) =
        (k : ℝ) * Real.log (p : ℕ) := by field_simp [hlogq.ne']
    rw [hlog_s]; linarith
  have hlog_hi : Real.log ((s : ℕ) : ℝ) < Real.log ((1 + ε) * X) := by
    have h := mul_lt_mul_of_pos_right hm_hi hlogq
    have hrq : r * Real.log (q : ℕ) = Real.log X := div_mul_cancel₀ _ hlogq.ne'
    have hkp : (k : ℝ) * (Real.log (p : ℕ) / Real.log (q : ℕ)) * Real.log (q : ℕ) =
        (k : ℝ) * Real.log (p : ℕ) := by field_simp [hlogq.ne']
    rw [hlog_s, Real.log_mul (by linarith) hX_pos.ne']
    linarith
  refine ⟨s, hs_mem, ?_, ?_⟩
  · exact (Real.log_lt_log_iff hX_pos (by positivity)).mp hlog_lo
  · exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_hi

/-- **Furstenberg's consecutive-ratio characterization (Lemma IV.1)**: a subsemigroup
`S : Subsemigroup ℕ+` is non-lacunary if and only if `S` is infinite and the ratio
`s (n + 1) / s n` of its consecutive elements in increasing order converges to `1`. -/
theorem isNonLacunary_iff_tendsto_nth_ratio (S : Subsemigroup ℕ+) :
    S.IsNonLacunary ↔
      (S : Set ℕ+).Infinite ∧
      Tendsto
        (fun n ↦
          ((Nat.nth (fun k : ℕ ↦ ∃ hk : 0 < k, (⟨k, hk⟩ : ℕ+) ∈ S) (n + 1) : ℝ) /
            (Nat.nth (fun k : ℕ ↦ ∃ hk : 0 < k, (⟨k, hk⟩ : ℕ+) ∈ S) n : ℝ)))
        atTop (𝓝 1) := by
  let P : ℕ → Prop := fun k ↦ ∃ hk : 0 < k, (⟨k, hk⟩ : ℕ+) ∈ S
  let s : ℕ → ℕ := Nat.nth P
  have hinf_iff : (S : Set ℕ+).Infinite ↔ (Set.ofPred P).Infinite := by
    constructor
    · intro hS_inf
      exact Set.infinite_of_injOn_mapsTo (f := fun x : ℕ+ ↦ (x : ℕ))
        (fun x _ y _ hxy ↦ Subtype.ext hxy) (fun x hx ↦ ⟨x.pos, hx⟩) hS_inf
    · intro hP_inf
      by_contra hfin
      have hfin' : (S : Set ℕ+).Finite := Set.not_infinite.mp hfin
      exact hP_inf ((hfin'.image (fun x : ℕ+ ↦ (x : ℕ))).subset fun k ⟨hk_pos, hk_mem⟩ ↦
        ⟨⟨k, hk_pos⟩, hk_mem, rfl⟩)
  constructor
  · intro hnl
    have hinf : (S : Set ℕ+).Infinite := hnl.infinite
    have hPinf : (Set.ofPred P).Infinite := hinf_iff.mp hinf
    refine ⟨hinf, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, _, hM⟩ := hnl.exists_mem_Ioo_mul hε
    have hstrict : StrictMono s := Nat.nth_strictMono hPinf
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsn_pos : 0 < s n := (Nat.nth_mem_of_infinite hPinf n).1
    have hsn_ge_M : M ≤ (s n : ℝ) := by
      have h1 : n ≤ s n := hstrict.id_le n
      have h2 : M < (N : ℝ) := hN
      have h3 : (N : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr (hn.trans h1)
      linarith
    obtain ⟨t, ht_mem, ht_lo, ht_hi⟩ := hM (s n : ℝ) hsn_ge_M
    have htP : P (t : ℕ) := ⟨t.pos, ht_mem⟩
    have hsn_lt_t : s n < (t : ℕ) := Nat.cast_lt.mp ht_lo
    have hsucc_le : s (n + 1) ≤ (t : ℕ) := by
      have hleast := Nat.isLeast_nth_of_infinite hPinf (n + 1)
      exact hleast.2 ⟨htP, fun k hk ↦ (hstrict.monotone (Nat.lt_succ_iff.mp hk)).trans_lt hsn_lt_t⟩
    have hsn_lt_succ : (s n : ℝ) < (s (n + 1) : ℝ) := Nat.cast_lt.mpr (hstrict (Nat.lt_succ_self n))
    have hsucc_lt : (s (n + 1) : ℝ) < (1 + ε) * (s n : ℝ) :=
      (Nat.cast_le.mpr hsucc_le).trans_lt ht_hi
    have hsn_posR : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hsn_pos
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : (1 : ℝ) < (s (n + 1) : ℝ) / (s n : ℝ) := (one_lt_div hsn_posR).mpr hsn_lt_succ
      linarith
    · have : (s (n + 1) : ℝ) / (s n : ℝ) < 1 + ε := (div_lt_iff₀ hsn_posR).mpr hsucc_lt
      linarith
  · rintro ⟨hinf, htend⟩
    rw [isNonLacunary_iff_not_subset_powers]
    rintro ⟨a, ha⟩
    have ha_ge2 : 2 ≤ (a : ℕ) := by
      by_contra hlt
      have ha1 : a = 1 := Subtype.ext (by have := a.pos; change (a : ℕ) = 1; omega)
      have hsub : (S : Set ℕ+) ⊆ {1} := fun x hx ↦ by
        obtain ⟨k, rfl⟩ := ha x hx; simp [ha1]
      exact hinf ((Set.finite_singleton (1 : ℕ+)).subset hsub)
    have hPinf : (Set.ofPred P).Infinite := hinf_iff.mp hinf
    have hstrict : StrictMono s := Nat.nth_strictMono hPinf
    have hratio_ge : ∀ n : ℕ, (2 : ℝ) ≤ (s (n + 1) : ℝ) / (s n : ℝ) := by
      intro n
      obtain ⟨hpos0, hmem0⟩ := Nat.nth_mem_of_infinite hPinf n
      obtain ⟨hpos1, hmem1⟩ := Nat.nth_mem_of_infinite hPinf (n + 1)
      obtain ⟨k0, hk0⟩ := ha ⟨s n, hpos0⟩ hmem0
      obtain ⟨k1, hk1⟩ := ha ⟨s (n + 1), hpos1⟩ hmem1
      have hsn_eq : s n = (a : ℕ) ^ k0 := congrArg Subtype.val hk0
      have hsn1_eq : s (n + 1) = (a : ℕ) ^ k1 := congrArg Subtype.val hk1
      have hlt : (a : ℕ) ^ k0 < (a : ℕ) ^ k1 := by
        rw [← hsn_eq, ← hsn1_eq]; exact hstrict (Nat.lt_succ_self n)
      have hk_lt : k0 < k1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < (a : ℕ))).mp hlt
      have hmul_le : 2 * s n ≤ s (n + 1) := by
        rw [hsn_eq, hsn1_eq]
        calc 2 * (a : ℕ) ^ k0 ≤ (a : ℕ) * (a : ℕ) ^ k0 := Nat.mul_le_mul_right _ ha_ge2
          _ = (a : ℕ) ^ (k0 + 1) := by rw [pow_succ']
          _ ≤ (a : ℕ) ^ k1 := Nat.pow_le_pow_right a.pos hk_lt
      have hsn_posR : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hpos0
      rw [le_div_iff₀ hsn_posR]
      exact_mod_cast hmul_le
    have hlim_ge : (2 : ℝ) ≤ 1 := ge_of_tendsto htend (Eventually.of_forall hratio_ge)
    linarith

end Subsemigroup

/-! ### Furstenberg's Diophantine Theorem (Boshernitzan's elementary proof) -/

namespace UnitAddCircle

section FurstenbergHelpers

private lemma addCircle_coe_mul_eq_nsmul (s : ℕ) (t : ℝ) :
    (((s : ℝ) * t : ℝ) : UnitAddCircle) = s • (t : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

private lemma norm_unitAddCircle_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  by_cases ht : |t| < 1 / 2
  · have hnorm : ‖(t : UnitAddCircle)‖ = |t| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using ht.le)
    exact hnorm.le
  · push Not at ht
    exact le_trans (by simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero) ht

private lemma exists_lift_abs_eq_norm (x : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = x ∧ |t| = ‖x‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨r - (round r : ℝ), ?_, ?_⟩
  · rw [AddCircle.coe_sub]
    have h0 : ((round r : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [h0, sub_zero]
  · rw [AddCircle.norm_eq]; simp

private lemma continuous_nsmul_unitAddCircle (s : ℕ) :
    Continuous (fun x : UnitAddCircle ↦ s • x) :=
  continuous_const_smul s

private lemma isClosed_sub_of_isClosed (A B : Set UnitAddCircle) (hA : IsClosed A)
    (hB : IsClosed B) : IsClosed {z : UnitAddCircle | ∃ x ∈ A, ∃ y ∈ B, z = x - y} := by
  have hEq : {z : UnitAddCircle | ∃ x ∈ A, ∃ y ∈ B, z = x - y} =
      (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 - p.2) '' (A ×ˢ B) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h.symm⟩,
      fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩
  rw [hEq]
  exact ((hA.isCompact.prod hB.isCompact).image continuous_sub).isClosed

/-- If `S : Subsemigroup ℕ+` is non-lacunary and `A ⊆ UnitAddCircle` is closed, `S`-invariant,
and accumulates at `0` (`0 ∈ closure (A \ {0})`), then `A = Set.univ`. -/
theorem eq_univ_of_isClosed_mul_invariant_of_zero_mem_closure {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {A : Set UnitAddCircle} (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (s : ℕ) • x ∈ A) (h0 : (0 : UnitAddCircle) ∈ closure (A \ {0})) :
    A = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro y
  have hy_cl : y ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, rfl, ht_norm⟩ := exists_lift_abs_eq_norm y
    have ht_le : |t| ≤ 1 / 2 :=
      ht_norm ▸ by simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    obtain ⟨M, hM_pos, hM⟩ := hS.exists_mem_Ioo_mul hδ
    let r0 : ℝ := 1 / (2 * M)
    have hr0 : 0 < r0 := by positivity
    obtain ⟨x, ⟨hxA, hx0⟩, hxd⟩ := Metric.mem_closure_iff.mp h0 r0 hr0
    obtain ⟨u, rfl, hu_norm⟩ := exists_lift_abs_eq_norm x
    have hu_pos : 0 < |u| := by rw [hu_norm, norm_pos_iff]; exact hx0
    have hu_lt : |u| < r0 := by rw [hu_norm, ← dist_zero_left]; exact hxd
    have h_clean : ∃ w : ℝ, (w : UnitAddCircle) = (t : UnitAddCircle) ∧
        0 < w / u ∧ 1 / 2 ≤ |w| ∧ |w| ≤ 3 / 2 := by
      have ⟨ht1, ht2⟩ := abs_le.mp ht_le
      rcases lt_or_gt_of_ne (abs_pos.mp hu_pos) with hu_neg | hu_pos'
      · refine ⟨t - 1, by simp [AddCircle.coe_period],
          div_pos_of_neg_of_neg (by linarith) hu_neg, ?_, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · refine ⟨t + 1, by simp,
          div_pos (by linarith) hu_pos', ?_, ?_⟩
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨w, hw_coe, hwu_pos, hw_ge, hw_le⟩ := h_clean
    have hX_ge : M ≤ w / u := by
      have habs_wu : |w / u| = w / u := abs_of_pos hwu_pos
      rw [← habs_wu, abs_div]
      have h1 : (1 / 2 : ℝ) / r0 ≤ |w| / |u| :=
        calc (1 / 2 : ℝ) / r0 ≤ (1 / 2 : ℝ) / |u| :=
              div_le_div_of_nonneg_left (by norm_num) hu_pos hu_lt.le
          _ ≤ |w| / |u| := div_le_div_of_nonneg_right hw_ge hu_pos.le
      have h2 : (1 / 2 : ℝ) / r0 = M := by dsimp [r0]; field_simp [hM_pos.ne']
      linarith
    obtain ⟨s, hsS, hs_lo, hs_hi⟩ := hM (w / u) hX_ge
    refine ⟨(s : ℕ) • (u : UnitAddCircle), hA_inv s hsS _ hxA, ?_⟩
    rw [dist_eq_norm, ← hw_coe, ← addCircle_coe_mul_eq_nsmul, ← QuotientAddGroup.mk_sub]
    have hsub_le : ‖((w - ((s : ℕ) : ℝ) * u : ℝ) : UnitAddCircle)‖ ≤ |w - ((s : ℕ) : ℝ) * u| :=
      norm_unitAddCircle_le_abs _
    have hdiff_lt : |w - ((s : ℕ) : ℝ) * u| < ε := by
      have h1 : |w - ((s : ℕ) : ℝ) * u| = |((s : ℕ) : ℝ) - w / u| * |u| := by
        rw [abs_sub_comm, ← abs_mul, sub_mul, div_mul_cancel₀ _ (abs_pos.mp hu_pos)]
      have h2 : |((s : ℕ) : ℝ) - w / u| < δ * (w / u) := by
        rw [abs_of_pos (by linarith)]; linarith
      have h3 : δ * (w / u) * |u| = δ * |w| := by
        rw [mul_assoc, ← abs_of_pos hwu_pos, ← abs_mul, div_mul_cancel₀ _ (abs_pos.mp hu_pos)]
      have h4 : δ * |w| < ε := by
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        nlinarith [hδ, hw_le]
      rw [h1]
      exact (mul_lt_mul_of_pos_right h2 hu_pos).trans_le (h3.trans_le h4.le)
    exact hsub_le.trans_lt hdiff_lt
  rwa [hA_closed.closure_eq] at hy_cl

/-- If `S : Subsemigroup ℕ+` is non-lacunary and `K ⊆ UnitAddCircle` is closed, infinite, and
`S`-invariant, then the difference set `K - K` equals `Set.univ`. -/
theorem sub_eq_univ_of_isClosed_infinite_mul_invariant {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {K : Set UnitAddCircle} (hK_closed : IsClosed K) (hK_inf : K.Infinite)
    (hK_inv : ∀ s ∈ S, ∀ x ∈ K, (s : ℕ) • x ∈ K) :
    {z : UnitAddCircle | ∃ x ∈ K, ∃ y ∈ K, z = x - y} = Set.univ := by
  let D : Set UnitAddCircle := {z : UnitAddCircle | ∃ x ∈ K, ∃ y ∈ K, z = x - y}
  have hD_closed : IsClosed D := isClosed_sub_of_isClosed K K hK_closed hK_closed
  have hD_inv : ∀ s ∈ S, ∀ z ∈ D, (s : ℕ) • z ∈ D := by
    rintro s hs _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨(s : ℕ) • x, hK_inv s hs x hx, (s : ℕ) • y, hK_inv s hs y hy, smul_sub (s : ℕ) x y⟩
  have h0_cl : (0 : UnitAddCircle) ∈ closure (D \ {0}) := by
    obtain ⟨x₀, hx₀⟩ := hK_inf.exists_accPt_principal
    have hx₀_cl : x₀ ∈ closure K :=
      mem_closure_iff_clusterPt.mpr (accPt_iff_clusterPt.mp hx₀ |>.mono inf_le_right)
    have hx₀_mem : x₀ ∈ K := hK_closed.closure_subset hx₀_cl
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, ⟨hy_ball, hyK⟩, hy_ne⟩ :=
      accPt_iff_nhds.mp hx₀ (Metric.ball x₀ ε) (Metric.ball_mem_nhds x₀ hε)
    refine ⟨y - x₀, ⟨⟨y, hyK, x₀, hx₀_mem, rfl⟩, sub_ne_zero.mpr hy_ne⟩, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hy_ball
  exact eq_univ_of_isClosed_mul_invariant_of_zero_mem_closure hS hD_closed hD_inv h0_cl

private lemma exists_minimal_closed_mul_invariant (S : Subsemigroup ℕ+) {A : Set UnitAddCircle}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (s : ℕ) • x ∈ A) :
    ∃ M : Set UnitAddCircle, M ⊆ A ∧ M.Nonempty ∧ IsClosed M ∧
      (∀ s ∈ S, ∀ x ∈ M, (s : ℕ) • x ∈ M) ∧
      ∀ K : Set UnitAddCircle, K ⊆ M → K.Nonempty → IsClosed K →
        (∀ s ∈ S, ∀ x ∈ K, (s : ℕ) • x ∈ K) → K = M := by
  let Fam : Set (Set UnitAddCircle) :=
    {K | K.Nonempty ∧ IsClosed K ∧ ∀ s ∈ S, ∀ x ∈ K, (s : ℕ) • x ∈ K}
  have hchain : ∀ c ⊆ Fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ Fam, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hc_chain hc_ne
    let lb : Set UnitAddCircle := ⋂₀ c
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set UnitAddCircle)) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rcases hc_chain.total ha hb with hab | hba
      · exact ⟨⟨a, ha⟩, Subset.rfl, hab⟩
      · exact ⟨⟨b, hb⟩, hba, Subset.rfl⟩
    have hne : lb.Nonempty := by
      have : Nonempty c := hc_ne.to_subtype
      rw [show lb = ⋂ s : c, (s : Set UnitAddCircle) by ext x; simp [lb]]
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
        (fun s ↦ (hcS s.property).1) (fun s ↦ (hcS s.property).2.1.isCompact)
        (fun s ↦ (hcS s.property).2.1)
    have hcl : IsClosed lb := isClosed_sInter fun s hs ↦ (hcS hs).2.1
    have hinv : ∀ s ∈ S, ∀ x ∈ lb, (s : ℕ) • x ∈ lb := fun s hs x hx K hKc ↦
      (hcS hKc).2.2 s hs x (hx K hKc)
    exact ⟨lb, ⟨hne, hcl, hinv⟩, fun s hs ↦ Set.sInter_subset_of_mem hs⟩
  obtain ⟨M, hMA, hM_min⟩ := zorn_superset_nonempty Fam hchain A ⟨hA_ne, hA_closed, hA_inv⟩
  exact ⟨M, hMA, hM_min.prop.1, hM_min.prop.2.1, hM_min.prop.2.2,
    fun K hKM hKne hKcl hKinv ↦ hM_min.eq_of_le ⟨hKne, hKcl, hKinv⟩ hKM⟩

private lemma finite_or_eq_univ_of_minimal_mulGenPNat {p q : ℕ+}
    (hpq : Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ)) {M : Set UnitAddCircle}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_inv : ∀ s ∈ Subsemigroup.mulGenPNat p q, ∀ x ∈ M, (s : ℕ) • x ∈ M)
    (hM_min : ∀ K : Set UnitAddCircle, K ⊆ M → K.Nonempty → IsClosed K →
      (∀ s ∈ Subsemigroup.mulGenPNat p q, ∀ x ∈ K, (s : ℕ) • x ∈ K) → K = M) :
    M.Finite ∨ M = Set.univ := by
  classical
  by_cases hM_fin : M.Finite
  · exact Or.inl hM_fin
  · right
    have hM_inf : M.Infinite := hM_fin
    let S₀ : Subsemigroup ℕ+ := Subsemigroup.mulGenPNat p q
    have hstep : ∀ n : ℕ+, Nat.Coprime (n : ℕ) ((p : ℕ) * (q : ℕ)) →
        ∃ x₀ ∈ M, ∀ j : Fin (n : ℕ), x₀ + (((j : ℕ) / (n : ℕ) : ℝ) : UnitAddCircle) ∈ M := by
      intro n hcop_n
      have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
      let Sset : UnitAddCircle → Finset (ZMod (n : ℕ)) := fun x ↦
        Finset.univ.filter fun u : ZMod (n : ℕ) ↦ x + ZMod.toAddCircle u ∈ M
      let c : UnitAddCircle → ℕ := fun x ↦ (Sset x).card
      have hcop_s : ∀ s ∈ S₀, Nat.Coprime (s : ℕ) (n : ℕ) := by
        rintro s ⟨a, b, rfl⟩
        have hcp1 : Nat.Coprime (p : ℕ) (n : ℕ) :=
          (Nat.coprime_mul_iff_left.mp hcop_n.symm).1
        have hcq1 : Nat.Coprime (q : ℕ) (n : ℕ) :=
          (Nat.coprime_mul_iff_left.mp hcop_n.symm).2
        simpa [PNat.mul_coe, PNat.pow_coe] using
          (hcp1.pow_left (a : ℕ)).mul_left (hcq1.pow_left (b : ℕ))
      have hc_mono : ∀ s ∈ S₀, ∀ x : UnitAddCircle, c x ≤ c ((s : ℕ) • x) := by
        intro s hs x
        let f : ZMod (n : ℕ) → ZMod (n : ℕ) := fun u ↦ (s : ℕ) • u
        have hf_inj : Function.Injective f := by
          have hunit : IsUnit ((s : ℕ) : ZMod (n : ℕ)) :=
            (ZMod.isUnit_iff_coprime (s : ℕ) (n : ℕ)).mpr (hcop_s s hs)
          intro u v huv
          have huv' : ((s : ℕ) : ZMod (n : ℕ)) * u = ((s : ℕ) : ZMod (n : ℕ)) * v := by
            simpa [f, nsmul_eq_mul] using huv
          exact hunit.mul_left_cancel huv'
        have hsub : (Sset x).image f ⊆ Sset ((s : ℕ) • x) := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have huM : x + ZMod.toAddCircle u ∈ M := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hsmul := hM_inv s hs (x + ZMod.toAddCircle u) huM
          rwa [smul_add, ← map_nsmul] at hsmul
        calc c x = ((Sset x).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ c ((s : ℕ) • x) := Finset.card_le_card hsub
      let m : ℕ := sSup (c '' M)
      have hbdd : BddAbove (c '' M) := ⟨(n : ℕ), by
        rintro _ ⟨x, _, rfl⟩
        exact (Finset.card_le_univ _).trans_eq (ZMod.card (n : ℕ))⟩
      have hm_att : ∃ x ∈ M, c x = m := Nat.sSup_mem (hM_ne.image c) hbdd
      let Mmax : Set UnitAddCircle := {x ∈ M | m ≤ c x}
      have hMmax_ne : Mmax.Nonempty := let ⟨x, hxM, hcx⟩ := hm_att; ⟨x, hxM, hcx.ge⟩
      have hMmax_closed : IsClosed Mmax := by
        have hEq : Mmax =
            ⋃ T ∈ (Finset.univ.powerset.filter fun T : Finset (ZMod (n : ℕ)) ↦ m ≤ T.card),
              (M ∩ ⋂ u ∈ T, {x : UnitAddCircle | x + ZMod.toAddCircle u ∈ M}) := by
          ext x
          simp only [Mmax, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_powerset, Finset.subset_univ, true_and, Set.mem_inter_iff,
            Set.mem_iInter, exists_prop]
          constructor
          · rintro ⟨hxM, hcx⟩
            exact ⟨Sset x, hcx, hxM, fun u hu ↦ (Finset.mem_filter.mp hu).2⟩
          · rintro ⟨T, hTm, hxM, hxT⟩
            refine ⟨hxM, hTm.trans (Finset.card_le_card fun u hu ↦ ?_)⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT u hu⟩
        rw [hEq]
        refine isClosed_biUnion_finset fun T _ ↦ hM_closed.inter ?_
        refine isClosed_biInter fun u _ ↦ ?_
        exact hM_closed.preimage (continuous_id.add continuous_const)
      have hMmax_inv : ∀ s ∈ S₀, ∀ x ∈ Mmax, (s : ℕ) • x ∈ Mmax := fun s hs x ⟨hxM, hcx⟩ ↦
        ⟨hM_inv s hs x hxM, hcx.trans (hc_mono s hs x)⟩
      have hMmax_eq : Mmax = M :=
        hM_min Mmax (fun _ hx ↦ hx.1) hMmax_ne hMmax_closed hMmax_inv
      have hc_eq : ∀ x ∈ M, c x = m := fun x hxM ↦
        le_antisymm (le_csSup hbdd ⟨x, hxM, rfl⟩) (by
          have : x ∈ Mmax := hMmax_eq.symm ▸ hxM
          exact this.2)
      let Fsets : Finset (Finset (ZMod (n : ℕ))) :=
        Finset.univ.powerset.filter fun T ↦ T.card = m
      let MT : Finset (ZMod (n : ℕ)) → Set UnitAddCircle := fun T ↦
        M ∩ ⋂ u ∈ T, {x : UnitAddCircle | x + ZMod.toAddCircle u ∈ M}
      have hM_cover : M ⊆ ⋃ T ∈ Fsets, MT T := fun x hxM ↦
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          hc_eq x hxM⟩) ⟨hxM, Set.mem_iInter₂.mpr fun u hu ↦ (Finset.mem_filter.mp hu).2⟩
      have hex_inf : ∃ T₀ ∈ Fsets, (MT T₀).Infinite := by
        by_contra! hall
        have hfinU : (⋃ T ∈ Fsets, MT T).Finite := Fsets.finite_toSet.biUnion hall
        exact hM_inf (hfinU.subset hM_cover)
      obtain ⟨T₀, hT₀_mem, hT₀_inf⟩ := hex_inf
      have hT₀_card : T₀.card = m := (Finset.mem_filter.mp hT₀_mem).2
      have hMT₀_closed : IsClosed (MT T₀) :=
        hM_closed.inter (isClosed_biInter fun u _ ↦ hM_closed.preimage
          (continuous_id.add continuous_const))
      let S₁ : Subsemigroup ℕ+ := S₀.congrOneSemigroup n
      have hS₁_nl : S₁.IsNonLacunary :=
        (Subsemigroup.isNonLacunary_mulGenPNat hpq).congrOneSemigroup_of_coprime hcop_s
      have hMT₀_inv : ∀ s ∈ S₁, ∀ x ∈ MT T₀, (s : ℕ) • x ∈ MT T₀ := by
        rintro s ⟨hsS₀, hs1⟩ x ⟨hxM, hxT⟩
        refine ⟨hM_inv s hsS₀ x hxM, Set.mem_iInter₂.mpr fun u hu ↦ ?_⟩
        have hxu : x + ZMod.toAddCircle u ∈ M := Set.mem_iInter₂.mp hxT u hu
        have hsu : (s : ℕ) • u = u := by
          have hsZ : ((s : ℕ) : ZMod (n : ℕ)) = 1 := by
            simpa using (ZMod.natCast_eq_natCast_iff (s : ℕ) 1 (n : ℕ)).mpr hs1
          rw [nsmul_eq_mul, hsZ, one_mul]
        have hsmul := hM_inv s hsS₀ (x + ZMod.toAddCircle u) hxu
        rwa [smul_add, ← map_nsmul, hsu] at hsmul
      have hdiff_univ := sub_eq_univ_of_isClosed_infinite_mul_invariant hS₁_nl hMT₀_closed
        hT₀_inf hMT₀_inv
      have hMT₀_eq_Sset : ∀ x ∈ MT T₀, Sset x = T₀ := fun x ⟨hxM, hxT⟩ ↦ by
        refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Set.mem_iInter₂.mp hxT u hu⟩) ?_).symm
        rw [hT₀_card, ← hc_eq x hxM]; rfl
      have hT₀_univ : T₀ = Finset.univ := by
        ext u
        simp only [Finset.mem_univ, iff_true]
        have hu_mem : ZMod.toAddCircle u ∈
            {z : UnitAddCircle | ∃ x ∈ MT T₀, ∃ y ∈ MT T₀, z = x - y} :=
          hdiff_univ ▸ Set.mem_univ _
        obtain ⟨x, hx, y, hy, hxy⟩ := hu_mem
        have hy_add : y + ZMod.toAddCircle u = x := by rw [hxy, add_sub_cancel]
        have huS : u ∈ Sset y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_add ▸ hx.1⟩
        rwa [hMT₀_eq_Sset y hy] at huS
      obtain ⟨x₀, hx₀⟩ := hT₀_inf.nonempty
      refine ⟨x₀, hx₀.1, fun j ↦ ?_⟩
      have hj : (j.val : ZMod (n : ℕ)) ∈ T₀ := hT₀_univ.symm ▸ Finset.mem_univ _
      have hmem := Set.mem_iInter₂.mp hx₀.2 (j.val : ZMod (n : ℕ)) hj
      simpa [ZMod.toAddCircle_natCast] using hmem
    rw [Set.eq_univ_iff_forall]
    intro y
    have hy_cl : y ∈ closure M := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      let nNat : ℕ := (k + 1) * ((p : ℕ) * (q : ℕ)) + 1
      let n : ℕ+ := ⟨nNat, Nat.succ_pos _⟩
      have hcop : Nat.Coprime (n : ℕ) ((p : ℕ) * (q : ℕ)) := by
        change Nat.Coprime ((k + 1) * ((p : ℕ) * (q : ℕ)) + 1) ((p : ℕ) * (q : ℕ))
        rw [mul_comm (k + 1), Nat.coprime_mul_left_add_left]
        exact Nat.coprime_one_left _
      obtain ⟨x₀, _, hx₀_all⟩ := hstep n hcop
      obtain ⟨t, ht_mem, ht_coe⟩ := AddCircle.eq_coe_Ico (y - x₀)
      simp only [Set.mem_Ico] at ht_mem
      have hn_posR : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      let jNat : ℕ := ⌊t * (n : ℕ)⌋₊
      have hj_lt : jNat < (n : ℕ) := by
        rw [Nat.floor_lt (mul_nonneg ht_mem.1 hn_posR.le)]
        calc t * (n : ℕ) < 1 * (n : ℕ) := mul_lt_mul_of_pos_right ht_mem.2 hn_posR
          _ = (n : ℕ) := one_mul _
      let j : Fin (n : ℕ) := ⟨jNat, hj_lt⟩
      refine ⟨x₀ + (((j : ℕ) / (n : ℕ) : ℝ) : UnitAddCircle), hx₀_all j, ?_⟩
      rw [dist_eq_norm, show y - (x₀ + (((j : ℕ) / (n : ℕ) : ℝ) : UnitAddCircle)) =
          (y - x₀) - (((j : ℕ) / (n : ℕ) : ℝ) : UnitAddCircle) by abel,
        ← ht_coe, ← QuotientAddGroup.mk_sub]
      refine (norm_unitAddCircle_le_abs _).trans_lt ?_
      have hj_lo : (jNat : ℝ) ≤ t * (n : ℕ) := Nat.floor_le (mul_nonneg ht_mem.1 hn_posR.le)
      have hj_hi : t * (n : ℕ) < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff_nonneg : 0 ≤ t - (jNat : ℝ) / (n : ℕ) := by
        rw [sub_nonneg, div_le_iff₀ hn_posR]; exact hj_lo
      have hdiff_lt : t - (jNat : ℝ) / (n : ℕ) < 1 / (n : ℕ) := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_posR]; linarith
      have h1n_lt : 1 / ((n : ℕ) : ℝ) < ε := by
        have hpq1 : 1 ≤ (p : ℕ) * (q : ℕ) := Nat.mul_pos p.pos q.pos
        have hk_lt_n : (k : ℝ) < (n : ℕ) := by
          have : k < nNat := by dsimp [nNat]; nlinarith
          exact Nat.cast_lt.mpr this
        have hε_inv : 1 / ε < (n : ℕ) := hk.trans hk_lt_n
        rwa [div_lt_iff₀ hε, mul_comm, ← div_lt_iff₀ hn_posR] at hε_inv
      rw [abs_of_nonneg hdiff_nonneg]
      exact hdiff_lt.trans h1n_lt
    rwa [hM_closed.closure_eq] at hy_cl

private lemma exists_rat_of_finite_mul_invariant {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {A : Set UnitAddCircle} (hA_fin : A.Finite) (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (s : ℕ) • x ∈ A) :
    ∀ x ∈ A, ∃ q : ℚ, x = ((q : ℝ) : UnitAddCircle) := by
  obtain ⟨p, hp, _, _, hpq⟩ := hS
  have hp2 : 2 ≤ (p : ℕ) := hpq.two_le_left
  intro x hx
  have horb : ∀ n : ℕ, ((p : ℕ) ^ (n + 1)) • x ∈ A := fun n ↦ by
    have hmem : p ^ (n + 1) ∈ S := Subsemigroup.pnat_pow_mem_of_pos S hp (Nat.succ_pos n)
    simpa [PNat.pow_coe] using hA_inv (p ^ (n + 1)) hmem x hx
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ ((p : ℕ) ^ (n + 1)) • x) := by
    intro hinj
    exact hA_fin.not_infinite (Set.infinite_of_injective_forall_mem hinj horb)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨m, n, hmn_eq, hmn_ne⟩ := hnotinj
  wlog hlt : m < n generalizing m n
  · exact this n m hmn_eq.symm hmn_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn_ne.symm)
  let N : ℕ := (p : ℕ) ^ (n + 1) - (p : ℕ) ^ (m + 1)
  have hN_pos : 0 < N :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega : 1 < (p : ℕ)) (Nat.succ_lt_succ hlt))
  have hNx : N • x = 0 := by
    have hle : (p : ℕ) ^ (m + 1) ≤ (p : ℕ) ^ (n + 1) :=
      Nat.pow_le_pow_right p.pos (Nat.succ_le_succ hlt.le)
    have hadd : (N + (p : ℕ) ^ (m + 1)) • x = ((p : ℕ) ^ (m + 1)) • x := by
      rw [Nat.sub_add_cancel hle]; exact hmn_eq.symm
    rw [add_nsmul] at hadd
    exact add_right_cancel (b := ((p : ℕ) ^ (m + 1)) • x) (by simpa using hadd)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hNx
  obtain ⟨k, hk⟩ := hNx
  rw [nsmul_eq_mul, zsmul_one] at hk
  refine ⟨(k : ℚ) / (N : ℚ), ?_⟩
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have ht : t = (k : ℝ) / (N : ℝ) := (eq_div_iff hNR).mpr (by linarith)
  rw [ht]; push_cast; rfl

private lemma isClosed_derivedSet_unitAddCircle (A : Set UnitAddCircle) :
    IsClosed {x : UnitAddCircle | AccPt x (𝓟 A)} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, accPt_iff_nhds, not_forall, not_exists,
    not_and] at hx
  obtain ⟨U, hU_nhds, hU_no⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨ε, hε, fun y hy hy_acc ↦ ?_⟩
  have hy_nhds : Metric.ball x ε \ {x} ∈ 𝓝 y := by
    by_cases hyx : y = x
    · subst hyx
      exfalso
      obtain ⟨z, ⟨hzb, hzA⟩, hzy⟩ :=
        accPt_iff_nhds.mp hy_acc (Metric.ball y ε) (Metric.ball_mem_nhds y hε)
      exact hU_no z ⟨hball hzb, hzA⟩ hzy
    · exact (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
  obtain ⟨z, ⟨⟨hzb, hzx⟩, hzA⟩, _⟩ := accPt_iff_nhds.mp hy_acc _ hy_nhds
  exact hU_no z ⟨hball hzb, hzA⟩ hzx

private lemma accPt_nsmul_of_accPt {s : ℕ} (hs : 0 < s) {A : Set UnitAddCircle}
    (hA_inv : ∀ x ∈ A, s • x ∈ A) {x : UnitAddCircle} (hx : AccPt x (𝓟 A)) :
    AccPt (s • x) (𝓟 A) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsR : (0 : ℝ) < (s : ℕ) := Nat.cast_pos.mpr hs
  let δ : ℝ := min (ε / (s : ℕ)) (1 / (2 * (s : ℕ)))
  have hδ : 0 < δ := lt_min (div_pos hε hsR) (by positivity)
  obtain ⟨y, ⟨hyb, hyA⟩, hyx⟩ :=
    accPt_iff_nhds.mp hx (Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
  obtain ⟨t, ht_coe, ht_norm⟩ := exists_lift_abs_eq_norm (y - x)
  have ht_pos : 0 < |t| := by rw [ht_norm, norm_pos_iff]; exact sub_ne_zero.mpr hyx
  have ht_lt : |t| < δ := by rw [ht_norm, ← dist_eq_norm]; exact Metric.mem_ball.mp hyb
  have hst_lt_half : |(s : ℝ) * t| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hsR]
    have h1 : δ ≤ 1 / (2 * (s : ℝ)) := min_le_right _ _
    have h2 : (s : ℝ) * |t| < (s : ℝ) * δ := mul_lt_mul_of_pos_left ht_lt hsR
    have h3 : (s : ℝ) * δ ≤ 1 / 2 := by
      calc (s : ℝ) * δ ≤ (s : ℝ) * (1 / (2 * (s : ℝ))) := mul_le_mul_of_nonneg_left h1 hsR.le
        _ = 1 / 2 := by field_simp [hsR.ne']
    linarith
  have hs_ne : s • y ≠ s • x := by
    intro heq
    have hsub0 : s • (y - x) = 0 := by rw [smul_sub, heq, sub_self]
    rw [← ht_coe, ← addCircle_coe_mul_eq_nsmul] at hsub0
    have hnorm0 : ‖(((s : ℝ) * t : ℝ) : UnitAddCircle)‖ = 0 := by rw [hsub0, norm_zero]
    have hnorm_abs : ‖(((s : ℝ) * t : ℝ) : UnitAddCircle)‖ = |(s : ℝ) * t| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by simpa using hst_lt_half.le)
    rw [hnorm_abs, abs_mul, abs_of_pos hsR] at hnorm0
    linarith [mul_pos hsR ht_pos]
  have hs_dist : dist (s • y) (s • x) < ε := by
    rw [dist_eq_norm, ← smul_sub, ← ht_coe, ← addCircle_coe_mul_eq_nsmul]
    refine (norm_unitAddCircle_le_abs _).trans_lt ?_
    rw [abs_mul, abs_of_pos hsR]
    have h1 : δ ≤ ε / (s : ℝ) := min_le_left _ _
    have h2 : (s : ℝ) * |t| < (s : ℝ) * δ := mul_lt_mul_of_pos_left ht_lt hsR
    have h3 : (s : ℝ) * δ ≤ ε := by
      calc (s : ℝ) * δ ≤ (s : ℝ) * (ε / (s : ℝ)) := mul_le_mul_of_nonneg_left h1 hsR.le
        _ = ε := mul_div_cancel₀ _ hsR.ne'
    linarith
  exact ⟨s • y, ⟨hball (Metric.mem_ball.mpr hs_dist), hA_inv y hyA⟩, hs_ne⟩

private lemma exists_pow_fix_of_minimal_finite {S : Subsemigroup ℕ+} {M : Set UnitAddCircle}
    (hM_fin : M.Finite) (hM_inv : ∀ s ∈ S, ∀ x ∈ M, (s : ℕ) • x ∈ M)
    (hM_min : ∀ K : Set UnitAddCircle, K ⊆ M → K.Nonempty → IsClosed K →
      (∀ s ∈ S, ∀ x ∈ K, (s : ℕ) • x ∈ K) → K = M)
    {s : ℕ+} (hs : s ∈ S) {x₀ : UnitAddCircle} (hx₀ : x₀ ∈ M) :
    ∃ k : ℕ, 1 ≤ k ∧ ((s : ℕ) ^ k) • x₀ = x₀ := by
  have hM_ne : M.Nonempty := ⟨x₀, hx₀⟩
  have hsurj : (fun x : UnitAddCircle ↦ (s : ℕ) • x) '' M = M := by
    refine hM_min _ (by rintro _ ⟨x, hx, rfl⟩; exact hM_inv s hs x hx) (hM_ne.image _)
      (hM_fin.image _).isClosed ?_
    rintro t ht _ ⟨x, hx, rfl⟩
    exact ⟨(t : ℕ) • x, hM_inv t ht x hx, smul_comm _ _ _⟩
  let f : M → M := fun x ↦ ⟨(s : ℕ) • x.val, hM_inv s hs x.val x.property⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hsurj ▸ hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have : Finite M := hM_fin.to_subtype
  have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
  have hbij_inj : Set.InjOn (fun x : UnitAddCircle ↦ (s : ℕ) • x) M :=
    fun x hx y hy hxy ↦
      congrArg Subtype.val (hf_inj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
  have horb : ∀ n : ℕ, ((s : ℕ) ^ n) • x₀ ∈ M := by
    intro n
    induction n with
    | zero => simpa using hx₀
    | succ n ih => rw [pow_succ', mul_smul]; exact hM_inv s hs _ ih
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ ((s : ℕ) ^ n) • x₀) := fun hinj ↦
    hM_fin.not_infinite (Set.infinite_of_injective_forall_mem hinj horb)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨m, n, hmn_eq, hmn_ne⟩ := hnotinj
  wlog hlt : m < n generalizing m n
  · exact this n m hmn_eq.symm hmn_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn_ne.symm)
  refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
  have hcancel : ∀ k : ℕ, ((s : ℕ) ^ k) • (((s : ℕ) ^ (n - m)) • x₀) = ((s : ℕ) ^ k) • x₀ →
      ((s : ℕ) ^ (n - m)) • x₀ = x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 : ((s : ℕ) ^ k) • (((s : ℕ) ^ (n - m)) • x₀) ∈ M := by
        rw [← mul_smul, ← pow_add]; exact horb (k + (n - m))
      have hk' : (s : ℕ) • (((s : ℕ) ^ k) • (((s : ℕ) ^ (n - m)) • x₀)) =
          (s : ℕ) • (((s : ℕ) ^ k) • x₀) := by
        simpa only [pow_succ', mul_smul] using hk
      exact ih (hbij_inj h1 (horb k) hk')
  apply hcancel m
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hlt.le]
  exact hmn_eq.symm

private lemma addOrderOf_ratCast_unitAddCircle (q : ℚ) :
    addOrderOf ((q : ℝ) : UnitAddCircle) = q.den := by
  have hd_pos : 0 < q.den := q.den_pos
  have hd_zero : q.den • ((q : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
    rw [hmul, ← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hdvd1 : addOrderOf ((q : ℝ) : UnitAddCircle) ∣ q.den :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd_zero
  have hdvd2 : q.den ∣ addOrderOf ((q : ℝ) : UnitAddCircle) := by
    have hord_zero : (addOrderOf ((q : ℝ) : UnitAddCircle)) • ((q : ℝ) : UnitAddCircle) = 0 :=
      addOrderOf_nsmul_eq_zero _
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hord_zero
    obtain ⟨k, hk⟩ := hord_zero
    rw [nsmul_eq_mul, zsmul_one] at hk
    have hq_mul : ((addOrderOf ((q : ℝ) : UnitAddCircle) : ℤ) * q.num : ℤ) =
        (q.den : ℤ) * k := by
      have hR : ((addOrderOf ((q : ℝ) : UnitAddCircle) : ℝ) * (q.num : ℝ)) =
          (q.den : ℝ) * (k : ℝ) := by
        have hden : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
        have h1 := congrArg (fun x : ℝ ↦ (q.den : ℝ) * x) hk
        linear_combination -h1 - (addOrderOf ((q : ℝ) : UnitAddCircle) : ℝ) * hden
      exact_mod_cast hR
    have hnatAbs := congrArg Int.natAbs hq_mul
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnatAbs
    have hdvd_nat : q.den ∣ q.num.natAbs * addOrderOf ((q : ℝ) : UnitAddCircle) :=
      ⟨k.natAbs, by rw [mul_comm]; exact hnatAbs⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  exact Nat.dvd_antisymm hdvd1 hdvd2

end FurstenbergHelpers

/-- **Furstenberg's Diophantine theorem (Theorem IV.1)**: if `S : Subsemigroup ℕ+` is non-lacunary
and `A ⊆ UnitAddCircle` is closed and `S`-invariant, then either `A = Set.univ`, or `A` is finite
and consists solely of rational points of `UnitAddCircle`. -/
theorem eq_univ_or_finite_of_isClosed_mul_invariant {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {A : Set UnitAddCircle} (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (s : ℕ) • x ∈ A) :
    A = Set.univ ∨ (A.Finite ∧ ∀ x ∈ A, ∃ q : ℚ, x = ((q : ℝ) : UnitAddCircle)) := by
  by_cases hA_fin : A.Finite
  · exact Or.inr ⟨hA_fin, exists_rat_of_finite_mul_invariant hS hA_fin hA_inv⟩
  · left
    have hA_inf : A.Infinite := hA_fin
    obtain ⟨p, hp, q, hq, hpq⟩ := hS
    let S₀ : Subsemigroup ℕ+ := Subsemigroup.mulGenPNat p q
    have hS₀_le : S₀ ≤ S := by
      rintro s ⟨a, b, rfl⟩
      exact S.mul_mem (Subsemigroup.pnat_pow_mem_of_pos S hp a.pos)
        (Subsemigroup.pnat_pow_mem_of_pos S hq b.pos)
    have hA_inv₀ : ∀ s ∈ S₀, ∀ x ∈ A, (s : ℕ) • x ∈ A := fun s hs ↦ hA_inv s (hS₀_le hs)
    let Aacc : Set UnitAddCircle := {x : UnitAddCircle | AccPt x (𝓟 A)}
    have hAacc_sub : Aacc ⊆ A := fun x hx ↦
      hA_closed.closure_subset (mem_closure_iff_clusterPt.mpr
        ((accPt_iff_clusterPt.mp hx).mono inf_le_right))
    have hAacc_ne : Aacc.Nonempty := hA_inf.exists_accPt_principal
    have hAacc_closed : IsClosed Aacc := isClosed_derivedSet_unitAddCircle A
    have hAacc_inv : ∀ s ∈ S₀, ∀ x ∈ Aacc, (s : ℕ) • x ∈ Aacc := fun s hs x hx ↦
      accPt_nsmul_of_accPt s.pos (hA_inv₀ s hs) hx
    obtain ⟨M, hMAacc, hM_ne, hM_closed, hM_inv, hM_min⟩ :=
      exists_minimal_closed_mul_invariant S₀ hAacc_ne hAacc_closed hAacc_inv
    rcases finite_or_eq_univ_of_minimal_mulGenPNat hpq hM_ne hM_closed hM_inv hM_min with
      hM_fin | hM_univ
    · obtain ⟨x₀, hx₀M⟩ := hM_ne
      have hx₀_acc : AccPt x₀ (𝓟 A) := hMAacc hx₀M
      obtain ⟨s₁, hs₁_mem, s₂, hs₂_mem, hs₁₂_ind⟩ := Subsemigroup.isNonLacunary_mulGenPNat hpq
      obtain ⟨k₁, hk₁_pos, hk₁_fix⟩ :=
        exists_pow_fix_of_minimal_finite hM_fin hM_inv hM_min hs₁_mem hx₀M
      obtain ⟨k₂, hk₂_pos, hk₂_fix⟩ :=
        exists_pow_fix_of_minimal_finite hM_fin hM_inv hM_min hs₂_mem hx₀M
      let Sfix : Subsemigroup ℕ+ :=
        { carrier := {s ∈ S₀ | (s : ℕ) • x₀ = x₀}
          mul_mem' := by
            rintro a b ⟨ha, hafix⟩ ⟨hb, hbfix⟩
            exact ⟨S₀.mul_mem ha hb, by rw [PNat.mul_coe, mul_smul, hbfix, hafix]⟩ }
      have hSfix_nl : Sfix.IsNonLacunary :=
        ⟨s₁ ^ k₁, ⟨Subsemigroup.pnat_pow_mem_of_pos S₀ hs₁_mem hk₁_pos, by
            simpa [PNat.pow_coe] using hk₁_fix⟩,
          s₂ ^ k₂, ⟨Subsemigroup.pnat_pow_mem_of_pos S₀ hs₂_mem hk₂_pos, by
            simpa [PNat.pow_coe] using hk₂_fix⟩,
          by simpa [PNat.pow_coe] using hs₁₂_ind.pow_left_right hk₁_pos hk₂_pos⟩
      let B : Set UnitAddCircle := {z : UnitAddCircle | z + x₀ ∈ A}
      have hB_closed : IsClosed B := hA_closed.preimage (continuous_id.add continuous_const)
      have hB_inv : ∀ s ∈ Sfix, ∀ z ∈ B, (s : ℕ) • z ∈ B := by
        rintro s ⟨hsS₀, hsfix⟩ z hz
        change (s : ℕ) • z + x₀ ∈ A
        rw [← hsfix, ← smul_add]
        exact hA_inv₀ s hsS₀ (z + x₀) hz
      have h0_cl : (0 : UnitAddCircle) ∈ closure (B \ {0}) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨y, ⟨hyb, hyA⟩, hyx⟩ :=
          accPt_iff_nhds.mp hx₀_acc (Metric.ball x₀ ε) (Metric.ball_mem_nhds x₀ hε)
        refine ⟨y - x₀, ⟨by simpa [B] using hyA, sub_ne_zero.mpr hyx⟩, ?_⟩
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hyb
      have hB_univ : B = Set.univ :=
        eq_univ_of_isClosed_mul_invariant_of_zero_mem_closure hSfix_nl hB_closed hB_inv h0_cl
      ext y
      simp only [Set.mem_univ, iff_true]
      have hyB : y - x₀ ∈ B := hB_univ ▸ Set.mem_univ _
      simpa [B] using hyB
    · exact Set.eq_univ_of_univ_subset (hM_univ ▸ hMAacc.trans hAacc_sub)

/-- **Furstenberg's orbit density theorem**: for any non-lacunary subsemigroup `S : Subsemigroup ℕ+`
and any irrational `α : ℝ`, the set `{((s * α : ℝ) : UnitAddCircle) | s ∈ S}` is dense in
`UnitAddCircle`. -/
theorem dense_mul_of_isNonLacunary_of_irrational {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {α : ℝ} (hα : Irrational α) :
    Dense {x : UnitAddCircle | ∃ s ∈ S, x = (((s : ℕ) : ℝ) * α : UnitAddCircle)} := by
  let O : Set UnitAddCircle :=
    {x : UnitAddCircle | ∃ s ∈ S, x = (((s : ℕ) : ℝ) * α : UnitAddCircle)}
  rw [dense_iff_closure_eq]
  have hcl_inv : ∀ s ∈ S, ∀ x ∈ closure O, (s : ℕ) • x ∈ closure O := by
    intro s hs x hx
    have hcont : Continuous (fun z : UnitAddCircle ↦ (s : ℕ) • z) :=
      continuous_nsmul_unitAddCircle (s : ℕ)
    have hsub : (fun z : UnitAddCircle ↦ (s : ℕ) • z) '' O ⊆ O := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨s * t, S.mul_mem hs ht, ?_⟩
      simp only [PNat.mul_coe, Nat.cast_mul, addCircle_coe_mul_eq_nsmul]
      rw [← addCircle_coe_mul_eq_nsmul, ← addCircle_coe_mul_eq_nsmul]
      congr 1; ring
    exact Set.mem_of_subset_of_mem (closure_mono hsub)
      (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)
  rcases eq_univ_or_finite_of_isClosed_mul_invariant hS isClosed_closure hcl_inv with
    huniv | ⟨_, hrat⟩
  · exact huniv
  · obtain ⟨p, hp, _, _, _⟩ := hS
    have hmem : (((p : ℕ) : ℝ) * α : UnitAddCircle) ∈ closure O :=
      subset_closure ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hrat _ hmem
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hq
    obtain ⟨k, hk⟩ := hq
    rw [zsmul_one] at hk
    have hpR : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
    have hα_rat : α = (((q + k) / (p : ℚ) : ℚ) : ℝ) := by
      push_cast; rw [eq_div_iff hpR, mul_comm]; linarith
    exact (hα ⟨(q + k) / (p : ℚ), hα_rat.symm⟩).elim

/-- Every nonempty closed `S`-invariant subset `A ⊆ UnitAddCircle` (for non-lacunary `S`) contains
a rational point `((a / c : ℝ) : UnitAddCircle)` whose positive denominator `c : ℕ+` is coprime to
every element of `S`. -/
theorem exists_rat_coprime_mem_of_isClosed_mul_invariant {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {A : Set UnitAddCircle} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (s : ℕ) • x ∈ A) :
    ∃ (a : ℤ) (c : ℕ+),
      (∀ s ∈ S, Nat.Coprime (c : ℕ) (s : ℕ)) ∧ (((a : ℝ) / (c : ℕ) : ℝ) : UnitAddCircle) ∈ A := by
  obtain ⟨M, hMA, hM_ne, hM_closed, hM_inv, hM_min⟩ :=
    exists_minimal_closed_mul_invariant S hA_ne hA_closed hA_inv
  rcases eq_univ_or_finite_of_isClosed_mul_invariant hS hM_closed hM_inv with
    hM_univ | ⟨hM_fin, hM_rat⟩
  · refine ⟨0, 1, fun s _ ↦ Nat.coprime_one_left _, ?_⟩
    exact hMA (hM_univ ▸ Set.mem_univ _)
  · obtain ⟨x₀, hx₀M⟩ := hM_ne
    obtain ⟨q, hq⟩ := hM_rat x₀ hx₀M
    let c : ℕ+ := ⟨q.den, q.den_pos⟩
    have hord : addOrderOf x₀ = (c : ℕ) := by rw [hq]; exact addOrderOf_ratCast_unitAddCircle q
    refine ⟨q.num, c, fun s hs ↦ ?_, ?_⟩
    · obtain ⟨k, hk_pos, hpow_eq⟩ :=
        exists_pow_fix_of_minimal_finite hM_fin hM_inv hM_min hs hx₀M
      have hdvd : (c : ℕ) ∣ (s : ℕ) ^ k - 1 := by
        rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero]
        have hpos : 1 ≤ (s : ℕ) ^ k := Nat.one_le_pow _ _ s.pos
        have hadd : ((s : ℕ) ^ k - 1 + 1) • x₀ = 1 • x₀ := by
          rw [Nat.sub_add_cancel hpos, one_smul]; exact hpow_eq
        rw [add_nsmul] at hadd
        exact add_right_cancel (b := x₀) (by simpa using hadd)
      have hcop_pow : Nat.Coprime (c : ℕ) ((s : ℕ) ^ k) := by
        obtain ⟨t, ht⟩ := hdvd
        have hpos : 1 ≤ (s : ℕ) ^ k := Nat.one_le_pow _ _ s.pos
        have heq : (s : ℕ) ^ k = (c : ℕ) * t + 1 := by omega
        rw [heq, Nat.coprime_mul_left_add_right]
        exact Nat.coprime_one_right _
      exact (Nat.coprime_pow_right_iff hk_pos (c : ℕ) (s : ℕ)).mp hcop_pow
    · have hcast : (((q.num : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle) = x₀ := by
        rw [hq]; congr 1
        exact_mod_cast (Rat.num_div_den q)
      rw [hcast]; exact hMA hx₀M

end UnitAddCircle
