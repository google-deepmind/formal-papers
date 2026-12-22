module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Hall Matchings, Progression Reductions, and Interval Coprime Partner Bounds

This module develops the combinatorial and elementary number-theoretic foundations for coprime
matchings between $\{1, 3, \dots, 2n - 1\}$ and $n$-term arithmetic progressions $\{a + r b :
0 \le r < n\}$:
* a sorted-degree threshold criterion (`Fintype.exists_equiv_of_card_filter_ge`,
  `Nat.exists_perm_fin_of_card_filter_ge`) deducing a perfect bipartite matching from Hall's
  marriage theorem whenever at least $m + 1$ left vertices have partner count at least $n - m$ for
  every $0 \le m < n$;
* a Chinese Remainder Theorem reduction (`Int.exists_perm_isCoprime_odd_add_mul_of_shift`) from
  unit-step intervals $\{a + r : 0 \le r < n\}$ to general arithmetic progressions
  $\{a + r b : 0 \le r < n\}$ when no odd prime $p \le 2n - 1$ divides both $a$ and $b$, together
  with sharpness and positive witnesses at $n = 2$
  (`Int.not_exists_perm_isCoprime_odd_add_mul_two_three_three`,
  `Int.exists_perm_isCoprime_odd_add_mul_two_one_three`);
* exact floor/ceiling multiplicity bounds (`Int.intervalDivCount`,
  `Int.div_le_intervalDivCount_and_le`) and shift-uniform union and Möbius--Euler coprime partner
  lower bounds (`Nat.primeCeilSum`, `Nat.coprimeUnionLB`, `Nat.coprimeMoebiusLB`,
  `Nat.coprimeIntervalLB`, `Nat.coprimeIntervalLB_le_card_filter_isCoprime`,
  `Int.exists_perm_isCoprime_odd_add_of_threshold`).

## Main declarations

- `Fintype.exists_equiv_of_card_filter_ge`, `Nat.exists_perm_fin_of_card_filter_ge`
- `Int.isCoprime_natCast_left_iff`, `Int.exists_perm_isCoprime_odd_add_mul_of_shift`
- `Int.not_exists_perm_isCoprime_odd_add_mul_two_three_three`,
  `Int.exists_perm_isCoprime_odd_add_mul_two_one_three`
- `Int.intervalDivCount`, `Int.div_le_intervalDivCount_and_le`
- `Nat.primeCeilSum`, `Nat.coprimeUnionLB`, `Nat.coprimeMoebiusLB`, `Nat.coprimeIntervalLB`
- `Nat.coprimeUnionLB_le_card_filter_isCoprime`, `Nat.coprimeMoebiusLB_le_card_filter_isCoprime`,
  `Nat.coprimeIntervalLB_le_card_filter_isCoprime`,
  `Int.exists_perm_isCoprime_odd_add_of_threshold`

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### Bipartite Threshold Criterion from Hall's Marriage Theorem -/

namespace Fintype

/-- If `α` and `β` are finite types of the same cardinality `n`, `lb x` bounds from below the
number of `R`-partners of each `x : α`, and for every `m < n` at least `m + 1` elements `x : α`
satisfy `n - m ≤ lb x`, then there exists an equivalence `e : α ≃ β` with `R x (e x)` for all
`x : α`. -/
theorem exists_equiv_of_card_filter_ge {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (R : α → β → Prop) [DecidableRel R]
    (lb : α → ℕ) (hlb : ∀ x : α, lb x ≤ (Finset.univ.filter (R x)).card)
    (hm : ∀ m < n, m + 1 ≤ (Finset.univ.filter (fun x ↦ n - m ≤ lb x)).card) :
    ∃ e : α ≃ β, ∀ x : α, R x (e x) := by
  classical
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion (fun x ↦ Finset.univ.filter (R x))).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hs_pos : 1 ≤ s.card := Finset.one_le_card.mpr hne
      have hs_le : s.card ≤ n := hα ▸ s.card_le_univ
      set k := s.card
      let U : Finset α := Finset.univ.filter (fun x ↦ k ≤ lb x)
      have hU : n - k + 1 ≤ U.card := by
        simpa [U, Nat.sub_sub_self hs_le] using hm (n - k) (by omega)
      have hunion_le : (s ∪ U).card ≤ n := hα ▸ (s ∪ U).card_le_univ
      have hinter_pos : 0 < (s ∩ U).card := by
        have hiu := Finset.card_union_add_card_inter s U
        omega
      rcases Finset.card_pos.mp hinter_pos with ⟨x₀, hx₀⟩
      rcases Finset.mem_inter.mp hx₀ with ⟨hx₀s, hx₀U⟩
      have hk_lb : k ≤ lb x₀ := (Finset.mem_filter.mp hx₀U).2
      refine (hk_lb.trans (hlb x₀)).trans (Finset.card_le_card fun y hy ↦ ?_)
      exact Finset.mem_biUnion.mpr ⟨x₀, hx₀s, hy⟩
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : α ↦ Finset.univ.filter (R x))).mp hhall with ⟨f, hfinj, hmem⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hα.trans hβ.symm⟩
  exact ⟨Equiv.ofBijective f hbij, fun x ↦ (Finset.mem_filter.mp (hmem x)).2⟩

end Fintype

namespace Nat

/-- Permutation specialization of `Fintype.exists_equiv_of_card_filter_ge` on `Fin n`: if
`lb i` bounds from below the number of `r < n` satisfying `R i r` for each `i < n`, and at least
`m + 1` indices `i < n` satisfy `n - m ≤ lb i` for every `m < n`, then there exists a permutation
`σ : Equiv.Perm (Fin n)` with `R i.val (σ i).val` for all `i : Fin n`. -/
theorem exists_perm_fin_of_card_filter_ge {n : ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R]
    (lb : ℕ → ℕ) (hlb : ∀ i < n, lb i ≤ ((Finset.range n).filter (R i)).card)
    (hm : ∀ m < n, m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ lb i)).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, R i.val (σ i).val := by
  have hcard_range (P : ℕ → Prop) [DecidablePred P] :
      ((Finset.range n).filter P).card = (Finset.univ.filter (fun i : Fin n ↦ P i.val)).card := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hk, hP⟩ ↦ ⟨⟨k, hk⟩, hP, rfl⟩, fun ⟨i, hP, hi⟩ ↦ ⟨hi ▸ i.isLt, hi ▸ hP⟩⟩
  refine Fintype.exists_equiv_of_card_filter_ge (Fintype.card_fin n) (Fintype.card_fin n)
    (fun i j : Fin n ↦ R i.val j.val) (fun i : Fin n ↦ lb i.val) (fun i ↦ ?_) (fun m hmn ↦ ?_)
  · rw [← hcard_range (R i.val)]
    exact hlb i.val i.isLt
  · rw [← hcard_range (fun i ↦ n - m ≤ lb i)]
    exact hm m hmn

end Nat

/-! ### Prime Characterization of Coprimality and Chinese Remainder Progression Reduction -/

namespace Int

/-- For any natural number `m` and integer `z`, `(m : ℤ)` and `z` are coprime if and only if no
prime factor `p` of `m` divides `z` in `ℤ`. -/
theorem isCoprime_natCast_left_iff (m : ℕ) (z : ℤ) :
    IsCoprime (m : ℤ) z ↔ ∀ p : ℕ, p.Prime → p ∣ m → ¬ ((p : ℤ) ∣ z) := by
  refine ⟨fun hcop p hp hpm hpz ↦ ?_, fun hno ↦ ?_⟩
  · have hu : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hpm) hpz
    rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> [have := hp.ne_one; skip] <;> omega
  · have hg1 : Int.gcd (m : ℤ) z = 1 := by
      by_contra hg_ne
      set g := Int.gcd (m : ℤ) z
      have hgm : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (m : ℤ) z)
      have hp : g.minFac.Prime := Nat.minFac_prime hg_ne
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpz : (g.minFac : ℤ) ∣ z :=
        (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_right (m : ℤ) z)
      exact hno g.minFac hp (hpg.trans hgm) hpz
    refine ⟨Int.gcdA (m : ℤ) z, Int.gcdB (m : ℤ) z, ?_⟩
    have hab := Int.gcd_eq_gcd_ab (m : ℤ) z
    rw [hg1, Nat.cast_one] at hab
    linarith

/-- Finite Chinese Remainder Theorem over a set `S` of distinct natural primes: for any target
assignment `c : ℕ → ℤ`, there exists `A : ℤ` with `(p : ℤ) ∣ A - c p` for every `p ∈ S`. -/
private lemma exists_forall_dvd_sub_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℤ) : ∃ A : ℤ, ∀ p ∈ S, (p : ℤ) ∣ A - c p := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons q s hqs ih =>
    have hq : q.Prime := hS q (Finset.mem_cons_self q s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hS p (Finset.mem_cons_of_mem hp)
    rcases ih hs with ⟨A₀, hA₀⟩
    set M : ℕ := ∏ p ∈ s, p
    have hcop : IsCoprime (M : ℤ) (q : ℤ) := by
      rw [isCoprime_natCast_left_iff M (q : ℤ)]
      intro p hp hpM hpq
      rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hpM with ⟨r, hr, hpr⟩
      have hpeq : p = r := ((Nat.dvd_prime (hs r hr)).mp hpr).resolve_left hp.ne_one
      have hqp : p ∣ q := Int.natCast_dvd_natCast.mp hpq
      have hpq_eq : p = q := ((Nat.dvd_prime hq).mp hqp).resolve_left hp.ne_one
      exact hqs (hpq_eq ▸ hpeq ▸ hr)
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨A₀ + u * (M : ℤ) * (c q - A₀), fun p hp ↦ ?_⟩
    rcases Finset.mem_cons.mp hp with rfl | hps
    · refine ⟨-v * (c p - A₀), ?_⟩
      have h1 : u * (M : ℤ) - 1 = -(v * (p : ℤ)) := by linarith
      calc A₀ + u * (M : ℤ) * (c p - A₀) - c p
          = (u * (M : ℤ) - 1) * (c p - A₀) := by ring
        _ = (-(v * (p : ℤ))) * (c p - A₀) := by rw [h1]
        _ = (p : ℤ) * (-v * (c p - A₀)) := by ring
    · have hpM : (p : ℤ) ∣ (M : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem id hps)
      have h1 : (p : ℤ) ∣ A₀ - c p := hA₀ p hps
      have h2 : (p : ℤ) ∣ u * (M : ℤ) * (c q - A₀) :=
        (hpM.mul_left u).mul_right (c q - A₀)
      have heq : A₀ + u * (M : ℤ) * (c q - A₀) - c p =
          (A₀ - c p) + u * (M : ℤ) * (c q - A₀) := by ring
      rw [heq]
      exact dvd_add h1 h2

/-- Chinese Remainder Theorem reduction from unit-step shift matchings to general arithmetic
progressions: if no odd prime `p ≤ 2n - 1` divides both `a` and `b`, and every integer shift `A`
admits a coprime permutation between `{1, 3, ..., 2n - 1}` and `{A + r : 0 ≤ r < n}`, then
`{a + r * b : 0 ≤ r < n}` also admits a coprime permutation with `{1, 3, ..., 2n - 1}`. -/
theorem exists_perm_isCoprime_odd_add_mul_of_shift {n : ℕ} (a b : ℤ)
    (h : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ≤ 2 * (n : ℤ) - 1 → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b))
    (hshift : ∀ A : ℤ, ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (A + (σ i).val)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (a + (σ i).val * b) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
  let P_odd : Finset ℕ := (Finset.range (2 * n)).filter (fun p : ℕ ↦ p.Prime ∧ Odd p)
  have hcop_bp : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ b) → IsCoprime b (p : ℤ) := by
    intro p hp hndvd
    exact ((isCoprime_natCast_left_iff p b).mpr fun q hq hqp hqb ↦
      hndvd ((((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one) ▸ hqb)).symm
  let c : ℕ → ℤ := fun p ↦
    if hpr : p.Prime then
      if hdiv : (p : ℤ) ∣ b then 0
      else (hcop_bp p hpr hdiv).choose * a
    else 0
  have hc_spec : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ b) → (p : ℤ) ∣ c p * b - a := by
    intro p hp hndvd
    have hbez := (hcop_bp p hp hndvd).choose_spec
    set u := (hcop_bp p hp hndvd).choose
    rcases hbez with ⟨v, huv⟩
    have hcp : c p = u * a := by simp [c, hp, hndvd, u]
    have h1 : u * b - 1 = -(v * (p : ℤ)) := by linarith
    rw [hcp]
    refine ⟨-v * a, ?_⟩
    calc u * a * b - a = (u * b - 1) * a := by ring
      _ = (-(v * (p : ℤ))) * a := by rw [h1]
      _ = (p : ℤ) * (-v * a) := by ring
  rcases exists_forall_dvd_sub_of_primes P_odd
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) c with ⟨A, hA⟩
  rcases hshift A with ⟨σ, hσ⟩
  refine ⟨σ, fun i ↦ ?_⟩
  rw [isCoprime_natCast_left_iff (2 * i.val + 1)]
  intro p hp hpdvd hp_ap
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · omega
    · exact hodd
  have hp_lt : p < 2 * n := by
    have hle : p ≤ 2 * i.val + 1 := Nat.le_of_dvd (by omega) hpdvd
    omega
  have hp_le_z : (p : ℤ) ≤ 2 * (n : ℤ) - 1 := by omega
  have hp_mem : p ∈ P_odd := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp, hp_odd⟩
  by_cases hpb : (p : ℤ) ∣ b
  · have hpa : (p : ℤ) ∣ a := by
      have hrb : (p : ℤ) ∣ ((σ i).val : ℤ) * b := hpb.mul_left _
      simpa using dvd_sub hp_ap hrb
    exact h p hp hp_odd hp_le_z ⟨hpa, hpb⟩
  · have hAc : (p : ℤ) ∣ A - c p := hA p hp_mem
    have hcb : (p : ℤ) ∣ c p * b - a := hc_spec p hp hpb
    have hdiff : (p : ℤ) ∣ (A + (σ i).val) * b - (a + (σ i).val * b) := by
      have heq : (A + (σ i).val) * b - (a + (σ i).val * b) =
          (A - c p) * b + (c p * b - a) := by ring
      rw [heq]
      exact dvd_add (hAc.mul_right b) hcb
    have hmul_dvd : (p : ℤ) ∣ (A + (σ i).val) * b := by
      simpa using dvd_add hdiff hp_ap
    have hA_dvd : (p : ℤ) ∣ A + (σ i).val :=
      (hcop_bp p hp hpb).symm.dvd_of_dvd_mul_right hmul_dvd
    exact (isCoprime_natCast_left_iff (2 * i.val + 1) (A + (σ i).val)).mp
      (hσ i) p hp hpdvd hA_dvd

/-! ### Sharpness and Positive Benchmark Witnesses -/

/-- Hypothesis-sharpness witness at `n = 2, a = 3, b = 3` (which share the odd prime
`3 ≤ 2 * 2 - 1`): no permutation `σ` of `Fin 2` makes `2 * i + 1` coprime to `3 + 3 * σ(i)` for
every `i : Fin 2`. -/
theorem not_exists_perm_isCoprime_odd_add_mul_two_three_three :
    ¬ ∃ σ : Equiv.Perm (Fin 2),
      ∀ i : Fin 2, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (3 + (σ i).val * 3) := by
  rintro ⟨σ, hσ⟩
  have h1 := hσ ⟨1, by decide⟩
  have hdvd_l : (3 : ℤ) ∣ ((2 * (1 : ℕ) + 1 : ℕ) : ℤ) := by norm_num
  have hdvd_r : (3 : ℤ) ∣ 3 + ((σ ⟨1, by decide⟩).val : ℤ) * 3 :=
    ⟨1 + ((σ ⟨1, by decide⟩).val : ℤ), by ring⟩
  have hu : IsUnit (3 : ℤ) := h1.isUnit_of_dvd' hdvd_l hdvd_r
  rcases Int.isUnit_iff.mp hu with h3 | hm3 <;> omega

/-- Positive witness at `n = 2, a = 1, b = 3`: although `3 ∣ b`, `3` does not divide `a = 1`, and
the identity permutation pairs `(1, 1)` and `(3, 4)` coprimely. -/
theorem exists_perm_isCoprime_odd_add_mul_two_one_three :
    ∃ σ : Equiv.Perm (Fin 2),
      ∀ i : Fin 2, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (1 + (σ i).val * 3) := by
  refine ⟨Equiv.refl (Fin 2), fun i ↦ ?_⟩
  fin_cases i
  · exact isCoprime_one_left
  · exact ⟨-1, 1, by norm_num⟩

/-! ### Interval Multiplicity Bounds -/

/-- Number of indices `0 ≤ r < n` such that `(e : ℤ)` divides `a + r`. -/
def intervalDivCount (a : ℤ) (n e : ℕ) : ℕ :=
  ((Finset.range n).filter (fun r : ℕ ↦ (e : ℤ) ∣ a + r)).card

/-- Definitional formula for `Int.intervalDivCount`. -/
lemma intervalDivCount_def (a : ℤ) (n e : ℕ) :
    intervalDivCount a n e = ((Finset.range n).filter (fun r : ℕ ↦ (e : ℤ) ∣ a + r)).card := by rfl

/-- On an empty interval `n = 0`, `Int.intervalDivCount` vanishes. -/
@[simp, grind =] lemma intervalDivCount_zero (a : ℤ) (e : ℕ) : intervalDivCount a 0 e = 0 := by
  simp [intervalDivCount_def]

/-- For modulus `e = 1`, every integer in `{a + r : 0 ≤ r < n}` is divisible by `1`. -/
@[simp, grind =] lemma intervalDivCount_one (a : ℤ) (n : ℕ) : intervalDivCount a n 1 = n := by
  simp [intervalDivCount_def]

/-- In any block of `n` consecutive integers `{a + r : 0 ≤ r < n}` and any positive modulus
`e ≥ 1`, the number of multiples of `e` lies between `n / e` and `(n + e - 1) / e`. -/
theorem div_le_intervalDivCount_and_le (a : ℤ) (n : ℕ) {e : ℕ} (he : 1 ≤ e) :
    n / e ≤ intervalDivCount a n e ∧ intervalDivCount a n e ≤ (n + e - 1) / e := by
  have he_z : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
  set S := (Finset.range n).filter (fun r : ℕ ↦ (e : ℤ) ∣ a + r)
  constructor
  · let f : ℕ → ℕ := fun k ↦ k * e + ((-a - (k : ℤ) * (e : ℤ)) % (e : ℤ)).toNat
    have hf_mem : ∀ k ∈ Finset.range (n / e), f k ∈ S := by
      intro k hk
      have hk_lt : k < n / e := Finset.mem_range.mp hk
      set rem : ℤ := (-a - (k : ℤ) * (e : ℤ)) % (e : ℤ)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ he_z.ne'
      have hrem_lt : rem < (e : ℤ) := Int.emod_lt_of_pos _ he_z
      have htoNat_lt : rem.toNat < e := by omega
      have hqe : (n / e) * e ≤ n := Nat.div_mul_le_self n e
      have hfk_lt : f k < n := by
        have h1 : k * e + rem.toNat < (k + 1) * e := by
          rw [Nat.succ_mul]
          omega
        have h2 : (k + 1) * e ≤ (n / e) * e := Nat.mul_le_mul_right e (by omega)
        exact lt_of_lt_of_le h1 (h2.trans hqe)
      have hdvd : (e : ℤ) ∣ a + (f k : ℕ) := by
        have hcast : ((f k : ℕ) : ℤ) = (k : ℤ) * (e : ℤ) + rem := by
          dsimp only [f]
          push_cast
          rw [Int.toNat_of_nonneg hrem_nn]
        rw [hcast]
        have hdiv_mod := Int.emod_add_mul_ediv (-a - (k : ℤ) * (e : ℤ)) (e : ℤ)
        refine ⟨-((-a - (k : ℤ) * (e : ℤ)) / (e : ℤ)), ?_⟩
        dsimp only [rem] at hdiv_mod ⊢
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfk_lt, hdvd⟩
    have hf_inj : Set.InjOn f (Finset.range (n / e)) := by
      intro k₁ _ k₂ _ hfeq
      have h1 : ((-a - (k₁ : ℤ) * (e : ℤ)) % (e : ℤ)).toNat < e := by
        have := Int.emod_nonneg (-a - (k₁ : ℤ) * (e : ℤ)) he_z.ne'
        have := Int.emod_lt_of_pos (-a - (k₁ : ℤ) * (e : ℤ)) he_z
        omega
      have h2 : ((-a - (k₂ : ℤ) * (e : ℤ)) % (e : ℤ)).toNat < e := by
        have := Int.emod_nonneg (-a - (k₂ : ℤ) * (e : ℤ)) he_z.ne'
        have := Int.emod_lt_of_pos (-a - (k₂ : ℤ) * (e : ℤ)) he_z
        omega
      have hd1 : f k₁ / e = k₁ := by
        dsimp only [f]
        rw [mul_comm k₁ e, Nat.mul_add_div he, Nat.div_eq_of_lt h1, add_zero]
      have hd2 : f k₂ / e = k₂ := by
        dsimp only [f]
        rw [mul_comm k₂ e, Nat.mul_add_div he, Nat.div_eq_of_lt h2, add_zero]
      rw [← hd1, ← hd2, hfeq]
    simpa [intervalDivCount_def, S] using Finset.card_le_card_of_injOn f hf_mem hf_inj
  · rcases S.eq_empty_or_nonempty with hSe | hSne
    · simp [intervalDivCount_def, S, hSe]
    · set r₀ := S.min' hSne
      have hr₀_mem : r₀ ∈ S := S.min'_mem hSne
      rcases Finset.mem_filter.mp hr₀_mem with ⟨hr₀_lt, hr₀_dvd⟩
      have hn_pos : 1 ≤ n := by
        have := Finset.mem_range.mp hr₀_lt
        omega
      let g : ℕ → ℕ := fun r ↦ (r - r₀) / e
      have hg_mem : ∀ r ∈ S, g r ∈ Finset.range ((n + e - 1) / e) := by
        intro r hr
        have hr₀_le : r₀ ≤ r := S.min'_le r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_lt_range, _⟩
        have hr_lt : r < n := Finset.mem_range.mp hr_lt_range
        have hmul_le : (g r + 1) * e ≤ n + e - 1 := by
          have hle : g r * e ≤ r - r₀ := Nat.div_mul_le_self (r - r₀) e
          rw [Nat.succ_mul]
          omega
        exact Finset.mem_range.mpr
          (Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le he).mpr hmul_le))
      have hg_inj : Set.InjOn g S := by
        intro r₁ hr₁ r₂ hr₂ hgeq
        have hle₁ : r₀ ≤ r₁ := S.min'_le r₁ hr₁
        have hle₂ : r₀ ≤ r₂ := S.min'_le r₂ hr₂
        have hd₁ : e ∣ r₁ - r₀ := by
          have hsub : (e : ℤ) ∣ (a + (r₁ : ℤ)) - (a + (r₀ : ℤ)) :=
            dvd_sub (Finset.mem_filter.mp hr₁).2 hr₀_dvd
          have heq : (a + (r₁ : ℤ)) - (a + (r₀ : ℤ)) = ((r₁ - r₀ : ℕ) : ℤ) := by omega
          exact Int.natCast_dvd_natCast.mp (heq ▸ hsub)
        have hd₂ : e ∣ r₂ - r₀ := by
          have hsub : (e : ℤ) ∣ (a + (r₂ : ℤ)) - (a + (r₀ : ℤ)) :=
            dvd_sub (Finset.mem_filter.mp hr₂).2 hr₀_dvd
          have heq : (a + (r₂ : ℤ)) - (a + (r₀ : ℤ)) = ((r₂ - r₀ : ℕ) : ℤ) := by omega
          exact Int.natCast_dvd_natCast.mp (heq ▸ hsub)
        dsimp only [g] at hgeq
        have heq_sub : r₁ - r₀ = r₂ - r₀ := by
          rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, hgeq]
        omega
      simpa [intervalDivCount_def, S] using Finset.card_le_card_of_injOn g hg_mem hg_inj

end Int

/-! ### Union, Möbius–Euler, and Combined Coprime Partner Lower Bounds -/

namespace Nat

/-- Sum $\sum_{p \in d.\mathrm{primeFactors}} \lfloor (n + p - 1) / p \rfloor$ bounding the union
of multiples of prime factors of $d$ across any block of $n$ consecutive integers. -/
def primeCeilSum (n d : ℕ) : ℕ :=
  ∑ p ∈ d.primeFactors, (n + p - 1) / p

/-- Definitional formula for `Nat.primeCeilSum`. -/
lemma primeCeilSum_def (n d : ℕ) :
    primeCeilSum n d = ∑ p ∈ d.primeFactors, (n + p - 1) / p := by rfl

/-- At `d = 0`, `Nat.primeCeilSum` vanishes. -/
@[simp, grind =] lemma primeCeilSum_zero (n : ℕ) : primeCeilSum n 0 = 0 := by
  simp [primeCeilSum_def]

/-- At `d = 1`, `Nat.primeCeilSum` vanishes. -/
@[simp, grind =] lemma primeCeilSum_one (n : ℕ) : primeCeilSum n 1 = 0 := by
  simp [primeCeilSum_def]

/-- At a prime `p`, `Nat.primeCeilSum n p` equals `(n + p - 1) / p`. -/
@[simp, grind =] lemma primeCeilSum_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    primeCeilSum n p = (n + p - 1) / p := by
  simp [primeCeilSum_def, hp.primeFactors]

/-- Union-bound lower estimate $b_1(n, d) := n - \sum_{p \mid d} \lfloor (n + p - 1) / p \rfloor$
on the number of integers in $\{a + r : 0 \le r < n\}$ coprime to $d$. -/
def coprimeUnionLB (n d : ℕ) : ℕ :=
  n - primeCeilSum n d

/-- Definitional formula for `Nat.coprimeUnionLB`. -/
lemma coprimeUnionLB_def (n d : ℕ) : coprimeUnionLB n d = n - primeCeilSum n d := by rfl

/-- On an empty interval `n = 0`, `Nat.coprimeUnionLB` vanishes. -/
@[simp, grind =] lemma coprimeUnionLB_zero_left (d : ℕ) : coprimeUnionLB 0 d = 0 := by
  simp [coprimeUnionLB_def]

/-- At `d = 1`, `Nat.coprimeUnionLB n 1` equals `n`. -/
@[simp, grind =] lemma coprimeUnionLB_one (n : ℕ) : coprimeUnionLB n 1 = n := by
  simp [coprimeUnionLB_def]

/-- Möbius--Euler lower estimate $b_2(n, d)$ on the number of integers in
$\{a + r : 0 \le r < n\}$ coprime to $d$: equal to $n$ at $d = 1$, and
$\lfloor n \varphi(R) / R \rfloor - (2^{\omega(d)} - 2)$ otherwise, where
$R = \prod_{p \mid d} p$. -/
def coprimeMoebiusLB (n d : ℕ) : ℕ :=
  if d = 1 then n
  else
    (n * (∏ p ∈ d.primeFactors, p).totient) / (∏ p ∈ d.primeFactors, p) -
      (2 ^ d.primeFactors.card - 2)

/-- Definitional formula for `Nat.coprimeMoebiusLB`. -/
lemma coprimeMoebiusLB_def (n d : ℕ) :
    coprimeMoebiusLB n d =
      if d = 1 then n
      else
        (n * (∏ p ∈ d.primeFactors, p).totient) / (∏ p ∈ d.primeFactors, p) -
          (2 ^ d.primeFactors.card - 2) := by rfl

/-- At `d = 1`, `Nat.coprimeMoebiusLB n 1` equals `n`. -/
@[simp, grind =] lemma coprimeMoebiusLB_one (n : ℕ) : coprimeMoebiusLB n 1 = n := by
  simp [coprimeMoebiusLB_def]

/-- Evaluation of `Nat.coprimeMoebiusLB n d` when `d ≠ 1`. -/
lemma coprimeMoebiusLB_of_ne_one (n : ℕ) {d : ℕ} (hd : d ≠ 1) :
    coprimeMoebiusLB n d =
      (n * (∏ p ∈ d.primeFactors, p).totient) / (∏ p ∈ d.primeFactors, p) -
        (2 ^ d.primeFactors.card - 2) := by
  simp [coprimeMoebiusLB_def, hd]

/-- Combined shift-independent coprime partner lower bound
$L(n, d) := \max(b_1(n, d), b_2(n, d))$. -/
def coprimeIntervalLB (n d : ℕ) : ℕ :=
  max (coprimeUnionLB n d) (coprimeMoebiusLB n d)

/-- Definitional formula for `Nat.coprimeIntervalLB`. -/
lemma coprimeIntervalLB_def (n d : ℕ) :
    coprimeIntervalLB n d = max (coprimeUnionLB n d) (coprimeMoebiusLB n d) := by rfl

/-- At `d = 1`, `Nat.coprimeIntervalLB n 1` equals `n`. -/
@[simp, grind =] lemma coprimeIntervalLB_one (n : ℕ) : coprimeIntervalLB n 1 = n := by
  simp [coprimeIntervalLB_def]

/-- `Nat.coprimeUnionLB` is bounded above by `Nat.coprimeIntervalLB`. -/
lemma coprimeUnionLB_le_coprimeIntervalLB (n d : ℕ) :
    coprimeUnionLB n d ≤ coprimeIntervalLB n d :=
  le_max_left _ _

/-- `Nat.coprimeMoebiusLB` is bounded above by `Nat.coprimeIntervalLB`. -/
lemma coprimeMoebiusLB_le_coprimeIntervalLB (n d : ℕ) :
    coprimeMoebiusLB n d ≤ coprimeIntervalLB n d :=
  le_max_right _ _

/-- Union-bound soundness: for every `d ≥ 1` and `a : ℤ`, at least `Nat.coprimeUnionLB n d`
indices `0 ≤ r < n` satisfy `IsCoprime (d : ℤ) (a + r)`. -/
theorem coprimeUnionLB_le_card_filter_isCoprime (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (a : ℤ)
    [DecidablePred (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))] :
    coprimeUnionLB n d ≤
      ((Finset.range n).filter (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))).card := by
  set C := (Finset.range n).filter (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))
  have hsub : Finset.range n \ C ⊆
      d.primeFactors.biUnion (fun p ↦ (Finset.range n).filter (fun r : ℕ ↦ (p : ℤ) ∣ a + r)) := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
    have hnot_cop : ¬ IsCoprime (d : ℤ) (a + r) := fun hc ↦
      hr_not (Finset.mem_filter.mpr ⟨hr_range, hc⟩)
    rw [Int.isCoprime_natCast_left_iff d] at hnot_cop
    push Not at hnot_cop
    rcases hnot_cop with ⟨p, hp, hpd, hpar⟩
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩,
      Finset.mem_filter.mpr ⟨hr_range, hpar⟩⟩
  have hcard_sdiff : (Finset.range n \ C).card = n - C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range]
  have hbi : (d.primeFactors.biUnion
      (fun p ↦ (Finset.range n).filter (fun r : ℕ ↦ (p : ℤ) ∣ a + r))).card ≤
      primeCeilSum n d := by
    refine Finset.card_biUnion_le.trans ?_
    rw [primeCeilSum_def]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    exact (Int.div_le_intervalDivCount_and_le a n (Nat.prime_of_mem_primeFactors hp).one_lt.le).2
  have hle : n - C.card ≤ primeCeilSum n d :=
    hcard_sdiff ▸ (Finset.card_le_card hsub).trans hbi
  rw [coprimeUnionLB_def]
  omega

/-- Squarefree product identity over `ℚ`: for a finite set `S` of primes with product `R`,
$\sum_{e \mid R} \mu(e) / e = \varphi(R) / R$ and $|R.\mathrm{divisors}| = 2^{|S|}$. -/
private lemma sum_divisors_moebius_div_eq_totient_div {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors.card = 2 ^ S.card ∧
      (∑ e ∈ (∏ p ∈ S, p).divisors, (ArithmeticFunction.moebius e : ℚ) / (e : ℚ)) =
        (((∏ p ∈ S, p).totient : ℕ) : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    rcases ih hs with ⟨hcard_s, hsum_s⟩
    set R₀ := ∏ q ∈ s, q
    have hcop : Nat.Coprime p R₀ := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd with ⟨q, hq, hpq⟩
      exact hps ((((Nat.dvd_prime (hs q hq)).mp hpq).resolve_left hp.ne_one) ▸ hq)
    rw [Finset.prod_cons, Finset.card_cons]
    have hdiv_mul : (p * R₀).divisors =
        R₀.divisors ∪ R₀.divisors.map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩ := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨hd, hne⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hR0_ne : R₀ ≠ 0 := right_ne_zero_of_mul hne
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨k, rfl⟩
          have hkR : k ∣ R₀ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
          exact Or.inr ⟨k, ⟨hkR, hR0_ne⟩, rfl⟩
        · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hR0_ne⟩
      · rcases h with ⟨hd, hR0_ne⟩ | ⟨k, ⟨hk, hR0_ne⟩, rfl⟩
        · exact ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero hR0_ne⟩
        · exact ⟨Nat.mul_dvd_mul_left p hk, mul_ne_zero hp.ne_zero hR0_ne⟩
    have hdisj : Disjoint R₀.divisors
        (R₀.divisors.map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩) := by
      refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ ?_
      rcases Finset.mem_map.mp hd2 with ⟨k, _, hpk⟩
      have hp_d : p ∣ d := ⟨k, hpk.symm⟩
      exact (hp.coprime_iff_not_dvd.mp hcop) (hp_d.trans (Nat.dvd_of_mem_divisors hd1))
    constructor
    · rw [hdiv_mul, Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard_s]
      ring
    · rw [hdiv_mul, Finset.sum_union hdisj, Finset.sum_map]
      dsimp only [Function.Embedding.coeFn_mk]
      have hmap_eq : (∑ e ∈ R₀.divisors,
          (ArithmeticFunction.moebius (p * e) : ℚ) / ((p * e : ℕ) : ℚ)) =
          -(1 / (p : ℚ)) * ∑ e ∈ R₀.divisors, (ArithmeticFunction.moebius e : ℚ) / (e : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hcop_pe : Nat.Coprime p e := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pe,
          ArithmeticFunction.moebius_apply_prime hp]
        push_cast
        ring
      rw [hmap_eq]
      have hcomb : (∑ e ∈ R₀.divisors, (ArithmeticFunction.moebius e : ℚ) / (e : ℚ)) +
          -(1 / (p : ℚ)) * (∑ e ∈ R₀.divisors, (ArithmeticFunction.moebius e : ℚ) / (e : ℚ)) =
          (1 - 1 / (p : ℚ)) * ∑ e ∈ R₀.divisors, (ArithmeticFunction.moebius e : ℚ) / (e : ℚ) := by
        ring
      rw [hcomb, hsum_s, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_lt.le
      rw [Nat.cast_mul, Nat.cast_mul, hp1]
      field_simp
      rfl

/-- Möbius--Euler soundness: for every `d ≥ 1` and `a : ℤ`, at least `Nat.coprimeMoebiusLB n d`
indices `0 ≤ r < n` satisfy `IsCoprime (d : ℤ) (a + r)`. -/
theorem coprimeMoebiusLB_le_card_filter_isCoprime (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (a : ℤ)
    [DecidablePred (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))] :
    coprimeMoebiusLB n d ≤
      ((Finset.range n).filter (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))).card := by
  by_cases hd1 : d = 1
  · subst hd1
    simp [isCoprime_one_left]
  set C := (Finset.range n).filter (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))
  set R := ∏ p ∈ d.primeFactors, p
  have hpf_prime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hR_pos : 1 ≤ R := Finset.prod_pos fun p hp ↦ (hpf_prime p hp).pos
  have hmin_mem : d.minFac ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd1, Nat.minFac_dvd d, by omega⟩
  have hk_pos : 1 ≤ d.primeFactors.card := Finset.one_le_card.mpr ⟨d.minFac, hmin_mem⟩
  have hR_gt1 : 1 < R := by
    have hdvd : d.minFac ∣ R := Finset.dvd_prod_of_mem id hmin_mem
    exact lt_of_lt_of_le (Nat.minFac_prime hd1).one_lt (Nat.le_of_dvd hR_pos hdvd)
  have hcop_iff : ∀ r : ℕ, IsCoprime (d : ℤ) (a + r) ↔ Nat.gcd R (a + r).natAbs = 1 := by
    intro r
    rw [Int.isCoprime_natCast_left_iff d]
    have hR_pf : R.primeFactors = d.primeFactors := Nat.primeFactors_prod hpf_prime
    refine ⟨fun hno ↦ ?_, fun hg1 p hp hpd hpar ↦ ?_⟩
    · by_contra hg_ne
      set g := Nat.gcd R (a + r).natAbs
      have hp : g.minFac.Prime := Nat.minFac_prime hg_ne
      have hpR : g.minFac ∣ R := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left R _)
      have hpd : g.minFac ∣ d :=
        Nat.dvd_of_mem_primeFactors (hR_pf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpR, by omega⟩)
      have hpar : (g.minFac : ℤ) ∣ a + r := by
        rw [← Int.dvd_natAbs]
        exact Int.natCast_dvd_natCast.mpr ((Nat.minFac_dvd g).trans (Nat.gcd_dvd_right R _))
      exact hno g.minFac hp hpd hpar
    · have hpR : p ∣ R :=
        Nat.dvd_of_mem_primeFactors (hR_pf.symm ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
      have hpa : p ∣ (a + r).natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpar)
      exact hp.ne_one (Nat.dvd_one.mp (hg1 ▸ Nat.dvd_gcd hpR hpa))
  have hmoeb_sum : (C.card : ℤ) =
      ∑ e ∈ R.divisors, ArithmeticFunction.moebius e * (Int.intervalDivCount a n e : ℤ) := by
    have hcard_eq : (C.card : ℤ) =
        ∑ r ∈ Finset.range n, if Nat.gcd R (a + r).natAbs = 1 then (1 : ℤ) else 0 := by
      simp only [C, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hc : IsCoprime (d : ℤ) (a + r)
      · simp [hc, (hcop_iff r).mp hc]
      · have hnc : Nat.gcd R (a + r).natAbs ≠ 1 := fun hg ↦ hc ((hcop_iff r).mpr hg)
        simp [hc, hnc]
    rw [hcard_eq]
    have hinner : ∀ r : ℕ, (if Nat.gcd R (a + r).natAbs = 1 then (1 : ℤ) else 0) =
        ∑ e ∈ R.divisors, if (e : ℤ) ∣ a + r then (ArithmeticFunction.moebius e : ℤ) else 0 := by
      intro r
      set g := Nat.gcd R (a + r).natAbs
      have hg_ne0 : g ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left R _) hR_pos).ne'
      have h1 : (∑ e ∈ g.divisors, (ArithmeticFunction.moebius e : ℤ)) =
          if g = 1 then 1 else 0 := by
        have hmul :
            (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g =
              (1 : ArithmeticFunction ℤ) g := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
        rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
      rw [← h1]
      have hdiv_eq : g.divisors = R.divisors.filter (fun e : ℕ ↦ (e : ℤ) ∣ a + r) := by
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter, g, Nat.dvd_gcd_iff]
        refine ⟨fun ⟨⟨heR, hea⟩, _⟩ ↦ ⟨⟨heR, by omega⟩,
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hea)⟩,
          fun ⟨⟨heR, _⟩, hea⟩ ↦ ⟨⟨heR, Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hea)⟩,
            hg_ne0⟩⟩
      rw [hdiv_eq, Finset.sum_filter]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Int.intervalDivCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  rcases sum_divisors_moebius_div_eq_totient_div hpf_prime with ⟨hdiv_card, htot_eq⟩
  have h1_mem : 1 ∈ R.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hR_mem : R ∈ R.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨hR_gt1.ne', Nat.mem_divisors_self R (by omega)⟩
  have hterm_gt : ∀ e ∈ R.divisors.erase 1,
      (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) / (e : ℚ)) - 1 <
        (ArithmeticFunction.moebius e : ℚ) * (Int.intervalDivCount a n e : ℚ) := by
    intro e he
    have he_div : e ∈ R.divisors := Finset.mem_of_mem_erase he
    have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors he_div
    have he_q : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he_pos
    rcases Int.div_le_intervalDivCount_and_le a n he_pos with ⟨hlo, hhi⟩
    have hlo_q : (n : ℚ) / (e : ℚ) - 1 < (Int.intervalDivCount a n e : ℚ) := by
      have hlt_nat : n < (n / e + 1) * e :=
        mul_comm e (n / e + 1) ▸ Nat.lt_mul_div_succ n he_pos
      have hlt : (n : ℚ) < (((n / e : ℕ) : ℚ) + 1) * (e : ℚ) := by exact_mod_cast hlt_nat
      have hdiv_lt : (n : ℚ) / (e : ℚ) - 1 < ((n / e : ℕ) : ℚ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ he_q]
        linarith
      exact hdiv_lt.trans_le (by exact_mod_cast hlo)
    have hhi_q : (Int.intervalDivCount a n e : ℚ) < (n : ℚ) / (e : ℚ) + 1 := by
      have hle : (((n + e - 1) / e : ℕ) : ℚ) * (e : ℚ) ≤ ((n + e - 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self (n + e - 1) e
      have hcast : ((n + e - 1 : ℕ) : ℚ) = (n : ℚ) + (e : ℚ) - 1 := by
        have h1 : 1 ≤ n + e := by omega
        rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      have hdiv_lt : (((n + e - 1) / e : ℕ) : ℚ) < (n : ℚ) / (e : ℚ) + 1 := by
        have heq_rhs : (n : ℚ) / (e : ℚ) + 1 = ((n : ℚ) + (e : ℚ)) / (e : ℚ) := by
          rw [add_div, div_self he_q.ne']
        rw [heq_rhs, lt_div_iff₀ he_q]
        linarith
      exact (show (Int.intervalDivCount a n e : ℚ) ≤ (((n + e - 1) / e : ℕ) : ℚ) by
        exact_mod_cast hhi).trans_lt hdiv_lt
    have habs_m : |(Int.intervalDivCount a n e : ℚ) - (n : ℚ) / (e : ℚ)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_mu : |(ArithmeticFunction.moebius e : ℚ)| ≤ 1 := by
      exact_mod_cast @ArithmeticFunction.abs_moebius_le_one e
    have habs_prod :
        |(ArithmeticFunction.moebius e : ℚ) *
          ((Int.intervalDivCount a n e : ℚ) - (n : ℚ) / (e : ℚ))| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) habs_mu).trans_lt habs_m
    linarith [(abs_lt.mp habs_prod).1]
  have hsum_gt : (∑ e ∈ R.divisors, (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) / (e : ℚ))) -
      (((R.divisors.erase 1).card : ℕ) : ℚ) < (C.card : ℚ) := by
    have hcast_moeb : (C.card : ℚ) =
        ∑ e ∈ R.divisors,
          (ArithmeticFunction.moebius e : ℚ) * (Int.intervalDivCount a n e : ℚ) := by
      exact_mod_cast hmoeb_sum
    have hsplit₁ := (Finset.add_sum_erase R.divisors
      (fun e ↦ (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) / (e : ℚ))) h1_mem).symm
    have hsplit₂ := (Finset.add_sum_erase R.divisors
      (fun e ↦ (ArithmeticFunction.moebius e : ℚ) * (Int.intervalDivCount a n e : ℚ)) h1_mem).symm
    have he1 : (ArithmeticFunction.moebius 1 : ℚ) * (Int.intervalDivCount a n 1 : ℚ) =
        (ArithmeticFunction.moebius 1 : ℚ) * ((n : ℚ) / ((1 : ℕ) : ℚ)) := by
      simp
    have hstrict := Finset.sum_lt_sum_of_nonempty ⟨R, hR_mem⟩ hterm_gt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hstrict
    linarith
  have herase_card : (R.divisors.erase 1).card = 2 ^ d.primeFactors.card - 1 := by
    rw [Finset.card_erase_of_mem h1_mem, hdiv_card]
  have hmain_eq : (∑ e ∈ R.divisors, (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) / (e : ℚ))) =
      (n : ℚ) * (R.totient : ℚ) / (R : ℚ) := by
    calc ∑ e ∈ R.divisors, (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) / (e : ℚ))
        = (n : ℚ) * ∑ e ∈ R.divisors, (ArithmeticFunction.moebius e : ℚ) / (e : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            ring
      _ = (n : ℚ) * ((R.totient : ℚ) / (R : ℚ)) := by rw [htot_eq]
      _ = (n : ℚ) * (R.totient : ℚ) / (R : ℚ) := (mul_div_assoc _ _ _).symm
  have hfloor_le : (((n * R.totient) / R : ℕ) : ℚ) ≤ (n : ℚ) * (R.totient : ℚ) / (R : ℚ) := by
    have hR_q : (0 : ℚ) < (R : ℚ) := by exact_mod_cast hR_pos
    rw [le_div_iff₀ hR_q]
    exact_mod_cast Nat.div_mul_le_self (n * R.totient) R
  have hq_strict : (((n * R.totient) / R : ℕ) : ℚ) - ((2 ^ d.primeFactors.card - 1 : ℕ) : ℚ) <
      (C.card : ℚ) := by
    rw [hmain_eq, herase_card] at hsum_gt
    linarith
  have hz_strict : (((n * R.totient) / R : ℕ) : ℤ) - ((2 ^ d.primeFactors.card - 1 : ℕ) : ℤ) <
      (C.card : ℤ) := by
    exact_mod_cast hq_strict
  have h2k_ge2 : 2 ≤ 2 ^ d.primeFactors.card := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d.primeFactors.card := Nat.pow_le_pow_right (by decide) hk_pos
  rw [coprimeMoebiusLB_of_ne_one n hd1]
  change (n * R.totient) / R - (2 ^ d.primeFactors.card - 2) ≤ C.card
  omega

/-- Combined soundness: for every `d ≥ 1` and `a : ℤ`, at least `Nat.coprimeIntervalLB n d`
indices `0 ≤ r < n` satisfy `IsCoprime (d : ℤ) (a + r)`. -/
theorem coprimeIntervalLB_le_card_filter_isCoprime (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (a : ℤ)
    [DecidablePred (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))] :
    coprimeIntervalLB n d ≤
      ((Finset.range n).filter (fun r : ℕ ↦ IsCoprime (d : ℤ) (a + r))).card :=
  max_le (coprimeUnionLB_le_card_filter_isCoprime n hd a)
    (coprimeMoebiusLB_le_card_filter_isCoprime n hd a)

end Nat

namespace Int

/-- If for every `0 ≤ m < n` at least `m + 1` indices `0 ≤ i < n` satisfy
`n - m ≤ Nat.coprimeIntervalLB n (2 * i + 1)`, then for every `a : ℤ` there exists a permutation
`σ : Equiv.Perm (Fin n)` such that `2 * i + 1` and `a + σ(i)` are coprime for all `i : Fin n`. -/
theorem exists_perm_isCoprime_odd_add_of_threshold {n : ℕ}
    (hm : ∀ m < n,
      m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ Nat.coprimeIntervalLB n (2 * i + 1))).card)
    (a : ℤ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (a + (σ i).val) := by
  classical
  exact Nat.exists_perm_fin_of_card_filter_ge
    (fun i r : ℕ ↦ IsCoprime ((2 * i + 1 : ℕ) : ℤ) (a + r))
    (fun i : ℕ ↦ Nat.coprimeIntervalLB n (2 * i + 1))
    (fun i _ ↦ Nat.coprimeIntervalLB_le_card_filter_isCoprime n (Nat.le_add_left 1 (2 * i)) a)
    hm

end Int
