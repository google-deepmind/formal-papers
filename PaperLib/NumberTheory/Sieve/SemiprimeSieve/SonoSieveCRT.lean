module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveDiagonalization
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveIntegration

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.CongruentPrimes.WeightedThetaBombieri

/-!
# Chinese Remainder Theorem and Cauchy--Schwarz Bombieri--Vinogradov Bounds

This module provides the arithmetic counting and error-control primitives for Sono's
multidimensional sieve:

1. **Chinese Remainder Theorem & interval congruence counting**:
   - `exists_modEq_system_iff`: exact equivalence of a pairwise-coprime congruence system with a
     single residue class modulo the product modulus.
   - `exists_coprime_modEq_shifted_iff`: shifted CRT system for $n + h_m$ producing a coprime
     residue class modulo $W \prod_j q'_j$.
   - `abs_card_Ico_modEq_sub_div_le`: counting integers in $[N, 2N)$ in a fixed residue class
     modulo $Q \ge 1$ with error at most $1$.
   - `cross_coprime_of_dvd_shifted`: automatic cross-coprimality $(d_i, e_j) = 1$ ($i \ne j$) from
     the $W$-trick.
2. **Uniform sieve-weight bounds and support cardinality**:
   - `abs_selbergTupleLambda_le`: $|\lambda_{W,R,y}(v)| \le M (24 (1 + \log R))^{k+1}$.
   - `card_selbergSupportFinset_le`: $\#\mathcal{D}_k(W, R) \le R (4 (1 + \log R))^{2^k}$.
3. **Cauchy--Schwarz Bombieri--Vinogradov discrepancy & coprimality bounds**:
   - `totient_mul_maxPiBetaDiscrepancy_le` and `totient_mul_maxPiFlatDiscrepancy_le`.
   - `sum_selbergSupport_discrepancy_le`: unified Cauchy--Schwarz reduction of cross-coprime
     double sums of discrepancies to squarefree Bombieri--Vinogradov sums.
   - `piBetaCoprime_one_sub_le` and `sum_selbergSupport_inv_totient_lcm_le`.

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset SemiprimeSieve
open scoped ArithmeticFunction.Moebius

namespace PaperLib.SemiprimeSieve

/-! ### 1. Chinese Remainder Theorem and congruence counting -/

private lemma exists_modEq_finset {ι : Type*} (S : Finset ι)
    (q : ι → ℕ) (b : ι → ℤ)
    (hcop : Set.Pairwise (S : Set ι) fun i j ↦ (q i).Coprime (q j)) :
    ∃ a : ℤ, ∀ i ∈ S, a ≡ b i [ZMOD (q i : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    have hcop_S : Set.Pairwise (S : Set ι) fun x y ↦ (q x).Coprime (q y) :=
      hcop.mono (by simp)
    obtain ⟨a₁, ha₁⟩ := ih hcop_S
    let M : ℕ := S.prod q
    have hcop_iM : (q i).Coprime M :=
      Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.mem_insert_self i S)
        (Finset.mem_insert_of_mem hj) (fun heq ↦ hi (heq ▸ hj))
    obtain ⟨u, v, huv⟩ : IsCoprime (M : ℤ) (q i : ℤ) := hcop_iM.symm.isCoprime
    refine ⟨b i * u * (M : ℤ) + a₁ * v * (q i : ℤ), fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · rw [Int.modEq_iff_dvd]
      refine ⟨(b j - a₁) * v, ?_⟩
      linear_combination -b j * huv
    · have hqj_dvd : (q j : ℤ) ∣ (M : ℤ) :=
        Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem q hjS)
      have ha_mod : b i * u * (M : ℤ) + a₁ * v * (q i : ℤ) ≡ a₁ [ZMOD (q j : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        rcases hqj_dvd with ⟨c, hc⟩
        refine ⟨(a₁ - b i) * u * c, ?_⟩
        linear_combination (a₁ - b i) * u * hc - a₁ * huv
      exact ha_mod.trans (ha₁ j hjS)

private lemma prod_dvd_iff_forall_dvd {ι : Type*} (S : Finset ι)
    (q : ι → ℕ) (z : ℤ)
    (hcop : Set.Pairwise (S : Set ι) fun i j ↦ (q i).Coprime (q j)) :
    ((S.prod q : ℕ) : ℤ) ∣ z ↔ ∀ i ∈ S, (q i : ℤ) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcop_S : Set.Pairwise (S : Set ι) fun x y ↦ (q x).Coprime (q y) :=
      hcop.mono (by simp)
    have hcop_iM : (q i).Coprime (S.prod q) :=
      Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.mem_insert_self i S)
        (Finset.mem_insert_of_mem hj) (fun heq ↦ hi (heq ▸ hj))
    rw [Finset.prod_insert hi, Nat.cast_mul]
    constructor
    · intro hdvd j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact (dvd_mul_right _ _).trans hdvd
      · exact (ih hcop_S).mp ((dvd_mul_left _ _).trans hdvd) j hjS
    · intro hall
      have hi_dvd : (q i : ℤ) ∣ z := hall i (Finset.mem_insert_self i S)
      have hS_dvd : ((S.prod q : ℕ) : ℤ) ∣ z :=
        (ih hcop_S).mpr fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)
      exact hcop_iM.isCoprime.mul_dvd hi_dvd hS_dvd

/-- Chinese Remainder Theorem equivalence for a congruence modulo $W$ together with pairwise-coprime
divisibility conditions $q_i \mid n + h_i$ ($i \in \mathrm{Fin}\,k$). -/
theorem exists_modEq_system_iff {k : ℕ} {W : ℕ} {q : Fin k → ℕ}
    (hcop_q : Pairwise fun i j ↦ (q i).Coprime (q j))
    (hcop_W : ∀ i, (q i).Coprime W) (ν₀ : ℤ) (h : Fin k → ℤ) :
    ∃ a₀ : ℤ,
      a₀ ≡ ν₀ [ZMOD (W : ℤ)] ∧
      (∀ i : Fin k, (q i : ℤ) ∣ a₀ + h i) ∧
      ∀ n : ℤ,
        ((n ≡ ν₀ [ZMOD (W : ℤ)] ∧ ∀ i : Fin k, (q i : ℤ) ∣ n + h i) ↔
          n ≡ a₀ [ZMOD ((W * ∏ i : Fin k, q i : ℕ) : ℤ)]) := by
  let mods : Option (Fin k) → ℕ := fun o ↦ match o with | none => W | some i => q i
  let rhs : Option (Fin k) → ℤ := fun o ↦ match o with | none => ν₀ | some i => -h i
  have hpair : Set.Pairwise ((Finset.univ : Finset (Option (Fin k))) : Set (Option (Fin k)))
      fun x y ↦ (mods x).Coprime (mods y) := by
    intro x _ y _ hxy
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some j => exact (hcop_W j).symm
    | some i =>
      cases y with
      | none => exact hcop_W i
      | some j => exact hcop_q (fun heq ↦ hxy (congrArg some heq))
  obtain ⟨a₀, ha₀⟩ := exists_modEq_finset Finset.univ mods rhs hpair
  have haW : a₀ ≡ ν₀ [ZMOD (W : ℤ)] := ha₀ none (Finset.mem_univ none)
  have haq : ∀ i : Fin k, (q i : ℤ) ∣ a₀ + h i := fun i ↦ by
    have h1 := ha₀ (some i) (Finset.mem_univ (some i))
    rw [Int.modEq_iff_dvd] at h1
    simpa [rhs, sub_eq_add_neg, add_comm] using h1.neg_right
  refine ⟨a₀, haW, haq, fun n ↦ ?_⟩
  have hprod_eq : (Finset.univ : Finset (Option (Fin k))).prod mods = W * ∏ i : Fin k, q i := by
    rw [Fintype.prod_option]
  conv_rhs =>
    rw [Int.modEq_iff_dvd, ← hprod_eq,
      prod_dvd_iff_forall_dvd Finset.univ mods (a₀ - n) hpair]
  constructor
  · rintro ⟨hnW, hnq⟩ o _
    cases o with
    | none => exact Int.modEq_iff_dvd.mp (hnW.trans haW.symm)
    | some i =>
      have hsub : a₀ - n = (a₀ + h i) - (n + h i) := by ring
      rw [hsub]
      exact dvd_sub (haq i) (hnq i)
  · intro hall
    refine ⟨?_, fun i ↦ ?_⟩
    · exact (Int.modEq_iff_dvd.mpr (hall none (Finset.mem_univ none))).trans haW
    · have hdvd : (q i : ℤ) ∣ a₀ - n := hall (some i) (Finset.mem_univ (some i))
      have hadd : n + h i = (a₀ + h i) - (a₀ - n) := by ring
      rw [hadd]
      exact dvd_sub (haq i) hdvd

/-- Shifted CRT equivalence for coordinate $m \in \mathrm{Fin}\,(d+1)$: when $\nu_0 + h_m$ is
coprime to $W$ and every prime dividing $\prod_j q'_j$ exceeds $\mathrm{diam}(h)$, the congruence
system for $n$ is equivalent to $n + h_m \equiv a_m \pmod{W \prod_j q'_j}$ with
$\gcd(a_m, W \prod_j q'_j) = 1$. -/
theorem exists_coprime_modEq_shifted_iff {d : ℕ} (m : Fin (d + 1)) {W : ℕ} {q' : Fin d → ℕ}
    {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    (hq'_pos : ∀ j, 0 < q' j)
    (hcop_q : Pairwise fun i j ↦ (q' i).Coprime (q' j))
    (hcop_W : ∀ j, (q' j).Coprime W)
    (hprime_gt : ∀ j : Fin d, ∀ p : ℕ, p.Prime → p ∣ q' j → tupleDiam h < p)
    {ν₀ : ℤ} (hν₀ : IsCoprime (ν₀ + h m) (W : ℤ)) :
    ∃ a_m : ℤ,
      IsCoprime a_m ((W * ∏ j : Fin d, q' j : ℕ) : ℤ) ∧
      ∀ n : ℤ,
        ((n ≡ ν₀ [ZMOD (W : ℤ)] ∧
            ∀ j : Fin d, (q' j : ℤ) ∣ n + h (m.succAbove j)) ↔
          (n + h m) ≡ a_m [ZMOD ((W * ∏ j : Fin d, q' j : ℕ) : ℤ)]) := by
  obtain ⟨a₀, haW, haq, hiff⟩ :=
    exists_modEq_system_iff hcop_q hcop_W ν₀ (fun j ↦ h (m.succAbove j))
  refine ⟨a₀ + h m, ?_, fun n ↦ ?_⟩
  · rw [Nat.cast_mul, Nat.cast_prod]
    refine IsCoprime.mul_right ?_ (IsCoprime.prod_right fun j _ ↦ ?_)
    · have hmod : a₀ + h m ≡ ν₀ + h m [ZMOD (W : ℤ)] := haW.add_right (h m)
      rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨t, ht⟩
      have hrel : a₀ + h m = (ν₀ + h m) + t * (W : ℤ) := by linarith
      rw [hrel]
      exact (IsCoprime.add_mul_right_left_iff (z := t)).mpr hν₀
    · rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hne
      have hg_pos : 0 < Int.gcd (a₀ + h m) (q' j : ℤ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (hq'_pos j).ne' (by
          simpa using (Int.gcd_eq_zero_iff.mp h0).2)
      obtain ⟨p, hp, hp_dvd⟩ :=
        Nat.exists_prime_and_dvd (by omega : Int.gcd (a₀ + h m) (q' j : ℤ) ≠ 1)
      have hp_a : (p : ℤ) ∣ a₀ + h m :=
        (Int.ofNat_dvd.mpr hp_dvd).trans (Int.gcd_dvd_left _ _)
      have hp_q : p ∣ q' j := by
        have := (Int.ofNat_dvd.mpr hp_dvd).trans (Int.gcd_dvd_right _ _)
        exact Int.ofNat_dvd.mp this
      have hp_j : (p : ℤ) ∣ a₀ + h (m.succAbove j) :=
        (Int.ofNat_dvd.mpr hp_q).trans (haq j)
      have hp_diff : (p : ℤ) ∣ h m - h (m.succAbove j) := by
        have hsub : h m - h (m.succAbove j) = (a₀ + h m) - (a₀ + h (m.succAbove j)) := by ring
        rw [hsub]; exact dvd_sub hp_a hp_j
      have hne_diff : h m - h (m.succAbove j) ≠ 0 :=
        sub_ne_zero.mpr (fun heq ↦ (Fin.succAbove_ne m j).symm (hh heq))
      have hp_le : p ≤ tupleDiam h :=
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hne_diff) (Int.ofNat_dvd_left.mp hp_diff)).trans
          (natAbs_sub_le_tupleDiam h m (m.succAbove j))
      exact absurd (hprime_gt j p hp hp_q) (not_lt.mpr hp_le)
  · rw [hiff n]
    exact ⟨fun h1 ↦ h1.add_right (h m), fun h1 ↦ by simpa using h1.sub_right (h m)⟩

/-- Exact count of integers in $[c, c + Q)$ congruent to $a \pmod Q$: always $1$. -/
private lemma card_Ico_add_modEq_eq_one (c : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) (a : ℤ) :
    ((Finset.Ico c (c + Q)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card = 1 := by
  have hQ_pos : (0 : ℤ) < Q := Nat.cast_pos.mpr hQ
  let r : ℕ := ((a - (c : ℤ)) % (Q : ℤ)).toNat
  have hr_lt : r < Q := by
    have hlt := Int.emod_lt_of_pos (a - (c : ℤ)) hQ_pos
    have hnn := Int.emod_nonneg (a - (c : ℤ)) hQ_pos.ne'
    omega
  have hr_cast : (r : ℤ) = (a - (c : ℤ)) % (Q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')
  have hcr_mod : ((c + r : ℕ) : ℤ) ≡ a [ZMOD (Q : ℤ)] := by
    rw [Nat.cast_add, hr_cast]
    have h1 := Int.mod_modEq (a - (c : ℤ)) Q
    simpa [add_sub_cancel] using h1.add_left (c : ℤ)
  have hset : (Finset.Ico c (c + Q)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)]) = {c + r} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hge, hlt⟩, hmod⟩
      have hdiff : (n : ℤ) ≡ ((c + r : ℕ) : ℤ) [ZMOD (Q : ℤ)] := hmod.trans hcr_mod.symm
      rw [Int.modEq_iff_dvd] at hdiff
      have hnat : Q ∣ ((n : ℤ) - ((c : ℤ) + (r : ℤ))).natAbs := by
        rw [← Int.ofNat_dvd_left]
        simpa [Nat.cast_add, neg_sub] using hdiff.neg_right
      have hlt_abs : ((n : ℤ) - ((c : ℤ) + (r : ℤ))).natAbs < Q := by omega
      have h0 : ((n : ℤ) - ((c : ℤ) + (r : ℤ))).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hnat hlt_abs
      omega
    · rintro rfl
      exact ⟨⟨Nat.le_add_right c r, by omega⟩, hcr_mod⟩
  rw [hset, Finset.card_singleton]

/-- Count of integers in a short interval $[c, d)$ of length $\le Q$ in a fixed residue class
modulo $Q \ge 1$ is at most $1$. -/
private lemma card_Ico_modEq_le_one {c d Q : ℕ} (hQ : 1 ≤ Q) (hlen : d ≤ c + Q) (a : ℤ) :
    ((Finset.Ico c d).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card ≤ 1 := by
  have hsub : (Finset.Ico c d).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)]) ⊆
      (Finset.Ico c (c + Q)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)]) :=
    Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hlen)
  exact (Finset.card_le_card hsub).trans_eq (card_Ico_add_modEq_eq_one c hQ a)

/-- Interval congruence counting: the number of $n \in [N, 2N)$ with $n \equiv a \pmod Q$ differs
from $N / Q$ by at most $1$. -/
theorem abs_card_Ico_modEq_sub_div_le (N : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) (a : ℤ) :
    |(((Finset.Ico N (2 * N)).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card : ℝ) -
      (N : ℝ) / (Q : ℝ)| ≤ 1 := by
  have hblock : ∀ m : ℕ,
      ((Finset.Ico N (N + m * Q)).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico N (N + (m + 1) * Q) =
          Finset.Ico N (N + m * Q) ∪ Finset.Ico (N + m * Q) (N + m * Q + Q) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico]; ring_nf; omega
      have hdisj : Disjoint (Finset.Ico N (N + m * Q))
          (Finset.Ico (N + m * Q) (N + m * Q + Q)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [Finset.mem_Ico] at hx1 hx2; omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)), ih, card_Ico_add_modEq_eq_one _ hQ a]
  set q₀ := N / Q
  have hmul_le : q₀ * Q ≤ N := Nat.div_mul_le_self N Q
  have hlt_q : N < (q₀ + 1) * Q := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add (a := N) hQ
  have hrem_le : 2 * N ≤ N + q₀ * Q + Q := by nlinarith
  have hsplit : Finset.Ico N (2 * N) =
      Finset.Ico N (N + q₀ * Q) ∪ Finset.Ico (N + q₀ * Q) (2 * N) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico N (N + q₀ * Q)) (Finset.Ico (N + q₀ * Q) (2 * N)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Ico] at hx1 hx2; omega
  have hcard_eq :
      ((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card =
      q₀ + ((Finset.Ico (N + q₀ * Q) (2 * N)).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)), hblock q₀]
  have hrem_card :
      ((Finset.Ico (N + q₀ * Q) (2 * N)).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card ≤ 1 :=
    card_Ico_modEq_le_one hQ hrem_le a
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hq0_le : (q₀ : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]; exact_mod_cast hmul_le
  have hq0_ge : (N : ℝ) / (Q : ℝ) ≤ (q₀ : ℝ) + 1 := by
    rw [div_le_iff₀ hQ_pos]
    exact_mod_cast hlt_q.le
  rw [hcard_eq, Nat.cast_add, abs_le]
  have hr0 : (0 : ℝ) ≤ (((Finset.Ico (N + q₀ * Q) (2 * N)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card : ℝ) := Nat.cast_nonneg _
  have hr1 : ((((Finset.Ico (N + q₀ * Q) (2 * N)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (Q : ℤ)])).card : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast hrem_card
  constructor <;> linarith

/-- Automatic cross-coprimality from the $W$-trick: if all primes $\le \mathrm{diam}(h)$ divide
$W$ and $(d, e)$ simultaneously divide $n + h$, then $(d_i, e_j) = 1$ for all $i \ne j$. -/
theorem cross_coprime_of_dvd_shifted {k W R : ℕ} {h : Fin k → ℤ} (hh : Function.Injective h)
    (hW_diam : ∀ p : ℕ, p.Prime → p ≤ tupleDiam h → p ∣ W)
    {d e : Fin k → ℕ}
    (hd : d ∈ Nat.selbergSupportFinset k W R) (_he : e ∈ Nat.selbergSupportFinset k W R)
    {n : ℤ} (hdn : ∀ i, (d i : ℤ) ∣ n + h i) (hen : ∀ i, (e i : ℤ) ∣ n + h i) :
    ∀ i j : Fin k, i ≠ j → (d i).Coprime (e j) := by
  intro i j hij
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hd_copW : (d i).Coprime W :=
    (Nat.mem_selbergSupportFinset_iff.mp hd).2.2.coprime_dvd_left
      (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hp_di : p ∣ d i := hp_dvd.trans (Nat.gcd_dvd_left _ _)
  have hp_ej : p ∣ e j := hp_dvd.trans (Nat.gcd_dvd_right _ _)
  have hp_diff : (p : ℤ) ∣ h i - h j := by
    have hsub : h i - h j = (n + h i) - (n + h j) := by ring
    rw [hsub]
    exact dvd_sub ((Int.ofNat_dvd.mpr hp_di).trans (hdn i))
      ((Int.ofNat_dvd.mpr hp_ej).trans (hen j))
  have hne_diff : h i - h j ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hij (hh heq))
  have hp_le : p ≤ tupleDiam h :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne_diff) (Int.ofNat_dvd_left.mp hp_diff)).trans
      (natAbs_sub_le_tupleDiam h i j)
  have hp_W : p ∣ W := hW_diam p hp hp_le
  exact hp.not_dvd_one (hd_copW.gcd_eq_one ▸ Nat.dvd_gcd hp_di hp_W)

/-! ### 2. Uniform sieve-weight bound and support cardinality -/

/-- For a squarefree $M$, its divisor count equals $2^{\omega(M)}$ as a real number. -/
private lemma card_divisors_eq_two_pow_primeFactors {M : ℕ} (hM : Squarefree M) :
    (M.divisors.card : ℝ) = (2 : ℝ) ^ M.primeFactors.card := by
  have h := sum_divisors_eq_prod_one_add_of_squarefree (f := fun _ : ℕ ↦ (1 : ℝ))
    rfl (fun {a b} _ ↦ by ring) hM
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- For any squarefree $m \le R$ ($R \ge 1$), $m / \varphi(m) \le 4 (1 + \log R)$. -/
private lemma div_totient_le_log_of_squarefree {m R : ℕ} (hR : 1 ≤ R)
    (hm_sq : Squarefree m) (hm_le : m ≤ R) :
    (m : ℝ) / (m.totient : ℝ) ≤ 4 * (1 + Real.log (R : ℝ)) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sq.ne_zero
  have htot_eq := totient_eq_prod_primeFactors_of_squarefree hm_sq
  have hprod_eq : (m : ℝ) / (m.totient : ℝ) =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hnum : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm_sq]
      rw [Nat.cast_prod]
    rw [hnum, htot_eq, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
      linarith
    field_simp [hp1]
    ring
  have hsum_eq : ∑ t ∈ m.divisors, (t.totient : ℝ)⁻¹ =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have h := sum_divisors_eq_prod_one_add_of_squarefree
      (f := fun t : ℕ ↦ (t.totient : ℝ)⁻¹)
      (by simp) (fun {a b} hcop ↦ by rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv]) hm_sq
    rw [h]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp), one_div]
  have hsub : m.divisors ⊆ (Finset.Icc 1 R).filter Squarefree := fun t ht ↦ by
    rcases Nat.mem_divisors.mp ht with ⟨hdvd, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hm_pos,
          (Nat.le_of_dvd hm_pos hdvd).trans hm_le⟩,
       hm_sq.squarefree_of_dvd hdvd⟩
  calc (m : ℝ) / (m.totient : ℝ)
      = ∑ t ∈ m.divisors, (t.totient : ℝ)⁻¹ := hprod_eq.trans hsum_eq.symm
    _ ≤ ∑ t ∈ (Finset.Icc 1 R).filter Squarefree, (t.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ t ∈ (Finset.Icc 1 R).filter Squarefree,
          ((1 : ℕ) : ℝ) ^ t.primeFactors.card / (t.totient : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]
    _ ≤ (4 * (1 + Real.log (R : ℝ))) ^ 1 :=
        Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le 1 hR
    _ = 4 * (1 + Real.log (R : ℝ)) := pow_one _

/-- Product-sum identity for a constant finset over `Fin k`. -/
private lemma sum_piFinset_const_prod {k : ℕ} (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ s ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∏ i : Fin k, g (s i)) =
      (∑ t ∈ S, g t) ^ k := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (t : S) ↦ g t.val)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← Finset.sum_coe_sort S g, h]
  refine Finset.sum_bij (fun s hs i ↦ ⟨s i, Fintype.mem_piFinset.mp hs i⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ _ s₂ _ heq ↦ by ext i; exact congrArg Subtype.val (congrFun heq i))
    (fun f _ ↦ ⟨fun i ↦ (f i).val, Fintype.mem_piFinset.mpr fun i ↦ (f i).property, by ext i; rfl⟩)
    (fun _ _ ↦ rfl)

/-- Uniform pointwise bound on `Nat.selbergTupleLambda`:
$|\lambda_{W,R,y}(v)| \le M (24 (1 + \log R))^{k+1}$. -/
theorem abs_selbergTupleLambda_le {k W R : ℕ} (hR : 1 ≤ R)
    {y : (Fin k → ℕ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hy_bd : ∀ r, |y r| ≤ M)
    (v : Fin k → ℕ) :
    |Nat.selbergTupleLambda W R y v| ≤ M * (24 * (1 + Real.log (R : ℝ))) ^ (k + 1) := by
  have hlog_nn : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hB_nn : 0 ≤ 24 * (1 + Real.log (R : ℝ)) := by positivity
  have h4_le_24 : 4 * (1 + Real.log (R : ℝ)) ≤ 24 * (1 + Real.log (R : ℝ)) := by linarith
  rw [Nat.selbergTupleLambda_def]
  split_ifs with hv
  · have hv_iff := Nat.mem_selbergSupportFinset_iff.mp hv
    have hv_pair : Pairwise fun i j ↦ (v i).Coprime (v j) := fun i j hij ↦ by
      have hdvd : v i * v j ∣ ∏ l, v l := by
        have hmul := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ v (Finset.subset_univ _)
        rwa [Finset.prod_pair hij] at hmul
      exact Nat.coprime_of_squarefree_mul (hv_iff.2.1.squarefree_of_dvd hdvd)
    have htot_v : (∏ i : Fin k, v i).totient = ∏ i : Fin k, (v i).totient := by
      have : ∀ (S : Finset (Fin k)),
          (∏ i ∈ S, v i).totient = ∏ i ∈ S, (v i).totient := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Nat.totient_mul (Nat.Coprime.prod_right fun b hb ↦
              hv_pair (ne_of_mem_of_not_mem hb ha).symm), ih]
      exact this Finset.univ
    have hpre_abs :
        |∏ i : Fin k, ((μ (v i) : ℝ) * (v i : ℝ))| = ((∏ i : Fin k, v i : ℕ) : ℝ) := by
      rw [Finset.abs_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hvi_sq : Squarefree (v i) :=
        hv_iff.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))
      rw [abs_mul, abs_of_nonneg (a := (v i : ℝ)) (Nat.cast_nonneg _)]
      have hmu_abs : |(μ (v i) : ℝ)| = 1 := by
        have hsq1 : (μ (v i) : ℝ) ^ 2 = 1 := by
          rw [moebius_sq_real_eq_ite]; simp only [hvi_sq, ↓reduceIte]
        have := sq_abs (μ (v i) : ℝ)
        nlinarith [abs_nonneg (μ (v i) : ℝ)]
      rw [hmu_abs, one_mul]
    rw [abs_mul, hpre_abs]
    have hsum_le :
        |∑ r ∈ Nat.selbergSupportFinset k W R,
            if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0| ≤
        (M / ((∏ i, v i).totient : ℝ)) * (24 * (1 + Real.log (R : ℝ))) ^ k := by
      have hfactor : ∀ r ∈ Nat.selbergSupportFinset k W R,
          |if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0| ≤
          if ∀ i, v i ∣ r i then
            (M / ((∏ i, v i).totient : ℝ)) * ∏ i : Fin k, (((r i / v i).totient : ℝ)⁻¹)
          else 0 := fun r hr ↦ by
        split_ifs with hdvd
        · have hr_sq := (Nat.mem_selbergSupportFinset_iff.mp hr).2.1
          have htot_r : ∀ i, (r i).totient = (v i).totient * (r i / v i).totient := fun i ↦ by
            have hri_sq : Squarefree (r i) :=
              hr_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i))
            have hmul : v i * (r i / v i) = r i := Nat.mul_div_cancel' (hdvd i)
            have hsq_mul : Squarefree (v i * (r i / v i)) := hmul.symm ▸ hri_sq
            calc (r i).totient = (v i * (r i / v i)).totient := by rw [hmul]
              _ = (v i).totient * (r i / v i).totient :=
                  Nat.totient_mul (Nat.coprime_of_squarefree_mul hsq_mul)
          rw [abs_div,
            abs_of_nonneg (a := ∏ i : Fin k, ((r i).totient : ℝ))
              (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)]
          have hprod_tot : (∏ i : Fin k, ((r i).totient : ℝ)) =
              ((∏ i : Fin k, v i).totient : ℝ) *
                ∏ i : Fin k, (((r i / v i).totient : ℝ)) := by
            rw [htot_v, Nat.cast_prod, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [htot_r i, Nat.cast_mul]
          rw [hprod_tot, div_mul_eq_div_div, div_eq_mul_inv, Finset.prod_inv_distrib]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hy_bd r) (Nat.cast_nonneg _)) (by positivity)
        · simp
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hfactor).trans ?_)
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM (Nat.cast_nonneg _))
      let phi : (Fin k → ℕ) → (Fin k → ℕ) := fun r i ↦ r i / v i
      let S_sq := (Finset.Icc 1 R).filter Squarefree
      let box := Fintype.piFinset (fun _ : Fin k ↦ S_sq)
      have hinj : Set.InjOn phi
          (((Nat.selbergSupportFinset k W R).filter (fun r ↦ ∀ i, v i ∣ r i) : Finset _) :
            Set _) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        ext i
        have hi := congrFun heq i
        dsimp [phi] at hi
        rw [← Nat.mul_div_cancel' (h1 i), ← Nat.mul_div_cancel' (h2 i), hi]
      have hmaps :
          ((Nat.selbergSupportFinset k W R).filter (fun r ↦ ∀ i, v i ∣ r i)).image phi ⊆
          box := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_supp, hdvd⟩
        have hr_iff := Nat.mem_selbergSupportFinset_iff.mp hr_supp
        refine Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
        · have hri_pos : 0 < r i := Nat.pos_of_ne_zero
            (hr_iff.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).ne_zero
          have hvi_pos : 0 < v i := Nat.pos_of_ne_zero
            (hv_iff.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))).ne_zero
          have hri_le : r i ≤ R :=
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hr_iff.2.1.ne_zero)
              (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).trans hr_iff.1.le
          exact ⟨Nat.div_pos (Nat.le_of_dvd hri_pos (hdvd i)) hvi_pos,
            (Nat.div_le_self _ _).trans hri_le⟩
        · have hri_sq : Squarefree (r i) :=
            hr_iff.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i))
          exact hri_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd (hdvd i))
      have hsum_img :
          (∑ r ∈ (Nat.selbergSupportFinset k W R).filter (fun r ↦ ∀ i, v i ∣ r i),
            ∏ i : Fin k, ((phi r i).totient : ℝ)⁻¹) =
          ∑ s ∈ ((Nat.selbergSupportFinset k W R).filter
              (fun r ↦ ∀ i, v i ∣ r i)).image phi,
            ∏ i : Fin k, ((s i).totient : ℝ)⁻¹ :=
        (Finset.sum_image
          (f := fun s : Fin k → ℕ ↦ ∏ i : Fin k, ((s i).totient : ℝ)⁻¹) hinj).symm
      have hS_bound :
          (∑ t ∈ S_sq, (t.totient : ℝ)⁻¹) ≤ 24 * (1 + Real.log (R : ℝ)) := by
        have h1 : (∑ t ∈ S_sq, (t.totient : ℝ)⁻¹) =
            ∑ t ∈ S_sq, ((1 : ℕ) : ℝ) ^ t.primeFactors.card / (t.totient : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]
        rw [h1]
        exact (Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le 1 hR).trans
          (by rw [pow_one]; exact h4_le_24)
      calc _ = ∑ s ∈ ((Nat.selbergSupportFinset k W R).filter
                  (fun r ↦ ∀ i, v i ∣ r i)).image phi,
                ∏ i : Fin k, ((s i).totient : ℝ)⁻¹ := hsum_img
        _ ≤ ∑ s ∈ box, ∏ i : Fin k, ((s i).totient : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity
        _ = (∑ t ∈ S_sq, (t.totient : ℝ)⁻¹) ^ k :=
            sum_piFinset_const_prod S_sq (fun t : ℕ ↦ (t.totient : ℝ)⁻¹)
        _ ≤ (24 * (1 + Real.log (R : ℝ))) ^ k :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hS_bound k
    calc ((∏ i : Fin k, v i : ℕ) : ℝ) *
            |∑ r ∈ Nat.selbergSupportFinset k W R,
              if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0|
        ≤ ((∏ i : Fin k, v i : ℕ) : ℝ) *
            ((M / ((∏ i, v i).totient : ℝ)) * (24 * (1 + Real.log (R : ℝ))) ^ k) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = M * (((∏ i : Fin k, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
            (24 * (1 + Real.log (R : ℝ))) ^ k := by ring
      _ ≤ M * (24 * (1 + Real.log (R : ℝ))) * (24 * (1 + Real.log (R : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((div_totient_le_log_of_squarefree hR hv_iff.2.1 hv_iff.1.le).trans h4_le_24) hM)
            (pow_nonneg hB_nn k)
      _ = M * (24 * (1 + Real.log (R : ℝ))) ^ (k + 1) := by ring
  · rw [abs_zero]; positivity

/-- Cardinality bound on `Nat.selbergSupportFinset k W R`:
$\#\mathcal{D}_k(W, R) \le R \cdot (4 (1 + \log R))^{2^k}$. -/
theorem card_selbergSupportFinset_le (k W : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((Nat.selbergSupportFinset k W R).card : ℝ) ≤
      (R : ℝ) * (4 * (1 + Real.log (R : ℝ))) ^ (2 ^ k) := by
  set S_R := (Finset.Icc 1 R).filter Squarefree
  have hmaps : ∀ v ∈ Nat.selbergSupportFinset k W R, (∏ i, v i) ∈ S_R := fun v hv ↦ by
    rcases Nat.mem_selbergSupportFinset_iff.mp hv with ⟨hlt, hsq, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, hlt.le⟩, hsq⟩
  have hcard_eq : ((Nat.selbergSupportFinset k W R).card : ℝ) =
      ∑ M ∈ S_R,
        (((Nat.selbergSupportFinset k W R).filter (fun v ↦ (∏ i, v i) = M)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simpa using (Finset.card_eq_sum_card_fiberwise hmaps)
  rw [hcard_eq]
  have hfiber : ∀ M ∈ S_R,
      (((Nat.selbergSupportFinset k W R).filter (fun v ↦ (∏ i, v i) = M)).card : ℝ) ≤
      (R : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)) := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hIcc, hM_sq⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hM1, hM_le⟩
    have hM0 : M ≠ 0 := by omega
    have hsub : (Nat.selbergSupportFinset k W R).filter (fun v ↦ (∏ i, v i) = M) ⊆
        Fintype.piFinset (fun _ : Fin k ↦ M.divisors) := fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨_, hprod⟩
      refine Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr ⟨?_, hM0⟩
      rw [← hprod]; exact Finset.dvd_prod_of_mem v (Finset.mem_univ i)
    have hc : ((Nat.selbergSupportFinset k W R).filter (fun v ↦ (∏ i, v i) = M)).card ≤
        M.divisors.card ^ k :=
      (Finset.card_le_card hsub).trans_eq (by simp [Fintype.card_piFinset])
    have hdiv_pow : (M.divisors.card : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card := by
      rw [card_divisors_eq_two_pow_primeFactors hM_sq, ← pow_mul, mul_comm, pow_mul]
      norm_cast
    have htot_le : (M.totient : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast (Nat.totient_le M).trans hM_le
    have htot_pos : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM1)
    calc (((Nat.selbergSupportFinset k W R).filter (fun v ↦ (∏ i, v i) = M)).card : ℝ)
        ≤ (M.divisors.card : ℝ) ^ k := by exact_mod_cast hc
      _ = ((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card := hdiv_pow
      _ ≤ ((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card * ((R : ℝ) / (M.totient : ℝ)) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div htot_pos).mpr htot_le)
      _ = (R : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)) := by ring
  calc _ ≤ ∑ M ∈ S_R,
            (R : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)) :=
        Finset.sum_le_sum hfiber
    _ = (R : ℝ) * ∑ M ∈ S_R,
          ((2 ^ k : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ) * (4 * (1 + Real.log (R : ℝ))) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left
          (Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le (2 ^ k) hR)
          (Nat.cast_nonneg R)

/-! ### 3. Cauchy--Schwarz Bombieri--Vinogradov discrepancy & coprimality bounds -/

/-- Trivial discrepancy bound for `maxPiBetaDiscrepancy`:
$\varphi(q) \max_{(a,q)=1} |\pi_\beta(N; q, a) - \pi_{\beta,q}(N)/\varphi(q)| \le 2 N$
for $1 \le q \le N$. -/
theorem totient_mul_maxPiBetaDiscrepancy_le {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) (η : ℝ) :
    (q.totient : ℝ) * maxPiBetaDiscrepancy N η q ≤ 2 * (N : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have htot_le_q : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  rw [← le_div_iff₀' htot_pos, maxPiBetaDiscrepancy_def]
  have hsup : ((Finset.range q).filter (·.Coprime q)).sup (fun a : ℕ ↦
      Real.toNNReal |piBetaMod N η q a - piBetaCoprime N η q / (q.totient : ℝ)|) ≤
      Real.toNNReal (2 * (N : ℝ) / (q.totient : ℝ)) := by
    refine Finset.sup_le fun a _ ↦ Real.toNNReal_le_toNNReal ?_
    have h1_nn : 0 ≤ piBetaMod N η q a := by
      rw [piBetaMod_def]; exact Finset.sum_nonneg fun _ _ ↦ sonoMinorant_nonneg N η _
    have h2_nn : 0 ≤ piBetaCoprime N η q / (q.totient : ℝ) := by
      rw [piBetaCoprime_def]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sonoMinorant_nonneg N η _) htot_pos.le
    have h2_le : piBetaCoprime N η q / (q.totient : ℝ) ≤
        2 * (N : ℝ) / (q.totient : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ htot_pos.le
      rw [piBetaCoprime_def]
      calc ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q),
              sonoMinorant N η n
          ≤ ∑ _n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ sonoMinorant_le_one N η _
        _ = (((Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q)).card : ℝ) := by simp
        _ ≤ ((Finset.Ioc N (2 * N)).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = (N : ℝ) := by rw [Nat.card_Ioc, show 2 * N - N = N by omega]
        _ ≤ 2 * (N : ℝ) := by linarith
    have h1_le : piBetaMod N η q a ≤ 2 * (N : ℝ) / (q.totient : ℝ) := by
      rw [piBetaMod_def]
      have hcard_ioc :
          (((Finset.Ioc N (2 * N)).filter
            (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])).card : ℝ)
          ≤ (N : ℝ) / (q : ℝ) + 1 := by
        have hbij : ((Finset.Ioc N (2 * N)).filter
            (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])).card =
            ((Finset.Ico N (2 * N)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ ((a : ℤ) - 1) [ZMOD (q : ℤ)])).card := by
          refine Finset.card_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_)
            (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (fun m hm ↦ ?_)
          · rcases Finset.mem_filter.mp hn with ⟨hioc, hmod⟩
            rcases Finset.mem_Ioc.mp hioc with ⟨hgt, hle⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            exact hmod.sub_right 1
          · rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1 with ⟨h1, _⟩
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1 with ⟨h2, _⟩
            omega
          · rcases Finset.mem_filter.mp hm with ⟨hico, hmod⟩
            rcases Finset.mem_Ico.mp hico with ⟨hge, hlt⟩
            refine ⟨m + 1,
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩,
              by omega⟩
            simpa [Nat.cast_add] using hmod.add_right 1
        rw [hbij]
        linarith [(abs_le.mp (abs_card_Ico_modEq_sub_div_le N hq1 ((a : ℤ) - 1))).2]
      calc ∑ n ∈ (Finset.Ioc N (2 * N)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]),
              sonoMinorant N η n
          ≤ ∑ _n ∈ (Finset.Ioc N (2 * N)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]),
              (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ sonoMinorant_le_one N η _
        _ = (((Finset.Ioc N (2 * N)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])).card : ℝ) := by simp
        _ ≤ (N : ℝ) / (q : ℝ) + 1 := hcard_ioc
        _ ≤ 2 * (N : ℝ) / (q : ℝ) := by
            have h1q : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) :=
              (one_le_div hq_pos).mpr (Nat.cast_le.mpr hqN)
            have h2q :
                2 * (N : ℝ) / (q : ℝ) = (N : ℝ) / (q : ℝ) + (N : ℝ) / (q : ℝ) := by ring
            linarith
        _ ≤ 2 * (N : ℝ) / (q.totient : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) htot_pos htot_le_q
    rw [abs_le]; constructor <;> linarith
  have hcoe := NNReal.coe_le_coe.mpr hsup
  rwa [Real.coe_toNNReal _ (by positivity)] at hcoe

/-- Trivial discrepancy bound for `maxPiFlatDiscrepancy`:
$\varphi(q) \max_{(a,q)=1} |\pi^\flat(M; q, a) - \pi^\flat(M)/\varphi(q)| \le 2 M$
for $1 \le q \le M$. -/
theorem totient_mul_maxPiFlatDiscrepancy_le {M q : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    (q.totient : ℝ) * maxPiFlatDiscrepancy M q ≤ 2 * (M : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have htot_le_q : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  rw [← le_div_iff₀' htot_pos, maxPiFlatDiscrepancy_def]
  have hsup : ((Finset.range q).filter (·.Coprime q)).sup (fun a : ℕ ↦
      Real.toNNReal |(piFlatMod M q a : ℝ) - (piFlat M : ℝ) / (q.totient : ℝ)|) ≤
      Real.toNNReal (2 * (M : ℝ) / (q.totient : ℝ)) := by
    refine Finset.sup_le fun a _ ↦ Real.toNNReal_le_toNNReal ?_
    have h1_nn : 0 ≤ (piFlatMod M q a : ℝ) := Nat.cast_nonneg _
    have h2_nn : 0 ≤ (piFlat M : ℝ) / (q.totient : ℝ) := by positivity
    have h2_le : (piFlat M : ℝ) / (q.totient : ℝ) ≤ 2 * (M : ℝ) / (q.totient : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ htot_pos.le
      rw [piFlat_def]
      calc (((Finset.Ico M (2 * M)).filter Nat.Prime).card : ℝ)
          ≤ ((Finset.Ico M (2 * M)).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = (M : ℝ) := by rw [Nat.card_Ico, show 2 * M - M = M by omega]
        _ ≤ 2 * (M : ℝ) := by linarith
    have h1_le : (piFlatMod M q a : ℝ) ≤ 2 * (M : ℝ) / (q.totient : ℝ) := by
      rw [piFlatMod_def]
      have hsub : (Finset.Ico M (2 * M)).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) ⊆
          (Finset.Ico M (2 * M)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]) :=
        fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨h1, _, h2⟩
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
      have hc : (((Finset.Ico M (2 * M)).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card : ℝ) ≤
          (((Finset.Ico M (2 * M)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q])).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hico := (abs_le.mp (abs_card_Ico_modEq_sub_div_le M hq1 a)).2
      have h1q : (1 : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
        (one_le_div hq_pos).mpr (Nat.cast_le.mpr hqM)
      have h2q :
          2 * (M : ℝ) / (q : ℝ) = (M : ℝ) / (q : ℝ) + (M : ℝ) / (q : ℝ) := by ring
      calc _ ≤ (M : ℝ) / (q : ℝ) + 1 := by linarith
        _ ≤ 2 * (M : ℝ) / (q : ℝ) := by linarith
        _ ≤ 2 * (M : ℝ) / (q.totient : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) htot_pos htot_le_q
    rw [abs_le]; constructor <;> linarith
  have hcoe := NNReal.coe_le_coe.mpr hsup
  rwa [Real.coe_toNNReal _ (by positivity)] at hcoe

/-- Shared structural properties of the coordinatewise `lcm` product of a cross-coprime pair
$(v'_1, v'_2) \in \mathcal{D}_d(W, R_1) \times \mathcal{D}_d(W, R_2)$. -/
private lemma lcmProd_props {d W R₁ R₂ : ℕ} {v₁' v₂' : Fin d → ℕ}
    (hv1 : v₁' ∈ Nat.selbergSupportFinset d W R₁)
    (hv2 : v₂' ∈ Nat.selbergSupportFinset d W R₂)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (Pairwise fun i j ↦ (Nat.lcm (v₁' i) (v₂' i)).Coprime (Nat.lcm (v₁' j) (v₂' j))) ∧
    Squarefree (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) ∧
    (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)).Coprime W ∧
    (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) ≤ R₁ * R₂ := by
  rcases Nat.mem_selbergSupportFinset_iff.mp hv1 with ⟨h1_lt, h1_sq, h1_cop⟩
  rcases Nat.mem_selbergSupportFinset_iff.mp hv2 with ⟨h2_lt, h2_sq, h2_cop⟩
  have hpair1 : Pairwise fun i j ↦ (v₁' i).Coprime (v₁' j) := fun i j hij ↦ by
    have hdvd : v₁' i * v₁' j ∣ ∏ l, v₁' l := by
      have := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ v₁' (Finset.subset_univ _)
      rwa [Finset.prod_pair hij] at this
    exact Nat.coprime_of_squarefree_mul (h1_sq.squarefree_of_dvd hdvd)
  have hpair2 : Pairwise fun i j ↦ (v₂' i).Coprime (v₂' j) := fun i j hij ↦ by
    have hdvd : v₂' i * v₂' j ∣ ∏ l, v₂' l := by
      have := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ v₂' (Finset.subset_univ _)
      rwa [Finset.prod_pair hij] at this
    exact Nat.coprime_of_squarefree_mul (h2_sq.squarefree_of_dvd hdvd)
  have hlcm_pair : Pairwise fun i j ↦
      (Nat.lcm (v₁' i) (v₂' i)).Coprime (Nat.lcm (v₁' j) (v₂' j)) := fun i j hij ↦ by
    refine Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) ?_
    refine Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) ?_
    exact ((hpair1 hij).mul_right (hcross i j hij)).mul_left
      ((hcross j i hij.symm).symm.mul_right (hpair2 hij))
  have hlcm_sq : ∀ i, Squarefree (Nat.lcm (v₁' i) (v₂' i)) := fun i ↦ by
    have h1i := h1_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))
    have h2i := h2_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i))
    have h1_ne : v₁' i ≠ 0 := h1i.ne_zero
    have h2_ne : v₂' i ≠ 0 := h2i.ne_zero
    rw [Nat.squarefree_iff_prime_squarefree] at h1i h2i ⊢
    intro r hr hr2
    have hp_le := (Nat.factorization_le_iff_dvd (mul_ne_zero hr.ne_zero hr.ne_zero)
      (Nat.lcm_ne_zero h1_ne h2_ne)).mpr hr2 r
    rw [Nat.factorization_lcm h1_ne h2_ne, Finsupp.sup_apply] at hp_le
    have hrr : (r * r).factorization r = 2 := by
      rw [← sq, Nat.factorization_pow, smul_apply, hr.factorization_self]; norm_num
    rw [hrr] at hp_le
    rcases le_sup_iff.mp hp_le with h | h
    · exact h1i r hr (by rw [← sq]; exact (hr.pow_dvd_iff_le_factorization h1_ne).mpr h)
    · exact h2i r hr (by rw [← sq]; exact (hr.pow_dvd_iff_le_factorization h2_ne).mpr h)
  have hprod_sq : Squarefree (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i _ j _ hij ↦ Nat.coprime_iff_isRelPrime.mp (hlcm_pair hij)) fun i _ ↦ hlcm_sq i
  have hprod_copW : (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)).Coprime W :=
    Nat.Coprime.prod_left fun i _ ↦
      ((h1_cop.coprime_dvd_left (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))).mul_left
        (h2_cop.coprime_dvd_left
          (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i)))).coprime_dvd_left
        (Nat.lcm_dvd_mul _ _)
  have hprod_le : (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) ≤ R₁ * R₂ := by
    calc (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
        ≤ ∏ i : Fin d, (v₁' i * v₂' i) :=
          Finset.prod_le_prod fun i _ ↦ Nat.le_of_dvd
            (Nat.mul_pos (Nat.pos_of_ne_zero (h1_sq.squarefree_of_dvd
              (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))).ne_zero)
              (Nat.pos_of_ne_zero (h2_sq.squarefree_of_dvd
              (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i))).ne_zero))
            (Nat.lcm_dvd_mul _ _)
      _ = (∏ i, v₁' i) * (∏ i, v₂' i) := Finset.prod_mul_distrib
      _ ≤ R₁ * R₂ := Nat.mul_le_mul h1_lt.le h2_lt.le
  exact ⟨hlcm_pair, hprod_sq, hprod_copW, hprod_le⟩

/-- Fiber cardinality bound for the coordinatewise `lcm` product map. -/
private lemma card_lcmProd_fiber_le {d : ℕ} (P : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
    {M : ℕ} (hM0 : M ≠ 0) :
    (P.filter (fun p ↦ (∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)) = M)).card ≤
      M.divisors.card ^ (2 * d) := by
  let D_pi := Fintype.piFinset (fun _ : Fin d ↦ M.divisors)
  have hsub : P.filter (fun p ↦ (∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)) = M) ⊆
      D_pi ×ˢ D_pi := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans
        (Finset.dvd_prod_of_mem (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i)), hM0⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans
        (Finset.dvd_prod_of_mem (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i)), hM0⟩
  calc _ ≤ (D_pi ×ˢ D_pi).card := Finset.card_le_card hsub
    _ = M.divisors.card ^ d * M.divisors.card ^ d := by
        simp [D_pi, Finset.card_product, Fintype.card_piFinset]
    _ = M.divisors.card ^ (2 * d) := by rw [← _root_.pow_add, two_mul]

/-- Unified Cauchy--Schwarz Bombieri--Vinogradov reduction for cross-coprime double sums over
`Nat.selbergSupportFinset d W R₁ × Nat.selbergSupportFinset d W R₂`. -/
theorem sum_selbergSupport_discrepancy_le {d W R₁ R₂ Q_sq : ℕ}
    (hW_sq : Squarefree W) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hQ : R₁ * R₂ ≤ Q_sq)
    {X : ℝ} (hX : 0 ≤ X) {D : ℕ → ℝ} (hD_nn : ∀ q, 0 ≤ D q)
    (hD_triv : ∀ q, 1 ≤ q → q ≤ W * Q_sq → (q.totient : ℝ) * D q ≤ 2 * X) :
    (∑ v₁' ∈ Nat.selbergSupportFinset d W R₁,
      ∑ v₂' ∈ Nat.selbergSupportFinset d W R₂,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          D (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
        else 0) ≤
      Real.sqrt (2 * X * (4 * (1 + Real.log (Q_sq : ℝ))) ^ (2 ^ (4 * d))) *
        Real.sqrt (∑ q ∈ Finset.Icc 1 (W * Q_sq),
          ((ArithmeticFunction.moebius q : ℝ) ^ 2) * D q) := by
  have hW1 : 1 ≤ W := Nat.pos_of_ne_zero hW_sq.ne_zero
  have hQ1 : 1 ≤ Q_sq := le_trans (Nat.mul_pos hR₁ hR₂) hQ
  let lcmProd : (Fin d → ℕ) × (Fin d → ℕ) → ℕ :=
    fun p ↦ ∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)
  let P := (Nat.selbergSupportFinset d W R₁ ×ˢ Nat.selbergSupportFinset d W R₂).filter
    (fun p ↦ ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (p.1 i₁).Coprime (p.2 i₂))
  have hmaps : ∀ p ∈ P, lcmProd p ∈ Nat.sqfreeCoprimeFinset W Q_sq := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hcross⟩
    rcases Finset.mem_product.mp hprod with ⟨hv1, hv2⟩
    obtain ⟨_, hsq, hcop, hle⟩ := lcmProd_props hv1 hv2 hcross
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
      ⟨Nat.pos_of_ne_zero hsq.ne_zero, hle.trans hQ, hsq, hcop⟩
  have hfiber_le :
      (∑ v₁' ∈ Nat.selbergSupportFinset d W R₁,
        ∑ v₂' ∈ Nat.selbergSupportFinset d W R₂,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            D (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤
      ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, (M.divisors.card : ℝ) ^ (2 * d) * D (W * M) := by
    have heq :
        (∑ v₁' ∈ Nat.selbergSupportFinset d W R₁,
          ∑ v₂' ∈ Nat.selbergSupportFinset d W R₂,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              D (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
            else 0) =
        ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
          ((P.filter (fun p ↦ lcmProd p = M)).card : ℝ) * D (W * M) := by
      rw [← Finset.sum_product', ← Finset.sum_filter,
        ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ D (W * lcmProd p))]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    refine Finset.sum_le_sum fun M hM ↦ ?_
    have hM0 : M ≠ 0 := (Nat.mem_sqfreeCoprimeFinset_iff.mp hM).2.2.1.ne_zero
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_lcmProd_fiber_le P hM0) (hD_nn _)
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Nat.sqfreeCoprimeFinset W Q_sq)
    (fun M ↦ (M.divisors.card : ℝ) ^ (2 * d) * Real.sqrt (D (W * M)))
    (fun M ↦ Real.sqrt (D (W * M)))
  have hcs :
      (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, (M.divisors.card : ℝ) ^ (2 * d) * D (W * M)) ≤
      Real.sqrt (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
          ((M.divisors.card : ℝ) ^ (2 * d)) ^ 2 * D (W * M)) *
        Real.sqrt (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, D (W * M)) := by
    have hrew1 :
        (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, (M.divisors.card : ℝ) ^ (2 * d) * D (W * M)) =
        ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
          ((M.divisors.card : ℝ) ^ (2 * d) * Real.sqrt (D (W * M))) * Real.sqrt (D (W * M)) :=
      Finset.sum_congr rfl fun M _ ↦ by rw [mul_assoc, Real.mul_self_sqrt (hD_nn _)]
    have hrew2 :
        (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
          ((M.divisors.card : ℝ) ^ (2 * d) * Real.sqrt (D (W * M))) ^ 2) =
        ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
          ((M.divisors.card : ℝ) ^ (2 * d)) ^ 2 * D (W * M) :=
      Finset.sum_congr rfl fun M _ ↦ by rw [mul_pow, Real.sq_sqrt (hD_nn _)]
    have hrew3 :
        (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, (Real.sqrt (D (W * M))) ^ 2) =
        ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, D (W * M) :=
      Finset.sum_congr rfl fun M _ ↦ Real.sq_sqrt (hD_nn _)
    rw [hrew1,
      ← Real.sqrt_mul (Finset.sum_nonneg fun M _ ↦ mul_nonneg (by positivity) (hD_nn _)),
      ← hrew2, ← hrew3]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hf1 :
      (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
        ((M.divisors.card : ℝ) ^ (2 * d)) ^ 2 * D (W * M)) ≤
      2 * X * (4 * (1 + Real.log (Q_sq : ℝ))) ^ (2 ^ (4 * d)) := by
    set K : ℕ := 2 ^ (4 * d)
    have hsub : Nat.sqfreeCoprimeFinset W Q_sq ⊆ (Finset.Icc 1 Q_sq).filter Squarefree := by
      intro M hM
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨h1, hle, hsq, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hsq⟩
    have hterm : ∀ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
        ((M.divisors.card : ℝ) ^ (2 * d)) ^ 2 * D (W * M) ≤
        2 * X * ((K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)) := fun M hM ↦ by
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, hM_sq, hM_copW⟩
      have hWM_tot : (W * M).totient = W.totient * M.totient := Nat.totient_mul hM_copW.symm
      have hWM1 : 1 ≤ W * M := Nat.mul_pos hW1 hM1
      have hWM_le : W * M ≤ W * Q_sq := Nat.mul_le_mul_left W hM_le
      have hD_le : D (W * M) ≤ 2 * X / (M.totient : ℝ) := by
        have htot_pos : (0 : ℝ) < (W * M).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hWM1)
        have h1 : D (W * M) ≤ 2 * X / ((W * M).totient : ℝ) :=
          (le_div_iff₀' htot_pos).mpr (hD_triv (W * M) hWM1 hWM_le)
        have hge : (M.totient : ℝ) ≤ ((W * M).totient : ℝ) := by
          rw [hWM_tot, Nat.cast_mul]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _)
            (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hW1))
        exact h1.trans (div_le_div_of_nonneg_left (by positivity)
          (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM1)) hge)
      have hnum_eq : ((M.divisors.card : ℝ) ^ (2 * d)) ^ 2 = (K : ℝ) ^ M.primeFactors.card := by
        rw [card_divisors_eq_two_pow_primeFactors hM_sq, ← pow_mul, ← pow_mul,
          show M.primeFactors.card * (2 * d * 2) = (4 * d) * M.primeFactors.card by ring,
          pow_mul]
        dsimp [K]; norm_cast
      rw [hnum_eq]
      calc (K : ℝ) ^ M.primeFactors.card * D (W * M)
          ≤ (K : ℝ) ^ M.primeFactors.card * (2 * X / (M.totient : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_le (by positivity)
        _ = 2 * X * ((K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)) := by ring
    calc _ ≤ ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
              2 * X * ((K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = 2 * X * ∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
            (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * X * ∑ M ∈ (Finset.Icc 1 Q_sq).filter Squarefree,
            (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
              (by positivity)
      _ ≤ 2 * X * (4 * (1 + Real.log (Q_sq : ℝ))) ^ K :=
            mul_le_mul_of_nonneg_left
              (Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le K hQ1) (by positivity)
  have hf2 :
      (∑ M ∈ Nat.sqfreeCoprimeFinset W Q_sq, D (W * M)) ≤
      ∑ q ∈ Finset.Icc 1 (W * Q_sq), ((ArithmeticFunction.moebius q : ℝ) ^ 2) * D q := by
    have hinj : Set.InjOn (fun M : ℕ ↦ W * M) (Nat.sqfreeCoprimeFinset W Q_sq : Set ℕ) :=
      fun _ _ _ _ h ↦ mul_right_injective₀ (by omega : W ≠ 0) h
    have hsub : (Nat.sqfreeCoprimeFinset W Q_sq).image (fun M : ℕ ↦ W * M) ⊆
        Finset.Icc 1 (W * Q_sq) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨M, hM, rfl⟩
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨h1, hle, _, _⟩
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hW1 h1, Nat.mul_le_mul_left W hle⟩
    have hmu1 : ∀ M ∈ Nat.sqfreeCoprimeFinset W Q_sq,
        D (W * M) = ((ArithmeticFunction.moebius (W * M) : ℝ) ^ 2) * D (W * M) := fun M hM ↦ by
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨_, _, hM_sq, hM_copW⟩
      have hWM_sq : Squarefree (W * M) := (Nat.squarefree_mul hM_copW.symm).mpr ⟨hW_sq, hM_sq⟩
      rw [moebius_sq_real_eq_ite]; simp only [hWM_sq, ↓reduceIte, one_mul]
    rw [Finset.sum_congr rfl hmu1,
      ← Finset.sum_image (f := fun q ↦ ((ArithmeticFunction.moebius q : ℝ) ^ 2) * D q) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun q _ _ ↦ mul_nonneg (sq_nonneg _) (hD_nn q)
  exact hfiber_le.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hf1) (Real.sqrt_le_sqrt hf2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Coprimality discrepancy for Sono's minorant:
$0 \le \pi_{\beta,1}(N) - \pi_{\beta,q}(N) \le 2\,\omega(q)\,N^{1 - \eta}$. -/
theorem piBetaCoprime_one_sub_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (η : ℝ) :
    0 ≤ piBetaCoprime N η 1 - piBetaCoprime N η q ∧
    piBetaCoprime N η 1 - piBetaCoprime N η q ≤
      2 * (q.primeFactors.card : ℝ) * (N : ℝ) ^ (1 - η) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq0 : q ≠ 0 := by omega
  rw [piBetaCoprime_def, piBetaCoprime_def]
  have hcop1 :
      (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime 1) = Finset.Ioc N (2 * N) := by
    ext n; simp
  rw [hcop1]
  have hsub :
      (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q) ⊆ Finset.Ioc N (2 * N) :=
    Finset.filter_subset _ _
  have hdiff :
      (∑ n ∈ Finset.Ioc N (2 * N), sonoMinorant N η n) -
        (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q),
          sonoMinorant N η n) =
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ ¬ n.Coprime q),
        sonoMinorant N η n := by
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ sonoMinorant_nonneg N η _, ?_⟩
  let bad := (Finset.Ioc N (2 * N)).filter
    (fun n : ℕ ↦ ¬ n.Coprime q ∧ IsSonoMinorantNumber N η n)
  have hsum_bad :
      (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ ¬ n.Coprime q),
        sonoMinorant N η n) ≤
      (bad.card : ℝ) := by
    have hle : ∀ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ ¬ n.Coprime q),
        sonoMinorant N η n ≤ if IsSonoMinorantNumber N η n then (1 : ℝ) else 0 := fun n _ ↦ by
      rw [sonoMinorant_def]
    calc _ ≤ ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ ¬ n.Coprime q),
            (if IsSonoMinorantNumber N η n then (1 : ℝ) else 0) := Finset.sum_le_sum hle
      _ = (bad.card : ℝ) := by rw [Finset.sum_boole, Finset.filter_filter]
  let P_gt := q.primeFactors.filter (fun p : ℕ ↦ (N : ℝ) ^ η < (p : ℝ))
  have hcov :
      bad ⊆ P_gt.biUnion (fun p ↦ (Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hioc, hncop, hmin⟩
    rw [isSonoMinorantNumber_iff] at hmin
    rcases hmin with ⟨p₁, p₂, hp₁, hp₂, hp1_gt, hp1_le, hp2_gt, rfl⟩
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hncop
    have hp_n : p ∣ p₁ * p₂ := hp_dvd.trans (Nat.gcd_dvd_left _ _)
    have hp_q : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right _ _)
    have hp_gt : (N : ℝ) ^ η < (p : ℝ) := by
      rcases hp.dvd_mul.mp hp_n with h1 | h2
      · rwa [(Nat.prime_dvd_prime_iff_eq hp hp₁).mp h1]
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp₂).mp h2]
        exact hp1_gt.trans (hp1_le.trans_lt hp2_gt)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_q, hq0⟩, hp_gt⟩,
      Finset.mem_filter.mpr ⟨hioc, hp_n⟩⟩
  have hterm : ∀ p ∈ P_gt,
      (((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).card : ℝ) ≤
        2 * (N : ℝ) ^ (1 - η) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_gt⟩
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hcard_le : ((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).card ≤ 2 * N / p := by
      have hinj : Set.InjOn (fun n : ℕ ↦ n / p)
          (((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n) : Finset ℕ) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hn₁).2
        have h2 := (Finset.mem_filter.mp hn₂).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hmaps : ((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).image (fun n ↦ n / p) ⊆
          Finset.Icc 1 (2 * N / p) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hioc, hdvd⟩
        rcases Finset.mem_Ioc.mp hioc with ⟨hgt, hle⟩
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_pr.pos,
          Nat.div_le_div_right hle⟩
      calc ((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).card
          = (((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).image (fun n ↦ n / p)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (2 * N / p)).card := Finset.card_le_card hmaps
        _ = 2 * N / p := by simp
    have hcast_div : ((2 * N / p : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / (p : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hp_pr.pos)]
      exact_mod_cast Nat.div_mul_le_self (2 * N) p
    calc (((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).card : ℝ)
        ≤ ((2 * N / p : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (2 * (N : ℝ)) / (p : ℝ) := hcast_div
      _ ≤ (2 * (N : ℝ)) / (N : ℝ) ^ η :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN_pos η) hp_gt.le
      _ = 2 * (N : ℝ) ^ (1 - η) := by
          rw [Real.rpow_sub hN_pos, Real.rpow_one, mul_div_assoc]
  have hbad_le : (bad.card : ℝ) ≤
      ∑ p ∈ P_gt, (((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc _ ≤ (bad.card : ℝ) := hsum_bad
    _ ≤ ∑ p ∈ P_gt, (((Finset.Ioc N (2 * N)).filter (fun n ↦ p ∣ n)).card : ℝ) :=
        hbad_le
    _ ≤ ∑ _p ∈ P_gt, (2 * (N : ℝ) ^ (1 - η)) := Finset.sum_le_sum hterm
    _ = (P_gt.card : ℝ) * (2 * (N : ℝ) ^ (1 - η)) := by simp
    _ ≤ (q.primeFactors.card : ℝ) * (2 * (N : ℝ) ^ (1 - η)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
    _ = 2 * (q.primeFactors.card : ℝ) * (N : ℝ) ^ (1 - η) := by ring

/-- Cross-coprime double sum of $1 / \varphi(\prod_i \mathrm{lcm}(v'_{1,i}, v'_{2,i}))$ bounded by
$(4 (1 + \log (R^2)))^{2^{2d}}$. -/
theorem sum_selbergSupport_inv_totient_lcm_le {d W R : ℕ} (hR : 1 ≤ R) :
    (∑ v₁' ∈ Nat.selbergSupportFinset d W R,
      ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          (∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ))⁻¹
        else 0) ≤
      (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ (2 ^ (2 * d)) := by
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  let lcmProd : (Fin d → ℕ) × (Fin d → ℕ) → ℕ :=
    fun p ↦ ∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)
  let P := (Nat.selbergSupportFinset d W R ×ˢ Nat.selbergSupportFinset d W R).filter
    (fun p ↦ ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (p.1 i₁).Coprime (p.2 i₂))
  let S := (Finset.Icc 1 (R ^ 2)).filter Squarefree
  have hmaps : ∀ p ∈ P, lcmProd p ∈ S := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hcross⟩
    rcases Finset.mem_product.mp hprod with ⟨hv1, hv2⟩
    obtain ⟨_, hsq, _, hle⟩ := lcmProd_props hv1 hv2 hcross
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, by rwa [sq]⟩, hsq⟩
  have htot_eq : ∀ p ∈ P,
      (∏ i : Fin d, ((Nat.lcm (p.1 i) (p.2 i)).totient : ℝ)) = ((lcmProd p).totient : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hcross⟩
    rcases Finset.mem_product.mp hprod with ⟨hv1, hv2⟩
    obtain ⟨hlcm_pair, _, _, _⟩ := lcmProd_props hv1 hv2 hcross
    rw [← Nat.cast_prod]
    congr 1
    have haux : ∀ (T : Finset (Fin d)),
        (∏ i ∈ T, Nat.lcm (p.1 i) (p.2 i)).totient =
          ∏ i ∈ T, (Nat.lcm (p.1 i) (p.2 i)).totient := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Nat.totient_mul (Nat.Coprime.prod_right fun b hb ↦
            hlcm_pair (ne_of_mem_of_not_mem hb ha).symm), ih]
    exact (haux Finset.univ).symm
  have heq :
      (∑ v₁' ∈ Nat.selbergSupportFinset d W R,
        ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            (∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ))⁻¹
          else 0) =
      ∑ M ∈ S, ((P.filter (fun p ↦ lcmProd p = M)).card : ℝ) * (M.totient : ℝ)⁻¹ := by
    rw [← Finset.sum_product', ← Finset.sum_filter,
      Finset.sum_congr rfl (fun p hp ↦ by rw [htot_eq p hp]),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ ((lcmProd p).totient : ℝ)⁻¹)]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [heq]
  set K : ℕ := 2 ^ (2 * d)
  have hfiber : ∀ M ∈ S,
      ((P.filter (fun p ↦ lcmProd p = M)).card : ℝ) * (M.totient : ℝ)⁻¹ ≤
      (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨_, hM_sq⟩
    have hpow : (M.divisors.card : ℝ) ^ (2 * d) = (K : ℝ) ^ M.primeFactors.card := by
      rw [card_divisors_eq_two_pow_primeFactors hM_sq, ← pow_mul, mul_comm, pow_mul]
      dsimp [K]; norm_cast
    rw [div_eq_mul_inv, ← hpow]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_lcmProd_fiber_le P hM_sq.ne_zero) (by positivity)
  calc _ ≤ ∑ M ∈ S, (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) :=
        Finset.sum_le_sum hfiber
    _ ≤ (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ K :=
        Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le K hR2

end PaperLib.SemiprimeSieve
