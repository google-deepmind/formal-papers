module

public import PaperLib.NumberTheory.LehmerSequence.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Rank of Appearance and Lifting the Exponent for Lehmer Sequences

This module defines the rank of appearance $\varrho(m)$ and the prime entry valuation
$\kappa(p) = \nu_p(\widetilde{u}_{\varrho(p)})$ of an integer Lehmer sequence, proves existence of
positive multiples for every modulus $m \ge 1$ coprime to $|c_2|$ via the pigeonhole principle on
$(\mathbb{Z}/m\mathbb{Z})^2$ together with the prime lower bound $\varrho(p) \ge 3$, establishes
the divisibility characterization
$(m : \mathbb{Z}) \mid \widetilde{u}_k \iff \gcd(m, |c_2|) = 1 \land \varrho(m) \mid k$ for any
Lehmer pair, and proves the odd-prime and dyadic Lifting the Exponent valuation formulas together
with the prime-power rank formulas for $\varrho(p^k)$ and $\varrho(2^k)$.

## Main declarations

* `lehmerRank`, `lehmerEntryVal`: rank of appearance $\varrho(m)$ and entry valuation
  $\kappa(p) = \nu_p(\widetilde{u}_{\varrho(p)})$ for `lehmerSeqInt`.
* `exists_pos_dvd_lehmerSeqInt`, `lehmerRank_pos`, `pos_and_coprime_of_lehmerRank_pos`,
  `dvd_lehmerSeqInt_lehmerRank`, `lehmerRank_le_of_dvd`: existence, positivity, coprimality,
  divisibility, and minimality of $\varrho(m)$ when $m \ge 1$ and $\gcd(m, |c_2|) = 1$.
* `three_le_lehmerRank_of_prime`, `three_le_lehmerRank_mul_of_prime`: lower bounds
  $\varrho(p) \ge 3$ and $\varrho(p) t \ge 3$ ($t \ge 1$) for primes $p$ coprime to $|c_2|$.
* `IsLehmerPair.dvd_lehmerSeqInt_iff`: divisibility characterization
  $(m : \mathbb{Z}) \mid \widetilde{u}_k \iff \gcd(m, |c_2|) = 1 \land \varrho(m) \mid k$.
* `IsLehmerPair.padicValInt_lehmerSeqInt_prime_mul`,
  `IsLehmerPair.padicValInt_lehmerSeqInt_mul_of_coprime`, `IsLehmerPair.lehmerRank_prime_pow`:
  odd-prime Lifting the Exponent and prime-power rank formula
  $\varrho(p^k) = p^{k - \kappa(p)} \varrho(p)$.
* `IsLehmerPair.padicValInt_two_lehmerSeqInt_two_mul`,
  `IsLehmerPair.padicValInt_two_lehmerSeqInt_mul_of_odd`, `IsLehmerPair.lehmerRank_two_pow`:
  dyadic Lifting the Exponent and dyadic rank formula
  $\varrho(2^k) = 2^{k - \nu_2(\widetilde{u}_{\varrho(4)})} \varrho(4)$ for $k \ge 2$.
-/

@[expose] public section

section LehmerRankDefinitions

/-- The rank of appearance $\varrho(m)$ of a natural number $m$ in the integer Lehmer sequence
$(\widetilde{u}_k)_{k \ge 0}$ with parameters $(c_1, c_2)$: if $m \ge 1$, $\gcd(m, |c_2|) = 1$,
and there exists $k \ge 1$ with $(m : \mathbb{Z}) \mid \widetilde{u}_k$, then $\varrho(m)$ is the
least such $k$; otherwise $\varrho(m) = 0$. -/
noncomputable def lehmerRank (c₁ c₂ : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m ∧ Nat.Coprime m c₂.natAbs then
    sInf {k : ℕ | 1 ≤ k ∧ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k}
  else
    0

/-- Definitional unfolding of `lehmerRank`. -/
lemma lehmerRank_def (c₁ c₂ : ℤ) (m : ℕ) :
    lehmerRank c₁ c₂ m =
      if 1 ≤ m ∧ Nat.Coprime m c₂.natAbs then
        sInf {k : ℕ | 1 ≤ k ∧ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k}
      else
        0 :=
  rfl

/-- Boundary value $\varrho(0) = 0$ of `lehmerRank`. -/
@[simp, grind =]
theorem lehmerRank_zero (c₁ c₂ : ℤ) : lehmerRank c₁ c₂ 0 = 0 := by
  simp [lehmerRank_def]

/-- Rank of appearance $\varrho(1) = 1$ for any integer Lehmer parameters $(c_1, c_2)$. -/
@[simp, grind =]
theorem lehmerRank_one (c₁ c₂ : ℤ) : lehmerRank c₁ c₂ 1 = 1 := by
  rw [lehmerRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, Nat.coprime_one_left _⟩ h]
  have hmem : 1 ∈ {k : ℕ | 1 ≤ k ∧ (1 : ℤ) ∣ lehmerSeqInt c₁ c₂ k} := ⟨le_rfl, one_dvd _⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

/-- When $\gcd(m, |c_2|) \ne 1$, `lehmerRank` evaluates to $0$. -/
theorem lehmerRank_eq_zero_of_not_coprime {c₁ c₂ : ℤ} {m : ℕ}
    (hncop : ¬ Nat.Coprime m c₂.natAbs) :
    lehmerRank c₁ c₂ m = 0 := by
  simp [lehmerRank_def, hncop]

/-- Positivity of `lehmerRank` implies that the modulus is positive and coprime to $|c_2|$. -/
theorem pos_and_coprime_of_lehmerRank_pos {c₁ c₂ : ℤ} {m : ℕ}
    (hr : 1 ≤ lehmerRank c₁ c₂ m) :
    1 ≤ m ∧ Nat.Coprime m c₂.natAbs := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [lehmerRank_zero] at hr; omega
    · exact hm
  · by_contra hncop
    rw [lehmerRank_eq_zero_of_not_coprime hncop] at hr
    omega

/-- When no positive index $k \ge 1$ satisfies $(m : \mathbb{Z}) \mid \widetilde{u}_k$,
`lehmerRank` evaluates to $0$. -/
theorem lehmerRank_eq_zero_of_forall_not_dvd {c₁ c₂ : ℤ} {m : ℕ}
    (hndvd : ∀ k : ℕ, 1 ≤ k → ¬ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k) :
    lehmerRank c₁ c₂ m = 0 := by
  have hempty : {k : ℕ | 1 ≤ k ∧ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hk1, hkd⟩
    exact hndvd k hk1 hkd
  simp [lehmerRank_def, hempty]

/-- Minimality of `lehmerRank`: if $m \ge 1$, $\gcd(m, |c_2|) = 1$, $k \ge 1$, and
$(m : \mathbb{Z}) \mid \widetilde{u}_k$, then $\varrho(m) \le k$. -/
theorem lehmerRank_le_of_dvd {c₁ c₂ : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime m c₂.natAbs) (hk : 1 ≤ k)
    (hdvd : (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k) :
    lehmerRank c₁ c₂ m ≤ k := by
  rw [lehmerRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hcop⟩ h]
  exact Nat.sInf_le ⟨hk, hdvd⟩

/-- The entry valuation $\kappa(p) = \nu_p(\widetilde{u}_{\varrho(p)})$ of a natural number $p$
in the integer Lehmer sequence with parameters $(c_1, c_2)$. -/
noncomputable def lehmerEntryVal (c₁ c₂ : ℤ) (p : ℕ) : ℕ :=
  padicValInt p (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p))

/-- Definitional unfolding of `lehmerEntryVal` via `padicValInt` and `lehmerRank`. -/
lemma lehmerEntryVal_def (c₁ c₂ : ℤ) (p : ℕ) :
    lehmerEntryVal c₁ c₂ p = padicValInt p (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p)) :=
  rfl

/-- Boundary value $\kappa(0) = 0$ of `lehmerEntryVal`. -/
@[simp, grind =]
theorem lehmerEntryVal_zero (c₁ c₂ : ℤ) : lehmerEntryVal c₁ c₂ 0 = 0 := by
  rw [lehmerEntryVal_def, lehmerRank_zero, lehmerSeqInt_zero, padicValInt.zero]

end LehmerRankDefinitions

section LehmerRankExistence

private lemma zmod_eq_of_mul_c2_eq {m : ℕ} {c₂ x y : ℤ} (hcop : Nat.Coprime m c₂.natAbs)
    (h : (c₂ : ZMod m) * (x : ZMod m) = (c₂ : ZMod m) * (y : ZMod m)) :
    (x : ZMod m) = (y : ZMod m) := by
  have h0 : ((c₂ * (x - y) : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [mul_sub, h, sub_self]
  have h1 : (m : ℤ) ∣ c₂ * (x - y) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0
  have h2 : m ∣ c₂.natAbs * (x - y).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1)
  have h3 : (m : ℤ) ∣ x - y :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop.dvd_of_dvd_mul_left h2))
  have h4 : ((x - y : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr h3
  push_cast at h4
  exact sub_eq_zero.mp h4

private lemma zmod_mul_lehmerSeqInt_eq (c₁ c₂ : ℤ) (m n : ℕ) :
    (c₂ : ZMod m) * (lehmerSeqInt c₁ c₂ n : ZMod m) =
      (((if Even n then 1 else c₁) : ℤ) : ZMod m) * (lehmerSeqInt c₁ c₂ (n + 1) : ZMod m) -
        (lehmerSeqInt c₁ c₂ (n + 2) : ZMod m) := by
  have hsub : c₂ * lehmerSeqInt c₁ c₂ n =
      (if Even n then 1 else c₁) * lehmerSeqInt c₁ c₂ (n + 1) - lehmerSeqInt c₁ c₂ (n + 2) := by
    linarith [lehmerSeqInt_add_two c₁ c₂ n]
  simpa using congrArg (Int.cast (R := ZMod m)) hsub

private lemma zmod_lehmerSeqInt_shift_eq {c₁ c₂ : ℤ} {m : ℕ}
    (hcop : Nat.Coprime m c₂.natAbs) {i j : ℕ} (hij : i ≤ j)
    (heven : (lehmerSeqInt c₁ c₂ (2 * i) : ZMod m) = (lehmerSeqInt c₁ c₂ (2 * j) : ZMod m))
    (hodd : (lehmerSeqInt c₁ c₂ (2 * i + 1) : ZMod m) =
      (lehmerSeqInt c₁ c₂ (2 * j + 1) : ZMod m)) :
    ∀ t : ℕ, t ≤ 2 * i →
      (lehmerSeqInt c₁ c₂ (2 * i - t) : ZMod m) =
        (lehmerSeqInt c₁ c₂ (2 * j - t) : ZMod m) ∧
      (lehmerSeqInt c₁ c₂ (2 * i - t + 1) : ZMod m) =
        (lehmerSeqInt c₁ c₂ (2 * j - t + 1) : ZMod m)
  | 0, _ => ⟨heven, hodd⟩
  | t + 1, ht => by
    obtain ⟨ih0, ih1⟩ := zmod_lehmerSeqInt_shift_eq hcop hij heven hodd t (by omega)
    have hidx_i1 : 2 * i - (t + 1) + 1 = 2 * i - t := by omega
    have hidx_j1 : 2 * j - (t + 1) + 1 = 2 * j - t := by omega
    refine ⟨?_, by rwa [hidx_i1, hidx_j1]⟩
    have hidx_i2 : 2 * i - (t + 1) + 2 = 2 * i - t + 1 := by omega
    have hidx_j2 : 2 * j - (t + 1) + 2 = 2 * j - t + 1 := by omega
    have hpar_eq : Even (2 * i - (t + 1)) ↔ Even (2 * j - (t + 1)) := by
      have hdiff : 2 * j - (t + 1) = (2 * i - (t + 1)) + 2 * (j - i) := by omega
      rw [hdiff]
      exact ⟨fun h ↦ h.add (even_two_mul _), fun h ↦ by
        rcases Nat.even_or_odd (2 * i - (t + 1)) with he | ho
        · exact he
        · exfalso; exact Nat.not_odd_iff_even.mpr h (ho.add_even (even_two_mul _))⟩
    have hcoeff : (if Even (2 * i - (t + 1)) then (1 : ℤ) else c₁) =
        (if Even (2 * j - (t + 1)) then (1 : ℤ) else c₁) := by
      by_cases hp : Even (2 * i - (t + 1))
      · simp [hp, hpar_eq.mp hp]
      · simp [hp, mt hpar_eq.mpr hp]
    refine zmod_eq_of_mul_c2_eq hcop ?_
    have hi_cast := zmod_mul_lehmerSeqInt_eq c₁ c₂ m (2 * i - (t + 1))
    have hj_cast := zmod_mul_lehmerSeqInt_eq c₁ c₂ m (2 * j - (t + 1))
    rw [hidx_i1, hidx_i2] at hi_cast
    rw [hidx_j1, hidx_j2] at hj_cast
    rw [hi_cast, hj_cast, hcoeff, ih0, ih1]

/-- For any integer parameters $(c_1, c_2)$ and every $m \ge 1$ coprime to $|c_2|$, there exists
$k \ge 1$ such that $(m : \mathbb{Z}) \mid \widetilde{u}_k$. -/
theorem exists_pos_dvd_lehmerSeqInt (c₁ : ℤ) {c₂ : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime m c₂.natAbs) :
    ∃ k : ℕ, 1 ≤ k ∧ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let f : Fin (m ^ 2 + 1) → ZMod m × ZMod m := fun r ↦
    ((lehmerSeqInt c₁ c₂ (2 * r.val) : ZMod m),
      (lehmerSeqInt c₁ c₂ (2 * r.val + 1) : ZMod m))
  have hcard : Fintype.card (ZMod m × ZMod m) < Fintype.card (Fin (m ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hwlog : ∃ i j : ℕ, i < j ∧
      (lehmerSeqInt c₁ c₂ (2 * i) : ZMod m) = (lehmerSeqInt c₁ c₂ (2 * j) : ZMod m) ∧
      (lehmerSeqInt c₁ c₂ (2 * i + 1) : ZMod m) =
        (lehmerSeqInt c₁ c₂ (2 * j + 1) : ZMod m) := by
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · exact ⟨r₁.val, r₂.val, hlt, (Prod.mk.inj hfeq).1, (Prod.mk.inj hfeq).2⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨r₂.val, r₁.val, hgt, (Prod.mk.inj hfeq).1.symm, (Prod.mk.inj hfeq).2.symm⟩
  obtain ⟨i, j, hij, heven, hodd⟩ := hwlog
  have hshift := (zmod_lehmerSeqInt_shift_eq hcop hij.le heven hodd (2 * i) le_rfl).1
  have hsub_i : 2 * i - 2 * i = 0 := by omega
  have hsub_j : 2 * j - 2 * i = 2 * (j - i) := by omega
  rw [hsub_i, hsub_j, lehmerSeqInt_zero, Int.cast_zero] at hshift
  refine ⟨2 * (j - i), by omega, ?_⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hshift.symm

/-- For any integer parameters $(c_1, c_2)$ and every $m \ge 1$ coprime to $|c_2|$, the rank of
appearance $\varrho(m)$ is positive. -/
theorem lehmerRank_pos (c₁ : ℤ) {c₂ : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime m c₂.natAbs) :
    1 ≤ lehmerRank c₁ c₂ m := by
  have hex : {k : ℕ | 1 ≤ k ∧ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k}.Nonempty :=
    exists_pos_dvd_lehmerSeqInt c₁ hm hcop
  rw [lehmerRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hcop⟩ h]
  exact (Nat.sInf_mem hex).1

/-- For any integer parameters $(c_1, c_2)$ and every $m \ge 1$ coprime to $|c_2|$,
$(m : \mathbb{Z}) \mid \widetilde{u}_{\varrho(m)}$. -/
theorem dvd_lehmerSeqInt_lehmerRank (c₁ : ℤ) {c₂ : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime m c₂.natAbs) :
    (m : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ m) := by
  have hex : {k : ℕ | 1 ≤ k ∧ (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k}.Nonempty :=
    exists_pos_dvd_lehmerSeqInt c₁ hm hcop
  rw [lehmerRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hcop⟩ h]
  exact (Nat.sInf_mem hex).2

/-- For any integer parameters $(c_1, c_2)$ and any prime $p$ with $\gcd(p, |c_2|) = 1$, the rank
of appearance satisfies $\varrho(p) \ge 3$. -/
theorem three_le_lehmerRank_of_prime (c₁ : ℤ) {c₂ : ℤ} {p : ℕ} (hp : p.Prime)
    (hpc2 : Nat.Coprime p c₂.natAbs) :
    3 ≤ lehmerRank c₁ c₂ p := by
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ p := lehmerRank_pos c₁ hp.one_lt.le hpc2
  have hdvd : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ p) :=
    dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hpc2
  have hne1 : lehmerRank c₁ c₂ p ≠ 1 := by
    intro h1
    rw [h1, lehmerSeqInt_one] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hne2 : lehmerRank c₁ c₂ p ≠ 2 := by
    intro h2
    rw [h2, lehmerSeqInt_two] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  omega

/-- For any integer parameters $(c_1, c_2)$, any prime $p$ with $\gcd(p, |c_2|) = 1$, and any
integer $t \ge 1$, the rank multiple satisfies $\varrho(p) t \ge 3$. -/
theorem three_le_lehmerRank_mul_of_prime (c₁ : ℤ) {c₂ : ℤ} {p t : ℕ} (hp : p.Prime)
    (hpc2 : Nat.Coprime p c₂.natAbs) (ht : 1 ≤ t) :
    3 ≤ lehmerRank c₁ c₂ p * t := by
  have hr3 := three_le_lehmerRank_of_prime c₁ hp hpc2
  nlinarith

end LehmerRankExistence

section LehmerLiftingMachinery

private lemma padicValInt_sum_eq_of_unique_min {ι : Type*} {p : ℕ} [Fact p.Prime]
    (S : Finset ι) (f : ι → ℤ) {j₀ : ι} (hj₀ : j₀ ∈ S) (hfj₀ : f j₀ ≠ 0)
    (hmin : ∀ j ∈ S, j ≠ j₀ → f j ≠ 0 → padicValInt p (f j₀) < padicValInt p (f j)) :
    padicValInt p (∑ j ∈ S, f j) = padicValInt p (f j₀) := by
  classical
  set v₀ := padicValInt p (f j₀)
  have hdvd_rest : (p : ℤ) ^ (v₀ + 1) ∣ ∑ j ∈ S.erase j₀, f j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    rcases eq_or_ne (f j) 0 with h0 | hne
    · simp [h0]
    · exact (padicValInt_dvd_iff _ _).mpr
        (Or.inr (hmin j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) hne))
  have hsum_eq : ∑ j ∈ S, f j = f j₀ + ∑ j ∈ S.erase j₀, f j :=
    (Finset.add_sum_erase S f hj₀).symm
  have hdvd_sum : (p : ℤ) ^ v₀ ∣ ∑ j ∈ S, f j := by
    rw [hsum_eq]
    exact dvd_add (padicValInt_dvd (f j₀))
      (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ v₀)) hdvd_rest)
  have hndvd_sum : ¬ (p : ℤ) ^ (v₀ + 1) ∣ ∑ j ∈ S, f j := by
    intro hdvd_succ
    rw [hsum_eq, dvd_add_left hdvd_rest, padicValInt_dvd_iff, or_iff_right hfj₀] at hdvd_succ
    omega
  have hsum_ne : ∑ j ∈ S, f j ≠ 0 := fun h0 ↦ hndvd_sum (h0 ▸ dvd_zero _)
  have hle : v₀ ≤ padicValInt p (∑ j ∈ S, f j) :=
    ((padicValInt_dvd_iff v₀ _).mp hdvd_sum).resolve_left hsum_ne
  have hlt : ¬ v₀ + 1 ≤ padicValInt p (∑ j ∈ S, f j) := fun h ↦
    hndvd_sum ((padicValInt_dvd_iff (v₀ + 1) _).mpr (Or.inr h))
  omega

private lemma padicValInt_sum_mul_odd_pow {p : ℕ} [Fact p.Prime] {u : ℤ}
    (hu_ne : u ≠ 0) (hp_dvd_u : (p : ℤ) ∣ u) (s : ℕ) (a : ℕ → ℤ)
    (ha0_ne : a 0 ≠ 0) (ha0_val : padicValInt p (a 0) = 1) :
    padicValInt p (∑ j ∈ Finset.range (s + 1), a j * u ^ (2 * j + 1)) =
      padicValInt p u + 1 := by
  let f : ℕ → ℤ := fun j ↦ a j * u ^ (2 * j + 1)
  have hf0_ne : f 0 ≠ 0 := mul_ne_zero ha0_ne (by simpa using hu_ne)
  have hf0_val : padicValInt p (f 0) = padicValInt p u + 1 := by
    dsimp [f]
    rw [pow_one, padicValInt.mul ha0_ne hu_ne, ha0_val, add_comm]
  rw [← hf0_val]
  refine padicValInt_sum_eq_of_unique_min (Finset.range (s + 1)) f
    (Finset.mem_range.mpr (Nat.succ_pos s)) hf0_ne ?_
  intro j _ hj0 hfj_ne
  rw [hf0_val]
  have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  have ha_ne : a j ≠ 0 := left_ne_zero_of_mul hfj_ne
  have he_pos : 1 ≤ padicValInt p u :=
    ((padicValInt_dvd_iff 1 u).mp (by simpa using hp_dvd_u)).resolve_left hu_ne
  dsimp [f]
  rw [padicValInt.mul ha_ne (pow_ne_zero _ hu_ne)]
  simp only [padicValInt, Int.natAbs_pow, Nat.multiplicity_pow] at he_pos ⊢
  have hmul : 3 * multiplicity p u.natAbs ≤ (2 * j + 1) * multiplicity p u.natAbs :=
    Nat.mul_le_mul_right _ (by omega)
  omega

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Fundamental divisibility characterization of the rank of appearance for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$: for all $m \ge 1$ and $k \ge 1$,
$(m : \mathbb{Z}) \mid \widetilde{u}_k$ if and only if $\gcd(m, |c_2|) = 1$ and
$\varrho(m) \mid k$. -/
theorem dvd_lehmerSeqInt_iff [IsLehmerPair ζ η c₁ c₂]
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m : ℤ) ∣ lehmerSeqInt c₁ c₂ k ↔
      Nat.Coprime m c₂.natAbs ∧ lehmerRank c₁ c₂ m ∣ k := by
  constructor
  · intro hdvd
    have hdvd_nat : m ∣ (lehmerSeqInt c₁ c₂ k).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
    have hcop : Nat.Coprime m c₂.natAbs :=
      (coprime_lehmerSeqInt_c2 ζ η hk).coprime_dvd_left hdvd_nat
    refine ⟨hcop, ?_⟩
    set r := lehmerRank c₁ c₂ m
    have hr_pos : 1 ≤ r := lehmerRank_pos c₁ hm hcop
    have hr_dvd : (m : ℤ) ∣ lehmerSeqInt c₁ c₂ r := dvd_lehmerSeqInt_lehmerRank c₁ hm hcop
    have hr_dvd_nat : m ∣ (lehmerSeqInt c₁ c₂ r).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hr_dvd)
    have hm_dvd_gcd : m ∣ Int.gcd (lehmerSeqInt c₁ c₂ k) (lehmerSeqInt c₁ c₂ r) := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd hdvd_nat hr_dvd_nat
    rw [gcd_lehmerSeqInt ζ η k r] at hm_dvd_gcd
    have hm_dvd_ugcd : (m : ℤ) ∣ lehmerSeqInt c₁ c₂ (Nat.gcd k r) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hm_dvd_gcd) (Int.natAbs_dvd.mpr dvd_rfl)
    have hgcd_pos : 1 ≤ Nat.gcd k r :=
      Nat.gcd_pos_of_pos_right k hr_pos
    have hr_le_gcd : r ≤ Nat.gcd k r :=
      lehmerRank_le_of_dvd hm hcop hgcd_pos hm_dvd_ugcd
    have hgcd_le_r : Nat.gcd k r ≤ r := Nat.gcd_le_right k hr_pos
    have hgcd_eq : Nat.gcd k r = r := le_antisymm hgcd_le_r hr_le_gcd
    exact hgcd_eq ▸ Nat.gcd_dvd_left k r
  · rintro ⟨hcop, hr_dvd_k⟩
    exact dvd_trans (dvd_lehmerSeqInt_lehmerRank c₁ hm hcop)
      (lehmerSeqInt_dvd_of_dvd ζ η hr_dvd_k)

variable (ζ η) in
private lemma padicValInt_lehmerSeqInt_mul_of_coprime_of_step [IsLehmerPair ζ η c₁ c₂]
    {p d t : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (ht : 1 ≤ t) (hcop : Nat.Coprime t p)
    (hstep : padicValInt p (lehmerSeqInt c₁ c₂ (p * d)) =
      padicValInt p (lehmerSeqInt c₁ c₂ d) + 1) :
    padicValInt p (lehmerSeqInt c₁ c₂ (t * d)) =
      padicValInt p (lehmerSeqInt c₁ c₂ d) := by
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValInt p (lehmerSeqInt c₁ c₂ d)
  have hud_ne : lehmerSeqInt c₁ c₂ d ≠ 0 := lehmerSeqInt_ne_zero ζ η hd
  have hutd_ne : lehmerSeqInt c₁ c₂ (t * d) ≠ 0 :=
    lehmerSeqInt_ne_zero ζ η (Nat.mul_pos ht hd)
  have hle : e ≤ padicValInt p (lehmerSeqInt c₁ c₂ (t * d)) :=
    ((padicValInt_dvd_iff e _).mp
      (dvd_trans (padicValInt_dvd _) (lehmerSeqInt_dvd_of_dvd ζ η (dvd_mul_left d t)))).resolve_left
      hutd_ne
  refine le_antisymm ?_ hle
  by_contra! hgt
  have hpow_dvd_td : ((p ^ (e + 1) : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ (t * d) := by
    rw [Nat.cast_pow]
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr hgt)
  have hpow_dvd_pd : ((p ^ (e + 1) : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ (p * d) := by
    rw [Nat.cast_pow]
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr hstep.ge)
  have hpow_dvd_gcd : p ^ (e + 1) ∣
      Int.gcd (lehmerSeqInt c₁ c₂ (t * d)) (lehmerSeqInt c₁ c₂ (p * d)) := by
    rw [Int.gcd_def]
    exact Nat.dvd_gcd
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpow_dvd_td))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpow_dvd_pd))
  rw [gcd_lehmerSeqInt ζ η (t * d) (p * d), Nat.gcd_mul_right, hcop.gcd_eq_one,
    one_mul] at hpow_dvd_gcd
  have hpow_dvd_d : (p : ℤ) ^ (e + 1) ∣ lehmerSeqInt c₁ c₂ d := by
    have h1 := Int.natCast_dvd_natCast.mpr hpow_dvd_gcd
    rw [Nat.cast_pow] at h1
    exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)
  rw [padicValInt_dvd_iff, or_iff_right hud_ne] at hpow_dvd_d
  omega

variable (ζ η) in
private lemma lehmerRank_prime_pow_of_step [IsLehmerPair ζ η c₁ c₂]
    {p m₀ k : ℕ} (hp : p.Prime) (hpc2 : Nat.Coprime p c₂.natAbs) (hm₀ : 1 ≤ m₀) (hk : m₀ ≤ k)
    (hstep : ∀ {d : ℕ}, 1 ≤ d → ((p ^ m₀ : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ d →
      padicValInt p (lehmerSeqInt c₁ c₂ (p * d)) =
        padicValInt p (lehmerSeqInt c₁ c₂ d) + 1)
    (hcop_inv : ∀ {d t : ℕ}, 1 ≤ d → 1 ≤ t → Nat.Coprime t p →
      (p : ℤ) ∣ lehmerSeqInt c₁ c₂ d →
      padicValInt p (lehmerSeqInt c₁ c₂ (t * d)) =
        padicValInt p (lehmerSeqInt c₁ c₂ d)) :
    lehmerRank c₁ c₂ (p ^ k) =
      p ^ (k - padicValInt p (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ (p ^ m₀)))) *
        lehmerRank c₁ c₂ (p ^ m₀) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm₀_pos : 1 ≤ p ^ m₀ := Nat.pow_pos hp.pos
  have hpm₀_cop : Nat.Coprime (p ^ m₀) c₂.natAbs := hpc2.pow_left m₀
  set r := lehmerRank c₁ c₂ (p ^ m₀)
  set κ := padicValInt p (lehmerSeqInt c₁ c₂ r)
  have hr_pos : 1 ≤ r := lehmerRank_pos c₁ hpm₀_pos hpm₀_cop
  have hpm₀_dvd_ur : ((p ^ m₀ : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ r :=
    dvd_lehmerSeqInt_lehmerRank c₁ hpm₀_pos hpm₀_cop
  have hp_dvd_pm₀ : (p : ℤ) ∣ ((p ^ m₀ : ℕ) : ℤ) :=
    ⟨(p : ℤ) ^ (m₀ - 1), by rw [Nat.cast_pow, ← pow_succ', show m₀ - 1 + 1 = m₀ by omega]⟩
  have hval_tower : ∀ h : ℕ,
      padicValInt p (lehmerSeqInt c₁ c₂ (p ^ h * r)) = κ + h := by
    intro h
    induction h with
    | zero => simp [κ, r]
    | succ h ih =>
      have hidx : p ^ (h + 1) * r = p * (p ^ h * r) := by ring
      have hphr_pos : 1 ≤ p ^ h * r := Nat.mul_pos (Nat.pow_pos hp.pos) hr_pos
      have hpm₀_dvd_phr : ((p ^ m₀ : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ (p ^ h * r) :=
        dvd_trans hpm₀_dvd_ur (lehmerSeqInt_dvd_of_dvd ζ η (dvd_mul_left r (p ^ h)))
      rw [hidx, hstep hphr_pos hpm₀_dvd_phr, ih]
      omega
  have hpk_pos : 1 ≤ p ^ k := Nat.pow_pos hp.pos
  have hpk_cop : Nat.Coprime (p ^ k) c₂.natAbs := hpc2.pow_left k
  set R := lehmerRank c₁ c₂ (p ^ k)
  have hR_pos : 1 ≤ R := lehmerRank_pos c₁ hpk_pos hpk_cop
  refine Nat.dvd_antisymm ?_ ?_
  · have hm_pos : 1 ≤ p ^ (k - κ) * r := Nat.mul_pos (Nat.pow_pos hp.pos) hr_pos
    refine (dvd_lehmerSeqInt_iff ζ η hpk_pos hm_pos).mp ?_ |>.2
    rw [Nat.cast_pow]
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by rw [hval_tower (k - κ)]; omega))
  · have hpk_dvd_uR : ((p ^ k : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ R :=
      dvd_lehmerSeqInt_lehmerRank c₁ hpk_pos hpk_cop
    have hpm₀_dvd_uR : ((p ^ m₀ : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ R :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hk)) hpk_dvd_uR
    have hr_dvd_R : r ∣ R := (dvd_lehmerSeqInt_iff ζ η hpm₀_pos hR_pos).mp hpm₀_dvd_uR |>.2
    obtain ⟨q, hR_eq⟩ := hr_dvd_R
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · rw [mul_zero] at hR_eq; omega
      · exact hqp
    obtain ⟨a, t, hp_ndvd_t, hq_eq⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hq_pos) p hp.ne_one
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rw [mul_zero] at hq_eq; omega
      · exact htp
    have ht_cop : Nat.Coprime t p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_t).symm
    have hR_decomp : R = t * (p ^ a * r) := by
      rw [hR_eq, hq_eq]
      ring
    have hpar_pos : 1 ≤ p ^ a * r := Nat.mul_pos (Nat.pow_pos hp.pos) hr_pos
    have hp_dvd_par : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (p ^ a * r) :=
      dvd_trans hp_dvd_pm₀
        (dvd_trans hpm₀_dvd_ur (lehmerSeqInt_dvd_of_dvd ζ η (dvd_mul_left r (p ^ a))))
    have hval_R : padicValInt p (lehmerSeqInt c₁ c₂ R) = κ + a := by
      rw [hR_decomp, hcop_inv hpar_pos ht_pos ht_cop hp_dvd_par, hval_tower a]
    have huR_ne : lehmerSeqInt c₁ c₂ R ≠ 0 := lehmerSeqInt_ne_zero ζ η hR_pos
    have hk_le : k ≤ κ + a := by
      rw [← hval_R]
      exact ((padicValInt_dvd_iff k _).mp (by simpa [Nat.cast_pow] using hpk_dvd_uR)).resolve_left
        huR_ne
    have hsub_le : k - κ ≤ a := by omega
    rw [hR_eq, hq_eq]
    exact dvd_trans (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hsub_le) r)
      ⟨t, by ring⟩

end IsLehmerPair

end LehmerLiftingMachinery

section LehmerOddPrimeLTE

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Odd-prime Lifting the Exponent step for `lehmerSeqInt` of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$: if $p$ is an odd prime, $d \ge 1$, and
$(p : \mathbb{Z}) \mid \widetilde{u}_d$, then
$\nu_p(\widetilde{u}_{p d}) = \nu_p(\widetilde{u}_d) + 1$. -/
theorem padicValInt_lehmerSeqInt_prime_mul [IsLehmerPair ζ η c₁ c₂]
    {p d : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hd : 1 ≤ d)
    (hdiv : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    padicValInt p (lehmerSeqInt c₁ c₂ (p * d)) =
      padicValInt p (lehmerSeqInt c₁ c₂ d) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by
    rcases hp.eq_two_or_odd with rfl | hmod
    · exact absurd rfl hp_odd
    · omega
  have hud_ne : lehmerSeqInt c₁ c₂ d ≠ 0 := lehmerSeqInt_ne_zero ζ η hd
  have hupd_ne : lehmerSeqInt c₁ c₂ (d * p) ≠ 0 :=
    lehmerSeqInt_ne_zero ζ η (Nat.mul_pos hd hp.pos)
  have hp_not_dvd_v : ¬ (p : ℤ) ∣ lehmerCompanionInt c₁ c₂ d := fun hpv ↦
    hp_odd (prime_eq_two_of_dvd_lehmerSeqInt_of_dvd_lehmerCompanionInt ζ η hd hp hdiv hpv)
  have hvd_ne : lehmerCompanionInt c₁ c₂ d ≠ 0 := fun hv0 ↦
    hp_not_dvd_v (hv0 ▸ dvd_zero _)
  have hvs_ne : lehmerCompanionInt c₁ c₂ d ^ (2 * s) ≠ 0 := pow_ne_zero _ hvd_ne
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval_2pow : padicValInt p ((2 : ℤ) ^ (2 * s)) = 0 := by
    rw [padicValInt, Int.natAbs_pow, Nat.multiplicity_pow]
    change 2 * s * padicValInt p 2 = 0
    rw [padicValInt.eq_zero_of_not_dvd, mul_zero]
    intro hp2
    have hp2_nat : p ∣ 2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp2)
    exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2_nat |>.resolve_left hp.ne_one)
  rw [Nat.mul_comm p d]
  have hval_lhs : padicValInt p ((2 : ℤ) ^ (2 * s) * lehmerSeqInt c₁ c₂ (d * p)) =
      padicValInt p (lehmerSeqInt c₁ c₂ (d * p)) := by
    rw [padicValInt.mul (pow_ne_zero _ (by decide)) hupd_ne, hval_2pow, zero_add]
  rw [← hval_lhs, show d * p = d * (2 * s + 1) by rw [hp_eq]]
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · rw [two_pow_mul_lehmerSeqInt_mul_odd_of_even ζ η hd_even s]
    let a : ℕ → ℤ := fun j ↦
      ((2 * s + 1).choose (2 * j + 1) : ℤ) *
        lehmerCompanionInt c₁ c₂ d ^ (2 * (s - j)) *
        (c₁ * (c₁ - 4 * c₂)) ^ j
    have ha0 : a 0 = (p : ℤ) * lehmerCompanionInt c₁ c₂ d ^ (2 * s) := by
      dsimp [a]
      rw [hp_eq, Nat.choose_one_right]
      ring
    refine padicValInt_sum_mul_odd_pow hud_ne hdiv s a
      (ha0 ▸ mul_ne_zero hp_ne hvs_ne) ?_
    rw [ha0, padicValInt.mul hp_ne hvs_ne, padicValInt.self hp.one_lt,
      padicValInt, Int.natAbs_pow, Nat.multiplicity_pow]
    change 1 + 2 * s * padicValInt p (lehmerCompanionInt c₁ c₂ d) = 1
    rw [padicValInt.eq_zero_of_not_dvd hp_not_dvd_v, mul_zero, add_zero]
  · have hp_not_dvd_c1 : ¬ (p : ℤ) ∣ c₁ := by
      intro hpc1
      have hdiv_sq : (p : ℤ) ∣ 4 * c₂ ^ d := by
        rw [← lehmerCompanionInt_sq_sub_of_odd ζ η (c₁ := c₁) hd_odd]
        exact dvd_sub (dvd_mul_of_dvd_left hpc1 _)
          (dvd_mul_of_dvd_right (dvd_pow hdiv two_ne_zero) _)
      have hdvd_nat : p ∣ 4 * c₂.natAbs ^ d := by
        have h1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv_sq)
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
      rcases hp.dvd_mul.mp hdvd_nat with hp4 | hpc2_pow
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
        exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one)
      · have hpc2 : p ∣ c₂.natAbs := hp.dvd_of_dvd_pow hpc2_pow
        have hpc1_nat : p ∣ c₁.natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpc1)
        have hcop : Nat.Coprime c₁.natAbs c₂.natAbs := coprime_c1_c2 (ζ := ζ) (η := η)
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpc1_nat hpc2)
    rw [two_pow_mul_lehmerSeqInt_mul_odd_of_odd ζ η hd_odd s]
    let a : ℕ → ℤ := fun j ↦
      ((2 * s + 1).choose (2 * j + 1) : ℤ) *
        c₁ ^ (s - j) * lehmerCompanionInt c₁ c₂ d ^ (2 * (s - j)) *
        (c₁ - 4 * c₂) ^ j
    have ha0 : a 0 = (p : ℤ) * c₁ ^ s * lehmerCompanionInt c₁ c₂ d ^ (2 * s) := by
      dsimp [a]
      rw [hp_eq, Nat.choose_one_right]
      ring
    have hc1s_ne : c₁ ^ s ≠ 0 := pow_ne_zero s (c1_ne_zero (ζ := ζ) (η := η) (c₂ := c₂))
    refine padicValInt_sum_mul_odd_pow hud_ne hdiv s a
      (ha0 ▸ mul_ne_zero (mul_ne_zero hp_ne hc1s_ne) hvs_ne) ?_
    rw [ha0, padicValInt.mul (mul_ne_zero hp_ne hc1s_ne) hvs_ne,
      padicValInt.mul hp_ne hc1s_ne, padicValInt.self hp.one_lt,
      padicValInt, Int.natAbs_pow, Nat.multiplicity_pow,
      padicValInt, Int.natAbs_pow, Nat.multiplicity_pow]
    change 1 + s * padicValInt p c₁ + 2 * s * padicValInt p (lehmerCompanionInt c₁ c₂ d) = 1
    rw [padicValInt.eq_zero_of_not_dvd hp_not_dvd_c1,
      padicValInt.eq_zero_of_not_dvd hp_not_dvd_v]
    omega

variable (ζ η) in
/-- Coprime-multiplier valuation invariance for `lehmerSeqInt` of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$ at odd primes: if $p$ is an odd prime, $d \ge 1$, $t \ge 1$,
$\gcd(t, p) = 1$, and $(p : \mathbb{Z}) \mid \widetilde{u}_d$, then
$\nu_p(\widetilde{u}_{t d}) = \nu_p(\widetilde{u}_d)$. -/
theorem padicValInt_lehmerSeqInt_mul_of_coprime [IsLehmerPair ζ η c₁ c₂]
    {p d t : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hcop : Nat.Coprime t p) (hdiv : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    padicValInt p (lehmerSeqInt c₁ c₂ (t * d)) =
      padicValInt p (lehmerSeqInt c₁ c₂ d) :=
  padicValInt_lehmerSeqInt_mul_of_coprime_of_step ζ η hp hd ht hcop
    (padicValInt_lehmerSeqInt_prime_mul ζ η hp hp_odd hd hdiv)

variable (ζ η) in
/-- Prime-power rank of appearance formula for a Lehmer pair $(\zeta, \eta, c_1, c_2)$ at odd
primes not dividing $c_2$: $\varrho(p^k) = p^{k - \kappa(p)} \varrho(p)$ for every $k \ge 1$
(using natural-number truncated subtraction $k - \kappa(p) = \max(k - \kappa(p), 0)$). -/
theorem lehmerRank_prime_pow [IsLehmerPair ζ η c₁ c₂]
    {p k : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpc2 : Nat.Coprime p c₂.natAbs) (hk : 1 ≤ k) :
    lehmerRank c₁ c₂ (p ^ k) =
      p ^ (k - lehmerEntryVal c₁ c₂ p) * lehmerRank c₁ c₂ p := by
  simpa only [pow_one, lehmerEntryVal_def] using
    lehmerRank_prime_pow_of_step ζ η (m₀ := 1) hp hpc2 le_rfl hk
      (fun hd hdiv ↦ padicValInt_lehmerSeqInt_prime_mul ζ η hp hp_odd hd (by simpa using hdiv))
      (fun hd ht hcop hdiv ↦ padicValInt_lehmerSeqInt_mul_of_coprime ζ η hp hp_odd hd ht hcop hdiv)

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` and
-- every `k ≥ 1`, `lehmerRank 1 (-1) (3 ^ k)` satisfies the odd-prime rank formula at `p = 3`.
example (k : ℕ) (hk : 1 ≤ k) :
    lehmerRank 1 (-1) (3 ^ k) =
      3 ^ (k - lehmerEntryVal 1 (-1) 3) * lehmerRank 1 (-1) 3 :=
  lehmerRank_prime_pow fibLehmerZeta fibLehmerEta (by decide) (by decide) (by decide) hk

end IsLehmerPair

end LehmerOddPrimeLTE

section LehmerDyadicLTE

private lemma two_dvd_lehmerSeqInt_odd_add_neg_pow_of_even_c1 {c₁ : ℤ} (c₂ : ℤ)
    (hc₁ : (2 : ℤ) ∣ c₁) :
    ∀ m : ℕ, (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ (2 * m + 1) - (-c₂) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := two_dvd_lehmerSeqInt_odd_add_neg_pow_of_even_c1 c₂ hc₁ m
    have hrec := lehmerSeqInt_add_two_of_odd c₁ c₂ (n := 2 * m + 1) ⟨m, rfl⟩
    have hidx : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by omega
    have hsub : lehmerSeqInt c₁ c₂ (2 * (m + 1) + 1) - (-c₂) ^ (m + 1) =
        c₁ * lehmerSeqInt c₁ c₂ (2 * m + 2) +
          (-c₂) * (lehmerSeqInt c₁ c₂ (2 * m + 1) - (-c₂) ^ m) := by
      rw [hidx, hrec, pow_succ']
      ring
    rw [hsub]
    exact dvd_add (dvd_mul_of_dvd_left hc₁ _) (dvd_mul_of_dvd_right ih _)

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

private lemma not_two_dvd_c1_of_odd_of_two_dvd_lehmerSeqInt [IsLehmerPair ζ η c₁ c₂]
    {d : ℕ} (hd : Odd d) (h2d : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    ¬ (2 : ℤ) ∣ c₁ := by
  intro hc₁
  obtain ⟨m, rfl⟩ := hd
  have hdiff := two_dvd_lehmerSeqInt_odd_add_neg_pow_of_even_c1 c₂ hc₁ m
  have hpow : (2 : ℤ) ∣ (-c₂) ^ m := by
    have h := dvd_sub h2d hdiff
    rwa [sub_sub_cancel] at h
  have h2c2_nat : 2 ∣ c₂.natAbs := by
    have hpow_nat : 2 ∣ c₂.natAbs ^ m := by
      have h1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpow)
      simpa [Int.natAbs_pow] using h1
    exact Nat.prime_two.dvd_of_dvd_pow hpow_nat
  have h2c1_nat : 2 ∣ c₁.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hc₁)
  have hcop : Nat.Coprime c₁.natAbs c₂.natAbs := coprime_c1_c2 (ζ := ζ) (η := η)
  exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2c1_nat h2c2_nat)

variable (ζ η) in
private lemma not_two_dvd_c2_of_two_dvd_lehmerSeqInt [IsLehmerPair ζ η c₁ c₂]
    {d : ℕ} (hd : 1 ≤ d) (h2d : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    ¬ (2 : ℤ) ∣ c₂ := by
  intro h2c2
  have h2u_nat : 2 ∣ (lehmerSeqInt c₁ c₂ d).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2d)
  have h2c2_nat : 2 ∣ c₂.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2c2)
  have hcop : Nat.Coprime (lehmerSeqInt c₁ c₂ d).natAbs c₂.natAbs :=
    coprime_lehmerSeqInt_c2 ζ η hd
  exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2u_nat h2c2_nat)

variable (ζ η) in
private lemma two_dvd_lehmerCompanionInt_of_two_dvd_lehmerSeqInt [IsLehmerPair ζ η c₁ c₂]
    {d : ℕ} (h2d : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    (2 : ℤ) ∣ lehmerCompanionInt c₁ c₂ d := by
  obtain ⟨q, hq⟩ := h2d
  have h4_usq : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ d ^ 2 := ⟨q ^ 2, by rw [hq]; ring⟩
  have h2_vsq : (2 : ℤ) ∣ lehmerCompanionInt c₁ c₂ d ^ 2 := by
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · have hnorm := lehmerCompanionInt_sq_sub_of_even ζ η (c₁ := c₁) (c₂ := c₂) hd_even
      have heq : lehmerCompanionInt c₁ c₂ d ^ 2 =
          4 * c₂ ^ d + c₁ * (c₁ - 4 * c₂) * lehmerSeqInt c₁ c₂ d ^ 2 := by linarith
      rw [heq]
      exact dvd_add ⟨2 * c₂ ^ d, by ring⟩
        (dvd_mul_of_dvd_right (dvd_trans ⟨2, rfl⟩ h4_usq) _)
    · have hc1_odd :=
        not_two_dvd_c1_of_odd_of_two_dvd_lehmerSeqInt (ζ := ζ) (η := η) hd_odd ⟨q, hq⟩
      have hnorm := lehmerCompanionInt_sq_sub_of_odd ζ η (c₁ := c₁) (c₂ := c₂) hd_odd
      have h2_prod : (2 : ℤ) ∣ c₁ * lehmerCompanionInt c₁ c₂ d ^ 2 := by
        have heq : c₁ * lehmerCompanionInt c₁ c₂ d ^ 2 =
            4 * c₂ ^ d + (c₁ - 4 * c₂) * lehmerSeqInt c₁ c₂ d ^ 2 := by linarith
        rw [heq]
        exact dvd_add ⟨2 * c₂ ^ d, by ring⟩
          (dvd_mul_of_dvd_right (dvd_trans ⟨2, rfl⟩ h4_usq) _)
      have hcop2 : Nat.Coprime 2 c₁.natAbs :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2c1 ↦
          hc1_odd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2c1))
      have h2_nat : 2 ∣ c₁.natAbs * (lehmerCompanionInt c₁ c₂ d ^ 2).natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2_prod)
      exact Int.dvd_natAbs.mp
        (Int.natCast_dvd_natCast.mpr (hcop2.dvd_of_dvd_mul_left h2_nat))
  have h2_nat : 2 ∣ (lehmerCompanionInt c₁ c₂ d).natAbs :=
    Nat.prime_two.dvd_of_dvd_pow
      (by rw [← Int.natAbs_pow]; exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2_vsq))
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2_nat)

variable (ζ η) in
/-- Dyadic Lifting the Exponent step for `lehmerSeqInt` of a Lehmer pair $(\zeta, \eta, c_1, c_2)$:
if $d \ge 1$ and $4 \mid \widetilde{u}_d$, then
$\nu_2(\widetilde{u}_{2 d}) = \nu_2(\widetilde{u}_d) + 1$. -/
theorem padicValInt_two_lehmerSeqInt_two_mul [IsLehmerPair ζ η c₁ c₂]
    {d : ℕ} (hd : 1 ≤ d) (hdiv4 : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    padicValInt 2 (lehmerSeqInt c₁ c₂ (2 * d)) =
      padicValInt 2 (lehmerSeqInt c₁ c₂ d) + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hud_ne : lehmerSeqInt c₁ c₂ d ≠ 0 := lehmerSeqInt_ne_zero ζ η hd
  have h2d : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ d := dvd_trans ⟨2, rfl⟩ hdiv4
  have hc2_odd : ¬ (2 : ℤ) ∣ c₂ := not_two_dvd_c2_of_two_dvd_lehmerSeqInt ζ η hd h2d
  have h2_v : (2 : ℤ) ∣ lehmerCompanionInt c₁ c₂ d :=
    two_dvd_lehmerCompanionInt_of_two_dvd_lehmerSeqInt ζ η h2d
  have h16_sq : (16 : ℤ) ∣ lehmerSeqInt c₁ c₂ d ^ 2 := by
    obtain ⟨q, hq⟩ := hdiv4
    exact ⟨q ^ 2, by rw [hq]; ring⟩
  have hnot_4_v : ¬ (4 : ℤ) ∣ lehmerCompanionInt c₁ c₂ d := by
    intro h4v
    have h16_vsq : (16 : ℤ) ∣ lehmerCompanionInt c₁ c₂ d ^ 2 := by
      obtain ⟨q, hq⟩ := h4v
      exact ⟨q ^ 2, by rw [hq]; ring⟩
    have h8_4c2 : (8 : ℤ) ∣ 4 * c₂ ^ d := by
      rcases Nat.even_or_odd d with hd_even | hd_odd
      · rw [← lehmerCompanionInt_sq_sub_of_even ζ η (c₁ := c₁) hd_even]
        exact dvd_sub (dvd_trans ⟨2, rfl⟩ h16_vsq)
          (dvd_mul_of_dvd_right (dvd_trans ⟨2, rfl⟩ h16_sq) _)
      · rw [← lehmerCompanionInt_sq_sub_of_odd ζ η (c₁ := c₁) hd_odd]
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans ⟨2, rfl⟩ h16_vsq) _)
          (dvd_mul_of_dvd_right (dvd_trans ⟨2, rfl⟩ h16_sq) _)
    have h2_pow : (2 : ℤ) ∣ c₂ ^ d := by
      obtain ⟨k, hk⟩ := h8_4c2
      exact ⟨k, by linarith⟩
    have h2_c2_nat : 2 ∣ c₂.natAbs :=
      Nat.prime_two.dvd_of_dvd_pow
        (by rw [← Int.natAbs_pow]; exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2_pow))
    exact hc2_odd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2_c2_nat))
  have hv_ne : lehmerCompanionInt c₁ c₂ d ≠ 0 := fun hv0 ↦ hnot_4_v (hv0 ▸ dvd_zero _)
  have hv_val : padicValInt 2 (lehmerCompanionInt c₁ c₂ d) = 1 := by
    have hge1 : 1 ≤ padicValInt 2 (lehmerCompanionInt c₁ c₂ d) :=
      ((padicValInt_dvd_iff 1 _).mp (by simpa using h2_v)).resolve_left hv_ne
    have hlt2 : ¬ 2 ≤ padicValInt 2 (lehmerCompanionInt c₁ c₂ d) := fun h ↦
      hnot_4_v (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
    omega
  rw [lehmerSeqInt_two_mul ζ η d, padicValInt.mul hud_ne hv_ne, hv_val]

variable (ζ η) in
private lemma four_dvd_lehmerSeqInt_two_mul_iff_not_four_dvd_odd_mul
    [IsLehmerPair ζ η c₁ c₂] {d : ℕ} (hd : 1 ≤ d)
    (hdiv2 : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ d)
    (hndiv4 : ¬ (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    ∀ s : ℕ, (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ (d * (2 * s)) ∧
      ¬ (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) := by
  have hc2_odd : ¬ (2 : ℤ) ∣ c₂ := not_two_dvd_c2_of_two_dvd_lehmerSeqInt ζ η hd hdiv2
  have h2_v : (2 : ℤ) ∣ lehmerCompanionInt c₁ c₂ d :=
    two_dvd_lehmerCompanionInt_of_two_dvd_lehmerSeqInt ζ η hdiv2
  intro s
  induction s with
  | zero =>
    simpa only [mul_zero, lehmerSeqInt_zero, dvd_zero, zero_add, mul_one, true_and]
      using hndiv4
  | succ s ih =>
    obtain ⟨ih_even, ih_odd⟩ := ih
    have h4_even : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ (d * (2 * (s + 1))) := by
      have hrec := lehmerSeqInt_mul_add_two ζ η (c₁ := c₁) (c₂ := c₂) d (2 * s)
      have hidx1 : d * (2 * s + 2) = d * (2 * (s + 1)) := by ring
      rw [hidx1] at hrec
      rw [hrec]
      have h2_u_odd : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) :=
        dvd_trans hdiv2 (lehmerSeqInt_dvd_of_dvd ζ η (dvd_mul_right d _))
      have h4_first : (4 : ℤ) ∣
          (if Odd d ∧ Odd (2 * s) then c₁ else 1) * lehmerCompanionInt c₁ c₂ d *
            lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) := by
        obtain ⟨q1, hq1⟩ := h2_v
        obtain ⟨q2, hq2⟩ := h2_u_odd
        exact ⟨(if Odd d ∧ Odd (2 * s) then c₁ else 1) * q1 * q2, by rw [hq1, hq2]; ring⟩
      exact dvd_sub h4_first (dvd_mul_of_dvd_right ih_even _)
    refine ⟨h4_even, ?_⟩
    intro h4_next_odd
    have hrec := lehmerSeqInt_mul_add_two ζ η (c₁ := c₁) (c₂ := c₂) d (2 * s + 1)
    have hidx1 : d * (2 * s + 1 + 2) = d * (2 * (s + 1) + 1) := by ring
    have hidx2 : d * (2 * s + 1 + 1) = d * (2 * (s + 1)) := by ring
    rw [hidx1, hidx2] at hrec
    have h4_prod : (4 : ℤ) ∣ c₂ ^ d * lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) := by
      have heq : c₂ ^ d * lehmerSeqInt c₁ c₂ (d * (2 * s + 1)) =
          (if Odd d ∧ Odd (2 * s + 1) then c₁ else 1) * lehmerCompanionInt c₁ c₂ d *
            lehmerSeqInt c₁ c₂ (d * (2 * (s + 1))) -
          lehmerSeqInt c₁ c₂ (d * (2 * (s + 1) + 1)) := by linarith
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right h4_even _) h4_next_odd
    have hcop4 : Nat.Coprime 4 (c₂ ^ d).natAbs := by
      rw [Int.natAbs_pow]
      have hcop2 : Nat.Coprime 2 c₂.natAbs :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2c2 ↦
          hc2_odd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2c2))
      simpa using (hcop2.pow_left 2).pow_right d
    have h4_nat : 4 ∣ (c₂ ^ d).natAbs * (lehmerSeqInt c₁ c₂ (d * (2 * s + 1))).natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h4_prod)
    exact ih_odd (Int.dvd_natAbs.mp
      (Int.natCast_dvd_natCast.mpr (hcop4.dvd_of_dvd_mul_left h4_nat)))

variable (ζ η) in
/-- Odd-multiplier $2$-adic valuation invariance for `lehmerSeqInt` of a Lehmer pair
$(\zeta, \eta, c_1, c_2)$: if $d \ge 1$, $t$ is odd, and $(2 : \mathbb{Z}) \mid \widetilde{u}_d$,
then $\nu_2(\widetilde{u}_{t d}) = \nu_2(\widetilde{u}_d)$. -/
theorem padicValInt_two_lehmerSeqInt_mul_of_odd [IsLehmerPair ζ η c₁ c₂]
    {d t : ℕ} (hd : 1 ≤ d) (ht : Odd t) (hdiv : (2 : ℤ) ∣ lehmerSeqInt c₁ c₂ d) :
    padicValInt 2 (lehmerSeqInt c₁ c₂ (t * d)) =
      padicValInt 2 (lehmerSeqInt c₁ c₂ d) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht_pos : 1 ≤ t := by obtain ⟨s, rfl⟩ := ht; omega
  have hud_ne : lehmerSeqInt c₁ c₂ d ≠ 0 := lehmerSeqInt_ne_zero ζ η hd
  set e := padicValInt 2 (lehmerSeqInt c₁ c₂ d)
  by_cases he2 : 2 ≤ e
  · have hdiv4 : (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ d := by
      have h := (padicValInt_dvd_iff 2 _).mpr (Or.inr he2)
      simpa using h
    exact padicValInt_lehmerSeqInt_mul_of_coprime_of_step ζ η Nat.prime_two hd ht_pos
      ht.coprime_two_right (padicValInt_two_lehmerSeqInt_two_mul ζ η hd hdiv4)
  · have he_pos : 1 ≤ e := ((padicValInt_dvd_iff 1 _).mp (by simpa using hdiv)).resolve_left hud_ne
    have hutd_ne : lehmerSeqInt c₁ c₂ (t * d) ≠ 0 :=
      lehmerSeqInt_ne_zero ζ η (Nat.mul_pos ht_pos hd)
    have hle : e ≤ padicValInt 2 (lehmerSeqInt c₁ c₂ (t * d)) :=
      ((padicValInt_dvd_iff e _).mp
        (dvd_trans (padicValInt_dvd _)
          (lehmerSeqInt_dvd_of_dvd ζ η (dvd_mul_left d t)))).resolve_left hutd_ne
    have hndiv4 : ¬ (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ d := by
      intro h4
      have h2le : 2 ≤ e := ((padicValInt_dvd_iff 2 _).mp (by simpa using h4)).resolve_left hud_ne
      omega
    obtain ⟨s, rfl⟩ := ht
    have hndiv4_td : ¬ (4 : ℤ) ∣ lehmerSeqInt c₁ c₂ ((2 * s + 1) * d) := by
      rw [Nat.mul_comm]
      exact (four_dvd_lehmerSeqInt_two_mul_iff_not_four_dvd_odd_mul ζ η hd hdiv hndiv4 s).2
    have hlt2 : ¬ 2 ≤ padicValInt 2 (lehmerSeqInt c₁ c₂ ((2 * s + 1) * d)) := fun h ↦
      hndiv4_td (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
    omega

variable (ζ η) in
/-- Dyadic prime-power rank of appearance formula for a Lehmer pair $(\zeta, \eta, c_1, c_2)$ when
$2 \nmid c_2$: $\varrho(2^k) = 2^{k - \nu_2(\widetilde{u}_{\varrho(4)})} \varrho(4)$ for every
$k \ge 2$ (using natural-number truncated subtraction). -/
theorem lehmerRank_two_pow [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (h2c2 : Nat.Coprime 2 c₂.natAbs) (hk : 2 ≤ k) :
    lehmerRank c₁ c₂ (2 ^ k) =
      2 ^ (k - padicValInt 2 (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4))) *
        lehmerRank c₁ c₂ 4 := by
  simpa using
    lehmerRank_prime_pow_of_step ζ η (p := 2) (m₀ := 2) Nat.prime_two h2c2 (by decide) hk
      (fun hd hdiv4 ↦ padicValInt_two_lehmerSeqInt_two_mul ζ η hd (by simpa using hdiv4))
      (fun hd _ hcop hdiv2 ↦ padicValInt_two_lehmerSeqInt_mul_of_odd ζ η hd
        (Nat.coprime_two_right.mp hcop) hdiv2)

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` and
-- every `k ≥ 2`, `lehmerRank 1 (-1) (2 ^ k)` satisfies the dyadic rank formula.
example (k : ℕ) (hk : 2 ≤ k) :
    lehmerRank 1 (-1) (2 ^ k) =
      2 ^ (k - padicValInt 2 (lehmerSeqInt 1 (-1) (lehmerRank 1 (-1) 4))) *
        lehmerRank 1 (-1) 4 :=
  lehmerRank_two_pow fibLehmerZeta fibLehmerEta (by decide) hk

end IsLehmerPair

end LehmerDyadicLTE
