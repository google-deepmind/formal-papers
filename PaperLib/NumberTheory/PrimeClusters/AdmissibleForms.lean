module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import TauCeti.NumberTheory.PrimeCounting

/-!
# Admissible Families of Linear Forms, Greedy-Mertens Extraction, and Dickson's Conjectures

This module develops admissible families of integer linear forms $L_i(n) = u_i n + v_i$ and
admissible shift families $n + a_i$, connects admissibility to local congruence solution counts
`Int.linearFormSolutionCount`, proves the greedy residue-sifting and Mertens third theorem
extraction of admissible subfamilies of cardinality $\gg s / \log s$ from $s \ge 5$ pairwise
distinct coprime linear forms, and formulates Dickson's prime clusters conjecture alongside its
quantitative refinement with unconditional base cases and non-admissibility sharpness results.

## Main declarations

* `Int.IsAdmissibleLinearForms`: admissibility of $k$ integer linear forms $L_i(n) = u_i n + v_i$
  ($1 \le u_i$ and local prime avoidance modulo every prime $p$).
* `Int.IsAdmissibleLinearForms.isCoprime`, `Int.IsAdmissibleLinearForms.comp`,
  `Int.isAdmissibleLinearForms_iff_linearFormSolutionCount_lt`,
  `Int.exists_not_dvd_of_isCoprime_of_lt`: coprimality necessity, index pullback, equivalence with
  $\rho(p) < p$, and automatic prime avoidance for $p > k$.
* `Nat.IsAdmissibleShifts`, `Nat.isAdmissibleShifts_iff_isAdmissibleLinearForms`,
  `Nat.IsAdmissibleShifts.comp`, `Nat.IsAdmissibleShifts.add_const`, `Nat.isAdmissibleShifts_one`:
  admissible shift families $n + a_i$ and their basic closure properties.
* `Nat.isAdmissibleShifts_zero_two_six`, `Nat.not_isAdmissibleShifts_zero_one`,
  `Int.not_isAdmissibleLinearForms_two_four`: positive and negative admissibility benchmarks.
* `Int.exists_admissible_subfamily_of_coprime`: greedy-Mertens extraction of an admissible
  subfamily of size $\ell \ge c s / \log s$ from $s \ge 5$ pairwise distinct coprime linear forms.
* `Nat.DicksonPrimeClustersConjecture`, `Nat.QuantitativeDicksonConjecture`: qualitative and
  quantitative Dickson prime cluster conjectures, paired with
  `Nat.dicksonPrimeClustersConjecture_of_quantitativeDicksonConjecture`,
  `Nat.frequently_prime_add_const`, `Nat.exists_prime_shifts_of_one_le_delta`,
  `Nat.not_forall_prime_add_zero_one`, and `Nat.not_frequently_forall_prime_add_zero_one`.

## References

* Yong-Gao Chen, Yuchen Ding, *Quantitative results of the Romanov type representation
  functions*, arXiv:2204.12287 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Admissible Families of Integer Linear Forms -/

namespace Int

/-- A family of $k$ integer linear forms $L_i(n) = u_i n + v_i$ is admissible if $1 \le u_i$ for
every $i : \mathrm{Fin}\,k$ and for every prime $p \in \mathbb{N}$ there exists $m \in \mathbb{Z}$
such that $p \nmid (u_i m + v_i)$ for all $i : \mathrm{Fin}\,k$. -/
def IsAdmissibleLinearForms (k : ℕ) (u v : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, 1 ≤ u i) ∧ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ u i * m + v i)

/-- Definitional unfolding of `Int.IsAdmissibleLinearForms`. -/
theorem isAdmissibleLinearForms_def (k : ℕ) (u v : Fin k → ℤ) :
    IsAdmissibleLinearForms k u v ↔
      (∀ i : Fin k, 1 ≤ u i) ∧
        ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ u i * m + v i) :=
  Iff.rfl

/-- Characterizing equivalence for `Int.IsAdmissibleLinearForms`. -/
@[simp, grind =]
theorem isAdmissibleLinearForms_iff {k : ℕ} {u v : Fin k → ℤ} :
    IsAdmissibleLinearForms k u v ↔
      (∀ i : Fin k, 1 ≤ u i) ∧
        ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ u i * m + v i) :=
  Iff.rfl

/-- The empty family ($k = 0$) of integer linear forms is vacuously admissible. -/
@[simp high]
theorem isAdmissibleLinearForms_zero (u v : Fin 0 → ℤ) :
    IsAdmissibleLinearForms 0 u v :=
  ⟨fun i ↦ i.elim0, fun _ _ ↦ ⟨0, fun i ↦ i.elim0⟩⟩

/-- Every linear form in an admissible family has positive integer slope $1 \le u_i$. -/
theorem IsAdmissibleLinearForms.one_le_slope {k : ℕ} {u v : Fin k → ℤ}
    (h : IsAdmissibleLinearForms k u v) (i : Fin k) : 1 ≤ u i :=
  h.1 i

/-- For every prime $p$, an admissible family admits an integer $m$ avoiding divisibility by $p$ on
all $k$ forms. -/
theorem IsAdmissibleLinearForms.exists_not_dvd {k : ℕ} {u v : Fin k → ℤ}
    (h : IsAdmissibleLinearForms k u v) {p : ℕ} (hp : p.Prime) :
    ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ u i * m + v i) :=
  h.2 p hp

/-- Every linear form $u_i n + v_i$ in an admissible family has coprime coefficients
$\gcd(u_i, v_i) = 1$. -/
theorem IsAdmissibleLinearForms.isCoprime {k : ℕ} {u v : Fin k → ℤ}
    (h : IsAdmissibleLinearForms k u v) (i : Fin k) : IsCoprime (u i) (v i) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  set d := (u i).gcd (v i)
  have hp : d.minFac.Prime := Nat.minFac_prime hne
  have hd_u : (d.minFac : ℤ) ∣ u i :=
    (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd d)).trans (Int.gcd_dvd_left (u i) (v i))
  have hd_v : (d.minFac : ℤ) ∣ v i :=
    (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd d)).trans (Int.gcd_dvd_right (u i) (v i))
  obtain ⟨m, hm⟩ := h.exists_not_dvd hp
  exact hm i (dvd_add (dvd_mul_of_dvd_left hd_u) hd_v)

/-- Precomposing an admissible family of linear forms with any index map $f : \mathrm{Fin}\,\ell \to
\mathrm{Fin}\,k$ preserves admissibility. -/
theorem IsAdmissibleLinearForms.comp {k ℓ : ℕ} {u v : Fin k → ℤ}
    (h : IsAdmissibleLinearForms k u v) (f : Fin ℓ → Fin k) :
    IsAdmissibleLinearForms ℓ (u ∘ f) (v ∘ f) :=
  ⟨fun j ↦ h.1 (f j), fun p hp ↦
    let ⟨m, hm⟩ := h.2 p hp
    ⟨m, fun j ↦ hm (f j)⟩⟩

/-- Admissibility of $k$ linear forms is equivalent to $1 \le u_i$ for all $i$ together with the
strict local solution-count inequality $\rho(p) < p$ (`Int.linearFormSolutionCount k u v p < p`)
for every prime $p$. -/
theorem isAdmissibleLinearForms_iff_linearFormSolutionCount_lt {k : ℕ} {u v : Fin k → ℤ} :
    IsAdmissibleLinearForms k u v ↔
      (∀ i : Fin k, 1 ≤ u i) ∧ ∀ p : ℕ, p.Prime → linearFormSolutionCount k u v p < p := by
  rw [isAdmissibleLinearForms_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
  constructor
  · rintro ⟨m, hm⟩
    have hnot : (m : ZMod p) ∉ Finset.univ.filter
        (fun x : ZMod p ↦ ∏ i : Fin k, ((u i : ZMod p) * x + (v i : ZMod p)) = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.prod_eq_zero_iff, not_exists]
      intro i hzero
      apply hm i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hzero
    have hssub : Finset.univ.filter
        (fun x : ZMod p ↦ ∏ i : Fin k, ((u i : ZMod p) * x + (v i : ZMod p)) = 0) ⊂
        Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
        fun heq ↦ hnot (by rw [heq]; exact Finset.mem_univ _)⟩
    exact (Finset.card_lt_card hssub).trans_eq hcard
  · intro hlt
    have hne : Finset.univ.filter
        (fun x : ZMod p ↦ ∏ i : Fin k, ((u i : ZMod p) * x + (v i : ZMod p)) = 0) ≠
        Finset.univ := fun heq ↦ by
      rw [heq, hcard] at hlt
      exact lt_irrefl p hlt
    obtain ⟨x, -, hx⟩ := Finset.not_subset.mp
      (fun hsub ↦ hne (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.prod_eq_zero_iff,
      not_exists] at hx
    refine ⟨x.val, fun i hdvd ↦ hx i ?_⟩
    have hz : ((u i * (x.val : ℤ) + v i : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    simpa [ZMod.natCast_zmod_val] using hz

private lemma not_dvd_linearForm_of_ne_forbidden {p : ℕ} [Fact p.Prime] {u₀ v₀ : ℤ}
    (hcop : IsCoprime u₀ v₀) {c : ZMod p}
    (hne : (u₀ : ZMod p)⁻¹ * (v₀ : ZMod p) ≠ c) :
    ¬ ((p : ℤ) ∣ u₀ * (-(c.val : ℤ)) + v₀) := by
  have hp : p.Prime := Fact.out
  intro hdvd
  by_cases hpu : (p : ℤ) ∣ u₀
  · have hmul_dvd : (p : ℤ) ∣ u₀ * (-(c.val : ℤ)) := dvd_mul_of_dvd_left hpu
    have hpv : (p : ℤ) ∣ v₀ := (dvd_add_right hmul_dvd).mp hdvd
    have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpu hpv
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;>
      · have := hp.two_le; omega
  · have hu_ne : (u₀ : ZMod p) ≠ 0 := fun h0 ↦
      hpu ((ZMod.intCast_zmod_eq_zero_iff_dvd u₀ p).mp h0)
    have hz : ((u₀ * (-(c.val : ℤ)) + v₀ : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hc : (u₀ : ZMod p) * (-c) + (v₀ : ZMod p) = 0 := by
      simpa [ZMod.natCast_zmod_val] using hz
    have hmul : (u₀ : ZMod p)⁻¹ * ((u₀ : ZMod p) * (-c) + (v₀ : ZMod p)) = 0 := by
      rw [hc, mul_zero]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul, neg_add_eq_zero] at hmul
    exact hne hmul.symm

/-- If $p$ is a prime strictly exceeding the number of forms $k$ and each form has coprime
coefficients $\gcd(u_i, v_i) = 1$, then some integer $m \in \mathbb{Z}$ avoids $p$ on all $k$
forms. -/
theorem exists_not_dvd_of_isCoprime_of_lt {k : ℕ} {u v : Fin k → ℤ}
    (hcop : ∀ i : Fin k, IsCoprime (u i) (v i)) {p : ℕ} (hp : p.Prime) (hkp : k < p) :
    ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ u i * m + v i) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r : Fin k → ZMod p := fun i ↦ (u i : ZMod p)⁻¹ * (v i : ZMod p)
  have hlt : (Finset.univ.image r).card < (Finset.univ : Finset (ZMod p)).card := by
    calc (Finset.univ.image r).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
      _ < p := hkp
      _ = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨-(c.val : ℤ), fun i ↦ not_dvd_linearForm_of_ne_forbidden (hcop i) ?_⟩
  exact fun heq ↦ hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)

/-- Negative benchmark: the single linear form $L_0(n) = 2n + 4$ is not admissible because $2$
divides $2m + 4$ for every integer $m$. -/
theorem not_isAdmissibleLinearForms_two_four :
    ¬ IsAdmissibleLinearForms 1 ![2] ![4] := by
  intro h
  obtain ⟨m, hm⟩ := h.exists_not_dvd Nat.prime_two
  exact hm 0 ⟨m + 2, by simp; ring⟩

end Int

/-! ### Admissible Shift Families -/

namespace Nat

/-- A family of $k$ natural-number shifts $a : \mathrm{Fin}\,k \to \mathbb{N}$ is admissible if for
every prime $p \in \mathbb{N}$ there exists $m \in \mathbb{Z}$ such that $p \nmid (m + a_i)$ for
all $i : \mathrm{Fin}\,k$. -/
def IsAdmissibleShifts (k : ℕ) (a : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ m + (a i : ℤ))

/-- Definitional unfolding of `Nat.IsAdmissibleShifts`. -/
theorem isAdmissibleShifts_def (k : ℕ) (a : Fin k → ℕ) :
    IsAdmissibleShifts k a ↔
      ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ m + (a i : ℤ)) :=
  Iff.rfl

/-- Characterizing equivalence for `Nat.IsAdmissibleShifts`. -/
@[simp, grind =]
theorem isAdmissibleShifts_iff {k : ℕ} {a : Fin k → ℕ} :
    IsAdmissibleShifts k a ↔
      ∀ p : ℕ, p.Prime → ∃ m : ℤ, ∀ i : Fin k, ¬ ((p : ℤ) ∣ m + (a i : ℤ)) :=
  Iff.rfl

/-- A shift family $a$ is admissible if and only if the unit-slope linear-form family
$L_i(n) = n + a_i$ is admissible. -/
@[grind =]
theorem isAdmissibleShifts_iff_isAdmissibleLinearForms {k : ℕ} {a : Fin k → ℕ} :
    IsAdmissibleShifts k a ↔ Int.IsAdmissibleLinearForms k (fun _ ↦ 1) (fun i ↦ (a i : ℤ)) := by
  simp [isAdmissibleShifts_def, Int.isAdmissibleLinearForms_def]

/-- Precomposing an admissible shift family with any index map $f : \mathrm{Fin}\,\ell \to
\mathrm{Fin}\,k$ preserves admissibility. -/
theorem IsAdmissibleShifts.comp {k ℓ : ℕ} {a : Fin k → ℕ}
    (h : IsAdmissibleShifts k a) (f : Fin ℓ → Fin k) :
    IsAdmissibleShifts ℓ (a ∘ f) := fun p hp ↦
  let ⟨m, hm⟩ := h p hp
  ⟨m, fun j ↦ hm (f j)⟩

/-- Translating every shift in an admissible shift family by a fixed constant $N \in \mathbb{N}$
preserves admissibility. -/
theorem IsAdmissibleShifts.add_const {k : ℕ} {a : Fin k → ℕ}
    (h : IsAdmissibleShifts k a) (N : ℕ) :
    IsAdmissibleShifts k (fun i ↦ a i + N) := by
  intro p hp
  obtain ⟨m, hm⟩ := h p hp
  refine ⟨m - (N : ℤ), fun i ↦ ?_⟩
  have heq : m - (N : ℤ) + ((a i + N : ℕ) : ℤ) = m + (a i : ℤ) := by push_cast; ring
  rw [heq]
  exact hm i

/-- The empty shift family ($k = 0$) is admissible. -/
theorem isAdmissibleShifts_zero (a : Fin 0 → ℕ) : IsAdmissibleShifts 0 a :=
  fun _ _ ↦ ⟨0, fun i ↦ i.elim0⟩

/-- Every singleton shift family ($k = 1$) is admissible. -/
theorem isAdmissibleShifts_one (a : Fin 1 → ℕ) : IsAdmissibleShifts 1 a := by
  intro p hp
  refine ⟨1 - (a 0 : ℤ), fun i ↦ ?_⟩
  fin_cases i
  dsimp
  rw [sub_add_cancel]
  intro hdvd
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  omega

/-- Concrete positive benchmark: the prime-constellation triple $(0, 2, 6)$ is an admissible shift
family. -/
theorem isAdmissibleShifts_zero_two_six : IsAdmissibleShifts 3 ![0, 2, 6] := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, fun i ↦ ?_⟩
    fin_cases i <;> decide
  · by_cases hp3 : p = 3
    · subst hp3
      refine ⟨2, fun i ↦ ?_⟩
      fin_cases i <;> decide
    · have hp4 : 3 < p := by
        have := hp.two_le
        omega
      obtain ⟨m, hm⟩ := Int.exists_not_dvd_of_isCoprime_of_lt
        (u := fun _ : Fin 3 ↦ (1 : ℤ)) (v := fun i : Fin 3 ↦ ((![0, 2, 6] i : ℕ) : ℤ))
        (fun _ ↦ isCoprime_one_left) hp hp4
      exact ⟨m, fun i ↦ by simpa using hm i⟩

/-- Concrete negative benchmark: the pair $(0, 1)$ is not admissible because $2$ divides
$m(m + 1)$ for every integer $m$. -/
theorem not_isAdmissibleShifts_zero_one : ¬ IsAdmissibleShifts 2 ![0, 1] := by
  intro h
  obtain ⟨m, hm⟩ := h 2 Nat.prime_two
  have h0 := hm 0
  have h1 := hm 1
  simp only [Matrix.cons_val_zero, Nat.cast_zero, add_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_one] at h0 h1
  omega

end Nat

/-! ### Greedy-Mertens Extraction of Admissible Subfamilies -/

namespace Int

private noncomputable def siftedCardSeq (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => siftedCardSeq s k - siftedCardSeq s k / Nat.nth Nat.Prime k

private lemma siftedCardSeq_le_succ (s k : ℕ) : siftedCardSeq s (k + 1) ≤ siftedCardSeq s k :=
  Nat.sub_le _ _

private lemma siftedCardSeq_antitone (s : ℕ) : Antitone (siftedCardSeq s) :=
  antitone_nat_of_succ_le (siftedCardSeq_le_succ s)

private lemma siftedCardSeq_le_self (s k : ℕ) : siftedCardSeq s k ≤ s :=
  siftedCardSeq_antitone s (Nat.zero_le k)

private lemma mul_one_sub_inv_le_siftedCardSeq_succ (s k : ℕ) :
    (siftedCardSeq s k : ℝ) * (1 - 1 / (Nat.nth Nat.Prime k : ℝ)) ≤
      (siftedCardSeq s (k + 1) : ℝ) := by
  set n := siftedCardSeq s k
  set p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.prime_nth_prime k
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    exact_mod_cast Nat.div_mul_le_self n p
  have hsub : ((n - n / p : ℕ) : ℝ) = (n : ℝ) - ((n / p : ℕ) : ℝ) :=
    Nat.cast_sub (Nat.div_le_self n p)
  change (n : ℝ) * (1 - 1 / (p : ℝ)) ≤ ((n - n / p : ℕ) : ℝ)
  rw [hsub, mul_sub, mul_one, mul_one_div]
  linarith

private lemma mul_prod_le_siftedCardSeq (s t : ℕ) :
    (s : ℝ) * (∏ k ∈ Finset.range t, (1 - 1 / (Nat.nth Nat.Prime k : ℝ))) ≤
      (siftedCardSeq s t : ℝ) := by
  induction t with
  | zero => simp [siftedCardSeq]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    have hp2 : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le
    have hpos : 0 ≤ 1 - 1 / (Nat.nth Nat.Prime k : ℝ) := by
      have : 1 / (Nat.nth Nat.Prime k : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime k)) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_right ih hpos).trans (mul_one_sub_inv_le_siftedCardSeq_succ s k)

private lemma exists_sifted_subset {s : ℕ} {u v : Fin s → ℤ}
    (hcop : ∀ j : Fin s, IsCoprime (u j) (v j)) {p : ℕ} (hp : p.Prime) (S : Finset (Fin s)) :
    ∃ S' : Finset (Fin s), S' ⊆ S ∧ S'.card = S.card - S.card / p ∧
      ∃ m : ℤ, ∀ j ∈ S', ¬ ((p : ℤ) ∣ u j * m + v j) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r : Fin s → ZMod p := fun j ↦ (u j : ZMod p)⁻¹ * (v j : ZMod p)
  have hsum : ∑ c ∈ (Finset.univ : Finset (ZMod p)), (S.filter (fun j ↦ r j = c)).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (fun j _ ↦ Finset.mem_univ (r j))).symm
  have hex_c : ∃ c : ZMod p, (S.filter (fun j ↦ r j = c)).card ≤ S.card / p := by
    by_contra! hgt
    have hle : ∑ _c ∈ (Finset.univ : Finset (ZMod p)), (S.card / p + 1) ≤
        ∑ c ∈ (Finset.univ : Finset (ZMod p)), (S.filter (fun j ↦ r j = c)).card :=
      Finset.sum_le_sum fun c _ ↦ hgt c
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, smul_eq_mul, hsum] at hle
    have hlt : S.card < S.card / p * p + p := Nat.lt_div_mul_add hp.pos
    nlinarith
  obtain ⟨c, hc⟩ := hex_c
  let T := S \ S.filter (fun j ↦ r j = c)
  have hsub_filt : S.filter (fun j ↦ r j = c) ⊆ S := Finset.filter_subset _ _
  have hT_card : S.card - S.card / p ≤ T.card := by
    rw [Finset.card_sdiff_of_subset hsub_filt]
    exact Nat.sub_le_sub_left hc S.card
  obtain ⟨S', hS'T, hS'_card⟩ := Finset.exists_subset_card_eq hT_card
  refine ⟨S', hS'T.trans Finset.sdiff_subset, hS'_card, -(c.val : ℤ), fun j hj ↦ ?_⟩
  have hjT := hS'T hj
  have hne : r j ≠ c := fun heq ↦ (Finset.mem_sdiff.mp hjT).2
    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hjT).1, heq⟩)
  exact not_dvd_linearForm_of_ne_forbidden (hcop j) hne

private noncomputable def siftedFamilyChain {s : ℕ} (u v : Fin s → ℤ)
    (hcop : ∀ j : Fin s, IsCoprime (u j) (v j)) :
    (k : ℕ) → {S : Finset (Fin s) // S.card = siftedCardSeq s k}
  | 0 => ⟨Finset.univ, Fintype.card_fin s⟩
  | k + 1 =>
    let prev := siftedFamilyChain u v hcop k
    let step := exists_sifted_subset hcop (Nat.prime_nth_prime k) prev.val
    ⟨step.choose, by rw [step.choose_spec.2.1, prev.property]; rfl⟩

private lemma siftedFamilyChain_succ_subset {s : ℕ} (u v : Fin s → ℤ)
    (hcop : ∀ j : Fin s, IsCoprime (u j) (v j)) (k : ℕ) :
    (siftedFamilyChain u v hcop (k + 1)).val ⊆ (siftedFamilyChain u v hcop k).val :=
  (exists_sifted_subset hcop (Nat.prime_nth_prime k)
      (siftedFamilyChain u v hcop k).val).choose_spec.1

private lemma siftedFamilyChain_antitone {s : ℕ} (u v : Fin s → ℤ)
    (hcop : ∀ j : Fin s, IsCoprime (u j) (v j)) :
    Antitone (fun k ↦ (siftedFamilyChain u v hcop k).val) :=
  antitone_nat_of_succ_le (siftedFamilyChain_succ_subset u v hcop)

private lemma siftedFamilyChain_exists_not_dvd {s : ℕ} (u v : Fin s → ℤ)
    (hcop : ∀ j : Fin s, IsCoprime (u j) (v j)) (k : ℕ) :
    ∃ m : ℤ, ∀ j ∈ (siftedFamilyChain u v hcop (k + 1)).val,
      ¬ ((Nat.nth Nat.Prime k : ℤ) ∣ u j * m + v j) :=
  (exists_sifted_subset hcop (Nat.prime_nth_prime k)
    (siftedFamilyChain u v hcop k).val).choose_spec.2.2

private lemma exists_prod_primesLE_ge_div_log :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℕ, 2 ≤ P →
      c / Real.log (P : ℝ) ≤ ∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  set L₀ := Real.exp (-Real.eulerMascheroniConstant)
  have hL₀_pos : 0 < L₀ := Real.exp_pos _
  set X₀ := Real.exp (max 1 (2 * C / L₀))
  set N₀ : ℕ := ⌈X₀⌉₊ + 2
  let P_N₀ : ℝ := ∏ p ∈ Nat.primesLE N₀, (1 - 1 / (p : ℝ))
  have hfactor_pos : ∀ {q : ℕ}, q.Prime → 0 < 1 - 1 / (q : ℝ) := fun {q} hq ↦ by
    have hlt : 1 / (q : ℝ) < 1 := (div_lt_one (by exact_mod_cast hq.pos)).mpr
      (by exact_mod_cast hq.one_lt)
    linarith
  have hPN₀_pos : 0 < P_N₀ :=
    Finset.prod_pos fun p hp ↦ hfactor_pos (Nat.prime_of_mem_primesLE hp)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c := min (L₀ / 2) (P_N₀ * Real.log 2)
  have hc_pos : 0 < c := lt_min (half_pos hL₀_pos) (mul_pos hPN₀_pos hlog2_pos)
  refine ⟨c, hc_pos, fun P hP2 ↦ ?_⟩
  have hP2_real : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlogP_pos]
  by_cases hPN : P ≤ N₀
  · have hsub : Nat.primesLE P ⊆ Nat.primesLE N₀ := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hPN, Nat.prime_of_mem_primesLE hp⟩
    have hprod_ge : P_N₀ ≤ ∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ)) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hsub
        (fun p hp ↦ (hfactor_pos (Nat.prime_of_mem_primesLE hp)).le)
        (fun p _ _ ↦ sub_le_self 1 (by positivity))
    have hlog_ge : Real.log 2 ≤ Real.log (P : ℝ) := Real.log_le_log zero_lt_two hP2_real
    calc c ≤ P_N₀ * Real.log 2 := min_le_right _ _
      _ ≤ (∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ))) * Real.log (P : ℝ) :=
          mul_le_mul hprod_ge hlog_ge hlog2_pos.le
            (Finset.prod_nonneg fun p hp ↦ (hfactor_pos (Nat.prime_of_mem_primesLE hp)).le)
  · push Not at hPN
    have hX₀_lt : X₀ < (P : ℝ) := by
      have hceil : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
      have hcast : (⌈X₀⌉₊ : ℝ) + 2 < (P : ℝ) := by exact_mod_cast hPN
      linarith
    have hlog_gt : max 1 (2 * C / L₀) < Real.log (P : ℝ) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX₀_lt
    have hC_div : C / Real.log (P : ℝ) ≤ L₀ / 2 := by
      rw [div_le_div_iff₀ hlogP_pos zero_lt_two]
      have h2C : 2 * C / L₀ < Real.log (P : ℝ) := (le_max_right 1 _).trans_lt hlog_gt
      have h2C' : 2 * C < Real.log (P : ℝ) * L₀ := (div_lt_iff₀ hL₀_pos).mp h2C
      linarith
    have hmert := (abs_le.mp (hC (P : ℝ) hP2_real)).1
    rw [Nat.floor_natCast, ← Nat.primesLE_eq_filter_Icc_one] at hmert
    calc c ≤ L₀ / 2 := min_le_left _ _
      _ ≤ L₀ - C / Real.log (P : ℝ) := by linarith
      _ ≤ (∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ))) * Real.log (P : ℝ) := by linarith

/-- **Greedy-Mertens Admissible Subfamily Extraction Theorem**: there exists an absolute constant
$c > 0$ such that every family of $s \ge 5$ pairwise distinct integer linear forms
$L_i(n) = u_i n + v_i$ with $1 \le u_i$ and $\gcd(u_i, v_i) = 1$ contains an admissible subfamily
of cardinality $\ell \ge 1$ satisfying $\ell \ge c s / \log s$. -/
theorem exists_admissible_subfamily_of_coprime :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℕ}, 5 ≤ s → ∀ (u v : Fin s → ℤ),
      (∀ i : Fin s, 1 ≤ u i) →
      (∀ i : Fin s, IsCoprime (u i) (v i)) →
      Function.Injective (fun i : Fin s ↦ (u i, v i)) →
      ∃ (ℓ : ℕ) (emb : Fin ℓ ↪ Fin s),
        1 ≤ ℓ ∧ c * ((s : ℝ) / Real.log (s : ℝ)) ≤ (ℓ : ℝ) ∧
        Int.IsAdmissibleLinearForms ℓ (u ∘ emb) (v ∘ emb) := by
  classical
  obtain ⟨c, hc_pos, hc_mert⟩ := exists_prod_primesLE_ge_div_log
  refine ⟨c, hc_pos, ?_⟩
  rintro s hs u v hu hcop -
  have hex_stop : ∃ k : ℕ, siftedCardSeq s k < Nat.nth Nat.Prime k := by
    refine ⟨s + 1, ?_⟩
    have hle1 : siftedCardSeq s (s + 1) ≤ s := siftedCardSeq_le_self s (s + 1)
    have hle2 : s + 1 ≤ Nat.nth Nat.Prime (s + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (s + 1)
    omega
  set t := Nat.find hex_stop
  have ht_spec : siftedCardSeq s t < Nat.nth Nat.Prime t := Nat.find_spec hex_stop
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have ht_eq : t = 0 := by omega
    rw [ht_eq] at ht_spec
    have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    change s < Nat.nth Nat.Prime 0 at ht_spec
    omega
  have ht_prev : Nat.nth Nat.Prime (t - 1) ≤ siftedCardSeq s (t - 1) :=
    not_lt.mp (Nat.find_min hex_stop (by omega : t - 1 < t))
  set ℓ := siftedCardSeq s t
  set P := Nat.nth Nat.Prime (t - 1)
  have hP_prime : P.Prime := Nat.prime_nth_prime (t - 1)
  have hP_le_succ : P ≤ ℓ + 1 := by
    have hstep := mul_one_sub_inv_le_siftedCardSeq_succ s (t - 1)
    have ht_sub : t - 1 + 1 = t := by omega
    rw [ht_sub] at hstep
    have h1pos : 0 ≤ 1 - 1 / (P : ℝ) := by
      have : 1 / (P : ℝ) ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast hP_prime.one_lt.le) (by positivity)
      linarith
    have hP_cast : (P : ℝ) ≤ (siftedCardSeq s (t - 1) : ℝ) := by exact_mod_cast ht_prev
    have hmul : (P : ℝ) * (1 - 1 / (P : ℝ)) ≤ (ℓ : ℝ) :=
      (mul_le_mul_of_nonneg_right hP_cast h1pos).trans hstep
    have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hP_prime.ne_zero
    have hsimp : (P : ℝ) * (1 - 1 / (P : ℝ)) = (P : ℝ) - 1 := by field_simp
    rw [hsimp] at hmul
    have hle_real : (P : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hle_real
  have hℓ_pos : 1 ≤ ℓ := by
    rcases eq_or_lt_of_le ht_pos with ht1 | ht2
    · have hℓ_eq : ℓ = siftedCardSeq s 1 := congrArg (siftedCardSeq s) ht1.symm
      rw [hℓ_eq]
      change 1 ≤ s - s / Nat.nth Nat.Prime 0
      rw [Nat.nth_prime_zero_eq_two]
      omega
    · have hP_gt : 2 < P := by
        rw [← Nat.nth_prime_zero_eq_two]
        exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < t - 1)
      omega
  have hℓ_le : ℓ + 1 ≤ s := by
    have hle1 : ℓ ≤ siftedCardSeq s 1 := siftedCardSeq_antitone s ht_pos
    have hs1 : siftedCardSeq s 1 = s - s / 2 := by
      simp [siftedCardSeq, Nat.nth_prime_zero_eq_two]
    omega
  have hP_le_s : P ≤ s := hP_le_succ.trans hℓ_le
  let S_t := (siftedFamilyChain u v hcop t).val
  have hS_t_card : S_t.card = ℓ := (siftedFamilyChain u v hcop t).property
  let emb : Fin ℓ ↪ Fin s := (S_t.orderEmbOfFin hS_t_card).toEmbedding
  have hemb_mem : ∀ r : Fin ℓ, emb r ∈ S_t := fun r ↦ S_t.orderEmbOfFin_mem hS_t_card r
  refine ⟨ℓ, emb, hℓ_pos, ?_, ?_⟩
  · have hprod_eq : ∏ k ∈ Finset.range t, (1 - 1 / (Nat.nth Nat.Prime k : ℝ)) =
        ∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ)) := by
      rw [Nat.prod_primesLE_eq_prod_range_nth, Nat.primeCounting_nth_prime,
        show t - 1 + 1 = t by omega]
    have hlogP_pos : 0 < Real.log (P : ℝ) :=
      Real.log_pos (by exact_mod_cast hP_prime.one_lt)
    have hlog_mono : Real.log (P : ℝ) ≤ Real.log (s : ℝ) :=
      Real.log_le_log (by exact_mod_cast hP_prime.pos) (by exact_mod_cast hP_le_s)
    have hdiv_mono : c / Real.log (s : ℝ) ≤ c / Real.log (P : ℝ) :=
      div_le_div_of_nonneg_left hc_pos.le hlogP_pos hlog_mono
    calc c * ((s : ℝ) / Real.log (s : ℝ))
        = (s : ℝ) * (c / Real.log (s : ℝ)) := by ring
      _ ≤ (s : ℝ) * (c / Real.log (P : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_mono (Nat.cast_nonneg s)
      _ ≤ (s : ℝ) * ∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (hc_mert P hP_prime.two_le) (Nat.cast_nonneg s)
      _ = (s : ℝ) * ∏ k ∈ Finset.range t, (1 - 1 / (Nat.nth Nat.Prime k : ℝ)) := by rw [hprod_eq]
      _ ≤ (ℓ : ℝ) := mul_prod_le_siftedCardSeq s t
  · refine ⟨fun r ↦ hu (emb r), fun p hp ↦ ?_⟩
    set k := Nat.count Nat.Prime p
    have hpk : Nat.nth Nat.Prime k = p := Nat.nth_count hp
    by_cases hkt : k < t
    · obtain ⟨m, hm⟩ := siftedFamilyChain_exists_not_dvd u v hcop k
      rw [hpk] at hm
      have hsub : S_t ⊆ (siftedFamilyChain u v hcop (k + 1)).val :=
        siftedFamilyChain_antitone u v hcop (by omega : k + 1 ≤ t)
      exact ⟨m, fun r ↦ hm (emb r) (hsub (hemb_mem r))⟩
    · have hlt_p : ℓ < p := by
        have hmono : Nat.nth Nat.Prime t ≤ Nat.nth Nat.Prime k :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (not_lt.mp hkt)
        omega
      exact exists_not_dvd_of_isCoprime_of_lt (fun r ↦ hcop (emb r)) hp hlt_p

end Int

/-! ### Dickson's Prime Clusters Conjecture and Quantitative Refinement -/

namespace Nat

/-- **Dickson's Prime Clusters Conjecture** (qualitative shift form): for every $k \in \mathbb{N}$
and every injective admissible shift family $a : \mathrm{Fin}\,k \to \mathbb{N}$, there exist
arbitrarily large $n \in \mathbb{N}$ such that $n + a_i$ is prime for all $i : \mathrm{Fin}\,k$. -/
def DicksonPrimeClustersConjecture : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ),
    Function.Injective a →
    Nat.IsAdmissibleShifts k a →
    ∃ᶠ n : ℕ in Filter.atTop, ∀ i : Fin k, (n + a i).Prime

/-- Definitional unfolding of `Nat.DicksonPrimeClustersConjecture`. -/
theorem dicksonPrimeClustersConjecture_def :
    DicksonPrimeClustersConjecture ↔
      ∀ (k : ℕ) (a : Fin k → ℕ),
        Function.Injective a →
        Nat.IsAdmissibleShifts k a →
        ∃ᶠ n : ℕ in Filter.atTop, ∀ i : Fin k, (n + a i).Prime :=
  Iff.rfl

/-- Characterizing equivalence for `Nat.DicksonPrimeClustersConjecture`. -/
@[simp, grind =]
theorem dicksonPrimeClustersConjecture_iff :
    DicksonPrimeClustersConjecture ↔
      ∀ (k : ℕ) (a : Fin k → ℕ),
        Function.Injective a →
        Nat.IsAdmissibleShifts k a →
        ∃ᶠ n : ℕ in Filter.atTop, ∀ i : Fin k, (n + a i).Prime :=
  Iff.rfl

/-- **Quantitative Dickson Conjecture**: for every $\delta > 0$, there exists an integer $x_0 \ge 1$
such that for all $x \ge x_0$ and every injective admissible shift family
$a : \mathrm{Fin}\,k \to \mathbb{N}$ with $k \le (\log x)^{1 - \delta}$ and
$a_i \le x^{1 - \delta}$ for all $i$, some integer $1 \le n \le x$ makes every $n + a_i$ prime. -/
def QuantitativeDicksonConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ (k : ℕ) (a : Fin k → ℕ),
    Function.Injective a →
    Nat.IsAdmissibleShifts k a →
    (k : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 - δ) →
    (∀ i : Fin k, (a i : ℝ) ≤ (x : ℝ) ^ (1 - δ)) →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ x ∧ ∀ i : Fin k, (n + a i).Prime

/-- Definitional unfolding of `Nat.QuantitativeDicksonConjecture`. -/
theorem quantitativeDicksonConjecture_def :
    QuantitativeDicksonConjecture ↔
      ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ (k : ℕ) (a : Fin k → ℕ),
        Function.Injective a →
        Nat.IsAdmissibleShifts k a →
        (k : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 - δ) →
        (∀ i : Fin k, (a i : ℝ) ≤ (x : ℝ) ^ (1 - δ)) →
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ x ∧ ∀ i : Fin k, (n + a i).Prime :=
  Iff.rfl

/-- Characterizing equivalence for `Nat.QuantitativeDicksonConjecture`. -/
@[simp, grind =]
theorem quantitativeDicksonConjecture_iff :
    QuantitativeDicksonConjecture ↔
      ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ (k : ℕ) (a : Fin k → ℕ),
        Function.Injective a →
        Nat.IsAdmissibleShifts k a →
        (k : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 - δ) →
        (∀ i : Fin k, (a i : ℝ) ≤ (x : ℝ) ^ (1 - δ)) →
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ x ∧ ∀ i : Fin k, (n + a i).Prime :=
  Iff.rfl

/-- `Nat.QuantitativeDicksonConjecture` implies `Nat.DicksonPrimeClustersConjecture` by applying
the $\delta = 1 / 2$ quantitative bound to translated shift families $a_i + N$. -/
theorem dicksonPrimeClustersConjecture_of_quantitativeDicksonConjecture
    (hQ : QuantitativeDicksonConjecture) : DicksonPrimeClustersConjecture := by
  intro k a hinj hadm
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨x₀, _, hx₀⟩ := hQ (1 / 2) (by norm_num)
  let M : ℕ := Finset.univ.sup (fun i : Fin k ↦ a i + N)
  let L : ℕ := max 1 (max (k ^ 2) (M ^ 2))
  let x : ℕ := max x₀ ⌈Real.exp (L : ℝ)⌉₊
  have hx_ge : x₀ ≤ x := le_max_left _ _
  have hexp_le : Real.exp (L : ℝ) ≤ (x : ℝ) :=
    (Nat.le_ceil (Real.exp (L : ℝ))).trans (by exact_mod_cast le_max_right x₀ _)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := le_max_left _ _
    exact_mod_cast this
  have hL_le_log : (L : ℝ) ≤ Real.log (x : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (L : ℝ)) hexp_le
  have hL_le_x : (L : ℝ) ≤ (x : ℝ) :=
    (by linarith [Real.add_one_le_exp (L : ℝ)] : (L : ℝ) ≤ Real.exp (L : ℝ)).trans hexp_le
  have hrpow_sq : ∀ n : ℕ, (n : ℝ) = ((n ^ 2 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := fun n ↦ by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hk_le : (k : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 - (1 / 2 : ℝ)) := by
    rw [hrpow_sq k]
    have hkL : ((k ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_max_left (k ^ 2) (M ^ 2)).trans (le_max_right 1 _)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hkL.trans hL_le_log) (by norm_num)
  have hM_le : (M : ℝ) ≤ (x : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    rw [hrpow_sq M]
    have hML : ((M ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_max_right (k ^ 2) (M ^ 2)).trans (le_max_right 1 _)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hML.trans hL_le_x) (by norm_num)
  have hinj' : Function.Injective (fun i : Fin k ↦ a i + N) :=
    fun i j hij ↦ hinj (Nat.add_right_cancel hij)
  have ha'_le : ∀ i : Fin k, ((a i + N : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - (1 / 2 : ℝ)) := fun i ↦
    (Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin k ↦ a j + N) (Finset.mem_univ i))).trans hM_le
  obtain ⟨n', _, _, hn'⟩ := hx₀ x hx_ge k (fun i ↦ a i + N) hinj' (hadm.add_const N) hk_le ha'_le
  refine ⟨n' + N, Nat.le_add_left N n', fun i ↦ ?_⟩
  have heq : n' + N + a i = n' + (a i + N) := by omega
  rw [heq]
  exact hn' i

/-- Unconditional $k = 1$ base case of Dickson's conjecture: for every constant shift
$c \in \mathbb{N}$, there exist arbitrarily large $n \in \mathbb{N}$ with $n + c$ prime. -/
theorem frequently_prime_add_const (c : ℕ) :
    ∃ᶠ n : ℕ in Filter.atTop, (n + c).Prime := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + c)
  exact ⟨p - c, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- Unconditional $\delta \ge 1$ range of `Nat.QuantitativeDicksonConjecture`: when $\delta \ge 1$,
taking $x_0 = 3$ forces $k \le 1$ and $a_i \in \{0, 1\}$, so $n = 2 \le x$ yields prime values
$n + a_i \in \{2, 3\}$. -/
theorem exists_prime_shifts_of_one_le_delta {δ : ℝ} (hδ : 1 ≤ δ) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ (k : ℕ) (a : Fin k → ℕ),
      Function.Injective a →
      Nat.IsAdmissibleShifts k a →
      (k : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 - δ) →
      (∀ i : Fin k, (a i : ℝ) ≤ (x : ℝ) ^ (1 - δ)) →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ x ∧ ∀ i : Fin k, (n + a i).Prime := by
  refine ⟨3, by omega, ?_⟩
  rintro x hx k a - - - ha
  have hx_real : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hexp_nonpos : 1 - δ ≤ 0 := by linarith
  have hrpow_x : (x : ℝ) ^ (1 - δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp_nonpos
  refine ⟨2, by omega, by omega, fun i ↦ ?_⟩
  have hai_real : (a i : ℝ) ≤ 1 := (ha i).trans hrpow_x
  have hai : a i ≤ 1 := by exact_mod_cast hai_real
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hai with h0 | h1
  · rw [h0]; exact Nat.prime_two
  · rw [h1]; exact Nat.prime_three

/-- Non-admissibility sharpness at $(0, 1)$: for every $n \ne 2$, $n + 0$ and $n + 1$ cannot both
be prime. -/
theorem not_forall_prime_add_zero_one {n : ℕ} (hn : n ≠ 2) :
    ¬ ∀ i : Fin 2, (n + (![0, 1] : Fin 2 → ℕ) i).Prime := by
  intro h
  have h0 : n.Prime := by simpa using h 0
  have h1 : (n + 1).Prime := by simpa using h 1
  rcases h0.eq_two_or_odd with rfl | hodd
  · exact hn rfl
  · have hdvd : 2 ∣ n + 1 := by omega
    have heq := (h1.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by omega)
    have hp2 := h0.two_le
    omega

/-- Consequence of `Nat.not_forall_prime_add_zero_one`: simultaneous primality for the
non-admissible injective shift pair $(0, 1)$ does not occur frequently as $n \to \infty$. -/
theorem not_frequently_forall_prime_add_zero_one :
    ¬ ∃ᶠ n : ℕ in Filter.atTop, ∀ i : Fin 2, (n + (![0, 1] : Fin 2 → ℕ) i).Prime := by
  rw [Filter.not_frequently]
  filter_upwards [Filter.eventually_gt_atTop 2] with n hn
  exact not_forall_prime_add_zero_one hn.ne'

end Nat
