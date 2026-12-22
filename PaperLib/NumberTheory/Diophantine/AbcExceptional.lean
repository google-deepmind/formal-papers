module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exceptional $abc$ Triples, Radical-Fiber Sets, and Power-Saving Hypotheses

This module provides canonical finite-set carriers and reusable arithmetic infrastructure around
the exceptional set $\mathcal{E}_\varepsilon(N)$ of the Masser--Oesterlé $abc$ conjecture,
following:
* `Nat.abcExceptionalSet ε N`, the finite set of coprime triples
  $(a, b, c) \in \{1, \dots, N\}^3$ with $a + b = c$ and $\mathrm{rad}(abc) < c^{1 - \varepsilon}$,
  with membership, monotonicity, empty base cases ($\varepsilon \ge 1$ and $N \le 2$), concrete
  non-vacuity witness $(1, 8, 9) \in \mathcal{E}_{1/10}(9)$, and sharpness counterexample at
  $\varepsilon = -1$;
* `Nat.fixedRadicalIcc r N` ($\mathcal{R}(r, N) = \{1 \le n \le N : \mathrm{rad}(n) = r\}$) and
  `Nat.boundedRadicalIcc lam N`
  ($\mathcal{B}(\lambda, N) = \{1 \le n \le N : \mathrm{rad}(n) \le N^\lambda\}$);
* equivalences between `TauCeti.AbcConjecture` and the strict lower radical bound
  $K_\varepsilon c^{1 - \varepsilon} < \mathrm{rad}(abc)$, finiteness of exceptional triples, and
  uniform boundedness $|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(1)$;
* the named conditional hypothesis `Nat.BrowningLichtmanTeravainenHypothesis` formulating the
  2024 Browning--Lichtman--Teräväinen power-saving bound
  $|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(N^{33/50})$ together with its asymptotic
  Big-$O$ and little-$o$ consequences under standard Lean axioms.

## Main declarations

- `Nat.abcExceptionalSet`, `Nat.abcExceptionalSet_def`, `Nat.mem_abcExceptionalSet`,
  `Nat.abcExceptionalSet_mono_N`, `Nat.abcExceptionalSet_antitone_eps`,
  `Nat.abcExceptionalSet_zero`, `Nat.abcExceptionalSet_eq_empty_of_one_le`,
  `Nat.abcExceptionalSet_eq_empty_of_le_two`: exceptional $abc$ triples in $\{1, \dots, N\}^3$
- `Nat.fixedRadicalIcc`, `Nat.fixedRadicalIcc_def`, `Nat.mem_fixedRadicalIcc`,
  `Nat.fixedRadicalIcc_mono`, `Nat.fixedRadicalIcc_zero_left`, `Nat.fixedRadicalIcc_zero_right`:
  fixed-radical fiber sets $\mathcal{R}(r, N)$
- `Nat.boundedRadicalIcc`, `Nat.boundedRadicalIcc_def`, `Nat.mem_boundedRadicalIcc`,
  `Nat.boundedRadicalIcc_zero`: bounded-radical sets $\mathcal{B}(\lambda, N)$
- `Nat.abcConjecture_iff_lt_radical_rpow`, `Nat.abcConjecture_iff_finite_abcExceptional`,
  `Nat.abcConjecture_iff_bdd_card_abcExceptionalSet`: equivalent formulations of
  `TauCeti.AbcConjecture`
- `Nat.one_eight_nine_mem_abcExceptionalSet`,
  `Nat.not_forall_abcExceptionalSet_bound_without_eps_pos`: non-vacuity witness and sharpness
  counterexample
- `Nat.BrowningLichtmanTeravainenHypothesis`, `Nat.browningLichtmanTeravainenHypothesis_def`,
  `Nat.browningLichtmanTeravainenHypothesis_iff`,
  `Nat.card_abcExceptionalSet_isBigO_of_blt`,
  `Nat.card_abcExceptionalSet_isLittleO_two_thirds_of_blt`,
  `Nat.card_abcExceptionalSet_isLittleO_sq_of_blt`: named 2024 power-saving hypothesis and
  conditional asymptotic consequences under standard Lean axioms

## References

* Jared Duker Lichtman, *The $abc$ conjecture is true almost always*, arXiv:2505.13991 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open UniqueFactorizationMonoid

namespace Nat

/-! ### Exceptional $abc$ Sets and Radical-Fiber Carriers -/

/-- The finite set $\mathcal{E}_\varepsilon(N)$ of coprime triples $(a, b, c) \in \{1, \dots, N\}^3$
satisfying $a + b = c$ and $\mathrm{rad}(abc) < c^{1 - \varepsilon}$. -/
noncomputable def abcExceptionalSet (ε : ℝ) (N : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
      ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) < (t.2.2 : ℝ) ^ (1 - ε))

/-- Explicit definition of `Nat.abcExceptionalSet`. -/
theorem abcExceptionalSet_def (ε : ℝ) (N : ℕ) :
    abcExceptionalSet ε N = by
      classical
      exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
          ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) < (t.2.2 : ℝ) ^ (1 - ε)) := by
  rfl

/-- Membership characterization for `Nat.abcExceptionalSet`. -/
@[simp, grind =]
theorem mem_abcExceptionalSet {ε : ℝ} {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ abcExceptionalSet ε N ↔
      (1 ≤ t.1 ∧ t.1 ≤ N) ∧ (1 ≤ t.2.1 ∧ t.2.1 ≤ N) ∧ (1 ≤ t.2.2 ∧ t.2.2 ≤ N) ∧
        t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
        ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) < (t.2.2 : ℝ) ^ (1 - ε) := by
  simp only [abcExceptionalSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- Monotonicity of `Nat.abcExceptionalSet` in the box bound `N`. -/
theorem abcExceptionalSet_mono_N (ε : ℝ) {M N : ℕ} (hMN : M ≤ N) :
    abcExceptionalSet ε M ⊆ abcExceptionalSet ε N := by
  intro t ht
  rw [mem_abcExceptionalSet] at ht ⊢
  rcases ht with ⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩, ⟨hc1, hcM⟩, hcop, hsum, hrad⟩
  exact ⟨⟨ha1, haM.trans hMN⟩, ⟨hb1, hbM.trans hMN⟩, ⟨hc1, hcM.trans hMN⟩, hcop, hsum, hrad⟩

/-- Antitonicity of `Nat.abcExceptionalSet` in the exponent parameter `ε`. -/
theorem abcExceptionalSet_antitone_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (N : ℕ) :
    abcExceptionalSet ε₂ N ⊆ abcExceptionalSet ε₁ N := by
  intro t ht
  rw [mem_abcExceptionalSet] at ht ⊢
  rcases ht with ⟨ha, hb, hc, hcop, hsum, hrad⟩
  refine ⟨ha, hb, hc, hcop, hsum, hrad.trans_le ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc.1) (by linarith)

/-- For $N = 0$, `Nat.abcExceptionalSet ε 0` is empty. -/
@[simp]
theorem abcExceptionalSet_zero (ε : ℝ) : abcExceptionalSet ε 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_abcExceptionalSet] at ht
  omega

/-- When $\varepsilon \ge 1$, `Nat.abcExceptionalSet ε N` is empty for every `N`. -/
theorem abcExceptionalSet_eq_empty_of_one_le {ε : ℝ} (hε : 1 ≤ ε) (N : ℕ) :
    abcExceptionalSet ε N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_abcExceptionalSet] at ht
  have h1 : (1 : ℝ) ≤ ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.radical_pos _)
  have h2 : (t.2.2 : ℝ) ^ (1 - ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ht.2.2.1.1) (by linarith)
  linarith [ht.2.2.2.2.2]

/-- When $\varepsilon \ge 0$ and $N \le 2$, `Nat.abcExceptionalSet ε N` is empty. -/
theorem abcExceptionalSet_eq_empty_of_le_two {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (hN : N ≤ 2) :
    abcExceptionalSet ε N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_abcExceptionalSet] at ht
  rcases ht with ⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, hcN⟩, _, hsum, hrad⟩
  have ha_eq : t.1 = 1 := by omega
  have hb_eq : t.2.1 = 1 := by omega
  have hc_eq : t.2.2 = 2 := by omega
  rw [ha_eq, hb_eq, hc_eq] at hrad
  have hrad2 : radical (1 * 1 * 2) = 2 := by
    rw [one_mul, one_mul, Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors]
    simp
  have h2 : (2 : ℝ) ^ (1 - ε) ≤ 2 := by
    calc
      (2 : ℝ) ^ (1 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  rw [hrad2] at hrad
  norm_num at hrad
  linarith

/-- The finite set $\mathcal{R}(r, N) = \{1 \le n \le N : \mathrm{rad}(n) = r\}$. -/
noncomputable def fixedRadicalIcc (r N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n ↦ radical n = r)

/-- Explicit definition of `Nat.fixedRadicalIcc`. -/
theorem fixedRadicalIcc_def (r N : ℕ) :
    fixedRadicalIcc r N = (Finset.Icc 1 N).filter (fun n ↦ radical n = r) := by
  rfl

/-- Membership characterization for `Nat.fixedRadicalIcc`. -/
@[simp, grind =]
theorem mem_fixedRadicalIcc {r N n : ℕ} :
    n ∈ fixedRadicalIcc r N ↔ (1 ≤ n ∧ n ≤ N) ∧ radical n = r := by
  simp only [fixedRadicalIcc, Finset.mem_filter, Finset.mem_Icc]

/-- Monotonicity of `Nat.fixedRadicalIcc` in the upper cutoff `N`. -/
theorem fixedRadicalIcc_mono (r : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    fixedRadicalIcc r M ⊆ fixedRadicalIcc r N := by
  intro n hn
  rw [mem_fixedRadicalIcc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans hMN⟩, hn.2⟩

/-- Since $\mathrm{rad}(n) \ge 1$ for every $n \in \mathbb{N}$, `Nat.fixedRadicalIcc 0 N` is
empty. -/
@[simp]
theorem fixedRadicalIcc_zero_left (N : ℕ) : fixedRadicalIcc 0 N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_fixedRadicalIcc] at hn
  exact (Nat.radical_pos n).ne' hn.2

/-- For $N = 0$, `Nat.fixedRadicalIcc r 0` is empty. -/
@[simp]
theorem fixedRadicalIcc_zero_right (r : ℕ) : fixedRadicalIcc r 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_fixedRadicalIcc] at hn
  omega

/-- The finite set $\mathcal{B}(\lambda, N) = \{1 \le n \le N : \mathrm{rad}(n) \le N^\lambda\}$. -/
noncomputable def boundedRadicalIcc (lam : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n ↦ ((radical n : ℕ) : ℝ) ≤ (N : ℝ) ^ lam)

/-- Explicit definition of `Nat.boundedRadicalIcc`. -/
theorem boundedRadicalIcc_def (lam : ℝ) (N : ℕ) :
    boundedRadicalIcc lam N = by
      classical
      exact (Finset.Icc 1 N).filter (fun n ↦ ((radical n : ℕ) : ℝ) ≤ (N : ℝ) ^ lam) := by
  rfl

/-- Membership characterization for `Nat.boundedRadicalIcc`. -/
@[simp, grind =]
theorem mem_boundedRadicalIcc {lam : ℝ} {N n : ℕ} :
    n ∈ boundedRadicalIcc lam N ↔
      (1 ≤ n ∧ n ≤ N) ∧ ((radical n : ℕ) : ℝ) ≤ (N : ℝ) ^ lam := by
  simp only [boundedRadicalIcc, Finset.mem_filter, Finset.mem_Icc]

/-- For $N = 0$, `Nat.boundedRadicalIcc lam 0` is empty. -/
@[simp]
theorem boundedRadicalIcc_zero (lam : ℝ) : boundedRadicalIcc lam 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_boundedRadicalIcc] at hn
  omega

/-! ### Equivalent Formulations of `TauCeti.AbcConjecture` -/

/-- `TauCeti.AbcConjecture` is equivalent to asserting that for every $\varepsilon > 0$ there is
a constant $K > 0$ such that $K c^{1-\varepsilon} < \mathrm{rad}(abc)$ for all coprime positive
triples $a + b = c$. -/
theorem abcConjecture_iff_lt_radical_rpow :
    TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
          K * (c : ℝ) ^ (1 - ε) < ((radical (a * b * c) : ℕ) : ℝ) := by
  rw [TauCeti.abcConjecture_iff_nat]
  constructor
  · intro H ε hε
    by_cases hε1 : 1 ≤ ε
    · refine ⟨1 / 2, by norm_num, fun a b c ha hb _ habc ↦ ?_⟩
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
      have hc_le : (c : ℝ) ^ (1 - ε) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
      have hr1 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.radical_pos _)
      linarith
    · have hlt1 : ε < 1 := lt_of_not_ge hε1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hlt1
      let η : ℝ := ε / (1 - ε)
      have hη : 0 < η := _root_.div_pos hε h1ε
      obtain ⟨C, hC⟩ := H η hη
      have hC_pos : 0 < C := by
        have h1 := hC 1 1 2 Nat.zero_lt_one Nat.zero_lt_one (by decide) rfl
        have hr_pos : 0 < ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + η) :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.radical_pos _)) _
        by_contra! hle
        have hnonpos : C * ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + η) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle hr_pos.le
        norm_num at h1
        linarith
      refine ⟨(1 / 2) * C ^ (-(1 - ε)), by positivity, fun a b c ha hb hab habc ↦ ?_⟩
      have hbound := hC a b c ha hb hab habc
      have h1η : 1 + η = (1 - ε)⁻¹ := by
        dsimp [η]
        field_simp [h1ε.ne']
        ring
      rw [h1η] at hbound
      set r : ℝ := ((radical (a * b * c) : ℕ) : ℝ)
      have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.radical_pos _)
      have hc_nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      have hcr : (c : ℝ) ^ (1 - ε) ≤ (C * r ^ (1 - ε)⁻¹) ^ (1 - ε) :=
        Real.rpow_le_rpow hc_nonneg hbound h1ε.le
      rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hr_pos.le _),
        Real.rpow_inv_rpow hr_pos.le h1ε.ne'] at hcr
      have hinv : C ^ (-(1 - ε)) * (C ^ (1 - ε) * r) = r := by
        rw [← mul_assoc, Real.rpow_neg hC_pos.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hC_pos _).ne', one_mul]
      calc
        (1 / 2 * C ^ (-(1 - ε))) * (c : ℝ) ^ (1 - ε)
          ≤ (1 / 2 * C ^ (-(1 - ε))) * (C ^ (1 - ε) * r) :=
            mul_le_mul_of_nonneg_left hcr (by positivity)
        _ = (1 / 2) * r := by rw [mul_assoc, hinv]
        _ < r := by linarith
  · intro H η hη
    let ε : ℝ := η / (1 + η)
    have h1η : 0 < 1 + η := by linarith
    have hε : 0 < ε := _root_.div_pos hη h1η
    have h1ε : 1 - ε = (1 + η)⁻¹ := by
      dsimp [ε]
      field_simp [h1η.ne']
      ring
    obtain ⟨K, hK_pos, hK⟩ := H ε hε
    refine ⟨K ^ (-(1 + η)), fun a b c ha hb hab habc ↦ ?_⟩
    have hlt := hK a b c ha hb hab habc
    rw [h1ε] at hlt
    have h1 : (c : ℝ) ^ (1 + η)⁻¹ < K⁻¹ * ((radical (a * b * c) : ℕ) : ℝ) := by
      calc
        (c : ℝ) ^ (1 + η)⁻¹ = K⁻¹ * (K * (c : ℝ) ^ (1 + η)⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
        _ < K⁻¹ * ((radical (a * b * c) : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_left hlt (inv_pos.mpr hK_pos)
    have hr_nonneg : 0 ≤ ((radical (a * b * c) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg c) _) h1.le h1η.le
    rw [Real.rpow_inv_rpow (Nat.cast_nonneg c) h1η.ne',
      Real.mul_rpow (inv_pos.mpr hK_pos).le hr_nonneg,
      ← Real.rpow_neg_one K, ← Real.rpow_mul hK_pos.le, neg_one_mul] at hpow
    exact hpow

/-- `TauCeti.AbcConjecture` is equivalent to finiteness of the exceptional set
$\{(a, b, c) \in \mathbb{N}_+^3 : \gcd(a, b) = 1,\ a + b = c,\
\mathrm{rad}(abc) < c^{1-\varepsilon}\}$ for every $\varepsilon > 0$. -/
theorem abcConjecture_iff_finite_abcExceptional :
    TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
          ((radical (a * b * c) : ℕ) : ℝ) < (c : ℝ) ^ (1 - ε)}.Finite := by
  have hpair {a b c : ℕ} (hb : 0 < b) (habc : a + b = c) :
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ a.Coprime b := by
    subst habc
    simp only [Set.pairwise_insert_of_symm, Set.pairwise_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, true_and,
      Nat.coprime_self_add_right, Nat.coprime_add_self_right]
    grind [Nat.coprime_comm]
  rw [TauCeti.abcConjecture_iff_forall_finite]
  constructor
  · intro H ε hε
    by_cases hε1 : 1 ≤ ε
    · have hempty :
          {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
            ((radical (a * b * c) : ℕ) : ℝ) < (c : ℝ) ^ (1 - ε)} = ∅ := by
        ext ⟨a, b, c⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro ha hb _ habc hlt
        have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
        have hc_le : (c : ℝ) ^ (1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
        have hr1 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.radical_pos _)
        linarith
      rw [hempty]
      exact Set.finite_empty
    · have hlt1 : ε < 1 := lt_of_not_ge hε1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hlt1
      let η : ℝ := ε / (1 - ε)
      have hη : 0 < η := _root_.div_pos hε h1ε
      refine (H η hη).subset ?_
      rintro ⟨a, b, c⟩ ⟨ha, hb, hcop, habc, hlt⟩
      have hc : 0 < c := by omega
      refine ⟨ha, hb, hc, (hpair hb habc).mpr hcop, habc, ?_⟩
      have h1η : 1 + η = (1 - ε)⁻¹ := by
        dsimp [η]
        field_simp [h1ε.ne']
        ring
      rw [h1η]
      have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt (inv_pos.mpr h1ε)
      rwa [Real.rpow_rpow_inv (Nat.cast_nonneg c) h1ε.ne'] at hpow
  · intro H η hη
    let ε : ℝ := η / (1 + η)
    have h1η : 0 < 1 + η := by linarith
    have hε : 0 < ε := _root_.div_pos hη h1η
    have h1ε : 1 - ε = (1 + η)⁻¹ := by
      dsimp [ε]
      field_simp [h1η.ne']
      ring
    refine (H ε hε).subset ?_
    rintro ⟨a, b, c⟩ ⟨ha, hb, _, hp, habc, hlt⟩
    refine ⟨ha, hb, (hpair hb habc).mp hp, habc, ?_⟩
    rw [h1ε]
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt (inv_pos.mpr h1η)
    rwa [Real.rpow_rpow_inv (Nat.cast_nonneg _) h1η.ne'] at hpow

/-- `TauCeti.AbcConjecture` is equivalent to the uniform bound
$|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(1)$ for every $\varepsilon > 0$. -/
theorem abcConjecture_iff_bdd_card_abcExceptionalSet :
    TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ((abcExceptionalSet ε N).card : ℝ) ≤ C := by
  rw [abcConjecture_iff_finite_abcExceptional]
  refine forall₂_congr fun ε _ ↦ ?_
  let S : Set (ℕ × ℕ × ℕ) :=
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) < (c : ℝ) ^ (1 - ε)}
  have hsub_S : ∀ N : ℕ, (abcExceptionalSet ε N : Set (ℕ × ℕ × ℕ)) ⊆ S := by
    intro N ⟨a, b, c⟩ ht
    rw [Finset.mem_coe, mem_abcExceptionalSet] at ht
    exact ⟨ht.1.1, ht.2.1.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
  constructor
  · intro hfin
    refine ⟨(hfin.toFinset.card : ℝ) + 1, by positivity, fun N ↦ ?_⟩
    have hsub : abcExceptionalSet ε N ⊆ hfin.toFinset := by
      intro t ht
      rw [Set.Finite.mem_toFinset]
      exact hsub_S N ht
    have hle : (abcExceptionalSet ε N).card ≤ hfin.toFinset.card :=
      Finset.card_le_card hsub
    exact_mod_cast hle.trans (Nat.le_succ _)
  · rintro ⟨C, _, hC⟩
    by_contra hinf
    have hinf' : S.Infinite := hinf
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (⌊C⌋₊ + 1)
    let N : ℕ := F.sup (fun t ↦ t.2.2)
    have hFsub : F ⊆ abcExceptionalSet ε N := by
      intro ⟨a, b, c⟩ ht
      have hmem : (a, b, c) ∈ S := hFS ht
      rcases hmem with ⟨ha, hb, hcop, habc, hlt⟩
      have hcN : c ≤ N := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ ↦ t.2.2) ht
      rw [mem_abcExceptionalSet]
      dsimp only
      exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, ⟨by omega, hcN⟩, hcop, habc, hlt⟩
    have hle : (F.card : ℝ) ≤ C := (Nat.cast_le.mpr (Finset.card_le_card hFsub)).trans (hC N)
    rw [hFcard] at hle
    have hlt : C < ((⌊C⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one C
    linarith

/-! ### Non-Vacuity Witness and Sharpness Counterexample -/

/-- Concrete intended-domain non-vacuity witness: $(1, 8, 9) \in \mathcal{E}_{1/10}(9)$. -/
theorem one_eight_nine_mem_abcExceptionalSet :
    (1, 8, 9) ∈ abcExceptionalSet (1 / 10 : ℝ) 9 := by
  rw [mem_abcExceptionalSet]
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    by decide, rfl, ?_⟩
  have hpf : (1 * 8 * 9 : ℕ).primeFactors = {2, 3} := by
    rw [one_mul, show (8 : ℕ) = 2 ^ 3 by decide, show (9 : ℕ) = 3 ^ 2 by decide,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    rfl
  have hrad : radical (1 * 8 * 9) = 6 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf, Finset.prod_pair (by decide)]
    norm_num
  dsimp only
  rw [hrad]
  have hpow : (6 : ℝ) ^ (10 : ℕ) < ((9 : ℝ) ^ (1 - (1 / 10 : ℝ))) ^ (10 : ℕ) := by
    rw [show (1 : ℝ) - (1 / 10 : ℝ) = 9 / 10 by norm_num,
      ← Real.rpow_natCast ((9 : ℝ) ^ (9 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
    have hexp : (9 / 10 : ℝ) * (10 : ℕ) = (9 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow

/-- Dropping the hypothesis $\varepsilon > 0$ falsifies any $O(N^{33/50})$ (or $O(N^{2/3})$) bound
on `Nat.abcExceptionalSet ε N`: at $\varepsilon = -1$, every triple $(1, k, k + 1)$ for
$1 \le k \le N - 1$ belongs to $\mathcal{E}_{-1}(N)$, giving $|\mathcal{E}_{-1}(N)| \ge N - 1$. -/
theorem not_forall_abcExceptionalSet_bound_without_eps_pos :
    ¬ ∀ ε : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((abcExceptionalSet ε N).card : ℝ) ≤ C * (N : ℝ) ^ (33 / 50 : ℝ) := by
  intro hall
  obtain ⟨C, hC_pos, hC⟩ := hall (-1)
  have hcard_ge : ∀ N : ℕ, N - 1 ≤ (abcExceptionalSet (-1) N).card := by
    intro N
    let f : ℕ → ℕ × ℕ × ℕ := fun k ↦ (1, k, k + 1)
    have hsub : (Finset.Icc 1 (N - 1)).image f ⊆ abcExceptionalSet (-1) N := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      rw [mem_abcExceptionalSet]
      dsimp only [f]
      refine ⟨⟨by omega, by omega⟩, ⟨hk.1, by omega⟩, ⟨by omega, by omega⟩,
        Nat.coprime_one_left k, add_comm 1 k, ?_⟩
      have hrad_le : radical (1 * k * (k + 1)) ≤ k * (k + 1) := by
        have hpos : 0 < 1 * k * (k + 1) := mul_pos (mul_pos zero_lt_one hk.1) (Nat.succ_pos k)
        simpa only [one_mul] using Nat.radical_le_self_iff.mpr hpos.ne'
      have hlt_nat : k * (k + 1) < (k + 1) * (k + 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.succ_pos k)
      have hlt_real :
          ((radical (1 * k * (k + 1)) : ℕ) : ℝ) < (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
        have hnat : radical (1 * k * (k + 1)) < (k + 1) ^ 2 := by
          rw [sq]
          exact hrad_le.trans_lt hlt_nat
        exact_mod_cast hnat
      simpa only [show (1 : ℝ) - (-1) = (2 : ℕ) by norm_num, Real.rpow_natCast] using hlt_real
    have hinj : Function.Injective f := by
      intro k₁ k₂ h
      exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
    calc
      N - 1 = (Finset.Icc 1 (N - 1)).card := by simp [Nat.card_Icc]
      _ = ((Finset.Icc 1 (N - 1)).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (abcExceptionalSet (-1) N).card := Finset.card_le_card hsub
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * C + 2)
  let N : ℕ := K ^ 3 + 1
  have h1 : (K ^ 3 : ℝ) ≤ ((abcExceptionalSet (-1) N).card : ℝ) := by
    have : K ^ 3 ≤ N - 1 := by dsimp [N]; omega
    exact_mod_cast this.trans (hcard_ge N)
  have h2 : ((abcExceptionalSet (-1) N).card : ℝ) ≤ C * (N : ℝ) ^ (33 / 50 : ℝ) := hC N
  have hN_le : (N : ℝ) ≤ (K + 1 : ℝ) ^ 3 := by
    dsimp [N]
    push_cast
    nlinarith [sq_nonneg (K : ℝ)]
  have hpow1 : (N : ℝ) ^ (33 / 50 : ℝ) ≤ ((K + 1 : ℝ) ^ 3) ^ (33 / 50 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num)
  have hpow2 : ((K + 1 : ℝ) ^ 3) ^ (33 / 50 : ℝ) ≤ (K + 1 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (K + 1 : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
    calc
      (K + 1 : ℝ) ^ ((3 : ℕ) * (33 / 50 : ℝ)) ≤ (K + 1 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
      _ = (K + 1 : ℝ) ^ 2 := Real.rpow_natCast _ 2
  have hbound : (K : ℝ) ^ 3 ≤ C * (K + 1 : ℝ) ^ 2 :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hC_pos.le))
  have hK_gt_2 : (2 : ℝ) < K := by linarith
  have hK1_le : (K + 1 : ℝ) ≤ 2 * (K : ℝ) := by linarith
  have h1' : (K : ℝ) ^ 3 ≤ C * (2 * (K : ℝ)) ^ 2 :=
    hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK1_le 2) hC_pos.le)
  have hK2_pos : 0 < (K : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  have hK_le : (K : ℝ) ≤ 4 * C := by
    have : (K : ℝ) * (K : ℝ) ^ 2 ≤ (4 * C) * (K : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hK2_pos
  linarith

/-! ### Browning--Lichtman--Teräväinen Power-Saving Hypothesis -/

/-- Explicit `Prop` hypothesis formulating the Browning--Lichtman--Teräväinen power-saving upper
bound on exceptional $abc$ triples: for every $\varepsilon > 0$, there exists $C_\varepsilon > 0$
such that $|\mathcal{E}_\varepsilon(N)| \le C_\varepsilon N^{33/50}$ for all $N \in \mathbb{N}$.

Reference:
- T. Browning, J. D. Lichtman, and J. Teräväinen, *The exceptional set in the $abc$ conjecture*,
  preprint (October 2024), Theorem 1.2. -/
def BrowningLichtmanTeravainenHypothesis : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ((abcExceptionalSet ε N).card : ℝ) ≤ C * (N : ℝ) ^ (33 / 50 : ℝ)

/-- Definitional equality for `Nat.BrowningLichtmanTeravainenHypothesis`. -/
theorem browningLichtmanTeravainenHypothesis_def :
    BrowningLichtmanTeravainenHypothesis =
      (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ((abcExceptionalSet ε N).card : ℝ) ≤ C * (N : ℝ) ^ (33 / 50 : ℝ)) := by
  rfl

/-- Unfolding characterization for `Nat.BrowningLichtmanTeravainenHypothesis`. -/
@[simp]
theorem browningLichtmanTeravainenHypothesis_iff :
    BrowningLichtmanTeravainenHypothesis ↔
      ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ((abcExceptionalSet ε N).card : ℝ) ≤ C * (N : ℝ) ^ (33 / 50 : ℝ) := by
  rfl

private lemma isLittleO_rpow_natCast {a b : ℝ} (hab : a < b) :
    (fun N : ℕ ↦ (N : ℝ) ^ a) =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ b := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN h0
    have hpos : 0 < (N : ℝ) ^ b := Real.rpow_pos_of_pos (by exact_mod_cast hN) b
    exact absurd h0 hpos.ne'
  · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp only [Function.comp_apply]
    rw [neg_sub, ← Real.rpow_sub hNpos]

/-- Conditional Big-$O$ form of the Browning--Lichtman--Teräväinen power-saving bound: assuming
`Nat.BrowningLichtmanTeravainenHypothesis`,
$|\mathcal{E}_\varepsilon(N)| = O_\varepsilon(N^{33/50})$ for every $\varepsilon > 0$. -/
theorem card_abcExceptionalSet_isBigO_of_blt
    (h : BrowningLichtmanTeravainenHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ ((abcExceptionalSet ε N).card : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (33 / 50 : ℝ) := by
  obtain ⟨C, _, hC⟩ := browningLichtmanTeravainenHypothesis_iff.mp h hε
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun N ↦ ?_⟩
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hC N

/-- Conditional strict power-saving improvement over de Bruijn's $N^{2/3}$ bound: assuming
`Nat.BrowningLichtmanTeravainenHypothesis`, $|\mathcal{E}_\varepsilon(N)| = o_\varepsilon(N^{2/3})$
for every $\varepsilon > 0$. -/
theorem card_abcExceptionalSet_isLittleO_two_thirds_of_blt
    (h : BrowningLichtmanTeravainenHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ ((abcExceptionalSet ε N).card : ℝ)) =o[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (2 / 3 : ℝ) :=
  (card_abcExceptionalSet_isBigO_of_blt h hε).trans_isLittleO
    (isLittleO_rpow_natCast (by norm_num : (33 / 50 : ℝ) < 2 / 3))

/-- Conditional almost-all density corollary: assuming `Nat.BrowningLichtmanTeravainenHypothesis`,
$|\mathcal{E}_\varepsilon(N)| = o_\varepsilon(N^2)$ for every $\varepsilon > 0$. -/
theorem card_abcExceptionalSet_isLittleO_sq_of_blt
    (h : BrowningLichtmanTeravainenHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ ((abcExceptionalSet ε N).card : ℝ)) =o[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (2 : ℝ) :=
  (card_abcExceptionalSet_isBigO_of_blt h hε).trans_isLittleO
    (isLittleO_rpow_natCast (by norm_num : (33 / 50 : ℝ) < 2))

end Nat
