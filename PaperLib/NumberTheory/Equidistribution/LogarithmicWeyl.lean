module

public import PaperLib.NumberTheory.Equidistribution.LogarithmicDensity
public import PaperLib.Probability.Distributions.Benford.Basic

/-!
# Logarithmic Weyl Criterion and Logarithmic Benford Sequences

This module develops logarithmic equidistribution modulo one with its harmonic and functional Weyl
criteria, the logarithmic Benford law together with Diaconis's equivalence, and the base-$g$
leading-digits bridge, all proved under standard Lean axioms:

- Logarithmic equidistribution modulo one `Real.IsLogEquidistributedModOne`, equivalence of
  half-open, closed, and open interval formulations, invariance under modifications on sets of
  logarithmic density zero, and Weyl's criterion in positive-integer, nonzero-integer,
  continuous-observable on `UnitAddCircle`, and continuous $1$-periodic forms.
- Logarithmic Benford sequences `Real.IsLogBenfordSeq`, Diaconis's equivalence
  `Real.isLogBenfordSeq_iff_isLogEquidistributedModOne_logb`, and the base-$g$ leading-digit
  characterization `Nat.leadingDigits_eq_iff_mantissa_mem`.

## Main declarations

- `Real.IsLogEquidistributedModOne`, `Real.isLogEquidistributedModOne_iff_Icc`,
  `Real.isLogEquidistributedModOne_iff_Ioo`, `Real.isLogEquidistributedModOne_iff_Ioc`:
  logarithmic equidistribution modulo one and interval-endpoint equivalences.
- `Real.isLogEquidistributedModOne_congr_zero_logDensity`: invariance of logarithmic
  equidistribution modulo one under modifications on sets of logarithmic density zero.
- `Real.isLogEquidistributedModOne_iff_tendsto_stdExp`,
  `Real.isLogEquidistributedModOne_iff_tendsto_stdExp_int`,
  `Real.isLogEquidistributedModOne_iff_forall_continuousMap`,
  `Real.isLogEquidistributedModOne_iff_forall_periodic`: Weyl's criterion for logarithmic
  equidistribution modulo one.
- `Real.IsLogBenfordSeq`, `Real.isLogBenfordSeq_iff_isLogEquidistributedModOne_logb`:
  logarithmic Benford sequences and Diaconis's equivalence with logarithmic equidistribution of
  $\log_g a_n$ modulo one.
- `Nat.leadingDigits_eq_iff_mantissa_mem`: equivalence between matching leading base-$g$ digits
  and base-$g$ mantissa membership.

## References

* Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson, *On the digits
  of the sum of proper divisors*, arXiv:2607.18981 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Logarithmic equidistribution modulo one and interval equivalences -/

namespace Real

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is logarithmically equidistributed modulo $1$ if
for every $0 \le a < b \le 1$, the set $\{n \in \mathbb{N} : a \le \{s_n\} < b\}$ has logarithmic
density $b - a$. -/
def IsLogEquidistributedModOne (s : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Nat.HasLogarithmicDensity {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b} (b - a)

/-- Definitional equality for `Real.IsLogEquidistributedModOne`. -/
theorem isLogEquidistributedModOne_def (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s =
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Nat.HasLogarithmicDensity {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b}
          (b - a)) := by
  rfl

/-- Equivalence unfolding `Real.IsLogEquidistributedModOne`. -/
@[simp, grind =]
theorem isLogEquidistributedModOne_iff (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Nat.HasLogarithmicDensity {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b} (b - a) :=
  Iff.rfl

private lemma hasLogarithmicDensity_zero_of_forall_pos {A : Set ℕ}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ B : Set ℕ, ∃ d : ℝ, A ⊆ B ∧ d ≤ ε ∧ Nat.HasLogarithmicDensity B d) :
    Nat.HasLogarithmicDensity A 0 := by
  rw [Nat.hasLogarithmicDensity_iff, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨B, d, hAB, hd, hB⟩ := h (ε / 2) (half_pos hε)
  rw [Nat.hasLogarithmicDensity_iff] at hB
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hB (ε / 2) (half_pos hε)
  refine ⟨max X₀ 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  have hB' := hX₀ x (le_of_max_le_left hx); rw [Real.dist_eq, abs_lt] at hB'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.logPartialDensity_nonneg A hx1)]
  linarith [Nat.logPartialDensity_mono hAB hx1]

private lemma hasLogarithmicDensity_fract_eq_zero_of_outside (s : ℕ → ℝ) {c : ℝ}
    (hc : c < 0 ∨ 1 ≤ c) : Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0 := by
  have hemp : {n : ℕ | Int.fract (s n) = c} = ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦ by
    rw [Set.mem_ofPred_eq] at hn
    rcases hc with hc0 | hc1
    · linarith [Int.fract_nonneg (s n)]
    · linarith [Int.fract_lt_one (s n)]
  rw [hemp]; exact Nat.hasLogarithmicDensity_empty

private lemma hasLogarithmicDensity_fract_eq_zero_of_mem {s : ℕ → ℝ}
    (h : ∀ c : ℝ, 0 ≤ c → c < 1 → Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0)
    (c : ℝ) : Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0 := by
  by_cases hc0 : c < 0
  · exact hasLogarithmicDensity_fract_eq_zero_of_outside s (Or.inl hc0)
  by_cases hc1 : 1 ≤ c
  · exact hasLogarithmicDensity_fract_eq_zero_of_outside s (Or.inr hc1)
  push Not at hc0 hc1; exact h c hc0 hc1

/-- For a sequence logarithmically equidistributed modulo $1$, every fiber
$\{n \in \mathbb{N} : \{s_n\} = c\}$ has logarithmic density $0$. -/
theorem IsLogEquidistributedModOne.hasLogarithmicDensity_fract_eq_zero {s : ℕ → ℝ}
    (hs : IsLogEquidistributedModOne s) (c : ℝ) :
    Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0 := by
  refine hasLogarithmicDensity_fract_eq_zero_of_mem (fun c hc0 hc1 ↦ ?_) c
  refine hasLogarithmicDensity_zero_of_forall_pos fun ε hε ↦ ?_
  let b : ℝ := min 1 (c + ε)
  refine ⟨{n : ℕ | c ≤ Int.fract (s n) ∧ Int.fract (s n) < b}, b - c, ?_,
    by linarith [min_le_right (1 : ℝ) (c + ε)],
    hs c b hc0 (lt_min hc1 (by linarith)) (min_le_left _ _)⟩
  intro n hn; rw [Set.mem_ofPred_eq] at hn ⊢
  exact ⟨hn.ge, hn.trans_lt (lt_min hc1 (by linarith))⟩

private lemma hasLogarithmicDensity_iff_of_fract_sing {s : ℕ → ℝ}
    {P Q : ℝ → Prop} {a b d : ℝ} (hab : a < b)
    (hsing : ∀ c : ℝ, Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0)
    (hdiff : ∀ x : ℝ, (P x ∧ ¬ Q x) ∨ (Q x ∧ ¬ P x) → x = a ∨ x = b) :
    Nat.HasLogarithmicDensity {n : ℕ | P (Int.fract (s n))} d ↔
      Nat.HasLogarithmicDensity {n : ℕ | Q (Int.fract (s n))} d := by
  have hsub : symmDiff {n : ℕ | P (Int.fract (s n))} {n : ℕ | Q (Int.fract (s n))} ⊆
      {n : ℕ | Int.fract (s n) = a} ∪ {n : ℕ | Int.fract (s n) = b} := by
    intro n hn; rw [Set.mem_symmDiff] at hn
    rcases hdiff (Int.fract (s n)) hn with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hdisj : Disjoint {n : ℕ | Int.fract (s n) = a} {n : ℕ | Int.fract (s n) = b} :=
    Set.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Set.mem_ofPred_eq] at h1 h2; exact hab.ne (h1.symm.trans h2)
  have hunion : Nat.HasLogarithmicDensity
      ({n : ℕ | Int.fract (s n) = a} ∪ {n : ℕ | Int.fract (s n) = b}) 0 := by
    simpa only [add_zero] using (hsing a).union_disjoint (hsing b) hdisj
  exact (Nat.hasLogarithmicDensity_zero_of_subset hsub hunion).congr_of_symmDiff_zero

/-- Equivalence between half-open $[a, b)$ and closed $[a, b]$ interval formulations of
logarithmic equidistribution modulo $1$. -/
theorem isLogEquidistributedModOne_iff_Icc (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Nat.HasLogarithmicDensity {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b} (b - a) := by
  have hdiff (a b x : ℝ) :
      ((a ≤ x ∧ x < b) ∧ ¬ (a ≤ x ∧ x ≤ b)) ∨ ((a ≤ x ∧ x ≤ b) ∧ ¬ (a ≤ x ∧ x < b)) →
      x = a ∨ x = b := by
    rintro (⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩)
    · exact False.elim (hnot ⟨h1, h2.le⟩)
    · exact Or.inr (le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩))
  refine ⟨fun hs a b ha hab hb ↦
    (hasLogarithmicDensity_iff_of_fract_sing hab hs.hasLogarithmicDensity_fract_eq_zero
      (hdiff a b)).mp (hs a b ha hab hb), fun hIcc a b ha hab hb ↦ ?_⟩
  have hsing : ∀ c : ℝ, Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0 :=
    hasLogarithmicDensity_fract_eq_zero_of_mem fun c hc0 hc1 ↦
      hasLogarithmicDensity_zero_of_forall_pos fun ε hε ↦ by
        let d : ℝ := min 1 (c + ε)
        refine ⟨{n : ℕ | c ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ d}, d - c, ?_,
          by linarith [min_le_right (1 : ℝ) (c + ε)],
          hIcc c d hc0 (lt_min hc1 (by linarith)) (min_le_left _ _)⟩
        intro n hn; rw [Set.mem_ofPred_eq] at hn ⊢
        exact ⟨hn.ge, hn.le.trans (lt_min hc1 (by linarith)).le⟩
  exact (hasLogarithmicDensity_iff_of_fract_sing hab hsing (hdiff a b)).mpr (hIcc a b ha hab hb)

/-- Equivalence between half-open $[a, b)$ and open $(a, b)$ interval formulations of logarithmic
equidistribution modulo $1$. -/
theorem isLogEquidistributedModOne_iff_Ioo (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Nat.HasLogarithmicDensity {n : ℕ | a < Int.fract (s n) ∧ Int.fract (s n) < b} (b - a) := by
  have hdiff (a b x : ℝ) :
      ((a ≤ x ∧ x < b) ∧ ¬ (a < x ∧ x < b)) ∨ ((a < x ∧ x < b) ∧ ¬ (a ≤ x ∧ x < b)) →
      x = a ∨ x = b := by
    rintro (⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩)
    · exact Or.inl (le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, h2⟩) h1)
    · exact False.elim (hnot ⟨h1.le, h2⟩)
  refine ⟨fun hs a b ha hab hb ↦
    (hasLogarithmicDensity_iff_of_fract_sing hab hs.hasLogarithmicDensity_fract_eq_zero
      (hdiff a b)).mp (hs a b ha hab hb), fun hIoo a b ha hab hb ↦ ?_⟩
  have hsing : ∀ c : ℝ, Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0 :=
    hasLogarithmicDensity_fract_eq_zero_of_mem fun c hc0 hc1 ↦ by
      rcases hc0.eq_or_lt with rfl | hc_pos
      · have hcompl : {n : ℕ | Int.fract (s n) = 0} =
            {n : ℕ | 0 < Int.fract (s n) ∧ Int.fract (s n) < 1}ᶜ := by
          ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_and, not_lt]
          exact ⟨fun h _ ↦ by linarith, fun h ↦ by
            by_contra hne
            linarith [h (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)),
              Int.fract_lt_one (s n)]⟩
        rw [hcompl]
        simpa only [sub_zero, sub_self] using (hIoo 0 1 le_rfl zero_lt_one le_rfl).compl
      · refine hasLogarithmicDensity_zero_of_forall_pos fun ε hε ↦ ?_
        let u := max 0 (c - ε / 2); let v := min 1 (c + ε / 2)
        have huc : u < c := max_lt hc_pos (by linarith)
        have hcv : c < v := lt_min hc1 (by linarith)
        refine ⟨{n : ℕ | u < Int.fract (s n) ∧ Int.fract (s n) < v}, v - u, ?_,
          by linarith [le_max_right (0 : ℝ) (c - ε / 2), min_le_right (1 : ℝ) (c + ε / 2)],
          hIoo u v (le_max_left _ _) (huc.trans hcv) (min_le_left _ _)⟩
        intro n hn; rw [Set.mem_ofPred_eq] at hn ⊢; exact ⟨huc.trans_eq hn.symm, hn.trans_lt hcv⟩
  exact (hasLogarithmicDensity_iff_of_fract_sing hab hsing (hdiff a b)).mpr (hIoo a b ha hab hb)

/-- Equivalence between half-open $[a, b)$ and half-open $(a, b]$ interval formulations of
logarithmic equidistribution modulo $1$. -/
theorem isLogEquidistributedModOne_iff_Ioc (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Nat.HasLogarithmicDensity {n : ℕ | a < Int.fract (s n) ∧ Int.fract (s n) ≤ b} (b - a) := by
  have hdiff (a b x : ℝ) :
      ((a ≤ x ∧ x < b) ∧ ¬ (a < x ∧ x ≤ b)) ∨ ((a < x ∧ x ≤ b) ∧ ¬ (a ≤ x ∧ x < b)) →
      x = a ∨ x = b := by
    rintro (⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩)
    · exact Or.inl (le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, h2.le⟩) h1)
    · exact Or.inr (le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1.le, hlt⟩))
  refine ⟨fun hs a b ha hab hb ↦
    (hasLogarithmicDensity_iff_of_fract_sing hab hs.hasLogarithmicDensity_fract_eq_zero
      (hdiff a b)).mp (hs a b ha hab hb), fun hIoc a b ha hab hb ↦ ?_⟩
  have hsing : ∀ c : ℝ, Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) = c} 0 :=
    hasLogarithmicDensity_fract_eq_zero_of_mem fun c hc0 hc1 ↦ by
      rcases hc0.eq_or_lt with rfl | hc_pos
      · have hcompl : {n : ℕ | Int.fract (s n) = 0} =
            {n : ℕ | 0 < Int.fract (s n) ∧ Int.fract (s n) ≤ 1}ᶜ := by
          ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_and, not_le]
          exact ⟨fun h _ ↦ by linarith, fun h ↦ by
            by_contra hne
            linarith [h (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)),
              Int.fract_lt_one (s n)]⟩
        rw [hcompl]
        simpa only [sub_zero, sub_self] using (hIoc 0 1 le_rfl zero_lt_one le_rfl).compl
      · refine hasLogarithmicDensity_zero_of_forall_pos fun ε hε ↦ ?_
        let u := max 0 (c - ε); have huc : u < c := max_lt hc_pos (by linarith)
        refine ⟨{n : ℕ | u < Int.fract (s n) ∧ Int.fract (s n) ≤ c}, c - u, ?_,
          by linarith [le_max_right (0 : ℝ) (c - ε)], hIoc u c (le_max_left _ _) huc hc1.le⟩
        intro n hn; rw [Set.mem_ofPred_eq] at hn ⊢; exact ⟨huc.trans_eq hn.symm, hn.le⟩
  exact (hasLogarithmicDensity_iff_of_fract_sing hab hsing (hdiff a b)).mpr (hIoc a b ha hab hb)

/-- Logarithmic equidistribution modulo $1$ is invariant under modifying fractional parts on a set
of indices of logarithmic density $0$. -/
theorem isLogEquidistributedModOne_congr_zero_logDensity {s t : ℕ → ℝ}
    (hd : Nat.HasLogarithmicDensity {n : ℕ | Int.fract (s n) ≠ Int.fract (t n)} 0) :
    IsLogEquidistributedModOne s ↔ IsLogEquidistributedModOne t := by
  have hiff (a b : ℝ) :
      Nat.HasLogarithmicDensity {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b} (b - a) ↔
        Nat.HasLogarithmicDensity {n : ℕ | a ≤ Int.fract (t n) ∧ Int.fract (t n) < b} (b - a) := by
    refine (Nat.hasLogarithmicDensity_zero_of_subset ?_ hd).congr_of_symmDiff_zero
    intro n hn hEq; rw [Set.mem_symmDiff] at hn
    simp only [Set.mem_ofPred_eq] at hn
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hEq ▸ h1)
    · exact h2 (hEq.symm ▸ h1)
  simp only [isLogEquidistributedModOne_iff]
  exact ⟨fun hs a b ha hab hb ↦ (hiff a b).mp (hs a b ha hab hb),
    fun ht a b ha hab hb ↦ (hiff a b).mpr (ht a b ha hab hb)⟩

/-! ### Internal harmonic-weight engine for the logarithmic Weyl criterion -/

private noncomputable abbrev logExpAvg (s : ℕ → ℝ) (l : ℝ) (N : ℕ) : ℂ :=
  (Real.log (N : ℝ) : ℂ)⁻¹ *
    ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (l * s n) / (n : ℂ)

private noncomputable abbrev logCircleAvg (s : ℕ → ℝ) (f : C(UnitAddCircle, ℂ)) (N : ℕ) : ℂ :=
  (Real.log (N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n) / (n : ℂ)

private noncomputable abbrev logRealAvg (s : ℕ → ℝ) (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n) / (n : ℝ)

private lemma harmonicRatio_tendsto_one :
    Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹)
      Filter.atTop (nhds 1) := by
  have h := (Nat.hasLogarithmicDensity_iff_nat Set.univ 1).mp Nat.hasLogarithmicDensity_univ
  simpa only [Nat.logPartialDensity_apply, Nat.floor_natCast, Set.indicator_univ] using h

private lemma eventually_harmonicRatio_le_two :
    ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 2 := by
  filter_upwards [harmonicRatio_tendsto_one.eventually (Iio_mem_nhds one_lt_two)] with N hN
  exact hN.le

private noncomputable def logSublevel (s : ℕ → ℝ) (N K j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) < (j : ℝ) / (K : ℝ)

private lemma logSublevel_zero (s : ℕ → ℝ) (N K : ℕ) : logSublevel s N K 0 = ∅ := by
  simp only [logSublevel, Nat.cast_zero, zero_div, Finset.filter_eq_empty_iff]
  exact fun n _ ↦ not_lt.mpr (Int.fract_nonneg (s n))

private lemma logSublevel_self {K : ℕ} (hK : 1 ≤ K) (s : ℕ → ℝ) (N : ℕ) :
    logSublevel s N K K = Finset.Icc 1 N := by
  simp only [logSublevel, div_self (Nat.cast_ne_zero.mpr (by omega) : (K : ℝ) ≠ 0)]
  exact Finset.filter_eq_self.mpr fun n _ ↦ Int.fract_lt_one (s n)

private lemma logSublevel_mono (s : ℕ → ℝ) (N K j : ℕ) :
    logSublevel s N K j ⊆ logSublevel s N K (j + 1) := fun n hn ↦ by
  rw [logSublevel, Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.trans_le (by gcongr; exact Nat.le_succ j)⟩

private noncomputable def logSlice (s : ℕ → ℝ) (N K j : ℕ) : Finset ℕ :=
  logSublevel s N K (j + 1) \ logSublevel s N K j

private lemma sum_logSlice_eq_sum_Icc {E : Type*} [AddCommGroup E] {K : ℕ} (hK : 1 ≤ K)
    (s : ℕ → ℝ) (N : ℕ) (g : ℕ → E) :
    ∑ j ∈ Finset.range K, ∑ n ∈ logSlice s N K j, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  dsimp only [logSlice]
  simp_rw [fun j ↦ Finset.sum_sdiff_eq_sub (f := g) (logSublevel_mono s N K j)]
  rw [Finset.sum_range_sub (fun j ↦ ∑ n ∈ logSublevel s N K j, g n) K,
    logSublevel_self hK, logSublevel_zero, Finset.sum_empty, sub_zero]

private lemma norm_stdExp_sub_le_of_mem_logSlice {K : ℕ} {s : ℕ → ℝ} {N l j n : ℕ}
    (hn : n ∈ logSlice s N K j) :
    ‖CircleMethod.stdExp ((l : ℝ) * s n) -
        CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ)))‖ ≤
      2 * Real.pi * (l : ℝ) / (K : ℝ) := by
  rw [logSlice, Finset.mem_sdiff, logSublevel, logSublevel, Finset.mem_filter,
    Finset.mem_filter] at hn
  rcases hn with ⟨⟨hnIcc, hlt⟩, hnot⟩
  have hge : (j : ℝ) / (K : ℝ) ≤ Int.fract (s n) := not_lt.mp fun h ↦ hnot ⟨hnIcc, h⟩
  have habs : |Int.fract (s n) - (j : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]; push_cast at hlt; rw [add_div] at hlt; linarith
  rw [CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_fract (s n),
    ← CircleMethod.stdExp_nat_mul, CircleMethod.norm_stdExp_sub_stdExp_eq_norm_sub_one,
    show (l : ℝ) * Int.fract (s n) - (l : ℝ) * ((j : ℝ) / (K : ℝ)) =
      (l : ℝ) * (Int.fract (s n) - (j : ℝ) / (K : ℝ)) by ring]
  calc ‖CircleMethod.stdExp ((l : ℝ) * (Int.fract (s n) - (j : ℝ) / (K : ℝ))) - 1‖
      ≤ 2 * Real.pi * |(l : ℝ) * (Int.fract (s n) - (j : ℝ) / (K : ℝ))| :=
        CircleMethod.norm_stdExp_sub_one_le _
    _ = 2 * Real.pi * (l : ℝ) * |Int.fract (s n) - (j : ℝ) / (K : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l), ← mul_assoc]
    _ ≤ 2 * Real.pi * (l : ℝ) * (1 / (K : ℝ)) := by gcongr
    _ = 2 * Real.pi * (l : ℝ) / (K : ℝ) := by ring

private lemma sum_stdExp_grid_eq_zero {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.range (2 * l * M),
      CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / ((2 * l * M : ℕ) : ℝ))) = 0 := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : ℕ) : CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / ((2 * l * M : ℕ) : ℝ))) =
      (CircleMethod.stdExp (1 / (2 * (M : ℝ)))) ^ j := by
    rw [← CircleMethod.stdExp_nat_mul]; congr 1; push_cast; field_simp
  simp_rw [hterm]
  have hpowM : (CircleMethod.stdExp (1 / (2 * (M : ℝ)))) ^ M = -1 := by
    rw [← CircleMethod.stdExp_nat_mul,
      show (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 / 2 by field_simp, CircleMethod.stdExp_half]
  have hne : CircleMethod.stdExp (1 / (2 * (M : ℝ))) - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, one_pow] at hpowM; norm_num at hpowM
  apply mul_right_cancel₀ hne
  rw [geom_sum_mul, zero_mul, show 2 * l * M = M * (2 * l) by ring, pow_mul, hpowM, pow_mul]
  norm_num

private lemma logSublevel_weight_eq (s : ℕ → ℝ) (N K j : ℕ) :
    (Real.log (N : ℝ))⁻¹ * ∑ n ∈ logSublevel s N K j, (n : ℝ)⁻¹ =
      Nat.logPartialDensity {n : ℕ | 0 ≤ Int.fract (s n) ∧ Int.fract (s n) < (j : ℝ) / (K : ℝ)}
        (N : ℝ) := by
  classical
  rw [Nat.logPartialDensity_eq_filter, Nat.floor_natCast]
  congr 2; ext n
  simp only [logSublevel, Finset.mem_filter, Set.mem_ofPred_eq, Int.fract_nonneg, true_and]

private lemma norm_logExpAvg_le_of_grid {K : ℕ} (hK : 1 ≤ K) (s : ℕ → ℝ) (l : ℕ) {N : ℕ}
    (hN : 2 ≤ N)
    (hsum : ∑ j ∈ Finset.range K, CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ))) = 0) :
    ‖logExpAvg s (l : ℝ) N‖ ≤
      (2 * Real.pi * (l : ℝ) / (K : ℝ)) *
          ((Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) +
        2 * ∑ j ∈ Finset.range K,
          |Nat.logPartialDensity
              {n : ℕ | 0 ≤ Int.fract (s n) ∧ Int.fract (s n) < ((j + 1 : ℕ) : ℝ) / (K : ℝ)}
              (N : ℝ) -
            (((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0)| := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  dsimp only [logExpAvg]; rw [← sum_logSlice_eq_sum_Icc hK s N, Finset.mul_sum]
  set E := ∑ j ∈ Finset.range K, (Real.log (N : ℝ) : ℂ)⁻¹ *
    ∑ n ∈ logSlice s N K j,
      (CircleMethod.stdExp ((l : ℝ) * s n) -
        CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ)))) / (n : ℂ)
  set w : ℕ → ℝ := fun j ↦ (Real.log (N : ℝ))⁻¹ * ∑ n ∈ logSlice s N K j, (n : ℝ)⁻¹
  set D := ∑ j ∈ Finset.range K,
    ((w j - 1 / (K : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ)))
  have hdecomp : (∑ j ∈ Finset.range K, (Real.log (N : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ logSlice s N K j, CircleMethod.stdExp ((l : ℝ) * s n) / (n : ℂ)) = E + D := by
    have hgrid : ∑ j ∈ Finset.range K,
        (((1 / (K : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ)))) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    dsimp only [E, D]; simp_rw [Complex.ofReal_sub, sub_mul]
    rw [Finset.sum_sub_distrib, hgrid, sub_zero, ← Finset.sum_add_distrib]
    congr 1; ext j
    simp only [sub_div, Finset.sum_sub_distrib, w, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sum, Complex.ofReal_natCast]
    have hdiv : ∑ n ∈ logSlice s N K j,
        CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ))) / (n : ℂ) =
        CircleMethod.stdExp ((l : ℝ) * ((j : ℝ) / (K : ℝ))) *
          ∑ n ∈ logSlice s N K j, (n : ℂ)⁻¹ := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    rw [hdiv]; ring
  rw [hdecomp]; refine (norm_add_le E D).trans (add_le_add ?_ ?_)
  · have hsc := sum_logSlice_eq_sum_Icc hK s N fun n ↦ (n : ℝ)⁻¹
    calc ‖E‖ ≤ ∑ j ∈ Finset.range K, (Real.log (N : ℝ))⁻¹ *
          ∑ n ∈ logSlice s N K j, (2 * Real.pi * (l : ℝ) / (K : ℝ)) * (n : ℝ)⁻¹ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (norm_stdExp_sub_le_of_mem_logSlice hn) (by positivity)
      _ = (2 * Real.pi * (l : ℝ) / (K : ℝ)) *
          ((Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) := by
          simp_rw [← Finset.mul_sum]; rw [hsc]; ring
  · set W : ℕ → ℝ := fun j ↦ (Real.log (N : ℝ))⁻¹ * ∑ n ∈ logSublevel s N K j, (n : ℝ)⁻¹
    set d : ℕ → ℝ := fun j ↦ |W j - (j : ℝ) / (K : ℝ)|
    have hw_eq (j : ℕ) : w j = W (j + 1) - W j := by
      dsimp only [w, W, logSlice]
      rw [Finset.sum_sdiff_eq_sub (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (logSublevel_mono s N K j), mul_sub]
    have hslice_le (j : ℕ) : |w j - 1 / (K : ℝ)| ≤ d (j + 1) + d j := by
      rw [hw_eq, show W (j + 1) - W j - 1 / (K : ℝ) =
        (W (j + 1) - ((j + 1 : ℕ) : ℝ) / (K : ℝ)) - (W j - (j : ℝ) / (K : ℝ)) by
          push_cast; ring]
      exact abs_sub _ _
    have hshift : ∑ j ∈ Finset.range K, d j ≤ ∑ j ∈ Finset.range K, d (j + 1) := by
      linarith [Finset.sum_range_succ d K, Finset.sum_range_succ' d K,
        show d 0 = 0 by simp [d, W, logSublevel_zero], show 0 ≤ d K from abs_nonneg _]
    have hD : ‖D‖ ≤ ∑ j ∈ Finset.range K, (d (j + 1) + d j) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one]
      exact hslice_le j
    have heq_sub (j : ℕ) : d (j + 1) =
        |Nat.logPartialDensity
            {n : ℕ | 0 ≤ Int.fract (s n) ∧ Int.fract (s n) < ((j + 1 : ℕ) : ℝ) / (K : ℝ)}
            (N : ℝ) -
          (((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0)| := by
      simp only [d, W, logSublevel_weight_eq, sub_zero]
    rw [Finset.sum_add_distrib] at hD; simp_rw [← heq_sub]; linarith

private lemma norm_logExpAvg_int_eq_natAbs (s : ℕ → ℝ) (l : ℤ) (N : ℕ) :
    ‖logExpAvg s (l : ℝ) N‖ = ‖logExpAvg s (l.natAbs : ℝ) N‖ := by
  rcases le_or_gt 0 l with hl | hl
  · rw [(congrArg Int.cast (Int.natAbs_of_nonneg hl)).symm.trans (Int.cast_natCast l.natAbs)]
  · have hcast : (l : ℝ) = -(l.natAbs : ℝ) :=
      (congrArg Int.cast (Int.eq_neg_natAbs_of_nonpos hl.le)).trans
        ((Int.cast_neg _).trans (congrArg Neg.neg (Int.cast_natCast l.natAbs)))
    dsimp only [logExpAvg]; rw [hcast, ← norm_star]; congr 1
    rw [star_mul, mul_comm, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      star_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_div₀, CircleMethod.star_stdExp, neg_mul, neg_neg, star_natCast]

private lemma fourier_unitAddCircle_coe_apply (k : ℤ) (x : ℝ) :
    @AddCircle.fourier (1 : ℝ) k (x : UnitAddCircle) = CircleMethod.stdExp ((k : ℝ) * x) := by
  rw [AddCircle.fourier_coe_apply, CircleMethod.stdExp_def]; congr 1; push_cast; ring

private lemma integral_fourier_unitAddCircle_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ t : UnitAddCircle, @AddCircle.fourier (1 : ℝ) k t ∂AddCircle.haarAddCircle) = 0 := by
  simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, neg_eq_zero, hk] using
    congr_fun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) 0) (-k)

private noncomputable def liftPeriodic (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) : C(UnitAddCircle, ℂ) :=
  ⟨fun z ↦ (hper.lift z : ℂ), Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr hf)⟩

@[simp]
private lemma liftPeriodic_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) (x : ℝ) :
    liftPeriodic f hf hper (x : UnitAddCircle) = (f x : ℂ) := rfl

private lemma tendsto_logRealAvg_of_liftPeriodic {s : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (hc : Filter.Tendsto (logCircleAvg s (liftPeriodic f hf hper)) Filter.atTop
      (nhds (∫ t : UnitAddCircle, liftPeriodic f hf hper t ∂AddCircle.haarAddCircle))) :
    Filter.Tendsto (logRealAvg s f) Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  have hint : (∫ t : UnitAddCircle, liftPeriodic f hf hper t ∂AddCircle.haarAddCircle) =
      ((∫ x in (0 : ℝ)..1, f x : ℝ) : ℂ) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage 0]
    simp only [zero_add, liftPeriodic_coe]; exact intervalIntegral.integral_ofReal
  rw [hint] at hc
  refine (Complex.continuous_re.continuousAt.tendsto.comp hc).congr fun N ↦ ?_
  simp only [Function.comp_apply, logCircleAvg, logRealAvg, liftPeriodic_coe,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_div, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_unitAddCircle (φ : C(UnitAddCircle, ℂ)) :
    MeasureTheory.Integrable φ AddCircle.haarAddCircle :=
  φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

private lemma integral_sub_unitAddCircle (f g : C(UnitAddCircle, ℂ)) :
    (∫ t : UnitAddCircle, (f - g) t ∂AddCircle.haarAddCircle) =
      (∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle) -
        ∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle := by
  simpa only [sub_apply] using
    MeasureTheory.integral_sub (integrable_unitAddCircle f) (integrable_unitAddCircle g)

private lemma logCircleAvg_sub (s : ℕ → ℝ) (f g : C(UnitAddCircle, ℂ)) (N : ℕ) :
    logCircleAvg s (f - g) N = logCircleAvg s f N - logCircleAvg s g N := by
  simp only [logCircleAvg, sub_apply, sub_div, Finset.sum_sub_distrib, mul_sub]

private lemma logCircleAvg_discrepancy_decomp (s : ℕ → ℝ) (f g : C(UnitAddCircle, ℂ)) (N : ℕ) :
    logCircleAvg s f N - ∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle =
      (logCircleAvg s (f - g) N - ∫ t : UnitAddCircle, (f - g) t ∂AddCircle.haarAddCircle) +
      (logCircleAvg s g N - ∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle) := by
  rw [logCircleAvg_sub, integral_sub_unitAddCircle]; ring

private lemma norm_logCircleAvg_sub_integral_le {s : ℕ → ℝ} (f : C(UnitAddCircle, ℂ)) {N : ℕ}
    (hN : 2 ≤ N)
    (hH : (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 2) :
    ‖logCircleAvg s f N - ∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle‖ ≤ 3 * ‖f‖ := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h1 : ‖logCircleAvg s f N‖ ≤ 2 * ‖f‖ := by
    dsimp only [logCircleAvg]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos]
    calc (Real.log (N : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, f (s n) / (n : ℂ)‖
        ≤ (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f‖ * (n : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (by positivity)
      _ = ((Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) * ‖f‖ := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * ‖f‖ := mul_le_mul_of_nonneg_right hH (norm_nonneg f)
  have h2 : ‖∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle‖ ≤ ‖f‖ :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (MeasureTheory.integrable_const _)
        (Filter.Eventually.of_forall fun t ↦ f.norm_coe_le_norm t)).trans_eq (by simp))
  linarith [norm_sub_le (logCircleAvg s f N) (∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle)]

private lemma tendsto_logCircleAvg_span {s : ℕ → ℝ}
    (hWeyl : ∀ l : ℕ, 1 ≤ l → Filter.Tendsto (logExpAvg s (l : ℝ)) Filter.atTop (nhds 0))
    {g : C(UnitAddCircle, ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))) :
    Filter.Tendsto (logCircleAvg s g) Filter.atTop
      (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · have h1 : Filter.Tendsto (fun N : ℕ ↦
          (((Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ : ℝ) : ℂ))
          Filter.atTop (nhds (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp harmonicRatio_tendsto_one
      have hconst :
          (∫ t : UnitAddCircle, @AddCircle.fourier (1 : ℝ) 0 t ∂AddCircle.haarAddCircle) = 1 := by
        simp
      rw [hconst]
      refine h1.congr fun N ↦ ?_
      simp only [logCircleAvg, AddCircle.fourier_zero, one_div, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_natCast]
    · rw [integral_fourier_unitAddCircle_eq_zero hk]
      have heq : logCircleAvg s (@AddCircle.fourier (1 : ℝ) k) = logExpAvg s (k : ℝ) := by
        ext N; simp only [logCircleAvg, logExpAvg, fourier_unitAddCircle_coe_apply]
      rw [heq, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_logExpAvg_int_eq_natAbs, ← tendsto_zero_iff_norm_tendsto_zero]
      exact hWeyl k.natAbs (Int.natAbs_pos.mpr hk)
  · have hz : logCircleAvg s (0 : C(UnitAddCircle, ℂ)) = fun _ ↦ (0 : ℂ) := by
      ext N; simp [logCircleAvg]
    rw [hz, show (∫ t : UnitAddCircle, (0 : C(UnitAddCircle, ℂ)) t ∂AddCircle.haarAddCircle) = 0
      by simp]
    exact tendsto_const_nhds
  · intro g₁ g₂ _ _ ih₁ ih₂
    have heq : logCircleAvg s (g₁ + g₂) = fun N ↦ logCircleAvg s g₁ N + logCircleAvg s g₂ N := by
      ext N; simp only [logCircleAvg, add_apply, add_div, Finset.sum_add_distrib,
        mul_add]
    have hint_add : (∫ t : UnitAddCircle, (g₁ + g₂) t ∂AddCircle.haarAddCircle) =
        (∫ t : UnitAddCircle, g₁ t ∂AddCircle.haarAddCircle) +
          ∫ t : UnitAddCircle, g₂ t ∂AddCircle.haarAddCircle := by
      simpa only [add_apply] using
        MeasureTheory.integral_add (integrable_unitAddCircle g₁) (integrable_unitAddCircle g₂)
    rw [heq, hint_add]
    exact ih₁.add ih₂
  · intro c g₁ _ ih₁
    have heq : logCircleAvg s (c • g₁) = fun N ↦ c * logCircleAvg s g₁ N := by
      ext N; simp only [logCircleAvg, smul_apply, smul_eq_mul, mul_div_assoc,
        ← Finset.mul_sum]; ring
    have hint_smul : (∫ t : UnitAddCircle, (c • g₁) t ∂AddCircle.haarAddCircle) =
        c * ∫ t : UnitAddCircle, g₁ t ∂AddCircle.haarAddCircle := by
      simpa only [smul_apply, smul_eq_mul] using
        MeasureTheory.integral_const_mul c g₁
    rw [heq, hint_smul]
    exact ih₁.const_mul c

private lemma exists_fourier_span_norm_sub_lt (f : C(UnitAddCircle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))), ‖f - g‖ < δ := by
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))) :
      Set C(UnitAddCircle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  exact ⟨g, hg, by rwa [dist_eq_norm] at hfg⟩

private lemma norm_logCircleAvg_sub_integral_lt_of_approx {s : ℕ → ℝ}
    {f g : C(UnitAddCircle, ℂ)} {N : ℕ} {ε : ℝ}
    (hN2 : 2 ≤ N)
    (hH : (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 2)
    (hfg : ‖f - g‖ < ε / 6)
    (hg : ‖logCircleAvg s g N - ∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle‖ < ε / 2) :
    ‖logCircleAvg s f N - ∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle‖ < ε := by
  rw [logCircleAvg_discrepancy_decomp s f g N]
  have h1 := norm_add_le
    (logCircleAvg s (f - g) N - ∫ t : UnitAddCircle, (f - g) t ∂AddCircle.haarAddCircle)
    (logCircleAvg s g N - ∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)
  have h2 := norm_logCircleAvg_sub_integral_le (s := s) (f - g) hN2 hH
  linarith only [h1, h2, hfg, hg]

private lemma tendsto_logCircleAvg_of_tendsto_stdExp {s : ℕ → ℝ}
    (hWeyl : ∀ l : ℕ, 1 ≤ l → Filter.Tendsto (logExpAvg s (l : ℝ)) Filter.atTop (nhds 0))
    (f : C(UnitAddCircle, ℂ)) :
    Filter.Tendsto (logCircleAvg s f) Filter.atTop
      (nhds (∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨g, hg, hfg⟩ := exists_fourier_span_norm_sub_lt f (by positivity : 0 < ε / 6)
  have hg_ev := Metric.tendsto_atTop.mp (tendsto_logCircleAvg_span hWeyl hg) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := ((Filter.eventually_ge_atTop 2).and
    (eventually_harmonicRatio_le_two.and (Filter.eventually_atTop.mpr hg_ev)))
    |>.exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hN2, hH, hdist_g⟩
  rw [dist_eq_norm] at hdist_g ⊢
  exact norm_logCircleAvg_sub_integral_lt_of_approx hN2 hH hfg hdist_g

private noncomputable def periodicRamp (c r δ y : ℝ) : ℝ :=
  max 0 (min 1 ((r + δ - distInt (y - c)) / δ))

private lemma continuous_periodicRamp (c r δ : ℝ) : Continuous (periodicRamp c r δ) := by
  unfold periodicRamp; fun_prop

private lemma periodic_periodicRamp (c r δ : ℝ) : Function.Periodic (periodicRamp c r δ) 1 :=
  fun y ↦ by
    simp only [periodicRamp, show y + 1 - c = (y - c) + ((1 : ℤ) : ℝ) by push_cast; ring,
      distInt_add_intCast]

private lemma periodicRamp_le_indicator_Ico {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ)
    (y : ℝ) :
    periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ y ≤
      {z : ℝ | a ≤ Int.fract z ∧ Int.fract z < b}.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hmem : a ≤ Int.fract y ∧ Int.fract y < b
  · rw [Set.indicator_of_mem hmem]
    simp only [periodicRamp, max_le_iff, zero_le_one, min_le_left, and_self]
  · rw [Set.indicator_of_notMem hmem]
    have hge : (b - a) / 2 - 2 * δ + δ ≤ distInt (y - (a + b) / 2) := by
      by_contra! hlt; apply hmem
      have hd : distInt (Int.fract y - (a + b) / 2) < (b - a) / 2 - δ := by
        rw [show Int.fract y - (a + b) / 2 = (y - (a + b) / 2) - (⌊y⌋ : ℝ) by rw [Int.fract]; ring,
          distInt_sub_intCast]; linarith
      obtain ⟨t, ht⟩ := exists_int_distInt_eq (Int.fract y - (a + b) / 2)
      rw [ht, abs_lt] at hd
      have hf0 := Int.fract_nonneg y; have hf1 := Int.fract_lt_one y
      have ht0 : t = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · linarith [show (t : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt']
        · linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt']
      subst ht0; simp only [Int.cast_zero, sub_zero] at hd; exact ⟨by linarith, by linarith⟩
    exact (max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))).le

private lemma sub_four_mul_le_integral_periodicRamp {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hδ : 0 < δ) (hδba : 4 * δ ≤ b - a) :
    b - a - 4 * δ ≤ ∫ x in (0 : ℝ)..1, periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ x := by
  set φ := periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ
  have hφ : Continuous φ := continuous_periodicRamp _ _ _
  have hu : 0 ≤ a + 2 * δ := by linarith
  have huv : a + 2 * δ ≤ b - 2 * δ := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (b - 2 * δ)) (hφ.intervalIntegrable (b - 2 * δ) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (a + 2 * δ)) (hφ.intervalIntegrable (a + 2 * δ) (b - 2 * δ))]
  have I1 : 0 ≤ ∫ x in (0 : ℝ)..(a + 2 * δ), φ x :=
    intervalIntegral.integral_nonneg hu fun _ _ ↦ le_max_left 0 _
  have I3 : 0 ≤ ∫ x in (b - 2 * δ)..1, φ x :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ le_max_left 0 _
  have I2 : ∫ x in (a + 2 * δ)..(b - 2 * δ), φ x = (b - 2 * δ) - (a + 2 * δ) := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le huv]; intro x hx; rw [Set.mem_Icc] at hx
    have hd : distInt (x - (a + b) / 2) ≤ (b - a) / 2 - 2 * δ :=
      (distInt_le_abs _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    simp [φ, periodicRamp, min_eq_left (by rw [le_div_iff₀ hδ]; linarith :
      1 ≤ ((b - a) / 2 - 2 * δ + δ - distInt (x - (a + b) / 2)) / δ)]
  linarith

private lemma eventually_le_logPartialDensity_Ico_of_periodic {s : ℕ → ℝ}
    (hper : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (logRealAvg s f) Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      b - a - ε ≤ Nat.logPartialDensity
        {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b} (N : ℝ) := by
  let δ := min (ε / 8) ((b - a) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hδba : 4 * δ ≤ b - a := by linarith [min_le_right (ε / 8) ((b - a) / 4)]
  have hδe : 4 * δ ≤ ε / 2 := by linarith [min_le_left (ε / 8) ((b - a) / 4)]
  let φ := periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ
  have hlim := hper φ (continuous_periodicRamp _ _ _) (periodic_periodicRamp _ _ _)
  filter_upwards [Filter.eventually_ge_atTop 2,
    hlim.eventually (Ioi_mem_nhds (by linarith : (∫ x in (0 : ℝ)..1, φ x) - ε / 2 <
      ∫ x in (0 : ℝ)..1, φ x))] with N hN2 hφN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hle : logRealAvg s φ N ≤
      Nat.logPartialDensity {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b} (N : ℝ) := by
    rw [Nat.logPartialDensity_apply, Nat.floor_natCast]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (inv_nonneg.mpr hlog.le)
    rw [div_eq_mul_inv]; have hind := periodicRamp_le_indicator_Ico ha hb hδ (s n)
    by_cases hn : a ≤ Int.fract (s n) ∧ Int.fract (s n) < b
    · rw [Set.indicator_of_mem hn] at hind ⊢
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hind (by positivity)
    · rw [Set.indicator_of_notMem hn] at hind ⊢
      exact mul_nonpos_of_nonpos_of_nonneg hind (by positivity)
  linarith [sub_four_mul_le_integral_periodicRamp ha hb hδ hδba]

private lemma isLogEquidistributedModOne_of_forall_periodic {s : ℕ → ℝ}
    (hper : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (logRealAvg s f) Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x))) :
    IsLogEquidistributedModOne s := by
  intro a b ha hab hb
  rw [Nat.hasLogarithmicDensity_iff_nat, Metric.tendsto_atTop]; intro ε hε
  let M : Set ℕ := {n : ℕ | a ≤ Int.fract (s n) ∧ Int.fract (s n) < b}
  have hlow := eventually_le_logPartialDensity_Ico_of_periodic hper ha hab hb (half_pos hε)
  let η : ℝ := ε / 16; have hη : 0 < η := by positivity
  let L : Set ℕ := {n : ℕ | 0 ≤ Int.fract (s n) ∧ Int.fract (s n) < a - η}
  let R : Set ℕ := {n : ℕ | b + η ≤ Int.fract (s n) ∧ Int.fract (s n) < 1}
  have hL : ∀ᶠ N : ℕ in Filter.atTop, a - 2 * η ≤ Nat.logPartialDensity L (N : ℝ) := by
    rcases lt_or_ge η a with hlt | hle
    · filter_upwards [eventually_le_logPartialDensity_Ico_of_periodic hper le_rfl
        (sub_pos.mpr hlt) (by linarith) hη] with N hN; linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      linarith [Nat.logPartialDensity_nonneg L (Nat.one_le_cast.mpr hN)]
  have hR : ∀ᶠ N : ℕ in Filter.atTop, 1 - b - 2 * η ≤ Nat.logPartialDensity R (N : ℝ) := by
    rcases lt_or_ge (b + η) 1 with hlt | hle
    · filter_upwards [eventually_le_logPartialDensity_Ico_of_periodic hper (by linarith) hlt
        le_rfl hη] with N hN; linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      linarith [Nat.logPartialDensity_nonneg R (Nat.one_le_cast.mpr hN)]
  have huniv : ∀ᶠ N : ℕ in Filter.atTop, Nat.logPartialDensity Set.univ (N : ℝ) ≤ 1 + ε / 8 := by
    have h := (Nat.hasLogarithmicDensity_iff_nat Set.univ 1).mp Nat.hasLogarithmicDensity_univ
    filter_upwards [h.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 8))] with N hN
    exact hN.le
  have hLM : Disjoint L M := Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hLR : Disjoint L R := Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hMR : Disjoint M R := Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hhigh : ∀ᶠ N : ℕ in Filter.atTop, Nat.logPartialDensity M (N : ℝ) ≤ b - a + ε / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hL, hR, huniv] with N hN1 hNL hNR hNu
    have hsum_le : Nat.logPartialDensity L (N : ℝ) + Nat.logPartialDensity M (N : ℝ) +
        Nat.logPartialDensity R (N : ℝ) ≤ Nat.logPartialDensity Set.univ (N : ℝ) := by
      rw [← Nat.logPartialDensity_union_disjoint hLM,
        ← Nat.logPartialDensity_union_disjoint (Disjoint.union_left hLR hMR)]
      exact Nat.logPartialDensity_mono (Set.subset_univ _) (Nat.one_le_cast.mpr hN1)
    linarith [show η = ε / 16 from rfl]
  obtain ⟨N₀, hN₀⟩ := (hlow.and hhigh).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN₀ N hN).1], by linarith [(hN₀ N hN).2]⟩

/-! ### Weyl's criterion for logarithmic equidistribution modulo one -/

/-- Forward direction of the logarithmic Weyl criterion: if $s : \mathbb{N} \to \mathbb{R}$ is
logarithmically equidistributed modulo $1$, then
$(\log N)^{-1} \sum_{n=1}^N e(l s_n) / n \to 0$ for every integer $l \ge 1$. -/
theorem IsLogEquidistributedModOne.tendsto_stdExp {s : ℕ → ℝ} (hs : IsLogEquidistributedModOne s)
    {l : ℕ} (hl : 1 ≤ l) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((l : ℝ) * s n) / (n : ℂ))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * Real.pi / ε)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hM; linarith [div_pos (by positivity : 0 < 4 * Real.pi) hε]
  let K : ℕ := 2 * l * M
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : ℕ → ℕ → ℝ := fun j N ↦
    |Nat.logPartialDensity
        {n : ℕ | 0 ≤ Int.fract (s n) ∧ Int.fract (s n) < ((j + 1 : ℕ) : ℝ) / (K : ℝ)} (N : ℝ) -
      (((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0)|
  have hs0 : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range K, F j N) Filter.atTop (nhds 0) := by
    have hterm : ∀ j ∈ Finset.range K, Filter.Tendsto (F j) Filter.atTop (nhds 0) := fun j hj ↦ by
      have hdj := (Nat.hasLogarithmicDensity_iff_nat _ _).mp
        (hs 0 (((j + 1 : ℕ) : ℝ) / (K : ℝ)) le_rfl (div_pos (by positivity) hKpos)
          ((div_le_one hKpos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))))
      simpa only [F, ← Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hdj
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range K) hterm
  have hsum : Filter.Tendsto (fun N : ℕ ↦ 2 * ∑ j ∈ Finset.range K, F j N)
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hs0.const_mul 2
  have hsum_ev := Metric.tendsto_atTop.mp hsum (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := ((Filter.eventually_ge_atTop 2).and
    (eventually_harmonicRatio_le_two.and (Filter.eventually_atTop.mpr hsum_ev)))
    |>.exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hN2, hH, hF⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hgrid := norm_logExpAvg_le_of_grid hK s l hN2 (sum_stdExp_grid_eq_zero hl hM1)
  have hmain_lt : (2 * Real.pi * (l : ℝ) / (K : ℝ)) * 2 < ε / 2 := by
    have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (2 * Real.pi * (l : ℝ) / (K : ℝ)) * 2 = (4 * Real.pi / (M : ℝ)) / 2 by
      simp only [K]; push_cast; field_simp; ring, div_lt_div_iff_of_pos_right zero_lt_two]
    exact (div_lt_iff₀ hMpos).mpr (((div_lt_iff₀ hε).mp hM).trans_eq (mul_comm _ _))
  have hmul_le := mul_le_mul_of_nonneg_left hH
    (by positivity : 0 ≤ 2 * Real.pi * (l : ℝ) / (K : ℝ))
  rw [Real.dist_eq, sub_zero] at hF
  linarith [le_abs_self (2 * ∑ j ∈ Finset.range K, F j N)]

/-- Converse of the logarithmic Weyl criterion: if
$(\log N)^{-1} \sum_{n=1}^N e(l s_n) / n \to 0$ for every integer $l \ge 1$, then $s$ is
logarithmically equidistributed modulo $1$. -/
theorem isLogEquidistributedModOne_of_tendsto_stdExp {s : ℕ → ℝ}
    (hWeyl : ∀ l : ℕ, 1 ≤ l →
      Filter.Tendsto
        (fun N : ℕ ↦ (Real.log (N : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((l : ℝ) * s n) / (n : ℂ))
        Filter.atTop (nhds 0)) : IsLogEquidistributedModOne s :=
  isLogEquidistributedModOne_of_forall_periodic fun f hf hper ↦
    tendsto_logRealAvg_of_liftPeriodic hf hper
      (tendsto_logCircleAvg_of_tendsto_stdExp hWeyl (liftPeriodic f hf hper))

/-- Weyl's criterion for logarithmic equidistribution modulo $1$ (positive-integer frequencies). -/
theorem isLogEquidistributedModOne_iff_tendsto_stdExp (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ l : ℕ, 1 ≤ l →
        Filter.Tendsto
          (fun N : ℕ ↦ (Real.log (N : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((l : ℝ) * s n) / (n : ℂ))
          Filter.atTop (nhds 0) :=
  ⟨fun hs _ hl ↦ hs.tendsto_stdExp hl, isLogEquidistributedModOne_of_tendsto_stdExp⟩

/-- Weyl's criterion for logarithmic equidistribution modulo $1$ (nonzero-integer frequencies). -/
theorem isLogEquidistributedModOne_iff_tendsto_stdExp_int (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ l : ℤ, l ≠ 0 →
        Filter.Tendsto
          (fun N : ℕ ↦ (Real.log (N : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((l : ℝ) * s n) / (n : ℂ))
          Filter.atTop (nhds 0) := by
  rw [isLogEquidistributedModOne_iff_tendsto_stdExp]
  refine ⟨fun hpos l hl ↦ ?_, fun hint l hl ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq (N : ℕ) := norm_logExpAvg_int_eq_natAbs s l N
    dsimp only [logExpAvg] at heq
    simp_rw [heq, ← tendsto_zero_iff_norm_tendsto_zero]
    exact hpos l.natAbs (Int.natAbs_pos.mpr hl)
  · simpa only [Int.cast_natCast] using hint (l : ℤ) (by omega)

/-- Continuous-observable characterization on `UnitAddCircle` for logarithmic equidistribution
modulo $1$. -/
theorem isLogEquidistributedModOne_iff_forall_continuousMap (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ f : C(UnitAddCircle, ℂ),
        Filter.Tendsto
          (fun N : ℕ ↦ (Real.log (N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n) / (n : ℂ))
          Filter.atTop (nhds (∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle)) := by
  rw [isLogEquidistributedModOne_iff_tendsto_stdExp]
  refine ⟨fun hWeyl f ↦ tendsto_logCircleAvg_of_tendsto_stdExp hWeyl f, fun hcont l hl ↦ ?_⟩
  have hk : (l : ℤ) ≠ 0 := by omega
  simpa only [integral_fourier_unitAddCircle_eq_zero hk, fourier_unitAddCircle_coe_apply,
    Int.cast_natCast] using hcont (@AddCircle.fourier (1 : ℝ) (l : ℤ))

/-- Continuous $1$-periodic characterization of logarithmic equidistribution modulo $1$. -/
theorem isLogEquidistributedModOne_iff_forall_periodic (s : ℕ → ℝ) :
    IsLogEquidistributedModOne s ↔
      ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
        Filter.Tendsto
          (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n) / (n : ℝ))
          Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) :=
  ⟨fun hs f hf hper ↦ tendsto_logRealAvg_of_liftPeriodic hf hper
      ((isLogEquidistributedModOne_iff_forall_continuousMap s).mp hs (liftPeriodic f hf hper)),
    isLogEquidistributedModOne_of_forall_periodic⟩

/-! ### Logarithmic Benford sequences and Diaconis's equivalence -/

/-- A sequence $a : \mathbb{N} \to \mathbb{R}$ is a logarithmic Benford sequence in base
$g \in \mathbb{N}$ if for every integer $D \ge 1$, the indices whose base-$g$ mantissa lies in
$[D / g^{\lfloor \log_g D \rfloor}, (D + 1) / g^{\lfloor \log_g D \rfloor})$ have logarithmic
density $\log_g(1 + 1 / D)$. -/
def IsLogBenfordSeq (g : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    Nat.HasLogarithmicDensity
      {n : ℕ | (D : ℝ) / (g : ℝ) ^ (Nat.log g D) ≤ PaperLib.Real.mantissa (g : ℝ) (a n) ∧
        PaperLib.Real.mantissa (g : ℝ) (a n) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ (Nat.log g D)}
      (Real.logb (g : ℝ) (1 + 1 / (D : ℝ)))

/-- Definitional equality for `Real.IsLogBenfordSeq`. -/
theorem isLogBenfordSeq_def (g : ℕ) (a : ℕ → ℝ) :
    IsLogBenfordSeq g a =
      (∀ D : ℕ, 1 ≤ D →
        Nat.HasLogarithmicDensity
          {n : ℕ | (D : ℝ) / (g : ℝ) ^ (Nat.log g D) ≤ PaperLib.Real.mantissa (g : ℝ) (a n) ∧
            PaperLib.Real.mantissa (g : ℝ) (a n) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ (Nat.log g D)}
          (Real.logb (g : ℝ) (1 + 1 / (D : ℝ)))) := by
  rfl

/-- Equivalence unfolding `Real.IsLogBenfordSeq`. -/
@[simp, grind =]
theorem isLogBenfordSeq_iff (g : ℕ) (a : ℕ → ℝ) :
    IsLogBenfordSeq g a ↔
      ∀ D : ℕ, 1 ≤ D →
        Nat.HasLogarithmicDensity
          {n : ℕ | (D : ℝ) / (g : ℝ) ^ (Nat.log g D) ≤ PaperLib.Real.mantissa (g : ℝ) (a n) ∧
            PaperLib.Real.mantissa (g : ℝ) (a n) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ (Nat.log g D)}
          (Real.logb (g : ℝ) (1 + 1 / (D : ℝ))) :=
  Iff.rfl

private lemma mantissa_mem_Ico_iff_fract_logb {g : ℕ} (hg : 2 ≤ g) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    (u ≤ PaperLib.Real.mantissa (g : ℝ) x ∧ PaperLib.Real.mantissa (g : ℝ) x < v) ↔
      (Real.logb (g : ℝ) u ≤ Int.fract (Real.logb (g : ℝ) x) ∧
        Int.fract (Real.logb (g : ℝ) x) < Real.logb (g : ℝ) v) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hm_pos : 0 < PaperLib.Real.mantissa (g : ℝ) x := PaperLib.Real.mantissa_pos (by linarith) x
  rw [← PaperLib.Real.logb_mantissa hg1 x, Real.logb_le_logb hg1 hu hm_pos,
    Real.logb_lt_logb_iff hg1 hm_pos hv]

private lemma hasLogarithmicDensity_fract_lt_grid {g : ℕ} (hg : 2 ≤ g) {a : ℕ → ℝ}
    (ha : IsLogBenfordSeq g a) (ℓ M : ℕ) (hlo : g ^ ℓ ≤ M) (hhi : M ≤ g ^ (ℓ + 1)) :
    Nat.HasLogarithmicDensity
      {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) <
        Real.logb (g : ℝ) ((M : ℝ) / (g : ℝ) ^ ℓ)}
      (Real.logb (g : ℝ) ((M : ℝ) / (g : ℝ) ^ ℓ)) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hg0 : (0 : ℝ) < (g : ℝ) := by linarith
  have hpow_pos : (0 : ℝ) < (g : ℝ) ^ ℓ := pow_pos hg0 ℓ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo
  clear hlo
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_pow, div_self hpow_pos.ne', Real.logb_one]
    have hemp : {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ by
        rw [Set.mem_ofPred_eq] at hn; linarith [Int.fract_nonneg (Real.logb (g : ℝ) (a n))]
    rw [hemp]; exact Nat.hasLogarithmicDensity_empty
  | succ k ih =>
    let D : ℕ := g ^ ℓ + k
    have hD_lo : g ^ ℓ ≤ D := Nat.le_add_right _ _
    have hD_lt : D < g ^ (ℓ + 1) := by omega
    have hD_pos : 1 ≤ D := (Nat.one_le_pow ℓ g (by omega)).trans hD_lo
    have hD_log : Nat.log g D = ℓ :=
      (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hD_lo, hD_lt⟩
    have hD_Rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD1_Rpos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
    have hprev := ih (by omega)
    have hblock := ha D hD_pos; rw [hD_log] at hblock
    have hblock_eq :
        {n : ℕ | (D : ℝ) / (g : ℝ) ^ ℓ ≤ PaperLib.Real.mantissa (g : ℝ) (a n) ∧
          PaperLib.Real.mantissa (g : ℝ) (a n) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ} =
        {n : ℕ | Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ) ≤ Int.fract (Real.logb (g : ℝ) (a n)) ∧
          Int.fract (Real.logb (g : ℝ) (a n)) <
            Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ)} := by
      ext n
      exact mantissa_mem_Ico_iff_fract_logb hg (div_pos hD_Rpos hpow_pos)
        (div_pos hD1_Rpos hpow_pos) (a n)
    rw [hblock_eq] at hblock
    have hdisj : Disjoint
        {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ)}
        {n : ℕ | Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ) ≤ Int.fract (Real.logb (g : ℝ) (a n)) ∧
          Int.fract (Real.logb (g : ℝ) (a n)) <
            Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ)} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1
    have hunion :
        {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ)} ∪
        {n : ℕ | Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ) ≤ Int.fract (Real.logb (g : ℝ) (a n)) ∧
          Int.fract (Real.logb (g : ℝ) (a n)) <
            Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ)} =
        {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) <
          Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ)} := by
      ext n; simp only [Set.mem_union, Set.mem_ofPred_eq]
      have hlt_log : Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ) <
          Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ) :=
        Real.logb_lt_logb hg1 (div_pos hD_Rpos hpow_pos)
          (by gcongr; exact_mod_cast Nat.lt_succ_self D)
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (h | ⟨_, h⟩)
        · exact h.trans hlt_log
        · exact h
      · rcases lt_or_ge (Int.fract (Real.logb (g : ℝ) (a n)))
            (Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ)) with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr ⟨hge, h⟩
    have hdens :
        Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ) + Real.logb (g : ℝ) (1 + 1 / (D : ℝ)) =
        Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ) := by
      rw [← Real.logb_mul (div_pos hD_Rpos hpow_pos).ne' (by positivity)]
      congr 1; push_cast; field_simp
    have hstep := hprev.union_disjoint hblock hdisj
    rw [hunion, hdens] at hstep
    simpa only [D, Nat.add_assoc] using hstep

/-- Diaconis's equivalence for logarithmic density: in any integer base $g \ge 2$, a sequence
$a : \mathbb{N} \to \mathbb{R}$ is a logarithmic Benford sequence if and only if
$n \mapsto \log_g(a_n)$ is logarithmically equidistributed modulo $1$. -/
theorem isLogBenfordSeq_iff_isLogEquidistributedModOne_logb {g : ℕ} (hg : 2 ≤ g) (a : ℕ → ℝ) :
    IsLogBenfordSeq g a ↔ IsLogEquidistributedModOne (fun n ↦ Real.logb (g : ℝ) (a n)) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hg0 : (0 : ℝ) < (g : ℝ) := by linarith
  have hlogg : 0 < Real.log (g : ℝ) := Real.log_pos hg1
  constructor
  · intro hBenf
    have hlt_dens : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        Nat.HasLogarithmicDensity {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < c} c := by
      intro c hc0 hc1
      rcases hc1.eq_or_lt with rfl | hc_lt
      · have huniv : {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < 1} = Set.univ := by
          ext n; simp [Int.fract_lt_one]
        rw [huniv]; exact Nat.hasLogarithmicDensity_univ
      rw [Nat.hasLogarithmicDensity_iff, Metric.tendsto_atTop]; intro ε hε
      obtain ⟨ℓ, hℓ⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hg1).eventually
          (Filter.eventually_gt_atTop (2 / (ε * Real.log (g : ℝ))))).exists
      have hpow_pos : (0 : ℝ) < (g : ℝ) ^ ℓ := pow_pos hg0 ℓ
      have hstep_lt : 1 / ((g : ℝ) ^ ℓ * Real.log (g : ℝ)) < ε / 2 := by
        rw [div_lt_iff₀ (mul_pos hpow_pos hlogg)]
        linarith [(div_lt_iff₀ (mul_pos hε hlogg)).mp hℓ]
      let t : ℝ := (g : ℝ) ^ c
      have ht_lo : 1 ≤ t := Real.one_le_rpow hg1.le hc0
      have ht_hi : t < (g : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hg1 hc_lt
      let M : ℕ := ⌊(g : ℝ) ^ ℓ * t⌋₊
      have hM_lo : g ^ ℓ ≤ M := Nat.le_floor (by rw [Nat.cast_pow]; nlinarith)
      have hM_lt : M < g ^ (ℓ + 1) := (Nat.floor_lt (by positivity)).mpr
        (by rw [Nat.cast_pow, pow_succ]; exact mul_lt_mul_of_pos_left ht_hi hpow_pos)
      have hM_pos : (0 : ℝ) < (M : ℝ) :=
        Nat.cast_pos.mpr ((Nat.one_le_pow ℓ g (by omega)).trans hM_lo)
      have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      let u₁ := Real.logb (g : ℝ) ((M : ℝ) / (g : ℝ) ^ ℓ)
      let u₂ := Real.logb (g : ℝ) (((M + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ)
      have hu₁_le : u₁ ≤ c := by
        have h1 : (M : ℝ) / (g : ℝ) ^ ℓ ≤ t := (div_le_iff₀ hpow_pos).mpr
          (by simpa only [mul_comm] using Nat.floor_le (show 0 ≤ (g : ℝ) ^ ℓ * t by positivity))
        calc u₁ ≤ Real.logb (g : ℝ) t :=
              (Real.logb_le_logb hg1 (div_pos hM_pos hpow_pos) (by positivity)).mpr h1
          _ = c := Real.logb_rpow hg0 hg1.ne'
      have hc_lt_u₂ : c < u₂ := by
        have h2 : t < ((M + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ := (lt_div_iff₀ hpow_pos).mpr
          (by have hfl := Nat.lt_floor_add_one ((g : ℝ) ^ ℓ * t); push_cast; linarith)
        calc c = Real.logb (g : ℝ) t := (Real.logb_rpow hg0 hg1.ne').symm
          _ < u₂ := (Real.logb_lt_logb_iff hg1 (by positivity) (div_pos hM1_pos hpow_pos)).mpr h2
      have hu_diff : u₂ - u₁ < ε / 2 := by
        have hratio : (((M + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ) / ((M : ℝ) / (g : ℝ) ^ ℓ) =
            1 + 1 / (M : ℝ) := by push_cast; field_simp
        have hsub : u₂ - u₁ = Real.log (1 + 1 / (M : ℝ)) / Real.log (g : ℝ) := by
          dsimp only [u₁, u₂]
          rw [← Real.logb_div (div_pos hM1_pos hpow_pos).ne' (div_pos hM_pos hpow_pos).ne',
            hratio, Real.logb]
        have hlog_le : Real.log (1 + 1 / (M : ℝ)) ≤ 1 / (M : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (M : ℝ) by positivity)]
        have hinv_le : 1 / (M : ℝ) ≤ 1 / (g : ℝ) ^ ℓ :=
          one_div_le_one_div_of_le hpow_pos (by exact_mod_cast hM_lo)
        calc u₂ - u₁ = Real.log (1 + 1 / (M : ℝ)) / Real.log (g : ℝ) := hsub
          _ ≤ (1 / (M : ℝ)) / Real.log (g : ℝ) := div_le_div_of_nonneg_right hlog_le hlogg.le
          _ ≤ (1 / (g : ℝ) ^ ℓ) / Real.log (g : ℝ) := div_le_div_of_nonneg_right hinv_le hlogg.le
          _ = 1 / ((g : ℝ) ^ ℓ * Real.log (g : ℝ)) := by rw [div_div]
          _ < ε / 2 := hstep_lt
      have hd₁ := hasLogarithmicDensity_fract_lt_grid hg hBenf ℓ M hM_lo (by omega)
      have hd₂ := hasLogarithmicDensity_fract_lt_grid hg hBenf ℓ (M + 1) (by omega) (by omega)
      rw [Nat.hasLogarithmicDensity_iff] at hd₁ hd₂
      obtain ⟨X₀, hX₀⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
        ((hd₁.eventually (Ioi_mem_nhds (by linarith : c - ε < u₁))).and
          (hd₂.eventually (Iio_mem_nhds (by linarith : u₂ < c + ε))))).exists_forall_of_atTop
      refine ⟨X₀, fun x hx ↦ ?_⟩
      rcases hX₀ x hx with ⟨hx1, hxlo, hxhi⟩
      have hmono₁ : Nat.logPartialDensity
            {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < u₁} x ≤
          Nat.logPartialDensity {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < c} x :=
        Nat.logPartialDensity_mono (fun n hn ↦ by
          rw [Set.mem_ofPred_eq] at hn ⊢; exact hn.trans_le hu₁_le) hx1
      have hmono₂ : Nat.logPartialDensity {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < c} x ≤
          Nat.logPartialDensity {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < u₂} x :=
        Nat.logPartialDensity_mono (fun n hn ↦ by
          rw [Set.mem_ofPred_eq] at hn ⊢; exact hn.trans hc_lt_u₂) hx1
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    intro α β hα hαβ hβ
    have hset : {n : ℕ | α ≤ Int.fract (Real.logb (g : ℝ) (a n)) ∧
          Int.fract (Real.logb (g : ℝ) (a n)) < β} =
        {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < β} \
          {n : ℕ | Int.fract (Real.logb (g : ℝ) (a n)) < α} := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt, and_comm]
    rw [hset]
    exact (hlt_dens α hα (hαβ.le.trans hβ)).sdiff_of_subset
      (hlt_dens β (hα.trans hαβ.le) hβ)
      (fun n hn ↦ by rw [Set.mem_ofPred_eq] at hn ⊢; exact hn.trans hαβ)
  · intro heq D hD
    let ℓ : ℕ := Nat.log g D
    have hD_lo : g ^ ℓ ≤ D := Nat.pow_log_le_self g (by omega)
    have hD_lt : D < g ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by omega) D
    have hpow_pos : (0 : ℝ) < (g : ℝ) ^ ℓ := pow_pos hg0 ℓ
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD1_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
    let u := Real.logb (g : ℝ) ((D : ℝ) / (g : ℝ) ^ ℓ)
    let v := Real.logb (g : ℝ) (((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ)
    have hu0 : 0 ≤ u := by
      rw [← Real.logb_one (b := (g : ℝ))]
      refine (Real.logb_le_logb hg1 zero_lt_one (div_pos hD_pos hpow_pos)).mpr ?_
      rw [one_le_div hpow_pos]; exact_mod_cast hD_lo
    have huv : u < v := Real.logb_lt_logb hg1 (div_pos hD_pos hpow_pos)
      (by gcongr; exact_mod_cast Nat.lt_succ_self D)
    have hv1 : v ≤ 1 := by
      rw [← Real.logb_self_eq_one hg1]
      refine (Real.logb_le_logb hg1 (div_pos hD1_pos hpow_pos) hg0).mpr ?_
      rw [div_le_iff₀ hpow_pos]
      have hle : ((D + 1 : ℕ) : ℝ) ≤ (g : ℝ) ^ (ℓ + 1) := by
        exact_mod_cast (show D + 1 ≤ g ^ (ℓ + 1) by omega)
      simpa only [pow_succ'] using hle
    have hvu : v - u = Real.logb (g : ℝ) (1 + 1 / (D : ℝ)) := by
      dsimp only [u, v]
      rw [← Real.logb_div (div_pos hD1_pos hpow_pos).ne' (div_pos hD_pos hpow_pos).ne']
      congr 1; push_cast; field_simp
    have hset :
        {n : ℕ | (D : ℝ) / (g : ℝ) ^ ℓ ≤ PaperLib.Real.mantissa (g : ℝ) (a n) ∧
          PaperLib.Real.mantissa (g : ℝ) (a n) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ} =
        {n : ℕ | u ≤ Int.fract (Real.logb (g : ℝ) (a n)) ∧
          Int.fract (Real.logb (g : ℝ) (a n)) < v} := by
      ext n
      exact mantissa_mem_Ico_iff_fract_logb hg (div_pos hD_pos hpow_pos)
        (div_pos hD1_pos hpow_pos) (a n)
    rw [hset, ← hvu]; exact heq u v hu0 huv hv1

end Real

/-! ### Base-`g` leading-digits bridge for positive integers -/

namespace Nat

private lemma reverse_take_eq_drop_reverse {α : Type*} (L : List α) {r : ℕ} (hr : r ≤ L.length) :
    L.reverse.take r = (L.drop (L.length - r)).reverse := by
  conv_lhs => rw [← List.take_append_drop (L.length - r) L]
  rw [List.reverse_append, List.take_append_of_le_length]
  · rw [List.take_of_length_le]; simp only [List.length_reverse, List.length_drop]; omega
  · simp only [List.length_reverse, List.length_drop]; omega

private lemma digits_drop_eq_digits_div {g : ℕ} (hg : 1 < g) :
    ∀ k n : ℕ, (Nat.digits g n).drop k = Nat.digits g (n / g ^ k)
  | 0, n => by simp
  | k + 1, 0 => by simp
  | k + 1, n + 1 => by
    rw [Nat.digits_eq_cons_digits_div hg (Nat.succ_ne_zero n), List.drop_succ_cons,
      digits_drop_eq_digits_div hg k ((n + 1) / g), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma digits_length_eq_log_succ {g n : ℕ} (hg : 1 < g) (hn : n ≠ 0) :
    (Nat.digits g n).length = Nat.log g n + 1 := by
  have hle := (Nat.digits_length_le_iff hg n).mpr (Nat.lt_pow_succ_log_self hg n)
  have hlt := (Nat.lt_digits_length_iff hg n).mpr (Nat.pow_log_le_self g hn)
  omega

/-- For integers $g \ge 2$ and $1 \le D \le a$, the leading base-$g$ digits of $a$ match those of
$D$ if and only if the base-$g$ mantissa of $a$ lies in
$[D / g^{\lfloor \log_g D \rfloor}, (D + 1) / g^{\lfloor \log_g D \rfloor})$. -/
theorem leadingDigits_eq_iff_mantissa_mem {g a D : ℕ} (hg : 2 ≤ g) (hD : 1 ≤ D) (ha : D ≤ a) :
    (Nat.digits g a).reverse.take (Nat.digits g D).length = (Nat.digits g D).reverse ↔
      (D : ℝ) / (g : ℝ) ^ (Nat.log g D) ≤ PaperLib.Real.mantissa (g : ℝ) (a : ℝ) ∧
        PaperLib.Real.mantissa (g : ℝ) (a : ℝ) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ (Nat.log g D) := by
  have hg1 : 1 < g := by omega
  have hg1R : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg0R : (0 : ℝ) < (g : ℝ) := by linarith
  have ha0 : a ≠ 0 := by omega
  have hD0 : D ≠ 0 := by omega
  let m := Nat.log g a; let ℓ := Nat.log g D; let k := m - ℓ
  have hℓm : ℓ ≤ m := Nat.log_mono_right ha
  have hlen_a := digits_length_eq_log_succ hg1 ha0
  have hlen_D := digits_length_eq_log_succ hg1 hD0
  have hgk_pos : 0 < g ^ k := pow_pos (by omega) k
  have hleft :
      (Nat.digits g a).reverse.take (Nat.digits g D).length = (Nat.digits g D).reverse ↔
        D * g ^ k ≤ a ∧ a < (D + 1) * g ^ k := by
    rw [reverse_take_eq_drop_reverse _ (by omega), show (Nat.digits g a).length -
      (Nat.digits g D).length = k by omega, List.reverse_inj, digits_drop_eq_digits_div hg1 k a]
    have hdig : Nat.digits g (a / g ^ k) = Nat.digits g D ↔ a / g ^ k = D :=
      ⟨fun h ↦ by rw [← Nat.ofDigits_digits g (a / g ^ k), h, Nat.ofDigits_digits],
        congrArg (Nat.digits g)⟩
    rw [hdig]
    exact ⟨fun h ↦ ⟨(Nat.le_div_iff_mul_le hgk_pos).mp h.ge,
        (Nat.div_lt_iff_lt_mul hgk_pos).mp (by omega)⟩,
      fun ⟨h1, h2⟩ ↦ by
        have hge := (Nat.le_div_iff_mul_le hgk_pos).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul hgk_pos).mpr h2; omega⟩
  have hright :
      (D : ℝ) / (g : ℝ) ^ ℓ ≤ PaperLib.Real.mantissa (g : ℝ) (a : ℝ) ∧
        PaperLib.Real.mantissa (g : ℝ) (a : ℝ) < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ ↔
        D * g ^ k ≤ a ∧ a < (D + 1) * g ^ k := by
    have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_lo : (g : ℝ) ^ m ≤ (a : ℝ) := by exact_mod_cast Nat.pow_log_le_self g ha0
    have hm_hi : (a : ℝ) < (g : ℝ) ^ (m + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self hg1 a
    have hfloor : ⌊Real.logb (g : ℝ) (a : ℝ)⌋ = (m : ℤ) := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · calc ((m : ℤ) : ℝ) = Real.logb (g : ℝ) ((g : ℝ) ^ m) := by
              rw [Int.cast_natCast, Real.logb_pow, Real.logb_self_eq_one hg1R, mul_one]
          _ ≤ Real.logb (g : ℝ) (a : ℝ) :=
              (Real.logb_le_logb hg1R (pow_pos hg0R m) ha_posR).mpr hm_lo
      · calc Real.logb (g : ℝ) (a : ℝ) < Real.logb (g : ℝ) ((g : ℝ) ^ (m + 1)) :=
              (Real.logb_lt_logb_iff hg1R ha_posR (pow_pos hg0R (m + 1))).mpr hm_hi
          _ = ((m : ℤ) : ℝ) + 1 := by
              rw [Int.cast_natCast, Real.logb_pow, Real.logb_self_eq_one hg1R, mul_one]
              push_cast; ring
    have hmant : PaperLib.Real.mantissa (g : ℝ) (a : ℝ) = (a : ℝ) / (g : ℝ) ^ m := by
      have hmul := PaperLib.Real.mantissa_mul_zpow_floor_logb hg1R ha_posR
      rw [hfloor, zpow_natCast] at hmul
      exact eq_div_of_mul_eq (pow_ne_zero m hg0R.ne') hmul
    rw [hmant]
    have hpow_split : (g : ℝ) ^ m = (g : ℝ) ^ k * (g : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hℓm]
    have hpow_m : (0 : ℝ) < (g : ℝ) ^ m := pow_pos hg0R m
    have hpow_ℓ : (0 : ℝ) < (g : ℝ) ^ ℓ := pow_pos hg0R ℓ
    have h1 : (D : ℝ) / (g : ℝ) ^ ℓ ≤ (a : ℝ) / (g : ℝ) ^ m ↔
        ((D * g ^ k : ℕ) : ℝ) ≤ (a : ℝ) := by
      rw [div_le_div_iff₀ hpow_ℓ hpow_m, hpow_split, ← mul_assoc,
        mul_le_mul_iff_left₀ hpow_ℓ]; push_cast; rfl
    have h2 : (a : ℝ) / (g : ℝ) ^ m < ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ ℓ ↔
        (a : ℝ) < (((D + 1) * g ^ k : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ hpow_m hpow_ℓ, hpow_split, ← mul_assoc,
        mul_lt_mul_iff_left₀ hpow_ℓ]; push_cast; rfl
    rw [h1, h2]; exact_mod_cast Iff.rfl
  exact hleft.trans hright.symm

end Nat
