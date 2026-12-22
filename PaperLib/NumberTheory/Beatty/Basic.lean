module

public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.Rayleigh
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Natural-Number Beatty Sequences, Rayleigh Inversion, Fraenkel Pairs, and Generalized Mex

This module builds directly on Mathlib's `beattySeq`, `Real.HolderConjugate`,
`Irrational.beattySeq_symmDiff_beattySeq_pos`, and `Real.goldenRatio` to provide natural-number
Beatty sequences, explicit ceiling inversion formulas for complementary Rayleigh partitions,
Fraenkel's one-parameter family of complementary irrational Beatty pairs, and the generalized
`b`-gap minimum excludant `Nat.mexGap`.

## Main declarations

* `Nat.mexGap`: the generalized $b$-gap minimum excludant $\mathrm{mex}_b(S)$ of a finite set
  $S \subset \mathbb{N}$, defined as the least $t \in \mathbb{N}$ not covered by any interval
  $[u, u + b)$ with $u \in S$.
* `Nat.mexGap_not_covered`, `Nat.exists_covered_of_lt_mexGap`, `Nat.mexGap_eq_iff`,
  `Nat.mexGap_mono`, `Nat.mexGap_le_of_not_covered`, `Nat.lt_mexGap_iff`,
  `Nat.mexGap_int_window_iff`, `Nat.mexGap_one_notMem`, `Nat.mem_of_lt_mexGap_one`,
  `Nat.mexGap_one_eq_iff`: full characterization, monotonicity, and $b = 1$ classical mex API.
* `Beatty.natSeq`: the natural-number Beatty sequence $m \mapsto \lfloor m r \rfloor_+$.
* `Beatty.disjoint_natSeq_pos`, `Beatty.natSeq_pos_union`, `Beatty.existsUnique_natSeq_pos`:
  Rayleigh's partition theorem on $\mathbb{N}_{>0}$ for irrational Hölder conjugate pairs.
* `Beatty.natSeq_eq_iff_ceil`, `Beatty.index`, `Beatty.index_spec`, `Beatty.index_eq_iff`,
  `Beatty.index_natSeq_left`, `Beatty.index_natSeq_right`, `Beatty.index_comm`: explicit
  ceiling inversion formula for complementary Beatty sequences.
* `Beatty.fraenkelAlpha`, `Beatty.fraenkelBeta`: Fraenkel's complementary irrational numbers
  $\alpha_a = (2 - a + \sqrt{a^2 + 4})/2$ and $\beta_a = \alpha_a + a$ for $a \in \mathbb{N}$.
* `Beatty.fraenkelAlpha_one`, `Beatty.fraenkelBeta_one`, `Beatty.holderConjugate_fraenkel`,
  `Beatty.irrational_fraenkelAlpha`, `Beatty.irrational_fraenkelBeta`,
  `Beatty.natSeq_fraenkelBeta`, `Beatty.natSeq_fraenkelAlpha_eq_mex`: specialization to the golden
  ratio, irrationality, Hölder conjugacy, shift relation, and recursive mex characterization.

## References

* F. Michel Dekking, *Sumsets and fixed points of substitutions*, arXiv:2105.04959 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-!
## Generalized `b`-gap minimum excludant
-/

namespace Nat

section MexGap

/-- Existence of a natural number not covered by any interval $[u, u + b)$ with $u \in S$. -/
theorem exists_not_covered_mexGap (b : ℕ) (S : Finset ℕ) :
    ∃ t : ℕ, ∀ u ∈ S, ¬ (u ≤ t ∧ t < u + b) := by
  by_cases hS : S.Nonempty
  · refine ⟨S.max' hS + b, fun u hu hcov ↦ ?_⟩
    have hle : u ≤ S.max' hS := Finset.le_max' S u hu
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact ⟨0, by simp [hS]⟩

/-- The generalized $b$-gap minimum excludant $\mathrm{mex}_b(S)$ of a finite set
$S \subset \mathbb{N}$: the least $t \in \mathbb{N}$ such that no $u \in S$ satisfies
$u \le t < u + b$. For $b = 1$ this is the usual minimum excludant $\mathrm{mex}(S)$. -/
def mexGap (b : ℕ) (S : Finset ℕ) : ℕ :=
  Nat.find (exists_not_covered_mexGap b S)

/-- Definitional unfolding of `Nat.mexGap`. -/
theorem mexGap_def (b : ℕ) (S : Finset ℕ) :
    mexGap b S = Nat.find (exists_not_covered_mexGap b S) :=
  rfl

/-- No element $u \in S$ covers $\mathrm{mex}_b(S)$ in the interval $[u, u + b)$. -/
theorem mexGap_not_covered (b : ℕ) (S : Finset ℕ) :
    ∀ u ∈ S, ¬ (u ≤ mexGap b S ∧ mexGap b S < u + b) :=
  Nat.find_spec (exists_not_covered_mexGap b S)

/-- Every natural number strictly below $\mathrm{mex}_b(S)$ is covered by $[u, u + b)$ for some
$u \in S$. -/
theorem exists_covered_of_lt_mexGap {b : ℕ} {S : Finset ℕ} {t : ℕ} (ht : t < mexGap b S) :
    ∃ u ∈ S, u ≤ t ∧ t < u + b := by
  have h := Nat.find_min (exists_not_covered_mexGap b S) ht
  push Not at h
  exact h

/-- If $t$ is not covered by any $[u, u + b)$ with $u \in S$, then $\mathrm{mex}_b(S) \le t$. -/
theorem mexGap_le_of_not_covered {b : ℕ} {S : Finset ℕ} {t : ℕ}
    (ht : ∀ u ∈ S, ¬ (u ≤ t ∧ t < u + b)) : mexGap b S ≤ t :=
  Nat.find_min' (exists_not_covered_mexGap b S) ht

/-- Exact characterization of $\mathrm{mex}_b(S) = t$: $t$ is uncovered by $S$, while every
$k < t$ is covered by some $u \in S$. -/
theorem mexGap_eq_iff {b : ℕ} {S : Finset ℕ} {t : ℕ} :
    mexGap b S = t ↔
      (∀ u ∈ S, ¬ (u ≤ t ∧ t < u + b)) ∧ (∀ k < t, ∃ u ∈ S, u ≤ k ∧ k < u + b) := by
  constructor
  · rintro rfl
    exact ⟨mexGap_not_covered b S, fun _ hk ↦ exists_covered_of_lt_mexGap hk⟩
  · rintro ⟨hnot, hlt⟩
    refine le_antisymm (mexGap_le_of_not_covered hnot) ?_
    by_contra h
    push Not at h
    obtain ⟨u, hu, hcov⟩ := hlt (mexGap b S) h
    exact mexGap_not_covered b S u hu hcov

/-- Strict inequality $t < \mathrm{mex}_b(S)$ holds if and only if every $k \le t$ is covered by
some $u \in S$. -/
theorem lt_mexGap_iff {b : ℕ} {S : Finset ℕ} {t : ℕ} :
    t < mexGap b S ↔ ∀ k ≤ t, ∃ u ∈ S, u ≤ k ∧ k < u + b := by
  constructor
  · intro ht k hk
    exact exists_covered_of_lt_mexGap (lt_of_le_of_lt hk ht)
  · intro h
    by_contra hle
    push Not at hle
    obtain ⟨u, hu, hcov⟩ := h (mexGap b S) hle
    exact mexGap_not_covered b S u hu hcov

/-- The $b$-gap minimum excludant of the empty set is $0$. -/
@[simp, grind =]
theorem mexGap_empty (b : ℕ) : mexGap b ∅ = 0 := by
  rw [mexGap_eq_iff]
  simp

/-- For gap width $b = 0$, the $b$-gap minimum excludant of any finite set is $0$. -/
@[simp, grind =]
theorem mexGap_zero (S : Finset ℕ) : mexGap 0 S = 0 := by
  rw [mexGap_eq_iff]
  simp

/-- Monotonicity of $\mathrm{mex}_b$ under set inclusion. -/
theorem mexGap_mono {b : ℕ} {S S' : Finset ℕ} (h : S ⊆ S') : mexGap b S ≤ mexGap b S' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu, hcov⟩ := exists_covered_of_lt_mexGap hlt
  exact mexGap_not_covered b S' u (h hu) hcov

/-- Equivalence between the half-open natural-number interval coverage condition $u \le t < u + b$
and the integer window condition $t - b < u \le t$. -/
theorem mexGap_int_window_iff (b t : ℕ) (S : Finset ℕ) :
    (∀ u ∈ S, ¬ (u ≤ t ∧ t < u + b)) ↔
      ∀ u ∈ S, ¬ ((t : ℤ) - (b : ℤ) < (u : ℤ) ∧ (u : ℤ) ≤ (t : ℤ)) := by
  constructor <;> intro h u hu <;> have h' := h u hu <;> omega

/-- For $b = 1$, $\mathrm{mex}_1(S)$ does not belong to $S$. -/
theorem mexGap_one_notMem (S : Finset ℕ) : mexGap 1 S ∉ S := by
  intro hmem
  exact mexGap_not_covered 1 S (mexGap 1 S) hmem ⟨le_rfl, Nat.lt_succ_self _⟩

/-- For $b = 1$, every $t < \mathrm{mex}_1(S)$ belongs to $S$. -/
theorem mem_of_lt_mexGap_one {S : Finset ℕ} {t : ℕ} (ht : t < mexGap 1 S) : t ∈ S := by
  obtain ⟨u, hu, hle, hlt⟩ := exists_covered_of_lt_mexGap ht
  have hut : u = t := by omega
  rwa [← hut]

/-- Characterization of the classical minimum excludant $\mathrm{mex}_1(S) = t$. -/
theorem mexGap_one_eq_iff {S : Finset ℕ} {t : ℕ} :
    mexGap 1 S = t ↔ t ∉ S ∧ ∀ k < t, k ∈ S := by
  rw [mexGap_eq_iff]
  constructor
  · rintro ⟨hnot, hlt⟩
    refine ⟨fun ht ↦ hnot t ht ⟨le_rfl, Nat.lt_succ_self _⟩, fun k hk ↦ ?_⟩
    obtain ⟨u, hu, h1, h2⟩ := hlt k hk
    have : u = k := by omega
    rwa [← this]
  · rintro ⟨hnot, hlt⟩
    refine ⟨?_, fun k hk ↦ ⟨k, hlt k hk, le_rfl, Nat.lt_succ_self _⟩⟩
    rintro u hu ⟨h1, h2⟩
    have hut : u = t := by omega
    exact hnot (hut ▸ hu)

end MexGap

end Nat

/-!
## Natural-number Beatty sequences and Rayleigh partition
-/

namespace Beatty

section NatSeq

/-- The natural-number Beatty sequence associated with $r \in \mathbb{R}$, sending
$m \in \mathbb{N}$ to $\lfloor m \cdot r \rfloor_+$. -/
noncomputable def natSeq (r : ℝ) (m : ℕ) : ℕ :=
  ⌊(m : ℝ) * r⌋₊

/-- Definitional unfolding of `Beatty.natSeq`. -/
theorem natSeq_def (r : ℝ) (m : ℕ) : natSeq r m = ⌊(m : ℝ) * r⌋₊ :=
  rfl

/-- The zeroth term of a natural-number Beatty sequence is $0$. -/
@[simp, grind =]
theorem natSeq_zero (r : ℝ) : natSeq r 0 = 0 := by
  simp [natSeq]

/-- For $r \ge 0$, the natural-number Beatty sequence casts to Mathlib's integer `beattySeq`. -/
theorem natSeq_eq_beattySeq {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (natSeq r m : ℤ) = beattySeq r m := by
  rw [natSeq, beattySeq, Int.cast_natCast, Int.natCast_floor_eq_floor (mul_nonneg m.cast_nonneg hr)]

/-- For $r > 1$, `Beatty.natSeq r` is strictly increasing on $\mathbb{N}$. -/
theorem natSeq_strictMono {r : ℝ} (hr : 1 < r) : StrictMono (natSeq r) := by
  intro m n hmn
  rw [natSeq, natSeq]
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have h1 : (⌊(m : ℝ) * r⌋₊ : ℝ) + 1 ≤ (n : ℝ) * r := by
    have hfl : (⌊(m : ℝ) * r⌋₊ : ℝ) ≤ (m : ℝ) * r := Nat.floor_le (mul_nonneg m.cast_nonneg hr0)
    nlinarith
  have h2 : ⌊(m : ℝ) * r⌋₊ + 1 ≤ ⌊(n : ℝ) * r⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg n.cast_nonneg hr0)]
    exact_mod_cast h1
  omega

/-- For $r > 1$, `Beatty.natSeq r` is injective on $\mathbb{N}$. -/
theorem natSeq_injective {r : ℝ} (hr : 1 < r) : Function.Injective (natSeq r) :=
  (natSeq_strictMono hr).injective

/-- For $r \ge 1$ and $m > 0$, `Beatty.natSeq r m` is positive. -/
theorem natSeq_pos {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : 0 < m) : 0 < natSeq r m := by
  rw [natSeq, Nat.floor_pos]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private lemma mem_beattySeq_pos_iff_mem_natSeq_pos {r : ℝ} (hr : 0 ≤ r) (x : ℕ) :
    (x : ℤ) ∈ {beattySeq r k | k > 0} ↔ x ∈ natSeq r '' Set.Ioi 0 := by
  constructor
  · rintro ⟨k, hk, hkx⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hm : 0 < m := by omega
    refine ⟨m, hm, ?_⟩
    have hEq : (natSeq r m : ℤ) = (x : ℤ) := by
      rw [natSeq_eq_beattySeq hr m]
      exact hkx
    exact Int.ofNat.inj hEq
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(m : ℤ), by exact_mod_cast hm, (natSeq_eq_beattySeq hr m).symm⟩

/-- **Rayleigh's theorem (disjointness on $\mathbb{N}_{>0}$)**: for an irrational Hölder conjugate
pair $(r, s)$, the positive natural-number Beatty images of $r$ and $s$ are disjoint. -/
theorem disjoint_natSeq_pos {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r) :
    Disjoint (natSeq r '' Set.Ioi 0) (natSeq s '' Set.Ioi 0) := by
  rw [Set.disjoint_left]
  intro x hxr hxs
  have h1 : (x : ℤ) ∈ {beattySeq r k | k > 0} :=
    (mem_beattySeq_pos_iff_mem_natSeq_pos hrs.nonneg x).2 hxr
  have h2 : (x : ℤ) ∈ {beattySeq s k | k > 0} :=
    (mem_beattySeq_pos_iff_mem_natSeq_pos hrs.symm.nonneg x).2 hxs
  have hxpos : 0 < (x : ℤ) := by
    obtain ⟨m, hm, rfl⟩ := hxr
    exact_mod_cast natSeq_pos hrs.lt.le hm
  have hsymm := hr.beattySeq_symmDiff_beattySeq_pos hrs
  have hmem : (x : ℤ) ∈ symmDiff {beattySeq r k | k > 0} {beattySeq s k | k > 0} := by
    rw [hsymm]
    exact hxpos
  rw [Set.mem_symmDiff] at hmem
  rcases hmem with ⟨_, hn⟩ | ⟨_, hn⟩
  · exact hn h2
  · exact hn h1

/-- **Rayleigh's theorem (covering on $\mathbb{N}_{>0}$)**: for an irrational Hölder conjugate
pair $(r, s)$, the positive natural-number Beatty images of $r$ and $s$ cover $\mathbb{N}_{>0}$. -/
theorem natSeq_pos_union {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r) :
    natSeq r '' Set.Ioi 0 ∪ natSeq s '' Set.Ioi 0 = Set.Ioi 0 := by
  ext x
  simp only [Set.mem_union, Set.mem_Ioi]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact natSeq_pos hrs.lt.le hm
    · exact natSeq_pos hrs.symm.lt.le hm
  · intro hx
    have hsymm := hr.beattySeq_symmDiff_beattySeq_pos hrs
    have hmem : (x : ℤ) ∈ symmDiff {beattySeq r k | k > 0} {beattySeq s k | k > 0} := by
      rw [hsymm, Set.mem_ofPred_eq]
      exact_mod_cast hx
    rw [Set.mem_symmDiff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl ((mem_beattySeq_pos_iff_mem_natSeq_pos hrs.nonneg x).1 h1)
    · exact Or.inr ((mem_beattySeq_pos_iff_mem_natSeq_pos hrs.symm.nonneg x).1 h2)

/-- **Rayleigh's partition theorem (unique index)**: for an irrational Hölder conjugate pair
$(r, s)$, every $x > 0$ appears in exactly one of the positive sequences `natSeq r` or `natSeq s`,
at a unique positive index $m$. -/
theorem existsUnique_natSeq_pos {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r)
    {x : ℕ} (hx : 0 < x) :
    ∃! m : ℕ, 0 < m ∧ (natSeq r m = x ∨ natSeq s m = x) := by
  have hcov : x ∈ natSeq r '' Set.Ioi 0 ∪ natSeq s '' Set.Ioi 0 := by
    rw [natSeq_pos_union hrs hr]
    exact hx
  have hdisj := disjoint_natSeq_pos hrs hr
  rcases hcov with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · refine ⟨m, ⟨hm, Or.inl rfl⟩, ?_⟩
    rintro m' ⟨hm', h' | h'⟩
    · exact natSeq_injective hrs.lt h'
    · exact False.elim (Set.disjoint_left.1 hdisj ⟨m, hm, rfl⟩ ⟨m', hm', h'⟩)
  · refine ⟨m, ⟨hm, Or.inr rfl⟩, ?_⟩
    rintro m' ⟨hm', h' | h'⟩
    · exact False.elim (Set.disjoint_left.1 hdisj ⟨m', hm', h'⟩ ⟨m, hm, rfl⟩)
    · exact natSeq_injective hrs.symm.lt h'

end NatSeq

/-!
## Explicit Beatty inversion formula
-/

section Inversion

/-- If $r > 1$ is irrational and $x = \lfloor m r \rfloor_+ > 0$, then
$m - 1 < x / r < m$ and hence $m = \lceil x / r \rceil_+$. -/
theorem ceil_div_eq_of_natSeq_eq {r : ℝ} (hr1 : 1 < r) (hr : Irrational r)
    {m x : ℕ} (hx : 0 < x) (hmx : natSeq r m = x) :
    ⌈(x : ℝ) / r⌉₊ = m := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hmpos : 0 < m := by
    by_contra hm0
    have hm : m = 0 := by omega
    rw [hm, natSeq_zero] at hmx
    omega
  rw [natSeq] at hmx
  have hfl_le : (x : ℝ) ≤ (m : ℝ) * r := by
    rw [← hmx]
    exact Nat.floor_le (mul_nonneg m.cast_nonneg hrpos.le)
  have hfl_lt : (m : ℝ) * r < (x : ℝ) + 1 := by
    rw [← hmx]
    exact Nat.lt_floor_add_one _
  have hne : (x : ℝ) ≠ (m : ℝ) * r := by
    intro heq
    have hirr : Irrational ((m : ℝ) * r) := hr.natCast_mul hmpos.ne'
    exact hirr.ne_nat x heq.symm
  have hlt_mr : (x : ℝ) < (m : ℝ) * r := lt_of_le_of_ne hfl_le hne
  have hdiv_lt : (x : ℝ) / r < (m : ℝ) := (div_lt_iff₀ hrpos).2 hlt_mr
  have hsub_lt : (m : ℝ) - 1 < (x : ℝ) / r := by
    rw [lt_div_iff₀ hrpos]
    nlinarith
  have hceil_le : ⌈(x : ℝ) / r⌉₊ ≤ m := Nat.ceil_le.2 hdiv_lt.le
  have hlt_ceil : m - 1 < ⌈(x : ℝ) / r⌉₊ := by
    have h1 : ((m - 1 : ℕ) : ℝ) < (x : ℝ) / r := by
      rw [Nat.cast_sub hmpos, Nat.cast_one]
      exact hsub_lt
    exact Nat.lt_ceil.2 h1
  omega

/-- Explicit Beatty membership and index test: for irrational $r > 1$ and $x > 0$,
$\lfloor m r \rfloor_+ = x$ if and only if $m = \lceil x / r \rceil_+$ and
$\lfloor \lceil x / r \rceil_+ r \rfloor_+ = x$. -/
theorem natSeq_eq_iff_ceil {r : ℝ} (hr1 : 1 < r) (hr : Irrational r)
    {m x : ℕ} (hx : 0 < x) :
    natSeq r m = x ↔ m = ⌈(x : ℝ) / r⌉₊ ∧ natSeq r ⌈(x : ℝ) / r⌉₊ = x := by
  constructor
  · intro hmx
    have hceil := ceil_div_eq_of_natSeq_eq hr1 hr hx hmx
    exact ⟨hceil.symm, hceil.symm ▸ hmx⟩
  · rintro ⟨rfl, h⟩
    exact h

/-- Explicit Beatty index of $x \in \mathbb{N}$ in the complementary pair $(r, s)$:
`index r s 0 = 0`, and for $x > 0$, setting $k = \lceil x / r \rceil_+$, returns $k$ if
$\lfloor k r \rfloor_+ = x$ and $\lceil x / s \rceil_+$ otherwise. -/
noncomputable def index (r s : ℝ) (x : ℕ) : ℕ :=
  if x = 0 then 0
  else
    let k := ⌈(x : ℝ) / r⌉₊
    if natSeq r k = x then k else ⌈(x : ℝ) / s⌉₊

/-- Definitional unfolding of `Beatty.index`. -/
theorem index_def (r s : ℝ) (x : ℕ) :
    index r s x =
      if x = 0 then 0
      else
        let k := ⌈(x : ℝ) / r⌉₊
        if natSeq r k = x then k else ⌈(x : ℝ) / s⌉₊ :=
  rfl

/-- The complementary Beatty index at $x = 0$ is $0$. -/
@[simp, grind =]
theorem index_zero (r s : ℝ) : index r s 0 = 0 := by
  simp [index]

/-- If $(r, s)$ is a Hölder conjugate pair and $r$ is irrational, then $s$ is irrational. -/
theorem irrational_of_holderConjugate {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r) :
    Irrational s := by
  intro ⟨q, hq⟩
  have h1 : s = r / (r - 1) := hrs.conjugate_eq
  have hr_sub : r - 1 ≠ 0 := hrs.sub_one_ne_zero
  have hq_eq : (q : ℝ) * (r - 1) = r := by
    rw [hq, h1]
    exact div_mul_cancel₀ r hr_sub
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    intro h0
    have hq_one : (q : ℝ) = 1 := sub_eq_zero.1 h0
    rw [hq_one, one_mul] at hq_eq
    linarith
  have hr_rat : r = ((q / (q - 1) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hq1]
    linarith
  exact hr ⟨q / (q - 1), hr_rat.symm⟩

/-- Specification of `Beatty.index`: for an irrational Hölder conjugate pair $(r, s)$ and $x > 0$,
`m = index r s x` is the unique positive integer with `natSeq r m = x ∨ natSeq s m = x`. -/
theorem index_spec {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r)
    {x : ℕ} (hx : 0 < x) :
    0 < index r s x ∧
      (natSeq r (index r s x) = x ∨ natSeq s (index r s x) = x) ∧
      ∀ m' : ℕ, 0 < m' → (natSeq r m' = x ∨ natSeq s m' = x) → m' = index r s x := by
  have hs : Irrational s := irrational_of_holderConjugate hrs hr
  obtain ⟨m, ⟨hmpos, hmor⟩, hmuniq⟩ := existsUnique_natSeq_pos hrs hr hx
  have hidx_eq : index r s x = m := by
    rw [index]
    dsimp only
    split_ifs with hx0 hhit
    · exact (hx.ne' hx0).elim
    · rcases hmor with hrm | hsm
      · exact ceil_div_eq_of_natSeq_eq hrs.lt hr hx hrm
      · have hpos_k : 0 < ⌈(x : ℝ) / r⌉₊ := Nat.ceil_pos.2 (div_pos (by exact_mod_cast hx) hrs.pos)
        exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hr)
          ⟨⌈(x : ℝ) / r⌉₊, hpos_k, hhit⟩ ⟨m, hmpos, hsm⟩)
    · rcases hmor with hrm | hsm
      · have hceil := ceil_div_eq_of_natSeq_eq hrs.lt hr hx hrm
        exact (hhit (hceil.symm ▸ hrm)).elim
      · exact ceil_div_eq_of_natSeq_eq hrs.symm.lt hs hx hsm
  rw [hidx_eq]
  exact ⟨hmpos, hmor, fun m' hm' h' ↦ hmuniq m' ⟨hm', h'⟩⟩

/-- Characterization of `Beatty.index r s x = m` for $x > 0$. -/
theorem index_eq_iff {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r)
    {x m : ℕ} (hx : 0 < x) :
    index r s x = m ↔ 0 < m ∧ (natSeq r m = x ∨ natSeq s m = x) := by
  obtain ⟨hpos, hor, huniq⟩ := index_spec hrs hr hx
  constructor
  · rintro rfl
    exact ⟨hpos, hor⟩
  · rintro ⟨hmpos, hmor⟩
    exact (huniq m hmpos hmor).symm

/-- Left inverse property of `Beatty.index` on `natSeq r`, for all $m \in \mathbb{N}$. -/
theorem index_natSeq_left {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r) (m : ℕ) :
    index r s (natSeq r m) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [index_eq_iff hrs hr (natSeq_pos hrs.lt.le hm)]
    exact ⟨hm, Or.inl rfl⟩

/-- Right inverse property of `Beatty.index` on `natSeq s`, for all $m \in \mathbb{N}$. -/
theorem index_natSeq_right {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r) (m : ℕ) :
    index r s (natSeq s m) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [index_eq_iff hrs hr (natSeq_pos hrs.symm.lt.le hm)]
    exact ⟨hm, Or.inr rfl⟩

/-- Symmetry of `Beatty.index` in its complementary parameters $(r, s)$. -/
theorem index_comm {r s : ℝ} (hrs : r.HolderConjugate s) (hr : Irrational r) (x : ℕ) :
    index r s x = index s r x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hs : Irrational s := irrational_of_holderConjugate hrs hr
    obtain ⟨hpos, hor, _⟩ := index_spec hrs hr hx
    exact ((index_eq_iff hrs.symm hs hx).2 ⟨hpos, hor.symm⟩).symm

end Inversion

/-!
## Fraenkel's complementary Beatty pairs
-/

section Fraenkel

/-- Fraenkel's lower complementary parameter $\alpha_a = (2 - a + \sqrt{a^2 + 4}) / 2$ for
$a \in \mathbb{N}$. For $a = 1$, $\alpha_1 = \varphi$ is the golden ratio. -/
noncomputable def fraenkelAlpha (a : ℕ) : ℝ :=
  (2 - (a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4)) / 2

/-- Fraenkel's upper complementary parameter $\beta_a = \alpha_a + a$ for $a \in \mathbb{N}$.
For $a = 1$, $\beta_1 = \varphi^2$. -/
noncomputable def fraenkelBeta (a : ℕ) : ℝ :=
  fraenkelAlpha a + (a : ℝ)

/-- Definitional unfolding of `Beatty.fraenkelAlpha`. -/
theorem fraenkelAlpha_def (a : ℕ) :
    fraenkelAlpha a = (2 - (a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4)) / 2 :=
  rfl

/-- Definitional unfolding of `Beatty.fraenkelBeta`. -/
theorem fraenkelBeta_def (a : ℕ) : fraenkelBeta a = fraenkelAlpha a + (a : ℝ) :=
  rfl

/-- At $a = 1$, Fraenkel's lower parameter is the golden ratio $\varphi$. -/
theorem fraenkelAlpha_one : fraenkelAlpha 1 = Real.goldenRatio := by
  rw [fraenkelAlpha, Real.goldenRatio]
  norm_num

/-- At $a = 1$, Fraenkel's upper parameter is $\varphi^2$. -/
theorem fraenkelBeta_one : fraenkelBeta 1 = Real.goldenRatio ^ 2 := by
  rw [fraenkelBeta, fraenkelAlpha_one, Real.goldenRatio_sq]
  norm_num

private lemma sqrt_sq_add_four_gt (a : ℕ) : (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + 4) := by
  rw [Real.lt_sqrt (Nat.cast_nonneg a)]
  linarith

/-- For every $a \in \mathbb{N}$, $1 < \alpha_a$. -/
theorem one_lt_fraenkelAlpha (a : ℕ) : 1 < fraenkelAlpha a := by
  rw [fraenkelAlpha]
  have h := sqrt_sq_add_four_gt a
  linarith

/-- For every $a \in \mathbb{N}$, $1 < \beta_a$. -/
theorem one_lt_fraenkelBeta (a : ℕ) : 1 < fraenkelBeta a := by
  rw [fraenkelBeta]
  have h1 := one_lt_fraenkelAlpha a
  have h2 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  linarith

private lemma fraenkelAlpha_mul_fraenkelBeta (a : ℕ) :
    fraenkelAlpha a * fraenkelBeta a = fraenkelAlpha a + fraenkelBeta a := by
  rw [fraenkelBeta, fraenkelAlpha]
  have hnn : (0 : ℝ) ≤ (a : ℝ) ^ 2 + 4 := by positivity
  have hsq : Real.sqrt ((a : ℝ) ^ 2 + 4) ^ 2 = (a : ℝ) ^ 2 + 4 := Real.sq_sqrt hnn
  nlinarith

/-- For every $a \in \mathbb{N}$ (in particular $a \ge 1$), $(\alpha_a, \beta_a)$ is a real
Hölder conjugate pair: $\alpha_a^{-1} + \beta_a^{-1} = 1$. -/
theorem holderConjugate_fraenkel (a : ℕ) : (fraenkelAlpha a).HolderConjugate (fraenkelBeta a) := by
  have hα : 0 < fraenkelAlpha a := zero_lt_one.trans (one_lt_fraenkelAlpha a)
  have hβ : 0 < fraenkelBeta a := zero_lt_one.trans (one_lt_fraenkelBeta a)
  refine ⟨?_, hα, hβ⟩
  rw [inv_one]
  have hmul := fraenkelAlpha_mul_fraenkelBeta a
  have hα0 : fraenkelAlpha a ≠ 0 := hα.ne'
  have hβ0 : fraenkelBeta a ≠ 0 := hβ.ne'
  field_simp [hα0, hβ0]
  linarith

private lemma not_isSquare_sq_add_four {a : ℕ} (ha : 1 ≤ a) : ¬ IsSquare (a ^ 2 + 4) := by
  rintro ⟨k, hk⟩
  have h1 : a ^ 2 < k * k := by omega
  have h2 : a < k := by nlinarith
  have h3 : (a + 1) * (a + 1) ≤ k * k := Nat.mul_le_mul h2 h2
  have h4 : k < a + 2 := by nlinarith
  have hk_eq : k = a + 1 := by omega
  subst hk_eq
  have : 2 * a = 3 := by nlinarith
  omega

/-- For $a \ge 1$, $\alpha_a$ is irrational. -/
theorem irrational_fraenkelAlpha {a : ℕ} (ha : 1 ≤ a) : Irrational (fraenkelAlpha a) := by
  have hsqrt : Irrational (Real.sqrt ((a ^ 2 + 4 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.2 (not_isSquare_sq_add_four ha)
  have hadd : Irrational (((2 - (a : ℤ) : ℤ) : ℝ) + Real.sqrt ((a ^ 2 + 4 : ℕ) : ℝ)) :=
    hsqrt.intCast_add (2 - (a : ℤ))
  have hdiv :
      Irrational ((((2 - (a : ℤ) : ℤ) : ℝ) + Real.sqrt ((a ^ 2 + 4 : ℕ) : ℝ)) / (2 : ℚ)) :=
    hadd.div_ratCast (by norm_num)
  convert hdiv using 1
  rw [fraenkelAlpha]
  push_cast
  ring

/-- For $a \ge 1$, $\beta_a$ is irrational. -/
theorem irrational_fraenkelBeta {a : ℕ} (ha : 1 ≤ a) : Irrational (fraenkelBeta a) := by
  rw [fraenkelBeta]
  exact (irrational_fraenkelAlpha ha).add_natCast a

/-- Shift identity $\lfloor m \beta_a \rfloor_+ = \lfloor m \alpha_a \rfloor_+ + a m$ for all
$a, m \in \mathbb{N}$. -/
theorem natSeq_fraenkelBeta (a m : ℕ) :
    natSeq (fraenkelBeta a) m = natSeq (fraenkelAlpha a) m + a * m := by
  rw [natSeq, natSeq, fraenkelBeta, mul_add]
  have hnn : 0 ≤ (m : ℝ) * fraenkelAlpha a :=
    mul_nonneg m.cast_nonneg (zero_le_one.trans (one_lt_fraenkelAlpha a).le)
  have hmul : (m : ℝ) * (a : ℝ) = ((a * m : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hmul, Nat.floor_add_natCast hnn]

/-- **Fraenkel's recursive mex characterization**: for every $a \ge 1$ and $m \in \mathbb{N}$,
$\lfloor m \alpha_a \rfloor_+$ is the classical minimum excludant $\mathrm{mex}_1$ of the first
$m$ lower and upper Fraenkel Beatty terms. -/
theorem natSeq_fraenkelAlpha_eq_mex {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    natSeq (fraenkelAlpha a) m =
      Nat.mexGap 1
        ((Finset.range m).image (natSeq (fraenkelAlpha a)) ∪
          (Finset.range m).image (natSeq (fraenkelBeta a))) := by
  symm
  rw [Nat.mexGap_one_eq_iff]
  have hrs := holderConjugate_fraenkel a
  have hr := irrational_fraenkelAlpha ha
  have hdisj := disjoint_natSeq_pos hrs hr
  have hmono_α := natSeq_strictMono hrs.lt
  have hmono_β := natSeq_strictMono hrs.symm.lt
  constructor
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, him, hi⟩
      exact him.ne (hmono_α.injective hi)
    · rintro ⟨i, him, hi⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [natSeq_zero] at hi
        have hm0 : 0 < m := him
        have hpos := natSeq_pos hrs.lt.le hm0
        omega
      · have hm0 : 0 < m := lt_trans hi0 him
        exact Set.disjoint_left.1 hdisj ⟨m, hm0, rfl⟩ ⟨i, hi0, hi⟩
  · intro k hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · left
      have hm0 : 0 < m := by
        by_contra h
        have hm : m = 0 := by omega
        rw [hm, natSeq_zero] at hk
        omega
      exact ⟨0, hm0, natSeq_zero _⟩
    · have hcov : k ∈ natSeq (fraenkelAlpha a) '' Set.Ioi 0 ∪
          natSeq (fraenkelBeta a) '' Set.Ioi 0 := by
        rw [natSeq_pos_union hrs hr]
        exact hk0
      rcases hcov with ⟨i, hi0, rfl⟩ | ⟨i, hi0, rfl⟩
      · left
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        push Not at hge
        have hle := hmono_α.monotone hge
        omega
      · right
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        push Not at hge
        have h1 : natSeq (fraenkelAlpha a) m ≤ natSeq (fraenkelAlpha a) i :=
          hmono_α.monotone hge
        have h2 : natSeq (fraenkelAlpha a) i ≤ natSeq (fraenkelBeta a) i := by
          rw [natSeq_fraenkelBeta]
          omega
        omega

end Fraenkel

/-!
## Concrete non-vacuity and sharpness witnesses
-/

section Examples

private lemma goldenRatio_bounds : (1.618 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 1.619 := by
  rw [Real.goldenRatio]
  have hlo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Explicit values of the lower classical Wythoff–Beatty sequence $\lfloor m \varphi \rfloor_+$
for $m = 0, \dots, 6$. -/
theorem natSeq_fraenkelAlpha_one_values :
    natSeq (fraenkelAlpha 1) 0 = 0 ∧
      natSeq (fraenkelAlpha 1) 1 = 1 ∧
      natSeq (fraenkelAlpha 1) 2 = 3 ∧
      natSeq (fraenkelAlpha 1) 3 = 4 ∧
      natSeq (fraenkelAlpha 1) 4 = 6 ∧
      natSeq (fraenkelAlpha 1) 5 = 8 ∧
      natSeq (fraenkelAlpha 1) 6 = 9 := by
  obtain ⟨hlo, hhi⟩ := goldenRatio_bounds
  have hα : fraenkelAlpha 1 = Real.goldenRatio := fraenkelAlpha_one
  have hfloor : ∀ (m n : ℕ), (n : ℝ) ≤ (m : ℝ) * Real.goldenRatio →
      (m : ℝ) * Real.goldenRatio < (n : ℝ) + 1 → natSeq (fraenkelAlpha 1) m = n := by
    intro m n h1 h2
    rw [natSeq, hα, Nat.floor_eq_iff (mul_nonneg m.cast_nonneg (by linarith))]
    exact ⟨h1, h2⟩
  refine ⟨natSeq_zero _, hfloor 1 1 (by norm_num; linarith) (by norm_num; linarith),
    hfloor 2 3 (by norm_num; linarith) (by norm_num; linarith),
    hfloor 3 4 (by norm_num; linarith) (by norm_num; linarith),
    hfloor 4 6 (by norm_num; linarith) (by norm_num; linarith),
    hfloor 5 8 (by norm_num; linarith) (by norm_num; linarith),
    hfloor 6 9 (by norm_num; linarith) (by norm_num; linarith)⟩

/-- Explicit values of `Beatty.index` for the golden ratio pair $(\varphi, \varphi^2)$. -/
theorem index_fraenkel_one_values :
    index (fraenkelAlpha 1) (fraenkelBeta 1) 0 = 0 ∧
      index (fraenkelAlpha 1) (fraenkelBeta 1) 1 = 1 ∧
      index (fraenkelAlpha 1) (fraenkelBeta 1) 2 = 1 ∧
      index (fraenkelAlpha 1) (fraenkelBeta 1) 3 = 2 ∧
      index (fraenkelAlpha 1) (fraenkelBeta 1) 5 = 2 := by
  have hrs := holderConjugate_fraenkel 1
  have hr := irrational_fraenkelAlpha (le_refl 1)
  obtain ⟨_, h1, h2, _, _, _, _⟩ := natSeq_fraenkelAlpha_one_values
  have hb1 : natSeq (fraenkelBeta 1) 1 = 2 := by rw [natSeq_fraenkelBeta, h1]
  have hb2 : natSeq (fraenkelBeta 1) 2 = 5 := by rw [natSeq_fraenkelBeta, h2]
  refine ⟨index_zero _ _, ?_, ?_, ?_, ?_⟩
  · simpa [h1] using index_natSeq_left hrs hr 1
  · simpa [hb1] using index_natSeq_right hrs hr 1
  · simpa [h2] using index_natSeq_left hrs hr 2
  · simpa [hb2] using index_natSeq_right hrs hr 2

/-- Concrete evaluation $\mathrm{mex}_2(\{0, 2, 3\}) = 5$ demonstrating a nontrivial $2$-gap
minimum excludant witness, alongside the non-membership/non-zero witnesses. -/
theorem mexGap_two_witness : Nat.mexGap 2 {0, 2, 3} = 5 := by
  rw [Nat.mexGap_eq_iff]
  constructor
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, by omega, by omega⟩
    · exact ⟨0, by simp, by omega, by omega⟩
    · exact ⟨2, by simp, by omega, by omega⟩
    · exact ⟨2, by simp, by omega, by omega⟩
    · exact ⟨3, by simp, by omega, by omega⟩

/-- Sharpness witness for `irrational_fraenkelAlpha`: at $a = 0$, $\alpha_0 = \beta_0 = 2$,
which is rational (so the hypothesis $1 \le a$ cannot be dropped). -/
theorem not_irrational_fraenkelAlpha_zero :
    fraenkelAlpha 0 = 2 ∧ ¬ Irrational (fraenkelAlpha 0) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h : fraenkelAlpha 0 = 2 := by
    rw [fraenkelAlpha]
    norm_num [h4]
  exact ⟨h, h ▸ by simp⟩

end Examples

end Beatty
