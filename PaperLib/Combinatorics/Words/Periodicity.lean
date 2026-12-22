/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Equations.PowerEquation

/-!
# Minimal Word Periodicity, Almost-Periodicity, and Partial-Word Periodicity

This module extends `List.HasWordPeriod` and the Fine–Wilf theorem (`List.HasWordPeriod.gcd`)
from `PaperLib.GroupTheory.Equations.PowerEquation` with:

1. **Strict, almost, and minimal periodicity**: `List.HasStrictPeriod`, `List.HasAlmostPeriod`,
   `List.IsMinimalPeriodic`, and `List.IsAlmostMinimalPeriodic`, together with the canonical
   self-extension characterization for `l ≤ w.length < 2 * l`.
2. **Berstel–Boasson partial-word periodicity**: `List.HasWordPeriod.berstel_boasson`, showing over
   any alphabet `α` that if `0 < l₂ ≤ l₁`, `l₁ + l₂ ≤ w.length`, `w.HasWordPeriod l₁`,
   `k < w.length`, and `(w.set k a).HasWordPeriod l₂`, then
   `∃ b : α, (w.set k b).HasStrictPeriod (Nat.gcd l₁ l₂)` (and when `l₂ < l₁`, `b = a` works
   directly via `List.HasWordPeriod.hasStrictPeriod_gcd_set_of_lt`).
3. **Single-letter modification non-periodicity**: `List.not_isMinimalPeriodic_set_of_ne` and
   `List.HasWordPeriod.not_hasWordPeriod_slice_set`.
4. **Witnesses**: concrete binary witnesses on `Fin 2` illustrating minimal strict periodicity,
   almost minimal periodicity, failure of smaller minimal periods, and Berstel–Boasson length-bound
   sharpness (`List.exists_periodicity_witness_fin_two`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `List.HasStrictPeriod`: strict word period length (`0 < l`, `2 * l ≤ w.length`,
  `w.HasWordPeriod l`).
- `List.HasAlmostPeriod`: almost word period length (`0 < l`, `w.length < 2 * l`,
  `w.HasWordPeriod l`).
- `List.IsMinimalPeriodic`: minimal strict period length `l`.
- `List.IsAlmostMinimalPeriodic`: almost minimal period length `l`, admitting a length
  `2 * l - w.length` suffix extending `w` to a minimally `l`-periodic word.

## Main results

- `List.isMinimalPeriodic_iff_forall_not_hasStrictPeriod`, `List.IsMinimalPeriodic.hasWordPeriod`,
  `List.IsMinimalPeriodic.pos`, `List.IsMinimalPeriodic.two_mul_le_length`: basic properties and
  strict-period minimality equivalence.
- `List.IsAlmostMinimalPeriodic.hasWordPeriod`,
  `List.isAlmostMinimalPeriodic_iff_canonical_of_le`: period restriction and canonical
  self-extension characterization for `l ≤ w.length < 2 * l`.
- `List.HasWordPeriod.gcd_strict`: Fine–Wilf periodicity strengthened to `List.HasStrictPeriod`.
- `List.HasWordPeriod.hasStrictPeriod_gcd_set_of_lt`, `List.HasWordPeriod.berstel_boasson`: the
  Berstel–Boasson partial-word periodicity theorem for single-letter substitutions.
- `List.not_isMinimalPeriodic_set_of_ne`, `List.HasWordPeriod.not_hasWordPeriod_slice_set`:
  non-periodicity preservation under single-letter modifications on words and contiguous factors.
- `List.exists_periodicity_witness_fin_two`: concrete binary periodicity and sharpness witnesses.

## References

- N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*, Proc. Amer. Math. Soc.
  **16** (1965), no. 1, 109–114, `doi:10.1090/s0002-9939-1965-0174934-9`.
- J. Berstel and L. Boasson, *Partial words and a theorem of Fine and Wilf*, Theor. Comput. Sci.
  **218** (1999), no. 1, 135–141, `doi:10.1016/s0304-3975(98)00255-2`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, `doi:10.1017/cbo9780511546563`.
* Debra Boutin, Victoria Horan Goliber, Mikko Pelto, *Identifying Codes on Directed De Bruijn
  Graphs*, arXiv:1412.5842 (2014) (source licensed under CC0 1.0).

## Tags

combinatorics on words, periodicity, Fine–Wilf theorem, partial words, Berstel–Boasson theorem
-/

public section

namespace List

section PeriodicityDefs

variable {α : Type*}

/-- A finite word `w : List α` has *strict period length* `l` if `0 < l`, `2 * l ≤ w.length`,
and `w.HasWordPeriod l`. -/
@[expose] def HasStrictPeriod (l : ℕ) (w : List α) : Prop :=
  0 < l ∧ 2 * l ≤ w.length ∧ w.HasWordPeriod l

/-- Definitional unfolding of `List.HasStrictPeriod`. -/
lemma hasStrictPeriod_def (l : ℕ) (w : List α) :
    w.HasStrictPeriod l = (0 < l ∧ 2 * l ≤ w.length ∧ w.HasWordPeriod l) := rfl

/-- Characterization of `List.HasStrictPeriod`. -/
@[simp, grind =]
theorem hasStrictPeriod_iff {l : ℕ} {w : List α} :
    w.HasStrictPeriod l ↔ 0 < l ∧ 2 * l ≤ w.length ∧ w.HasWordPeriod l := Iff.rfl

/-- A finite word `w : List α` has *almost period length* `l` if `0 < l`, `w.length < 2 * l`,
and `w.HasWordPeriod l`. -/
@[expose] def HasAlmostPeriod (l : ℕ) (w : List α) : Prop :=
  0 < l ∧ w.length < 2 * l ∧ w.HasWordPeriod l

/-- Definitional unfolding of `List.HasAlmostPeriod`. -/
lemma hasAlmostPeriod_def (l : ℕ) (w : List α) :
    w.HasAlmostPeriod l = (0 < l ∧ w.length < 2 * l ∧ w.HasWordPeriod l) := rfl

/-- Characterization of `List.HasAlmostPeriod`. -/
@[simp, grind =]
theorem hasAlmostPeriod_iff {l : ℕ} {w : List α} :
    w.HasAlmostPeriod l ↔ 0 < l ∧ w.length < 2 * l ∧ w.HasWordPeriod l := Iff.rfl

/-- A finite word `w : List α` is *minimally `l`-periodic* if `w` has strict period length `l`
and no positive period strictly smaller than `l`. -/
@[expose] def IsMinimalPeriodic (l : ℕ) (w : List α) : Prop :=
  w.HasStrictPeriod l ∧ ∀ k, 0 < k → k < l → ¬ w.HasWordPeriod k

/-- Definitional unfolding of `List.IsMinimalPeriodic`. -/
lemma isMinimalPeriodic_def (l : ℕ) (w : List α) :
    w.IsMinimalPeriodic l =
      (w.HasStrictPeriod l ∧ ∀ k, 0 < k → k < l → ¬ w.HasWordPeriod k) := rfl

/-- Characterization of `List.IsMinimalPeriodic`. -/
@[grind =]
theorem isMinimalPeriodic_iff {l : ℕ} {w : List α} :
    w.IsMinimalPeriodic l ↔ w.HasStrictPeriod l ∧ ∀ k, 0 < k → k < l → ¬ w.HasWordPeriod k :=
  Iff.rfl

/-- Extracting `HasWordPeriod l` from `IsMinimalPeriodic l w`. -/
theorem IsMinimalPeriodic.hasWordPeriod {l : ℕ} {w : List α} (h : w.IsMinimalPeriodic l) :
    w.HasWordPeriod l :=
  h.1.2.2

/-- Extracting `0 < l` from `IsMinimalPeriodic l w`. -/
theorem IsMinimalPeriodic.pos {l : ℕ} {w : List α} (h : w.IsMinimalPeriodic l) : 0 < l :=
  h.1.1

/-- Extracting `2 * l ≤ w.length` from `IsMinimalPeriodic l w`. -/
theorem IsMinimalPeriodic.two_mul_le_length {l : ℕ} {w : List α} (h : w.IsMinimalPeriodic l) :
    2 * l ≤ w.length :=
  h.1.2.1

/-- Minimality with respect to `HasWordPeriod` is equivalent to minimality with respect to
`HasStrictPeriod` when `w.HasStrictPeriod l`. -/
theorem isMinimalPeriodic_iff_forall_not_hasStrictPeriod {l : ℕ} {w : List α} :
    w.IsMinimalPeriodic l ↔ w.HasStrictPeriod l ∧ ∀ k, 0 < k → k < l → ¬ w.HasStrictPeriod k := by
  refine and_congr_right fun hl ↦ forall₃_congr fun k hk hkl ↦ ?_
  have h2k : 2 * k ≤ w.length := by have := hl.2.1; omega
  simp only [hasStrictPeriod_iff, hk, h2k, true_and]

/-- A finite word `w : List α` is *almost minimally `l`-periodic* if `0 < l`, `w.length < 2 * l`,
and there exists `w' : List α` of length `2 * l - w.length` such that `w ++ w'` is minimally
`l`-periodic. -/
@[expose] def IsAlmostMinimalPeriodic (l : ℕ) (w : List α) : Prop :=
  0 < l ∧ w.length < 2 * l ∧
    ∃ w' : List α, w'.length = 2 * l - w.length ∧ (w ++ w').IsMinimalPeriodic l

/-- Definitional unfolding of `List.IsAlmostMinimalPeriodic`. -/
lemma isAlmostMinimalPeriodic_def (l : ℕ) (w : List α) :
    w.IsAlmostMinimalPeriodic l =
      (0 < l ∧ w.length < 2 * l ∧
        ∃ w' : List α, w'.length = 2 * l - w.length ∧ (w ++ w').IsMinimalPeriodic l) := rfl

/-- Characterization of `List.IsAlmostMinimalPeriodic`. -/
@[grind =]
theorem isAlmostMinimalPeriodic_iff {l : ℕ} {w : List α} :
    w.IsAlmostMinimalPeriodic l ↔
      0 < l ∧ w.length < 2 * l ∧
        ∃ w' : List α, w'.length = 2 * l - w.length ∧ (w ++ w').IsMinimalPeriodic l :=
  Iff.rfl

/-- Every almost minimally `l`-periodic word has word period `l`. -/
theorem IsAlmostMinimalPeriodic.hasWordPeriod {l : ℕ} {w : List α}
    (h : w.IsAlmostMinimalPeriodic l) : w.HasWordPeriod l := by
  rcases h with ⟨_, _, w', _, hmin⟩
  exact hmin.hasWordPeriod.of_prefix (prefix_append w w')

/-- When `l ≤ w.length < 2 * l`, any extension `w ++ w'` of length `2 * l` with period `l` forces
`w' = (w.take l).drop (w.length - l)`, giving a quantifier-free characterization of
`IsAlmostMinimalPeriodic`. -/
theorem isAlmostMinimalPeriodic_iff_canonical_of_le {l : ℕ} {w : List α}
    (hlw : l ≤ w.length) (hlt : w.length < 2 * l) :
    w.IsAlmostMinimalPeriodic l ↔
      0 < l ∧ w.HasWordPeriod l ∧ (w ++ (w.take l).drop (w.length - l)).IsMinimalPeriodic l := by
  have hlen_ext : ((w.take l).drop (w.length - l)).length = 2 * l - w.length := by
    rw [length_drop, length_take_of_le hlw]
    omega
  constructor
  · rintro ⟨hl, _, w', hw'len, hmin⟩
    have hwper : w.HasWordPeriod l := hmin.hasWordPeriod.of_prefix (prefix_append w w')
    refine ⟨hl, hwper, ?_⟩
    -- Identify `w'` entrywise with `(w.take l).drop (w.length - l)` via period `l`.
    have hweq : w' = (w.take l).drop (w.length - l) := by
      refine ext_getElem (hw'len.trans hlen_ext.symm) fun j hj1 hj2 ↦ ?_
      have hper := (hasWordPeriod_iff.mp hmin.hasWordPeriod) (w.length - l + j)
        (by simp only [length_append]; omega)
      have hleft : (w ++ w')[w.length - l + j]'(by simp only [length_append]; omega) =
          w[w.length - l + j]'(by omega) := getElem_append_left (by omega)
      have hright : (w ++ w')[w.length - l + j + l]'(by simp only [length_append]; omega) =
          w'[j]'hj1 := by
        have hidx : w.length - l + j + l = w.length + j := by omega
        simp only [hidx]
        rw [getElem_append_right (Nat.le_add_right w.length j)]
        simp only [Nat.add_sub_cancel_left]
      have hcanon : ((w.take l).drop (w.length - l))[j]'hj2 =
          w[w.length - l + j]'(by omega) := by
        rw [getElem_drop, getElem_take]
      exact hright.symm.trans (hper.trans (hleft.trans hcanon.symm))
    rwa [← hweq]
  · rintro ⟨hl, _, hmin⟩
    exact ⟨hl, hlt, (w.take l).drop (w.length - l), hlen_ext, hmin⟩

end PeriodicityDefs

section FineWilfAndBerstelBoasson

variable {α : Type*}

/-- Fine–Wilf periodicity strengthened to `HasStrictPeriod`: if `0 < l₂ < l₁` and
`l₁ + l₂ - Nat.gcd l₁ l₂ ≤ w.length`, then word periods `l₁` and `l₂` yield strict period
`Nat.gcd l₁ l₂`. -/
theorem HasWordPeriod.gcd_strict {l₁ l₂ : ℕ} {w : List α} (hl₂ : 0 < l₂) (hlt : l₂ < l₁)
    (hw₁ : w.HasWordPeriod l₁) (hw₂ : w.HasWordPeriod l₂)
    (hlen : l₁ + l₂ - Nat.gcd l₁ l₂ ≤ w.length) :
    w.HasStrictPeriod (Nat.gcd l₁ l₂) := by
  have hl₁ : 0 < l₁ := lt_trans hl₂ hlt
  set g := Nat.gcd l₁ l₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₂ hl₁
  have hg₁ : g ∣ l₁ := Nat.gcd_dvd_left l₁ l₂
  have hg₂ : g ∣ l₂ := Nat.gcd_dvd_right l₁ l₂
  have hg_le₂ : g ≤ l₂ := Nat.le_of_dvd hl₂ hg₂
  have h2g_le₁ : 2 * g ≤ l₁ := by
    obtain ⟨m, hm⟩ := hg₁
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp only [mul_zero] at hm; omega
      · have : l₁ ≤ l₂ := by simpa only [hm, Nat.zero_add, mul_one] using hg_le₂
        omega
      · omega
    rw [hm, mul_comm g m]
    exact Nat.mul_le_mul_right g hm2
  refine ⟨hg_pos, by omega, hw₁.gcd hl₁ hl₂ hw₂ hlen⟩

private lemma exists_witness_residue_step {l₁ l₂ n : ℕ} (hl₂ : 0 < l₂) (hlt : l₂ < l₁)
    (hlen : l₁ + l₂ ≤ n) (k : ℕ) :
    ∃ r₀ : ℕ, r₀ < l₂ ∧ ∀ r : ℕ, r < l₂ → r ≠ r₀ →
      ∃ i : ℕ, i + l₁ < n ∧ i % l₂ = r ∧ i ≠ k ∧ i + l₁ ≠ k := by
  by_cases hkn : k < n - l₁
  · by_cases hkl : l₁ ≤ k
    · refine ⟨(k - l₁) % l₂, Nat.mod_lt _ hl₂, fun r hr hne ↦ ?_⟩
      by_cases hrk : r = k % l₂
      · refine ⟨k - l₂, by omega, ?_, by omega, by omega⟩
        have hsub : k = (k - l₂) + l₂ := (Nat.sub_add_cancel (by omega : l₂ ≤ k)).symm
        conv_rhs => rw [hrk, hsub, Nat.add_mod_right]
      · refine ⟨r, by omega, Nat.mod_eq_of_lt hr, ?_, ?_⟩
        · intro heq; subst heq; exact hrk (Nat.mod_eq_of_lt hr).symm
        · intro heq; exact hne (by rw [← Nat.mod_eq_of_lt hr, show r = k - l₁ by omega])
    · refine ⟨k % l₂, Nat.mod_lt _ hl₂, fun r hr hne ↦
        ⟨r, by omega, Nat.mod_eq_of_lt hr, ?_, by omega⟩⟩
      intro heq; subst heq; exact hne (Nat.mod_eq_of_lt hr).symm
  · by_cases hkl : l₁ ≤ k
    · refine ⟨(k - l₁) % l₂, Nat.mod_lt _ hl₂, fun r hr hne ↦
        ⟨r, by omega, Nat.mod_eq_of_lt hr, by omega, ?_⟩⟩
      intro heq; exact hne (by rw [← Nat.mod_eq_of_lt hr, show r = k - l₁ by omega])
    · exact ⟨0, hl₂, fun r hr _ ↦ ⟨r, by omega, Nat.mod_eq_of_lt hr, by omega, by omega⟩⟩

private lemma berstel_boasson_orbit_const {l₁ l₂ r₀ : ℕ} (hl₂ : 0 < l₂) (hlt : l₂ < l₁)
    (hr₀ : r₀ < l₂) (f : ℕ → α)
    (hf_step_ne : ∀ r : ℕ, r < l₂ → r ≠ r₀ → f ((r + l₁) % l₂) = f r) :
    ∀ t : ℕ, 1 ≤ t → t ≤ l₂ / Nat.gcd l₁ l₂ → f ((r₀ + t * l₁) % l₂) = f r₀ := by
  intro t ht1 htm
  have hl₁_pos : 0 < l₁ := lt_trans hl₂ hlt
  set g := Nat.gcd l₁ l₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₂ hl₁_pos
  have hg₁ : g ∣ l₁ := Nat.gcd_dvd_left l₁ l₂
  have hg₂ : g ∣ l₂ := Nat.gcd_dvd_right l₁ l₂
  set m := l₂ / g
  have hm_mul : m * g = l₂ := Nat.div_mul_cancel hg₂
  have hcop : Nat.Coprime (l₁ / g) m := Nat.coprime_div_gcd_div_gcd hg_pos
  have hl₁_eq : l₁ = (l₁ / g) * g := (Nat.div_mul_cancel hg₁).symm
  have hcyc_back : (r₀ + m * l₁) % l₂ = r₀ := by
    have hdvd_ml₁ : l₂ ∣ m * l₁ := by
      rw [hl₁_eq, ← mul_assoc, mul_comm m (l₁ / g), mul_assoc, hm_mul]
      exact dvd_mul_left l₂ (l₁ / g)
    obtain ⟨q, hq⟩ := hdvd_ml₁
    rw [hq, mul_comm l₂ q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
  have hstep_all : ∀ s : ℕ, s ≤ m - t → f ((r₀ + (m - s) * l₁) % l₂) = f r₀ := by
    intro s hs
    induction s with
    | zero => rw [Nat.sub_zero, hcyc_back]
    | succ s ih =>
      have hgt_0 : 0 < m - (s + 1) := by omega
      have hne_r0 : (r₀ + (m - (s + 1)) * l₁) % l₂ ≠ r₀ := by
        intro heq
        have hdvd_tl₁ : l₂ ∣ (m - (s + 1)) * l₁ := by
          have hmod : (r₀ + (m - (s + 1)) * l₁) % l₂ = r₀ % l₂ :=
            heq.trans (Nat.mod_eq_of_lt hr₀).symm
          have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right r₀ _)).mp hmod.symm
          simpa only [Nat.add_sub_cancel_left] using hd
        have hm_dvd : m ∣ (m - (s + 1)) * (l₁ / g) := by
          rw [← hm_mul, hl₁_eq, ← mul_assoc] at hdvd_tl₁
          exact (Nat.mul_dvd_mul_iff_right hg_pos).mp hdvd_tl₁
        have hm_dvd_t : m ∣ m - (s + 1) := hcop.symm.dvd_of_dvd_mul_right hm_dvd
        have := Nat.le_of_dvd hgt_0 hm_dvd_t
        omega
      have hnext_eq := hf_step_ne ((r₀ + (m - (s + 1)) * l₁) % l₂) (Nat.mod_lt _ hl₂) hne_r0
      have hmod_next : ((r₀ + (m - (s + 1)) * l₁) % l₂ + l₁) % l₂ =
          (r₀ + (m - s) * l₁) % l₂ := by
        have hsub : m - s = m - (s + 1) + 1 := by omega
        rw [hsub, Nat.add_one_mul, ← add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod_next] at hnext_eq
      exact hnext_eq.symm.trans (ih (by omega))
  have hres := hstep_all (m - t) le_rfl
  rwa [Nat.sub_sub_self htm] at hres

private lemma berstel_boasson_lt {l₁ l₂ : ℕ} {w : List α} (hl₂ : 0 < l₂) (hlt : l₂ < l₁)
    (hlen : l₁ + l₂ ≤ w.length) (hw₁ : w.HasWordPeriod l₁) {k : ℕ} (hk : k < w.length) {a : α}
    (hw₂ : (w.set k a).HasWordPeriod l₂) :
    (w.set k a).HasStrictPeriod (Nat.gcd l₁ l₂) := by
  let n := w.length
  let u := w.set k a
  have hu_len : u.length = n := length_set
  have hu_per : u.HasWordPeriod l₂ := hw₂
  -- Step 1: Represent `u` via its residue map `f` mod `l₂` and establish `l₁`-steps away from `r₀`.
  obtain ⟨r₀, hr₀, hres⟩ := exists_witness_residue_step hl₂ hlt hlen k
  let f : ℕ → α := fun r ↦ u[r % l₂]'(by have := Nat.mod_lt r hl₂; omega)
  have hf_eq_u : ∀ i : ℕ, (hi : i < n) → u[i] = f i := fun i hi ↦ by
    simpa only [f, hu_len] using hu_per.getElem_eq_getElem_mod hl₂ i (hu_len.symm ▸ hi)
  have hf_eq_w {j : ℕ} (hj : j < n) (hjk : j ≠ k) : f (j % l₂) = w[j]'hj := by
    have hget : u[j]'(hu_len.symm ▸ hj) = w[j]'hj :=
      getElem_set_ne (Ne.symm hjk) (hu_len.symm ▸ hj)
    simpa only [f, Nat.mod_mod] using (hf_eq_u j hj).symm.trans hget
  have hf_step_ne : ∀ r : ℕ, r < l₂ → r ≠ r₀ → f ((r + l₁) % l₂) = f r := by
    intro r hr hne
    obtain ⟨i, hi_len, hi_mod, hi_k, hi1_k⟩ := hres r hr hne
    have hmod' : (i + l₁) % l₂ = (r + l₁) % l₂ := by
      calc (i + l₁) % l₂ = (i % l₂ + l₁ % l₂) % l₂ := Nat.add_mod i l₁ l₂
        _ = (r % l₂ + l₁ % l₂) % l₂ := by rw [hi_mod, Nat.mod_eq_of_lt hr]
        _ = (r + l₁) % l₂ := (Nat.add_mod r l₁ l₂).symm
    have h1 : f r = w[i]'(by omega) := by
      rw [← hi_mod]
      exact hf_eq_w (by omega) hi_k
    have h2 : f ((r + l₁) % l₂) = w[i + l₁]'hi_len := by
      rw [← hmod']
      exact hf_eq_w hi_len hi1_k
    rw [h2, h1]
    exact (hasWordPeriod_iff.mp hw₁) i hi_len
  -- Step 2: Close the missing transition `r₀ ↦ (r₀ + l₁) % l₂` around its cyclic orbit.
  have hl₁_pos : 0 < l₁ := lt_trans hl₂ hlt
  have hdown := berstel_boasson_orbit_const hl₂ hlt hr₀ f hf_step_ne
  have hf_all : ∀ r : ℕ, r < l₂ → f ((r + l₁) % l₂) = f r := by
    intro r hr
    by_cases hr_r0 : r = r₀
    · subst hr_r0
      have hm_pos : 1 ≤ l₂ / Nat.gcd l₁ l₂ :=
        Nat.div_pos (Nat.le_of_dvd hl₂ (Nat.gcd_dvd_right l₁ l₂))
          (Nat.gcd_pos_of_pos_left l₂ hl₁_pos)
      simpa only [one_mul] using hdown 1 le_rfl hm_pos
    · exact hf_step_ne r hr hr_r0
  -- Step 3: Lift invariance of `f` under `+ l₁ (mod l₂)` to `u.HasWordPeriod l₁`.
  have hu_per₁ : u.HasWordPeriod l₁ := by
    rw [hasWordPeriod_iff]
    intro i hi
    rw [hu_len] at hi
    rw [hf_eq_u (i + l₁) hi, hf_eq_u i (by omega)]
    have hmod_l₁ : (i + l₁) % l₂ = ((i % l₂) + l₁) % l₂ := by
      calc (i + l₁) % l₂ = (i % l₂ + l₁ % l₂) % l₂ := Nat.add_mod i l₁ l₂
        _ = (i % l₂ % l₂ + l₁ % l₂) % l₂ := by rw [Nat.mod_mod]
        _ = ((i % l₂) + l₁) % l₂ := (Nat.add_mod (i % l₂) l₁ l₂).symm
    have hstep := hf_all (i % l₂) (Nat.mod_lt i hl₂)
    have hf1 : f i = f (i % l₂) := by simp only [f, Nat.mod_mod]
    have hf2 : f (i + l₁) = f ((i % l₂ + l₁) % l₂) := by simp only [f, hmod_l₁, Nat.mod_mod]
    rw [hf2, hf1]
    exact hstep
  -- Step 4: Combine periods `l₁` and `l₂` via Fine–Wilf strict periodicity.
  have hlen_u : l₁ + l₂ - Nat.gcd l₁ l₂ ≤ u.length := by
    rw [hu_len]
    have : 1 ≤ Nat.gcd l₁ l₂ := Nat.gcd_pos_of_pos_left l₂ hl₁_pos
    omega
  exact HasWordPeriod.gcd_strict hl₂ hlt hu_per₁ hu_per hlen_u

/-- **Berstel–Boasson partial-word periodicity theorem** (over an arbitrary alphabet `α`):
if `0 < l₂ < l₁`, `l₁ + l₂ ≤ w.length`, `w.HasWordPeriod l₁`, `k < w.length`, and
`(w.set k a).HasWordPeriod l₂`, then `(w.set k a).HasStrictPeriod (Nat.gcd l₁ l₂)`. -/
theorem HasWordPeriod.hasStrictPeriod_gcd_set_of_lt {l₁ l₂ : ℕ} {w : List α}
    (hl₂ : 0 < l₂) (hlt : l₂ < l₁) (hlen : l₁ + l₂ ≤ w.length)
    (hw₁ : w.HasWordPeriod l₁) {k : ℕ} (hk : k < w.length) {a : α}
    (hw₂ : (w.set k a).HasWordPeriod l₂) :
    (w.set k a).HasStrictPeriod (Nat.gcd l₁ l₂) :=
  berstel_boasson_lt hl₂ hlt hlen hw₁ hk hw₂

/-- **Berstel–Boasson partial-word periodicity theorem**:
if `0 < l₂ ≤ l₁`, `l₁ + l₂ ≤ w.length`, `w.HasWordPeriod l₁`, `k < w.length`, and
`(w.set k a).HasWordPeriod l₂`, then there exists `b : α` such that
`(w.set k b).HasStrictPeriod (Nat.gcd l₁ l₂)`. -/
theorem HasWordPeriod.berstel_boasson {l₁ l₂ : ℕ} {w : List α}
    (hl₂ : 0 < l₂) (hle : l₂ ≤ l₁) (hlen : l₁ + l₂ ≤ w.length)
    (hw₁ : w.HasWordPeriod l₁) {k : ℕ} (hk : k < w.length) {a : α}
    (hw₂ : (w.set k a).HasWordPeriod l₂) :
    ∃ b : α, (w.set k b).HasStrictPeriod (Nat.gcd l₁ l₂) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · refine ⟨w[k]'hk, ?_⟩
    rw [Nat.gcd_self]
    have hset : w.set k (w[k]'hk) = w := by
      apply ext_getElem length_set
      intro j hj _
      by_cases hjk : j = k
      · subst hjk; simp only [getElem_set_self]
      · exact getElem_set_ne (Ne.symm hjk) _
    rw [hset]
    exact ⟨hl₂, by omega, hw₁⟩
  · exact ⟨a, berstel_boasson_lt hl₂ hlt hlen hw₁ hk hw₂⟩

end FineWilfAndBerstelBoasson

section NonPeriodicityModifications

variable {α : Type*}

private lemma not_hasWordPeriod_set_of_ne_aux {l₁ l₂ : ℕ} {w : List α}
    (hl₁ : 0 < l₁) (hw₁ : w.HasWordPeriod l₁)
    {k : ℕ} (hk : k < w.length) (hk_side : k + l₁ < w.length ∨ l₁ ≤ k)
    {a : α} (ha : a ≠ w[k]'hk) (hl₂ : 0 < l₂) (hle : l₂ ≤ l₁)
    (hlen : l₁ + l₂ ≤ w.length) (hw₂ : (w.set k a).HasWordPeriod l₂) : False := by
  -- Step 1: Apply Berstel–Boasson to obtain a `gcd l₁ l₂`-periodic modification `w.set k b`.
  obtain ⟨b, hb⟩ := hw₁.berstel_boasson hl₂ hle hlen hk hw₂
  set g := Nat.gcd l₁ l₂
  have hg₁ : g ∣ l₁ := Nat.gcd_dvd_left l₁ l₂
  have hg₂ : g ∣ l₂ := Nat.gcd_dvd_right l₁ l₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₂ hl₁
  have hw_mod_eq {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
      (hik : k ≠ i) (hjk : k ≠ j) (hmod : i % g = j % g) : w[i]'hi = w[j]'hj := by
    have hm1 := hb.2.2.getElem_eq_getElem_mod hg_pos i (by rw [length_set]; exact hi)
    have hm2 := hb.2.2.getElem_eq_getElem_mod hg_pos j (by rw [length_set]; exact hj)
    have hbeq : (w.set k b)[i]'(by rw [length_set]; exact hi) =
        (w.set k b)[j]'(by rw [length_set]; exact hj) := by
      rw [hm1, hm2]; congr 1
    have hset1 : (w.set k b)[i]'(by rw [length_set]; exact hi) = w[i]'hi :=
      getElem_set_ne hik (by rw [length_set]; exact hi)
    have hset2 : (w.set k b)[j]'(by rw [length_set]; exact hj) = w[j]'hj :=
      getElem_set_ne hjk (by rw [length_set]; exact hj)
    exact hset1.symm.trans (hbeq.trans hset2)
  -- Step 2: Chain `w[k] = w[k ± l₁] = w[k ± l₂] = a` on the in-bounds side of `k`.
  rcases hk_side with hright | hleft
  · have hlt2 : k + l₂ < w.length := by omega
    have hw_k1 : w[k]'hk = w[k + l₁]'hright := ((hasWordPeriod_iff.mp hw₁) k hright).symm
    have hmod : (k + l₁) % g = (k + l₂) % g := by
      obtain ⟨q₁, hq₁⟩ := hg₁
      obtain ⟨q₂, hq₂⟩ := hg₂
      rw [hq₁, hq₂, mul_comm g q₁, mul_comm g q₂, Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right]
    have hw_12 : w[k + l₁]'hright = w[k + l₂]'hlt2 :=
      hw_mod_eq hright hlt2 (by omega) (by omega) hmod
    have ha_eq : w[k + l₂]'hlt2 = a := by
      have h2 := (hasWordPeriod_iff.mp hw₂) k (by rw [length_set]; exact hlt2)
      have hs1 : (w.set k a)[k + l₂]'(by rw [length_set]; exact hlt2) = w[k + l₂]'hlt2 :=
        getElem_set_ne (by omega) (by rw [length_set]; exact hlt2)
      have hs2 : (w.set k a)[k]'(by rw [length_set]; exact hk) = a :=
        getElem_set_self (by rw [length_set]; exact hk)
      exact hs1.symm.trans (h2.trans hs2)
    exact ha (ha_eq.symm.trans (hw_12.symm.trans hw_k1.symm))
  · have hsub1 : (k - l₁) + l₁ = k := Nat.sub_add_cancel hleft
    have hsub2 : (k - l₂) + l₂ = k := Nat.sub_add_cancel (le_trans hle hleft)
    have hw_k1 : w[k]'hk = w[k - l₁]'(by omega) := by
      simpa only [hsub1] using (hasWordPeriod_iff.mp hw₁) (k - l₁) (by omega)
    have hmod : (k - l₁) % g = (k - l₂) % g := by
      obtain ⟨q₁, hq₁⟩ := hg₁
      obtain ⟨q₂, hq₂⟩ := hg₂
      have heq_add : (k - l₁) + q₁ * g = (k - l₂) + q₂ * g := by
        rw [mul_comm q₁ g, mul_comm q₂ g, ← hq₁, ← hq₂, hsub1, hsub2]
      have h1 : (k - l₁) % g = ((k - l₁) + q₁ * g) % g := (Nat.add_mul_mod_self_right _ _ _).symm
      have h2 : (k - l₂) % g = ((k - l₂) + q₂ * g) % g := (Nat.add_mul_mod_self_right _ _ _).symm
      rw [h1, heq_add, h2]
    have hw_12 : w[k - l₁]'(by omega) = w[k - l₂]'(by omega) :=
      hw_mod_eq (by omega) (by omega) (by omega) (by omega) hmod
    have ha_eq : w[k - l₂]'(by omega) = a := by
      have h2 := (hasWordPeriod_iff.mp hw₂) (k - l₂) (by rw [length_set]; omega)
      have hs1 : (w.set k a)[(k - l₂) + l₂]'(by rw [length_set]; omega) = a := by
        simp only [hsub2]
        exact getElem_set_self (by rw [length_set]; exact hk)
      have hs2 : (w.set k a)[k - l₂]'(by rw [length_set]; omega) = w[k - l₂]'(by omega) :=
        getElem_set_ne (by omega) (by rw [length_set]; omega)
      exact hs2.symm.trans (h2.symm.trans hs1)
    exact ha (ha_eq.symm.trans (hw_12.symm.trans hw_k1.symm))

/-- Replacing a single letter `w[k]` of a minimally `l₁`-periodic or almost `l₁`-periodic word
`w` with a distinct letter `a ≠ w[k]` cannot yield a minimally `l₂`-periodic word when
`k + l₁ < w.length ∨ l₁ ≤ k`, `0 < l₂ ≤ l₁`, and `l₁ + l₂ ≤ w.length`. -/
theorem not_isMinimalPeriodic_set_of_ne {l₁ l₂ : ℕ} {w : List α}
    (hw : w.IsMinimalPeriodic l₁ ∨ w.IsAlmostMinimalPeriodic l₁)
    {k : ℕ} (hk : k < w.length) (hk_side : k + l₁ < w.length ∨ l₁ ≤ k)
    {a : α} (ha : a ≠ w[k]'hk) (hl₂ : 0 < l₂)
    (hle : l₂ ≤ l₁) (hlen : l₁ + l₂ ≤ w.length) :
    ¬ (w.set k a).IsMinimalPeriodic l₂ := fun hmin ↦
  not_hasWordPeriod_set_of_ne_aux (lt_of_lt_of_le hl₂ hle)
    (hw.elim IsMinimalPeriodic.hasWordPeriod IsAlmostMinimalPeriodic.hasWordPeriod)
    hk hk_side ha hl₂ hle hlen hmin.hasWordPeriod

/-- Factor form of non-periodicity under a single-letter substitution: if `w` has period `l₁`
with `0 < l₁`, `i ≤ k ≤ j < w.length` with `i + l₁ ≤ k ∨ k + l₁ ≤ j`, `a ≠ w[k]`, and
`0 < l₂ ≤ l₁` with `l₁ + l₂ ≤ j - i + 1`, then the slice
`((w.set k a).drop i).take (j - i + 1)` cannot have word period `l₂`. -/
theorem HasWordPeriod.not_hasWordPeriod_slice_set {l₁ l₂ : ℕ} {w : List α}
    (hl₁ : 0 < l₁) (hw : w.HasWordPeriod l₁)
    {i j k : ℕ} (hik : i ≤ k) (hkj : k ≤ j) (hj : j < w.length)
    (hk_side : i + l₁ ≤ k ∨ k + l₁ ≤ j) {a : α} (ha : a ≠ w[k]'(by omega))
    (hl₂ : 0 < l₂) (hle : l₂ ≤ l₁) (hlen : l₁ + l₂ ≤ j - i + 1) :
    ¬ (((w.set k a).drop i).take (j - i + 1)).HasWordPeriod l₂ := by
  intro hslice
  -- Step 1: Rewrite the modified slice as `u.set (k - i) a`.
  let u := (w.drop i).take (j - i + 1)
  have hu_len : u.length = j - i + 1 := by
    rw [length_take, length_drop]; omega
  have hu_per : u.HasWordPeriod l₁ := (hw.drop i).take (j - i + 1)
  have hset_eq : ((w.set k a).drop i).take (j - i + 1) = u.set (k - i) a := by
    refine ext_getElem ?_ fun t ht1 ht2 ↦ ?_
    · rw [length_set, hu_len, length_take, length_drop, length_set]; omega
    · rw [getElem_take, getElem_drop]
      have ht_lt : t < j - i + 1 := by rw [length_set, hu_len] at ht2; exact ht2
      by_cases htk : t = k - i
      · have hadd : i + t = k := by omega
        have hs1 : (w.set k a)[i + t]'(by rw [length_set]; omega) = a := by
          simp only [hadd]
          exact getElem_set_self (by rw [length_set]; omega)
        have hs2 : (u.set (k - i) a)[t]'ht2 = a := by
          simp only [htk]
          exact getElem_set_self (by rw [length_set, hu_len]; omega)
        exact hs1.trans hs2.symm
      · have hadd : k ≠ i + t := by omega
        have htk' : k - i ≠ t := Ne.symm htk
        have hs1 : (w.set k a)[i + t]'(by rw [length_set]; omega) = w[i + t]'(by omega) :=
          getElem_set_ne hadd (by rw [length_set]; omega)
        have hs2 : (u.set (k - i) a)[t]'ht2 = u[t]'(by rw [hu_len]; exact ht_lt) :=
          getElem_set_ne htk' ht2
        have hu_t : u[t]'(by rw [hu_len]; exact ht_lt) = w[i + t]'(by omega) := by
          simp only [u, getElem_take, getElem_drop]
        exact hs1.trans (hu_t.symm.trans hs2.symm)
  -- Step 2: Apply full-word non-periodicity to `u` at shifted index `k - i`.
  rw [hset_eq] at hslice
  have hku : k - i < u.length := by rw [hu_len]; omega
  have hau : a ≠ u[k - i]'hku := by
    have hu_k : u[k - i]'hku = w[k]'(by omega) := by
      simp only [u, getElem_take, getElem_drop, Nat.add_sub_cancel' hik]
    exact hu_k ▸ ha
  have hside' : (k - i) + l₁ < u.length ∨ l₁ ≤ k - i := by
    rcases hk_side with hleft | hright
    · exact Or.inr (by omega)
    · exact Or.inl (by rw [hu_len]; omega)
  exact not_hasWordPeriod_set_of_ne_aux hl₁ hu_per hku hside' hau hl₂ hle
    (hu_len.symm ▸ hlen) hslice

end NonPeriodicityModifications

section Witnesses

/-- Positive and negative periodicity witnesses on `Fin 2`: `[0, 1, 0, 1]` is minimally
`2`-periodic, `[0, 1, 0]` is almost minimally `2`-periodic, `[0, 1, 0, 1]` is not minimally
`1`-periodic, and `[0, 1, 0, 0]` (length `3 + 2 - 1`) witnesses sharpness of `l₁ + l₂ ≤ w.length`
in `List.HasWordPeriod.berstel_boasson`. -/
theorem exists_periodicity_witness_fin_two :
    ([0, 1, 0, 1] : List (Fin 2)).IsMinimalPeriodic 2 ∧
      ([0, 1, 0] : List (Fin 2)).IsAlmostMinimalPeriodic 2 ∧
      ¬ ([0, 1, 0, 1] : List (Fin 2)).IsMinimalPeriodic 1 ∧
      (([0, 1, 0, 0] : List (Fin 2)).HasWordPeriod 3 ∧
        (([0, 1, 0, 0] : List (Fin 2)).set 3 1).HasWordPeriod 2 ∧
        ∀ b : Fin 2, ¬ (([0, 1, 0, 0] : List (Fin 2)).set 3 b).HasWordPeriod (Nat.gcd 3 2)) := by
  have h0101_per2 : ([0, 1, 0, 1] : List (Fin 2)).HasWordPeriod 2 := by
    rw [hasWordPeriod_iff]
    intro i hi
    rcases i with _ | _ | i <;> [rfl; rfl; (simp only [length_cons, length_nil] at hi; omega)]
  have h0101_not1 : ¬ ([0, 1, 0, 1] : List (Fin 2)).HasWordPeriod 1 := by
    intro h1
    have h0 := (hasWordPeriod_iff.mp h1) 0 (by decide)
    contradiction
  have hmin2 : ([0, 1, 0, 1] : List (Fin 2)).IsMinimalPeriodic 2 := by
    refine ⟨⟨by decide, by decide, h0101_per2⟩, fun k hk hkl ↦ ?_⟩
    obtain rfl : k = 1 := by omega
    exact h0101_not1
  have h0100_per3 : ([0, 1, 0, 0] : List (Fin 2)).HasWordPeriod 3 := by
    rw [hasWordPeriod_iff]
    intro i hi
    rcases i with _ | i <;> [rfl; (simp only [length_cons, length_nil] at hi; omega)]
  have hbb_sharp : ∀ b : Fin 2,
      ¬ (([0, 1, 0, 0] : List (Fin 2)).set 3 b).HasWordPeriod (Nat.gcd 3 2) := by
    intro b hb
    fin_cases b <;> exact absurd ((hasWordPeriod_iff.mp hb) 0 (by decide)) (by decide)
  refine ⟨hmin2, ⟨by decide, by decide, [1], rfl, hmin2⟩, fun h ↦ h0101_not1 h.hasWordPeriod,
    h0100_per3, h0101_per2, hbb_sharp⟩

end Witnesses

end List
