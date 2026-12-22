module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lovász–Stein Fractional Set-Cover Rounding Theorem

This module formalizes fractional set covers on finite universes and proves the Lovász–Stein
(Johnson 1974, Stein 1974, Lovász 1975) greedy fractional set-cover rounding theorem: if a family
`𝒮` of finite subsets of `α` carries nonnegative weights `w : Finset α → ℝ` covering every element
`u ∈ 𝒰` with fractional weight at least `1` and total weight `τ* = ∑ S ∈ 𝒮, w S`, and if every
member `S ∈ 𝒮` intersects `𝒰` in at most `q` elements (in particular, if `#S ≤ q` for all `S ∈ 𝒮`),
then `𝒰` admits an integral subcover `𝒞 ⊆ 𝒮` of cardinality at most `H_q · τ* ≤ (1 + log q) · τ*`,
where `H_q = harmonic q` is the `q`-th harmonic number.

## Main declarations

- `Finset.IsSetCoverOn`: predicate that a family `𝒞 : Finset (Finset α)` covers every `u ∈ 𝒰`.
- `Finset.IsFractionalSetCoverOn`: predicate that `w : Finset α → ℝ` is a nonnegative fractional
  cover of `𝒰` supported on `𝒮`.
- `Finset.fractionalCoverWeight`: total fractional weight `∑ S ∈ 𝒮, w S`.
- `Finset.maxInterCard`: maximum intersection size `𝒮.sup fun S ↦ #(S ∩ 𝒰)`.
- `Finset.card_le_maxInterCard_mul_fractionalCoverWeight`: degree-counting lower bound
  `(#𝒰 : ℝ) ≤ maxInterCard 𝒰 𝒮 * fractionalCoverWeight 𝒮 w`.
- `Finset.exists_setCover_card_le_add_harmonic_sub_one_mul`: sharp greedy inductive bound
  `(#𝒞 : ℝ) ≤ #𝒰 / d + (harmonic d - 1) * fractionalCoverWeight 𝒮 w` where `d = maxInterCard 𝒰 𝒮`.
- `Finset.exists_setCover_card_le_harmonic_mul_of_inter_le`: Lovász–Stein theorem with intersection
  bound `#(S ∩ 𝒰) ≤ q`.
- `Finset.exists_setCover_card_le_harmonic_mul`: Lovász–Stein theorem with set-size bound `#S ≤ q`.
- `Finset.exists_setCover_card_le_one_add_log_mul`: logarithmic corollary
  `(#𝒞 : ℝ) ≤ (1 + Real.log q) * fractionalCoverWeight 𝒮 w`.

## References

* Zoltán Lóránt Nagy, Balázs Patkós, *Chain Covers in the Boolean Lattice*, arXiv:2606.29385
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Finset

variable {α : Type*}

/-- A finite family `𝒞` of finite subsets of `α` is an integral set cover of `𝒰` if every element
`u ∈ 𝒰` belongs to at least one member `S ∈ 𝒞`. -/
def IsSetCoverOn (𝒰 : Finset α) (𝒞 : Finset (Finset α)) : Prop :=
  ∀ u ∈ 𝒰, ∃ S ∈ 𝒞, u ∈ S

lemma isSetCoverOn_def (𝒰 : Finset α) (𝒞 : Finset (Finset α)) :
    IsSetCoverOn 𝒰 𝒞 = (∀ u ∈ 𝒰, ∃ S ∈ 𝒞, u ∈ S) := by
  rfl

@[simp]
lemma isSetCoverOn_iff {𝒰 : Finset α} {𝒞 : Finset (Finset α)} :
    IsSetCoverOn 𝒰 𝒞 ↔ ∀ u ∈ 𝒰, ∃ S ∈ 𝒞, u ∈ S := by
  rfl

theorem isSetCoverOn_empty (𝒞 : Finset (Finset α)) : IsSetCoverOn ∅ 𝒞 := by
  intro u hu
  exact False.elim (notMem_empty u hu)

theorem IsSetCoverOn.mono {𝒰' 𝒰 : Finset α} {𝒞 : Finset (Finset α)}
    (h𝒰 : 𝒰' ⊆ 𝒰) (h : IsSetCoverOn 𝒰 𝒞) : IsSetCoverOn 𝒰' 𝒞 :=
  fun u hu ↦ h u (h𝒰 hu)

theorem IsSetCoverOn.subset_right {𝒰 : Finset α} {𝒞 𝒞' : Finset (Finset α)}
    (h : IsSetCoverOn 𝒰 𝒞) (h𝒞 : 𝒞 ⊆ 𝒞') : IsSetCoverOn 𝒰 𝒞' := by
  intro u hu
  rcases h u hu with ⟨S, hS, huS⟩
  exact ⟨S, h𝒞 hS, huS⟩

/-- Total weight `τ* = ∑ S ∈ 𝒮, w S` of a fractional set cover on `𝒮`. -/
def fractionalCoverWeight (𝒮 : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ S ∈ 𝒮, w S

lemma fractionalCoverWeight_def (𝒮 : Finset (Finset α)) (w : Finset α → ℝ) :
    fractionalCoverWeight 𝒮 w = ∑ S ∈ 𝒮, w S := by
  rfl

variable [DecidableEq α]

/-- A weight assignment `w : Finset α → ℝ` is a fractional set cover of `𝒰` on the family `𝒮` if
`w S ≥ 0` for all `S ∈ 𝒮` and every element `u ∈ 𝒰` receives total weight at least `1` from the
sets `S ∈ 𝒮` containing `u`. -/
def IsFractionalSetCoverOn (𝒰 : Finset α) (𝒮 : Finset (Finset α)) (w : Finset α → ℝ) : Prop :=
  (∀ S ∈ 𝒮, 0 ≤ w S) ∧ ∀ u ∈ 𝒰, 1 ≤ ∑ S ∈ 𝒮 with u ∈ S, w S

lemma isFractionalSetCoverOn_def (𝒰 : Finset α) (𝒮 : Finset (Finset α)) (w : Finset α → ℝ) :
    IsFractionalSetCoverOn 𝒰 𝒮 w =
      ((∀ S ∈ 𝒮, 0 ≤ w S) ∧ ∀ u ∈ 𝒰, 1 ≤ ∑ S ∈ 𝒮 with u ∈ S, w S) := by
  rfl

@[simp]
lemma isFractionalSetCoverOn_iff {𝒰 : Finset α} {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} :
    IsFractionalSetCoverOn 𝒰 𝒮 w ↔
      (∀ S ∈ 𝒮, 0 ≤ w S) ∧ ∀ u ∈ 𝒰, 1 ≤ ∑ S ∈ 𝒮 with u ∈ S, w S := by
  rfl

theorem isFractionalSetCoverOn_empty_iff {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} :
    IsFractionalSetCoverOn ∅ 𝒮 w ↔ ∀ S ∈ 𝒮, 0 ≤ w S := by
  simp [IsFractionalSetCoverOn]

theorem IsFractionalSetCoverOn.mono {𝒰' 𝒰 : Finset α} {𝒮 : Finset (Finset α)}
    {w : Finset α → ℝ} (h𝒰 : 𝒰' ⊆ 𝒰) (h : IsFractionalSetCoverOn 𝒰 𝒮 w) :
    IsFractionalSetCoverOn 𝒰' 𝒮 w :=
  ⟨h.1, fun u hu ↦ h.2 u (h𝒰 hu)⟩

theorem IsFractionalSetCoverOn.fractionalCoverWeight_nonneg {𝒰 : Finset α}
    {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} (h : IsFractionalSetCoverOn 𝒰 𝒮 w) :
    0 ≤ fractionalCoverWeight 𝒮 w :=
  sum_nonneg h.1

/-- Maximum intersection cardinality `max_{S ∈ 𝒮} #(S ∩ 𝒰)` of members of `𝒮` with `𝒰`. -/
def maxInterCard (𝒰 : Finset α) (𝒮 : Finset (Finset α)) : ℕ :=
  𝒮.sup fun S ↦ #(S ∩ 𝒰)

lemma maxInterCard_def (𝒰 : Finset α) (𝒮 : Finset (Finset α)) :
    maxInterCard 𝒰 𝒮 = 𝒮.sup fun S ↦ #(S ∩ 𝒰) := by
  rfl

theorem le_maxInterCard_of_mem {𝒰 : Finset α} {𝒮 : Finset (Finset α)} {S : Finset α}
    (hS : S ∈ 𝒮) : #(S ∩ 𝒰) ≤ maxInterCard 𝒰 𝒮 :=
  le_sup (f := fun T ↦ #(T ∩ 𝒰)) hS

theorem maxInterCard_mono_left {𝒰' 𝒰 : Finset α} (h𝒰 : 𝒰' ⊆ 𝒰) (𝒮 : Finset (Finset α)) :
    maxInterCard 𝒰' 𝒮 ≤ maxInterCard 𝒰 𝒮 := by
  refine sup_mono_fun fun S _ ↦ card_le_card ?_
  exact inter_subset_inter_left h𝒰

/-- Double-counting bound: the cardinality of a fractionally covered universe `𝒰` is at most
`maxInterCard 𝒰 𝒮` times the total fractional weight `fractionalCoverWeight 𝒮 w`. -/
theorem card_le_maxInterCard_mul_fractionalCoverWeight {𝒰 : Finset α} {𝒮 : Finset (Finset α)}
    {w : Finset α → ℝ} (hw : IsFractionalSetCoverOn 𝒰 𝒮 w) :
    (#𝒰 : ℝ) ≤ (maxInterCard 𝒰 𝒮 : ℝ) * fractionalCoverWeight 𝒮 w := by
  have h1 : (#𝒰 : ℝ) ≤ ∑ u ∈ 𝒰, ∑ S ∈ 𝒮 with u ∈ S, w S := by
    calc
      (#𝒰 : ℝ) = ∑ _u ∈ 𝒰, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ 𝒰, ∑ S ∈ 𝒮 with u ∈ S, w S := sum_le_sum fun u hu ↦ hw.2 u hu
  have h2 : (∑ u ∈ 𝒰, ∑ S ∈ 𝒮 with u ∈ S, w S) = ∑ S ∈ 𝒮, (#(S ∩ 𝒰) : ℝ) * w S := by
    calc
      (∑ u ∈ 𝒰, ∑ S ∈ 𝒮 with u ∈ S, w S)
          = ∑ u ∈ 𝒰, ∑ S ∈ 𝒮, if u ∈ S then w S else 0 := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [sum_filter]
      _ = ∑ S ∈ 𝒮, ∑ u ∈ 𝒰, if u ∈ S then w S else 0 := sum_comm
      _ = ∑ S ∈ 𝒮, (#(S ∩ 𝒰) : ℝ) * w S := by
            refine sum_congr rfl fun S _ ↦ ?_
            rw [← sum_filter]
            have hfilter : 𝒰.filter (fun u ↦ u ∈ S) = S ∩ 𝒰 := by
              ext u
              simp [and_comm]
            rw [hfilter, sum_const, nsmul_eq_mul]
  have h3 : (∑ S ∈ 𝒮, (#(S ∩ 𝒰) : ℝ) * w S) ≤
      ∑ S ∈ 𝒮, (maxInterCard 𝒰 𝒮 : ℝ) * w S := by
    refine sum_le_sum fun S hS ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_maxInterCard_of_mem hS)) (hw.1 S hS)
  rw [← mul_sum] at h3
  exact h1.trans (h2.le.trans h3)

/-- If a nonempty universe `𝒰` admits a fractional set cover on `𝒮`, then the maximum intersection
size `maxInterCard 𝒰 𝒮` is at least `1`. -/
theorem IsFractionalSetCoverOn.one_le_maxInterCard {𝒰 : Finset α} {𝒮 : Finset (Finset α)}
    {w : Finset α → ℝ} (hw : IsFractionalSetCoverOn 𝒰 𝒮 w) (h𝒰 : 𝒰.Nonempty) :
    1 ≤ maxInterCard 𝒰 𝒮 := by
  rcases h𝒰 with ⟨u, hu⟩
  have hcov := hw.2 u hu
  have hne : (𝒮.filter fun S ↦ u ∈ S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hcov
    linarith
  rcases hne with ⟨S, hS⟩
  rw [mem_filter] at hS
  have huS : u ∈ S ∩ 𝒰 := mem_inter.mpr ⟨hS.2, hu⟩
  have hpos : 1 ≤ #(S ∩ 𝒰) := card_pos.mpr ⟨u, huS⟩
  exact hpos.trans (le_maxInterCard_of_mem hS.1)

/-- When `𝒰` is nonempty and fractionally covered by `𝒮`, some member `S ∈ 𝒮` attains
`#(S ∩ 𝒰) = maxInterCard 𝒰 𝒮`. -/
theorem IsFractionalSetCoverOn.exists_mem_card_inter_eq_maxInterCard {𝒰 : Finset α}
    {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} (hw : IsFractionalSetCoverOn 𝒰 𝒮 w)
    (h𝒰 : 𝒰.Nonempty) :
    ∃ S ∈ 𝒮, #(S ∩ 𝒰) = maxInterCard 𝒰 𝒮 := by
  have hd : 1 ≤ maxInterCard 𝒰 𝒮 := hw.one_le_maxInterCard h𝒰
  have hSne : 𝒮.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, maxInterCard, sup_empty, Nat.bot_eq_zero] at hd
    omega
  rcases exists_mem_eq_sup 𝒮 hSne (fun S ↦ #(S ∩ 𝒰)) with ⟨S, hS, heq⟩
  exact ⟨S, hS, heq.symm⟩

private lemma harmonic_real_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ]
    push_cast
    positivity

private lemma harmonic_real_mono {a b : ℕ} (hab : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [harmonic_succ]
    push_cast
    have hinv : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma div_sub_le_harmonic_sub {d' d : ℕ} (hd' : 1 ≤ d') (hdd' : d' ≤ d) :
    ((d : ℝ) - (d' : ℝ)) / (d : ℝ) ≤ (harmonic d : ℝ) - (harmonic d' : ℝ) := by
  induction d, hdd' using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hd'.trans hk))
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hd'le : (d' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hstep : (((k + 1 : ℕ) : ℝ) - (d' : ℝ)) / ((k + 1 : ℕ) : ℝ) -
        ((k : ℝ) - (d' : ℝ)) / (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [inv_eq_one_div]
      rw [div_sub_div _ _ (ne_of_gt hk1pos) (ne_of_gt hkpos)]
      rw [div_le_div_iff₀ (mul_pos hk1pos hkpos) hk1pos]
      nlinarith
    have hharm : (harmonic (k + 1) : ℝ) - (harmonic d' : ℝ) =
        ((harmonic k : ℝ) - (harmonic d' : ℝ)) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_succ]
      push_cast
      ring
    linarith

/-- Sharp greedy Lovász–Stein inductive bound: for any nonempty finite universe `𝒰` fractionally
covered by `(𝒮, w)` with maximum intersection degree `d = maxInterCard 𝒰 𝒮`, there exists an
integral subcover `𝒞 ⊆ 𝒮` of `𝒰` satisfying
`(#𝒞 : ℝ) ≤ #𝒰 / d + (harmonic d - 1) * fractionalCoverWeight 𝒮 w`. -/
theorem exists_setCover_card_le_add_harmonic_sub_one_mul :
    ∀ {n : ℕ} {𝒰 : Finset α} {𝒮 : Finset (Finset α)} {w : Finset α → ℝ},
      #𝒰 = n → 𝒰.Nonempty → IsFractionalSetCoverOn 𝒰 𝒮 w →
      ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
        (#𝒞 : ℝ) ≤ (#𝒰 : ℝ) / (maxInterCard 𝒰 𝒮 : ℝ) +
          ((harmonic (maxInterCard 𝒰 𝒮) : ℝ) - 1) * fractionalCoverWeight 𝒮 w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒰 𝒮 w hcard h𝒰 hw
    set d := maxInterCard 𝒰 𝒮
    have hd1 : 1 ≤ d := hw.one_le_maxInterCard h𝒰
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd1)
    rcases hw.exists_mem_card_inter_eq_maxInterCard h𝒰 with ⟨S, hS, hScard⟩
    have hScard' : #(S ∩ 𝒰) = d := hScard
    set 𝒰' := 𝒰 \ S
    have h𝒰'sub : 𝒰' ⊆ 𝒰 := sdiff_subset
    have hcard_sdiff : #𝒰' = #𝒰 - d := by
      rw [card_sdiff, hScard']
    have hd_le_card : d ≤ #𝒰 := by
      rw [← hScard']
      exact card_le_card inter_subset_right
    by_cases h𝒰' : 𝒰'.Nonempty
    · have hlt : #𝒰' < n := by
        rw [hcard_sdiff, hcard]
        omega
      have hw' : IsFractionalSetCoverOn 𝒰' 𝒮 w := hw.mono h𝒰'sub
      rcases ih #𝒰' hlt rfl h𝒰' hw' with ⟨𝒞', h𝒞'sub, h𝒞'cov, h𝒞'bound⟩
      set d' := maxInterCard 𝒰' 𝒮
      have hd'1 : 1 ≤ d' := hw'.one_le_maxInterCard h𝒰'
      have hd'pos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd'1)
      have hdd' : d' ≤ d := maxInterCard_mono_left h𝒰'sub 𝒮
      refine ⟨insert S 𝒞', insert_subset_iff.mpr ⟨hS, h𝒞'sub⟩, ?_, ?_⟩
      · intro u hu
        by_cases huS : u ∈ S
        · exact ⟨S, mem_insert_self S 𝒞', huS⟩
        · rcases h𝒞'cov u (mem_sdiff.mpr ⟨hu, huS⟩) with ⟨T, hT, huT⟩
          exact ⟨T, mem_insert_of_mem hT, huT⟩
      · have hcard_ins : (#(insert S 𝒞') : ℝ) ≤ (#𝒞' : ℝ) + 1 := by
          exact_mod_cast card_insert_le S 𝒞'
        have hcard_cast : (#𝒰' : ℝ) = (#𝒰 : ℝ) - (d : ℝ) := by
          rw [hcard_sdiff, Nat.cast_sub hd_le_card]
        have hU'bound : (#𝒰' : ℝ) ≤ (d' : ℝ) * fractionalCoverWeight 𝒮 w :=
          card_le_maxInterCard_mul_fractionalCoverWeight hw'
        have hdiff_nonneg : 0 ≤ (d : ℝ) - (d' : ℝ) := by
          exact sub_nonneg.mpr (Nat.cast_le.mpr hdd')
        have hstep1 : (#𝒰' : ℝ) / (d' : ℝ) - (#𝒰' : ℝ) / (d : ℝ) ≤
            (((d : ℝ) - (d' : ℝ)) / (d : ℝ)) * fractionalCoverWeight 𝒮 w := by
          have hfrac : (#𝒰' : ℝ) / (d' : ℝ) - (#𝒰' : ℝ) / (d : ℝ) =
              (#𝒰' : ℝ) * (((d : ℝ) - (d' : ℝ)) / ((d' : ℝ) * (d : ℝ))) := by
            rw [div_sub_div _ _ (ne_of_gt hd'pos) (ne_of_gt hdpos)]
            ring
          rw [hfrac]
          have hfactor_nonneg : 0 ≤ ((d : ℝ) - (d' : ℝ)) / ((d' : ℝ) * (d : ℝ)) :=
            div_nonneg hdiff_nonneg (mul_nonneg (le_of_lt hd'pos) (le_of_lt hdpos))
          calc
            (#𝒰' : ℝ) * (((d : ℝ) - (d' : ℝ)) / ((d' : ℝ) * (d : ℝ)))
                ≤ ((d' : ℝ) * fractionalCoverWeight 𝒮 w) *
                    (((d : ℝ) - (d' : ℝ)) / ((d' : ℝ) * (d : ℝ))) :=
                  mul_le_mul_of_nonneg_right hU'bound hfactor_nonneg
            _ = (((d : ℝ) - (d' : ℝ)) / (d : ℝ)) * fractionalCoverWeight 𝒮 w := by
                  field_simp [ne_of_gt hd'pos, ne_of_gt hdpos]
        have hstep2 : (((d : ℝ) - (d' : ℝ)) / (d : ℝ)) * fractionalCoverWeight 𝒮 w ≤
            ((harmonic d : ℝ) - (harmonic d' : ℝ)) * fractionalCoverWeight 𝒮 w :=
          mul_le_mul_of_nonneg_right (div_sub_le_harmonic_sub hd'1 hdd')
            hw.fractionalCoverWeight_nonneg
        have hdiv : (#𝒰' : ℝ) / (d : ℝ) + 1 = (#𝒰 : ℝ) / (d : ℝ) := by
          rw [hcard_cast, sub_div, div_self (ne_of_gt hdpos), sub_add_cancel]
        linarith
    · rw [not_nonempty_iff_eq_empty] at h𝒰'
      have h𝒰subS : 𝒰 ⊆ S := sdiff_eq_empty_iff_subset.mp h𝒰'
      have hd_eq : d = #𝒰 := by
        rw [← hScard', inter_eq_right.mpr h𝒰subS]
      refine ⟨{S}, singleton_subset_iff.mpr hS, ?_, ?_⟩
      · intro u hu
        exact ⟨S, mem_singleton_self S, h𝒰subS hu⟩
      · rw [card_singleton, Nat.cast_one, ← hd_eq, div_self (ne_of_gt hdpos)]
        have hharm1 : (1 : ℝ) ≤ (harmonic d : ℝ) := by
          have h1 : (harmonic 1 : ℝ) ≤ (harmonic d : ℝ) := harmonic_real_mono hd1
          have h0 : (harmonic 1 : ℝ) = 1 := by
            rw [harmonic_succ, harmonic_zero]
            norm_num
          linarith
        have hnonneg : 0 ≤ ((harmonic d : ℝ) - 1) * fractionalCoverWeight 𝒮 w :=
          mul_nonneg (sub_nonneg.mpr hharm1) hw.fractionalCoverWeight_nonneg
        linarith

/-- **Lovász–Stein Fractional Set-Cover Rounding Theorem** (with intersection bound `#(S ∩ 𝒰) ≤ q`):
if `(𝒮, w)` is a fractional cover of a finite universe `𝒰` and every `S ∈ 𝒮` intersects `𝒰` in at
most `q` elements, then `𝒰` has an integral subcover `𝒞 ⊆ 𝒮` of size at most
`harmonic q * fractionalCoverWeight 𝒮 w`. -/
theorem exists_setCover_card_le_harmonic_mul_of_inter_le {𝒰 : Finset α} {𝒮 : Finset (Finset α)}
    {w : Finset α → ℝ} {q : ℕ} (hw : IsFractionalSetCoverOn 𝒰 𝒮 w)
    (hq : ∀ S ∈ 𝒮, #(S ∩ 𝒰) ≤ q) :
    ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
      (#𝒞 : ℝ) ≤ (harmonic q : ℝ) * fractionalCoverWeight 𝒮 w := by
  by_cases h𝒰 : 𝒰.Nonempty
  · rcases exists_setCover_card_le_add_harmonic_sub_one_mul rfl h𝒰 hw with ⟨𝒞, h𝒞sub, h𝒞cov, h𝒞⟩
    refine ⟨𝒞, h𝒞sub, h𝒞cov, ?_⟩
    set d := maxInterCard 𝒰 𝒮
    have hd1 : 1 ≤ d := hw.one_le_maxInterCard h𝒰
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd1)
    have hdq : d ≤ q := Finset.sup_le fun S hS ↦ hq S hS
    have hUdiv : (#𝒰 : ℝ) / (d : ℝ) ≤ fractionalCoverWeight 𝒮 w := by
      rw [div_le_iff₀ hdpos, mul_comm]
      exact card_le_maxInterCard_mul_fractionalCoverWeight hw
    have hharm : (harmonic d : ℝ) ≤ (harmonic q : ℝ) := harmonic_real_mono hdq
    have hharm_mul : ((harmonic d : ℝ) - 1) * fractionalCoverWeight 𝒮 w ≤
        ((harmonic q : ℝ) - 1) * fractionalCoverWeight 𝒮 w :=
      mul_le_mul_of_nonneg_right (by linarith) hw.fractionalCoverWeight_nonneg
    linarith
  · rw [not_nonempty_iff_eq_empty] at h𝒰
    subst h𝒰
    refine ⟨∅, empty_subset 𝒮, isSetCoverOn_empty ∅, ?_⟩
    rw [card_empty, Nat.cast_zero]
    exact mul_nonneg (harmonic_real_nonneg q) hw.fractionalCoverWeight_nonneg

/-- **Lovász–Stein Fractional Set-Cover Rounding Theorem** (with set-size bound `#S ≤ q`):
if `(𝒮, w)` is a fractional cover of a finite universe `𝒰` and every `S ∈ 𝒮` has cardinality at
most `q`, then `𝒰` has an integral subcover `𝒞 ⊆ 𝒮` of size at most
`harmonic q * fractionalCoverWeight 𝒮 w`. -/
theorem exists_setCover_card_le_harmonic_mul {𝒰 : Finset α} {𝒮 : Finset (Finset α)}
    {w : Finset α → ℝ} {q : ℕ} (hw : IsFractionalSetCoverOn 𝒰 𝒮 w)
    (hq : ∀ S ∈ 𝒮, #S ≤ q) :
    ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
      (#𝒞 : ℝ) ≤ (harmonic q : ℝ) * fractionalCoverWeight 𝒮 w :=
  exists_setCover_card_le_harmonic_mul_of_inter_le hw fun S hS ↦
    (card_le_card inter_subset_left).trans (hq S hS)

/-- Logarithmic form of the Lovász–Stein theorem: if `(𝒮, w)` is a fractional cover of `𝒰` and
every `S ∈ 𝒮` intersects `𝒰` in at most `q` elements, then `𝒰` has an integral subcover `𝒞 ⊆ 𝒮`
of size at most `(1 + Real.log q) * fractionalCoverWeight 𝒮 w`. -/
theorem exists_setCover_card_le_one_add_log_mul {𝒰 : Finset α} {𝒮 : Finset (Finset α)}
    {w : Finset α → ℝ} {q : ℕ} (hw : IsFractionalSetCoverOn 𝒰 𝒮 w)
    (hq : ∀ S ∈ 𝒮, #(S ∩ 𝒰) ≤ q) :
    ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
      (#𝒞 : ℝ) ≤ (1 + Real.log q) * fractionalCoverWeight 𝒮 w := by
  rcases exists_setCover_card_le_harmonic_mul_of_inter_le hw hq with ⟨𝒞, h𝒞sub, h𝒞cov, h𝒞⟩
  refine ⟨𝒞, h𝒞sub, h𝒞cov, h𝒞.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log q) hw.fractionalCoverWeight_nonneg

/-- Non-vacuity and exact attainment witness for the Lovász–Stein theorem: on `Fin 2`, the singleton
cover `𝒮 = {{0}, {1}}` with unit weights `w S = 1` has `q = 1`, `H_1 = 1`, `τ* = 2`, and unique
integral cover `𝒞 = 𝒮` of cardinality `2 = H_1 · τ*`. -/
theorem exists_lovaszStein_attainment_witness :
    ∃ (𝒰 : Finset (Fin 2)) (𝒮 : Finset (Finset (Fin 2))) (w : Finset (Fin 2) → ℝ),
      𝒰.Nonempty ∧ IsFractionalSetCoverOn 𝒰 𝒮 w ∧ (∀ S ∈ 𝒮, #S ≤ 1) ∧
      fractionalCoverWeight 𝒮 w = 2 ∧
      ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧ (#𝒞 : ℝ) = (harmonic 1 : ℝ) * fractionalCoverWeight 𝒮 w := by
  set 𝒮 : Finset (Finset (Fin 2)) := {{0}, {1}}
  have hcard𝒮 : #𝒮 = 2 := by decide
  refine ⟨univ, 𝒮, fun _ ↦ 1, univ_nonempty, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun u _ ↦ ?_⟩
    have hu : #(𝒮.filter fun S ↦ u ∈ S) = 1 := by
      fin_cases u <;> decide
    rw [sum_const, hu]
    norm_num
  · intro S hS
    fin_cases hS <;> decide
  · simp [fractionalCoverWeight, hcard𝒮]
  · refine ⟨𝒮, Subset.rfl, ?_, ?_⟩
    · intro u _
      fin_cases u
      · exact ⟨{0}, by decide, by decide⟩
      · exact ⟨{1}, by decide, by decide⟩
    · simp [fractionalCoverWeight, hcard𝒮, harmonic_succ, harmonic_zero]

/-- Strict integrality-gap witness for the Lovász–Stein bound: on `Fin 3`, the `2`-uniform triangle
family `𝒮 = {{0, 1}, {1, 2}, {0, 2}}` with uniform weights `w S = 1/2` is a fractional cover of
total weight `τ* = 3/2` and maximum block size `q = 2`, while every integral cover of `Fin 3` from
`𝒮` requires at least `2 > 3/2` sets and the Lovász–Stein bound guarantees a cover of size
`2 ≤ H_2 · τ* = (3/2) · (3/2) = 9/4`. -/
theorem exists_lovaszStein_strict_witness :
    ∃ (𝒰 : Finset (Fin 3)) (𝒮 : Finset (Finset (Fin 3))) (w : Finset (Fin 3) → ℝ),
      IsFractionalSetCoverOn 𝒰 𝒮 w ∧ (∀ S ∈ 𝒮, #S ≤ 2) ∧
      fractionalCoverWeight 𝒮 w = 3 / 2 ∧
      (∀ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 → 2 ≤ #𝒞) ∧
      (2 : ℝ) ≤ (harmonic 2 : ℝ) * fractionalCoverWeight 𝒮 w := by
  set 𝒮 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  have hcard𝒮 : #𝒮 = 3 := by decide
  refine ⟨univ, 𝒮, fun _ ↦ (1 / 2 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun u _ ↦ ?_⟩
    have hu : #(𝒮.filter fun S ↦ u ∈ S) = 2 := by
      fin_cases u <;> decide
    rw [sum_const, hu]
    norm_num
  · intro S hS
    fin_cases hS <;> decide
  · rw [fractionalCoverWeight, sum_const, hcard𝒮]
    norm_num
  · intro 𝒞 h𝒞sub h𝒞cov
    by_contra hlt
    have hle1 : #𝒞 ≤ 1 := by omega
    have hcard3 : #(univ : Finset (Fin 3)) ≤ ∑ S ∈ 𝒞, #S := by
      have hsub : (univ : Finset (Fin 3)) ⊆ 𝒞.biUnion id := by
        intro u hu
        rcases h𝒞cov u hu with ⟨S, hS, huS⟩
        exact mem_biUnion.mpr ⟨S, hS, huS⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have hsum_le : (∑ S ∈ 𝒞, #S) ≤ ∑ _S ∈ 𝒞, 2 := by
      refine sum_le_sum fun S hS ↦ ?_
      have hS' : S ∈ 𝒮 := h𝒞sub hS
      fin_cases hS' <;> decide
    rw [sum_const, smul_eq_mul] at hsum_le
    have h3 : #(univ : Finset (Fin 3)) = 3 := by decide
    omega
  · rw [fractionalCoverWeight, sum_const, hcard𝒮,
      show (2 : ℕ) = 1 + 1 from rfl, harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num

end Finset

end
