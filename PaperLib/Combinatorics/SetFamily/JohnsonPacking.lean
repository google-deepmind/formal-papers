module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Johnson-Space Overlap Balls, Gilbert–Varshamov Packings, and Binomial Bounds

This module develops elementary binomial logarithm and secant-slope bounds alongside overlap balls
and greedy Gilbert–Varshamov overlap packings on uniform set families in the Johnson scheme:

1. **Binomial logarithmic and secant-slope bounds**: proves the two-sided logarithmic estimates
   `a * (Real.log b - Real.log a) ≤ Real.log (Nat.choose b a)` and
   `Real.log (Nat.choose b a) ≤ a * (1 + Real.log b - Real.log a)` for `1 ≤ a ≤ b`, together with
   the secant-slope inequality `((k - k' : ℕ) : ℝ) / (Nat.choose k d - Nat.choose k' d : ℕ) ≤
   k / Nat.choose k d` for `1 ≤ d ≤ k` and `k' < k`.
2. **Overlap packings and maximal overlap packings**: defines `Finset.IsOverlapPacking k r C`
   (`k`-uniform families whose distinct members intersect in fewer than `r` elements) and
   `Finset.IsMaximalOverlapPacking k r C` (overlap packings that cannot be extended inside
   `univ.powersetCard k`), with `_def`, `@[simp, grind =]` `_iff`, monotonicity, subfamily,
   insertion, and injective-transport APIs.
3. **Johnson overlap balls**: defines `Finset.overlapBallCard p k r = ∑ l ∈ Icc r k,
   Nat.choose k l * Nat.choose (p - k) (k - l)` and proves via the intersection-complement
   bijection `t ↦ (t ∩ s, t \ s)` that for every `k`-element set `s : Finset α`, the number of
   `k`-element subsets `t` of `α` satisfying `r ≤ (s ∩ t).card` equals
   `overlapBallCard (Fintype.card α) k r`.
4. **Greedy Gilbert–Varshamov existence and sharpness**: constructs maximal overlap packings by
   finite strong induction on the uncovered pool `U ⊆ univ.powersetCard k`, proves the covering
   volume bound `Nat.choose (Fintype.card α) k ≤ C.card * overlapBallCard (Fintype.card α) k r`
   for `r ≤ k`, and establishes sharpness for `k < r` alongside finite non-vacuity witnesses under
   standard Lean axioms.

## Main declarations

- `Finset.log_choose_ge_mul_log_div`, `Finset.log_choose_le_mul_one_add_log_div`,
  `Finset.sub_choose_div_ge_div`: two-sided logarithmic bounds and secant-slope inequality for
  binomial coefficients.
- `Finset.IsOverlapPacking`, `Finset.isOverlapPacking_def`, `Finset.isOverlapPacking_iff`,
  `Finset.isOverlapPacking_empty`, `Finset.isOverlapPacking_singleton`,
  `Finset.IsOverlapPacking.card_eq`, `Finset.IsOverlapPacking.card_inter_lt`,
  `Finset.IsOverlapPacking.subset`, `Finset.IsOverlapPacking.mono`,
  `Finset.IsOverlapPacking.insert`, `Finset.IsOverlapPacking.map_embedding`,
  `Finset.IsOverlapPacking.subset_powersetCard_univ`: uniform `(k, r)`-overlap packing API.
- `Finset.IsMaximalOverlapPacking`, `Finset.isMaximalOverlapPacking_def`,
  `Finset.isMaximalOverlapPacking_iff`, `Finset.IsMaximalOverlapPacking.isOverlapPacking`,
  `Finset.IsMaximalOverlapPacking.subset_powersetCard_univ`,
  `Finset.IsMaximalOverlapPacking.exists_le_card_inter_of_notMem`,
  `Finset.IsMaximalOverlapPacking.exists_le_card_inter`,
  `Finset.IsMaximalOverlapPacking.choose_le_card_mul_overlapBallCard`: maximal `(k, r)`-overlap
  packing API and covering volume bound.
- `Finset.overlapBallCard`, `Finset.overlapBallCard_def`, `Finset.overlapBallCard_self`,
  `Finset.overlapBallCard_eq_zero_of_lt`, `Finset.overlapBallCard_zero`,
  `Finset.overlapBallCard_pos`, `Finset.overlapBallCard_anti_right`,
  `Finset.overlapBallCard_mono_left`, `Finset.card_filter_overlap_ge_eq`: Johnson overlap ball
  cardinality and exact slice enumeration.
- `Finset.exists_maximalOverlapPacking`, `Finset.exists_maximalOverlapPacking_card_ge`,
  `Finset.not_exists_choose_le_card_mul_overlapBallCard_of_lt`,
  `Finset.exists_isMaximalOverlapPacking_fin_four`,
  `Finset.exists_isOverlapPacking_fin_six`: greedy Gilbert–Varshamov packing theorem, hypothesis
  sharpness, and non-vacuity witnesses.

## References

* Luca Corinzia, Paolo Penna, Wojciech Szpankowski, Joachim M. Buhmann, *Statistical and
  computational thresholds for the planted $k$-densest sub-hypergraph problem*, arXiv:2011.11500
  (2020) (source licensed under CC BY 4.0).
-/

namespace Finset

public section

/-! ### 1. Binomial Logarithmic and Secant-Slope Bounds -/

section BinomialBounds

private lemma pow_le_choose_mul_pow {a b : ℕ} (hab : a ≤ b) :
    b ^ a ≤ Nat.choose b a * a ^ a := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have hab' : a ≤ b := Nat.succ_le_succ_iff.mp hab
      rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
      · simp
      · refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := a) ha_pos)
        have hpow : (a * (b + 1)) ^ a ≤ (b * (a + 1)) ^ a :=
          Nat.pow_le_pow_left (by nlinarith) a
        have hrec : (b + 1) * Nat.choose b a = Nat.choose (b + 1) (a + 1) * (a + 1) :=
          Nat.add_one_mul_choose_eq b a
        calc
          a ^ a * (b + 1) ^ (a + 1) = (b + 1) * (a * (b + 1)) ^ a := by rw [Nat.mul_pow]; ring
          _ ≤ (b + 1) * (b * (a + 1)) ^ a := Nat.mul_le_mul_left (b + 1) hpow
          _ = (b + 1) * (b ^ a * (a + 1) ^ a) := by rw [Nat.mul_pow]
          _ ≤ (b + 1) * ((Nat.choose b a * a ^ a) * (a + 1) ^ a) :=
              Nat.mul_le_mul_left (b + 1) (Nat.mul_le_mul_right ((a + 1) ^ a) (ih hab'))
          _ = a ^ a * (((b + 1) * Nat.choose b a) * (a + 1) ^ a) := by ring
          _ = a ^ a * (Nat.choose (b + 1) (a + 1) * (a + 1) ^ (a + 1)) := by rw [hrec]; ring

private lemma choose_mul_pow_le_exp_mul_pow {a b : ℕ} (hab : a ≤ b) (hb_pos : (0 : ℝ) < b) :
    (Nat.choose b a : ℝ) * (a : ℝ) ^ a ≤ Real.exp a * (b : ℝ) ^ a := by
  have hterm : ((a : ℝ) / (b : ℝ)) ^ a * (Nat.choose b a : ℝ) ≤ ((a : ℝ) / (b : ℝ) + 1) ^ b := by
    rw [add_pow]
    simpa using single_le_sum (f := fun i ↦ ((a : ℝ) / (b : ℝ)) ^ i * 1 ^ (b - i) *
      (Nat.choose b i : ℝ)) (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))
  have hexp : ((a : ℝ) / (b : ℝ) + 1) ^ b ≤ Real.exp a := by
    calc
      ((a : ℝ) / (b : ℝ) + 1) ^ b
          ≤ (Real.exp ((a : ℝ) / (b : ℝ))) ^ b :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) b
      _ = Real.exp ((b : ℝ) * ((a : ℝ) / (b : ℝ))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp a := by rw [mul_div_cancel₀ _ hb_pos.ne']
  have hbp_pos : (0 : ℝ) < (b : ℝ) ^ a := pow_pos hb_pos a
  calc
    (Nat.choose b a : ℝ) * (a : ℝ) ^ a
        = (((a : ℝ) / (b : ℝ)) ^ a * (Nat.choose b a : ℝ)) * (b : ℝ) ^ a := by
            rw [div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hbp_pos.ne', mul_comm]
    _ ≤ Real.exp a * (b : ℝ) ^ a := mul_le_mul_of_nonneg_right (hterm.trans hexp) hbp_pos.le

/-- Lower bound `a * (Real.log b - Real.log a) ≤ Real.log (Nat.choose b a)` for `1 ≤ a ≤ b`. -/
theorem log_choose_ge_mul_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) * (Real.log b - Real.log a) ≤ Real.log (Nat.choose b a) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose b a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hab)
  have hpow : (b : ℝ) ^ a ≤ (Nat.choose b a : ℝ) * (a : ℝ) ^ a := by
    exact_mod_cast pow_le_choose_mul_pow hab
  have hlog := Real.log_le_log (pow_pos hb_pos a) hpow
  rw [Real.log_pow, Real.log_mul hch_pos.ne' (pow_pos ha_pos a).ne', Real.log_pow] at hlog
  linarith

/-- Upper bound `Real.log (Nat.choose b a) ≤ a * (1 + Real.log b - Real.log a)` for `1 ≤ a ≤ b`. -/
theorem log_choose_le_mul_one_add_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (Nat.choose b a) ≤ (a : ℝ) * (1 + Real.log b - Real.log a) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose b a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hab)
  have hpow := choose_mul_pow_le_exp_mul_pow hab hb_pos
  have hlog := Real.log_le_log (mul_pos hch_pos (pow_pos ha_pos a)) hpow
  rw [Real.log_mul hch_pos.ne' (pow_pos ha_pos a).ne',
    Real.log_mul (Real.exp_pos a).ne' (pow_pos hb_pos a).ne',
    Real.log_exp, Real.log_pow, Real.log_pow] at hlog
  linarith

private lemma succ_mul_choose_le_mul_succ_choose {d m : ℕ} (hd : 1 ≤ d) :
    (m + 1) * Nat.choose m d ≤ m * Nat.choose (m + 1) d := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.choose_succ_succ, Nat.mul_add]
  have hstep : Nat.choose m (e + 1) ≤ m * Nat.choose m e := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos e)
    calc
      Nat.choose m (e + 1) * (e + 1) = Nat.choose m e * (m - e) := Nat.choose_succ_right_eq m e
      _ ≤ Nat.choose m e * (m * (e + 1)) :=
          Nat.mul_le_mul_left _
            ((Nat.sub_le m e).trans (Nat.le_mul_of_pos_right m (Nat.succ_pos e)))
      _ = (m * Nat.choose m e) * (e + 1) := by ring
  linarith

private lemma mul_choose_le_mul_choose {d k k' : ℕ} (hd : 1 ≤ d) (hk' : k' ≤ k) :
    k * Nat.choose k' d ≤ k' * Nat.choose k d := by
  rcases eq_or_lt_of_le (Nat.zero_le k') with rfl | hk'_pos
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp
  · induction k, hk' using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine Nat.le_of_mul_le_mul_left ?_ (lt_of_lt_of_le hk'_pos hm)
      calc
        m * ((m + 1) * Nat.choose k' d) = (m + 1) * (m * Nat.choose k' d) := by ring
        _ ≤ (m + 1) * (k' * Nat.choose m d) := Nat.mul_le_mul_left (m + 1) ih
        _ = k' * ((m + 1) * Nat.choose m d) := by ring
        _ ≤ k' * (m * Nat.choose (m + 1) d) :=
            Nat.mul_le_mul_left k' (succ_mul_choose_le_mul_succ_choose hd)
        _ = m * (k' * Nat.choose (m + 1) d) := by ring

private lemma choose_lt_choose_of_lt {d k k' : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) :
    Nat.choose k' d < Nat.choose k d := by
  by_cases hdk' : d ≤ k'
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have he_pos : 0 < Nat.choose k' e := Nat.choose_pos (by omega)
    have hsucc := Nat.choose_le_choose (e + 1) hk'
    rw [Nat.choose_succ_succ] at hsucc
    change Nat.choose k' e + Nat.choose k' (e + 1) ≤ Nat.choose k (e + 1) at hsucc
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.choose_pos hdk

/-- Secant-slope inequality `((k - k' : ℕ) : ℝ) / (Nat.choose k d - Nat.choose k' d : ℕ) ≤
k / Nat.choose k d` for `1 ≤ d ≤ k` and `k' < k`. -/
theorem sub_choose_div_ge_div {d k k' : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) :
    ((k - k' : ℕ) : ℝ) / ((Nat.choose k d - Nat.choose k' d : ℕ) : ℝ) ≤
      (k : ℝ) / (Nat.choose k d : ℝ) := by
  have hlt : Nat.choose k' d < Nat.choose k d := choose_lt_choose_of_lt hd hdk hk'
  have hsub_pos : (0 : ℝ) < ((Nat.choose k d - Nat.choose k' d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hch_pos : (0 : ℝ) < (Nat.choose k d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  rw [div_le_div_iff₀ hsub_pos hch_pos, Nat.cast_sub hk'.le, Nat.cast_sub hlt.le]
  have hmul : (k : ℝ) * (Nat.choose k' d : ℝ) ≤ (k' : ℝ) * (Nat.choose k d : ℝ) := by
    exact_mod_cast mul_choose_le_mul_choose hd hk'.le
  linarith

end BinomialBounds

/-! ### 2. Overlap Packings and Maximal Overlap Packings -/

section OverlapPacking

section Decidable

variable {α : Type*} [DecidableEq α]

/-- A finite set family `C` is a `(k, r)`-overlap packing if every member `s ∈ C` has cardinality
`k` and every two distinct members `s, t ∈ C` satisfy `(s ∩ t).card < r`. -/
def IsOverlapPacking (k r : ℕ) (C : Finset (Finset α)) : Prop :=
  (∀ s ∈ C, s.card = k) ∧ (∀ s ∈ C, ∀ t ∈ C, s ≠ t → (s ∩ t).card < r)

/-- Definitional unfolding of `Finset.IsOverlapPacking`. -/
theorem isOverlapPacking_def (k r : ℕ) (C : Finset (Finset α)) :
    IsOverlapPacking k r C =
      ((∀ s ∈ C, s.card = k) ∧ (∀ s ∈ C, ∀ t ∈ C, s ≠ t → (s ∩ t).card < r)) := by
  rfl

@[simp, grind =]
theorem isOverlapPacking_iff {k r : ℕ} {C : Finset (Finset α)} :
    IsOverlapPacking k r C ↔
      (∀ s ∈ C, s.card = k) ∧ (∀ s ∈ C, ∀ t ∈ C, s ≠ t → (s ∩ t).card < r) :=
  Iff.rfl

/-- The empty family is a `(k, r)`-overlap packing for all `k` and `r`. -/
theorem isOverlapPacking_empty (k r : ℕ) : IsOverlapPacking k r (∅ : Finset (Finset α)) := by
  simp

/-- A singleton family `{s}` with `s.card = k` is a `(k, r)`-overlap packing for every `r`. -/
theorem isOverlapPacking_singleton {s : Finset α} {k : ℕ} (hs : s.card = k) (r : ℕ) :
    IsOverlapPacking k r ({s} : Finset (Finset α)) := by
  simp [hs]

/-- Every member of a `(k, r)`-overlap packing has cardinality `k`. -/
theorem IsOverlapPacking.card_eq {k r : ℕ} {C : Finset (Finset α)}
    (hC : IsOverlapPacking k r C) {s : Finset α} (hs : s ∈ C) : s.card = k :=
  hC.1 s hs

/-- Distinct members of a `(k, r)`-overlap packing intersect in fewer than `r` elements. -/
theorem IsOverlapPacking.card_inter_lt {k r : ℕ} {C : Finset (Finset α)}
    (hC : IsOverlapPacking k r C) {s t : Finset α} (hs : s ∈ C) (ht : t ∈ C) (hne : s ≠ t) :
    (s ∩ t).card < r :=
  hC.2 s hs t ht hne

/-- Any subfamily of a `(k, r)`-overlap packing is a `(k, r)`-overlap packing. -/
theorem IsOverlapPacking.subset {k r : ℕ} {C D : Finset (Finset α)}
    (hDC : D ⊆ C) (hC : IsOverlapPacking k r C) : IsOverlapPacking k r D :=
  ⟨fun s hs ↦ hC.1 s (hDC hs), fun s hs t ht hne ↦ hC.2 s (hDC hs) t (hDC ht) hne⟩

/-- Relaxing the overlap threshold from `r₁` to `r₂ ≥ r₁` preserves `Finset.IsOverlapPacking`. -/
theorem IsOverlapPacking.mono {k r₁ r₂ : ℕ} {C : Finset (Finset α)}
    (hr : r₁ ≤ r₂) (hC : IsOverlapPacking k r₁ C) : IsOverlapPacking k r₂ C :=
  ⟨hC.1, fun s hs t ht hne ↦ lt_of_lt_of_le (hC.2 s hs t ht hne) hr⟩

/-- Inserting a `k`-element set `s` whose intersection with every distinct `t ∈ C` has size `< r`
preserves `Finset.IsOverlapPacking`. -/
theorem IsOverlapPacking.insert {k r : ℕ} {C : Finset (Finset α)} {s : Finset α}
    (hC : IsOverlapPacking k r C) (hs : s.card = k)
    (hinter : ∀ t ∈ C, t ≠ s → (s ∩ t).card < r) : IsOverlapPacking k r (insert s C) := by
  refine ⟨fun u hu ↦ ?_, fun u hu v hv hne ↦ ?_⟩
  · rcases mem_insert.mp hu with rfl | huC
    · exact hs
    · exact hC.1 u huC
  · rcases mem_insert.mp hu with rfl | huC <;> rcases mem_insert.mp hv with rfl | hvC
    · exact absurd rfl hne
    · exact hinter v hvC hne.symm
    · rw [inter_comm]; exact hinter u huC hne
    · exact hC.2 u huC v hvC hne

/-- Transporting a `(k, r)`-overlap packing along an embedding `e : α ↪ β` preserves
`Finset.IsOverlapPacking`. -/
theorem IsOverlapPacking.map_embedding {β : Type*} [DecidableEq β] (e : α ↪ β)
    {k r : ℕ} {C : Finset (Finset α)} (hC : IsOverlapPacking k r C) :
    IsOverlapPacking k r (C.image fun s ↦ s.map e) := by
  refine ⟨fun u hu ↦ ?_, fun u hu v hv hne ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
    rw [card_map, hC.1 s hs]
  · obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    rw [← map_inter, card_map]
    exact hC.2 s hs t ht fun h ↦ hne (congrArg (fun w ↦ w.map e) h)

end Decidable

section Fintype

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every `(k, r)`-overlap packing on a `Fintype` ground set is contained in
`(univ : Finset α).powersetCard k`. -/
theorem IsOverlapPacking.subset_powersetCard_univ {k r : ℕ} {C : Finset (Finset α)}
    (hC : IsOverlapPacking k r C) : C ⊆ (univ : Finset α).powersetCard k :=
  fun s hs ↦ mem_powersetCard.mpr ⟨subset_univ s, hC.1 s hs⟩

/-- A finite set family `C` is a maximal `(k, r)`-overlap packing on `α` if it is a
`(k, r)`-overlap packing and every `k`-element subset `s ∉ C` intersects some member `t ∈ C` in at
least `r` elements. -/
def IsMaximalOverlapPacking (k r : ℕ) (C : Finset (Finset α)) : Prop :=
  IsOverlapPacking k r C ∧
    ∀ s ∈ (univ : Finset α).powersetCard k, s ∉ C → ∃ t ∈ C, r ≤ (s ∩ t).card

/-- Definitional unfolding of `Finset.IsMaximalOverlapPacking`. -/
theorem isMaximalOverlapPacking_def (k r : ℕ) (C : Finset (Finset α)) :
    IsMaximalOverlapPacking k r C =
      (IsOverlapPacking k r C ∧
        ∀ s ∈ (univ : Finset α).powersetCard k, s ∉ C → ∃ t ∈ C, r ≤ (s ∩ t).card) := by
  rfl

@[simp, grind =]
theorem isMaximalOverlapPacking_iff {k r : ℕ} {C : Finset (Finset α)} :
    IsMaximalOverlapPacking k r C ↔
      IsOverlapPacking k r C ∧
        ∀ s ∈ (univ : Finset α).powersetCard k, s ∉ C → ∃ t ∈ C, r ≤ (s ∩ t).card :=
  Iff.rfl

/-- Underlying `(k, r)`-overlap packing of a maximal `(k, r)`-overlap packing. -/
theorem IsMaximalOverlapPacking.isOverlapPacking {k r : ℕ} {C : Finset (Finset α)}
    (hC : IsMaximalOverlapPacking k r C) : IsOverlapPacking k r C :=
  hC.1

/-- Every maximal `(k, r)`-overlap packing is a subset of `(univ : Finset α).powersetCard k`. -/
theorem IsMaximalOverlapPacking.subset_powersetCard_univ {k r : ℕ} {C : Finset (Finset α)}
    (hC : IsMaximalOverlapPacking k r C) : C ⊆ (univ : Finset α).powersetCard k :=
  hC.1.subset_powersetCard_univ

/-- Every `k`-element subset `s ∉ C` meets some `t ∈ C` in at least `r` elements. -/
theorem IsMaximalOverlapPacking.exists_le_card_inter_of_notMem {k r : ℕ}
    {C : Finset (Finset α)} (hC : IsMaximalOverlapPacking k r C) {s : Finset α}
    (hs : s ∈ (univ : Finset α).powersetCard k) (hsC : s ∉ C) : ∃ t ∈ C, r ≤ (s ∩ t).card :=
  hC.2 s hs hsC

/-- When `r ≤ k`, every `k`-element subset `s` of `α` meets some `t ∈ C` in at least `r`
elements. -/
theorem IsMaximalOverlapPacking.exists_le_card_inter {k r : ℕ} {C : Finset (Finset α)}
    (hr : r ≤ k) (hC : IsMaximalOverlapPacking k r C) {s : Finset α}
    (hs : s ∈ (univ : Finset α).powersetCard k) : ∃ t ∈ C, r ≤ (s ∩ t).card := by
  by_cases hsC : s ∈ C
  · exact ⟨s, hsC, by rw [inter_self, (mem_powersetCard.mp hs).2]; exact hr⟩
  · exact hC.2 s hs hsC

end Fintype

end OverlapPacking

/-! ### 3. Johnson Overlap Balls and Exact Slice Enumeration -/

section OverlapBall

/-- Cardinality `∑ l ∈ Icc r k, Nat.choose k l * Nat.choose (p - k) (k - l)` of the Johnson overlap
ball `{t ∈ univ.powersetCard k | r ≤ (s ∩ t).card}` around a `k`-element subset of a `p`-element
ground set. -/
def overlapBallCard (p k r : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc r k, Nat.choose k l * Nat.choose (p - k) (k - l)

/-- Definitional unfolding of `Finset.overlapBallCard`. -/
theorem overlapBallCard_def (p k r : ℕ) :
    overlapBallCard p k r =
      ∑ l ∈ Finset.Icc r k, Nat.choose k l * Nat.choose (p - k) (k - l) := by
  rfl

@[simp, grind =]
theorem overlapBallCard_self (p k : ℕ) : overlapBallCard p k k = 1 := by
  simp [overlapBallCard]

/-- When `k < r`, the overlap ball index interval `Icc r k` is empty, so
`overlapBallCard p k r = 0`. -/
theorem overlapBallCard_eq_zero_of_lt {p k r : ℕ} (hkr : k < r) : overlapBallCard p k r = 0 := by
  rw [overlapBallCard_def, Icc_eq_empty (by omega), sum_empty]

/-- At `r = 0` with `k ≤ p`, Vandermonde convolution evaluates `overlapBallCard p k 0` to
`Nat.choose p k`. -/
theorem overlapBallCard_zero {p k : ℕ} (hkp : k ≤ p) : overlapBallCard p k 0 = Nat.choose p k := by
  have hIcc : Icc 0 k = range (k + 1) := by ext l; simp
  rw [overlapBallCard_def, hIcc]
  have hsum : ∑ l ∈ range (k + 1), Nat.choose k l * Nat.choose (p - k) (k - l) =
      ∑ ij ∈ antidiagonal k, Nat.choose k ij.1 * Nat.choose (p - k) ij.2 := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hsum, ← Nat.add_choose_eq, Nat.add_sub_of_le hkp]

/-- Whenever `r ≤ k`, the `l = k` summand equals `1`, so `0 < overlapBallCard p k r`. -/
theorem overlapBallCard_pos {p k r : ℕ} (hrk : r ≤ k) : 0 < overlapBallCard p k r := by
  rw [overlapBallCard_def]
  have hle := single_le_sum (f := fun l ↦ Nat.choose k l * Nat.choose (p - k) (k - l))
    (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨hrk, le_rfl⟩)
  simp only [Nat.choose_self, tsub_self, Nat.choose_zero_right, mul_one] at hle
  omega

/-- Increasing the required overlap threshold shrinks `Finset.overlapBallCard`. -/
theorem overlapBallCard_anti_right {p k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    overlapBallCard p k r₂ ≤ overlapBallCard p k r₁ := by
  rw [overlapBallCard_def, overlapBallCard_def]
  exact sum_le_sum_of_subset (Icc_subset_Icc_left hr)

/-- Enlarging the ground-set size `p` monotonically increases `Finset.overlapBallCard`. -/
theorem overlapBallCard_mono_left {p₁ p₂ k r : ℕ} (hp : p₁ ≤ p₂) :
    overlapBallCard p₁ k r ≤ overlapBallCard p₂ k r := by
  rw [overlapBallCard_def, overlapBallCard_def]
  refine sum_le_sum fun l _ ↦ ?_
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hp k))

/-- Exact cardinality of the Johnson overlap ball around a `k`-element set `s : Finset α`, proved
by the intersection-complement bijection `t ↦ (t ∩ s, t \ s)`. -/
theorem card_filter_overlap_ge_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {s : Finset α} (hs : s.card = k) (r : ℕ) :
    (((univ : Finset α).powersetCard k).filter fun t ↦ r ≤ (s ∩ t).card).card =
      overlapBallCard (Fintype.card α) k r := by
  have hbij :
      (((univ : Finset α).powersetCard k).filter fun t ↦ r ≤ (s ∩ t).card).card =
        ((Finset.Icc r k).sigma fun l ↦
          s.powersetCard l ×ˢ (univ \ s).powersetCard (k - l)).card := by
    refine card_bij (fun t _ ↦ ⟨(t ∩ s).card, (t ∩ s, t \ s)⟩) ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_powersetCard, mem_sigma, mem_Icc, mem_product] at ht ⊢
      have hts_eq : (t ∩ s).card = (s ∩ t).card := by rw [inter_comm]
      have hts_le : (t ∩ s).card ≤ k := (card_le_card inter_subset_right).trans_eq hs
      have hsdiff_card : (t \ s).card = k - (t ∩ s).card := by
        have hadd := card_sdiff_add_card_inter t s; omega
      exact ⟨⟨hts_eq ▸ ht.2, hts_le⟩, ⟨inter_subset_right, trivial⟩,
        ⟨sdiff_subset_sdiff (subset_univ t) Subset.rfl, hsdiff_card⟩⟩
    · intro t₁ _ t₂ _ heq
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      rw [← sdiff_union_inter t₁ s, ← sdiff_union_inter t₂ s, heq.2.1, heq.2.2]
    · rintro ⟨l, u, v⟩ huv
      simp only [mem_sigma, mem_Icc, mem_product, mem_powersetCard] at huv
      rcases huv with ⟨⟨hrl, hlk⟩, ⟨hus, hucard⟩, ⟨hvs, hvcard⟩⟩
      have hdisj_vs : Disjoint v s := Disjoint.mono_left hvs disjoint_sdiff_self_left
      have hdisj_uv : Disjoint u v := Disjoint.mono_left hus hdisj_vs.symm
      have hinter_eq : (u ∪ v) ∩ s = u := by
        ext x
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hxuv, hxs⟩ ↦ hxuv.resolve_right fun hxv ↦ disjoint_left.mp hdisj_vs hxv hxs,
          fun hxu ↦ ⟨Or.inl hxu, hus hxu⟩⟩
      have hsdiff_eq : (u ∪ v) \ s = v := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hus, empty_union,
          hdisj_vs.sdiff_eq_left]
      have hcard_uv : (u ∪ v).card = k := by
        rw [card_union_of_disjoint hdisj_uv, hucard, hvcard]; omega
      refine ⟨u ∪ v, ?_, ?_⟩
      · simp only [mem_filter, mem_powersetCard]
        exact ⟨⟨subset_univ _, hcard_uv⟩, by rw [inter_comm, hinter_eq, hucard]; exact hrl⟩
      · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq]
        exact ⟨by rw [hinter_eq, hucard], hinter_eq, hsdiff_eq⟩
  have hs_compl : (univ \ s).card = Fintype.card α - k := by
    rw [card_sdiff, inter_univ, card_univ, hs]
  rw [hbij, card_sigma, overlapBallCard_def]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [card_product, card_powersetCard, card_powersetCard, hs, hs_compl]

end OverlapBall

/-! ### 4. Greedy Gilbert–Varshamov Bounds, Sharpness, and Non-Vacuity Witnesses -/

section GilbertVarshamov

section Decidable

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Covering volume lower bound: for any maximal `(k, r)`-overlap packing `C` on `α` with `r ≤ k`,
`Nat.choose (Fintype.card α) k ≤ C.card * overlapBallCard (Fintype.card α) k r`. -/
theorem IsMaximalOverlapPacking.choose_le_card_mul_overlapBallCard {k r : ℕ}
    {C : Finset (Finset α)} (hr : r ≤ k) (hC : IsMaximalOverlapPacking k r C) :
    Nat.choose (Fintype.card α) k ≤ C.card * overlapBallCard (Fintype.card α) k r := by
  have hcov : (univ : Finset α).powersetCard k ⊆
      C.biUnion fun t ↦ ((univ : Finset α).powersetCard k).filter fun s ↦ r ≤ (t ∩ s).card := by
    intro s hs
    obtain ⟨t, htC, hst⟩ := hC.exists_le_card_inter hr hs
    rw [inter_comm] at hst
    exact mem_biUnion.mpr ⟨t, htC, mem_filter.mpr ⟨hs, hst⟩⟩
  calc
    Nat.choose (Fintype.card α) k
        = ((univ : Finset α).powersetCard k).card := by rw [card_powersetCard, card_univ]
    _ ≤ (C.biUnion fun t ↦
          ((univ : Finset α).powersetCard k).filter fun s ↦ r ≤ (t ∩ s).card).card :=
        card_le_card hcov
    _ ≤ ∑ t ∈ C, (((univ : Finset α).powersetCard k).filter fun s ↦ r ≤ (t ∩ s).card).card :=
        card_biUnion_le
    _ = ∑ _t ∈ C, overlapBallCard (Fintype.card α) k r :=
        sum_congr rfl fun t ht ↦ card_filter_overlap_ge_eq (hC.1.card_eq ht) r
    _ = C.card * overlapBallCard (Fintype.card α) k r := by rw [sum_const, smul_eq_mul]

private lemma exists_overlapPacking_pool (k r : ℕ) :
    ∀ n : ℕ, ∀ U : Finset (Finset α), U.card = n → U ⊆ (univ : Finset α).powersetCard k →
      ∃ C : Finset (Finset α),
        C ⊆ U ∧ IsOverlapPacking k r C ∧
          (∀ u ∈ U, u ∉ C → ∃ t ∈ C, r ≤ (u ∩ t).card) ∧
          (r ≤ k → U.card ≤ C.card * overlapBallCard (Fintype.card α) k r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hUcard hUsub
    rcases U.eq_empty_or_nonempty with rfl | ⟨s, hsU⟩
    · exact ⟨∅, Subset.rfl, isOverlapPacking_empty k r, by simp, fun _ ↦ by simp⟩
    · have hs_card : s.card = k := (mem_powersetCard.mp (hUsub hsU)).2
      let U' : Finset (Finset α) := U.filter fun t ↦ t ≠ s ∧ ¬ r ≤ (s ∩ t).card
      have hs_notMem : s ∉ U' := by simp [U']
      have hU'_lt : U'.card < n := by
        have hsub : U' ⊆ U.erase s :=
          fun t ht ↦ mem_erase.mpr ⟨(mem_filter.mp ht).2.1, (mem_filter.mp ht).1⟩
        exact (card_le_card hsub).trans_lt ((card_erase_lt_of_mem hsU).trans_eq hUcard)
      obtain ⟨C', hC'sub, hC'pack, hC'max, hC'vol⟩ :=
        ih U'.card hU'_lt U' rfl ((filter_subset _ U).trans hUsub)
      have hsC' : s ∉ C' := fun hsC ↦ hs_notMem (hC'sub hsC)
      refine ⟨insert s C', insert_subset_iff.mpr ⟨hsU, hC'sub.trans (filter_subset _ U)⟩,
        hC'pack.insert hs_card (fun t ht _ ↦ Nat.lt_of_not_le (mem_filter.mp (hC'sub ht)).2.2),
        ?_, ?_⟩
      · intro u huU huC
        have hus : u ≠ s := fun h ↦ huC (h ▸ mem_insert_self s C')
        have huC' : u ∉ C' := fun h ↦ huC (mem_insert_of_mem h)
        by_cases hsu : r ≤ (s ∩ u).card
        · exact ⟨s, mem_insert_self s C', by rwa [inter_comm]⟩
        · obtain ⟨t, htC', htu⟩ := hC'max u (mem_filter.mpr ⟨huU, hus, hsu⟩) huC'
          exact ⟨t, mem_insert_of_mem htC', htu⟩
      · intro hrk
        have hU'_eq : U' = U.filter (fun t ↦ ¬ r ≤ (s ∩ t).card) := by
          ext t
          simp only [U', mem_filter, and_congr_right_iff]
          exact fun _ ↦ ⟨fun h ↦ h.2, fun hnot ↦
            ⟨by rintro rfl; exact hnot (by rw [inter_self, hs_card]; exact hrk), hnot⟩⟩
        have hball_le : (U.filter fun t ↦ r ≤ (s ∩ t).card).card ≤
            overlapBallCard (Fintype.card α) k r := by
          rw [← card_filter_overlap_ge_eq hs_card r]
          exact card_le_card (filter_subset_filter _ hUsub)
        have hsplit : U.card = (U.filter fun t ↦ r ≤ (s ∩ t).card).card + U'.card := by
          rw [hU'_eq]
          exact (card_filter_add_card_filter_not fun t ↦ r ≤ (s ∩ t).card).symm
        calc
          U.card = (U.filter fun t ↦ r ≤ (s ∩ t).card).card + U'.card := hsplit
          _ ≤ overlapBallCard (Fintype.card α) k r +
                C'.card * overlapBallCard (Fintype.card α) k r :=
              Nat.add_le_add hball_le (hC'vol hrk)
          _ = (insert s C').card * overlapBallCard (Fintype.card α) k r := by
              rw [card_insert_of_notMem hsC']; ring

/-- Unconditional existence of a maximal `(k, r)`-overlap packing on any `Fintype` ground set `α`
for all `k, r : ℕ`. -/
theorem exists_maximalOverlapPacking (k r : ℕ) :
    ∃ C : Finset (Finset α), IsMaximalOverlapPacking k r C := by
  obtain ⟨C, _, hpack, hmax, _⟩ :=
    exists_overlapPacking_pool (α := α) k r ((univ : Finset α).powersetCard k).card
      ((univ : Finset α).powersetCard k) rfl Subset.rfl
  exact ⟨C, hpack, hmax⟩

/-- Greedy Gilbert–Varshamov theorem for the Johnson scheme: for every `r ≤ k`, there exists a
maximal `(k, r)`-overlap packing `C` on `α` satisfying
`Nat.choose (Fintype.card α) k ≤ C.card * overlapBallCard (Fintype.card α) k r`. -/
theorem exists_maximalOverlapPacking_card_ge {k r : ℕ} (hr : r ≤ k) :
    ∃ C : Finset (Finset α),
      IsMaximalOverlapPacking k r C ∧
        Nat.choose (Fintype.card α) k ≤
          C.card * overlapBallCard (Fintype.card α) k r := by
  obtain ⟨C, _, hpack, hmax, hvol⟩ :=
    exists_overlapPacking_pool (α := α) k r ((univ : Finset α).powersetCard k).card
      ((univ : Finset α).powersetCard k) rfl Subset.rfl
  refine ⟨C, ⟨hpack, hmax⟩, ?_⟩
  simpa [card_powersetCard, card_univ] using hvol hr

end Decidable

/-- Sharpness of the hypothesis `r ≤ k` in `Finset.exists_maximalOverlapPacking_card_ge`: whenever
`k ≤ Fintype.card α` and `k < r`, no family `C` satisfies the volume inequality. -/
theorem not_exists_choose_le_card_mul_overlapBallCard_of_lt {α : Type*} [Fintype α] {k r : ℕ}
    (hkp : k ≤ Fintype.card α) (hkr : k < r) :
    ¬ ∃ C : Finset (Finset α),
      Nat.choose (Fintype.card α) k ≤ C.card * overlapBallCard (Fintype.card α) k r := by
  rintro ⟨C, hle⟩
  rw [overlapBallCard_eq_zero_of_lt hkr, mul_zero] at hle
  exact Nat.not_lt_zero _ (lt_of_lt_of_le (Nat.choose_pos hkp) hle)

end GilbertVarshamov

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 4`: `{{0, 1}, {2, 3}}` is a maximal `(2, 1)`-overlap packing of
cardinality `2` with `overlapBallCard 4 2 1 = 5` and `Nat.choose 4 2 ≤ 2 * 5`. -/
theorem exists_isMaximalOverlapPacking_fin_four :
    ∃ C : Finset (Finset (Fin 4)),
      IsMaximalOverlapPacking 2 1 C ∧ C.card = 2 ∧
        overlapBallCard 4 2 1 = 5 ∧ Nat.choose 4 2 ≤ C.card * overlapBallCard 4 2 1 := by
  refine ⟨{{0, 1}, {2, 3}}, ?_, by decide, by decide, by decide⟩
  rw [isMaximalOverlapPacking_iff, isOverlapPacking_iff]
  decide

/-- Non-vacuity witness on `Fin 6`: there exists a `(3, 2)`-overlap packing of `3`-element subsets
of `Fin 6` of cardinality `4`. -/
theorem exists_isOverlapPacking_fin_six :
    ∃ C : Finset (Finset (Fin 6)), IsOverlapPacking 3 2 C ∧ C.card = 4 := by
  refine ⟨{{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}, ?_, by decide⟩
  rw [isOverlapPacking_iff]
  decide

end Witnesses

end

end Finset
