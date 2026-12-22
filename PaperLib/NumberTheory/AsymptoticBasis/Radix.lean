module

public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radix Digits, Multi-Summand Carries, and g-Adic Digit-Support Sets

This module develops the positional base-`g` digit extraction API `Nat.radixDigit`, the
multi-summand base-`g` carry sequence `Nat.multiRadixCarry`, and the `g`-adic digit-support set
`Nat.gadicSet` associated with a set of digit positions `W ⊆ ℕ`.

## Main declarations

- `Nat.radixDigit`, `Nat.radixDigit_def`, `Nat.radixDigit_zero`, `Nat.radixDigit_lt`,
  `Nat.radixDigit_le_pred`, `Nat.radixDigit_of_lt_pow`: positional base-`g` digit extraction
  `(z / g ^ r) % g` and elementary bounds.
- `Nat.mod_pow_eq_sum_radixDigit`, `Nat.eq_sum_radixDigit_of_lt_pow`,
  `Nat.sum_radixDigit_mul_pow_lt`, `Nat.radixDigit_sum_range`, `Nat.radixDigit_sum_finset`,
  `Nat.sum_finset_lt_pow_of_lt`, `Nat.eq_of_forall_radixDigit_eq`, `Nat.radixDigit_mul_pow`,
  `Nat.exists_min_max_radixDigit_pos`: uniqueness, finite-sum inversion, and extremal nonzero digit
  positions for base-`g` expansions.
- `Nat.ncard_lt_pow_radixDigit_eq_zero_off`, `Nat.ncard_lt_pow_radixDigit_ne`: exact cardinality
  formulas for intervals `[0, g ^ m)` under digit-support and digit-avoidance constraints.
- `Nat.multiRadixCarry`, `Nat.multiRadixCarry_def`, `Nat.multiRadixCarry_zero`,
  `Nat.multiRadixCarry_succ`, `Nat.multiRadixCarry_le`, `Nat.sum_radixDigit_add_multiRadixCarry`,
  `Nat.multiRadixCarry_eq_zero_of_sum_lt`, `Nat.radixDigit_fin_sum_of_sum_lt`: multi-summand
  base-`g` carry sequence, sharp `h - 1` upper bound, exact carry recurrence, and carry-free digit
  additivity.
- `Nat.gadicSet`, `Nat.gadicSet_def`, `Nat.gadicSet_empty`, `Nat.zero_notMem_gadicSet`,
  `Nat.pos_of_mem_gadicSet`, `Nat.mem_gadicSet_iff`, `Nat.radixDigit_eq_zero_of_mem_gadicSet`,
  `Nat.gadicSet_mono`, `Nat.mul_pow_mem_gadicSet`, `Nat.disjoint_gadicSet_of_disjoint`,
  `Nat.existsUnique_mem_gadicSet_of_mem_iUnion`, `Nat.gadicSet_biUnion_Ico_eq_gadicSet_pow`:
  `g`-adic digit-support sets `A_g(W)`, digit-support characterization, disjointness from disjoint
  supports, and block-base reindexing `A_g(⋃_{m ∈ V} [m t, (m + 1) t)) = A_{g ^ t}(V)`.

## References

* Min Tang, *Minimal asymptotic \(g\)-adic bases from arbitrary partitions*, arXiv:2610.23152
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Positional Radix Digits -/

/-- The `r`-th base-`g` digit `(z / g ^ r) % g` of a natural number `z`. -/
def radixDigit (g r z : ℕ) : ℕ :=
  (z / g ^ r) % g

/-- Definitional formula for `Nat.radixDigit`. -/
theorem radixDigit_def (g r z : ℕ) : radixDigit g r z = (z / g ^ r) % g :=
  rfl

/-- Every base-`g` digit of `0` is `0`. -/
@[simp, grind =]
theorem radixDigit_zero (g r : ℕ) : radixDigit g r 0 = 0 := by
  simp [radixDigit]

/-- For a positive base `g`, every base-`g` digit is strictly less than `g`. -/
theorem radixDigit_lt {g : ℕ} (hg : 0 < g) (r z : ℕ) : radixDigit g r z < g :=
  Nat.mod_lt _ hg

/-- For a positive base `g`, every base-`g` digit is at most `g - 1`. -/
theorem radixDigit_le_pred {g : ℕ} (hg : 0 < g) (r z : ℕ) : radixDigit g r z ≤ g - 1 :=
  Nat.le_sub_one_of_lt (radixDigit_lt hg r z)

/-- If `z < g ^ r`, then the `r`-th base-`g` digit of `z` vanishes. -/
theorem radixDigit_of_lt_pow {g r z : ℕ} (hz : z < g ^ r) : radixDigit g r z = 0 := by
  rw [radixDigit, Nat.div_eq_of_lt hz, Nat.zero_mod]

/-- Truncating `z` modulo `g ^ R` recovers the partial base-`g` expansion up to `R - 1`. -/
theorem mod_pow_eq_sum_radixDigit {g : ℕ} (hg : 0 < g) (R z : ℕ) :
    z % g ^ R = ∑ r ∈ Finset.range R, radixDigit g r z * g ^ r := by
  induction R with
  | zero => simp [Nat.mod_one]
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hpow : 0 < g ^ R := Nat.pow_pos hg
    have hdiv_mod : z % (g ^ R * g) = z % g ^ R + g ^ R * ((z / g ^ R) % g) := by
      have h1 : z = g ^ R * (z / g ^ R) + z % g ^ R := (Nat.div_add_mod z (g ^ R)).symm
      have h2 : z / g ^ R = g * ((z / g ^ R) / g) + (z / g ^ R) % g :=
        (Nat.div_add_mod (z / g ^ R) g).symm
      have hlt1 : z % g ^ R < g ^ R := Nat.mod_lt z hpow
      have hlt2 : (z / g ^ R) % g < g := Nat.mod_lt _ hg
      have hsum_lt : z % g ^ R + g ^ R * ((z / g ^ R) % g) < g ^ R * g := by
        have hle : (z / g ^ R) % g + 1 ≤ g := hlt2
        calc
          z % g ^ R + g ^ R * ((z / g ^ R) % g)
              < g ^ R + g ^ R * ((z / g ^ R) % g) := Nat.add_lt_add_right hlt1 _
          _ = g ^ R * (((z / g ^ R) % g) + 1) := by ring
          _ ≤ g ^ R * g := Nat.mul_le_mul_left _ hle
      have hz_eq :
          z = (z % g ^ R + g ^ R * ((z / g ^ R) % g)) + (g ^ R * g) * ((z / g ^ R) / g) := by
        calc
          z = g ^ R * (z / g ^ R) + z % g ^ R := h1
          _ = g ^ R * (g * ((z / g ^ R) / g) + (z / g ^ R) % g) + z % g ^ R := by rw [← h2]
          _ = (z % g ^ R + g ^ R * ((z / g ^ R) % g)) + (g ^ R * g) * ((z / g ^ R) / g) := by
              ring
      conv_lhs => rw [hz_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
    rw [Nat.pow_succ, hdiv_mod, radixDigit, mul_comm (g ^ R)]

/-- Every natural number `z < g ^ R` equals its base-`g` digit expansion of length `R`. -/
theorem eq_sum_radixDigit_of_lt_pow {g R z : ℕ} (hg : 0 < g) (hz : z < g ^ R) :
    z = ∑ r ∈ Finset.range R, radixDigit g r z * g ^ r := by
  conv_lhs => rw [← Nat.mod_eq_of_lt hz]
  exact mod_pow_eq_sum_radixDigit hg R z

/-- Any base-`g` linear combination of length `R` with coefficients strictly below `g` is strictly
less than `g ^ R`. -/
theorem sum_radixDigit_mul_pow_lt {g R : ℕ} (hg : 2 ≤ g) {a : ℕ → ℕ}
    (ha : ∀ r < R, a r < g) : ∑ r ∈ Finset.range R, a r * g ^ r < g ^ R := by
  induction R with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Nat.pow_pos (Nat.zero_lt_of_lt hg)
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have hlt : ∑ r ∈ Finset.range R, a r * g ^ r < g ^ R :=
      ih fun r hr ↦ ha r (Nat.lt_succ_of_lt hr)
    have haR : a R + 1 ≤ g := ha R (Nat.lt_succ_self R)
    calc
      (∑ r ∈ Finset.range R, a r * g ^ r) + a R * g ^ R
          < g ^ R + a R * g ^ R := Nat.add_lt_add_right hlt _
      _ = g ^ R * (a R + 1) := by ring
      _ ≤ g ^ R * g := Nat.mul_le_mul_left _ haR

/-- Extracting the `r`-th base-`g` digit from `∑ s ∈ Finset.range R, a s * g ^ s` with digits
`a s < g` recovers `a r` for `r < R` and `0` otherwise. -/
theorem radixDigit_sum_range {g R : ℕ} (hg : 2 ≤ g) {a : ℕ → ℕ}
    (ha : ∀ r < R, a r < g) (r : ℕ) :
    radixDigit g r (∑ s ∈ Finset.range R, a s * g ^ s) = if r < R then a r else 0 := by
  by_cases hr : r < R
  · rw [ite_eq_left hr]
    have hg0 : 0 < g := by omega
    have hpow_pos : 0 < g ^ r := Nat.pow_pos hg0
    have hsplit :
        ∑ s ∈ Finset.range R, a s * g ^ s =
          (∑ s ∈ Finset.range r, a s * g ^ s) +
            (a r + g * ∑ t ∈ Finset.range (R - 1 - r), a (r + 1 + t) * g ^ t) * g ^ r := by
      have hR : R = (r + 1) + (R - 1 - r) := by omega
      conv_lhs => rw [hR]
      rw [Finset.sum_range_add, Finset.sum_range_succ]
      have htail :
          ∑ t ∈ Finset.range (R - 1 - r), a (r + 1 + t) * g ^ (r + 1 + t) =
            (g * ∑ t ∈ Finset.range (R - 1 - r), a (r + 1 + t) * g ^ t) * g ^ r := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show r + 1 + t = r + t + 1 by omega, Nat.pow_succ, Nat.pow_add]
        ring
      rw [htail]
      ring
    have hlow : ∑ s ∈ Finset.range r, a s * g ^ s < g ^ r :=
      sum_radixDigit_mul_pow_lt hg fun s hs ↦ ha s (Nat.lt_trans hs hr)
    rw [hsplit, radixDigit, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha r hr)]
  · rw [ite_eq_right hr]
    have hle : R ≤ r := Nat.le_of_not_lt hr
    have hlt : ∑ s ∈ Finset.range R, a s * g ^ s < g ^ r :=
      lt_of_lt_of_le (sum_radixDigit_mul_pow_lt hg ha) (Nat.pow_le_pow_right (by omega) hle)
    exact radixDigit_of_lt_pow hlt

/-- Extracting the `r`-th base-`g` digit from a finite sum `∑ f ∈ F, a f * g ^ f` with `a f < g`
recovers `a r` when `r ∈ F` and `0` otherwise. -/
theorem radixDigit_sum_finset {g : ℕ} (hg : 2 ≤ g) (F : Finset ℕ) {a : ℕ → ℕ}
    (ha : ∀ f ∈ F, a f < g) (r : ℕ) :
    radixDigit g r (∑ f ∈ F, a f * g ^ f) = if r ∈ F then a r else 0 := by
  classical
  let R : ℕ := F.sup id + r + 1
  have hrR : r < R := by omega
  have hsub : F ⊆ Finset.range R := by
    intro f hf
    rw [Finset.mem_range]
    have hle : f ≤ F.sup id := Finset.le_sup (f := id) hf
    omega
  let a' : ℕ → ℕ := fun s ↦ if s ∈ F then a s else 0
  have ha' : ∀ s < R, a' s < g := by
    intro s _
    dsimp [a']
    split_ifs with hs
    · exact ha s hs
    · omega
  have hsum : ∑ f ∈ F, a f * g ^ f = ∑ s ∈ Finset.range R, a' s * g ^ s := by
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun f hf ↦ ?_
      simp [a', hf]
    · intro s _ hs
      simp [a', hs]
  rw [hsum, radixDigit_sum_range hg ha' r, ite_eq_left hrR]

/-- A finite sum `∑ f ∈ F, a f * g ^ f` supported below `m` with digits `a f < g` is strictly less
than `g ^ m`. -/
theorem sum_finset_lt_pow_of_lt {g m : ℕ} (hg : 2 ≤ g) {F : Finset ℕ}
    (hF : ∀ f ∈ F, f < m) {a : ℕ → ℕ} (ha : ∀ f ∈ F, a f < g) :
    ∑ f ∈ F, a f * g ^ f < g ^ m := by
  classical
  have hsub : F ⊆ Finset.range m := fun f hf ↦ Finset.mem_range.mpr (hF f hf)
  let a' : ℕ → ℕ := fun s ↦ if s ∈ F then a s else 0
  have ha' : ∀ s < m, a' s < g := by
    intro s _
    dsimp [a']
    split_ifs with hs
    · exact ha s hs
    · omega
  have hsum : ∑ f ∈ F, a f * g ^ f = ∑ s ∈ Finset.range m, a' s * g ^ s := by
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun f hf ↦ ?_
      simp [a', hf]
    · intro s _ hs
      simp [a', hs]
  rw [hsum]
  exact sum_radixDigit_mul_pow_lt hg ha'

/-- Two natural numbers with identical base-`g` digits at all positions (`g ≥ 2`) are equal. -/
theorem eq_of_forall_radixDigit_eq {g x y : ℕ} (hg : 2 ≤ g)
    (h : ∀ r, radixDigit g r x = radixDigit g r y) : x = y := by
  let R := max x y
  have hg1 : 1 < g := by omega
  have hxR : x < g ^ R := lt_of_le_of_lt (le_max_left x y) (Nat.lt_pow_self hg1)
  have hyR : y < g ^ R := lt_of_le_of_lt (le_max_right x y) (Nat.lt_pow_self hg1)
  rw [eq_sum_radixDigit_of_lt_pow (by omega) hxR, eq_sum_radixDigit_of_lt_pow (by omega) hyR]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [h r]

/-- Base-`g` digits of a single monomial `c * g ^ r` with `c < g`. -/
theorem radixDigit_mul_pow {g r c : ℕ} (hg : 2 ≤ g) (hc : c < g) (s : ℕ) :
    radixDigit g s (c * g ^ r) = if s = r then c else 0 := by
  have h := radixDigit_sum_finset hg ({r} : Finset ℕ) (a := fun _ ↦ c) (fun _ _ ↦ hc) s
  simpa using h

/-- Every positive integer `n` has minimum and maximum nonzero base-`g` digit indices `k ≤ ℓ`
(`g ≥ 2`). -/
theorem exists_min_max_radixDigit_pos {g n : ℕ} (hg : 2 ≤ g) (hn : 0 < n) :
    ∃ k ℓ, k ≤ ℓ ∧ 0 < radixDigit g k n ∧ 0 < radixDigit g ℓ n ∧
      (∀ r < k, radixDigit g r n = 0) ∧ (∀ r > ℓ, radixDigit g r n = 0) := by
  have hg1 : 1 < g := by omega
  have hn_pow : n < g ^ n := Nat.lt_pow_self hg1
  let S : Finset ℕ := (Finset.range n).filter fun r ↦ 0 < radixDigit g r n
  have hS : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hzero : ∀ r ∈ Finset.range n, radixDigit g r n = 0 := by
      intro r hr
      by_contra hne
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨hr, Nat.pos_of_ne_zero hne⟩
      rw [hS_empty] at hmem
      exact absurd hmem (Finset.notMem_empty r)
    have hn_eq : n = 0 := by
      rw [eq_sum_radixDigit_of_lt_pow (by omega) hn_pow]
      exact Finset.sum_eq_zero fun r hr ↦ by rw [hzero r hr, zero_mul]
    omega
  refine ⟨S.min' hS, S.max' hS, Finset.min'_le S _ (Finset.max'_mem S hS),
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
    (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_, ?_⟩
  · intro r hr
    by_contra hne
    have hpos : 0 < radixDigit g r n := Nat.pos_of_ne_zero hne
    have hrn : r < n := by
      by_contra hrn
      have hge : g ^ n ≤ g ^ r := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hrn)
      have hz : radixDigit g r n = 0 := radixDigit_of_lt_pow (lt_of_lt_of_le hn_pow hge)
      omega
    have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrn, hpos⟩
    exact absurd (Finset.min'_le S r hmem) (not_le_of_gt hr)
  · intro r hr
    by_cases hrn : r < n
    · by_contra hne
      have hmem : r ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrn, Nat.pos_of_ne_zero hne⟩
      exact absurd (Finset.le_max' S r hmem) (not_le_of_gt hr)
    · have hge : g ^ n ≤ g ^ r := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hrn)
      exact radixDigit_of_lt_pow (lt_of_lt_of_le hn_pow hge)

/-- Exact count of natural numbers `n < g ^ m` whose base-`g` digits vanish outside `W`. -/
theorem ncard_lt_pow_radixDigit_eq_zero_off {g m : ℕ} (hg : 2 ≤ g) (W : Set ℕ) :
    {n : ℕ | n < g ^ m ∧ ∀ r < m, r ∉ W → radixDigit g r n = 0}.ncard =
      g ^ (W ∩ Set.Iio m).ncard := by
  classical
  let S : Finset ℕ := (Finset.range m).filter (· ∈ W)
  have hS_coe : (↑S : Set ℕ) = W ∩ Set.Iio m := by
    ext r
    simp [S, and_comm]
  have hS_card : (W ∩ Set.Iio m).ncard = S.card := by
    rw [← hS_coe, Set.ncard_coe_finset]
  let Φ : (↥S → Fin g) → ℕ := fun u ↦
    ∑ f ∈ S, (if hf : f ∈ S then (u ⟨f, hf⟩ : ℕ) else 0) * g ^ f
  have hΦ_digit : ∀ (u : ↥S → Fin g) (r : ℕ),
      radixDigit g r (Φ u) = if hr : r ∈ S then (u ⟨r, hr⟩ : ℕ) else 0 := by
    intro u r
    have h := radixDigit_sum_finset hg S
      (a := fun f ↦ if hf : f ∈ S then (u ⟨f, hf⟩ : ℕ) else 0)
      (fun f hf ↦ by rw [dite_eq_left hf]; exact (u ⟨f, hf⟩).isLt) r
    rw [h]
    split_ifs with hr <;> rfl
  have hΦ_inj : Function.Injective Φ := by
    intro u₁ u₂ h_eq
    funext ⟨r, hr⟩
    apply Fin.ext
    have h1 := hΦ_digit u₁ r
    have h2 := hΦ_digit u₂ r
    rw [h_eq, dite_eq_left hr] at h1
    rw [dite_eq_left hr] at h2
    exact h1.symm.trans h2
  have hrange :
      {n : ℕ | n < g ^ m ∧ ∀ r < m, r ∉ W → radixDigit g r n = 0} = Set.range Φ := by
    ext n
    constructor
    · rintro ⟨hn_lt, hn_zero⟩
      refine ⟨fun r ↦ ⟨radixDigit g r.val n, radixDigit_lt (by omega) r.val n⟩, ?_⟩
      dsimp [Φ]
      have hsub : S ⊆ Finset.range m := Finset.filter_subset _ _
      calc
        ∑ f ∈ S, (if hf : f ∈ S then radixDigit g f n else 0) * g ^ f
            = ∑ f ∈ S, radixDigit g f n * g ^ f := by
                refine Finset.sum_congr rfl fun f hf ↦ ?_
                simp [hf]
        _ = ∑ r ∈ Finset.range m, radixDigit g r n * g ^ r := by
              refine Finset.sum_subset hsub fun r hr hnotS ↦ ?_
              have hrm : r < m := Finset.mem_range.mp hr
              have hrW : r ∉ W := fun hrW ↦ hnotS (Finset.mem_filter.mpr ⟨hr, hrW⟩)
              rw [hn_zero r hrm hrW, zero_mul]
        _ = n := (eq_sum_radixDigit_of_lt_pow (by omega) hn_lt).symm
    · rintro ⟨u, rfl⟩
      refine ⟨?_, ?_⟩
      · exact sum_finset_lt_pow_of_lt hg
          (fun f hf ↦ Finset.mem_range.mp (Finset.mem_of_mem_filter f hf))
          (fun f hf ↦ by rw [dite_eq_left hf]; exact (u ⟨f, hf⟩).isLt)
      · intro r _ hrW
        have hrnotS : r ∉ S := fun hrS ↦ hrW (Finset.mem_filter.mp hrS).2
        rw [hΦ_digit u r, dite_eq_right hrnotS]
  rw [hrange, Set.ncard_range_of_injective hΦ_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, hS_card]

/-- Exact count of natural numbers `n < g ^ m` whose base-`g` digits avoid `d < g` on
`W ∩ [0, m)`. -/
theorem ncard_lt_pow_radixDigit_ne {g m d : ℕ} (hg : 2 ≤ g) (hd : d < g) (W : Set ℕ) :
    {n : ℕ | n < g ^ m ∧ ∀ r ∈ W ∩ Set.Iio m, radixDigit g r n ≠ d}.ncard =
      (g - 1) ^ (W ∩ Set.Iio m).ncard * g ^ (m - (W ∩ Set.Iio m).ncard) := by
  classical
  let S : Finset ℕ := (Finset.range m).filter (· ∈ W)
  let T : Finset ℕ := (Finset.range m).filter (· ∉ W)
  let D : Finset (Fin g) := Finset.univ.erase ⟨d, hd⟩
  have hS_coe : (↑S : Set ℕ) = W ∩ Set.Iio m := by
    ext r
    simp [S, and_comm]
  have hS_card : (W ∩ Set.Iio m).ncard = S.card := by
    rw [← hS_coe, Set.ncard_coe_finset]
  have hST_card : S.card + T.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range m) (· ∈ W)
    simpa [S, T] using h
  have hT_card : T.card = m - S.card := by omega
  have hD_card : D.card = g - 1 := by
    simp [D, Finset.card_erase_of_mem (Finset.mem_univ _)]
  let coeff : (↥S → ↥D) × (↥T → Fin g) → ℕ → ℕ := fun p r ↦
    if hrS : r ∈ S then ((p.1 ⟨r, hrS⟩).val : ℕ)
    else if hrT : r ∈ T then (p.2 ⟨r, hrT⟩ : ℕ)
    else 0
  have hcoeff_lt : ∀ p r, r < m → coeff p r < g := by
    intro p r _
    dsimp [coeff]
    split_ifs with hrS hrT
    · exact ((p.1 ⟨r, hrS⟩).val).isLt
    · exact (p.2 ⟨r, hrT⟩).isLt
    · omega
  let Ψ : (↥S → ↥D) × (↥T → Fin g) → ℕ := fun p ↦
    ∑ r ∈ Finset.range m, coeff p r * g ^ r
  have hΨ_digit : ∀ p r, r < m → radixDigit g r (Ψ p) = coeff p r := by
    intro p r hrm
    rw [radixDigit_sum_range hg (hcoeff_lt p) r, ite_eq_left hrm]
  have hΨ_inj : Function.Injective Ψ := by
    intro p₁ p₂ h_eq
    ext ⟨r, hr⟩
    · have hrm : r < m := Finset.mem_range.mp (Finset.mem_of_mem_filter r hr)
      have h1 := hΨ_digit p₁ r hrm
      have h2 := hΨ_digit p₂ r hrm
      rw [h_eq] at h1
      have hc : coeff p₁ r = coeff p₂ r := h1.symm.trans h2
      simpa [coeff, hr] using hc
    · have hrm : r < m := Finset.mem_range.mp (Finset.mem_of_mem_filter r hr)
      have hrnotS : r ∉ S := by
        intro hrS
        exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hrS).2
      have h1 := hΨ_digit p₁ r hrm
      have h2 := hΨ_digit p₂ r hrm
      rw [h_eq] at h1
      have hc : coeff p₁ r = coeff p₂ r := h1.symm.trans h2
      simpa [coeff, hrnotS, hr] using hc
  have hrange :
      {n : ℕ | n < g ^ m ∧ ∀ r ∈ W ∩ Set.Iio m, radixDigit g r n ≠ d} = Set.range Ψ := by
    ext n
    constructor
    · rintro ⟨hn_lt, hn_ne⟩
      let u : ↥S → ↥D := fun ⟨r, hrS⟩ ↦
        ⟨⟨radixDigit g r n, radixDigit_lt (by omega) r n⟩, by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro hfin
          have hval : radixDigit g r n = d := congrArg Fin.val hfin
          have hr_mem : r ∈ W ∩ Set.Iio m := by
            rw [← hS_coe]
            exact hrS
          exact hn_ne r hr_mem hval⟩
      let v : ↥T → Fin g := fun ⟨r, _⟩ ↦ ⟨radixDigit g r n, radixDigit_lt (by omega) r n⟩
      refine ⟨(u, v), ?_⟩
      dsimp [Ψ]
      calc
        ∑ r ∈ Finset.range m, coeff (u, v) r * g ^ r
            = ∑ r ∈ Finset.range m, radixDigit g r n * g ^ r := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                dsimp [coeff, u, v]
                split_ifs with hrS hrT
                · rfl
                · rfl
                · exfalso
                  by_cases hrW : r ∈ W
                  · exact hrS (Finset.mem_filter.mpr ⟨hr, hrW⟩)
                  · exact hrT (Finset.mem_filter.mpr ⟨hr, hrW⟩)
        _ = n := (eq_sum_radixDigit_of_lt_pow (by omega) hn_lt).symm
    · rintro ⟨p, rfl⟩
      refine ⟨sum_radixDigit_mul_pow_lt hg (hcoeff_lt p), ?_⟩
      intro r hr_mem
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_mem.2, hr_mem.1⟩
      have hrm : r < m := hr_mem.2
      rw [hΨ_digit p r hrm]
      dsimp [coeff]
      rw [dite_eq_left hrS]
      have hmemD : (p.1 ⟨r, hrS⟩).val ∈ D := (p.1 ⟨r, hrS⟩).property
      have hne_fin : (p.1 ⟨r, hrS⟩).val ≠ ⟨d, hd⟩ := (Finset.mem_erase.mp hmemD).1
      intro hval
      apply hne_fin
      exact Fin.ext hval
  rw [hrange, Set.ncard_range_of_injective hΨ_inj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fin, hD_card, hS_card, hT_card]

/-! ### 2. Multi-Summand Radix Carries -/

/-- Recursive multi-summand base-`g` carry sequence associated with an `h`-tuple `x : Fin h → ℕ`. -/
def multiRadixCarry (g : ℕ) {h : ℕ} (x : Fin h → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => ((∑ j, radixDigit g r (x j)) + multiRadixCarry g x r) / g

/-- Definitional recurrence for `Nat.multiRadixCarry`. -/
theorem multiRadixCarry_def (g : ℕ) {h : ℕ} (x : Fin h → ℕ) (r : ℕ) :
    multiRadixCarry g x r =
      match r with
      | 0 => 0
      | r + 1 => ((∑ j, radixDigit g r (x j)) + multiRadixCarry g x r) / g := by
  rcases r with _ | r <;> rfl

/-- The initial base-`g` carry at index `0` is `0`. -/
@[simp, grind =]
theorem multiRadixCarry_zero (g : ℕ) {h : ℕ} (x : Fin h → ℕ) :
    multiRadixCarry g x 0 = 0 :=
  rfl

/-- Successor step for the multi-summand base-`g` carry sequence. -/
@[simp, grind =]
theorem multiRadixCarry_succ (g : ℕ) {h : ℕ} (x : Fin h → ℕ) (r : ℕ) :
    multiRadixCarry g x (r + 1) =
      ((∑ j, radixDigit g r (x j)) + multiRadixCarry g x r) / g :=
  rfl

/-- For `g ≥ 2` and `h ≥ 1`, every multi-summand base-`g` carry of `h` summands is at most
`h - 1`. -/
theorem multiRadixCarry_le {g h : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) (x : Fin h → ℕ) (r : ℕ) :
    multiRadixCarry g x r ≤ h - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [multiRadixCarry_succ]
    have hsum_le : ∑ j, radixDigit g r (x j) ≤ h * (g - 1) := by
      calc
        ∑ j : Fin h, radixDigit g r (x j)
            ≤ ∑ _ : Fin h, (g - 1) :=
              Finset.sum_le_sum fun j _ ↦ radixDigit_le_pred (by omega) r (x j)
        _ = h * (g - 1) := by simp
    have htot_lt : (∑ j, radixDigit g r (x j)) + multiRadixCarry g x r < h * g := by
      have hmul : h * (g - 1) + (h - 1) + 1 = h * g := by
        calc
          h * (g - 1) + (h - 1) + 1 = h * (g - 1) + h := by omega
          _ = h * (g - 1 + 1) := by ring
          _ = h * g := by rw [Nat.sub_add_cancel (by omega)]
      omega
    exact Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by simpa [mul_comm] using htot_lt))

/-- Exact columnwise base-`g` digit-and-carry identity for the sum of `h` natural numbers
(`g ≥ 2`). -/
theorem sum_radixDigit_add_multiRadixCarry {g h : ℕ} (hg : 2 ≤ g) (x : Fin h → ℕ) (r : ℕ) :
    (∑ j, radixDigit g r (x j)) + multiRadixCarry g x r =
      radixDigit g r (∑ j, x j) + g * multiRadixCarry g x (r + 1) := by
  let a : ℕ → ℕ := fun s ↦ ((∑ j, radixDigit g s (x j)) + multiRadixCarry g x s) % g
  have ha_lt : ∀ s < r + 1, a s < g := fun s _ ↦ Nat.mod_lt _ (by omega)
  have hstep : ∀ s,
      (∑ j, radixDigit g s (x j)) + multiRadixCarry g x s =
        a s + g * multiRadixCarry g x (s + 1) := by
    intro s
    exact (Nat.mod_add_div ((∑ j, radixDigit g s (x j)) + multiRadixCarry g x s) g).symm
  have htele :
      (∑ s ∈ Finset.range (r + 1), a s * g ^ s) + multiRadixCarry g x (r + 1) * g ^ (r + 1) =
        ∑ j, ∑ s ∈ Finset.range (r + 1), radixDigit g s (x j) * g ^ s := by
    have h_ind : ∀ R,
        (∑ s ∈ Finset.range R, a s * g ^ s) + multiRadixCarry g x R * g ^ R =
          ∑ j, ∑ s ∈ Finset.range R, radixDigit g s (x j) * g ^ s := by
      intro R
      induction R with
      | zero => simp
      | succ R ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ]
        have hR := congrArg (· * g ^ R) (hstep R)
        have hswap :
            ∑ j, ∑ s ∈ Finset.range (R + 1), radixDigit g s (x j) * g ^ s =
              (∑ j, ∑ s ∈ Finset.range R, radixDigit g s (x j) * g ^ s) +
                (∑ j, radixDigit g R (x j)) * g ^ R := by
          trans ∑ j, ((∑ s ∈ Finset.range R, radixDigit g s (x j) * g ^ s) +
            radixDigit g R (x j) * g ^ R)
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_range_succ _ R
          · rw [Finset.sum_add_distrib, Finset.sum_mul]
        rw [hswap, ← ih]
        linarith
    exact h_ind (r + 1)
  let M := g ^ (r + 1)
  have ha_sum_lt : ∑ s ∈ Finset.range (r + 1), a s * g ^ s < M :=
    sum_radixDigit_mul_pow_lt hg ha_lt
  have hmod_eq :
      ∑ s ∈ Finset.range (r + 1), a s * g ^ s =
        ∑ s ∈ Finset.range (r + 1), radixDigit g s (∑ j, x j) * g ^ s := by
    calc
      ∑ s ∈ Finset.range (r + 1), a s * g ^ s
          = ((∑ s ∈ Finset.range (r + 1), a s * g ^ s) + multiRadixCarry g x (r + 1) * M) % M := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_sum_lt]
      _ = (∑ j, ∑ s ∈ Finset.range (r + 1), radixDigit g s (x j) * g ^ s) % M := by
            rw [htele]
      _ = (∑ j, x j % M) % M := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact (mod_pow_eq_sum_radixDigit (by omega) (r + 1) (x j)).symm
      _ = (∑ j, x j) % M := (Finset.sum_nat_mod _ _ _).symm
      _ = ∑ s ∈ Finset.range (r + 1), radixDigit g s (∑ j, x j) * g ^ s :=
            mod_pow_eq_sum_radixDigit (by omega) (r + 1) (∑ j, x j)
  have har_eq : a r = radixDigit g r (∑ j, x j) := by
    have h1 := radixDigit_sum_range hg ha_lt r
    have h2 := radixDigit_sum_range hg (R := r + 1)
      (a := fun s ↦ radixDigit g s (∑ j, x j))
      (fun s _ ↦ radixDigit_lt (by omega) s (∑ j, x j)) r
    rw [hmod_eq] at h1
    rw [ite_eq_left (Nat.lt_succ_self r)] at h1 h2
    exact h1.symm.trans h2
  rw [hstep r, har_eq]

/-- When every columnwise base-`g` digit sum is strictly less than `g`, all base-`g` carries
vanish. -/
theorem multiRadixCarry_eq_zero_of_sum_lt {g h : ℕ} (hg : 2 ≤ g) {x : Fin h → ℕ}
    (hsum : ∀ s, ∑ j, radixDigit g s (x j) < g) (r : ℕ) :
    multiRadixCarry g x r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hstep := sum_radixDigit_add_multiRadixCarry hg x r
    have hr := hsum r
    rw [ih, add_zero] at hstep
    nlinarith

/-- Carry-free digit additivity: when every columnwise base-`g` digit sum is strictly less than
`g`, the `r`-th base-`g` digit of `∑ j, x j` equals the sum of the `r`-th digits. -/
theorem radixDigit_fin_sum_of_sum_lt {g h : ℕ} (hg : 2 ≤ g) {x : Fin h → ℕ}
    (hsum : ∀ s, ∑ j, radixDigit g s (x j) < g) (r : ℕ) :
    radixDigit g r (∑ j, x j) = ∑ j, radixDigit g r (x j) := by
  have h := sum_radixDigit_add_multiRadixCarry hg x r
  rw [multiRadixCarry_eq_zero_of_sum_lt hg hsum r,
    multiRadixCarry_eq_zero_of_sum_lt hg hsum (r + 1)] at h
  omega

/-! ### 3. g-Adic Digit-Support Sets -/

/-- The `g`-adic set `A_g(W)` of positive integers whose nonzero base-`g` digits occur at a
nonempty finite subset `F ⊆ W` with coefficients in `{1, ..., g - 1}`. -/
def gadicSet (g : ℕ) (W : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ W ∧
    ∃ a : ℕ → ℕ, (∀ f ∈ F, 1 ≤ a f ∧ a f ≤ g - 1) ∧ n = ∑ f ∈ F, a f * g ^ f}

/-- Definitional formula for `Nat.gadicSet`. -/
theorem gadicSet_def (g : ℕ) (W : Set ℕ) :
    gadicSet g W = {n : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ W ∧
      ∃ a : ℕ → ℕ, (∀ f ∈ F, 1 ≤ a f ∧ a f ≤ g - 1) ∧ n = ∑ f ∈ F, a f * g ^ f} :=
  rfl

/-- The `g`-adic set over the empty digit-position set is empty. -/
@[simp, grind =]
theorem gadicSet_empty (g : ℕ) : gadicSet g ∅ = ∅ := by
  ext n
  simp only [gadicSet, Set.mem_empty_iff_false, iff_false]
  rintro ⟨F, ⟨f, hf⟩, hFW, _⟩
  exact hFW hf

/-- Every element of `Nat.gadicSet g W` is strictly positive. -/
theorem pos_of_mem_gadicSet {g n : ℕ} {W : Set ℕ} (hn : n ∈ gadicSet g W) : 0 < n := by
  rcases hn with ⟨F, ⟨f₀, hf₀⟩, _, a, ha, rfl⟩
  obtain ⟨ha1, hag⟩ := ha f₀ hf₀
  have hg : 0 < g := by omega
  have hterm : 0 < a f₀ * g ^ f₀ := Nat.mul_pos (by omega) (Nat.pow_pos hg)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun f ↦ a f * g ^ f) (fun _ _ ↦ Nat.zero_le _) hf₀)

/-- Zero never belongs to `Nat.gadicSet g W`. -/
@[simp, grind .]
theorem zero_notMem_gadicSet (g : ℕ) (W : Set ℕ) : 0 ∉ gadicSet g W :=
  fun h ↦ (pos_of_mem_gadicSet h).ne' rfl

/-- For `g ≥ 2`, `n ∈ gadicSet g W` if and only if `0 < n` and every nonzero base-`g` digit of `n`
lies at an index in `W`. -/
theorem mem_gadicSet_iff {g : ℕ} (hg : 2 ≤ g) {W : Set ℕ} {n : ℕ} :
    n ∈ gadicSet g W ↔ 0 < n ∧ ∀ r, radixDigit g r n ≠ 0 → r ∈ W := by
  constructor
  · intro hn
    refine ⟨pos_of_mem_gadicSet hn, ?_⟩
    rcases hn with ⟨F, _, hFW, a, ha, rfl⟩
    intro r hr_ne
    have ha_lt : ∀ f ∈ F, a f < g := fun f hf ↦ by
      have := (ha f hf).2
      omega
    rw [radixDigit_sum_finset hg F ha_lt r] at hr_ne
    by_cases hrF : r ∈ F
    · exact hFW hrF
    · simp [hrF] at hr_ne
  · rintro ⟨hn_pos, hsupp⟩
    have hn_pow : n < g ^ n := Nat.lt_pow_self (by omega)
    let F : Finset ℕ := (Finset.range n).filter fun r ↦ radixDigit g r n ≠ 0
    have hsum : n = ∑ f ∈ F, radixDigit g f n * g ^ f := by
      conv_lhs => rw [eq_sum_radixDigit_of_lt_pow (by omega) hn_pow]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnotF ↦ ?_
      have hzero : radixDigit g r n = 0 := by
        by_contra hne
        exact hnotF (Finset.mem_filter.mpr ⟨hr, hne⟩)
      rw [hzero, zero_mul]
    have hF_ne : F.Nonempty := by
      by_contra hF_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
      rw [hF_empty, Finset.sum_empty] at hsum
      omega
    refine ⟨F, hF_ne, ?_, fun r ↦ radixDigit g r n, ?_, hsum⟩
    · intro f hf
      exact hsupp f (Finset.mem_filter.mp hf).2
    · intro f hf
      have hne : radixDigit g f n ≠ 0 := (Finset.mem_filter.mp hf).2
      exact ⟨Nat.pos_of_ne_zero hne, radixDigit_le_pred (by omega) f n⟩

/-- If `n ∈ gadicSet g W` (`g ≥ 2`) and `r ∉ W`, then the `r`-th base-`g` digit of `n` is `0`. -/
theorem radixDigit_eq_zero_of_mem_gadicSet {g : ℕ} (hg : 2 ≤ g) {W : Set ℕ} {n r : ℕ}
    (hn : n ∈ gadicSet g W) (hr : r ∉ W) : radixDigit g r n = 0 := by
  by_contra hne
  exact hr (((mem_gadicSet_iff hg).mp hn).2 r hne)

/-- Monotonicity of `Nat.gadicSet g` with respect to digit-support inclusion. -/
theorem gadicSet_mono {g : ℕ} {W₁ W₂ : Set ℕ} (hW : W₁ ⊆ W₂) :
    gadicSet g W₁ ⊆ gadicSet g W₂ := by
  rintro n ⟨F, hF, hFW₁, a, ha, rfl⟩
  exact ⟨F, hF, hFW₁.trans hW, a, ha, rfl⟩

/-- Every nonzero base-`g` monomial `c * g ^ r` (`1 ≤ c ≤ g - 1`) with `r ∈ W` belongs to
`Nat.gadicSet g W`. -/
theorem mul_pow_mem_gadicSet {g c r : ℕ} {W : Set ℕ} (hc1 : 1 ≤ c) (hcg : c ≤ g - 1)
    (hr : r ∈ W) : c * g ^ r ∈ gadicSet g W := by
  refine ⟨{r}, Finset.singleton_nonempty r, ?_, fun _ ↦ c, fun _ _ ↦ ⟨hc1, hcg⟩, by simp⟩
  intro x hx
  have hxr : x = r := Finset.mem_singleton.mp hx
  rwa [hxr]

/-- Disjoint digit-position sets induce disjoint `g`-adic sets (`g ≥ 2`). -/
theorem disjoint_gadicSet_of_disjoint {g : ℕ} (hg : 2 ≤ g) {W₁ W₂ : Set ℕ}
    (hdisj : Disjoint W₁ W₂) : Disjoint (gadicSet g W₁) (gadicSet g W₂) := by
  rw [Set.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨hn_pos, h₁⟩ := (mem_gadicSet_iff hg).mp hn₁
  obtain ⟨_, h₂⟩ := (mem_gadicSet_iff hg).mp hn₂
  obtain ⟨k, _, _, hk_pos, _⟩ := exists_min_max_radixDigit_pos hg hn_pos
  have hkne : radixDigit g k n ≠ 0 := Nat.ne_of_gt hk_pos
  exact Set.disjoint_left.mp hdisj (h₁ k hkne) (h₂ k hkne)

/-- Any element of a union of `g`-adic sets over pairwise disjoint digit-position sets belongs to a
unique component (`g ≥ 2`). -/
theorem existsUnique_mem_gadicSet_of_mem_iUnion {g : ℕ} {ι : Type*} (hg : 2 ≤ g)
    {W : ι → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W)) {a : ℕ}
    (ha : a ∈ ⋃ i, gadicSet g (W i)) : ∃! i, a ∈ gadicSet g (W i) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  have hd : Disjoint (gadicSet g (W j)) (gadicSet g (W i)) :=
    disjoint_gadicSet_of_disjoint hg (hdisj hji)
  exact Set.disjoint_left.mp hd hj hi

/-- Block-base identity: `g`-adic integers supported on `t`-blocks `[m t, (m + 1) t)` indexed by
`m ∈ V` coincide with `(g ^ t)`-adic integers supported on `V`. -/
theorem gadicSet_biUnion_Ico_eq_gadicSet_pow {g t : ℕ} (hg : 2 ≤ g) (ht : 1 ≤ t)
    (V : Set ℕ) :
    gadicSet g (⋃ m ∈ V, Set.Ico (m * t) ((m + 1) * t)) = gadicSet (g ^ t) V := by
  have hgt : 2 ≤ g ^ t := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
      _ ≤ g ^ t := Nat.pow_le_pow_left hg t
  have hblock_digit : ∀ n m,
      radixDigit (g ^ t) m n = ∑ j ∈ Finset.range t, radixDigit g (m * t + j) n * g ^ j := by
    intro n m
    rw [radixDigit, ← Nat.pow_mul, mul_comm t m, mod_pow_eq_sum_radixDigit (by omega) t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [radixDigit, radixDigit, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  ext n
  rw [mem_gadicSet_iff hg, mem_gadicSet_iff hgt]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hU m hm_ne
    rw [hblock_digit] at hm_ne
    obtain ⟨j, hj_range, hj_ne⟩ :
        ∃ j ∈ Finset.range t, radixDigit g (m * t + j) n * g ^ j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm_ne (Finset.sum_eq_zero hall)
    have hdig_ne : radixDigit g (m * t + j) n ≠ 0 := fun h0 ↦ hj_ne (by rw [h0, zero_mul])
    have hmemU := hU (m * t + j) hdig_ne
    simp only [Set.mem_iUnion, Set.mem_Ico] at hmemU
    obtain ⟨m', hm'V, hm'_lo, hm'_hi⟩ := hmemU
    have hjt : j < t := Finset.mem_range.mp hj_range
    have hm_eq : m = m' := by nlinarith
    rwa [hm_eq]
  · intro hV r hr_ne
    let m := r / t
    let j := r % t
    have hjt : j < t := Nat.mod_lt r (by omega)
    have hrmj : m * t + j = r := by
      dsimp [m, j]
      have := Nat.div_add_mod r t
      linarith
    have hm_ne : radixDigit (g ^ t) m n ≠ 0 := by
      rw [hblock_digit]
      have hterm_pos : 0 < radixDigit g (m * t + j) n * g ^ j := by
        rw [hrmj]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hr_ne) (Nat.pow_pos (by omega))
      have hle := Finset.single_le_sum (f := fun k ↦ radixDigit g (m * t + k) n * g ^ k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hjt)
      omega
    have hmV : m ∈ V := hV m hm_ne
    simp only [Set.mem_iUnion, Set.mem_Ico]
    exact ⟨m, hmV, by linarith, by linarith⟩

end Nat

end
