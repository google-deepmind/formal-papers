module

public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.Christoffel
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Data.Finset.Card

/-!
# Primitive Words, Periodicity Bridges, Unique Primitive Roots, and Möbius Counting

This module bridges finite-word periodicity (`List.HasBoundedPeriod`, `List.minimalPeriod`) with
cyclic primitivity (`List.IsPrimitive`), introduces $p$-periodic words (`List.IsPPeriodic`), proves
existence and uniqueness of primitive root factorizations, and establishes the classical Möbius
inversion enumeration formula for primitive words of length $n$ over any finite alphabet.

## Main declarations

- `List.IsPPeriodic`, `List.isPPeriodic_def`, `List.isPPeriodic_iff`, `List.IsPPeriodic.pos`,
  `List.IsPPeriodic.hasBoundedPeriod`, `List.IsPPeriodic.le_half_length`,
  `List.instDecidableIsPPeriodic`:
  $p$-periodicity (`w.minimalPeriod = p ∧ 2 * p ≤ w.length`) and constructive decidability under
  `[DecidableEq α]`.
- `List.isPrimitive_iff_minimalPeriod_dvd_eq`, `List.isPrimitive_iff_forall_dvd_not_isPPeriodic`,
  `List.isPrimitive_iff_forall_dvd_not_hasBoundedPeriod`:
  characterizations of `List.IsPrimitive` via `List.minimalPeriod`, `List.IsPPeriodic`, and
  proper divisor periods `List.HasBoundedPeriod`.
- `List.isPrimitive_rotate`, `List.isPrimitive_take_minimalPeriod`,
  `List.isPrimitive_infix_of_minimalPeriod`:
  invariance of primitivity under cyclic rotation and primitivity of minimal-period prefixes and
  infixes.
- `List.exists_primitive_root`, `List.primitive_root_unique`:
  existence and uniqueness of the primitive root factorization `w = (replicate m u).flatten` for
  every nonempty finite word `w`.
- `List.primitiveWords`, `List.primCount`, `List.sum_card_primitiveWords_divisors`,
  `List.card_primitiveWords_eq_primCount`, `List.card_primitiveWords_eq_pow_sub_properDivisors`,
  `List.primCount_nonneg`, `List.primCount_pos_of_two_le`:
  finite sets of primitive words, Möbius counting function `∑ d ∣ p, μ(d) * σ ^ (p / d)`, divisor
  partition identity, Möbius inversion, proper-divisor subtraction, and positivity for `σ ≥ 2`.
- `List.isPrimitive_zero_one_fin2`, `List.not_isPrimitive_zero_one_zero_one_fin2`,
  `List.card_primitiveWords_fin2_four`, `List.card_primitiveWords_fin2_six`:
  concrete binary witnesses and exact evaluations.

## References

* Shay Golan, Arseny M. Shur, *Expected Density of Random Minimizers*, arXiv:2410.16968 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### $p$-Periodic words and constructive decidability -/

section PPeriodicity

variable {α : Type*}

/-- A finite word `w : List α` is `p`-periodic if its minimal period equals `p` and `2 * p ≤
w.length` (so at least two periods fit inside `w`). -/
def IsPPeriodic (w : List α) (p : ℕ) : Prop :=
  w.minimalPeriod = p ∧ 2 * p ≤ w.length

lemma isPPeriodic_def (w : List α) (p : ℕ) :
    IsPPeriodic w p = (w.minimalPeriod = p ∧ 2 * p ≤ w.length) :=
  rfl

@[simp, grind =] lemma isPPeriodic_iff {w : List α} {p : ℕ} :
    IsPPeriodic w p ↔ w.minimalPeriod = p ∧ 2 * p ≤ w.length :=
  Iff.rfl

/-- For a nonempty `p`-periodic word `w`, the period `p` is strictly positive. -/
lemma IsPPeriodic.pos {w : List α} {p : ℕ} (h : IsPPeriodic w p) (hw : w ≠ []) : 0 < p :=
  h.1 ▸ minimalPeriod_pos hw

/-- For a nonempty `p`-periodic word `w`, `p` is a bounded period of `w` (`List.HasBoundedPeriod`).
-/
lemma IsPPeriodic.hasBoundedPeriod {w : List α} {p : ℕ} (h : IsPPeriodic w p) (hw : w ≠ []) :
    HasBoundedPeriod w p :=
  h.1 ▸ hasBoundedPeriod_minimalPeriod ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩

/-- Every `p`-periodic word satisfies `2 * p ≤ w.length`. -/
lemma IsPPeriodic.le_half_length {w : List α} {p : ℕ} (h : IsPPeriodic w p) :
    2 * p ≤ w.length :=
  h.2

/-- The empty word `[]` is `p`-periodic iff `p = 0`. -/
@[grind =] lemma isPPeriodic_nil_iff {p : ℕ} : IsPPeriodic ([] : List α) p ↔ p = 0 := by
  simp only [isPPeriodic_iff, minimalPeriod_nil, length_nil]
  omega

private lemma minimalPeriod_eq_iff_of_ne_nil {w : List α} (hw : w ≠ []) (p : ℕ) :
    w.minimalPeriod = p ↔
      HasBoundedPeriod w p ∧ ∀ q ∈ Finset.range p, ¬ HasBoundedPeriod w q := by
  constructor
  · rintro rfl
    exact ⟨hasBoundedPeriod_minimalPeriod
      ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩,
      fun q hq hper ↦ (Finset.mem_range.mp hq).not_ge (minimalPeriod_le hper)⟩
  · rintro ⟨hp, hmin⟩
    have hle := minimalPeriod_le hp
    by_contra hne
    exact hmin w.minimalPeriod (Finset.mem_range.mpr (lt_of_le_of_ne hle hne))
      (hasBoundedPeriod_minimalPeriod ⟨p, hp⟩)

/-- Decidable characterization of `IsPPeriodic w p` using `HasBoundedPeriod`. -/
lemma isPPeriodic_iff_decidable {w : List α} {p : ℕ} :
    IsPPeriodic w p ↔
      (if w = [] then p = 0 else
        HasBoundedPeriod w p ∧ ∀ q ∈ Finset.range p, ¬ HasBoundedPeriod w q) ∧
        2 * p ≤ w.length := by
  by_cases hw : w = []
  · subst hw
    simp [eq_comm]
  · simp [isPPeriodic_iff, hw, minimalPeriod_eq_iff_of_ne_nil hw]

/-- Constructive decidability of `IsPPeriodic w p` when `α` has decidable equality. -/
instance instDecidableIsPPeriodic [DecidableEq α] (w : List α) (p : ℕ) :
    Decidable (IsPPeriodic w p) :=
  decidable_of_iff _ isPPeriodic_iff_decidable.symm

end PPeriodicity

/-! ### Bridges between primitivity and periodicity -/

section PrimitivityPeriodicityBridge

variable {α : Type*}

private lemma rotate_mul_eq_self {w : List α} {d : ℕ} (h : w.rotate d = w) (k : ℕ) :
    w.rotate (d * k) = w := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← rotate_rotate, ih, h]

private lemma rotate_gcd_eq_self {w : List α} :
    ∀ a b, w.rotate a = w → w.rotate b = w → w.rotate (Nat.gcd a b) = w := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hb
    · rw [Nat.gcd_rec]
      have hmod : w.rotate (b % a) = w := by
        calc w.rotate (b % a) = (w.rotate (a * (b / a))).rotate (b % a) := by
              rw [rotate_mul_eq_self ha]
          _ = w.rotate (a * (b / a) + b % a) := rotate_rotate w _ _
          _ = w.rotate b := by rw [Nat.div_add_mod]
          _ = w := hb
      exact ih (b % a) (Nat.mod_lt b hpos) a hmod ha

/-- Any cyclic self-symmetry `w.rotate d = w` with `1 ≤ d ≤ w.length` yields `HasBoundedPeriod w d`.
-/
lemma hasBoundedPeriod_of_rotate_eq {w : List α} {d : ℕ} (hrot : w.rotate d = w)
    (hd1 : 1 ≤ d) (hdl : d ≤ w.length) : HasBoundedPeriod w d := by
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hd1, hdl, fun i hi ↦ ?_⟩
  have hget := congrArg (fun l : List α ↦ l[i]?) hrot
  have hi_rot : i < (w.rotate d).length := by rw [length_rotate]; omega
  have hi_w : i < w.length := by omega
  rw [getElem?_eq_getElem hi_rot, getElem?_eq_getElem hi_w, Option.some.injEq, getElem_rotate]
    at hget
  simp only [Nat.mod_eq_of_lt hi] at hget
  exact hget.symm

/-- Any bounded period `d` dividing `w.length` fixes `w` under `List.rotate d`. -/
lemma rotate_eq_self_of_hasBoundedPeriod_dvd {w : List α} {d : ℕ} (hper : HasBoundedPeriod w d)
    (hdvd : d ∣ w.length) : w.rotate d = w := by
  refine ext_getElem (length_rotate w d) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_rotate]
  have hmod_lt : (i + d) % w.length < w.length := Nat.mod_lt _ (by omega)
  have hmod_eq : ((i + d) % w.length) % d = i % d := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
  exact hper.getElem_eq_of_mod_eq hmod_lt hi₂ hmod_eq

/-- For a divisor `d ∣ w.length` with `1 ≤ d ≤ w.length`, `w.rotate d = w ↔ HasBoundedPeriod w d`.
-/
lemma rotate_eq_self_iff_hasBoundedPeriod_of_dvd {w : List α} {d : ℕ} (hd1 : 1 ≤ d)
    (hdl : d ≤ w.length) (hdvd : d ∣ w.length) : w.rotate d = w ↔ HasBoundedPeriod w d :=
  ⟨fun h ↦ hasBoundedPeriod_of_rotate_eq h hd1 hdl,
    fun h ↦ rotate_eq_self_of_hasBoundedPeriod_dvd h hdvd⟩

/-- Bounded-interval characterization of `List.IsPrimitive` over `Finset.Ioo 0 w.length`. -/
lemma isPrimitive_iff_forall_Ioo {w : List α} :
    IsPrimitive w ↔ w ≠ [] ∧ ∀ d ∈ Finset.Ioo 0 w.length, w.rotate d ≠ w := by
  simp only [isPrimitive_iff, Finset.mem_Ioo, and_imp]

/-- Constructive decidability of `List.IsPrimitive` when `α` has decidable equality. -/
instance instDecidablePredIsPrimitive [DecidableEq α] :
    DecidablePred (IsPrimitive (α := α)) :=
  fun _ ↦ decidable_of_iff _ isPrimitive_iff_forall_Ioo.symm

/-- Every single-letter word `[a]` is primitive. -/
lemma isPrimitive_singleton (a : α) : IsPrimitive [a] :=
  ⟨cons_ne_nil a [], fun _ hd0 hd ↦ by simp only [length_singleton] at hd; omega⟩

private lemma exists_dvd_hasBoundedPeriod_of_not_isPrimitive {w : List α} (hw : w ≠ [])
    (hnp : ¬ IsPrimitive w) :
    ∃ g, 0 < g ∧ g < w.length ∧ g ∣ w.length ∧ w.rotate g = w ∧ HasBoundedPeriod w g := by
  rw [isPrimitive_iff] at hnp
  push Not at hnp
  obtain ⟨d, hd0, hdl, hrot⟩ := hnp hw
  set g := Nat.gcd d w.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w.length hd0
  have hg_lt : g < w.length := (Nat.gcd_le_left w.length hd0).trans_lt hdl
  have hg_dvd : g ∣ w.length := Nat.gcd_dvd_right d w.length
  have hrot_g : w.rotate g = w := rotate_gcd_eq_self d w.length hrot (rotate_length w)
  have hper_g : HasBoundedPeriod w g := hasBoundedPeriod_of_rotate_eq hrot_g hg_pos hg_lt.le
  exact ⟨g, hg_pos, hg_lt, hg_dvd, hrot_g, hper_g⟩

/-- A nonempty word `w` is primitive iff whenever `w.minimalPeriod` divides `w.length`, it equals
`w.length`. -/
theorem isPrimitive_iff_minimalPeriod_dvd_eq {w : List α} (hw : w ≠ []) :
    w.IsPrimitive ↔ (w.minimalPeriod ∣ w.length → w.minimalPeriod = w.length) := by
  constructor
  · intro hprim hdvd
    have hper :=
      hasBoundedPeriod_minimalPeriod ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
    have hrot := rotate_eq_self_of_hasBoundedPeriod_dvd hper hdvd
    by_contra hne
    have hlt : w.minimalPeriod < w.length := lt_of_le_of_ne hper.le_length hne
    exact hprim.2 w.minimalPeriod hper.pos hlt hrot
  · intro himp
    by_contra hnp
    obtain ⟨g, hg_pos, hg_lt, hg_dvd, _, hper_g⟩ :=
      exists_dvd_hasBoundedPeriod_of_not_isPrimitive hw hnp
    rcases hg_dvd with ⟨k, hk⟩
    have hk_ge : 2 ≤ k := by
      rcases k with _ | _ | k
      · rw [Nat.mul_zero] at hk
        exact absurd hk (length_pos_of_ne_nil hw).ne'
      · rw [Nat.mul_one] at hk
        omega
      · omega
    have h2g : 2 * g ≤ w.length :=
      calc 2 * g ≤ k * g := Nat.mul_le_mul_right g hk_ge
        _ = w.length := by rw [hk, Nat.mul_comm]
    have hg0_le : w.minimalPeriod ≤ g := minimalPeriod_le hper_g
    have hg0_dvd_g : w.minimalPeriod ∣ g := minimalPeriod_dvd hper_g (by omega)
    have hg0_eq := himp (hg0_dvd_g.trans ⟨k, hk⟩)
    omega

/-- A finite word `w` is primitive iff it is nonempty and is not `p`-periodic for any divisor `p`
of `w.length`. -/
theorem isPrimitive_iff_forall_dvd_not_isPPeriodic {w : List α} :
    w.IsPrimitive ↔ w ≠ [] ∧ ∀ p, p ∣ w.length → ¬ w.IsPPeriodic p := by
  constructor
  · intro hprim
    refine ⟨hprim.1, fun p hp_dvd hp_per ↦ ?_⟩
    have hmin_eq : w.minimalPeriod = w.length :=
      (isPrimitive_iff_minimalPeriod_dvd_eq hprim.1).mp hprim (hp_per.1 ▸ hp_dvd)
    have hlen_pos : 0 < w.length := length_pos_of_ne_nil hprim.1
    have h2l : 2 * w.length ≤ w.length :=
      calc 2 * w.length = 2 * p := by rw [← hmin_eq, hp_per.1]
        _ ≤ w.length := hp_per.2
    omega
  · rintro ⟨hw, hnot⟩
    refine (isPrimitive_iff_minimalPeriod_dvd_eq hw).mpr fun hdvd ↦ ?_
    have hle : w.minimalPeriod ≤ w.length := minimalPeriod_le_length w
    by_contra hne
    have hlt : w.minimalPeriod < w.length := lt_of_le_of_ne hle hne
    rcases hdvd with ⟨k, hk⟩
    have hk_ge : 2 ≤ k := by
      rcases k with _ | _ | k
      · rw [Nat.mul_zero] at hk
        exact absurd hk (length_pos_of_ne_nil hw).ne'
      · rw [Nat.mul_one] at hk
        omega
      · omega
    have h2p : 2 * w.minimalPeriod ≤ w.length :=
      calc 2 * w.minimalPeriod ≤ k * w.minimalPeriod := Nat.mul_le_mul_right w.minimalPeriod hk_ge
        _ = w.length := by rw [hk, Nat.mul_comm]
    exact hnot w.minimalPeriod ⟨k, hk⟩ ⟨rfl, h2p⟩

/-- A finite word `w` is primitive iff it is nonempty and admits no proper divisor bounded period
`p ∣ w.length` with `p < w.length`. -/
theorem isPrimitive_iff_forall_dvd_not_hasBoundedPeriod {w : List α} :
    w.IsPrimitive ↔ w ≠ [] ∧ ∀ p, p ∣ w.length → p < w.length → ¬ w.HasBoundedPeriod p := by
  constructor
  · intro hprim
    refine ⟨hprim.1, fun p hp_dvd hp_lt hp_per ↦ ?_⟩
    exact hprim.2 p hp_per.pos hp_lt (rotate_eq_self_of_hasBoundedPeriod_dvd hp_per hp_dvd)
  · rintro ⟨hw, hnot⟩
    by_contra hnp
    obtain ⟨g, _, hg_lt, hg_dvd, _, hper_g⟩ :=
      exists_dvd_hasBoundedPeriod_of_not_isPrimitive hw hnp
    exact hnot g hg_dvd hg_lt hper_g

/-- Cyclically rotating a primitive word yields a primitive word. -/
theorem isPrimitive_rotate {w : List α} (hw : w.IsPrimitive) (k : ℕ) :
    (w.rotate k).IsPrimitive := by
  have hne : w.rotate k ≠ [] := by simpa only [ne_eq, rotate_eq_nil_iff] using hw.1
  refine ⟨hne, fun d hd0 hdl hrot ↦ ?_⟩
  rw [length_rotate] at hdl
  have hcomm : (w.rotate d).rotate k = w.rotate k := by
    rw [rotate_rotate, Nat.add_comm d k, ← rotate_rotate, hrot]
  have hk_lt : k % w.length < w.length := Nat.mod_lt k (length_pos_of_ne_nil hw.1)
  have h1 : ((w.rotate d).rotate k).rotate (w.length - k % w.length) = w.rotate d := by
    rw [← rotate_mod (w.rotate d) k, length_rotate, rotate_rotate,
      Nat.add_sub_cancel' hk_lt.le, ← length_rotate w d, rotate_length]
  have h2 : (w.rotate k).rotate (w.length - k % w.length) = w := by
    rw [← rotate_mod w k, rotate_rotate, Nat.add_sub_cancel' hk_lt.le, rotate_length]
  have hinv := congrArg (fun l : List α ↦ l.rotate (w.length - k % w.length)) hcomm
  rw [h1, h2] at hinv
  exact hw.2 d hd0 hdl hinv

/-- A cyclic rotation `w.rotate k` is primitive iff `w` is primitive. -/
theorem isPrimitive_rotate_iff {w : List α} {k : ℕ} : (w.rotate k).IsPrimitive ↔ w.IsPrimitive := by
  refine ⟨fun h ↦ ?_, fun h ↦ isPrimitive_rotate h k⟩
  have hne : w ≠ [] := by simpa only [ne_eq, rotate_eq_nil_iff] using h.1
  have hk_lt : k % w.length < w.length := Nat.mod_lt k (length_pos_of_ne_nil hne)
  have hback : (w.rotate k).rotate (w.length - k % w.length) = w := by
    rw [← rotate_mod w k, rotate_rotate, Nat.add_sub_cancel' hk_lt.le, rotate_length]
  rw [← hback]
  exact isPrimitive_rotate h _

private lemma hasBoundedPeriod_of_hasBoundedPeriod_take_of_dvd {w : List α} {p g : ℕ}
    (hp : HasBoundedPeriod w p) (hg_dvd : g ∣ p) (hg_take : HasBoundedPeriod (w.take p) g) :
    HasBoundedPeriod w g := by
  have htake_len : (w.take p).length = p := length_take_of_le hp.le_length
  have hg_le_p : g ≤ p := Nat.le_of_dvd hp.pos hg_dvd
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hg_take.pos, hg_le_p.trans hp.le_length, fun i hi ↦ ?_⟩
  have hi_mod_lt : i % p < p := Nat.mod_lt i hp.pos
  have hig_mod_lt : (i + g) % p < p := Nat.mod_lt (i + g) hp.pos
  have hi_take_lt : i % p < (w.take p).length := htake_len.symm ▸ hi_mod_lt
  have hig_take_lt : (i + g) % p < (w.take p).length := htake_len.symm ▸ hig_mod_lt
  have hmod_g : (i % p) % g = ((i + g) % p) % g := by
    rw [Nat.mod_mod_of_dvd _ hg_dvd, Nat.mod_mod_of_dvd _ hg_dvd, Nat.add_mod_right]
  have htake_eq := hg_take.getElem_eq_of_mod_eq hi_take_lt hig_take_lt hmod_g
  rw [getElem_take, getElem_take] at htake_eq
  have h1 := hp.getElem_eq_mod i (by omega)
  have h2 := hp.getElem_eq_mod (i + g) hi
  exact h1.trans (htake_eq.trans h2.symm)

/-- For any nonempty word `w`, its minimal-period prefix `w.take w.minimalPeriod` is primitive. -/
theorem isPrimitive_take_minimalPeriod {w : List α} (hw : w ≠ []) :
    (w.take w.minimalPeriod).IsPrimitive := by
  set p := w.minimalPeriod
  have hp : HasBoundedPeriod w p :=
    hasBoundedPeriod_minimalPeriod ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
  set u := w.take p
  have hu_len : u.length = p := length_take_of_le hp.le_length
  have hu_ne : u ≠ [] := ne_nil_of_length_pos (hu_len.symm ▸ hp.pos)
  by_contra hnp
  obtain ⟨g, _, hg_lt, hg_dvd, _, hper_g⟩ :=
    exists_dvd_hasBoundedPeriod_of_not_isPrimitive hu_ne hnp
  rw [hu_len] at hg_lt hg_dvd
  have hwg : HasBoundedPeriod w g :=
    hasBoundedPeriod_of_hasBoundedPeriod_take_of_dvd hp hg_dvd hper_g
  exact (not_lt_of_ge (minimalPeriod_le hwg)) hg_lt

/-- Any infix `u` of a nonempty word `w` having length `w.minimalPeriod` is primitive. -/
theorem isPrimitive_infix_of_minimalPeriod {w u : List α} (hw : w ≠ []) (hu : u <:+: w)
    (hlen : u.length = w.minimalPeriod) : u.IsPrimitive := by
  rcases hu with ⟨s, t, hst⟩
  set p := w.minimalPeriod
  have hp : HasBoundedPeriod w p :=
    hasBoundedPeriod_minimalPeriod ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
  have htake_len : (w.take p).length = p := length_take_of_le hp.le_length
  have hu_eq : u = (w.take p).rotate s.length := by
    refine ext_getElem (by rw [length_rotate, htake_len, hlen]) fun j hj₁ hj₂ ↦ ?_
    rw [getElem_rotate]
    simp only [htake_len, getElem_take]
    have hidx : s.length + j < w.length := by
      rw [← hst, length_append, length_append]; omega
    have hu_j : u[j]'hj₁ = w[s.length + j]'hidx := by
      have hdrop : (w.drop s.length).take u.length = u := by
        rw [← hst, append_assoc, drop_left, take_left]
      have hj_drop : j < (w.drop s.length).length := by rw [length_drop]; omega
      have h1 : ((w.drop s.length).take u.length)[j]'(by
          rw [length_take]; exact lt_min hj₁ hj_drop) = u[j]'hj₁ := by
        simp only [hdrop]
      rw [← h1, getElem_take, getElem_drop]
    have hmod_eq : (s.length + j) % p = (j + s.length) % p := by rw [Nat.add_comm]
    rw [hu_j, hp.getElem_eq_mod (s.length + j) hidx]
    congr 1
  rw [hu_eq]
  exact isPrimitive_rotate (isPrimitive_take_minimalPeriod hw) s.length

end PrimitivityPeriodicityBridge

/-! ### Existence and uniqueness of primitive root decompositions -/

section PrimitiveRootDecomposition

variable {α : Type*}

private lemma length_flatten_replicate (m : ℕ) (u : List α) :
    (replicate m u).flatten.length = m * u.length := by
  induction m with
  | zero => simp
  | succ m ih => simp only [replicate_succ, flatten_cons, length_append, ih, Nat.succ_mul]; omega

private lemma take_flatten_replicate {m : ℕ} (hm : 1 ≤ m) (u : List α) :
    (replicate m u).flatten.take u.length = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, replicate_succ, flatten_cons, take_left]

private lemma getElem_flatten_replicate {m : ℕ} {u : List α} {i : ℕ}
    (hi : i < (replicate m u).flatten.length) :
    (replicate m u).flatten[i] = u[i % u.length]'(by
      have hpos : 0 < u.length := by
        rw [length_flatten_replicate] at hi
        by_contra h0
        simp only [Nat.not_lt, Nat.le_zero] at h0
        rw [h0, Nat.mul_zero] at hi
        omega
      exact Nat.mod_lt i hpos) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    simp only [replicate_succ, flatten_cons] at hi ⊢
    by_cases hiu : i < u.length
    · rw [getElem_append_left hiu]
      simp only [Nat.mod_eq_of_lt hiu]
    · have hge : u.length ≤ i := Nat.le_of_not_lt hiu
      rw [getElem_append_right hge]
      have hi' : i - u.length < (replicate m u).flatten.length := by
        rw [length_append] at hi; omega
      rw [ih hi']
      congr 1
      have hsub : i - u.length + u.length = i := Nat.sub_add_cancel hge
      conv_rhs => rw [← hsub, Nat.add_mod_right]

private lemma hasBoundedPeriod_flatten_replicate {m : ℕ} (hm : 1 ≤ m) {u : List α} (hu : u ≠ []) :
    HasBoundedPeriod (replicate m u).flatten u.length := by
  have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hu_pos, ?_, fun i hi ↦ ?_⟩
  · rw [length_flatten_replicate]
    exact Nat.le_mul_of_pos_left u.length hm
  · have hi0 : i < (replicate m u).flatten.length := by omega
    rw [getElem_flatten_replicate hi0, getElem_flatten_replicate hi]
    congr 1
    exact (Nat.add_mod_right i u.length).symm

/-- Every nonempty finite word `w` can be written as `(replicate m u).flatten` for some primitive
word `u` and positive integer `m ≥ 1` with `m * u.length = w.length`. -/
theorem exists_primitive_root {w : List α} (hw : w ≠ []) :
    ∃ u m, u.IsPrimitive ∧ 1 ≤ m ∧ m * u.length = w.length ∧ (replicate m u).flatten = w := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ d ∣ w.length ∧ w.rotate d = w :=
    ⟨w.length, length_pos_of_ne_nil hw, dvd_refl w.length, rotate_length w⟩
  let d₀ := Nat.find hex
  obtain ⟨hd₀_pos, hd₀_dvd, hd₀_rot⟩ := Nat.find_spec hex
  have hd₀_le : d₀ ≤ w.length := Nat.le_of_dvd (length_pos_of_ne_nil hw) hd₀_dvd
  have hw_per : HasBoundedPeriod w d₀ := hasBoundedPeriod_of_rotate_eq hd₀_rot hd₀_pos hd₀_le
  set u := w.take d₀
  have hu_len : u.length = d₀ := length_take_of_le hd₀_le
  have hu_ne : u ≠ [] := ne_nil_of_length_pos (hu_len.symm ▸ hd₀_pos)
  set m := w.length / d₀
  have hm_mul : m * d₀ = w.length := Nat.div_mul_cancel hd₀_dvd
  have hm_pos : 1 ≤ m := Nat.div_pos hd₀_le hd₀_pos
  have hu_prim : u.IsPrimitive := by
    by_contra hnp
    obtain ⟨g, hg_pos, hg_lt, hg_dvd, _, hper_g⟩ :=
      exists_dvd_hasBoundedPeriod_of_not_isPrimitive hu_ne hnp
    rw [hu_len] at hg_lt hg_dvd
    have hwg : HasBoundedPeriod w g :=
      hasBoundedPeriod_of_hasBoundedPeriod_take_of_dvd hw_per hg_dvd hper_g
    have hg_dvd_w : g ∣ w.length := hg_dvd.trans hd₀_dvd
    have hrot_g : w.rotate g = w := rotate_eq_self_of_hasBoundedPeriod_dvd hwg hg_dvd_w
    exact Nat.find_min hex hg_lt ⟨hg_pos, hg_dvd_w, hrot_g⟩
  have hflat_eq : (replicate m u).flatten = w := by
    have hflat_per : HasBoundedPeriod (replicate m u).flatten d₀ :=
      hu_len ▸ hasBoundedPeriod_flatten_replicate hm_pos hu_ne
    have hflat_len : (replicate m u).flatten.length = w.length := by
      rw [length_flatten_replicate, hu_len, hm_mul]
    have hflat_take : (replicate m u).flatten.take d₀ = w.take d₀ := by
      calc (replicate m u).flatten.take d₀
          = (replicate m u).flatten.take u.length := by rw [hu_len]
        _ = u := take_flatten_replicate hm_pos u
        _ = w.take d₀ := rfl
    exact hflat_per.eq_of_take_eq hw_per hflat_len hflat_take
  exact ⟨u, m, hu_prim, hm_pos, hu_len ▸ hm_mul, hflat_eq⟩

/-- Uniqueness of the primitive root factorization: if `(replicate m₁ u₁).flatten =
(replicate m₂ u₂).flatten` for primitive words `u₁, u₂` and `1 ≤ m₁, m₂`, then `u₁ = u₂` and
`m₁ = m₂`. -/
theorem primitive_root_unique {u₁ u₂ : List α} {m₁ m₂ : ℕ}
    (hu₁ : u₁.IsPrimitive) (hu₂ : u₂.IsPrimitive) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (heq : (replicate m₁ u₁).flatten = (replicate m₂ u₂).flatten) :
    u₁ = u₂ ∧ m₁ = m₂ := by
  set w := (replicate m₁ u₁).flatten
  have hlen1 : w.length = m₁ * u₁.length := length_flatten_replicate m₁ u₁
  have hlen2 : w.length = m₂ * u₂.length := heq ▸ length_flatten_replicate m₂ u₂
  have hu₁_pos : 0 < u₁.length := length_pos_of_ne_nil hu₁.1
  have hu₂_pos : 0 < u₂.length := length_pos_of_ne_nil hu₂.1
  have hper1 : HasBoundedPeriod w u₁.length := hasBoundedPeriod_flatten_replicate hm₁ hu₁.1
  have hper2 : HasBoundedPeriod w u₂.length := heq ▸ hasBoundedPeriod_flatten_replicate hm₂ hu₂.1
  have hlen_u : u₁.length = u₂.length := by
    by_cases hm₁1 : m₁ = 1
    · subst hm₁1
      have hw_eq : w = u₁ := by simp [w]
      have hu₂_dvd : u₂.length ∣ u₁.length := ⟨m₂, by rw [← hw_eq, hlen2, Nat.mul_comm]⟩
      by_contra hne
      have hu₂_lt : u₂.length < u₁.length := by
        have := Nat.le_of_dvd hu₁_pos hu₂_dvd
        exact lt_of_le_of_ne this (Ne.symm hne)
      exact (isPrimitive_iff_forall_dvd_not_hasBoundedPeriod.mp hu₁).2 u₂.length hu₂_dvd hu₂_lt
        (hw_eq ▸ hper2)
    · by_cases hm₂1 : m₂ = 1
      · subst hm₂1
        have hw_eq : w = u₂ := by rw [heq]; simp
        have hu₁_dvd : u₁.length ∣ u₂.length := ⟨m₁, by rw [← hw_eq, hlen1, Nat.mul_comm]⟩
        by_contra hne
        have hu₁_lt : u₁.length < u₂.length := by
          have := Nat.le_of_dvd hu₂_pos hu₁_dvd
          exact lt_of_le_of_ne this hne
        exact (isPrimitive_iff_forall_dvd_not_hasBoundedPeriod.mp hu₂).2 u₁.length hu₁_dvd hu₁_lt
          (hw_eq ▸ hper1)
      · have h2p₁ : 2 * u₁.length ≤ w.length := by
          rw [hlen1]; exact Nat.mul_le_mul_right u₁.length (by omega)
        have h2p₂ : 2 * u₂.length ≤ w.length := by
          rw [hlen2]; exact Nat.mul_le_mul_right u₂.length (by omega)
        have hfw := hper1.gcd hper2 (by omega)
        set g := Nat.gcd u₁.length u₂.length
        have htake1 : w.take u₁.length = u₁ := take_flatten_replicate hm₁ u₁
        have htake2 : w.take u₂.length = u₂ := heq ▸ take_flatten_replicate hm₂ u₂
        have hg_le1 : g ≤ u₁.length := Nat.gcd_le_left u₂.length hu₁_pos
        have hg_le2 : g ≤ u₂.length := Nat.gcd_le_right u₁.length hu₂_pos
        have hper_u1 : HasBoundedPeriod u₁ g := htake1 ▸ hfw.take hg_le1
        have hper_u2 : HasBoundedPeriod u₂ g := htake2 ▸ hfw.take hg_le2
        have hg_eq1 : g = u₁.length := by
          by_contra hne
          exact (isPrimitive_iff_forall_dvd_not_hasBoundedPeriod.mp hu₁).2 g
            (Nat.gcd_dvd_left _ _) (lt_of_le_of_ne hg_le1 hne) hper_u1
        have hg_eq2 : g = u₂.length := by
          by_contra hne
          exact (isPrimitive_iff_forall_dvd_not_hasBoundedPeriod.mp hu₂).2 g
            (Nat.gcd_dvd_right _ _) (lt_of_le_of_ne hg_le2 hne) hper_u2
        exact hg_eq1.symm.trans hg_eq2
  have hu_eq : u₁ = u₂ :=
    calc u₁ = (replicate m₁ u₁).flatten.take u₁.length := (take_flatten_replicate hm₁ u₁).symm
      _ = (replicate m₂ u₂).flatten.take u₂.length := by
            rw [← hlen_u]; exact congrArg (take u₁.length) heq
      _ = u₂ := take_flatten_replicate hm₂ u₂
  have hm_eq : m₁ = m₂ := by
    have hmul : m₁ * u₁.length = m₂ * u₁.length := by rw [← hlen1, hlen2, hlen_u]
    exact Nat.eq_of_mul_eq_mul_right hu₁_pos hmul
  exact ⟨hu_eq, hm_eq⟩

end PrimitiveRootDecomposition

/-! ### Enumeration of primitive words and Möbius inversion -/

section PrimitiveEnumeration

open scoped ArithmeticFunction.Moebius

/-- The finite set of primitive words of exact length `n` over a finite alphabet `α`. -/
def primitiveWords (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (wordsOfLength α n).filter IsPrimitive

lemma primitiveWords_def (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    primitiveWords α n = (wordsOfLength α n).filter IsPrimitive :=
  rfl

@[simp, grind =] lemma mem_primitiveWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {w : List α} : w ∈ primitiveWords α n ↔ w.length = n ∧ IsPrimitive w := by
  rw [primitiveWords_def, Finset.mem_filter, mem_wordsOfLength]

/-- There are no primitive words of length `0`. -/
@[simp, grind =] lemma primitiveWords_zero (α : Type*) [Fintype α] [DecidableEq α] :
    primitiveWords α 0 = ∅ := by
  ext w
  simp only [mem_primitiveWords_iff, length_eq_zero_iff, Finset.notMem_empty, iff_false, not_and]
  rintro rfl h
  exact h.1 rfl

/-- The primitive words of length `1` over `α` are precisely the single-letter words `[a]`. -/
lemma primitiveWords_one (α : Type*) [Fintype α] [DecidableEq α] :
    primitiveWords α 1 = Finset.univ.map ⟨fun a ↦ [a], fun _ _ h ↦ (cons.inj h).1⟩ := by
  ext w
  simp only [mem_primitiveWords_iff, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlen, _⟩
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hlen
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, isPrimitive_singleton a⟩

/-- The number of primitive words of length `1` over `α` equals `Fintype.card α`. -/
@[simp, grind =] lemma card_primitiveWords_one (α : Type*) [Fintype α] [DecidableEq α] :
    (primitiveWords α 1).card = Fintype.card α := by
  rw [primitiveWords_one, Finset.card_map, Finset.card_univ]

/-- The Möbius primitive-word counting function `∑ d ∈ p.divisors, μ d * (σ : ℤ) ^ (p / d)`. -/
def primCount (σ p : ℕ) : ℤ :=
  ∑ d ∈ p.divisors, μ d * (σ : ℤ) ^ (p / d)

lemma primCount_def (σ p : ℕ) :
    primCount σ p = ∑ d ∈ p.divisors, μ d * (σ : ℤ) ^ (p / d) :=
  rfl

@[simp, grind =] lemma primCount_zero (σ : ℕ) : primCount σ 0 = 0 := by
  simp [primCount_def]

@[simp, grind =] lemma primCount_one (σ : ℕ) : primCount σ 1 = (σ : ℤ) := by
  simp [primCount_def]

/-- For a prime length `p`, `primCount σ p = (σ : ℤ) ^ p - (σ : ℤ)`. -/
lemma primCount_prime (σ : ℕ) {p : ℕ} (hp : p.Prime) :
    primCount σ p = (σ : ℤ) ^ p - (σ : ℤ) := by
  rw [primCount_def, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp only [ArithmeticFunction.moebius_apply_one, Nat.div_one, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_prime hp, pow_one, one_mul, neg_mul]
  ring

/-- Divisor partition identity: for every finite alphabet `α` and every `n > 0`,
`∑ d ∈ n.divisors, (primitiveWords α d).card = Fintype.card α ^ n`. -/
theorem sum_card_primitiveWords_divisors {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 0 < n) :
    ∑ d ∈ n.divisors, (primitiveWords α d).card = Fintype.card α ^ n := by
  let S : ℕ → Finset (List α) := fun d ↦
    (primitiveWords α d).image (fun u ↦ (replicate (n / d) u).flatten)
  have hcard_S : ∀ d ∈ n.divisors, (S d).card = (primitiveWords α d).card := by
    intro d hd
    refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
    rw [Finset.mem_coe, mem_primitiveWords_iff] at hu₁ hu₂
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_le : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
    have hm_pos : 1 ≤ n / d := Nat.div_pos hd_le hd_pos
    have h1 := take_flatten_replicate hm_pos u₁
    have h2 := take_flatten_replicate hm_pos u₂
    rw [hu₁.1] at h1
    rw [hu₂.1] at h2
    exact h1.symm.trans ((congrArg (take d) heq).trans h2)
  have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ) S := by
    intro d₁ hd₁ d₂ hd₂ hne
    change _root_.Disjoint (S d₁) (S d₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, heq⟩
    rw [mem_primitiveWords_iff] at hu₁ hu₂
    rw [Finset.mem_coe] at hd₁ hd₂
    have hm₁ : 1 ≤ n / d₁ :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
    have hm₂ : 1 ≤ n / d₂ :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd₂)) (Nat.pos_of_mem_divisors hd₂)
    have hu_eq := (primitive_root_unique hu₁.2 hu₂.2 hm₁ hm₂ heq.symm).1
    exact hne (hu₁.1.symm.trans ((congrArg length hu_eq).trans hu₂.1))
  have hunion : n.divisors.biUnion S = wordsOfLength α n := by
    ext w
    rw [Finset.mem_biUnion, mem_wordsOfLength]
    constructor
    · rintro ⟨d, hd, hw⟩
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rw [mem_primitiveWords_iff] at hu
      rw [length_flatten_replicate, hu.1]
      exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    · intro hlen
      have hw_ne : w ≠ [] := ne_nil_of_length_pos (hlen.symm ▸ hn)
      obtain ⟨u, m, hu_prim, hm_pos, hm_mul, hflat⟩ := exists_primitive_root hw_ne
      set d := u.length
      have hd_pos : 0 < d := length_pos_of_ne_nil hu_prim.1
      have hd_dvd : d ∣ n := ⟨m, by rw [← hlen, ← hm_mul, Nat.mul_comm]⟩
      have hm_eq : m = n / d := by
        rw [← hlen, ← hm_mul, Nat.mul_div_cancel _ hd_pos]
      refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, hn.ne'⟩, Finset.mem_image.mpr ⟨u, ?_, ?_⟩⟩
      · exact mem_primitiveWords_iff.mpr ⟨rfl, hu_prim⟩
      · rw [← hm_eq, hflat]
  calc ∑ d ∈ n.divisors, (primitiveWords α d).card
      = ∑ d ∈ n.divisors, (S d).card := Finset.sum_congr rfl fun d hd ↦ (hcard_S d hd).symm
    _ = (n.divisors.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ = (wordsOfLength α n).card := by rw [hunion]
    _ = Fintype.card α ^ n := card_wordsOfLength α n

/-- **Möbius inversion formula for primitive words**: for every finite alphabet `α` and every
positive length `p > 0`, `((primitiveWords α p).card : ℤ) = primCount (Fintype.card α) p`. -/
theorem card_primitiveWords_eq_primCount {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp : 0 < p) :
    ((primitiveWords α p).card : ℤ) = primCount (Fintype.card α) p := by
  have hsum : ∀ n > 0, ∑ d ∈ n.divisors, ((primitiveWords α d).card : ℤ) =
      (Fintype.card α : ℤ) ^ n := fun n hn ↦ by
    exact_mod_cast sum_card_primitiveWords_divisors (α := α) hn
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) p hp
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal (fun d q ↦ μ d * (Fintype.card α : ℤ) ^ q),
    primCount_def]

/-- Proper-divisor subtraction formula for primitive words of length `p > 0`. -/
theorem card_primitiveWords_eq_pow_sub_properDivisors {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : 0 < p) :
    (primitiveWords α p).card =
      Fintype.card α ^ p - ∑ d ∈ p.properDivisors, (primitiveWords α d).card := by
  have hsum := sum_card_primitiveWords_divisors (α := α) hp
  rw [← Nat.insert_self_properDivisors hp.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  omega

/-- For any prime `p`, `(primitiveWords α p).card = Fintype.card α ^ p - Fintype.card α`. -/
theorem card_primitiveWords_prime {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp : p.Prime) :
    (primitiveWords α p).card = Fintype.card α ^ p - Fintype.card α := by
  rw [card_primitiveWords_eq_pow_sub_properDivisors hp.pos, hp.properDivisors,
    Finset.sum_singleton, card_primitiveWords_one]

/-- Nonnegativity of `primCount σ p` for all `σ, p : ℕ`. -/
theorem primCount_nonneg (σ p : ℕ) : 0 ≤ primCount σ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h := card_primitiveWords_eq_primCount (α := Fin σ) hp
    rw [Fintype.card_fin] at h
    omega

/-- Strict positivity of `primCount σ p` whenever the alphabet size satisfies `σ ≥ 2` and `p ≥
1`. -/
theorem primCount_pos_of_two_le {σ p : ℕ} (hσ : 2 ≤ σ) (hp : 1 ≤ p) : 0 < primCount σ p := by
  have h := card_primitiveWords_eq_primCount (α := Fin σ) hp
  rw [Fintype.card_fin] at h
  let a₁ : Fin σ := ⟨1, by omega⟩
  let a₀ : Fin σ := ⟨0, by omega⟩
  let w : List (Fin σ) := a₁ :: replicate (p - 1) a₀
  have hlen : w.length = p := by simp only [w, length_cons, length_replicate]; omega
  have hw_prim : IsPrimitive w := by
    refine ⟨cons_ne_nil a₁ _, fun d hd0 hdl hrot ↦ ?_⟩
    have h0_lt : 0 < w.length := hlen.symm ▸ hp
    have hget := congrArg (fun l : List (Fin σ) ↦ l[0]?) hrot
    have h0_rot : 0 < (w.rotate d).length := by rw [length_rotate]; exact h0_lt
    rw [getElem?_eq_getElem h0_rot, getElem?_eq_getElem h0_lt, Option.some.injEq,
      getElem_rotate, Nat.zero_add] at hget
    simp only [Nat.mod_eq_of_lt hdl] at hget
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    have hwd : w[d' + 1]'hdl = a₀ := by
      simp only [w, getElem_cons_succ, getElem_replicate]
    have hw0 : w[0]'h0_lt = a₁ := rfl
    rw [hwd, hw0] at hget
    have h10 := congrArg Fin.val hget
    simp [a₀, a₁] at h10
  have hw_mem : w ∈ primitiveWords (Fin σ) p := mem_primitiveWords_iff.mpr ⟨hlen, hw_prim⟩
  have hcard_pos : 0 < (primitiveWords (Fin σ) p).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
  omega

end PrimitiveEnumeration

/-! ### Concrete binary witnesses -/

section Witnesses

/-- Positive primitivity witness: `[0, 1]` over `Fin 2` is primitive. -/
theorem isPrimitive_zero_one_fin2 : IsPrimitive ([0, 1] : List (Fin 2)) := by decide

/-- Negative primitivity witness: `[0, 1, 0, 1]` over `Fin 2` is not primitive. -/
theorem not_isPrimitive_zero_one_zero_one_fin2 :
    ¬ IsPrimitive ([0, 1, 0, 1] : List (Fin 2)) := by
  decide

/-- Positive `IsPPeriodic` witness: `[0, 1, 0, 1]` over `Fin 2` is `2`-periodic. -/
theorem isPPeriodic_zero_one_zero_one_two : IsPPeriodic ([0, 1, 0, 1] : List (Fin 2)) 2 := by
  decide

/-- Negative `IsPPeriodic` witness: `[0, 1, 0]` over `Fin 2` has minimal period `2` but is not
`2`-periodic since `2 * 2 > 3`. -/
theorem not_isPPeriodic_zero_one_zero_two : ¬ IsPPeriodic ([0, 1, 0] : List (Fin 2)) 2 := by
  decide

/-- Exact count of binary primitive words of length `4`: `2 ^ 4 - 2 ^ 2 = 12`. -/
theorem card_primitiveWords_fin2_four : (primitiveWords (Fin 2) 4).card = 12 := by
  have h1 := card_primitiveWords_eq_pow_sub_properDivisors (α := Fin 2) (p := 4) (by decide)
  have h2 := card_primitiveWords_eq_pow_sub_properDivisors (α := Fin 2) (p := 2) (by decide)
  have hp4 : (4 : ℕ).properDivisors = {1, 2} := by decide
  have hp2 : (2 : ℕ).properDivisors = {1} := by decide
  rw [hp4, Finset.sum_pair (by decide), card_primitiveWords_one] at h1
  rw [hp2, Finset.sum_singleton, card_primitiveWords_one] at h2
  rw [Fintype.card_fin] at h1 h2
  omega

/-- Exact count of binary primitive words of length `6`: `2 ^ 6 - (2 + 2 + 6) = 54`. -/
theorem card_primitiveWords_fin2_six : (primitiveWords (Fin 2) 6).card = 54 := by
  have h1 := card_primitiveWords_eq_pow_sub_properDivisors (α := Fin 2) (p := 6) (by decide)
  have h2 := card_primitiveWords_eq_pow_sub_properDivisors (α := Fin 2) (p := 2) (by decide)
  have h3 := card_primitiveWords_eq_pow_sub_properDivisors (α := Fin 2) (p := 3) (by decide)
  have hp6 : (6 : ℕ).properDivisors = {1, 2, 3} := by decide
  have hp2 : (2 : ℕ).properDivisors = {1} := by decide
  have hp3 : (3 : ℕ).properDivisors = {1} := by decide
  rw [hp6, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    card_primitiveWords_one] at h1
  rw [hp2, Finset.sum_singleton, card_primitiveWords_one] at h2
  rw [hp3, Finset.sum_singleton, card_primitiveWords_one] at h3
  rw [Fintype.card_fin] at h1 h2 h3
  omega

end Witnesses

end List
