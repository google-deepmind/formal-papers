module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.Set.Card

/-!
# Finite-Word Bounded Periods, Fine–Wilf's Theorem, and Palindrome Window Bounds

This module develops bounded finite-word periodicity (`1 ≤ p ≤ w.length`) on `List α` over an
arbitrary alphabet `α` (built on `List.HasPeriod` from `Mathlib.Data.List.PeriodicityLemma`),
palindromic prefix periods, Fine and Wilf's theorem for bounded periods, minimal periods, and the
short-window bound that any finite word `w` contains at most two distinct palindromic factors of
length `n` whenever `4 * (w.length - n) ≤ n`.

## Main declarations

- `List.HasBoundedPeriod`, `List.hasBoundedPeriod_def`, `List.hasBoundedPeriod_iff`,
  `List.hasBoundedPeriod_iff_getElem`:
  bounded positive periods `1 ≤ p ≤ w.length` of a finite word `w : List α`, with structural closure
  (`List.HasBoundedPeriod.take`, `List.HasBoundedPeriod.drop`, `List.HasBoundedPeriod.infix`,
  `List.HasBoundedPeriod.reverse`, `List.HasBoundedPeriod.of_dvd`) and modular reduction
  (`List.HasBoundedPeriod.getElem_eq_mod`, `List.HasBoundedPeriod.eq_of_take_eq`).
- `List.Palindrome.getElem_eq_sub`, `List.palindrome_iff_forall_getElem`,
  `List.Palindrome.hasBoundedPeriod_sub_of_prefix`,
  `List.hasBoundedPeriod_two_mul_of_palindrome_take_drop`:
  palindromic reflection and periods induced by nonempty proper palindromic prefixes or
  overlapping shifted palindromes.
- `List.HasBoundedPeriod.gcd`:
  Fine and Wilf's theorem for bounded finite-word periods.
- `List.minimalPeriod`, `List.exists_minimalPeriod_of_hasBoundedPeriod`,
  `List.hasBoundedPeriod_minimalPeriod`, `List.minimalPeriod_dvd`:
  minimal positive period and divisibility under the Fine–Wilf length threshold.
- `List.ncard_palindromic_factors_le_two`:
  at most two distinct palindromic factors of length `n` occur in any word `w` satisfying
  `4 * (w.length - n) ≤ n`.
- `List.hasBoundedPeriod_zero_one_zero_two`, `List.not_hasBoundedPeriod_zero_one_one_two`,
  `List.fine_wilf_sharpness_witness`, `List.ncard_palindromic_factors_sharpness`:
  positive, negative, and sharpness witnesses.

## References

* Jeffrey Shallit, *Palindrome complexity versus factor complexity*, arXiv:2606.08127 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section FiniteWordPeriods

variable {α : Type*}

/-- A positive integer `p` (`1 ≤ p ≤ w.length`) is a bounded period of a finite word `w : List α`
if `w.HasPeriod p` holds. -/
def HasBoundedPeriod (w : List α) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ w.length ∧ w.HasPeriod p

lemma hasBoundedPeriod_def (w : List α) (p : ℕ) :
    HasBoundedPeriod w p = (1 ≤ p ∧ p ≤ w.length ∧ w.HasPeriod p) :=
  rfl

@[simp, grind =] lemma hasBoundedPeriod_iff {w : List α} {p : ℕ} :
    HasBoundedPeriod w p ↔ 1 ≤ p ∧ p ≤ w.length ∧ w.HasPeriod p :=
  Iff.rfl

/-- Indexwise characterization of `HasBoundedPeriod w p`: `1 ≤ p ≤ w.length` and `w[i] = w[i + p]`
for every index `i` with `i + p < w.length`. -/
lemma hasBoundedPeriod_iff_getElem {w : List α} {p : ℕ} :
    HasBoundedPeriod w p ↔
      1 ≤ p ∧ p ≤ w.length ∧ ∀ (i : ℕ) (hi : i + p < w.length), w[i] = w[i + p] := by
  rw [hasBoundedPeriod_iff, hasPeriod_iff_getElem?]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi_lt : i < w.length := by omega
    have hopt := h i (by omega)
    rwa [getElem?_eq_getElem hi_lt, getElem?_eq_getElem hi, Option.some.injEq] at hopt
  · have hi_lt : i < w.length := by omega
    have hip_lt : i + p < w.length := by omega
    rw [getElem?_eq_getElem hi_lt, getElem?_eq_getElem hip_lt, Option.some.injEq]
    exact h i hip_lt

/-- Every bounded period of `w` is strictly positive. -/
lemma HasBoundedPeriod.pos {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) : 0 < p := h.1

/-- Every bounded period of `w` is at most `w.length`. -/
lemma HasBoundedPeriod.le_length {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) :
    p ≤ w.length := h.2.1

/-- Every bounded period of `w` is a `List.HasPeriod` period of `w`. -/
lemma HasBoundedPeriod.hasPeriod {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) :
    w.HasPeriod p := h.2.2

/-- Periodicity equation `w[i] = w[i + p]` whenever `i + p < w.length`. -/
lemma HasBoundedPeriod.getElem_eq_add {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) {i : ℕ}
    (hi : i + p < w.length) : w[i] = w[i + p] :=
  (hasBoundedPeriod_iff_getElem.mp h).2.2 i hi

/-- Every nonempty word `w` has bounded period `w.length`. -/
lemma hasBoundedPeriod_length {w : List α} (hw : 0 < w.length) :
    HasBoundedPeriod w w.length :=
  ⟨hw, le_rfl, hasPeriod_of_length_le w w.length le_rfl⟩

/-- The empty word `[]` admits no bounded period. -/
lemma not_hasBoundedPeriod_nil (p : ℕ) : ¬ HasBoundedPeriod ([] : List α) p := fun h ↦ by
  have := h.pos; have := h.le_length; simp only [length_nil] at *; omega

/-- A positive integer `p ≤ w.length` is a bounded period of `w` iff the length-`(w.length - p)`
prefix equals the suffix obtained by dropping `p` letters. -/
lemma hasBoundedPeriod_iff_take_eq_drop {w : List α} {p : ℕ} :
    HasBoundedPeriod w p ↔ 1 ≤ p ∧ p ≤ w.length ∧ w.take (w.length - p) = w.drop p := by
  rw [hasBoundedPeriod_iff_getElem]
  constructor
  · rintro ⟨hp1, hplen, hper⟩
    refine ⟨hp1, hplen, ext_getElem (by simp only [length_take, length_drop]; omega)
      fun i hi₁ hi₂ ↦ ?_⟩
    simp only [length_take, Nat.min_eq_left (Nat.sub_le _ _)] at hi₁
    rw [getElem_take, getElem_drop]
    simpa only [Nat.add_comm p i] using hper i (by omega)
  · rintro ⟨hp1, hplen, heq⟩
    refine ⟨hp1, hplen, fun i hi ↦ ?_⟩
    have hi_sub : i < w.length - p := by omega
    have hget := congrArg (fun l : List α ↦ l[i]?) heq
    have hi₁ : i < (w.take (w.length - p)).length := by
      simp only [length_take, Nat.min_eq_left (Nat.sub_le _ _)]; exact hi_sub
    have hi₂ : i < (w.drop p).length := by simp only [length_drop]; exact hi_sub
    rw [getElem?_eq_getElem hi₁, getElem?_eq_getElem hi₂, Option.some.injEq,
      getElem_take, getElem_drop] at hget
    simpa only [Nat.add_comm p i] using hget

/-- Decidability of `HasBoundedPeriod w p` when `α` has decidable equality. -/
instance instDecidableHasBoundedPeriod [DecidableEq α] (w : List α) (p : ℕ) :
    Decidable (HasBoundedPeriod w p) :=
  decidable_of_iff _ hasBoundedPeriod_iff_take_eq_drop.symm

/-- Restricting a word with bounded period `p` to a prefix of length `m ≥ p` preserves bounded
period `p`. -/
lemma HasBoundedPeriod.take {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) {m : ℕ}
    (hm : p ≤ m) : HasBoundedPeriod (w.take m) p :=
  ⟨h.pos, by simp only [length_take]; exact le_min hm h.le_length,
    h.hasPeriod.infix (take_prefix m w).isInfix⟩

/-- Dropping the first `m` letters of a word with bounded period `p` preserves bounded period `p`
whenever the suffix has length at least `p`. -/
lemma HasBoundedPeriod.drop {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) {m : ℕ}
    (hm : p ≤ (w.drop m).length) : HasBoundedPeriod (w.drop m) p :=
  ⟨h.pos, hm, h.hasPeriod.infix (drop_suffix m w).isInfix⟩

/-- Any infix `u` of `w` of length at least `p` inherits bounded period `p` from `w`. -/
lemma HasBoundedPeriod.infix {u w : List α} {p : ℕ} (huw : u <:+: w) (hw : HasBoundedPeriod w p)
    (hpu : p ≤ u.length) : HasBoundedPeriod u p :=
  ⟨hw.pos, hpu, hw.hasPeriod.infix huw⟩

/-- Reversing a word preserves all of its bounded periods. -/
lemma HasBoundedPeriod.reverse {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) :
    HasBoundedPeriod w.reverse p := by
  refine hasBoundedPeriod_iff_getElem.mpr
    ⟨h.pos, by simpa only [length_reverse] using h.le_length, fun i hi ↦ ?_⟩
  simp only [length_reverse] at hi; rw [getElem_reverse, getElem_reverse]
  have hidx : (w.length - 1 - (i + p)) + p = w.length - 1 - i := by omega
  simpa only [hidx] using (h.getElem_eq_add (i := w.length - 1 - (i + p)) (by omega)).symm

/-- Iterated periodicity: `w[i] = w[i + k * d]` whenever `w` has bounded period `d` and
`i + k * d < w.length`. -/
lemma HasBoundedPeriod.getElem_eq_add_mul {w : List α} {d : ℕ} (h : HasBoundedPeriod w d) :
    ∀ {k i : ℕ} (hi : i + k * d < w.length), w[i] = w[i + k * d]
  | 0, i, hi => by simp
  | k + 1, i, hi => by
    have hsucc : i + (k + 1) * d = (i + k * d) + d := by rw [Nat.succ_mul, Nat.add_assoc]
    have hi' : i + k * d < w.length := by have hd := h.pos; rw [hsucc] at hi; omega
    have hstep : w[i + k * d] = w[i + (k + 1) * d] := by
      simpa only [hsucc] using h.getElem_eq_add (i := i + k * d) (by omega)
    exact (h.getElem_eq_add_mul hi').trans hstep

/-- Every multiple `k * d` (`1 ≤ k`, `k * d ≤ w.length`) of a bounded period `d` of `w` is also a
bounded period of `w`. -/
lemma HasBoundedPeriod.of_dvd {w : List α} {d k : ℕ} (h : HasBoundedPeriod w d) (hk : 1 ≤ k)
    (hkd : k * d ≤ w.length) : HasBoundedPeriod w (k * d) :=
  hasBoundedPeriod_iff_getElem.mpr
    ⟨le_trans hk (Nat.le_mul_of_pos_right k h.pos), hkd, fun _ hi ↦ h.getElem_eq_add_mul hi⟩

/-- Modular index reduction for periodic words: `w[i] = w[i % p]` for every `i < w.length`. -/
lemma HasBoundedPeriod.getElem_eq_mod {w : List α} {p : ℕ} (h : HasBoundedPeriod w p) :
    ∀ i (hi : i < w.length), w[i] = w[i % p]'(Nat.mod_lt _ h.pos |>.trans_le h.le_length) := by
  intro i hi
  have hdiv : i % p + (i / p) * p = i := by rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  simpa only [hdiv] using
    (h.getElem_eq_add_mul (k := i / p) (i := i % p) (by simpa only [hdiv] using hi)).symm

/-- Two positions congruent modulo a bounded period `p` carry equal letters. -/
lemma HasBoundedPeriod.getElem_eq_of_mod_eq {w : List α} {p : ℕ} (h : HasBoundedPeriod w p)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hmod : i % p = j % p) :
    w[i] = w[j] := by
  rw [h.getElem_eq_mod i hi, h.getElem_eq_mod j hj]; simp only [hmod]

/-- Two equal-length words with the same bounded period `p` and identical length-`p` prefixes are
equal. -/
theorem HasBoundedPeriod.eq_of_take_eq {u v : List α} {p : ℕ} (hu : HasBoundedPeriod u p)
    (hv : HasBoundedPeriod v p) (hlen : u.length = v.length) (htake : u.take p = v.take p) :
    u = v := by
  refine ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  rw [hu.getElem_eq_mod i hi₁, hv.getElem_eq_mod i hi₂]
  have hmod : i % p < p := Nat.mod_lt _ hu.pos
  have hu_lt : i % p < (u.take p).length := by
    simp only [length_take]; exact lt_min hmod (hmod.trans_le hu.le_length)
  have hv_lt : i % p < (v.take p).length := by
    simp only [length_take]; exact lt_min hmod (hmod.trans_le hv.le_length)
  have h1 : (u.take p)[i % p]'hu_lt = u[i % p]'(hmod.trans_le hu.le_length) := getElem_take
  have h2 : (v.take p)[i % p]'hv_lt = v[i % p]'(hmod.trans_le hv.le_length) := getElem_take
  rw [← h1, ← h2]
  have hget := congrArg (fun l : List α ↦ l[i % p]?) htake
  rw [getElem?_eq_getElem hu_lt, getElem?_eq_getElem hv_lt, Option.some.injEq] at hget
  exact hget

/-- Positive witness: `[0, 1, 0]` over `Fin 2` has bounded period `2`. -/
lemma hasBoundedPeriod_zero_one_zero_two : HasBoundedPeriod ([0, 1, 0] : List (Fin 2)) 2 := by
  decide

/-- Negative witness: `[0, 1, 1]` over `Fin 2` does not have bounded period `2`. -/
lemma not_hasBoundedPeriod_zero_one_one_two :
    ¬ HasBoundedPeriod ([0, 1, 1] : List (Fin 2)) 2 := by
  decide

end FiniteWordPeriods

section PalindromicPrefixPeriods

variable {α : Type*}

/-- Mirror symmetry of indexing inside a palindrome: `w[i] = w[w.length - 1 - i]`. -/
lemma Palindrome.getElem_eq_sub {w : List α} (hw : w.Palindrome) {i : ℕ}
    (hi : i < w.length) : w[i] = w[w.length - 1 - i]'(by omega) := by
  have hrev := hw.reverse_eq
  have hget := congrArg (fun l : List α ↦ l[i]?) hrev
  have hi_rev : i < w.reverse.length := by simpa only [length_reverse] using hi
  rw [getElem?_eq_getElem hi_rev, getElem?_eq_getElem hi, Option.some.injEq, getElem_reverse]
    at hget
  exact hget.symm

/-- Indexwise characterization of `List.Palindrome`. -/
lemma palindrome_iff_forall_getElem {w : List α} :
    w.Palindrome ↔
      ∀ (i : ℕ) (hi : i < w.length), w[i] = w[w.length - 1 - i]'(by omega) := by
  refine ⟨fun hw _ hi ↦ hw.getElem_eq_sub hi, fun h ↦ Palindrome.of_reverse_eq ?_⟩
  refine ext_getElem length_reverse fun i hi₁ hi₂ ↦ ?_
  rw [getElem_reverse]
  exact (h (w.length - 1 - i) (by omega)).trans (by congr 1; omega)

/-- If `w` is a palindrome and `x` is a nonempty proper palindromic prefix of `w`, then
`w.length - x.length` is a bounded period of `w`. -/
theorem Palindrome.hasBoundedPeriod_sub_of_prefix {w x : List α} (hw : w.Palindrome)
    (hxw : x <+: w) (hx_ne : x ≠ []) (hx_lt : x.length < w.length) (hx : x.Palindrome) :
    HasBoundedPeriod w (w.length - x.length) := by
  have hlt : w.length - x.length < w.length :=
    Nat.sub_lt (Nat.zero_lt_of_lt hx_lt) (length_pos_of_ne_nil hx_ne)
  refine hasBoundedPeriod_iff_getElem.mpr ⟨by omega, hlt.le, fun i hi ↦ ?_⟩
  have hix : i < x.length := by omega
  have hi_mir : x.length - 1 - i < x.length := by omega
  have hpref1 : w[i] = x[i] := (hxw.getElem hix).symm
  have hpalx : x[i] = x[x.length - 1 - i] := hx.getElem_eq_sub hix
  have hpref2 : x[x.length - 1 - i] = w[x.length - 1 - i] := hxw.getElem hi_mir
  have hpalw : w[x.length - 1 - i]'(hi_mir.trans hx_lt) =
      w[w.length - 1 - (x.length - 1 - i)] := hw.getElem_eq_sub (hi_mir.trans hx_lt)
  have hidx : w.length - 1 - (x.length - 1 - i) = i + (w.length - x.length) := by omega
  calc w[i] = x[i] := hpref1
    _ = x[x.length - 1 - i] := hpalx
    _ = w[x.length - 1 - i] := hpref2
    _ = w[w.length - 1 - (x.length - 1 - i)] := hpalw
    _ = w[i + (w.length - x.length)] := by simp only [hidx]

/-- If a word `y` of length `δ + n` (`0 < δ ≤ n`) has a palindromic prefix of length `n` and a
palindromic suffix of length `n` (`y.drop δ`), then `2 * δ` is a bounded period of `y`. -/
lemma hasBoundedPeriod_two_mul_of_palindrome_take_drop {y : List α} {δ n : ℕ}
    (hδ : 0 < δ) (hδn : δ ≤ n) (hlen : y.length = δ + n)
    (htake : (y.take n).Palindrome) (hdrop : (y.drop δ).Palindrome) :
    HasBoundedPeriod y (2 * δ) := by
  have htake_len : (y.take n).length = n := by simp only [length_take, hlen]; omega
  have hdrop_len : (y.drop δ).length = n := by simp only [length_drop, hlen]; omega
  refine hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by omega, fun i hi ↦ ?_⟩
  have h1 : y[i] = (y.take n)[i]'(by rw [htake_len]; omega) := getElem_take.symm
  have h2 : (y.take n)[i]'(by rw [htake_len]; omega) =
      (y.take n)[n - 1 - i]'(by rw [htake_len]; omega) := by
    simpa only [htake_len] using htake.getElem_eq_sub (i := i) (by rw [htake_len]; omega)
  have h3 : (y.take n)[n - 1 - i]'(by rw [htake_len]; omega) = y[n - 1 - i]'(by omega) :=
    getElem_take
  have h4 : y[n - 1 - i]'(by omega) =
      (y.drop δ)[n - 1 - i - δ]'(by rw [hdrop_len]; omega) := by
    rw [getElem_drop]; congr 1; omega
  have h5 : (y.drop δ)[n - 1 - i - δ]'(by rw [hdrop_len]; omega) =
      (y.drop δ)[n - 1 - (n - 1 - i - δ)]'(by rw [hdrop_len]; omega) := by
    simpa only [hdrop_len] using
      hdrop.getElem_eq_sub (i := n - 1 - i - δ) (by rw [hdrop_len]; omega)
  have h6 : (y.drop δ)[n - 1 - (n - 1 - i - δ)]'(by rw [hdrop_len]; omega) = y[i + 2 * δ]'hi := by
    rw [getElem_drop]; congr 1; omega
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

end PalindromicPrefixPeriods

section FineWilf

variable {α : Type*}

/-- **Fine and Wilf's theorem**: if a finite word `w` has bounded periods `p` and `q` and satisfies
`p + q - Nat.gcd p q ≤ w.length`, then `Nat.gcd p q` is also a bounded period of `w`. -/
theorem HasBoundedPeriod.gcd {w : List α} {p q : ℕ} (hp : HasBoundedPeriod w p)
    (hq : HasBoundedPeriod w q) (hlen : p + q - Nat.gcd p q ≤ w.length) :
    HasBoundedPeriod w (Nat.gcd p q) :=
  ⟨Nat.gcd_pos_of_pos_left q hp.pos, (Nat.gcd_le_left q hp.pos).trans hp.le_length,
    hp.hasPeriod.gcd hq.hasPeriod hlen⟩

/-- Sharpness witness for Fine and Wilf's theorem: `[0, 1, 0, 0, 1, 0]` of length
`6 = 3 + 5 - gcd 3 5 - 1` has bounded periods `3` and `5`, yet fails to have bounded period
`gcd 3 5 = 1`. -/
lemma fine_wilf_sharpness_witness :
    HasBoundedPeriod ([0, 1, 0, 0, 1, 0] : List (Fin 2)) 3 ∧
      HasBoundedPeriod ([0, 1, 0, 0, 1, 0] : List (Fin 2)) 5 ∧
      ([0, 1, 0, 0, 1, 0] : List (Fin 2)).length = 3 + 5 - Nat.gcd 3 5 - 1 ∧
      ¬ HasBoundedPeriod ([0, 1, 0, 0, 1, 0] : List (Fin 2)) (Nat.gcd 3 5) := by
  decide

end FineWilf

section MinimalPeriod

variable {α : Type*}

/-- The smallest positive bounded period of a finite word `w : List α` (taking value `0` on
`[]`). -/
noncomputable def minimalPeriod (w : List α) : ℕ := sInf {p : ℕ | HasBoundedPeriod w p}

lemma minimalPeriod_def (w : List α) : minimalPeriod w = sInf {p : ℕ | HasBoundedPeriod w p} := rfl

@[simp, grind =] lemma minimalPeriod_nil : minimalPeriod ([] : List α) = 0 := by
  rw [minimalPeriod_def]
  have hempty : {p : ℕ | HasBoundedPeriod ([] : List α) p} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ not_hasBoundedPeriod_nil p hp
  rw [hempty, Nat.sInf_empty]

/-- Existence of a minimal positive bounded period of `w`, which is `≤` every bounded period and
divides any bounded period `q` satisfying the Fine–Wilf threshold
`g₀ + q - Nat.gcd g₀ q ≤ w.length`. -/
theorem exists_minimalPeriod_of_hasBoundedPeriod {w : List α} (h : ∃ p, HasBoundedPeriod w p) :
    ∃ g₀ : ℕ, HasBoundedPeriod w g₀ ∧ (∀ p : ℕ, HasBoundedPeriod w p → g₀ ≤ p) ∧
      ∀ q : ℕ, HasBoundedPeriod w q → g₀ + q - Nat.gcd g₀ q ≤ w.length → g₀ ∣ q := by
  classical
  let g₀ := Nat.find h
  have hg₀ : HasBoundedPeriod w g₀ := Nat.find_spec h
  have hmin : ∀ p : ℕ, HasBoundedPeriod w p → g₀ ≤ p := fun p hp ↦ Nat.find_min' h hp
  refine ⟨g₀, hg₀, hmin, fun q hq hlen ↦ ?_⟩
  have hgcd : HasBoundedPeriod w (Nat.gcd g₀ q) := hg₀.gcd hq hlen
  have hle_gcd : g₀ ≤ Nat.gcd g₀ q := hmin (Nat.gcd g₀ q) hgcd
  have hgcd_le : Nat.gcd g₀ q ≤ g₀ := Nat.gcd_le_left q hg₀.pos
  have heq : g₀ = Nat.gcd g₀ q := le_antisymm hle_gcd hgcd_le
  rw [heq]
  exact Nat.gcd_dvd_right g₀ q

/-- Whenever `w` admits a bounded period (in particular whenever `w ≠ []`), `minimalPeriod w` is a
bounded period of `w`. -/
theorem hasBoundedPeriod_minimalPeriod {w : List α} (h : ∃ p, HasBoundedPeriod w p) :
    HasBoundedPeriod w (minimalPeriod w) :=
  Nat.sInf_mem (show {p : ℕ | HasBoundedPeriod w p}.Nonempty from h)

/-- Every nonempty word has strictly positive `minimalPeriod`. -/
lemma minimalPeriod_pos {w : List α} (hw : w ≠ []) : 0 < minimalPeriod w :=
  (hasBoundedPeriod_minimalPeriod
    ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩).pos

/-- Every bounded period `p` of `w` satisfies `minimalPeriod w ≤ p`. -/
lemma minimalPeriod_le {w : List α} {p : ℕ} (hp : HasBoundedPeriod w p) : minimalPeriod w ≤ p :=
  Nat.sInf_le hp

/-- `minimalPeriod w` is at most `w.length`. -/
lemma minimalPeriod_le_length (w : List α) : minimalPeriod w ≤ w.length := by
  by_cases hw : w = []
  · subst hw; simp
  · exact (hasBoundedPeriod_minimalPeriod
      ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩).le_length

/-- Divisibility of bounded periods by `minimalPeriod w` under the Fine–Wilf threshold. -/
theorem minimalPeriod_dvd {w : List α} {q : ℕ} (hq : HasBoundedPeriod w q)
    (hlen : minimalPeriod w + q - Nat.gcd (minimalPeriod w) q ≤ w.length) :
    minimalPeriod w ∣ q := by
  have hg₀ := hasBoundedPeriod_minimalPeriod ⟨q, hq⟩
  have hgcd := hg₀.gcd hq hlen
  have h1 : minimalPeriod w ≤ Nat.gcd (minimalPeriod w) q := minimalPeriod_le hgcd
  have h2 : Nat.gcd (minimalPeriod w) q ≤ minimalPeriod w := Nat.gcd_le_left q hg₀.pos
  rw [le_antisymm h1 h2]
  exact Nat.gcd_dvd_right _ q

end MinimalPeriod

section PalindromeWindowBounds

variable {α : Type*}

private lemma drop_take_add {l : List α} {a b : ℕ} :
    (l.take (a + b)).drop a = (l.drop a).take b := by
  rw [drop_take, Nat.add_sub_cancel_left]

private lemma exists_ordered_three_offsets {w : List α} {n : ℕ}
    {u₁ u₂ u₃ : List α}
    (hu₁ : u₁.length = n ∧ u₁ <:+: w ∧ u₁.Palindrome)
    (hu₂ : u₂.length = n ∧ u₂ <:+: w ∧ u₂.Palindrome)
    (hu₃ : u₃.length = n ∧ u₃ <:+: w ∧ u₃.Palindrome)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    ∃ d₁ d₂ d₃ : ℕ, d₁ < d₂ ∧ d₂ < d₃ ∧ d₃ + n ≤ w.length ∧
      ((w.drop d₁).take n).Palindrome ∧ ((w.drop d₂).take n).Palindrome ∧
      ((w.drop d₃).take n).Palindrome ∧
      (w.drop d₁).take n ≠ (w.drop d₂).take n ∧
      (w.drop d₁).take n ≠ (w.drop d₃).take n ∧
      (w.drop d₂).take n ≠ (w.drop d₃).take n := by
  have h_off : ∀ {u : List α}, u.length = n → u <:+: w →
      ∃ d : ℕ, d + n ≤ w.length ∧ (w.drop d).take n = u := by
    intro u hlen ⟨s, t, hst⟩
    refine ⟨s.length, ?_, ?_⟩
    · have := congrArg length hst; simp only [length_append, hlen] at this; omega
    · rw [← hst, append_assoc, drop_left, take_left' hlen]
  obtain ⟨e₁, he₁, hwu₁⟩ := h_off hu₁.1 hu₁.2.1
  obtain ⟨e₂, he₂, hwu₂⟩ := h_off hu₂.1 hu₂.2.1
  obtain ⟨e₃, he₃, hwu₃⟩ := h_off hu₃.1 hu₃.2.1
  have hne₁₂ : e₁ ≠ e₂ := fun h ↦ h12 (hwu₁.symm.trans (h ▸ hwu₂))
  have hne₁₃ : e₁ ≠ e₃ := fun h ↦ h13 (hwu₁.symm.trans (h ▸ hwu₃))
  have hne₂₃ : e₂ ≠ e₃ := fun h ↦ h23 (hwu₂.symm.trans (h ▸ hwu₃))
  have hp₁ : ((w.drop e₁).take n).Palindrome := hwu₁ ▸ hu₁.2.2
  have hp₂ : ((w.drop e₂).take n).Palindrome := hwu₂ ▸ hu₂.2.2
  have hp₃ : ((w.drop e₃).take n).Palindrome := hwu₃ ▸ hu₃.2.2
  have hne_w₁₂ : (w.drop e₁).take n ≠ (w.drop e₂).take n := by rw [hwu₁, hwu₂]; exact h12
  have hne_w₁₃ : (w.drop e₁).take n ≠ (w.drop e₃).take n := by rw [hwu₁, hwu₃]; exact h13
  have hne_w₂₃ : (w.drop e₂).take n ≠ (w.drop e₃).take n := by rw [hwu₂, hwu₃]; exact h23
  rcases lt_or_gt_of_ne hne₁₂ with h12' | h21'
  · rcases lt_or_gt_of_ne hne₂₃ with h23' | h32'
    · exact ⟨e₁, e₂, e₃, h12', h23', he₃, hp₁, hp₂, hp₃, hne_w₁₂, hne_w₁₃, hne_w₂₃⟩
    · rcases lt_or_gt_of_ne hne₁₃ with h13' | h31'
      · exact ⟨e₁, e₃, e₂, h13', h32', he₂, hp₁, hp₃, hp₂, hne_w₁₃, hne_w₁₂, hne_w₂₃.symm⟩
      · exact ⟨e₃, e₁, e₂, h31', h12', he₂, hp₃, hp₁, hp₂, hne_w₁₃.symm, hne_w₂₃.symm, hne_w₁₂⟩
  · rcases lt_or_gt_of_ne hne₁₃ with h13' | h31'
    · exact ⟨e₂, e₁, e₃, h21', h13', he₃, hp₂, hp₁, hp₃, hne_w₁₂.symm, hne_w₂₃, hne_w₁₃⟩
    · rcases lt_or_gt_of_ne hne₂₃ with h23' | h32'
      · exact ⟨e₂, e₃, e₁, h23', h31', he₁, hp₂, hp₃, hp₁, hne_w₂₃, hne_w₁₂.symm, hne_w₁₃.symm⟩
      · exact ⟨e₃, e₂, e₁, h32', h21', he₁, hp₃, hp₂, hp₁, hne_w₂₃.symm, hne_w₁₃.symm, hne_w₁₂.symm⟩

private lemma extend_gcd_period_to_span {z : List α} {a₂ a₃ n p₁ p₂ : ℕ}
    (hlen : z.length = a₃ + n) (ha₂₃ : a₂ < a₃)
    (hp₁_def : p₁ = 2 * a₂) (hp₂_def : p₂ = 2 * (a₃ - a₂))
    (hp₁g_lt : p₁ + Nat.gcd p₁ p₂ < n) (hp₂g_lt : p₂ + Nat.gcd p₁ p₂ < n)
    (hy₁₂ : HasBoundedPeriod (z.take (a₂ + n)) p₁) (hy₂₃ : HasBoundedPeriod (z.drop a₂) p₂)
    (hz₀ : HasBoundedPeriod ((z.drop a₂).take n) (Nat.gcd p₁ p₂)) :
    HasBoundedPeriod z (Nat.gcd p₁ p₂) := by
  set g := Nat.gcd p₁ p₂
  have hlen_y₁₂ : (z.take (a₂ + n)).length = a₂ + n := by simp only [length_take, hlen]; omega
  have hlen_y₂₃ : (z.drop a₂).length = (a₃ - a₂) + n := by simp only [length_drop, hlen]; omega
  have hlen_z₀ : ((z.drop a₂).take n).length = n := by simp only [length_take, hlen_y₂₃]; omega
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hz₀.pos, by omega, fun i hi ↦ ?_⟩
  by_cases hi_left : i < a₂
  · have h1 : z[i] = z[i + p₁] := by
      have hstep := hy₁₂.getElem_eq_add (i := i) (by omega)
      simpa only [getElem_take] using hstep
    have h2 : z[i + g] = z[i + g + p₁] := by
      have hstep := hy₁₂.getElem_eq_add (i := i + g) (by omega)
      simpa only [getElem_take] using hstep
    have h3 : z[i + p₁] = z[i + g + p₁] := by
      have hstep := hz₀.getElem_eq_add (i := i + p₁ - a₂) (by omega)
      simp only [getElem_take, getElem_drop,
        show a₂ + (i + p₁ - a₂) = i + p₁ by omega,
        show a₂ + (i + p₁ - a₂ + g) = i + g + p₁ by omega] at hstep
      exact hstep
    exact h1.trans (h3.trans h2.symm)
  · by_cases hi_mid : i + g < a₂ + n
    · have hstep := hz₀.getElem_eq_add (i := i - a₂) (by omega)
      simp only [getElem_take, getElem_drop,
        show a₂ + (i - a₂) = i by omega, show a₂ + (i - a₂ + g) = i + g by omega] at hstep
      exact hstep
    · set j := i - a₂
      have h1 : (z.drop a₂)[j - p₂]'(by omega) = (z.drop a₂)[j]'(by omega) := by
        have hstep := hy₂₃.getElem_eq_add (i := j - p₂) (by omega)
        simpa only [show j - p₂ + p₂ = j by omega] using hstep
      have h2 : (z.drop a₂)[j - p₂ + g]'(by omega) = (z.drop a₂)[j + g]'(by omega) := by
        have hstep := hy₂₃.getElem_eq_add (i := j - p₂ + g) (by omega)
        simpa only [show j - p₂ + g + p₂ = j + g by omega] using hstep
      have h3 : (z.drop a₂)[j - p₂]'(by omega) = (z.drop a₂)[j - p₂ + g]'(by omega) := by
        have hstep := hz₀.getElem_eq_add (i := j - p₂) (by omega)
        simpa only [getElem_take] using hstep
      have heq₁ : z[i] = (z.drop a₂)[j]'(by omega) := by rw [getElem_drop]; congr 1; omega
      have heq₂ : z[i + g] = (z.drop a₂)[j + g]'(by omega) := by rw [getElem_drop]; congr 1; omega
      exact heq₁.trans (h1.symm.trans (h3.trans (h2.trans heq₂.symm)))

private def periodicExt (z : List α) {g₀ : ℕ} (hz : HasBoundedPeriod z g₀) (t : ℤ) : α :=
  z[Int.toNat (t % (g₀ : ℤ))]'(
    (Int.toNat_lt (Int.emod_nonneg t (Int.natCast_ne_zero.mpr hz.pos.ne'))).mpr
      (Int.emod_lt_of_pos t (Int.natCast_pos.mpr hz.pos)) |>.trans_le hz.le_length)

private lemma periodicExt_mod {z : List α} {g₀ : ℕ} (hz : HasBoundedPeriod z g₀) {s₁ s₂ : ℤ}
    (hs : s₁ % (g₀ : ℤ) = s₂ % (g₀ : ℤ)) :
    periodicExt z hz s₁ = periodicExt z hz s₂ := by
  simp only [periodicExt, hs]

private lemma periodicExt_nat {z : List α} {g₀ : ℕ} (hz : HasBoundedPeriod z g₀) {m : ℕ}
    (hm : m < z.length) : periodicExt z hz (m : ℤ) = z[m]'hm := by
  have hto : Int.toNat ((m : ℤ) % (g₀ : ℤ)) = m % g₀ := by
    have hcast : (m : ℤ) % (g₀ : ℤ) = ((m % g₀ : ℕ) : ℤ) := by norm_cast
    rw [hcast, Int.toNat_natCast]
  have hmod_eq := hz.getElem_eq_mod m hm
  simp only [periodicExt]
  convert hmod_eq.symm using 2

private lemma int_periodic_reflection_of_palindrome {z : List α} {g₀ n b : ℕ}
    (hz : HasBoundedPeriod z g₀) (hgn : g₀ ≤ n) (hbn : b + n ≤ z.length)
    (hpal : ((z.drop b).take n).Palindrome) (t : ℤ) :
    periodicExt z hz (2 * (b : ℤ) + (n : ℤ) - 1 - t) = periodicExt z hz t := by
  have hg₀_pos : (0 : ℤ) < (g₀ : ℤ) := Int.natCast_pos.mpr hz.pos
  have hg₀_ne : (g₀ : ℤ) ≠ 0 := hg₀_pos.ne'
  set r : ℕ := Int.toNat ((t - (b : ℤ)) % (g₀ : ℤ))
  have hr_lt : r < g₀ :=
    (Int.toNat_lt (Int.emod_nonneg _ hg₀_ne)).mpr (Int.emod_lt_of_pos _ hg₀_pos)
  have hr_cast : (r : ℤ) = (t - (b : ℤ)) % (g₀ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hg₀_ne)
  have hr_n : r < n := hr_lt.trans_le hgn
  have hbr_lt : b + r < z.length := by omega
  have hbr_mir_lt : b + (n - 1 - r) < z.length := by omega
  have ht_mod : t % (g₀ : ℤ) = ((b + r : ℕ) : ℤ) % (g₀ : ℤ) := by
    have hcast : ((b + r : ℕ) : ℤ) = (b : ℤ) + (r : ℤ) := by omega
    rw [hcast, hr_cast, Int.add_emod_emod, show (b : ℤ) + (t - (b : ℤ)) = t by omega]
  have hmir_mod : (2 * (b : ℤ) + (n : ℤ) - 1 - t) % (g₀ : ℤ) =
      ((b + (n - 1 - r) : ℕ) : ℤ) % (g₀ : ℤ) := by
    have h1 : (2 * (b : ℤ) + (n : ℤ) - 1 - t) % (g₀ : ℤ) =
        ((2 * (b : ℤ) + (n : ℤ) - 1) % (g₀ : ℤ) - t % (g₀ : ℤ)) % (g₀ : ℤ) := Int.sub_emod _ _ _
    have h2 : ((2 * (b : ℤ) + (n : ℤ) - 1 - ((b + r : ℕ) : ℤ)) % (g₀ : ℤ)) =
        ((2 * (b : ℤ) + (n : ℤ) - 1) % (g₀ : ℤ) - ((b + r : ℕ) : ℤ) % (g₀ : ℤ)) % (g₀ : ℤ) :=
      Int.sub_emod _ _ _
    have h3 : 2 * (b : ℤ) + (n : ℤ) - 1 - ((b + r : ℕ) : ℤ) = ((b + (n - 1 - r) : ℕ) : ℤ) := by
      omega
    rw [h1, ht_mod, ← h2, h3]
  have hpal_eq : z[b + r] = z[b + (n - 1 - r)] := by
    have hdrop_len : ((z.drop b).take n).length = n := by
      simp only [length_take, length_drop]; omega
    have heq := hpal.getElem_eq_sub (i := r) (by omega)
    simp only [hdrop_len, getElem_take, getElem_drop] at heq
    exact heq
  rw [periodicExt_mod hz hmir_mod, periodicExt_mod hz ht_mod,
    periodicExt_nat hz hbr_mir_lt, periodicExt_nat hz hbr_lt, hpal_eq]

private lemma minimalPeriod_dvd_two_mul_of_palindrome {z : List α} {g₀ n a : ℕ}
    (hz : HasBoundedPeriod z g₀)
    (hmin : ∀ q : ℕ, HasBoundedPeriod z q → g₀ + q - Nat.gcd g₀ q ≤ z.length → g₀ ∣ q)
    (hgn : g₀ ≤ n) (ha_pos : 0 < a) (h2ag : 2 * a + g₀ ≤ z.length) (han : a + n ≤ z.length)
    (hpal0 : (z.take n).Palindrome) (hpala : ((z.drop a).take n).Palindrome) : g₀ ∣ 2 * a := by
  have href0 := int_periodic_reflection_of_palindrome (b := 0) hz hgn (by omega)
    (by simpa only [drop_zero] using hpal0)
  have hrefa := int_periodic_reflection_of_palindrome (b := a) hz hgn han hpala
  have hper_2a : HasBoundedPeriod z (2 * a) := by
    refine hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by omega, fun i hi ↦ ?_⟩
    have hsym := hrefa ((n : ℤ) - 1 - (i : ℤ))
    have hsym0 := href0 (i : ℤ)
    rw [show 2 * (a : ℤ) + (n : ℤ) - 1 - ((n : ℤ) - 1 - (i : ℤ)) = ((i + 2 * a : ℕ) : ℤ) by omega]
      at hsym
    rw [show 2 * ((0 : ℕ) : ℤ) + (n : ℤ) - 1 - (i : ℤ) = (n : ℤ) - 1 - (i : ℤ) by omega] at hsym0
    exact (periodicExt_nat hz (by omega : i < z.length)).symm.trans
      (hsym0.symm.trans (hsym.symm.trans (periodicExt_nat hz hi)))
  exact hmin (2 * a) hper_2a (by omega)

private lemma take_drop_eq_of_mod_eq {z : List α} {g₀ : ℕ} (hg₀ : HasBoundedPeriod z g₀)
    (n b c : ℕ) (hb : b + n ≤ z.length) (hc : c + n ≤ z.length)
    (hmod : b % g₀ = c % g₀) : (z.drop b).take n = (z.drop c).take n := by
  have hlb : ((z.drop b).take n).length = n := by simp only [length_take, length_drop]; omega
  have hlc : ((z.drop c).take n).length = n := by simp only [length_take, length_drop]; omega
  refine ext_getElem (hlb.trans hlc.symm) fun m hm₁ hm₂ ↦ ?_
  rw [getElem_take, getElem_drop, getElem_take, getElem_drop]
  exact hg₀.getElem_eq_of_mod_eq (by omega) (by omega) (by rw [Nat.add_mod, hmod, ← Nat.add_mod])

private lemma mod_eq_zero_or_two_mul_mod_eq {g₀ a : ℕ} (hg₀ : 0 < g₀) (hdvd : g₀ ∣ 2 * a) :
    a % g₀ = 0 ∨ 2 * (a % g₀) = g₀ := by
  have hdvd_mod : g₀ ∣ 2 * (a % g₀) := by
    have hdm : g₀ * (a / g₀) + a % g₀ = a := Nat.div_add_mod a g₀
    have hmul_eq : 2 * a = 2 * (a / g₀) * g₀ + 2 * (a % g₀) := by
      calc 2 * a = 2 * (g₀ * (a / g₀) + a % g₀) := by rw [hdm]
        _ = 2 * (a / g₀) * g₀ + 2 * (a % g₀) := by
              rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm g₀]
    rw [show 2 * (a % g₀) = 2 * a - 2 * (a / g₀) * g₀ by omega]
    exact Nat.dvd_sub hdvd (dvd_mul_left g₀ _)
  rcases hdvd_mod with ⟨m, hm⟩
  have hlt_2g : 2 * (a % g₀) < 2 * g₀ := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt a hg₀) (by omega)
  have hm_lt : m < 2 := by
    by_contra hm_ge
    have hle_2g : 2 * g₀ ≤ g₀ * m := by
      simpa only [Nat.mul_comm g₀ 2] using Nat.mul_le_mul_left g₀ (Nat.le_of_not_lt hm_ge)
    omega
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · left; rw [Nat.mul_zero] at hm; omega
  · right; rw [Nat.mul_one] at hm; exact hm

/-- **Short-window palindrome bound**: in any finite word `w : List α`, if `4 * (w.length - n) ≤ n`,
then `w` contains at most two distinct palindromic factors of length `n`. -/
theorem ncard_palindromic_factors_le_two (w : List α) (n : ℕ)
    (hk : 4 * (w.length - n) ≤ n) :
    {u : List α | u.length = n ∧ u <:+: w ∧ u.Palindrome}.ncard ≤ 2 := by
  let S : Set (List α) := {u : List α | u.length = n ∧ u <:+: w ∧ u.Palindrome}
  change S.ncard ≤ 2
  by_cases hlt : w.length < n
  · have hemp : S = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ by
      rcases hu with ⟨hlen, hinfix, _⟩; have := hinfix.length_le; omega
    simp only [hemp, Set.ncard_empty, Nat.zero_le]
  by_cases heq : w.length = n
  · have hsub : S ⊆ {w} := fun u hu ↦ by
      rcases hu with ⟨hlen, hinfix, _⟩
      exact Set.mem_singleton_iff.mpr (hinfix.eq_of_length (hlen.trans heq.symm))
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton w)).trans (by simp)
  have hnw : n < w.length := by omega
  set k := w.length - n
  have hk_pos : 1 ≤ k := Nat.sub_pos_of_lt hnw
  by_contra hgt
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := (Set.two_lt_ncard hfin).mp (by omega)
  obtain ⟨d₁, d₂, d₃, hd₁₂, hd₂₃, hd₃n, hp₁, hp₂, hp₃, hne₁₂, hne₁₃, hne₂₃⟩ :=
    exists_ordered_three_offsets hu₁ hu₂ hu₃ h12 h13 h23
  have hd₃k : d₃ ≤ k := by omega
  set a₂ := d₂ - d₁
  set a₃ := d₃ - d₁
  set z := (w.drop d₁).take (a₃ + n)
  have hz_len : z.length = a₃ + n := by simp only [z, length_take, length_drop]; omega
  have htake_z₁ : z.take n = (w.drop d₁).take n := by
    simp only [z, take_take, Nat.min_eq_left (by omega : n ≤ a₃ + n)]
  have hdrop_z₂ : (z.drop a₂).take n = (w.drop d₂).take n := by
    simp only [z, drop_take, drop_drop, take_take]; congr 2 <;> omega
  have hdrop_z₃ : (z.drop a₃).take n = (w.drop d₃).take n := by
    simp only [z, drop_take, drop_drop, take_take]; congr 2 <;> omega
  have hy₁₂_pal : HasBoundedPeriod (z.take (a₂ + n)) (2 * a₂) :=
    hasBoundedPeriod_two_mul_of_palindrome_take_drop (n := n) (by omega) (by omega)
      (by simp only [length_take, hz_len]; omega)
      (by rw [take_take, Nat.min_eq_left (by omega : n ≤ a₂ + n), htake_z₁]; exact hp₁)
      (by rw [drop_take_add, hdrop_z₂]; exact hp₂)
  have hy₂₃_pal : HasBoundedPeriod (z.drop a₂) (2 * (a₃ - a₂)) := by
    have hlen_rem : (z.drop a₃).length = n := by simp only [length_drop, hz_len]; omega
    exact hasBoundedPeriod_two_mul_of_palindrome_take_drop (n := n) (by omega) (by omega)
      (by simp only [length_drop, hz_len]; omega) (hdrop_z₂ ▸ hp₂)
      (by rw [drop_drop, show a₂ + (a₃ - a₂) = a₃ by omega,
        show z.drop a₃ = (z.drop a₃).take n by rw [← hlen_rem, take_length], hdrop_z₃]; exact hp₃)
  have hz₀_per : HasBoundedPeriod ((z.drop a₂).take n) (Nat.gcd (2 * a₂) (2 * (a₃ - a₂))) := by
    have hz₀_len : ((z.drop a₂).take n).length = n := by
      simp only [length_take, length_drop, hz_len]; omega
    have hper1 : HasBoundedPeriod ((z.drop a₂).take n) (2 * a₂) := by
      have hdrop_eq : (z.take (a₂ + n)).drop a₂ = (z.drop a₂).take n := drop_take_add
      rw [← hdrop_eq]; exact hy₁₂_pal.drop (by rw [hdrop_eq, hz₀_len]; omega)
    exact hper1.gcd (hy₂₃_pal.take (by omega)) (by rw [hz₀_len]; omega)
  set g := Nat.gcd (2 * a₂) (2 * (a₃ - a₂))
  have hg_le : g ≤ k := by
    have := Nat.gcd_le_left (2 * (a₃ - a₂)) (by omega : 0 < 2 * a₂)
    have := Nat.gcd_le_right (2 * a₂) (by omega : 0 < 2 * (a₃ - a₂))
    omega
  have hz_g : HasBoundedPeriod z g := extend_gcd_period_to_span hz_len (by omega) rfl rfl
    (by omega) (by omega) hy₁₂_pal hy₂₃_pal hz₀_per
  obtain ⟨g₀, hg₀, hg₀_le, hg₀_dvd⟩ := exists_minimalPeriod_of_hasBoundedPeriod ⟨g, hz_g⟩
  have hg₀_le_k : g₀ ≤ k := (hg₀_le g hz_g).trans hg_le
  have hdvd₂ : g₀ ∣ 2 * a₂ := minimalPeriod_dvd_two_mul_of_palindrome hg₀ hg₀_dvd (by omega)
    (by omega) (by omega) (by omega) (htake_z₁ ▸ hp₁) (hdrop_z₂ ▸ hp₂)
  have hdvd₃ : g₀ ∣ 2 * a₃ := minimalPeriod_dvd_two_mul_of_palindrome hg₀ hg₀_dvd (by omega)
    (by omega) (by omega) (by omega) (htake_z₁ ▸ hp₁) (hdrop_z₃ ▸ hp₃)
  by_cases h2 : a₂ % g₀ = 0
  · have heq12 := take_drop_eq_of_mod_eq hg₀ n 0 a₂ (by omega) (by omega)
      (by rw [Nat.zero_mod, h2])
    simp only [drop_zero, htake_z₁, hdrop_z₂] at heq12; exact hne₁₂ heq12
  · by_cases h3 : a₃ % g₀ = 0
    · have heq13 := take_drop_eq_of_mod_eq hg₀ n 0 a₃ (by omega) (by omega)
        (by rw [Nat.zero_mod, h3])
      simp only [drop_zero, htake_z₁, hdrop_z₃] at heq13; exact hne₁₃ heq13
    · have h2' := (mod_eq_zero_or_two_mul_mod_eq hg₀.pos hdvd₂).resolve_left h2
      have h3' := (mod_eq_zero_or_two_mul_mod_eq hg₀.pos hdvd₃).resolve_left h3
      have heq23 := take_drop_eq_of_mod_eq hg₀ n a₂ a₃ (by omega) (by omega) (by omega)
      rw [hdrop_z₂, hdrop_z₃] at heq23; exact hne₂₃ heq23

/-- Sharpness witness for `ncard_palindromic_factors_le_two`: the word
`[0, 1, 1, 0, 0, 1, 1, 0, 0, 1]` of length `10` over `Fin 2` satisfies `4 * (10 - 8) = 8 ≤ 8` and
contains two distinct palindromic factors of length `8`. -/
lemma ncard_palindromic_factors_sharpness :
    {u : List (Fin 2) |
      u.length = 8 ∧ u <:+: [0, 1, 1, 0, 0, 1, 1, 0, 0, 1] ∧ u.Palindrome}.ncard = 2 := by
  let w : List (Fin 2) := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1]
  let u₁ : List (Fin 2) := [0, 1, 1, 0, 0, 1, 1, 0]
  let u₂ : List (Fin 2) := [1, 0, 0, 1, 1, 0, 0, 1]
  let S : Set (List (Fin 2)) := {u : List (Fin 2) | u.length = 8 ∧ u <:+: w ∧ u.Palindrome}
  change S.ncard = 2
  have hle : S.ncard ≤ 2 := ncard_palindromic_factors_le_two w 8 (by decide)
  have hsub : {u₁, u₂} ⊆ S := by
    rintro u (rfl | rfl)
    · exact ⟨by decide, ⟨[], [0, 1], rfl⟩, by decide⟩
    · exact ⟨by decide, ⟨[0, 1], [], rfl⟩, by decide⟩
  have hfin : S.Finite := (Set.finite_range
    (fun i : Fin (w.length + 1) ↦ (w.drop i.val).take 8)).subset fun u ⟨hlen, ⟨s, t, hst⟩, _⟩ ↦
      ⟨⟨s.length, by have := congrArg length hst; simp only [length_append] at this; omega⟩,
        by dsimp only; rw [← hst, append_assoc, drop_left, take_left' hlen]⟩
  have hge : 2 ≤ S.ncard :=
    (Set.ncard_pair (by decide : u₁ ≠ u₂)).symm.le.trans (Set.ncard_le_ncard hsub hfin)
  omega

/-- Window-bound sharpness witness: without `4 * (w.length - n) ≤ n` (here
`4 * (6 - 3) = 12 > 3`), the word `[0, 1, 0, 2, 0, 2]` over `Fin 3` contains three distinct
palindromes of length `3`. -/
lemma ncard_palindromic_factors_window_bound_sharpness :
    {u : List (Fin 3) | u.length = 3 ∧ u <:+: [0, 1, 0, 2, 0, 2] ∧ u.Palindrome}.ncard = 3 := by
  let w : List (Fin 3) := [0, 1, 0, 2, 0, 2]
  let u₁ : List (Fin 3) := [0, 1, 0]
  let u₂ : List (Fin 3) := [0, 2, 0]
  let u₃ : List (Fin 3) := [2, 0, 2]
  have hS_eq : {u : List (Fin 3) | u.length = 3 ∧ u <:+: w ∧ u.Palindrome} = {u₁, u₂, u₃} := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨hlen, ⟨s, t, hst⟩, hpal⟩
      have hs_len : s.length ≤ 3 := by
        have := congrArg length hst
        simp only [length_append, hlen, w, length_cons, length_nil] at this; omega
      have hu_eq : u = (w.drop s.length).take 3 := by
        rw [← hst, append_assoc, drop_left, take_left' hlen]
      rcases (show s.length = 0 ∨ s.length = 1 ∨ s.length = 2 ∨ s.length = 3 by omega) with
        h | h | h | h
      · rw [hu_eq, h]; simp [w, u₁]
      · exfalso; rw [hu_eq, h] at hpal; revert hpal; decide
      · rw [hu_eq, h]; simp [w, u₂]
      · rw [hu_eq, h]; simp [w, u₃]
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, ⟨[], [2, 0, 2], rfl⟩, by decide⟩
      · exact ⟨by decide, ⟨[0, 1], [2], rfl⟩, by decide⟩
      · exact ⟨by decide, ⟨[0, 1, 0], [], rfl⟩, by decide⟩
  rw [hS_eq, Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]

end PalindromeWindowBounds

end List
