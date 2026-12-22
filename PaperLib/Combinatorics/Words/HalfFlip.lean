module

public import PaperLib.Combinatorics.Words.Bifix

import Mathlib.Data.Fintype.Card

/-!
# Half-Flips, $k$-Half-Flip Avoidance, and Uniform Block Morphisms

A finite or right-infinite word contains a **half-flip of period $p \ge 1$** if there exist words
$u, v$ of equal length $|u| = |v| = p$ such that both $u v$ and $v u$ occur as contiguous factors
(squares correspond to the diagonal case $u = v$). For a threshold $k \in \mathbb{N}$, a
**$k$-half-flip** is a half-flip whose period $p = |u| = |v| \ge 1$ satisfies $p \ge k$; a word
**avoids $k$-half-flips** if it contains no $k$-half-flip, and $k$-half-flips are
**$q$-avoidable** if there exists a right-infinite word $w : \mathbb{N} \to \mathrm{Fin}\,q$
avoiding $k$-half-flips.

This module also provides hetero-alphabet $q$-uniform block morphisms `f : α → Fin q → β`, sending
each finite word `w : List α` to `List.expandUniform f w : List β` of length `q * w.length` and
each right-infinite word `w : ℕ → α` to `InfiniteWord.applyUniform f w : ℕ → β` defined by
`n ↦ f (w (n / q)) ⟨n % q, …⟩`, together with slice, factor-containment, and block-splitting APIs
used when transferring factor avoidance across uniform morphisms.

## Main declarations

- `List.HasHalfFlipOfPeriod`, `List.ContainsHalfFlip`, `List.AvoidsHalfFlips`:
  period-$p$ half-flips, $k$-half-flips, and $k$-half-flip avoidance on finite words `List α`, with
  factor monotonicity, reversal invariance, and square-implies-half-flip lemmas.
- `InfiniteWord.HasHalfFlipOfPeriod`, `InfiniteWord.ContainsHalfFlip`,
  `InfiniteWord.AvoidsHalfFlips`, `InfiniteWord.IsHalfFlipAvoidable`:
  right-infinite counterparts on `w : ℕ → α`, equivalence with finite-prefix avoidance, alphabet
  transfer across injective maps and `Fintype` equivalences, monotonicity in $k$ and $q$, and
  minimal-period existence.
- `List.expandUniform`, `InfiniteWord.applyUniform`:
  hetero-alphabet $q$-uniform block expansion on finite and right-infinite words, index and slice
  identities, and factor-window enclosure (`InfiniteWord.exists_factor_infix_expandUniform`).
- `InfiniteWord.not_isHalfFlipAvoidable_zero_right`,
  `InfiniteWord.not_isHalfFlipAvoidable_one_one`,
  `InfiniteWord.not_isHalfFlipAvoidable_one_two`:
  base-case unavoidability witnesses over empty, $1$-letter, and $2$-letter alphabets.

## References

* Pascal Ochem, *Half-flips are 5-avoidable*, arXiv:2605.18811 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace List

section FiniteHalfFlips

variable {α : Type*} {β : Type*}

/-- A finite word `w : List α` contains a **half-flip of period `p`** if `1 ≤ p` and there exist
words `u v : List α` of length `p` such that both `u ++ v` and `v ++ u` are infixes of `w`. -/
def HasHalfFlipOfPeriod (p : ℕ) (w : List α) : Prop :=
  1 ≤ p ∧ ∃ u v : List α, u.length = p ∧ v.length = p ∧ (u ++ v) <:+: w ∧ (v ++ u) <:+: w

lemma hasHalfFlipOfPeriod_def (p : ℕ) (w : List α) :
    HasHalfFlipOfPeriod p w =
      (1 ≤ p ∧ ∃ u v : List α, u.length = p ∧ v.length = p ∧ (u ++ v) <:+: w ∧ (v ++ u) <:+: w) :=
  by rfl

lemma hasHalfFlipOfPeriod_iff {p : ℕ} {w : List α} :
    HasHalfFlipOfPeriod p w ↔
      1 ≤ p ∧ ∃ u v : List α, u.length = p ∧ v.length = p ∧ (u ++ v) <:+: w ∧ (v ++ u) <:+: w :=
  Iff.rfl

/-- A finite word `w : List α` contains a **`k`-half-flip** if there exist nonempty words
`u v : List α` of equal length `u.length = v.length ≥ k` such that both `u ++ v` and `v ++ u`
occur as infixes of `w`. -/
def ContainsHalfFlip (k : ℕ) (w : List α) : Prop :=
  ∃ u v : List α, u ≠ [] ∧ u.length = v.length ∧ k ≤ u.length ∧ (u ++ v) <:+: w ∧ (v ++ u) <:+: w

lemma containsHalfFlip_def (k : ℕ) (w : List α) :
    ContainsHalfFlip k w =
      (∃ u v : List α, u ≠ [] ∧ u.length = v.length ∧ k ≤ u.length ∧
        (u ++ v) <:+: w ∧ (v ++ u) <:+: w) :=
  by rfl

lemma containsHalfFlip_iff {k : ℕ} {w : List α} :
    ContainsHalfFlip k w ↔
      ∃ u v : List α, u ≠ [] ∧ u.length = v.length ∧ k ≤ u.length ∧
        (u ++ v) <:+: w ∧ (v ++ u) <:+: w :=
  Iff.rfl

/-- A finite word `w : List α` **avoids `k`-half-flips** if it contains no `k`-half-flip. -/
def AvoidsHalfFlips (k : ℕ) (w : List α) : Prop :=
  ¬ ContainsHalfFlip k w

lemma avoidsHalfFlips_def (k : ℕ) (w : List α) :
    AvoidsHalfFlips k w = ¬ ContainsHalfFlip k w :=
  by rfl

@[simp, grind =] lemma avoidsHalfFlips_iff {k : ℕ} {w : List α} :
    AvoidsHalfFlips k w ↔ ¬ ContainsHalfFlip k w :=
  Iff.rfl

/-- Every half-flip period is strictly positive. -/
lemma HasHalfFlipOfPeriod.pos {p : ℕ} {w : List α} (h : HasHalfFlipOfPeriod p w) : 0 < p :=
  h.1

/-- If `w` contains a half-flip of period `p`, then `2 * p ≤ w.length`. -/
lemma HasHalfFlipOfPeriod.two_mul_le_length {p : ℕ} {w : List α} (h : HasHalfFlipOfPeriod p w) :
    2 * p ≤ w.length := by
  rcases h with ⟨_, u, v, hu, hv, huv, _⟩
  have hlen := huv.length_le
  rw [length_append, hu, hv] at hlen
  omega

/-- A half-flip of period `p ≥ k` witnesses `ContainsHalfFlip k w`. -/
lemma HasHalfFlipOfPeriod.containsHalfFlip {k p : ℕ} {w : List α}
    (h : HasHalfFlipOfPeriod p w) (hkp : k ≤ p) : ContainsHalfFlip k w := by
  rcases h with ⟨hp, u, v, hu, hv, huv, hvu⟩
  refine ⟨u, v, ?_, hu.trans hv.symm, hu.symm ▸ hkp, huv, hvu⟩
  intro hnil
  rw [hnil, length_nil] at hu
  omega

/-- Equivalence between `ContainsHalfFlip k w` and existence of a period `p ≥ k` with
`HasHalfFlipOfPeriod p w`. -/
lemma containsHalfFlip_iff_exists_period {k : ℕ} {w : List α} :
    ContainsHalfFlip k w ↔ ∃ p : ℕ, k ≤ p ∧ HasHalfFlipOfPeriod p w := by
  constructor
  · rintro ⟨u, v, hu, huv_len, hk, huv, hvu⟩
    exact ⟨u.length, hk, Nat.one_le_iff_ne_zero.mpr (length_pos_iff.mpr hu).ne',
      u, v, rfl, huv_len.symm, huv, hvu⟩
  · rintro ⟨p, hkp, hp⟩
    exact hp.containsHalfFlip hkp

/-- Half-flips of period `p` persist in superwords. -/
lemma HasHalfFlipOfPeriod.of_infix {p : ℕ} {v w : List α}
    (hvw : v <:+: w) (hv : HasHalfFlipOfPeriod p v) : HasHalfFlipOfPeriod p w := by
  rcases hv with ⟨hp, x, y, hx, hy, hxy, hyx⟩
  exact ⟨hp, x, y, hx, hy, hxy.trans hvw, hyx.trans hvw⟩

/-- `ContainsHalfFlip k` persists from infixes to superwords. -/
lemma ContainsHalfFlip.of_infix {k : ℕ} {v w : List α}
    (hvw : v <:+: w) (hv : ContainsHalfFlip k v) : ContainsHalfFlip k w := by
  rw [containsHalfFlip_iff_exists_period] at hv ⊢
  rcases hv with ⟨p, hkp, hp⟩
  exact ⟨p, hkp, hp.of_infix hvw⟩

/-- `AvoidsHalfFlips k` passes to all infixes. -/
lemma AvoidsHalfFlips.of_infix {k : ℕ} {v w : List α}
    (hvw : v <:+: w) (hw : AvoidsHalfFlips k w) : AvoidsHalfFlips k v :=
  fun hv ↦ hw (hv.of_infix hvw)

/-- Decreasing the period threshold `k` preserves `ContainsHalfFlip`. -/
lemma ContainsHalfFlip.mono_left {k₁ k₂ : ℕ} {w : List α}
    (hk : k₁ ≤ k₂) (h : ContainsHalfFlip k₂ w) : ContainsHalfFlip k₁ w := by
  rw [containsHalfFlip_iff_exists_period] at h ⊢
  rcases h with ⟨p, hkp, hp⟩
  exact ⟨p, hk.trans hkp, hp⟩

/-- Increasing the period threshold `k` preserves `AvoidsHalfFlips`. -/
lemma AvoidsHalfFlips.mono_left {k₁ k₂ : ℕ} {w : List α}
    (hk : k₁ ≤ k₂) (h : AvoidsHalfFlips k₁ w) : AvoidsHalfFlips k₂ w :=
  fun h₂ ↦ h (h₂.mono_left hk)

/-- Since half-flip factors are nonempty, thresholds `0` and `1` coincide on finite words. -/
lemma containsHalfFlip_zero_iff_one {w : List α} :
    ContainsHalfFlip 0 w ↔ ContainsHalfFlip 1 w := by
  simp only [containsHalfFlip_iff_exists_period]
  exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp.1, hp⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, Nat.zero_le p, hp⟩⟩

/-- Thresholds `0` and `1` define identical avoidance predicates on finite words. -/
lemma avoidsHalfFlips_zero_iff_one {w : List α} :
    AvoidsHalfFlips 0 w ↔ AvoidsHalfFlips 1 w := by
  rw [avoidsHalfFlips_iff, avoidsHalfFlips_iff, containsHalfFlip_zero_iff_one]

/-- Applying any letter map preserves half-flips of period `p`. -/
lemma HasHalfFlipOfPeriod.map (f : α → β) {p : ℕ} {w : List α}
    (h : HasHalfFlipOfPeriod p w) : HasHalfFlipOfPeriod p (w.map f) := by
  rcases h with ⟨hp, u, v, hu, hv, ⟨s₁, t₁, h₁⟩, ⟨s₂, t₂, h₂⟩⟩
  refine ⟨hp, u.map f, v.map f, by simp [hu], by simp [hv], ?_, ?_⟩
  · refine ⟨s₁.map f, t₁.map f, ?_⟩
    simpa [List.map_append, List.append_assoc] using congrArg (List.map f) h₁
  · refine ⟨s₂.map f, t₂.map f, ?_⟩
    simpa [List.map_append, List.append_assoc] using congrArg (List.map f) h₂

/-- Reflecting a half-flip across an injective letter map. -/
lemma HasHalfFlipOfPeriod.of_map_injective {f : α → β} (hf : Function.Injective f)
    {p : ℕ} {w : List α} (h : HasHalfFlipOfPeriod p (w.map f)) : HasHalfFlipOfPeriod p w := by
  rcases h with ⟨hp, u', v', hu', hv', ⟨s₁, t₁, h₁⟩, ⟨s₂, t₂, h₂⟩⟩
  have h1_len : s₁.length + (p + p) + t₁.length = w.length := by
    have := congrArg length h₁
    simp only [length_append, length_map, hu', hv'] at this
    omega
  let u := (w.drop s₁.length).take p
  let v := (w.drop (s₁.length + p)).take p
  have hu_map : u.map f = u' := by
    have := congrArg (fun l ↦ (l.drop s₁.length).take p) h₁.symm
    simpa [u, map_take, map_drop, append_assoc, drop_left, take_left' hu'] using this
  have hv_map : v.map f = v' := by
    have := congrArg (fun l ↦ (l.drop (s₁.length + p)).take p) h₁.symm
    have hdrop : (s₁ ++ (u' ++ (v' ++ t₁))).drop (s₁.length + p) = v' ++ t₁ := by
      rw [← hu', ← length_append, ← append_assoc, drop_left]
    simpa [v, map_take, map_drop, append_assoc, hdrop, take_left' hv'] using this
  have huv_inf : u ++ v <:+: w := by
    refine ⟨w.take s₁.length, w.drop (s₁.length + 2 * p), ?_⟩
    have hsplit1 := take_append_drop s₁.length w
    have hsplit2 := take_append_drop p (w.drop s₁.length)
    have hsplit3 := take_append_drop p ((w.drop s₁.length).drop p)
    simp only [u, v, drop_drop] at hsplit2 hsplit3 ⊢
    calc
      w.take s₁.length ++ (u ++ v) ++ w.drop (s₁.length + 2 * p)
        = w.take s₁.length ++ (u ++ (v ++ w.drop (s₁.length + p + p))) := by
            simp [append_assoc, Nat.two_mul, Nat.add_assoc]
      _ = w.take s₁.length ++ w.drop s₁.length := by
            rw [hsplit3, hsplit2]
      _ = w := hsplit1
  have hvu_inf : v ++ u <:+: w := by
    have hvu_sub : ((w.drop s₂.length).take (2 * p)).map f = (v ++ u).map f := by
      have hcongr := congrArg (fun l ↦ (l.drop s₂.length).take (2 * p)) h₂.symm
      have hvu_len : (v' ++ u').length = 2 * p := by rw [length_append, hv', hu']; omega
      calc
        ((w.drop s₂.length).take (2 * p)).map f
          = ((w.map f).drop s₂.length).take (2 * p) := by rw [map_take, map_drop]
        _ = ((s₂ ++ (v' ++ u') ++ t₂).drop s₂.length).take (2 * p) := hcongr
        _ = ((v' ++ u') ++ t₂).take (2 * p) := by rw [append_assoc, drop_left]
        _ = v' ++ u' := take_left' hvu_len
        _ = (v ++ u).map f := by simp [map_append, hv_map, hu_map]
    have hvu_eq : (w.drop s₂.length).take (2 * p) = v ++ u :=
      map_injective_iff.mpr hf hvu_sub
    rw [← hvu_eq]
    exact (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
  refine ⟨hp, u, v, ?_, ?_, huv_inf, hvu_inf⟩
  · simp [u]; omega
  · simp [v]; omega

/-- Reversing a finite word preserves half-flips of period `p`. -/
lemma HasHalfFlipOfPeriod.reverse {p : ℕ} {w : List α}
    (h : HasHalfFlipOfPeriod p w) : HasHalfFlipOfPeriod p w.reverse := by
  rcases h with ⟨hp, u, v, hu, hv, ⟨s₁, t₁, h₁⟩, ⟨s₂, t₂, h₂⟩⟩
  refine ⟨hp, v.reverse, u.reverse, by simp [hv], by simp [hu], ?_, ?_⟩
  · refine ⟨t₁.reverse, s₁.reverse, ?_⟩
    simpa [reverse_append, append_assoc] using congrArg List.reverse h₁
  · refine ⟨t₂.reverse, s₂.reverse, ?_⟩
    simpa [reverse_append, append_assoc] using congrArg List.reverse h₂

/-- Every nonempty square factor `u ++ u` (`u ≠ []`) is a half-flip of period `u.length`. -/
lemma hasHalfFlipOfPeriod_of_square_infix {u w : List α} (hu : u ≠ []) (h : (u ++ u) <:+: w) :
    HasHalfFlipOfPeriod u.length w :=
  ⟨Nat.one_le_iff_ne_zero.mpr (length_pos_iff.mpr hu).ne', u, u, rfl, rfl, h, h⟩

end FiniteHalfFlips

section UniformExpansion

variable {q : ℕ} {α : Type*} {β : Type*}

/-- Expand a finite word `w : List α` under a `q`-uniform block map `f : α → Fin q → β`, replacing
each letter `a` with the length-`q` block `List.ofFn (f a)`. -/
def expandUniform (f : α → Fin q → β) (w : List α) : List β :=
  w.flatMap (fun a ↦ List.ofFn (f a))

lemma expandUniform_def (f : α → Fin q → β) (w : List α) :
    expandUniform f w = w.flatMap (fun a ↦ List.ofFn (f a)) :=
  by rfl

@[simp, grind =] lemma expandUniform_nil (f : α → Fin q → β) :
    expandUniform f [] = [] :=
  by rfl

@[simp, grind =] lemma expandUniform_cons (f : α → Fin q → β) (a : α) (w : List α) :
    expandUniform f (a :: w) = List.ofFn (f a) ++ expandUniform f w :=
  by rfl

lemma expandUniform_singleton (f : α → Fin q → β) (a : α) :
    expandUniform f [a] = List.ofFn (f a) := by
  simp [expandUniform_def]

@[simp, grind =] lemma expandUniform_append (f : α → Fin q → β) (u v : List α) :
    expandUniform f (u ++ v) = expandUniform f u ++ expandUniform f v := by
  simp [expandUniform_def]

@[simp, grind =] lemma length_expandUniform (f : α → Fin q → β) (w : List α) :
    (expandUniform f w).length = q * w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [expandUniform_cons, length_append, length_ofFn, ih, length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- Index formula for `List.expandUniform`: the `n`-th letter of `expandUniform f w` is the
`(n % q)`-th symbol of the block of `w[n / q]`. -/
lemma getElem_expandUniform (f : α → Fin q → β) (w : List α) (n : ℕ)
    (hn : n < (expandUniform f w).length) :
    (expandUniform f w)[n] =
      f (w[n / q]'(by
          rw [length_expandUniform] at hn
          have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
          exact (Nat.div_lt_iff_lt_mul hq).2 (Nat.mul_comm q w.length ▸ hn)))
        ⟨n % q, by
          rw [length_expandUniform] at hn
          exact Nat.mod_lt n (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn)⟩ := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a u ih =>
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [length_expandUniform] at hn; simp [h0] at hn
    by_cases hnq : n < q
    · have hn_left : n < (List.ofFn (f a)).length := by simp [hnq]
      have hhead : (expandUniform f (a :: u))[n] = (List.ofFn (f a))[n]'hn_left := by
        simp only [expandUniform_cons]
        exact getElem_append_left hn_left
      rw [hhead]
      simp only [List.getElem_ofFn, Nat.div_eq_of_lt hnq, getElem_cons_zero]
      congr 1
      ext
      exact (Nat.mod_eq_of_lt hnq).symm
    · have hqn : q ≤ n := not_lt.mp hnq
      have hn_sub : n - q < (expandUniform f u).length := by
        rw [length_expandUniform, length_cons, Nat.mul_succ] at hn
        rw [length_expandUniform]; omega
      have hge : (List.ofFn (f a)).length ≤ n := by simp [hqn]
      have hn_eq : n = n - q + q := (Nat.sub_add_cancel hqn).symm
      have htail : (expandUniform f (a :: u))[n] = (expandUniform f u)[n - q]'hn_sub := by
        simp only [expandUniform_cons, getElem_append_right hge, length_ofFn]
      rw [htail, ih (n - q) hn_sub]
      congr 1
      · have hdiv : n / q = (n - q) / q + 1 := by
          conv_lhs => rw [hn_eq]
          exact Nat.add_div_right (n - q) hq0
        simp [hdiv]
      · ext
        change (n - q) % q = n % q
        conv_rhs => rw [hn_eq]
        exact (Nat.add_mod_right (n - q) q).symm

end UniformExpansion

end List

namespace InfiniteWord

section InfiniteHalfFlips

variable {α : Type*} {β : Type*}

/-- A right-infinite word `w : ℕ → α` contains a **half-flip of period `p`** if `1 ≤ p` and there
exist finite words `u v : List α` of length `p` such that both `u ++ v` and `v ++ u` are factors
of `w`. -/
def HasHalfFlipOfPeriod (p : ℕ) (w : ℕ → α) : Prop :=
  1 ≤ p ∧ ∃ u v : List α, u.length = p ∧ v.length = p ∧
    List.IsFactorOfInf (u ++ v) w ∧ List.IsFactorOfInf (v ++ u) w

lemma hasHalfFlipOfPeriod_def (p : ℕ) (w : ℕ → α) :
    HasHalfFlipOfPeriod p w =
      (1 ≤ p ∧ ∃ u v : List α, u.length = p ∧ v.length = p ∧
        List.IsFactorOfInf (u ++ v) w ∧ List.IsFactorOfInf (v ++ u) w) :=
  by rfl

lemma hasHalfFlipOfPeriod_iff {p : ℕ} {w : ℕ → α} :
    HasHalfFlipOfPeriod p w ↔
      1 ≤ p ∧ ∃ u v : List α, u.length = p ∧ v.length = p ∧
        List.IsFactorOfInf (u ++ v) w ∧ List.IsFactorOfInf (v ++ u) w :=
  Iff.rfl

/-- A right-infinite word `w : ℕ → α` contains a **`k`-half-flip** if there exist nonempty finite
words `u v : List α` of equal length `u.length = v.length ≥ k` such that both `u ++ v` and
`v ++ u` occur as factors of `w`. -/
def ContainsHalfFlip (k : ℕ) (w : ℕ → α) : Prop :=
  ∃ u v : List α, u ≠ [] ∧ u.length = v.length ∧ k ≤ u.length ∧
    List.IsFactorOfInf (u ++ v) w ∧ List.IsFactorOfInf (v ++ u) w

lemma containsHalfFlip_def (k : ℕ) (w : ℕ → α) :
    ContainsHalfFlip k w =
      (∃ u v : List α, u ≠ [] ∧ u.length = v.length ∧ k ≤ u.length ∧
        List.IsFactorOfInf (u ++ v) w ∧ List.IsFactorOfInf (v ++ u) w) :=
  by rfl

lemma containsHalfFlip_iff {k : ℕ} {w : ℕ → α} :
    ContainsHalfFlip k w ↔
      ∃ u v : List α, u ≠ [] ∧ u.length = v.length ∧ k ≤ u.length ∧
        List.IsFactorOfInf (u ++ v) w ∧ List.IsFactorOfInf (v ++ u) w :=
  Iff.rfl

/-- A right-infinite word `w : ℕ → α` **avoids `k`-half-flips** if it contains no `k`-half-flip. -/
def AvoidsHalfFlips (k : ℕ) (w : ℕ → α) : Prop :=
  ¬ ContainsHalfFlip k w

lemma avoidsHalfFlips_def (k : ℕ) (w : ℕ → α) :
    AvoidsHalfFlips k w = ¬ ContainsHalfFlip k w :=
  by rfl

@[simp, grind =] lemma avoidsHalfFlips_iff {k : ℕ} {w : ℕ → α} :
    AvoidsHalfFlips k w ↔ ¬ ContainsHalfFlip k w :=
  Iff.rfl

/-- `k`-half-flips are **`q`-avoidable** if there exists a right-infinite word
`w : ℕ → Fin q` over a `q`-letter alphabet avoiding `k`-half-flips. -/
def IsHalfFlipAvoidable (k q : ℕ) : Prop :=
  ∃ w : ℕ → Fin q, AvoidsHalfFlips k w

lemma isHalfFlipAvoidable_def (k q : ℕ) :
    IsHalfFlipAvoidable k q = ∃ w : ℕ → Fin q, AvoidsHalfFlips k w :=
  by rfl

lemma isHalfFlipAvoidable_iff {k q : ℕ} :
    IsHalfFlipAvoidable k q ↔ ∃ w : ℕ → Fin q, AvoidsHalfFlips k w :=
  Iff.rfl

/-- Every half-flip period in a right-infinite word is strictly positive. -/
lemma HasHalfFlipOfPeriod.pos {p : ℕ} {w : ℕ → α} (h : HasHalfFlipOfPeriod p w) : 0 < p :=
  h.1

/-- Equivalence between `ContainsHalfFlip k w` and existence of a half-flip period `p ≥ k`. -/
lemma containsHalfFlip_iff_exists_period {k : ℕ} {w : ℕ → α} :
    ContainsHalfFlip k w ↔ ∃ p : ℕ, k ≤ p ∧ HasHalfFlipOfPeriod p w := by
  constructor
  · rintro ⟨u, v, hu, huv_len, hk, huv, hvu⟩
    exact ⟨u.length, hk, Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hu).ne',
      u, v, rfl, huv_len.symm, huv, hvu⟩
  · rintro ⟨p, hkp, hp1, u, v, hu, hv, huv, hvu⟩
    refine ⟨u, v, ?_, hu.trans hv.symm, hu.symm ▸ hkp, huv, hvu⟩
    intro hnil
    rw [hnil, List.length_nil] at hu
    omega

/-- A right-infinite word avoids `k`-half-flips iff it has no half-flip of any period `p ≥ k`. -/
lemma avoidsHalfFlips_iff_forall_period {k : ℕ} {w : ℕ → α} :
    AvoidsHalfFlips k w ↔ ∀ p : ℕ, k ≤ p → ¬ HasHalfFlipOfPeriod p w := by
  rw [avoidsHalfFlips_iff, containsHalfFlip_iff_exists_period]
  push Not
  rfl

/-- `w` has a half-flip of period `p` iff some finite prefix `List.infPrefix w n` does. -/
lemma hasHalfFlipOfPeriod_iff_exists_infPrefix {p : ℕ} {w : ℕ → α} :
    HasHalfFlipOfPeriod p w ↔ ∃ n : ℕ, List.HasHalfFlipOfPeriod p (List.infPrefix w n) := by
  constructor
  · rintro ⟨hp, u, v, hu, hv, huv, hvu⟩
    rw [List.isFactorOfInf_iff_exists_infix_infPrefix] at huv hvu
    rcases huv with ⟨n₁, hn₁⟩
    rcases hvu with ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, hp, u, v, hu, hv, ?_, ?_⟩
    · exact hn₁.trans (List.infPrefix_prefix_of_le (Nat.le_max_left n₁ n₂)).isInfix
    · exact hn₂.trans (List.infPrefix_prefix_of_le (Nat.le_max_right n₁ n₂)).isInfix
  · rintro ⟨n, hp, u, v, hu, hv, huv, hvu⟩
    exact ⟨hp, u, v, hu, hv,
      List.IsFactorOfInf.of_infix huv (List.isFactorOfInf_infPrefix w n),
      List.IsFactorOfInf.of_infix hvu (List.isFactorOfInf_infPrefix w n)⟩

/-- `w` avoids `k`-half-flips iff every finite prefix `List.infPrefix w n` avoids `k`-half-flips. -/
lemma avoidsHalfFlips_iff_forall_infPrefix {k : ℕ} {w : ℕ → α} :
    AvoidsHalfFlips k w ↔ ∀ n : ℕ, List.AvoidsHalfFlips k (List.infPrefix w n) := by
  simp only [avoidsHalfFlips_iff_forall_period, List.avoidsHalfFlips_iff,
    List.containsHalfFlip_iff_exists_period, hasHalfFlipOfPeriod_iff_exists_infPrefix]
  push Not
  exact ⟨fun h n p hkp ↦ h p hkp n, fun h p hkp n ↦ h n p hkp⟩

/-- Decreasing the period threshold `k` preserves `ContainsHalfFlip` on infinite words. -/
lemma ContainsHalfFlip.mono_left {k₁ k₂ : ℕ} {w : ℕ → α}
    (hk : k₁ ≤ k₂) (h : ContainsHalfFlip k₂ w) : ContainsHalfFlip k₁ w := by
  rw [containsHalfFlip_iff_exists_period] at h ⊢
  rcases h with ⟨p, hkp, hp⟩
  exact ⟨p, hk.trans hkp, hp⟩

/-- Increasing the period threshold `k` preserves `AvoidsHalfFlips` on infinite words. -/
lemma AvoidsHalfFlips.mono_left {k₁ k₂ : ℕ} {w : ℕ → α}
    (hk : k₁ ≤ k₂) (h : AvoidsHalfFlips k₁ w) : AvoidsHalfFlips k₂ w :=
  fun h₂ ↦ h (h₂.mono_left hk)

/-- Since half-flip factors are nonempty, thresholds `0` and `1` coincide on infinite words. -/
lemma containsHalfFlip_zero_iff_one {w : ℕ → α} :
    ContainsHalfFlip 0 w ↔ ContainsHalfFlip 1 w := by
  simp only [containsHalfFlip_iff_exists_period]
  exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp.1, hp⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, Nat.zero_le p, hp⟩⟩

/-- Thresholds `0` and `1` define identical avoidance predicates on infinite words. -/
lemma avoidsHalfFlips_zero_iff_one {w : ℕ → α} :
    AvoidsHalfFlips 0 w ↔ AvoidsHalfFlips 1 w := by
  rw [avoidsHalfFlips_iff, avoidsHalfFlips_iff, containsHalfFlip_zero_iff_one]

/-- Composing a right-infinite word with a map `f : α → β` preserves half-flips of period `p`. -/
lemma HasHalfFlipOfPeriod.comp (f : α → β) {p : ℕ} {w : ℕ → α}
    (h : HasHalfFlipOfPeriod p w) : HasHalfFlipOfPeriod p (f ∘ w) := by
  rw [hasHalfFlipOfPeriod_iff_exists_infPrefix] at h ⊢
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [List.infPrefix_comp]
  exact hn.map f

/-- If `f ∘ w` avoids `k`-half-flips, then `w` avoids `k`-half-flips. -/
lemma AvoidsHalfFlips.of_comp {f : α → β} {k : ℕ} {w : ℕ → α}
    (h : AvoidsHalfFlips k (f ∘ w)) : AvoidsHalfFlips k w := by
  rw [avoidsHalfFlips_iff_forall_period] at h ⊢
  exact fun p hkp hp ↦ h p hkp (hp.comp f)

/-- Composing with an injective map `f : α → β` preserves `AvoidsHalfFlips k`. -/
lemma AvoidsHalfFlips.comp_injective {f : α → β} (hf : Function.Injective f)
    {k : ℕ} {w : ℕ → α} (hw : AvoidsHalfFlips k w) : AvoidsHalfFlips k (f ∘ w) := by
  rw [avoidsHalfFlips_iff_forall_infPrefix] at hw ⊢
  intro n hbad
  rw [List.infPrefix_comp, List.containsHalfFlip_iff_exists_period] at hbad
  rcases hbad with ⟨p, hkp, hp⟩
  exact hw n ((hp.of_map_injective hf).containsHalfFlip hkp)

/-- Monotonicity of avoidability in the threshold `k`: if `k₁`-half-flips are `q`-avoidable and
`k₁ ≤ k₂`, then `k₂`-half-flips are `q`-avoidable. -/
lemma IsHalfFlipAvoidable.mono_left {k₁ k₂ q : ℕ}
    (hk : k₁ ≤ k₂) (h : IsHalfFlipAvoidable k₁ q) : IsHalfFlipAvoidable k₂ q := by
  rcases h with ⟨w, hw⟩
  exact ⟨w, hw.mono_left hk⟩

/-- Monotonicity of avoidability in the alphabet size `q`: if `k`-half-flips are `q₁`-avoidable
and `q₁ ≤ q₂`, then `k`-half-flips are `q₂`-avoidable. -/
lemma IsHalfFlipAvoidable.mono_right {k q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) (h : IsHalfFlipAvoidable k q₁) : IsHalfFlipAvoidable k q₂ := by
  rcases h with ⟨w, hw⟩
  exact ⟨Fin.castLE hq ∘ w, hw.comp_injective (Fin.castLE_injective hq)⟩

/-- Characterization of `IsHalfFlipAvoidable k q` over any finite alphabet `α` of cardinality
`Fintype.card α = q`. -/
lemma isHalfFlipAvoidable_iff_fintype {k : ℕ} (α : Type*) [Fintype α] :
    IsHalfFlipAvoidable k (Fintype.card α) ↔ ∃ w : ℕ → α, AvoidsHalfFlips k w := by
  have e := (Fintype.equivFin α).symm
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨e ∘ w, hw.comp_injective e.injective⟩
  · rintro ⟨w, hw⟩
    exact ⟨e.symm ∘ w, hw.comp_injective e.symm.injective⟩

/-- Least-period principle: if `w : ℕ → α` contains a `k`-half-flip, there exists a minimal period
`p ≥ k` such that `HasHalfFlipOfPeriod p w` and no `p'` with `k ≤ p' < p` is a half-flip period of
`w`. -/
lemma exists_minimal_halfFlip_period {k : ℕ} {w : ℕ → α} (h : ContainsHalfFlip k w) :
    ∃ p : ℕ, k ≤ p ∧ HasHalfFlipOfPeriod p w ∧
      ∀ p' : ℕ, k ≤ p' → p' < p → ¬ HasHalfFlipOfPeriod p' w := by
  classical
  rw [containsHalfFlip_iff_exists_period] at h
  let P : ℕ → Prop := fun p ↦ k ≤ p ∧ HasHalfFlipOfPeriod p w
  have hex : ∃ p, P p := h
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro p' hkp' hlt hp'
  exact Nat.find_min hex hlt ⟨hkp', hp'⟩

end InfiniteHalfFlips

section UniformBlockCoding

variable {q : ℕ} {α : Type*} {β : Type*}

/-- Apply a `q`-uniform block map `f : α → Fin q → β` to a right-infinite word `w : ℕ → α`,
producing the right-infinite word `n ↦ f (w (n / q)) ⟨n % q, …⟩`. -/
def applyUniform (hq : 0 < q) (f : α → Fin q → β) (w : ℕ → α) (n : ℕ) : β :=
  f (w (n / q)) ⟨n % q, Nat.mod_lt n hq⟩

lemma applyUniform_def (hq : 0 < q) (f : α → Fin q → β) (w : ℕ → α) (n : ℕ) :
    applyUniform hq f w n = f (w (n / q)) ⟨n % q, Nat.mod_lt n hq⟩ :=
  by rfl

/-- Evaluation of `applyUniform hq f w` at `q * m + r` equals `f (w m) r`. -/
@[simp, grind =] lemma applyUniform_mul_add (hq : 0 < q) (f : α → Fin q → β) (w : ℕ → α)
    (m : ℕ) (r : Fin q) :
    applyUniform hq f w (q * m + r.val) = f (w m) r := by
  have hdiv : (q * m + r.val) / q = m := by
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmod : (q * m + r.val) % q = r.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simp only [applyUniform_def, hdiv]
  congr 1
  ext
  exact hmod

/-- Block-aligned slice identity: `List.infSlice (applyUniform hq f w) (q * i) (q * m)` equals
`List.expandUniform f (List.infSlice w i m)`. -/
lemma infSlice_applyUniform_mul (hq : 0 < q) (f : α → Fin q → β) (w : ℕ → α) (i m : ℕ) :
    List.infSlice (applyUniform hq f w) (q * i) (q * m) =
      List.expandUniform f (List.infSlice w i m) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [List.getElem_infSlice, List.getElem_expandUniform]
  have hj_lt : j < q * m := by simpa using hj₁
  have hdiv_lt : j / q < (List.infSlice w i m).length := by
    rw [List.length_infSlice]
    exact (Nat.div_lt_iff_lt_mul hq).2 (Nat.mul_comm q m ▸ hj_lt)
  rw [List.getElem_infSlice w i m (j / q) hdiv_lt]
  let r : Fin q := ⟨j % q, Nat.mod_lt j hq⟩
  have hidx : q * i + j = q * (i + j / q) + r.val := by
    dsimp [r]
    rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]
  rw [hidx, applyUniform_mul_add]

/-- Every slice of `applyUniform hq f w` of length `L` starting at `n` equals dropping `n % q` and
taking `L` symbols from `List.expandUniform f (List.infSlice w (n / q) (L / q + 2))`, and in
particular is an infix of that expanded slice. -/
lemma infSlice_infix_expandUniform_infSlice (hq : 0 < q) (f : α → Fin q → β) (w : ℕ → α)
    (n L : ℕ) :
    List.infSlice (applyUniform hq f w) n L =
      ((List.expandUniform f (List.infSlice w (n / q) (L / q + 2))).drop (n % q)).take L ∧
    List.infSlice (applyUniform hq f w) n L <:+:
      List.expandUniform f (List.infSlice w (n / q) (L / q + 2)) := by
  have hrem : n % q < q := Nat.mod_lt n hq
  have hlen_bound : n % q + L ≤ q * (L / q + 2) := by
    have hdiv_mod := Nat.div_add_mod L q
    have hmodL : L % q < q := Nat.mod_lt L hq
    have hmul : q * (L / q + 2) = q * (L / q) + q + q := by
      rw [Nat.mul_add, Nat.mul_two, Nat.add_assoc]
    omega
  have hslice_eq :
      ((List.expandUniform f (List.infSlice w (n / q) (L / q + 2))).drop (n % q)).take L =
        List.infSlice (applyUniform hq f w) n L := by
    rw [← infSlice_applyUniform_mul hq, List.infSlice_drop, List.infSlice_take]
    have hmin : min L (q * (L / q + 2) - n % q) = L := Nat.min_eq_left (by omega)
    have hn_eq : q * (n / q) + n % q = n := Nat.div_add_mod n q
    rw [hmin, hn_eq]
  refine ⟨hslice_eq.symm, ?_⟩
  rw [← hslice_eq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Any factor `t` of `applyUniform hq f w` occurs as an infix of `List.expandUniform f u` for
some factor `u` of `w` of length `t.length / q + 2`. -/
lemma exists_factor_infix_expandUniform (hq : 0 < q) (f : α → Fin q → β) {w : ℕ → α}
    {t : List β} (ht : List.IsFactorOfInf t (applyUniform hq f w)) :
    ∃ u : List α, u.length = t.length / q + 2 ∧ List.IsFactorOfInf u w ∧
      t <:+: List.expandUniform f u := by
  rcases ht with ⟨n, hn⟩
  refine ⟨List.infSlice w (n / q) (t.length / q + 2), List.length_infSlice _ _ _,
    List.isFactorOfInf_infSlice _ _ _, ?_⟩
  have hinf := (infSlice_infix_expandUniform_infSlice hq f w n t.length).2
  rwa [hn] at hinf

end UniformBlockCoding

section SmallAlphabetSharpness

/-- Over the empty alphabet `Fin 0`, no infinite word exists, so `k`-half-flips are never
`0`-avoidable. -/
theorem not_isHalfFlipAvoidable_zero_right (k : ℕ) : ¬ IsHalfFlipAvoidable k 0 := by
  rintro ⟨w, _⟩
  exact Fin.elim0 (w 0)

/-- Over a `1`-letter alphabet `Fin 1`, `1`-half-flips are unavoidable (already at length `2`). -/
theorem not_isHalfFlipAvoidable_one_one : ¬ IsHalfFlipAvoidable 1 1 := by
  rintro ⟨w, hw⟩
  rw [avoidsHalfFlips_iff_forall_infPrefix] at hw
  have h0 : w 0 = 0 := Subsingleton.elim _ _
  have h1 : w 1 = 0 := Subsingleton.elim _ _
  have hpref : List.infPrefix w 2 = [0, 0] := by
    simp [List.infPrefix_def, List.range_succ, h0, h1]
  have hsq : List.HasHalfFlipOfPeriod 1 (List.infPrefix w 2) := by
    rw [hpref]
    exact List.hasHalfFlipOfPeriod_of_square_infix (u := [0]) (by simp) ⟨[], [], by simp⟩
  exact hw 2 (hsq.containsHalfFlip (le_refl 1))

private lemma all_binary_len4_has_halfFlip (a b c d : Fin 2) :
    List.ContainsHalfFlip 1 ([a, b, c, d] : List (Fin 2)) := by
  by_cases hab : a = b
  · subst hab
    exact (List.hasHalfFlipOfPeriod_of_square_infix (u := [a]) (by simp)
      ⟨[], [c, d], rfl⟩).containsHalfFlip le_rfl
  · by_cases hbc : b = c
    · subst hbc
      exact (List.hasHalfFlipOfPeriod_of_square_infix (u := [b]) (by simp)
        ⟨[a], [d], rfl⟩).containsHalfFlip le_rfl
    · have hac : a = c := by omega
      subst hac
      exact ⟨[a], [b], by simp, rfl, le_rfl, ⟨[], [a, d], rfl⟩, ⟨[a], [d], rfl⟩⟩

/-- Over a `2`-letter alphabet `Fin 2`, `1`-half-flips are unavoidable (every binary word of
length `4` contains a `1`-half-flip, since avoiding `00` and `11` forces alternation containing
both `01` and `10`). -/
theorem not_isHalfFlipAvoidable_one_two : ¬ IsHalfFlipAvoidable 1 2 := by
  rintro ⟨w, hw⟩
  rw [avoidsHalfFlips_iff_forall_infPrefix] at hw
  have hpref : List.infPrefix w 4 = [w 0, w 1, w 2, w 3] := by
    simp [List.infPrefix_def, List.range_succ]
  exact hw 4 (hpref ▸ all_binary_len4_has_halfFlip (w 0) (w 1) (w 2) (w 3))

end SmallAlphabetSharpness

end InfiniteWord

end
