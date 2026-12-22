module

public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Computability.AutomaticSequence.ThueMorse

/-!
# Squarefree and Overlap-Free Words, Restivo–Salemi Factorization, and Binary Squares

This module develops repetition avoidance for finite words `List α` and right-infinite words
`ℕ → α`, together with the structural theory of overlap-free binary words under the `2`-uniform
Thue–Morse morphism `TauCeti.thueMorseMorphism`:
1. Finite squares, finite overlaps, decidable characterizations, length parity, closure properties,
   squarefree `→` overlap-free, prefix characterizations, and binary witnesses.
2. Overlap-freeness preservation, boundary overlap propagation, square lifting, and overlap-freeness
   of `TauCeti.thueMorse` under `TauCeti.thueMorseMorphism.expandWord`.
3. Restivo–Salemi boundary factorization (`List.exists_restivoSalemi_factorization`) and uniqueness
   for length `≥ 7` (`List.restivoSalemi_factorization_unique`).
4. Thue / Shelton–Soni characterization of overlap-free binary squares
   (`List.isOverlapFreeWord_and_isWordSquare_iff`) and the dyadic length law
   (`List.exists_length_of_isOverlapFreeWord_isWordSquare`).

## Main declarations

- `List.IsWordSquare`, `List.IsWordOverlap`, `List.IsSquarefreeWord`, `List.IsOverlapFreeWord`,
  `List.IsSquarefreeInf`, `List.IsOverlapFreeInf`.
- `List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff`,
  `List.not_isOverlapFreeWord_cons_not_expandWord_thueMorseMorphism`,
  `List.not_isOverlapFreeWord_expandWord_thueMorseMorphism_append`,
  `List.exists_eq_expandWord_thueMorseMorphism_of_append_self`, `List.isOverlapFreeInf_thueMorse`.
- `List.restivoSalemiBoundary`, `List.exists_restivoSalemi_factorization`,
  `List.restivoSalemi_factorization_unique`.
- `List.baseOverlapFreeSquares`, `List.isOverlapFreeWord_and_isWordSquare_iff`,
  `List.exists_length_of_isOverlapFreeWord_isWordSquare`.

## References

* Jeffrey Shallit, *Ten Squares Force an Overlap*, arXiv:2605.28570 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace List

local notation "μ_TM" => TauCeti.thueMorseMorphism.expandWord

/-! ### 1. Squares, overlaps, squarefree words, and overlap-free words -/

section SquaresAndOverlaps

variable {α β : Type*}

/-- A finite word `w : List α` is a square if `w = x ++ x` for some nonempty word `x`. -/
def IsWordSquare (w : List α) : Prop := ∃ x : List α, x ≠ [] ∧ w = x ++ x

lemma isWordSquare_def (w : List α) : IsWordSquare w = ∃ x : List α, x ≠ [] ∧ w = x ++ x := rfl

@[simp, grind =] lemma isWordSquare_iff {w : List α} :
    IsWordSquare w ↔ ∃ x : List α, x ≠ [] ∧ w = x ++ x := Iff.rfl

/-- Every square word is nonempty. -/
lemma IsWordSquare.ne_nil {w : List α} (h : IsWordSquare w) : w ≠ [] := by
  rcases h with ⟨x, hx, rfl⟩; exact append_ne_nil_of_left_ne_nil hx x

/-- Every square word has even length. -/
lemma IsWordSquare.even_length {w : List α} (h : IsWordSquare w) : Even w.length := by
  rcases h with ⟨x, _, rfl⟩; exact ⟨x.length, length_append⟩

/-- Prefix-suffix half-split characterization of `IsWordSquare`. -/
lemma isWordSquare_iff_take_eq_drop {w : List α} :
    IsWordSquare w ↔ w ≠ [] ∧ w.length % 2 = 0 ∧ w.take (w.length / 2) = w.drop (w.length / 2) := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun ⟨hne, _, htd⟩ ↦ ?_⟩
  · subst h; have hlen : (x ++ x).length = 2 * x.length := by rw [length_append]; omega
    exact ⟨append_ne_nil_of_left_ne_nil hx x, by omega,
      by rw [show (x ++ x).length / 2 = x.length by omega, take_left, drop_left]⟩
  · have := length_pos_of_ne_nil hne
    refine ⟨w.take (w.length / 2),
      ne_nil_of_length_pos (by rw [length_take_of_le (Nat.div_le_self _ _)]; omega), ?_⟩
    conv_lhs => rw [← take_append_drop (w.length / 2) w]
    rw [← htd]

/-- Decidability of `List.IsWordSquare` when equality on `α` is decidable. -/
instance instDecidableIsWordSquare [DecidableEq α] (w : List α) : Decidable (IsWordSquare w) :=
  decidable_of_iff _ isWordSquare_iff_take_eq_drop.symm

/-- A finite word `w : List α` is an overlap if `w = [a] ++ x ++ [a] ++ x ++ [a]`. -/
def IsWordOverlap (w : List α) : Prop := ∃ (a : α) (x : List α), w = [a] ++ x ++ [a] ++ x ++ [a]

lemma isWordOverlap_def (w : List α) :
    IsWordOverlap w = ∃ (a : α) (x : List α), w = [a] ++ x ++ [a] ++ x ++ [a] := rfl

@[simp, grind =] lemma isWordOverlap_iff {w : List α} :
    IsWordOverlap w ↔ ∃ (a : α) (x : List α), w = [a] ++ x ++ [a] ++ x ++ [a] := Iff.rfl

/-- Every overlap word has length `2 * x.length + 3` for some `x : List α`. -/
lemma IsWordOverlap.exists_length_eq {w : List α} (h : IsWordOverlap w) :
    ∃ n : ℕ, w.length = 2 * n + 3 := by
  rcases h with ⟨a, x, rfl⟩
  exact ⟨x.length, by simp only [length_append, length_cons, length_nil]; omega⟩

/-- Every overlap word has length at least `3`. -/
lemma IsWordOverlap.three_le_length {w : List α} (h : IsWordOverlap w) : 3 ≤ w.length := by
  obtain ⟨n, _⟩ := h.exists_length_eq; omega

/-- Every overlap word is nonempty. -/
lemma IsWordOverlap.ne_nil {w : List α} (h : IsWordOverlap w) : w ≠ [] :=
  ne_nil_of_length_pos (by have := h.three_le_length; omega)

/-- Every overlap word has odd length. -/
lemma IsWordOverlap.odd_length {w : List α} (h : IsWordOverlap w) : Odd w.length := by
  obtain ⟨n, _⟩ := h.exists_length_eq; exact ⟨n + 1, by omega⟩

/-- Shifted prefix-suffix characterization of `IsWordOverlap`. -/
lemma isWordOverlap_iff_take_eq_drop {w : List α} :
    IsWordOverlap w ↔
      3 ≤ w.length ∧ w.length % 2 = 1 ∧ w.take ((w.length + 1) / 2) = w.drop (w.length / 2) := by
  refine ⟨fun ⟨a, x, h⟩ ↦ ?_, fun ⟨h3, hmod, htd⟩ ↦ ?_⟩
  · subst h
    have hlen : ([a] ++ x ++ [a] ++ x ++ [a]).length = 2 * x.length + 3 := by
      simp only [length_append, length_cons, length_nil]; omega
    have hd1 : (([a] ++ x ++ [a] ++ x ++ [a]).length + 1) / 2 = ([a] ++ x ++ [a]).length := by
      simp only [hlen, length_append, length_cons, length_nil]; omega
    have hd2 : ([a] ++ x ++ [a] ++ x ++ [a]).length / 2 = ([a] ++ x).length := by
      simp only [hlen, length_append, length_cons, length_nil]; omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hd1, hd2,
      show [a] ++ x ++ [a] ++ x ++ [a] = ([a] ++ x ++ [a]) ++ (x ++ [a]) by simp [append_assoc],
      take_left,
      show ([a] ++ x ++ [a]) ++ (x ++ [a]) = ([a] ++ x) ++ ([a] ++ x ++ [a]) by simp [append_assoc],
      drop_left]
  · set k := w.length / 2; have hlen : w.length = 2 * k + 1 := by omega
    rw [show (w.length + 1) / 2 = k + 1 by omega] at htd
    set u := w.take k; set v := w.drop k
    have hw_uv : u ++ v = w := take_append_drop k w
    have hu_len : u.length = k := length_take_of_le (by omega)
    have hv_len : v.length = k + 1 := by rw [length_drop]; omega
    obtain ⟨a, x, hu_eq⟩ := exists_cons_of_ne_nil (ne_nil_of_length_pos (by omega : 0 < u.length))
    obtain ⟨b, y, hv_eq⟩ := exists_cons_of_ne_nil (ne_nil_of_length_pos (by omega : 0 < v.length))
    have htake_k1 : w.take (k + 1) = a :: (x ++ [b]) := by
      rw [← hw_uv, take_append, hu_len, Nat.add_sub_cancel_left, take_of_length_le (by omega),
        hu_eq, hv_eq]; simp only [take_succ_cons, take_zero, cons_append]
    rw [htake_k1, hv_eq] at htd; injection htd with hab hxy; subst hab; subst hxy
    exact ⟨a, x, by rw [← hw_uv, hu_eq, hv_eq]; simp only [cons_append, nil_append, append_assoc]⟩

/-- Decidability of `List.IsWordOverlap` when equality on `α` is decidable. -/
instance instDecidableIsWordOverlap [DecidableEq α] (w : List α) : Decidable (IsWordOverlap w) :=
  decidable_of_iff _ isWordOverlap_iff_take_eq_drop.symm

/-- A finite word `w : List α` is squarefree if none of its contiguous factors is a square. -/
def IsSquarefreeWord (w : List α) : Prop := ∀ u : List α, u <:+: w → ¬ IsWordSquare u

lemma isSquarefreeWord_def (w : List α) :
    IsSquarefreeWord w = ∀ u : List α, u <:+: w → ¬ IsWordSquare u := rfl

@[simp, grind =] lemma isSquarefreeWord_iff {w : List α} :
    IsSquarefreeWord w ↔ ∀ u : List α, u <:+: w → ¬ IsWordSquare u := Iff.rfl

/-- A finite word `w : List α` is overlap-free if none of its contiguous factors is an overlap. -/
def IsOverlapFreeWord (w : List α) : Prop := ∀ u : List α, u <:+: w → ¬ IsWordOverlap u

lemma isOverlapFreeWord_def (w : List α) :
    IsOverlapFreeWord w = ∀ u : List α, u <:+: w → ¬ IsWordOverlap u := rfl

@[simp, grind =] lemma isOverlapFreeWord_iff {w : List α} :
    IsOverlapFreeWord w ↔ ∀ u : List α, u <:+: w → ¬ IsWordOverlap u := Iff.rfl

/-- Characterization of infixes via `List.tails` and `List.inits`. -/
lemma infix_iff_mem_tails_inits {u w : List α} : u <:+: w ↔ ∃ t ∈ w.tails, u ∈ t.inits :=
  ⟨fun ⟨s, r, hsr⟩ ↦ ⟨u ++ r,
    (mem_tails _ _).mpr ⟨s, by rw [← hsr, append_assoc]⟩, (mem_inits _ _).mpr ⟨r, rfl⟩⟩,
   fun ⟨_, ht, hu⟩ ↦ ((mem_inits _ _).mp hu).isInfix.trans ((mem_tails _ _).mp ht).isInfix⟩

/-- Decidability of `List.IsSquarefreeWord` when equality on `α` is decidable. -/
instance instDecidableIsSquarefreeWord [DecidableEq α] (w : List α) :
    Decidable (IsSquarefreeWord w) :=
  decidable_of_iff (∀ t ∈ w.tails, ∀ u ∈ t.inits, ¬ IsWordSquare u)
    ⟨fun h u hu ↦ by rcases infix_iff_mem_tails_inits.mp hu with ⟨t, ht, hut⟩; exact h t ht u hut,
     fun h _ ht u hut ↦ h u (infix_iff_mem_tails_inits.mpr ⟨_, ht, hut⟩)⟩

/-- Decidability of `List.IsOverlapFreeWord` when equality on `α` is decidable. -/
instance instDecidableIsOverlapFreeWord [DecidableEq α] (w : List α) :
    Decidable (IsOverlapFreeWord w) :=
  decidable_of_iff (∀ t ∈ w.tails, ∀ u ∈ t.inits, ¬ IsWordOverlap u)
    ⟨fun h u hu ↦ by rcases infix_iff_mem_tails_inits.mp hu with ⟨t, ht, hut⟩; exact h t ht u hut,
     fun h _ ht u hut ↦ h u (infix_iff_mem_tails_inits.mpr ⟨_, ht, hut⟩)⟩

/-- A right-infinite word `z : ℕ → α` is squarefree if none of its finite factors is a square. -/
def IsSquarefreeInf (z : ℕ → α) : Prop := ∀ u : List α, IsFactorOfInf u z → ¬ IsWordSquare u

lemma isSquarefreeInf_def (z : ℕ → α) :
    IsSquarefreeInf z = ∀ u : List α, IsFactorOfInf u z → ¬ IsWordSquare u := rfl

@[simp, grind =] lemma isSquarefreeInf_iff {z : ℕ → α} :
    IsSquarefreeInf z ↔ ∀ u : List α, IsFactorOfInf u z → ¬ IsWordSquare u := Iff.rfl

/-- A right-infinite word `z : ℕ → α` is overlap-free if none of its finite factors is an
overlap. -/
def IsOverlapFreeInf (z : ℕ → α) : Prop := ∀ u : List α, IsFactorOfInf u z → ¬ IsWordOverlap u

lemma isOverlapFreeInf_def (z : ℕ → α) :
    IsOverlapFreeInf z = ∀ u : List α, IsFactorOfInf u z → ¬ IsWordOverlap u := rfl

@[simp, grind =] lemma isOverlapFreeInf_iff {z : ℕ → α} :
    IsOverlapFreeInf z ↔ ∀ u : List α, IsFactorOfInf u z → ¬ IsWordOverlap u := Iff.rfl

/-- The empty word is squarefree. -/
lemma isSquarefreeWord_nil : IsSquarefreeWord ([] : List α) :=
  fun _ hu hsq ↦ hsq.ne_nil (infix_nil.mp hu)

/-- Every single-letter word is squarefree. -/
lemma isSquarefreeWord_singleton (a : α) : IsSquarefreeWord [a] := by
  rintro _ ⟨s, t, hst⟩ ⟨x, hx, rfl⟩; have := length_pos_of_ne_nil hx
  have h2 := congrArg length hst; simp only [length_append, length_cons, length_nil] at h2; omega

/-- The empty word is overlap-free. -/
lemma isOverlapFreeWord_nil : IsOverlapFreeWord ([] : List α) :=
  fun _ hu hov ↦ hov.ne_nil (infix_nil.mp hu)

/-- Every single-letter word is overlap-free. -/
lemma isOverlapFreeWord_singleton (a : α) : IsOverlapFreeWord [a] := by
  rintro u ⟨s, t, hst⟩ hov; have := hov.three_le_length
  have h2 := congrArg length hst; simp only [length_append, length_cons, length_nil] at h2; omega

/-- Factor closure of `IsSquarefreeWord`. -/
lemma IsSquarefreeWord.of_infix {u w : List α} (hw : IsSquarefreeWord w) (h : u <:+: w) :
    IsSquarefreeWord u := fun v hv ↦ hw v (hv.trans h)

/-- Prefix closure of `IsSquarefreeWord`. -/
lemma IsSquarefreeWord.of_prefix {u w : List α} (hw : IsSquarefreeWord w) (h : u <+: w) :
    IsSquarefreeWord u := hw.of_infix h.isInfix

/-- Suffix closure of `IsSquarefreeWord`. -/
lemma IsSquarefreeWord.of_suffix {u w : List α} (hw : IsSquarefreeWord w) (h : u <:+ w) :
    IsSquarefreeWord u := hw.of_infix h.isInfix

/-- Factor closure of `IsOverlapFreeWord`. -/
lemma IsOverlapFreeWord.of_infix {u w : List α} (hw : IsOverlapFreeWord w) (h : u <:+: w) :
    IsOverlapFreeWord u := fun v hv ↦ hw v (hv.trans h)

/-- Prefix closure of `IsOverlapFreeWord`. -/
lemma IsOverlapFreeWord.of_prefix {u w : List α} (hw : IsOverlapFreeWord w) (h : u <+: w) :
    IsOverlapFreeWord u := hw.of_infix h.isInfix

/-- Suffix closure of `IsOverlapFreeWord`. -/
lemma IsOverlapFreeWord.of_suffix {u w : List α} (hw : IsOverlapFreeWord w) (h : u <:+ w) :
    IsOverlapFreeWord u := hw.of_infix h.isInfix

private lemma IsWordSquare.reverse {w : List α} (h : IsWordSquare w) : IsWordSquare w.reverse := by
  rcases h with ⟨x, hx, rfl⟩; exact ⟨x.reverse, by simpa using hx, reverse_append⟩

private lemma IsWordOverlap.reverse {w : List α} (h : IsWordOverlap w) :
    IsWordOverlap w.reverse := by
  rcases h with ⟨a, x, rfl⟩
  exact ⟨a, x.reverse, by simp only [reverse_append, reverse_singleton, append_assoc]⟩

/-- Reversal preserves and reflects `IsSquarefreeWord`. -/
@[grind =] lemma isSquarefreeWord_reverse_iff {w : List α} :
    IsSquarefreeWord w.reverse ↔ IsSquarefreeWord w := by
  have hdir : ∀ {v : List α}, IsSquarefreeWord v → IsSquarefreeWord v.reverse :=
    fun hv u hu hsq ↦ hv u.reverse (by simpa using reverse_infix.mpr hu) hsq.reverse
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

/-- Reversal preserves and reflects `IsOverlapFreeWord`. -/
@[grind =] lemma isOverlapFreeWord_reverse_iff {w : List α} :
    IsOverlapFreeWord w.reverse ↔ IsOverlapFreeWord w := by
  have hdir : ∀ {v : List α}, IsOverlapFreeWord v → IsOverlapFreeWord v.reverse :=
    fun hv u hu hov ↦ hv u.reverse (by simpa using reverse_infix.mpr hu) hov.reverse
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

private lemma IsWordSquare.map (f : α → β) {w : List α} (h : IsWordSquare w) :
    IsWordSquare (w.map f) := by
  rcases h with ⟨x, hx, rfl⟩; exact ⟨x.map f, by simpa using hx, map_append⟩

private lemma IsWordOverlap.map (f : α → β) {w : List α} (h : IsWordOverlap w) :
    IsWordOverlap (w.map f) := by
  rcases h with ⟨a, x, rfl⟩; exact ⟨f a, x.map f, by simp only [map_append, map_cons, map_nil]⟩

/-- An injective letterwise map preserves and reflects `IsSquarefreeWord`. -/
lemma isSquarefreeWord_map_iff {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsSquarefreeWord (w.map f) ↔ IsSquarefreeWord w := by
  refine ⟨fun h u hu hsq ↦ h (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) (hsq.map f), ?_⟩
  rintro h u hu ⟨y, hy, rfl⟩; obtain ⟨v, hvw, hvmap⟩ := infix_map_iff.mp hu
  have ht1 : (v.take y.length).map f = y := by rw [map_take, ← hvmap, take_left]
  have ht2 : (v.drop y.length).map f = y := by rw [map_drop, ← hvmap, drop_left]
  have heq := map_injective_iff.mpr hf (ht1.trans ht2.symm)
  refine h v hvw ⟨v.take y.length, fun hnil ↦ hy (by rw [hnil, map_nil] at ht1; exact ht1.symm),
    ?_⟩
  conv_lhs => rw [← take_append_drop y.length v]
  rw [← heq]

/-- An injective letterwise map preserves and reflects `IsOverlapFreeWord`. -/
lemma isOverlapFreeWord_map_iff {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsOverlapFreeWord (w.map f) ↔ IsOverlapFreeWord w := by
  refine ⟨fun h u hu hov ↦ h (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) (hov.map f),
    fun h u hu hov ↦ ?_⟩
  obtain ⟨v, hvw, hvmap⟩ := infix_map_iff.mp hu
  rcases isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
  rw [hvmap, length_map, ← map_take, ← map_drop] at htd; rw [hvmap, length_map] at h3 hmod
  exact h v hvw (isWordOverlap_iff_take_eq_drop.mpr ⟨h3, hmod, map_injective_iff.mpr hf htd⟩)

/-- Bitwise complementation preserves and reflects `IsSquarefreeWord` on `List Bool`. -/
@[grind =] lemma isSquarefreeWord_bitCompl_iff {w : List Bool} :
    IsSquarefreeWord (bitCompl w) ↔ IsSquarefreeWord w := by
  rw [bitCompl_def]; exact isSquarefreeWord_map_iff (Function.Involutive.injective Bool.not_not)

/-- Bitwise complementation preserves and reflects `IsOverlapFreeWord` on `List Bool`. -/
@[grind =] lemma isOverlapFreeWord_bitCompl_iff {w : List Bool} :
    IsOverlapFreeWord (bitCompl w) ↔ IsOverlapFreeWord w := by
  rw [bitCompl_def]; exact isOverlapFreeWord_map_iff (Function.Involutive.injective Bool.not_not)

/-- Every squarefree finite word is overlap-free. -/
lemma IsSquarefreeWord.isOverlapFreeWord {w : List α} (hw : IsSquarefreeWord w) :
    IsOverlapFreeWord w := by
  rintro u hu ⟨a, x, rfl⟩
  have hp : ([a] ++ x) ++ ([a] ++ x) <+: [a] ++ x ++ [a] ++ x ++ [a] :=
    ⟨[a], by simp [append_assoc]⟩
  exact hw _ (hp.isInfix.trans hu) ⟨[a] ++ x, by simp, rfl⟩

/-- Every squarefree right-infinite word is overlap-free. -/
lemma IsSquarefreeInf.isOverlapFreeInf {z : ℕ → α} (hz : IsSquarefreeInf z) :
    IsOverlapFreeInf z := by
  rintro u hu ⟨a, x, rfl⟩
  have hp : ([a] ++ x) ++ ([a] ++ x) <+: [a] ++ x ++ [a] ++ x ++ [a] :=
    ⟨[a], by simp [append_assoc]⟩
  exact hz _ (hu.of_infix hp.isInfix) ⟨[a] ++ x, by simp, rfl⟩

/-- A right-infinite word is squarefree iff all of its finite prefixes are squarefree. -/
lemma isSquarefreeInf_iff_forall_infPrefix {z : ℕ → α} :
    IsSquarefreeInf z ↔ ∀ n : ℕ, IsSquarefreeWord (infPrefix z n) := by
  simp only [isSquarefreeInf_iff, isFactorOfInf_iff_exists_infix_infPrefix, isSquarefreeWord_iff]
  exact ⟨fun h n u hu ↦ h u ⟨n, hu⟩, fun h u ⟨n, hu⟩ ↦ h n u hu⟩

/-- A right-infinite word is overlap-free iff all of its finite prefixes are overlap-free. -/
lemma isOverlapFreeInf_iff_forall_infPrefix {z : ℕ → α} :
    IsOverlapFreeInf z ↔ ∀ n : ℕ, IsOverlapFreeWord (infPrefix z n) := by
  simp only [isOverlapFreeInf_iff, isFactorOfInf_iff_exists_infix_infPrefix, isOverlapFreeWord_iff]
  exact ⟨fun h n u hu ↦ h u ⟨n, hu⟩, fun h u ⟨n, hu⟩ ↦ h n u hu⟩

/-- A right-infinite word `z` is squarefree iff no nonempty square `u ++ u` is a factor of `z`. -/
lemma isSquarefreeInf_iff_forall_not_isFactorOfInf_append_self {z : ℕ → α} :
    IsSquarefreeInf z ↔ ∀ u : List α, u ≠ [] → ¬ IsFactorOfInf (u ++ u) z :=
  ⟨fun hz u hu hfac ↦ hz (u ++ u) hfac ⟨u, hu, rfl⟩,
   by rintro h _ hv ⟨u, hu, rfl⟩; exact h u hu hv⟩

/-- `[false, false]` (`00`) is a binary square. -/
lemma isWordSquare_false_false : IsWordSquare [false, false] := ⟨[false], by decide, rfl⟩

/-- `[false, false]` (`00`) is not squarefree. -/
lemma not_isSquarefreeWord_false_false : ¬ IsSquarefreeWord [false, false] := by decide

/-- `[false, false]` (`00`) is overlap-free (separating overlap-freeness from squarefreeness). -/
lemma isOverlapFreeWord_false_false : IsOverlapFreeWord [false, false] := by decide

/-- `[false, true, false, true, false]` (`01010`) is an overlap. -/
lemma isWordOverlap_alternating_five : IsWordOverlap [false, true, false, true, false] :=
  ⟨false, [true], rfl⟩

/-- `[false, true, false, true, false]` (`01010`) is not overlap-free. -/
lemma not_isOverlapFreeWord_alternating_five :
    ¬ IsOverlapFreeWord [false, true, false, true, false] := by decide

/-- `[false, true, false]` (`010`) is squarefree. -/
lemma isSquarefreeWord_false_true_false : IsSquarefreeWord [false, true, false] := by decide

end SquaresAndOverlaps

/-! ### 2. Overlap preservation and square lifting under the Thue–Morse morphism -/

section ThueMorseMorphism

private lemma bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

@[simp] private lemma wordBlock_thueMorseMorphism (b : Bool) :
    TauCeti.thueMorseMorphism.wordBlock b = [b, !b] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  have hfr : finRange 2 = [0, 1] := rfl
  rw [hfr, map_cons, map_cons, map_nil,
    TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]

private def tmFlat (z : List Bool) : List Bool := z.flatMap fun b ↦ [b, !b]

private lemma expandWord_eq_tmFlat (z : List Bool) : μ_TM z = tmFlat z := by
  induction z with | nil => simp [tmFlat] | cons _ _ ih => simp [tmFlat, ih]

private lemma iterate_expandWord_eq_tmFlat (i : ℕ) (z : List Bool) :
    μ_TM^[i] z = tmFlat^[i] z := by rw [funext expandWord_eq_tmFlat]

private lemma expandWord_thueMorse_cons (b : Bool) (x : List Bool) :
    μ_TM (b :: x) = b :: (!b) :: μ_TM x := by
  rw [TauCeti.UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism]; rfl

private lemma expandWord_thueMorse_singleton (b : Bool) : μ_TM [b] = [b, !b] := by simp

private lemma length_expandWord_thueMorse (x : List Bool) : (μ_TM x).length = 2 * x.length :=
  TauCeti.thueMorseMorphism.length_expandWord x

private lemma reverse_expandWord_thueMorse (z : List Bool) :
    (μ_TM z).reverse = μ_TM (bitCompl z.reverse) := by
  induction z with
  | nil => simp
  | cons c z ih =>
    simp only [reverse_cons, ih, bitCompl_def, map_append, map_cons, map_nil,
      TauCeti.UniformMorphism.expandWord_append, TauCeti.UniformMorphism.expandWord_cons,
      TauCeti.UniformMorphism.expandWord_nil, wordBlock_thueMorseMorphism, Bool.not_not,
      append_assoc, cons_append, nil_append]

private lemma getElem_expandWord_thueMorse_even (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (μ_TM x)[2 * j]'(by rw [length_expandWord_thueMorse]; omega) = x[j] := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih => cases j with
    | zero => simp
    | succ j => simpa [expandWord_thueMorse_cons, Nat.mul_succ] using ih (Nat.lt_of_succ_lt_succ hj)

private lemma getElem_expandWord_thueMorse_odd (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (μ_TM x)[2 * j + 1]'(by rw [length_expandWord_thueMorse]; omega) = !x[j] := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih => cases j with
    | zero => simp
    | succ j =>
      simpa [expandWord_thueMorse_cons, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using
        ih (Nat.lt_of_succ_lt_succ hj)

private lemma getElem?_expandWord_thueMorse_even (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (μ_TM x)[2 * j]? = some x[j] := by
  rw [getElem?_eq_getElem (by rw [length_expandWord_thueMorse]; omega),
    getElem_expandWord_thueMorse_even x hj]

private lemma getElem?_expandWord_thueMorse_odd (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (μ_TM x)[2 * j + 1]? = some (!x[j]) := by
  rw [getElem?_eq_getElem (by rw [length_expandWord_thueMorse]; omega),
    getElem_expandWord_thueMorse_odd x hj]

private lemma expandWord_thueMorse_injective : Function.Injective μ_TM := fun x y h ↦
  ext_getElem (by have := congrArg length h; simp only [length_expandWord_thueMorse] at this; omega)
    fun j hj1 hj2 ↦ Option.some.inj <| (getElem?_expandWord_thueMorse_even x hj1).symm.trans
      ((congrArg (·[2 * j]?) h).trans (getElem?_expandWord_thueMorse_even y hj2))

private lemma bitSum_expandWord_thueMorse (x : List Bool) : (μ_TM x).bitSum = x.length := by
  induction x with
  | nil => rw [TauCeti.UniformMorphism.expandWord_nil, bitSum_nil, length_nil]
  | cons b x ih =>
    rw [expandWord_thueMorse_cons, length_cons]
    cases b <;> simp only [Bool.not_false, Bool.not_true, bitSum_cons_false, bitSum_cons_true, ih]

private lemma not_isOverlapFreeWord_iff_exists_index {α : Type*} {z : List α} :
    ¬ IsOverlapFreeWord z ↔
      ∃ (s L : ℕ) (_ : 1 ≤ L) (hbound : s + 2 * L < z.length),
        ∀ (r : ℕ) (hr : r ≤ L), z[s + r]'(by omega) = z[s + L + r]'(by omega) := by
  refine ⟨fun hz ↦ ?_, fun ⟨s, L, hL, hbound, heq⟩ hz ↦ ?_⟩
  · rw [isOverlapFreeWord_iff] at hz; push Not at hz; rcases hz with ⟨u, ⟨p, q, hpq⟩, hov⟩
    rcases isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
    set L := u.length / 2; have hu_len : u.length = 2 * L + 1 := by omega
    have hbound : p.length + 2 * L < z.length := by
      have := congrArg length hpq; simp only [length_append] at this; omega
    refine ⟨p.length, L, by omega, hbound, fun r hr ↦ ?_⟩
    have hget : ∀ (k : ℕ) (hk : k < u.length), z[p.length + k]'(by omega) = u[k] := fun k hk ↦ by
      subst hpq; rw [getElem_append_left (by simp only [length_append]; omega),
        getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left]
    have hur : u[r]'(by omega) = u[L + r]'(by omega) := by
      have hr_take := congrArg (·[r]?) htd
      rw [show (u.length + 1) / 2 = L + 1 by omega, getElem?_take_of_lt (by omega),
        getElem?_drop, getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega)] at hr_take
      exact Option.some.inj hr_take
    have h2 : z[p.length + L + r]'(by omega) = u[L + r]'(by omega) := by
      simpa only [Nat.add_assoc] using hget (L + r) (by omega)
    rw [hget r (by omega), h2, hur]
  · let u := (z.drop s).take (2 * L + 1)
    have hu_len : u.length = 2 * L + 1 := by simp only [u, length_take, length_drop]; omega
    refine hz u ((take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix)
      (isWordOverlap_iff_take_eq_drop.mpr ⟨by omega, by omega, ?_⟩)
    rw [show (u.length + 1) / 2 = L + 1 by omega, show u.length / 2 = L by omega]
    refine ext_getElem (by simp only [length_take, length_drop, hu_len]; omega) fun r hr1 _ ↦ ?_
    have hrL : r ≤ L := by simp only [length_take, hu_len] at hr1; omega
    simp only [u, getElem_take, getElem_drop]; simpa only [Nat.add_assoc] using heq r hrL

private lemma not_isOverlapFreeWord_of_alt_five {w : List Bool} {s : ℕ} {c : Bool}
    (h0 : w[s]? = some c) (h1 : w[s + 1]? = some (!c)) (h2 : w[s + 2]? = some c)
    (h3 : w[s + 3]? = some (!c)) (h4 : w[s + 4]? = some c) : ¬ IsOverlapFreeWord w := by
  have hbound : s + 4 < w.length := by
    by_contra hge; rw [getElem?_eq_none (by omega)] at h4; cases h4
  refine not_isOverlapFreeWord_iff_exists_index.mpr ⟨s, 2, by omega, by omega, fun r hr ↦ ?_⟩
  have hget : ∀ (k : ℕ) (hk : k ≤ 4), w[s + k]? = some (if k % 2 = 0 then c else !c) →
      w[s + k]'(by omega) = if k % 2 = 0 then c else !c := fun k hk hwk ↦
    Option.some.inj ((getElem?_eq_getElem (by omega : s + k < w.length)).symm.trans hwk)
  have g0 := hget 0 (by omega) h0; have g1 := hget 1 (by omega) h1
  have g2 := hget 2 (by omega) h2; have g3 := hget 3 (by omega) h3; have g4 := hget 4 (by omega) h4
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hrc with rfl | rfl | rfl
  exacts [by simpa using g0.trans g2.symm, by simpa using g1.trans g3.symm,
    by simpa using g2.trans g4.symm]

/-- **Thue–Morse overlap preservation**: `TauCeti.thueMorseMorphism.expandWord x` is overlap-free
if and only if `x` is overlap-free. -/
theorem isOverlapFreeWord_expandWord_thueMorseMorphism_iff {x : List Bool} :
    IsOverlapFreeWord (TauCeti.thueMorseMorphism.expandWord x) ↔ IsOverlapFreeWord x := by
  constructor
  · contrapose; intro hx; rw [isOverlapFreeWord_iff] at hx; push Not at hx
    rcases hx with ⟨u, ⟨p, q, rfl⟩, a, w, rfl⟩; intro hμ
    have hexp : μ_TM (p ++ ([a] ++ w ++ [a] ++ w ++ [a]) ++ q) =
        μ_TM p ++ (([a] ++ ((!a) :: μ_TM w) ++ [a] ++ ((!a) :: μ_TM w) ++ [a]) ++ [!a]) ++
          μ_TM q := by
      simp only [TauCeti.UniformMorphism.expandWord_append, TauCeti.UniformMorphism.expandWord_cons,
        wordBlock_thueMorseMorphism, cons_append, nil_append, append_assoc]
    rw [hexp] at hμ
    exact hμ _ ⟨μ_TM p, [!a] ++ μ_TM q, by simp only [append_assoc]⟩ ⟨a, (!a) :: μ_TM w, rfl⟩
  · contrapose
    rw [not_isOverlapFreeWord_iff_exists_index, not_isOverlapFreeWord_iff_exists_index]
    rintro ⟨s, L, hL, hbound, heq⟩
    have hlenz : (μ_TM x).length = 2 * x.length := length_expandWord_thueMorse x
    have hadj : ∀ (m : ℕ) (hm : m < x.length),
        (μ_TM x)[2 * m + 1]'(by omega) = !(μ_TM x)[2 * m]'(by omega) := fun m hm ↦ by
      rw [getElem_expandWord_thueMorse_odd x hm, getElem_expandWord_thueMorse_even x hm]
    rcases Nat.mod_two_eq_zero_or_one L with hLeven | hLodd
    · set k := L / 2; have hL2k : L = 2 * k := by omega
      rcases Nat.mod_two_eq_zero_or_one s with hseven | hsodd
      · set i := s / 2; refine ⟨i, k, by omega, by omega, fun q hq ↦ ?_⟩
        simpa only [show s + 2 * q = 2 * (i + q) by omega,
          show s + L + 2 * q = 2 * (i + k + q) by omega,
          getElem_expandWord_thueMorse_even x (j := i + q) (by omega),
          getElem_expandWord_thueMorse_even x (j := i + k + q) (by omega)] using
          heq (2 * q) (by omega)
      · set i := s / 2; have hs2i : s = 2 * i + 1 := by omega
        have hodd_step : ∀ (r a b : ℕ) (hr : r ≤ L), s + r = 2 * a + 1 →
            s + L + r = 2 * b + 1 → ∀ (ha' : a < x.length) (hb' : b < x.length), x[a] = x[b] :=
          fun r a b hr ha hb ha' hb' ↦ by
            have h0 := heq r hr
            have f1 : (μ_TM x)[s + r]'(by omega) = !x[a] := by
              simpa only [ha] using getElem_expandWord_thueMorse_odd x ha'
            have f2 : (μ_TM x)[s + L + r]'(by omega) = !x[b] := by
              simpa only [hb] using getElem_expandWord_thueMorse_odd x hb'
            rw [f1, f2] at h0; exact Bool.not_inj h0
        refine ⟨i, k, by omega, by omega, fun q hq ↦ ?_⟩
        rcases eq_or_ne q 0 with rfl | hq0'
        · simpa using hodd_step 0 i (i + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rcases eq_or_lt_of_le hq with rfl | hqlt
          · simpa only [Nat.two_mul, Nat.add_assoc] using
              hodd_step L (i + k) (i + 2 * k) le_rfl (by omega) (by omega) (by omega) (by omega)
          · simpa only [show s + (2 * q - 1) = 2 * (i + q) by omega,
              show s + L + (2 * q - 1) = 2 * (i + k + q) by omega,
              getElem_expandWord_thueMorse_even x (j := i + q) (by omega),
              getElem_expandWord_thueMorse_even x (j := i + k + q) (by omega)] using
              heq (2 * q - 1) (by omega)
    · exfalso; let z := μ_TM x; have hzlen : z.length = 2 * x.length := hlenz
      have hstep : ∀ (j : ℕ) (_ : j < L), z[s + j + 1]'(by omega) = !z[s + j]'(by omega) := by
        intro j hj; rcases Nat.mod_two_eq_zero_or_one (s + j) with hev | hod
        · set m := (s + j) / 2
          have e1 := hadj m (by omega)
          have f1 : z[s + j]'(by omega) = (μ_TM x)[2 * m]'(by omega) := by
            congr 1; omega
          have f2 : z[s + j + 1]'(by omega) = (μ_TM x)[2 * m + 1]'(by omega) := by
            congr 1; omega
          rw [f1, f2]; exact e1
        · set m := (s + L + j) / 2
          have e1 := hadj m (by omega)
          have he1 : z[s + j]'(by omega) = z[s + L + j]'(by omega) := heq j (by omega)
          have he2 : z[s + j + 1]'(by omega) = z[s + L + (j + 1)]'(by omega) :=
            heq (j + 1) (by omega)
          have f1 : z[s + L + j]'(by omega) = (μ_TM x)[2 * m]'(by omega) := by
            congr 1; omega
          have f2 : z[s + L + (j + 1)]'(by omega) = (μ_TM x)[2 * m + 1]'(by omega) := by
            congr 1; omega
          rw [he2, f2, e1, ← f1, ← he1]
      have hiter : ∀ (j : ℕ) (hj : j ≤ L),
          z[s + j]'(by omega) = if j % 2 = 1 then !z[s]'(by omega) else z[s]'(by omega) := by
        intro j hj; induction j with
        | zero => simp
        | succ j ih =>
          change z[s + j + 1]'(by omega) = _; rw [hstep j (by omega), ih (by omega)]
          rcases Nat.mod_two_eq_zero_or_one j with hjpar | hjpar <;> simp [Nat.add_mod, hjpar]
      have hL_val := hiter L le_rfl; simp only [hLodd, ↓reduceIte] at hL_val
      have h0 : z[s]'(by omega) = z[s + L]'(by omega) := by simpa using heq 0 (by omega)
      rw [← h0] at hL_val; exact bool_ne_not _ hL_val

/-- Iterating `TauCeti.thueMorseMorphism.expandWord` any number of times preserves and reflects
overlap-freeness. -/
theorem isOverlapFreeWord_iterate_expandWord_thueMorseMorphism_iff {x : List Bool} (m : ℕ) :
    IsOverlapFreeWord (TauCeti.thueMorseMorphism.expandWord^[m] x) ↔ IsOverlapFreeWord x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, isOverlapFreeWord_expandWord_thueMorseMorphism_iff]

/-- **Thue's overlap-freeness theorem**: the infinite binary Thue–Morse sequence
`TauCeti.thueMorse` is overlap-free. -/
theorem isOverlapFreeInf_thueMorse : IsOverlapFreeInf TauCeti.thueMorse := by
  rw [isOverlapFreeInf_iff_forall_infPrefix]; intro n
  have hiter : IsOverlapFreeWord (TauCeti.thueMorseMorphism.iterWord false n) := by
    rw [TauCeti.UniformMorphism.iterWord_def,
      isOverlapFreeWord_iterate_expandWord_thueMorseMorphism_iff]
    exact isOverlapFreeWord_singleton false
  rw [TauCeti.isProlongable_thueMorseMorphism.iterWord_eq_map_range (by decide) n,
    TauCeti.fixedPoint_thueMorseMorphism, ← infPrefix_def] at hiter
  exact hiter.of_prefix (infPrefix_prefix_of_le Nat.lt_two_pow_self.le)

/-- Leading-letter overlap propagation: if `a :: x` contains an overlap, then
`(!a) :: TauCeti.thueMorseMorphism.expandWord x` contains an overlap. -/
theorem not_isOverlapFreeWord_cons_not_expandWord_thueMorseMorphism {a : Bool} {x : List Bool}
    (h : ¬ IsOverlapFreeWord (a :: x)) :
    ¬ IsOverlapFreeWord ((!a) :: TauCeti.thueMorseMorphism.expandWord x) := by
  rw [isOverlapFreeWord_iff] at h; push Not at h
  rcases h with ⟨u, ⟨p, q, hpq⟩, c, y, rfl⟩
  cases p with
  | cons d p' =>
    simp only [cons_append] at hpq
    have hx : ¬ IsOverlapFreeWord x := fun hx ↦ hx _ ⟨p', q, (cons.inj hpq).2⟩ ⟨c, y, rfl⟩
    exact fun hcons ↦ mt isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mp hx
      (hcons.of_suffix (suffix_cons (!a) _))
  | nil =>
    simp only [nil_append, cons_append] at hpq; obtain ⟨rfl, rfl⟩ := cons.inj hpq; intro hcons
    have hexp : (!c) :: μ_TM (y ++ [c] ++ y ++ [c] ++ q) =
        ([!c] ++ (μ_TM y ++ [c]) ++ [!c] ++ (μ_TM y ++ [c]) ++ [!c]) ++ μ_TM q := by
      simp only [TauCeti.UniformMorphism.expandWord_append, TauCeti.UniformMorphism.expandWord_cons,
        wordBlock_thueMorseMorphism, cons_append, nil_append, append_assoc]
    rw [hexp] at hcons; exact hcons _ (prefix_append _ _).isInfix ⟨!c, μ_TM y ++ [c], rfl⟩

/-- Contrapositive of `not_isOverlapFreeWord_cons_not_expandWord_thueMorseMorphism`. -/
theorem isOverlapFreeWord_cons_of_cons_not_expandWord_thueMorseMorphism {a : Bool} {x : List Bool}
    (h : IsOverlapFreeWord ((!a) :: TauCeti.thueMorseMorphism.expandWord x)) :
    IsOverlapFreeWord (a :: x) := by
  by_contra hnot; exact not_isOverlapFreeWord_cons_not_expandWord_thueMorseMorphism hnot h

/-- Trailing-letter overlap propagation: if `x ++ [a]` contains an overlap, then
`TauCeti.thueMorseMorphism.expandWord x ++ [a]` contains an overlap. -/
theorem not_isOverlapFreeWord_expandWord_thueMorseMorphism_append {a : Bool} {x : List Bool}
    (h : ¬ IsOverlapFreeWord (x ++ [a])) :
    ¬ IsOverlapFreeWord (TauCeti.thueMorseMorphism.expandWord x ++ [a]) := by
  have h1 : ¬ IsOverlapFreeWord ((!a) :: bitCompl x.reverse) := by
    simpa [reverse_append, bitCompl_cons] using
      mt isOverlapFreeWord_bitCompl_iff.mp (mt isOverlapFreeWord_reverse_iff.mp h)
  have h2 := not_isOverlapFreeWord_cons_not_expandWord_thueMorseMorphism h1
  rw [Bool.not_not, ← reverse_expandWord_thueMorse] at h2
  exact fun happ ↦ h2 (by simpa [reverse_append] using isOverlapFreeWord_reverse_iff.mpr happ)

/-- Contrapositive of `not_isOverlapFreeWord_expandWord_thueMorseMorphism_append`. -/
theorem isOverlapFreeWord_append_of_expandWord_thueMorseMorphism_append {a : Bool} {x : List Bool}
    (h : IsOverlapFreeWord (TauCeti.thueMorseMorphism.expandWord x ++ [a])) :
    IsOverlapFreeWord (x ++ [a]) := by
  by_contra hnot; exact not_isOverlapFreeWord_expandWord_thueMorseMorphism_append hnot h

/-- **Square lifting for the Thue–Morse morphism**: if `x ++ x = μ y`, then `x = μ t` and
`y = t ++ t` for some `t : List Bool`. -/
theorem exists_eq_expandWord_thueMorseMorphism_of_append_self {x y : List Bool}
    (h : x ++ x = TauCeti.thueMorseMorphism.expandWord y) :
    ∃ t : List Bool, x = TauCeti.thueMorseMorphism.expandWord t ∧ y = t ++ t := by
  have hbits : y.length = 2 * x.bitSum := by
    have hb := congrArg bitSum h; rw [bitSum_append, bitSum_expandWord_thueMorse] at hb; omega
  have hxlen : x.length = 2 * x.bitSum := by
    have hl := congrArg length h
    rw [length_append, length_expandWord_thueMorse, hbits] at hl; omega
  let t := y.take x.bitSum; let t' := y.drop x.bitSum
  have hy_eq : y = t ++ t' := (take_append_drop x.bitSum y).symm
  have hμt_len : (μ_TM t).length = x.length := by
    rw [length_expandWord_thueMorse, length_take_of_le (by omega), hxlen]
  have hsplit : x ++ x = μ_TM t ++ μ_TM t' := by
    rw [h, hy_eq, TauCeti.UniformMorphism.expandWord_append]
  obtain ⟨hx1, hx2⟩ := append_inj hsplit hμt_len.symm
  exact ⟨t, hx1, by rw [hy_eq, expandWord_thueMorse_injective (hx1.symm.trans hx2)]⟩

end ThueMorseMorphism

/-! ### 3. Restivo–Salemi factorization of overlap-free binary words -/

section RestivoSalemi

/-- The `5`-element Restivo–Salemi boundary word set `{[], [false], [true], [false, false],
[true, true]}`. -/
def restivoSalemiBoundary : Finset (List Bool) :=
  {[], [false], [true], [false, false], [true, true]}

lemma restivoSalemiBoundary_def :
    restivoSalemiBoundary = {[], [false], [true], [false, false], [true, true]} := rfl

@[simp, grind =] lemma mem_restivoSalemiBoundary {u : List Bool} :
    u ∈ restivoSalemiBoundary ↔
      u = [] ∨ u = [false] ∨ u = [true] ∨ u = [false, false] ∨ u = [true, true] := by
  simp only [restivoSalemiBoundary_def, Finset.mem_insert, Finset.mem_singleton]

private lemma length_le_two_of_mem_restivoSalemiBoundary {u : List Bool}
    (hu : u ∈ restivoSalemiBoundary) : u.length ≤ 2 := by
  rcases mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma singleton_mem_restivoSalemiBoundary (b : Bool) : [b] ∈ restivoSalemiBoundary := by
  cases b <;> simp

private lemma pair_mem_restivoSalemiBoundary (b : Bool) : [b, b] ∈ restivoSalemiBoundary := by
  cases b <;> simp

private lemma even_mem_restivoSalemiBoundary {u : List Bool} (hu : u ∈ restivoSalemiBoundary)
    (hev : u.length % 2 = 0) : u.bitSum % 2 = 0 ∧ (u = [] ∨ ∃ a, u = [a, a]) := by
  rcases mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;> simp at hev ⊢

private lemma odd_mem_restivoSalemiBoundary {u : List Bool} (hu : u ∈ restivoSalemiBoundary)
    (hod : u.length % 2 = 1) : ∃ a, u = [a] := by
  rcases mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;> simp at hod ⊢

private lemma nil_pair_of_mem_restivoSalemiBoundary {u₁ u₂ : List Bool}
    (hu₁ : u₁ ∈ restivoSalemiBoundary) (hu₂ : u₂ ∈ restivoSalemiBoundary)
    (hpar : u₁.length % 2 = u₂.length % 2) (hne : u₁.length ≠ u₂.length) :
    (u₁ = [] ∧ ∃ a, u₂ = [a, a]) ∨ (u₂ = [] ∧ ∃ a, u₁ = [a, a]) := by
  rcases mem_restivoSalemiBoundary.mp hu₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_restivoSalemiBoundary.mp hu₂ with rfl | rfl | rfl | rfl | rfl <;> simp at hpar hne ⊢

private lemma not_isOverlapFreeWord_triple (a : Bool) : ¬ IsOverlapFreeWord [a, a, a] :=
  fun h ↦ h [a, a, a] (infix_refl _) ⟨a, [], rfl⟩

private lemma not_isOverlapFreeWord_two_blocks_tail (a d e : Bool) :
    ¬ IsOverlapFreeWord (μ_TM [d, e] ++ [a, a, !a]) := by
  rw [expandWord_thueMorse_cons, expandWord_thueMorse_singleton]
  cases a <;> cases d <;> cases e <;> decide

private lemma restivoSalemi_short_rebalance :
    ∀ u ∈ restivoSalemiBoundary, ∀ y ∈ ({[], [false], [true]} : Finset (List Bool)), ∀ a : Bool,
      IsOverlapFreeWord (u ++ tmFlat y ++ [a, a, !a]) →
      ∃ u' ∈ restivoSalemiBoundary,
        ∃ y' ∈ (Finset.Icc 1 3).biUnion (wordsOfLength Bool),
          u ++ tmFlat y ++ [a, a, !a] = u' ++ tmFlat y' := by decide

/-- **Restivo–Salemi factorization (existence)**: every overlap-free binary word `w` admits
boundary words `u, v ∈ restivoSalemiBoundary` and an overlap-free binary word `y` such that
`w = u ++ TauCeti.thueMorseMorphism.expandWord y ++ v`. -/
theorem exists_restivoSalemi_factorization {w : List Bool} (hw : IsOverlapFreeWord w) :
    ∃ u ∈ restivoSalemiBoundary, ∃ v ∈ restivoSalemiBoundary, ∃ y : List Bool,
      IsOverlapFreeWord y ∧ w = u ++ TauCeti.thueMorseMorphism.expandWord y ++ v := by
  let HasRS (z : List Bool) : Prop :=
    ∃ u ∈ restivoSalemiBoundary, ∃ v ∈ restivoSalemiBoundary, ∃ y : List Bool, z = u ++ μ_TM y ++ v
  suffices hraw : HasRS w by
    rcases hraw with ⟨u, hu, v, hv, y, rfl⟩
    exact ⟨u, hu, v, hv, y,
      isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mp (hw.of_infix ⟨u, v, rfl⟩), rfl⟩
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by simp, [], by simp, [], by simp⟩
  | append_singleton w c ih =>
    obtain ⟨u, hu, v, hv, y, rfl⟩ := ih (hw.of_prefix (prefix_append w [c]))
    have hsingle : ∀ a : Bool, v = [a] → HasRS ((u ++ μ_TM y ++ [a]) ++ [c]) := fun a _ ↦ by
      by_cases hca : c = a
      · subst hca
        exact ⟨u, hu, [c, c], pair_mem_restivoSalemiBoundary c, y, by simp [append_assoc]⟩
      · obtain rfl : c = !a := by cases a <;> cases c <;> simp_all
        exact ⟨u, hu, [], by simp, y ++ [a], by simp [append_assoc]⟩
    have hpair : ∀ a : Bool, v = [a, a] → HasRS ((u ++ μ_TM y ++ [a, a]) ++ [c]) := by
      intro a hv_eq; subst hv_eq
      by_cases hca : c = a
      · subst hca; exact False.elim (not_isOverlapFreeWord_triple c
          (hw.of_suffix ⟨u ++ μ_TM y, by simp [append_assoc]⟩))
      · obtain rfl : c = !a := by cases a <;> cases c <;> simp_all
        have hw' : IsOverlapFreeWord (u ++ μ_TM y ++ [a, a, !a]) :=
          by simpa only [append_assoc, cons_append, nil_append] using hw
        have hshort : y ∈ ({[], [false], [true]} : Finset (List Bool)) →
            HasRS ((u ++ μ_TM y ++ [a, a]) ++ [!a]) := fun hy_mem ↦ by
          rw [expandWord_eq_tmFlat] at hw'
          obtain ⟨u', hu', y', _, heq⟩ := restivoSalemi_short_rebalance u hu y hy_mem a hw'
          exact ⟨u', hu', [], by simp, y', by
            simpa only [expandWord_eq_tmFlat, append_nil, append_assoc, cons_append, nil_append]
              using heq⟩
        induction y using List.reverseRecOn with
        | nil => exact hshort (by simp)
        | append_singleton y₁ e _ => induction y₁ using List.reverseRecOn with
          | nil => exact hshort (by cases e <;> simp)
          | append_singleton y₀ d _ =>
            have hinf : μ_TM [d, e] ++ [a, a, !a] <:+:
                u ++ μ_TM (y₀ ++ [d] ++ [e]) ++ [a, a, !a] :=
              ⟨u ++ μ_TM y₀, [], by
                simp only [TauCeti.UniformMorphism.expandWord_append,
                  TauCeti.UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism,
                  cons_append, nil_append, append_nil, append_assoc]⟩
            exact False.elim (not_isOverlapFreeWord_two_blocks_tail a d e (hw'.of_infix hinf))
    rcases mem_restivoSalemiBoundary.mp hv with rfl | rfl | rfl | rfl | rfl
    exacts [⟨u, hu, [c], singleton_mem_restivoSalemiBoundary c, y, by simp⟩,
      hsingle false rfl, hsingle true rfl, hpair false rfl, hpair true rfl]

private lemma getElem?_mid_expandWord (u y v : List Bool) {j : ℕ} (hj : j < 2 * y.length) :
    (u ++ μ_TM y ++ v)[u.length + j]? = (μ_TM y)[j]? := by
  have h1 : u.length + j < (u ++ μ_TM y).length := by
    rw [length_append, length_expandWord_thueMorse]; omega
  rw [getElem?_append_left h1, getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private lemma getElem?_mid_block (u y v : List Bool) {k : ℕ} (hk : k < y.length) :
    (u ++ μ_TM y ++ v)[u.length + 2 * k]? = some y[k] ∧
      (u ++ μ_TM y ++ v)[u.length + (2 * k + 1)]? = some (!y[k]) :=
  ⟨(getElem?_mid_expandWord u y v (by omega)).trans (getElem?_expandWord_thueMorse_even y hk),
   (getElem?_mid_expandWord u y v (by omega)).trans (getElem?_expandWord_thueMorse_odd y hk)⟩

private lemma false_of_even_and_odd_restivoSalemi {w u₁ v₁ y₁ v₂ y₂ : List Bool} {b : Bool}
    (hw : IsOverlapFreeWord w) (hlen : 7 ≤ w.length)
    (hu₁ : u₁ ∈ restivoSalemiBoundary) (hu₁_even : u₁.length % 2 = 0)
    (hv₁ : v₁ ∈ restivoSalemiBoundary) (hv₂ : v₂ ∈ restivoSalemiBoundary)
    (h₁ : w = u₁ ++ μ_TM y₁ ++ v₁) (h₂ : w = [b] ++ μ_TM y₂ ++ v₂) : False := by
  have := length_le_two_of_mem_restivoSalemiBoundary hv₁
  have := length_le_two_of_mem_restivoSalemiBoundary hv₂
  have := length_le_two_of_mem_restivoSalemiBoundary hu₁
  have hleft₁ : 6 ≤ u₁.length + 2 * y₁.length := by
    have := congrArg length h₁
    simp only [length_append, length_expandWord_thueMorse] at this; omega
  have hy₂_ge : 2 ≤ y₂.length := by
    have := congrArg length h₂
    simp only [length_append, length_singleton, length_expandWord_thueMorse] at this; omega
  set q := 1 - u₁.length / 2; have hq : u₁.length + 2 * q = 2 ∧ q + 1 < y₁.length := by omega
  obtain ⟨b10, b11⟩ := getElem?_mid_block [b] y₂ v₂ (k := 0) (by omega)
  obtain ⟨b20, b21⟩ := getElem?_mid_block [b] y₂ v₂ (k := 1) (by omega)
  obtain ⟨a10, a11⟩ := getElem?_mid_block u₁ y₁ v₁ (k := q) (by omega)
  obtain ⟨a20, a21⟩ := getElem?_mid_block u₁ y₁ v₁ (k := q + 1) (by omega)
  rw [← h₂] at b10 b11 b20 b21; rw [← h₁] at a10 a11 a20 a21
  have hy₁q : y₁[q]'(by omega) = !y₂[0]'(by omega) :=
    Option.some.inj ((by simpa [hq.1] using a10 : w[2]? = _).symm.trans b11)
  have g3 : w[3]? = some (y₂[0]'(by omega)) := by
    simpa [show u₁.length + (2 * q + 1) = 3 by omega, hy₁q] using a11
  have hy₂1 : y₂[1]'(by omega) = y₂[0]'(by omega) :=
    Option.some.inj ((by simpa using b20 : w[3]? = _).symm.trans g3)
  have g4 : w[4]? = some (!y₂[0]'(by omega)) := by simpa [hy₂1] using b21
  have hy₁q1 : y₁[q + 1]'(by omega) = !y₂[0]'(by omega) :=
    Option.some.inj ((by simpa [show u₁.length + 2 * (q + 1) = 4 by omega] using a20 :
      w[4]? = _).symm.trans g4)
  exact not_isOverlapFreeWord_of_alt_five b10 b11 g3 g4
    (by simpa [show u₁.length + (2 * (q + 1) + 1) = 5 by omega, hy₁q1] using a21) hw

/-- **Restivo–Salemi factorization (uniqueness for length `≥ 7`)**: for any overlap-free binary
word `w` with `7 ≤ w.length`, the triple `(u, y, v)` in `w = u ++ μ y ++ v` with
`u, v ∈ restivoSalemiBoundary` is unique. -/
theorem restivoSalemi_factorization_unique {w u₁ v₁ y₁ u₂ v₂ y₂ : List Bool}
    (hw : IsOverlapFreeWord w) (hlen : 7 ≤ w.length)
    (hu₁ : u₁ ∈ restivoSalemiBoundary) (hv₁ : v₁ ∈ restivoSalemiBoundary)
    (hu₂ : u₂ ∈ restivoSalemiBoundary) (hv₂ : v₂ ∈ restivoSalemiBoundary)
    (h₁ : w = u₁ ++ TauCeti.thueMorseMorphism.expandWord y₁ ++ v₁)
    (h₂ : w = u₂ ++ TauCeti.thueMorseMorphism.expandWord y₂ ++ v₂) :
    u₁ = u₂ ∧ y₁ = y₂ ∧ v₁ = v₂ := by
  have hpar_u : u₁.length % 2 = u₂.length % 2 := by
    by_contra hne; rcases Nat.mod_two_eq_zero_or_one u₁.length with he1 | ho1
    · obtain ⟨b, rfl⟩ := odd_mem_restivoSalemiBoundary hu₂ (by omega)
      exact false_of_even_and_odd_restivoSalemi hw hlen hu₁ he1 hv₁ hv₂ h₁ h₂
    · obtain ⟨b, rfl⟩ := odd_mem_restivoSalemiBoundary hu₁ ho1
      exact false_of_even_and_odd_restivoSalemi hw hlen hu₂ (by omega) hv₂ hv₁ h₂ h₁
  have hno_nil_aa : ∀ (v' y' tail : List Bool) (a : Bool),
      v' ∈ restivoSalemiBoundary → w = [] ++ μ_TM y' ++ v' → w = [a, a] ++ tail → False :=
      fun v' y' tail a hv' hw_nil hw_aa ↦ by
    have := length_le_two_of_mem_restivoSalemiBoundary hv'
    have hy'_pos : 1 ≤ y'.length := by
      have := congrArg length hw_nil
      simp only [nil_append, length_append, length_expandWord_thueMorse] at this; omega
    obtain ⟨g0, g1⟩ := getElem?_mid_block [] y' v' (k := 0) hy'_pos; rw [← hw_nil] at g0 g1
    have heq0 : y'[0]'hy'_pos = a := Option.some.inj (g0.symm.trans (by rw [hw_aa]; rfl))
    have heq1 : (!y'[0]'hy'_pos) = a := Option.some.inj (g1.symm.trans (by rw [hw_aa]; rfl))
    rw [heq0] at heq1; exact bool_ne_not a heq1.symm
  have hu_len_eq : u₁.length = u₂.length := by
    by_contra hne; rcases nil_pair_of_mem_restivoSalemiBoundary hu₁ hu₂ hpar_u hne with
      ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩
    exacts [hno_nil_aa v₁ y₁ _ a hv₁ h₁ (by rw [h₂, append_assoc]),
      hno_nil_aa v₂ y₂ _ a hv₂ h₂ (by rw [h₁, append_assoc])]
  obtain ⟨rfl, htail⟩ := append_inj (by simpa only [append_assoc] using h₁.symm.trans h₂) hu_len_eq
  have hv_par : v₁.length % 2 = v₂.length % 2 := by
    have := congrArg length htail
    simp only [length_append, length_expandWord_thueMorse] at this; omega
  have hv_len_eq : v₁.length = v₂.length := by
    by_contra hne
    have hno_aa : ∀ (z₁ z₂ : List Bool) (a : Bool), μ_TM z₁ = μ_TM z₂ ++ [a, a] → False := by
      intro z₁ z₂ a hz; induction z₁ using List.reverseRecOn with
      | nil => simp at hz
      | append_singleton z₁' c _ =>
        rw [TauCeti.UniformMorphism.expandWord_append, expandWord_thueMorse_singleton] at hz
        obtain ⟨_, hblock⟩ := append_inj' hz rfl
        injection hblock with hc1 hc2; injection hc2 with hc2' _
        rw [hc1] at hc2'; exact bool_ne_not a hc2'.symm
    rcases nil_pair_of_mem_restivoSalemiBoundary hv₁ hv₂ hv_par hne with
      ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩
    exacts [hno_aa y₁ y₂ a (by simpa using htail), hno_aa y₂ y₁ a (by simpa using htail.symm)]
  obtain ⟨hμ_eq, rfl⟩ := append_inj' htail hv_len_eq
  exact ⟨rfl, expandWord_thueMorse_injective hμ_eq, rfl⟩

end RestivoSalemi

/-! ### 4. Thue / Shelton–Soni characterization of overlap-free binary squares -/

section SheltonSoni

/-- The `4`-element base set `{00, 11, 010010, 101101}` generating all overlap-free binary squares
under iteration of `TauCeti.thueMorseMorphism.expandWord` and cyclic rotation. -/
def baseOverlapFreeSquares : Finset (List Bool) :=
  {[false, false], [true, true],
   [false, true, false, false, true, false], [true, false, true, true, false, true]}

lemma baseOverlapFreeSquares_def :
    baseOverlapFreeSquares =
      {[false, false], [true, true],
       [false, true, false, false, true, false], [true, false, true, true, false, true]} := rfl

@[simp, grind =] lemma mem_baseOverlapFreeSquares {x : List Bool} :
    x ∈ baseOverlapFreeSquares ↔
      x = [false, false] ∨ x = [true, true] ∨
        x = [false, true, false, false, true, false] ∨
        x = [true, false, true, true, false, true] := by
  simp only [baseOverlapFreeSquares_def, Finset.mem_insert, Finset.mem_singleton]

private lemma append_self_rotate {α : Type*} (s : List α) (n : ℕ) :
    (s ++ s).rotate n = s.rotate n ++ s.rotate n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => cases s with
    | nil => simp
    | cons a t =>
      rw [show (a :: t ++ a :: t).rotate (n + 1) = ((t ++ [a]) ++ (t ++ [a])).rotate n by
        rw [cons_append, rotate_cons_succ]; simp only [cons_append, nil_append, append_assoc],
        ih (t ++ [a]), rotate_cons_succ]

private lemma IsWordSquare.rotate {α : Type*} {z : List α} (hz : IsWordSquare z) (n : ℕ) :
    IsWordSquare (z.rotate n) := by
  rcases hz with ⟨s, hs, rfl⟩; exact ⟨s.rotate n, by simpa using hs, append_self_rotate s n⟩

private lemma IsWordSquare.expandWord_thueMorse {z : List Bool} (hz : IsWordSquare z) :
    IsWordSquare (μ_TM z) := by
  rcases hz with ⟨s, hs, rfl⟩; have := length_pos_of_ne_nil hs
  exact ⟨μ_TM s, ne_nil_of_length_pos (by rw [length_expandWord_thueMorse]; omega),
    TauCeti.UniformMorphism.expandWord_append _ _ _⟩

private lemma isWordSquare_iterate_expandWord_of_mem_base {x : List Bool}
    (hx : x ∈ baseOverlapFreeSquares) (i : ℕ) : IsWordSquare (μ_TM^[i] x) := by
  have hx_sq : IsWordSquare x := by
    rcases mem_baseOverlapFreeSquares.mp hx with rfl | rfl | rfl | rfl
    exacts [⟨[false], by decide, rfl⟩, ⟨[true], by decide, rfl⟩,
      ⟨[false, true, false], by decide, rfl⟩, ⟨[true, false, true], by decide, rfl⟩]
  induction i with | zero => exact hx_sq | succ i ih =>
    rw [Function.iterate_succ_apply']; exact ih.expandWord_thueMorse

private lemma expandWord_thueMorse_rotate_two_mul (z : List Bool) (k : ℕ) :
    (μ_TM z).rotate (2 * k) = μ_TM (z.rotate k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => cases z with
    | nil => simp
    | cons a t =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, expandWord_thueMorse_cons,
        rotate_cons_succ, cons_append, rotate_cons_succ, rotate_cons_succ, ← ih (t ++ [a])]
      congr 1; simp only [TauCeti.UniformMorphism.expandWord_append,
        TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_nil,
        wordBlock_thueMorseMorphism, append_assoc, cons_append, nil_append]

private lemma expandWord_thueMorse_isRotated {z₁ z₂ : List Bool} (h : z₁ ~r z₂) :
    μ_TM z₁ ~r μ_TM z₂ := by
  rcases h with ⟨k, rfl⟩; exact ⟨2 * k, expandWord_thueMorse_rotate_two_mul z₁ k⟩

private lemma isOverlapFreeWord_base_rotate :
    ∀ x ∈ baseOverlapFreeSquares, ∀ m ∈ Finset.range x.length, IsOverlapFreeWord (x.rotate m) := by
  decide

private lemma isOverlapFreeWord_rotate_iterate_of_mem_base {x : List Bool}
    (hx : x ∈ baseOverlapFreeSquares) (i n : ℕ) : IsOverlapFreeWord ((μ_TM^[i] x).rotate n) := by
  induction i generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply]; rw [← rotate_mod]
    have hpos := length_pos_of_ne_nil (isWordSquare_iterate_expandWord_of_mem_base hx 0).ne_nil
    exact isOverlapFreeWord_base_rotate x hx (n % x.length)
      (Finset.mem_range.mpr (Nat.mod_lt n hpos))
  | succ i ih =>
    rw [Function.iterate_succ_apply']; let z := μ_TM^[i] x
    have hz_ne : z ≠ [] := (isWordSquare_iterate_expandWord_of_mem_base hx i).ne_nil
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · rw [show n = 2 * (n / 2) by omega, expandWord_thueMorse_rotate_two_mul]
      exact isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mpr (ih (n / 2))
    · set k := n / 2
      obtain ⟨a, t, hzk⟩ := exists_cons_of_ne_nil (mt rotate_eq_nil_iff.mp hz_ne : z.rotate k ≠ [])
      have hzk1 : z.rotate (k + 1) = t ++ [a] := by
        rw [← rotate_rotate, hzk, rotate_cons_succ, rotate_zero]
      rw [show (μ_TM z).rotate n = ((!a) :: μ_TM t) ++ [a] by
        rw [show n = 2 * k + 1 by omega, ← rotate_rotate, expandWord_thueMorse_rotate_two_mul, hzk,
          expandWord_thueMorse_cons, rotate_cons_succ, rotate_zero]]
      rintro u ⟨p, q, hpq⟩ hov; cases p with
      | cons b p' =>
        simp only [cons_append] at hpq
        have hpref : μ_TM t ++ [a] <+: μ_TM (z.rotate (k + 1)) := by
          rw [hzk1, TauCeti.UniformMorphism.expandWord_append, expandWord_thueMorse_singleton]
          exact ⟨[!a], by simp only [append_assoc, singleton_append]⟩
        exact (isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mpr (ih (k + 1))).of_prefix
          hpref u ⟨p', q, (cons.inj hpq).2⟩ hov
      | nil => induction q using List.reverseRecOn with
        | nil =>
          simp only [nil_append, append_nil] at hpq
          have hev_len : Even (((!a) :: μ_TM t) ++ [a]).length := by
            simp only [length_append, length_cons, length_nil, length_expandWord_thueMorse]
            exact ⟨t.length + 1, by omega⟩
          rw [← hpq] at hev_len; exact (Nat.not_odd_iff_even.mpr hev_len) hov.odd_length
        | append_singleton q' d _ =>
          simp only [nil_append] at hpq
          rw [show u ++ (q' ++ [d]) = (u ++ q') ++ [d] by rw [append_assoc]] at hpq
          obtain ⟨hu_left, _⟩ := append_inj' hpq rfl
          have hsuf : (!a) :: μ_TM t <:+ μ_TM (z.rotate k) := by
            rw [hzk, expandWord_thueMorse_cons]; exact suffix_cons a _
          exact (isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mpr (ih k)).of_suffix
            hsuf u ⟨[], q', by simpa using hu_left⟩ hov

private lemma shelton_soni_short_fin :
    ∀ m ∈ Finset.Icc 1 3, ∀ s ∈ wordsOfLength Bool m, IsOverlapFreeWord (s ++ s) →
      ∃ x ∈ baseOverlapFreeSquares, ∃ i ∈ Finset.range 2,
        ∃ k ∈ Finset.range 6, (tmFlat^[i] x).rotate k = s ++ s := by decide

private lemma shelton_soni_short {s : List Bool} (hs : s ≠ []) (hlen : s.length ≤ 3)
    (hovf : IsOverlapFreeWord (s ++ s)) :
    ∃ x ∈ baseOverlapFreeSquares, ∃ i : ℕ, μ_TM^[i] x ~r (s ++ s) := by
  have hm : s.length ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨length_pos_of_ne_nil hs, hlen⟩
  obtain ⟨x, hx, i, _, k, _, hrot⟩ :=
    shelton_soni_short_fin s.length hm s (mem_wordsOfLength.mpr rfl) hovf
  exact ⟨x, hx, i, k, by rwa [iterate_expandWord_eq_tmFlat]⟩

private lemma getElem?_square_shift (s : List Bool) {k : ℕ} (hk : k < s.length) :
    (s ++ s)[k]? = (s ++ s)[s.length + k]? := by
  rw [getElem?_append_left hk, getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private lemma false_of_shifted_square_blocks {s y : List Bool} {p m : ℕ} {a : Bool}
    (hp1 : p ≤ 1) (hm2 : 2 ≤ m) (hym : y.length = 2 * m) (hslen : s.length = 2 * m + 1)
    (hovf : IsOverlapFreeWord (s ++ s)) (hwp : (s ++ s)[p]? = some a)
    (hmid : ∀ (j : ℕ) (_ : j < 4 * m), (s ++ s)[p + 1 + j]? = (μ_TM y)[j]?) : False := by
  have hev : ∀ (i : ℕ) (hi : i < 2 * m), (s ++ s)[p + 1 + 2 * i]? = some y[i] := fun i hi ↦
    (hmid (2 * i) (by omega)).trans (getElem?_expandWord_thueMorse_even y (by omega))
  have hod : ∀ (i : ℕ) (hi : i < 2 * m), (s ++ s)[p + 1 + (2 * i + 1)]? = some (!y[i]) :=
    fun i hi ↦ (hmid (2 * i + 1) (by omega)).trans (getElem?_expandWord_thueMorse_odd y (by omega))
  have hstep : ∀ k (hk : k < 4) b, (s ++ s)[p + k]? = some b →
      (s ++ s)[p + 1 + 2 * m + k]? = some b := fun k hk b hpk ↦ by
    rw [show p + 1 + 2 * m + k = s.length + (p + k) by omega,
      ← getElem?_square_shift s (k := p + k) (by omega), hpk]
  have hym_val : y[m]'(by omega) = a := Option.some.inj <|
    (hev m (by omega)).symm.trans (by simpa using hstep 0 (by omega) a hwp)
  have hy0_val : y[0]'(by omega) = !a := by
    have q1 := hstep 1 (by omega) (y[0]'(by omega)) (by simpa using hev 0 (by omega))
    rw [show p + 1 + 2 * m + 1 = p + 1 + (2 * m + 1) by omega, hod m (by omega), hym_val] at q1
    exact (Option.some.inj q1).symm
  have hym1_val : y[m + 1]'(by omega) = a := by
    have q2 := hstep 2 (by omega) a (by simpa [hy0_val] using hod 0 (by omega))
    rw [show p + 1 + 2 * m + 2 = p + 1 + 2 * (m + 1) by omega, hev (m + 1) (by omega)] at q2
    exact Option.some.inj q2
  have hy1_val : y[1]'(by omega) = !a := by
    have q3 := hstep 3 (by omega) (y[1]'(by omega)) (by simpa using hev 1 (by omega))
    rw [show p + 1 + 2 * m + 3 = p + 1 + (2 * (m + 1) + 1) by omega, hod (m + 1) (by omega),
      hym1_val] at q3
    exact (Option.some.inj q3).symm
  exact not_isOverlapFreeWord_of_alt_five (w := s ++ s) (s := p) (c := a) hwp
    (by simpa [hy0_val] using hev 0 (by omega))
    (by simpa [hy0_val, show p + 2 = p + 1 + (2 * 0 + 1) by omega] using hod 0 (by omega))
    (by simpa [hy1_val, show p + 3 = p + 1 + 2 * 1 by omega] using hev 1 (by omega))
    (by simpa [hy1_val, show p + 4 = p + 1 + (2 * 1 + 1) by omega] using hod 1 (by omega)) hovf

private lemma false_of_square_eq_pair_append_expandWord {s y : List Bool} {a : Bool}
    (hs4 : 4 ≤ s.length) (hy_even : y.length % 2 = 0) (hovf : IsOverlapFreeWord (s ++ s))
    (hw_eq : s ++ s = [a, a] ++ μ_TM y) : False := by
  set m := y.length / 2; have hym : y.length = 2 * m := by omega
  have hslen : s.length = 2 * m + 1 := by
    have := congrArg length hw_eq
    simp only [length_append, length_cons, length_nil, length_expandWord_thueMorse] at this; omega
  exact false_of_shifted_square_blocks le_rfl (by omega) hym hslen hovf (by rw [hw_eq]; rfl)
    fun j hj ↦ by simpa [hw_eq] using getElem?_mid_expandWord [a, a] y [] (j := j) (by omega)

/-- **Thue / Shelton–Soni characterization of overlap-free binary squares**: a binary word `w` is
both overlap-free and a square if and only if `w` is a cyclic rotation of
`TauCeti.thueMorseMorphism.expandWord^[i] x` for some `x ∈ baseOverlapFreeSquares` and `i : ℕ`. -/
theorem isOverlapFreeWord_and_isWordSquare_iff {w : List Bool} :
    (IsOverlapFreeWord w ∧ IsWordSquare w) ↔
      ∃ x ∈ baseOverlapFreeSquares, ∃ i : ℕ,
        TauCeti.thueMorseMorphism.expandWord^[i] x ~r w := by
  refine ⟨?_, fun ⟨x, hx, i, hrot⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hovf, s, hs, rfl⟩
    suffices hmain : ∀ (n : ℕ) (s : List Bool), s.length = n → s ≠ [] → IsOverlapFreeWord (s ++ s) →
        ∃ x ∈ baseOverlapFreeSquares, ∃ i : ℕ, μ_TM^[i] x ~r (s ++ s) from
      hmain s.length s rfl hs hovf
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s rfl hs hovf; by_cases hs3 : s.length ≤ 3
      · exact shelton_soni_short hs hs3 hovf
      · have hs4 : 4 ≤ s.length := by omega
        obtain ⟨u, hu, v, hv, y, hy_ovf, hw_eq⟩ := exists_restivoSalemi_factorization hovf
        have hpar_uv : u.length % 2 = v.length % 2 := by
          have := congrArg length hw_eq
          simp only [length_append, length_expandWord_thueMorse] at this; omega
        rcases Nat.mod_two_eq_zero_or_one u.length with hu_even | hu_odd
        · obtain ⟨hu_bs, hu_cases⟩ := even_mem_restivoSalemiBoundary hu hu_even
          obtain ⟨hv_bs, hv_cases⟩ := even_mem_restivoSalemiBoundary hv (hpar_uv.symm.trans hu_even)
          have hy_even : y.length % 2 = 0 := by
            have hb := congrArg bitSum hw_eq
            simp only [bitSum_append, bitSum_expandWord_thueMorse] at hb; omega
          rcases hu_cases with rfl | ⟨a, rfl⟩
          · rcases hv_cases with rfl | ⟨b, rfl⟩
            · simp only [nil_append, append_nil] at hw_eq
              obtain ⟨t, rfl, rfl⟩ := exists_eq_expandWord_thueMorseMorphism_of_append_self hw_eq
              have ht_ne : t ≠ [] := fun hnil ↦ by subst hnil; simp at hs
              have ht_lt : t.length < (μ_TM t).length := by
                rw [length_expandWord_thueMorse]; have := length_pos_of_ne_nil ht_ne; omega
              obtain ⟨x, hx, i, hrot⟩ := ih t.length ht_lt t rfl ht_ne hy_ovf
              refine ⟨x, hx, i + 1, ?_⟩; rw [Function.iterate_succ_apply']
              simpa only [TauCeti.UniformMorphism.expandWord_append] using
                expandWord_thueMorse_isRotated hrot
            · exfalso
              have hrev_sq : s.reverse ++ s.reverse = [b, b] ++ μ_TM (bitCompl y.reverse) := by
                rw [← reverse_expandWord_thueMorse]
                simpa only [reverse_append, reverse_cons, reverse_nil, nil_append, cons_append,
                  append_assoc] using congrArg reverse hw_eq
              exact false_of_square_eq_pair_append_expandWord (by simpa using hs4)
                (by simpa [length_bitCompl] using hy_even)
                (by simpa [← reverse_append] using isOverlapFreeWord_reverse_iff.mpr hovf) hrev_sq
          · rcases hv_cases with rfl | ⟨b, rfl⟩
            · exact False.elim (false_of_square_eq_pair_append_expandWord hs4 hy_even hovf
                (by simpa using hw_eq))
            · exfalso; set m := y.length / 2; have hym : y.length = 2 * m := by omega
              have hslen : s.length = 2 * m + 2 := by
                have := congrArg length hw_eq
                simp only [length_append, length_cons, length_nil, length_expandWord_thueMorse]
                  at this; omega
              obtain ⟨hr0, hr1⟩ := getElem?_mid_block [a, a] y [b, b] (k := m) (by omega)
              rw [← hw_eq] at hr0 hr1
              have p0 : (s ++ s)[2 + 2 * m]? = some a := by
                rw [show 2 + 2 * m = s.length + 0 by omega,
                  ← getElem?_square_shift s (k := 0) (by omega), hw_eq]; rfl
              have p1 : (s ++ s)[2 + (2 * m + 1)]? = some a := by
                rw [show 2 + (2 * m + 1) = s.length + 1 by omega,
                  ← getElem?_square_shift s (k := 1) (by omega), hw_eq]; rfl
              have hy0 := Option.some.inj (p0.symm.trans hr0)
              have hy1 := Option.some.inj (p1.symm.trans hr1)
              rw [← hy0] at hy1; exact bool_ne_not a hy1
        · obtain ⟨a, rfl⟩ := odd_mem_restivoSalemiBoundary hu hu_odd
          obtain ⟨b, rfl⟩ := odd_mem_restivoSalemiBoundary hv (hpar_uv.symm.trans hu_odd)
          by_cases hab : b = a
          · subst hab; exfalso
            have hy_even : y.length % 2 = 0 := by
              have hb := congrArg bitSum hw_eq
              simp only [bitSum_append, bitSum_expandWord_thueMorse] at hb; omega
            set m := y.length / 2; have hym : y.length = 2 * m := by omega
            have hslen : s.length = 2 * m + 1 := by
              have := congrArg length hw_eq
              simp only [length_append, length_singleton, length_expandWord_thueMorse] at this
              omega
            exact false_of_shifted_square_blocks (p := 0) (by omega) (by omega) hym hslen hovf
              (by rw [hw_eq]; rfl) fun j hj ↦ by
                simpa [hw_eq] using getElem?_mid_expandWord [b] y [b] (j := j) (by omega)
          · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
            have hy_app_ovf : IsOverlapFreeWord (y ++ [!a]) :=
              isOverlapFreeWord_append_of_expandWord_thueMorseMorphism_append
                (hovf.of_suffix ⟨[a], by simpa only [append_assoc] using hw_eq.symm⟩)
            have hrot1 : s.rotate 1 ++ s.rotate 1 = μ_TM (y ++ [!a]) := by
              rw [← append_self_rotate, hw_eq]
              simp only [cons_append, nil_append, rotate_cons_succ, rotate_zero,
                TauCeti.UniformMorphism.expandWord_append, TauCeti.UniformMorphism.expandWord_cons,
                TauCeti.UniformMorphism.expandWord_nil, wordBlock_thueMorseMorphism,
                Bool.not_not, append_assoc]
            obtain ⟨t, hs_rot_eq, hy_t⟩ :=
              exists_eq_expandWord_thueMorseMorphism_of_append_self hrot1
            have ht_ne : t ≠ [] := fun hnil ↦ by
              subst hnil
              simp only [TauCeti.UniformMorphism.expandWord_nil, rotate_eq_nil_iff] at hs_rot_eq
              exact hs hs_rot_eq
            have ht_lt : t.length < s.length := by
              have hlen_sr := congrArg length hs_rot_eq
              rw [length_rotate, length_expandWord_thueMorse] at hlen_sr
              have := length_pos_of_ne_nil ht_ne; omega
            rw [hy_t] at hy_app_ovf
            obtain ⟨x, hx, i, hrot⟩ := ih t.length ht_lt t rfl ht_ne hy_app_ovf
            refine ⟨x, hx, i + 1, ?_⟩; rw [Function.iterate_succ_apply']
            have hrot_μ := expandWord_thueMorse_isRotated hrot
            rw [show μ_TM (t ++ t) = (s ++ s).rotate 1 by
              rw [TauCeti.UniformMorphism.expandWord_append, ← hs_rot_eq, ← append_self_rotate]]
              at hrot_μ
            exact hrot_μ.trans (IsRotated.forall (s ++ s) 1)
  · rcases hrot with ⟨n, rfl⟩; exact isOverlapFreeWord_rotate_iterate_of_mem_base hx i n
  · rcases hrot with ⟨n, rfl⟩; exact (isWordSquare_iterate_expandWord_of_mem_base hx i).rotate n

private lemma length_iterate_expandWord_thueMorse (j : ℕ) (x : List Bool) :
    (μ_TM^[j] x).length = 2 ^ j * x.length := by
  induction j with | zero => simp | succ j ih =>
    rw [Function.iterate_succ_apply', length_expandWord_thueMorse, ih, pow_succ']; ring

/-- **Dyadic length law for overlap-free binary squares**: every overlap-free binary square `w`
satisfies `w.length = 2 ^ i` or `w.length = 3 * 2 ^ i` for some `i ≥ 1`. -/
theorem exists_length_of_isOverlapFreeWord_isWordSquare {w : List Bool}
    (hovf : IsOverlapFreeWord w) (hsq : IsWordSquare w) :
    ∃ i ≥ 1, w.length = 2 ^ i ∨ w.length = 3 * 2 ^ i := by
  obtain ⟨x, hx, j, hrot⟩ := isOverlapFreeWord_and_isWordSquare_iff.mp ⟨hovf, hsq⟩
  have hlen : w.length = 2 ^ j * x.length := by
    rw [← hrot.perm.length_eq, length_iterate_expandWord_thueMorse]
  refine ⟨j + 1, by omega, ?_⟩
  rcases mem_baseOverlapFreeSquares.mp hx with rfl | rfl | rfl | rfl
  · left; rw [hlen, pow_succ]; rfl
  · left; rw [hlen, pow_succ]; rfl
  · right; rw [hlen, pow_succ]; change 2 ^ j * 6 = 3 * (2 ^ j * 2); ring
  · right; rw [hlen, pow_succ]; change 2 ^ j * 6 = 3 * (2 ^ j * 2); ring

end SheltonSoni

end List
