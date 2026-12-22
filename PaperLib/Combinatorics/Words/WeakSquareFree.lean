module

public import PaperLib.Combinatorics.Words.OverlapFree
public import PaperLib.Combinatorics.Words.SquareFree

/-!
# Cubefree Words, Weakly Squarefree Words, and Fast Avoidance Checkers

This module develops repetition-avoidance predicates for finite words `List α` and right-infinite
words `ℕ → α` beyond squares and overlaps:
1. **Square bridges**: equivalences between `List.IsSquareFree` and `List.IsSquarefreeWord` and
   between `InfiniteWord.IsSquareFree` and `List.IsSquarefreeInf`.
2. **Word cubes (`List.IsWordCube`, `List.IsCubefreeWord`, `List.IsCubefreeInf`)**: decidable
   characterization, closure under contiguous factors, reversal, and injective letterwise maps,
   and `List.IsOverlapFreeWord.isCubefreeWord`.
3. **Weak squares (`List.IsWeakSquare`, `List.IsWeaklySquarefreeWord`,
   `List.IsWeaklySquarefreeInf`)**: decidable characterization, closure properties,
   `List.IsSquarefreeWord.isWeaklySquarefreeWord`, equivalence with squarefreeness on words of
   length `≤ 3` (`List.IsWeaklySquarefreeWord.isSquarefreeWord_of_length_le_three`), and the sharp
   binary length bound `length ≤ 5` for cubefree weakly squarefree words
   (`List.length_le_five_of_isCubefreeWord_of_isWeaklySquarefreeWord`).
4. **Fast structural-recursion avoidance checkers**: `List.isSquarefreeFast`,
   `List.isCubefreeFast`, `List.isOverlapFreeFast`, and `List.isWeaklySquarefreeFast` with full
   iff correctness proofs.

## Main declarations

- `List.isSquareFree_iff_isSquarefreeWord`, `InfiniteWord.isSquareFree_iff_isSquarefreeInf`.
- `List.IsWordCube`, `List.IsCubefreeWord`, `List.IsCubefreeInf`,
  `List.IsOverlapFreeWord.isCubefreeWord`, `List.IsOverlapFreeInf.isCubefreeInf`.
- `List.IsWeakSquare`, `List.IsWeaklySquarefreeWord`, `List.IsWeaklySquarefreeInf`,
  `List.IsSquarefreeWord.isWeaklySquarefreeWord`,
  `List.IsWeaklySquarefreeWord.isSquarefreeWord_of_length_le_three`,
  `List.length_le_five_of_isCubefreeWord_of_isWeaklySquarefreeWord`.
- `List.isSquarefreeFast`, `List.isCubefreeFast`, `List.isOverlapFreeFast`,
  `List.isWeaklySquarefreeFast`.

## References

* Boris Zolotov, *Another Solution to the Thue Problem of Non-Repeating Words*, arXiv:1505.00019
  (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace List

section SquareBridges

variable {α : Type*}

/-- Equivalence between `List.IsSquareFree` and `List.IsSquarefreeWord`. -/
lemma isSquareFree_iff_isSquarefreeWord {w : List α} :
    w.IsSquareFree ↔ w.IsSquarefreeWord := by
  simp only [isSquareFree_iff, isSquarefreeWord_iff, isWordSquare_iff]
  exact ⟨fun h u hu ⟨x, hx, heq⟩ ↦ h x hx (heq ▸ hu),
    fun h x hx hinf ↦ h (x ++ x) hinf ⟨x, hx, rfl⟩⟩

end SquareBridges

end List

namespace InfiniteWord

/-- Equivalence between `InfiniteWord.IsSquareFree` and `List.IsSquarefreeInf`. -/
lemma isSquareFree_iff_isSquarefreeInf {α : Type*} {z : ℕ → α} :
    InfiniteWord.IsSquareFree z ↔ List.IsSquarefreeInf z := by
  rw [isSquareFree_iff_forall_infPrefix, List.isSquarefreeInf_iff_forall_infPrefix]
  simp only [List.isSquareFree_iff_isSquarefreeWord]

end InfiniteWord

namespace List

section CubesAndWeakSquares

variable {α β : Type*}

/-! ### 1. Word cubes and cubefree words -/

/-- A finite word `w : List α` is a cube if `w = x ++ x ++ x` for some nonempty word `x`. -/
def IsWordCube (w : List α) : Prop := ∃ x : List α, x ≠ [] ∧ w = x ++ x ++ x

lemma isWordCube_def (w : List α) :
    IsWordCube w = ∃ x : List α, x ≠ [] ∧ w = x ++ x ++ x := rfl

@[simp, grind =]
lemma isWordCube_iff {w : List α} :
    IsWordCube w ↔ ∃ x : List α, x ≠ [] ∧ w = x ++ x ++ x := Iff.rfl

/-- Every cube word is nonempty. -/
lemma IsWordCube.ne_nil {w : List α} (h : IsWordCube w) : w ≠ [] := by
  rcases h with ⟨x, hx, rfl⟩
  exact append_ne_nil_of_left_ne_nil (append_ne_nil_of_left_ne_nil hx x) x

/-- Every cube word has length divisible by `3`. -/
lemma IsWordCube.three_dvd_length {w : List α} (h : IsWordCube w) : 3 ∣ w.length := by
  rcases h with ⟨x, _, rfl⟩
  exact ⟨x.length, by simp only [length_append]; omega⟩

/-- Prefix-slice characterization of `IsWordCube`. -/
lemma isWordCube_iff_take_eq_drop {w : List α} :
    IsWordCube w ↔
      w ≠ [] ∧ w.length % 3 = 0 ∧
        w.take (w.length / 3) = (w.drop (w.length / 3)).take (w.length / 3) ∧
        w.take (w.length / 3) = w.drop (2 * (w.length / 3)) := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun ⟨hne, hmod, h12, h13⟩ ↦ ?_⟩
  · subst h
    have hlen : (x ++ x ++ x).length = 3 * x.length := by simp only [length_append]; omega
    have hd : (x ++ x ++ x).length / 3 = x.length := by omega
    refine ⟨append_ne_nil_of_left_ne_nil (append_ne_nil_of_left_ne_nil hx x) x, by omega, ?_, ?_⟩
    · rw [hd, append_assoc, take_left, drop_left, take_left]
    · rw [hd, show 2 * x.length = (x ++ x).length by simp [length_append]; omega,
        append_assoc, take_left, ← append_assoc, drop_left]
  · set m := w.length / 3
    have hpos : 0 < w.length := length_pos_of_ne_nil hne
    have hlen : w.length = 3 * m := by omega
    have hm_pos : 0 < m := by omega
    have ht_len : (w.take m).length = m := length_take_of_le (by omega)
    refine ⟨w.take m, ne_nil_of_length_pos (by omega), ?_⟩
    have hsplit1 : w = w.take m ++ w.drop m := (take_append_drop m w).symm
    have hsplit2 : w.drop m = (w.drop m).take m ++ (w.drop m).drop m :=
      (take_append_drop m (w.drop m)).symm
    rw [drop_drop, show m + m = 2 * m by omega, ← h12, ← h13] at hsplit2
    conv_lhs => rw [hsplit1, hsplit2, ← append_assoc]

/-- Decidability of `List.IsWordCube` when equality on `α` is decidable. -/
instance instDecidableIsWordCube [DecidableEq α] (w : List α) : Decidable (IsWordCube w) :=
  decidable_of_iff _ isWordCube_iff_take_eq_drop.symm

/-- A finite word `w : List α` is cubefree if none of its contiguous factors is a cube. -/
def IsCubefreeWord (w : List α) : Prop := ∀ u : List α, u <:+: w → ¬ IsWordCube u

lemma isCubefreeWord_def (w : List α) :
    IsCubefreeWord w = ∀ u : List α, u <:+: w → ¬ IsWordCube u := rfl

@[simp, grind =]
lemma isCubefreeWord_iff {w : List α} :
    IsCubefreeWord w ↔ ∀ u : List α, u <:+: w → ¬ IsWordCube u := Iff.rfl

/-- Decidability of `List.IsCubefreeWord` when equality on `α` is decidable. -/
instance instDecidableIsCubefreeWord [DecidableEq α] (w : List α) :
    Decidable (IsCubefreeWord w) :=
  decidable_of_iff (∀ t ∈ w.tails, ∀ u ∈ t.inits, ¬ IsWordCube u)
    ⟨fun h u hu ↦ by rcases infix_iff_mem_tails_inits.mp hu with ⟨t, ht, hut⟩; exact h t ht u hut,
     fun h _ ht u hut ↦ h u (infix_iff_mem_tails_inits.mpr ⟨_, ht, hut⟩)⟩

/-- A right-infinite word `z : ℕ → α` is cubefree if none of its finite factors is a cube. -/
def IsCubefreeInf (z : ℕ → α) : Prop := ∀ u : List α, IsFactorOfInf u z → ¬ IsWordCube u

lemma isCubefreeInf_def (z : ℕ → α) :
    IsCubefreeInf z = ∀ u : List α, IsFactorOfInf u z → ¬ IsWordCube u := rfl

@[simp, grind =]
lemma isCubefreeInf_iff {z : ℕ → α} :
    IsCubefreeInf z ↔ ∀ u : List α, IsFactorOfInf u z → ¬ IsWordCube u := Iff.rfl

/-- A right-infinite word is cubefree iff all of its finite prefixes are cubefree. -/
lemma isCubefreeInf_iff_forall_infPrefix {z : ℕ → α} :
    IsCubefreeInf z ↔ ∀ n : ℕ, IsCubefreeWord (infPrefix z n) := by
  simp only [isCubefreeInf_iff, isFactorOfInf_iff_exists_infix_infPrefix, isCubefreeWord_iff]
  exact ⟨fun h n u hu ↦ h u ⟨n, hu⟩, fun h u ⟨n, hu⟩ ↦ h n u hu⟩

/-- The empty word is cubefree. -/
lemma isCubefreeWord_nil : IsCubefreeWord ([] : List α) :=
  fun _ hu hcb ↦ hcb.ne_nil (infix_nil.mp hu)

/-- Every single-letter word is cubefree. -/
lemma isCubefreeWord_singleton (a : α) : IsCubefreeWord [a] := by
  rintro _ ⟨s, t, hst⟩ ⟨x, hx, rfl⟩
  have hpos := length_pos_of_ne_nil hx
  have hlen := congrArg length hst
  simp only [length_append, length_cons, length_nil] at hlen
  omega

/-- Factor closure of `IsCubefreeWord`. -/
lemma IsCubefreeWord.of_infix {u w : List α} (hw : IsCubefreeWord w) (h : u <:+: w) :
    IsCubefreeWord u := fun v hv ↦ hw v (hv.trans h)

/-- Prefix closure of `IsCubefreeWord`. -/
lemma IsCubefreeWord.of_prefix {u w : List α} (hw : IsCubefreeWord w) (h : u <+: w) :
    IsCubefreeWord u := hw.of_infix h.isInfix

/-- Suffix closure of `IsCubefreeWord`. -/
lemma IsCubefreeWord.of_suffix {u w : List α} (hw : IsCubefreeWord w) (h : u <:+ w) :
    IsCubefreeWord u := hw.of_infix h.isInfix

private lemma IsWordCube.reverse {w : List α} (h : IsWordCube w) : IsWordCube w.reverse := by
  rcases h with ⟨x, hx, rfl⟩
  exact ⟨x.reverse, by simpa using hx, by simp only [reverse_append, append_assoc]⟩

/-- Reversal preserves and reflects `IsCubefreeWord`. -/
@[grind =]
lemma isCubefreeWord_reverse_iff {w : List α} :
    IsCubefreeWord w.reverse ↔ IsCubefreeWord w := by
  have hdir : ∀ {v : List α}, IsCubefreeWord v → IsCubefreeWord v.reverse :=
    fun hv u hu hcb ↦ hv u.reverse (by simpa using reverse_infix.mpr hu) hcb.reverse
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

private lemma IsWordCube.map (f : α → β) {w : List α} (h : IsWordCube w) :
    IsWordCube (w.map f) := by
  rcases h with ⟨x, hx, rfl⟩
  exact ⟨x.map f, by simpa using hx, by simp only [map_append]⟩

/-- Pulling back a cubefree word along any letterwise map preserves cubefreeness. -/
lemma IsCubefreeWord.of_map {f : α → β} {w : List α} (hw : IsCubefreeWord (w.map f)) :
    IsCubefreeWord w :=
  fun u hu hcb ↦ hw (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) (hcb.map f)

/-- Mapping a cubefree word along an injective function preserves cubefreeness. -/
lemma IsCubefreeWord.map_of_injective {f : α → β} (hf : Function.Injective f) {w : List α}
    (hw : IsCubefreeWord w) : IsCubefreeWord (w.map f) := by
  rintro u hu ⟨y, hy, rfl⟩
  obtain ⟨v, hvw, hvmap⟩ := infix_map_iff.mp hu
  have hlen : v.length = 3 * y.length := by
    have h1 := congrArg length hvmap
    simp only [length_map, length_append] at h1
    omega
  have ht1 : (v.take y.length).map f = y := by
    rw [map_take, ← hvmap, append_assoc, take_left]
  have ht2 : ((v.drop y.length).take y.length).map f = y := by
    rw [map_take, map_drop, ← hvmap, append_assoc, drop_left, take_left]
  have ht3 : (v.drop (2 * y.length)).map f = y := by
    rw [map_drop, ← hvmap, show 2 * y.length = (y ++ y).length by simp [length_append]; omega,
      drop_left]
  have h12 : v.take y.length = (v.drop y.length).take y.length :=
    map_injective_iff.mpr hf (ht1.trans ht2.symm)
  have h13 : v.take y.length = v.drop (2 * y.length) :=
    map_injective_iff.mpr hf (ht1.trans ht3.symm)
  refine hw v hvw ⟨v.take y.length, fun hnil ↦ hy (by rw [hnil, map_nil] at ht1; exact ht1.symm),
    ?_⟩
  have hs1 : v = v.take y.length ++ v.drop y.length := (take_append_drop y.length v).symm
  have hs2 : v.drop y.length =
      (v.drop y.length).take y.length ++ (v.drop y.length).drop y.length :=
    (take_append_drop y.length (v.drop y.length)).symm
  rw [drop_drop, show y.length + y.length = 2 * y.length by omega, ← h12, ← h13] at hs2
  conv_lhs => rw [hs1, hs2, ← append_assoc]

/-- An injective letterwise map preserves and reflects `IsCubefreeWord`. -/
lemma isCubefreeWord_map_iff {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsCubefreeWord (w.map f) ↔ IsCubefreeWord w :=
  ⟨IsCubefreeWord.of_map, fun hw ↦ hw.map_of_injective hf⟩

/-- Every cube word contains an overlap prefix. -/
lemma IsWordCube.exists_isWordOverlap {w : List α} (h : IsWordCube w) :
    ∃ u : List α, u <:+: w ∧ IsWordOverlap u := by
  rcases h with ⟨x, hx, rfl⟩
  obtain ⟨a, y, rfl⟩ := exists_cons_of_ne_nil hx
  refine ⟨[a] ++ y ++ [a] ++ y ++ [a], ⟨[], y, ?_⟩, ⟨a, y, rfl⟩⟩
  simp only [nil_append, cons_append, append_assoc]

/-- Every overlap-free finite word is cubefree. -/
lemma IsOverlapFreeWord.isCubefreeWord {w : List α} (hw : IsOverlapFreeWord w) :
    IsCubefreeWord w := by
  intro u hu hcb
  obtain ⟨v, hvu, hov⟩ := hcb.exists_isWordOverlap
  exact hw v (hvu.trans hu) hov

/-- Every overlap-free right-infinite word is cubefree. -/
lemma IsOverlapFreeInf.isCubefreeInf {z : ℕ → α} (hz : IsOverlapFreeInf z) :
    IsCubefreeInf z := by
  rw [isOverlapFreeInf_iff_forall_infPrefix] at hz
  rw [isCubefreeInf_iff_forall_infPrefix]
  exact fun n ↦ (hz n).isCubefreeWord

/-! ### 2. Weak squares and weakly squarefree words -/

/-- A finite word `w : List α` is a weak square if `w = [a] ++ x ++ x ++ [a]` for some `a : α`
and some (possibly empty) `x : List α`. -/
def IsWeakSquare (w : List α) : Prop := ∃ (a : α) (x : List α), w = [a] ++ x ++ x ++ [a]

lemma isWeakSquare_def (w : List α) :
    IsWeakSquare w = ∃ (a : α) (x : List α), w = [a] ++ x ++ x ++ [a] := rfl

@[simp, grind =]
lemma isWeakSquare_iff {w : List α} :
    IsWeakSquare w ↔ ∃ (a : α) (x : List α), w = [a] ++ x ++ x ++ [a] := Iff.rfl

/-- Every weak square has length at least `2`. -/
lemma IsWeakSquare.two_le_length {w : List α} (h : IsWeakSquare w) : 2 ≤ w.length := by
  rcases h with ⟨a, x, rfl⟩
  simp only [length_append, length_singleton]
  omega

/-- Every weak square is nonempty. -/
lemma IsWeakSquare.ne_nil {w : List α} (h : IsWeakSquare w) : w ≠ [] :=
  ne_nil_of_length_pos (by have := h.two_le_length; omega)

/-- Every weak square has even length. -/
lemma IsWeakSquare.even_length {w : List α} (h : IsWeakSquare w) : Even w.length := by
  rcases h with ⟨a, x, rfl⟩
  exact ⟨x.length + 1, by simp only [length_append, length_singleton]; omega⟩

/-- Endpoint and interior half-split characterization of `IsWeakSquare`. -/
lemma isWeakSquare_iff_take_eq_drop {w : List α} :
    IsWeakSquare w ↔
      2 ≤ w.length ∧ w.length % 2 = 0 ∧
        w[0]? = w[w.length - 1]? ∧
        (w.drop 1).take (w.length / 2 - 1) = (w.drop (w.length / 2)).take (w.length / 2 - 1) := by
  refine ⟨fun ⟨a, x, h⟩ ↦ ?_, fun ⟨h2, hmod, hend, hmid⟩ ↦ ?_⟩
  · subst h
    have hlen : ([a] ++ x ++ x ++ [a]).length = 2 * x.length + 2 := by
      simp only [length_append, length_singleton]; omega
    have hd : ([a] ++ x ++ x ++ [a]).length / 2 = x.length + 1 := by omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have h0 : ([a] ++ x ++ x ++ [a])[0]? = some a := rfl
      have hlast : ([a] ++ x ++ x ++ [a])[2 * x.length + 1]? = some a := by
        have hlen' : ([a] ++ x ++ x).length = 2 * x.length + 1 := by
          simp only [length_append, length_singleton]; omega
        rw [getElem?_append_right (by omega), hlen', Nat.sub_self]
        rfl
      rw [hlen, show 2 * x.length + 2 - 1 = 2 * x.length + 1 by omega, h0, hlast]
    · rw [hd, show x.length + 1 - 1 = x.length by omega]
      have h1 : (([a] ++ x ++ x ++ [a]).drop 1).take x.length = x := by
        rw [show [a] ++ x ++ x ++ [a] = [a] ++ (x ++ (x ++ [a])) by simp [append_assoc],
          drop_left' (by simp), take_left]
      have h2' : (([a] ++ x ++ x ++ [a]).drop (x.length + 1)).take x.length = x := by
        have hlen' : ([a] ++ x).length = x.length + 1 := by simp
        rw [show [a] ++ x ++ x ++ [a] = ([a] ++ x) ++ (x ++ [a]) by simp [append_assoc],
          drop_left' hlen', take_left]
      exact h1.trans h2'.symm
  · set m := w.length / 2 - 1
    have hlen : w.length = 2 * m + 2 := by omega
    have hm1 : w.length / 2 = m + 1 := by omega
    obtain ⟨a, y, rfl⟩ := exists_cons_of_ne_nil (ne_nil_of_length_pos (by omega : 0 < w.length))
    simp only [length_cons] at hlen hm1 h2 hend hmid
    have hylen : y.length = 2 * m + 1 := by omega
    have hyne : y ≠ [] := ne_nil_of_length_pos (by omega)
    have hy_eq : y = y.dropLast ++ [y.getLast hyne] := (dropLast_append_getLast hyne).symm
    have had : a = y.getLast hyne := by
      have h0 : (a :: y)[0]? = some a := rfl
      have hylen1 : y.length = (y.length - 1) + 1 := by omega
      have hlast : (a :: y)[y.length]? = some (y.getLast hyne) := by
        conv_lhs => rw [hylen1]
        rw [getElem?_cons_succ, getLast_eq_getElem hyne,
          getElem?_eq_getElem (by omega : y.length - 1 < y.length)]
      have hsub1 : (y.length + 1) - 1 = y.length := by omega
      rw [hsub1, h0, hlast, Option.some.injEq] at hend
      exact hend
    rw [← had] at hy_eq
    set z := y.dropLast
    have hzlen : z.length = 2 * m := by simp [z, hylen]
    have hdrop1 : ((a :: y).drop 1).take m = z.take m := by
      rw [drop_succ_cons, drop_zero, hy_eq, take_append_of_le_length (by omega)]
    have hdrop2 : ((a :: y).drop (m + 1)).take m = z.drop m := by
      rw [drop_succ_cons, hy_eq, drop_append_of_le_length (by omega),
        take_append_of_le_length (by rw [length_drop]; omega),
        take_of_length_le (by rw [length_drop]; omega)]
    have hm_eq : (y.length + 1) / 2 = m + 1 := by omega
    rw [hm_eq, hdrop1, hdrop2] at hmid
    have hz_eq : z = z.take m ++ z.take m := by
      conv_lhs => rw [← take_append_drop m z, ← hmid]
    refine ⟨a, z.take m, ?_⟩
    conv_lhs => rw [← singleton_append, hy_eq, hz_eq]
    simp only [append_assoc]

/-- Decidability of `List.IsWeakSquare` when equality on `α` is decidable. -/
instance instDecidableIsWeakSquare [DecidableEq α] (w : List α) : Decidable (IsWeakSquare w) :=
  decidable_of_iff _ isWeakSquare_iff_take_eq_drop.symm

/-- A finite word `w : List α` is weakly squarefree if none of its contiguous factors is a weak
square. -/
def IsWeaklySquarefreeWord (w : List α) : Prop := ∀ u : List α, u <:+: w → ¬ IsWeakSquare u

lemma isWeaklySquarefreeWord_def (w : List α) :
    IsWeaklySquarefreeWord w = ∀ u : List α, u <:+: w → ¬ IsWeakSquare u := rfl

@[simp, grind =]
lemma isWeaklySquarefreeWord_iff {w : List α} :
    IsWeaklySquarefreeWord w ↔ ∀ u : List α, u <:+: w → ¬ IsWeakSquare u := Iff.rfl

/-- Decidability of `List.IsWeaklySquarefreeWord` when equality on `α` is decidable. -/
instance instDecidableIsWeaklySquarefreeWord [DecidableEq α] (w : List α) :
    Decidable (IsWeaklySquarefreeWord w) :=
  decidable_of_iff (∀ t ∈ w.tails, ∀ u ∈ t.inits, ¬ IsWeakSquare u)
    ⟨fun h u hu ↦ by rcases infix_iff_mem_tails_inits.mp hu with ⟨t, ht, hut⟩; exact h t ht u hut,
     fun h _ ht u hut ↦ h u (infix_iff_mem_tails_inits.mpr ⟨_, ht, hut⟩)⟩

/-- A right-infinite word `z : ℕ → α` is weakly squarefree if none of its finite factors is a
weak square. -/
def IsWeaklySquarefreeInf (z : ℕ → α) : Prop :=
  ∀ u : List α, IsFactorOfInf u z → ¬ IsWeakSquare u

lemma isWeaklySquarefreeInf_def (z : ℕ → α) :
    IsWeaklySquarefreeInf z = ∀ u : List α, IsFactorOfInf u z → ¬ IsWeakSquare u := rfl

@[simp, grind =]
lemma isWeaklySquarefreeInf_iff {z : ℕ → α} :
    IsWeaklySquarefreeInf z ↔ ∀ u : List α, IsFactorOfInf u z → ¬ IsWeakSquare u := Iff.rfl

/-- A right-infinite word is weakly squarefree iff all of its finite prefixes are weakly
squarefree. -/
lemma isWeaklySquarefreeInf_iff_forall_infPrefix {z : ℕ → α} :
    IsWeaklySquarefreeInf z ↔ ∀ n : ℕ, IsWeaklySquarefreeWord (infPrefix z n) := by
  simp only [isWeaklySquarefreeInf_iff, isFactorOfInf_iff_exists_infix_infPrefix,
    isWeaklySquarefreeWord_iff]
  exact ⟨fun h n u hu ↦ h u ⟨n, hu⟩, fun h u ⟨n, hu⟩ ↦ h n u hu⟩

/-- The empty word is weakly squarefree. -/
lemma isWeaklySquarefreeWord_nil : IsWeaklySquarefreeWord ([] : List α) :=
  fun _ hu hws ↦ hws.ne_nil (infix_nil.mp hu)

/-- Every single-letter word is weakly squarefree. -/
lemma isWeaklySquarefreeWord_singleton (a : α) : IsWeaklySquarefreeWord [a] := by
  rintro _ ⟨s, t, hst⟩ ⟨b, x, rfl⟩
  have hlen := congrArg length hst
  simp only [length_append, length_cons, length_nil] at hlen
  omega

/-- Factor closure of `IsWeaklySquarefreeWord`. -/
lemma IsWeaklySquarefreeWord.of_infix {u w : List α} (hw : IsWeaklySquarefreeWord w)
    (h : u <:+: w) : IsWeaklySquarefreeWord u := fun v hv ↦ hw v (hv.trans h)

/-- Prefix closure of `IsWeaklySquarefreeWord`. -/
lemma IsWeaklySquarefreeWord.of_prefix {u w : List α} (hw : IsWeaklySquarefreeWord w)
    (h : u <+: w) : IsWeaklySquarefreeWord u := hw.of_infix h.isInfix

/-- Suffix closure of `IsWeaklySquarefreeWord`. -/
lemma IsWeaklySquarefreeWord.of_suffix {u w : List α} (hw : IsWeaklySquarefreeWord w)
    (h : u <:+ w) : IsWeaklySquarefreeWord u := hw.of_infix h.isInfix

private lemma IsWeakSquare.reverse {w : List α} (h : IsWeakSquare w) :
    IsWeakSquare w.reverse := by
  rcases h with ⟨a, x, rfl⟩
  exact ⟨a, x.reverse, by simp only [reverse_append, reverse_singleton, append_assoc]⟩

/-- Reversal preserves and reflects `IsWeaklySquarefreeWord`. -/
@[grind =]
lemma isWeaklySquarefreeWord_reverse_iff {w : List α} :
    IsWeaklySquarefreeWord w.reverse ↔ IsWeaklySquarefreeWord w := by
  have hdir : ∀ {v : List α}, IsWeaklySquarefreeWord v → IsWeaklySquarefreeWord v.reverse :=
    fun hv u hu hws ↦ hv u.reverse (by simpa using reverse_infix.mpr hu) hws.reverse
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

private lemma IsWeakSquare.map (f : α → β) {w : List α} (h : IsWeakSquare w) :
    IsWeakSquare (w.map f) := by
  rcases h with ⟨a, x, rfl⟩
  exact ⟨f a, x.map f, by simp only [map_append, map_singleton]⟩

/-- Pulling back a weakly squarefree word along any letterwise map preserves weak
squarefreeness. -/
lemma IsWeaklySquarefreeWord.of_map {f : α → β} {w : List α}
    (hw : IsWeaklySquarefreeWord (w.map f)) : IsWeaklySquarefreeWord w :=
  fun u hu hws ↦ hw (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) (hws.map f)

/-- Mapping a weakly squarefree word along an injective function preserves weak squarefreeness. -/
lemma IsWeaklySquarefreeWord.map_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} (hw : IsWeaklySquarefreeWord w) : IsWeaklySquarefreeWord (w.map f) := by
  rintro u hu hws
  obtain ⟨v, hvw, hvmap⟩ := infix_map_iff.mp hu
  rcases isWeakSquare_iff_take_eq_drop.mp hws with ⟨h2, hmod, hend, hmid⟩
  rw [hvmap, length_map] at h2 hmod hend hmid
  have hend_v : v[0]? = v[v.length - 1]? := by
    rcases eq_or_ne v [] with rfl | hvne
    · simp at h2
    · have h0 : 0 < v.length := length_pos_of_ne_nil hvne
      have hlast : v.length - 1 < v.length := Nat.sub_lt h0 Nat.one_pos
      rw [getElem?_eq_getElem h0, getElem?_eq_getElem hlast, Option.some.injEq]
      rw [getElem?_map, getElem?_map, getElem?_eq_getElem h0, getElem?_eq_getElem hlast,
        Option.map_some, Option.map_some, Option.some.injEq] at hend
      exact hf hend
  have hmid_v : (v.drop 1).take (v.length / 2 - 1) =
      (v.drop (v.length / 2)).take (v.length / 2 - 1) := by
    rw [← map_drop, ← map_take, ← map_drop, ← map_take] at hmid
    exact map_injective_iff.mpr hf hmid
  exact hw v hvw (isWeakSquare_iff_take_eq_drop.mpr ⟨h2, hmod, hend_v, hmid_v⟩)

/-- An injective letterwise map preserves and reflects `IsWeaklySquarefreeWord`. -/
lemma isWeaklySquarefreeWord_map_iff {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsWeaklySquarefreeWord (w.map f) ↔ IsWeaklySquarefreeWord w :=
  ⟨IsWeaklySquarefreeWord.of_map, fun hw ↦ hw.map_of_injective hf⟩

/-- Every weak square contains a square as a contiguous factor. -/
lemma IsWeakSquare.exists_isWordSquare {w : List α} (h : IsWeakSquare w) :
    ∃ u : List α, u <:+: w ∧ IsWordSquare u := by
  rcases h with ⟨a, x, rfl⟩
  rcases eq_or_ne x [] with rfl | hx
  · exact ⟨[a] ++ [a], ⟨[], [], rfl⟩, ⟨[a], by simp, rfl⟩⟩
  · exact ⟨x ++ x, ⟨[a], [a], by simp [append_assoc]⟩, ⟨x, hx, rfl⟩⟩

/-- Every squarefree finite word is weakly squarefree. -/
lemma IsSquarefreeWord.isWeaklySquarefreeWord {w : List α} (hw : IsSquarefreeWord w) :
    IsWeaklySquarefreeWord w := by
  intro u hu hws
  obtain ⟨v, hvu, hsq⟩ := hws.exists_isWordSquare
  exact hw v (hvu.trans hu) hsq

/-- Every squarefree right-infinite word is weakly squarefree. -/
lemma IsSquarefreeInf.isWeaklySquarefreeInf {z : ℕ → α} (hz : IsSquarefreeInf z) :
    IsWeaklySquarefreeInf z := by
  rw [isSquarefreeInf_iff_forall_infPrefix] at hz
  rw [isWeaklySquarefreeInf_iff_forall_infPrefix]
  exact fun n ↦ (hz n).isWeaklySquarefreeWord

/-- A weakly squarefree word of length at most `3` is squarefree. -/
lemma IsWeaklySquarefreeWord.isSquarefreeWord_of_length_le_three {w : List α}
    (hlen : w.length ≤ 3) (hw : IsWeaklySquarefreeWord w) : IsSquarefreeWord w := by
  rintro u ⟨s, t, hst⟩ ⟨x, hx, rfl⟩
  have hxpos : 0 < x.length := length_pos_of_ne_nil hx
  have hstlen : w.length = s.length + 2 * x.length + t.length := by
    have := congrArg length hst
    simp only [length_append] at this
    omega
  have hx1 : x.length = 1 := by omega
  obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hx1
  exact hw ([a] ++ [] ++ [] ++ [a]) ⟨s, t, by simpa using hst⟩ ⟨a, [], rfl⟩

end CubesAndWeakSquares

/-! ### 3. Fast structural-recursion avoidance checkers -/

section FastCheckers

variable {α : Type*} [DecidableEq α]

/-- Boolean prefix equality check for the first `n` elements of two lists. -/
def isSquarefreeFast.eqPrefix : ℕ → List α → List α → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | n + 1, x :: xs, y :: ys => decide (x = y) && isSquarefreeFast.eqPrefix n xs ys

private lemma eqPrefix_eq_true_iff :
    ∀ (n : ℕ) (xs ys : List α),
      isSquarefreeFast.eqPrefix n xs ys = true ↔
        n ≤ xs.length ∧ n ≤ ys.length ∧ xs.take n = ys.take n
  | 0, _, _ => by simp [isSquarefreeFast.eqPrefix]
  | _ + 1, [], _ => by simp [isSquarefreeFast.eqPrefix]
  | _ + 1, _ :: _, [] => by simp [isSquarefreeFast.eqPrefix]
  | n + 1, x :: xs, y :: ys => by
    simp only [isSquarefreeFast.eqPrefix, Bool.and_eq_true, decide_eq_true_eq,
      eqPrefix_eq_true_iff n xs ys, length_cons, take_succ_cons, cons.injEq]
    exact ⟨fun ⟨rfl, hx, hy, ht⟩ ↦ ⟨by omega, by omega, rfl, ht⟩,
      fun ⟨hx, hy, rfl, ht⟩ ↦ ⟨rfl, by omega, by omega, ht⟩⟩

/-- Auxiliary two-pointer scan for nonempty prefix squares in `xs`. -/
def isSquarefreeFast.hasPrefixGo (xs : List α) (k : ℕ) (mid oddTail : List α) : Bool :=
  match oddTail with
  | [] => false
  | [_] => isSquarefreeFast.eqPrefix k xs mid
  | _ :: _ :: zs =>
    isSquarefreeFast.eqPrefix k xs mid || isSquarefreeFast.hasPrefixGo xs (k + 1) mid.tail zs

private lemma hasPrefixSquareGo_eq_true_iff (xs : List α) :
    ∀ (oddTail mid : List α) (k : ℕ), 0 < k → mid = xs.drop k → oddTail = xs.drop (2 * k - 1) →
      (isSquarefreeFast.hasPrefixGo xs k mid oddTail = true ↔
        ∃ m : ℕ, k ≤ m ∧ 2 * m ≤ xs.length ∧ xs.take m = (xs.drop m).take m)
  | [], _, k, hk, _, hodd => by
    have hlen : xs.length ≤ 2 * k - 1 := by
      have := congrArg length hodd
      simp only [length_nil, length_drop] at this
      omega
    simp only [isSquarefreeFast.hasPrefixGo, Bool.false_eq_true, false_iff, not_exists, not_and]
    omega
  | [_], mid, k, hk, hmid, hodd => by
    have hlen : xs.length = 2 * k := by
      have := congrArg length hodd
      simp only [length_cons, length_nil, length_drop] at this
      omega
    simp only [isSquarefreeFast.hasPrefixGo, eqPrefix_eq_true_iff, hmid, length_drop]
    constructor
    · rintro ⟨_, _, heq⟩
      exact ⟨k, le_rfl, by omega, heq⟩
    · rintro ⟨m, hkm, hm2, heq⟩
      obtain rfl : m = k := by omega
      exact ⟨by omega, by omega, heq⟩
  | _ :: _ :: zs, mid, k, hk, hmid, hodd => by
    have hlen : 2 * k + 1 ≤ xs.length := by
      have := congrArg length hodd
      simp only [length_cons, length_drop] at this
      omega
    have hzs : zs = xs.drop (2 * (k + 1) - 1) := by
      have h2 := congrArg (drop 2) hodd
      rw [drop_drop, show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega] at h2
      exact h2
    have hmt : mid.tail = xs.drop (k + 1) := by
      rw [← drop_one, hmid, drop_drop, add_comm k 1]
    rw [isSquarefreeFast.hasPrefixGo, Bool.or_eq_true, eqPrefix_eq_true_iff, hmt,
      hasPrefixSquareGo_eq_true_iff xs zs (xs.drop (k + 1)) (k + 1) (by omega) rfl hzs,
      hmid, length_drop]
    constructor
    · rintro (⟨_, _, heq⟩ | ⟨m, hkm, hm2, heq⟩)
      · exact ⟨k, le_rfl, by omega, heq⟩
      · exact ⟨m, by omega, hm2, heq⟩
    · rintro ⟨m, hkm, hm2, heq⟩
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact Or.inl ⟨by omega, by omega, heq⟩
      · exact Or.inr ⟨m, by omega, hm2, heq⟩

/-- Returns `true` iff `xs` starts with a nonempty square `u ++ u`. -/
def isSquarefreeFast.hasPrefix : List α → Bool
  | [] => false
  | x :: ys => isSquarefreeFast.hasPrefixGo (x :: ys) 1 ys ys

private lemma hasPrefixSquare_eq_true_iff (xs : List α) :
    isSquarefreeFast.hasPrefix xs = true ↔ ∃ u : List α, u ≠ [] ∧ u ++ u <+: xs := by
  cases xs with
  | nil =>
    simp only [isSquarefreeFast.hasPrefix, Bool.false_eq_true, prefix_nil, false_iff, not_exists,
      not_and]
    intro u hu happ
    exact hu (append_eq_nil_iff.mp happ).1
  | cons x ys =>
    rw [isSquarefreeFast.hasPrefix,
      hasPrefixSquareGo_eq_true_iff (x :: ys) ys ys 1 Nat.one_pos rfl rfl]
    constructor
    · rintro ⟨m, hm, hm2, heq⟩
      refine ⟨(x :: ys).take m, ne_nil_of_length_pos (by simp; omega), ⟨(x :: ys).drop (2 * m), ?_⟩⟩
      conv_rhs => rw [← take_append_drop m (x :: ys), ← take_append_drop m ((x :: ys).drop m),
        drop_drop, show m + m = 2 * m by omega, ← heq, ← append_assoc]
    · rintro ⟨u, hu, t, ht⟩
      refine ⟨u.length, length_pos_of_ne_nil hu, ?_, ?_⟩
      · have := congrArg length ht
        simp only [length_append] at this
        omega
      · rw [← ht, append_assoc, take_left, drop_left, take_left]

/-- Fast structural-recursion check deciding `List.IsSquarefreeWord`. -/
def isSquarefreeFast : List α → Bool
  | [] => true
  | x :: xs => !isSquarefreeFast.hasPrefix (x :: xs) && isSquarefreeFast xs

lemma isSquarefreeFast_def (w : List α) :
    isSquarefreeFast w = match w with
      | [] => true
      | x :: xs => !isSquarefreeFast.hasPrefix (x :: xs) && isSquarefreeFast xs := by
  cases w <;> rfl

/-- `List.isSquarefreeFast w = true` holds if and only if `w.IsSquarefreeWord`. -/
@[simp, grind =]
theorem isSquarefreeFast_eq_true_iff (w : List α) :
    isSquarefreeFast w = true ↔ w.IsSquarefreeWord := by
  induction w with
  | nil => simp [isSquarefreeFast]
  | cons x xs ih =>
    simp only [isSquarefreeFast, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, hasPrefixSquare_eq_true_iff, ih, isSquarefreeWord_iff, isWordSquare_iff]
    constructor
    · rintro ⟨hpref, htail⟩ u hu ⟨y, hy, rfl⟩
      rcases infix_cons_iff.mp hu with hpre | hsub
      · exact hpref ⟨y, hy, hpre⟩
      · exact htail (y ++ y) hsub ⟨y, hy, rfl⟩
    · intro h
      refine ⟨?_, fun u hu hsq ↦ h u (hu.trans (suffix_cons x xs).isInfix) hsq⟩
      rintro ⟨y, hy, hpre⟩
      exact h (y ++ y) hpre.isInfix ⟨y, hy, rfl⟩

/-- Auxiliary two-pointer scan for prefix overlaps in `xs`. -/
def isOverlapFreeFast.hasPrefixGo (xs : List α) (k : ℕ) (mid evenTail : List α) : Bool :=
  match evenTail with
  | [] => false
  | [_] => isSquarefreeFast.eqPrefix (k + 1) xs mid
  | _ :: _ :: zs =>
    isSquarefreeFast.eqPrefix (k + 1) xs mid ||
      isOverlapFreeFast.hasPrefixGo xs (k + 1) mid.tail zs

private lemma hasPrefixOverlapGo_eq_true_iff (xs : List α) :
    ∀ (evenTail mid : List α) (k : ℕ), 0 < k → mid = xs.drop k → evenTail = xs.drop (2 * k) →
      (isOverlapFreeFast.hasPrefixGo xs k mid evenTail = true ↔
        ∃ m : ℕ, k ≤ m ∧ 2 * m + 1 ≤ xs.length ∧ xs.take (m + 1) = (xs.drop m).take (m + 1))
  | [], _, k, hk, _, heven => by
    have hlen : xs.length ≤ 2 * k := by
      have := congrArg length heven
      simp only [length_nil, length_drop] at this
      omega
    simp only [isOverlapFreeFast.hasPrefixGo, Bool.false_eq_true, false_iff, not_exists, not_and]
    omega
  | [_], mid, k, hk, hmid, heven => by
    have hlen : xs.length = 2 * k + 1 := by
      have := congrArg length heven
      simp only [length_cons, length_nil, length_drop] at this
      omega
    simp only [isOverlapFreeFast.hasPrefixGo, eqPrefix_eq_true_iff, hmid, length_drop]
    constructor
    · rintro ⟨_, _, heq⟩
      exact ⟨k, le_rfl, by omega, heq⟩
    · rintro ⟨m, hkm, hm2, heq⟩
      obtain rfl : m = k := by omega
      exact ⟨by omega, by omega, heq⟩
  | _ :: _ :: zs, mid, k, hk, hmid, heven => by
    have hlen : 2 * k + 2 ≤ xs.length := by
      have := congrArg length heven
      simp only [length_cons, length_drop] at this
      omega
    have hzs : zs = xs.drop (2 * (k + 1)) := by
      have h2 := congrArg (drop 2) heven
      rw [drop_drop, show 2 * k + 2 = 2 * (k + 1) by omega] at h2
      exact h2
    have hmt : mid.tail = xs.drop (k + 1) := by
      rw [← drop_one, hmid, drop_drop, add_comm k 1]
    rw [isOverlapFreeFast.hasPrefixGo, Bool.or_eq_true, eqPrefix_eq_true_iff, hmt,
      hasPrefixOverlapGo_eq_true_iff xs zs (xs.drop (k + 1)) (k + 1) (by omega) rfl hzs,
      hmid, length_drop]
    constructor
    · rintro (⟨_, _, heq⟩ | ⟨m, hkm, hm2, heq⟩)
      · exact ⟨k, le_rfl, by omega, heq⟩
      · exact ⟨m, by omega, hm2, heq⟩
    · rintro ⟨m, hkm, hm2, heq⟩
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact Or.inl ⟨by omega, by omega, heq⟩
      · exact Or.inr ⟨m, by omega, hm2, heq⟩

/-- Returns `true` iff `xs` starts with an overlap `[a] ++ p ++ [a] ++ p ++ [a]`. -/
def isOverlapFreeFast.hasPrefix : List α → Bool
  | [] => false
  | [_] => false
  | x :: y :: zs => isOverlapFreeFast.hasPrefixGo (x :: y :: zs) 1 (y :: zs) zs

private lemma hasPrefixOverlap_eq_true_iff (xs : List α) :
    isOverlapFreeFast.hasPrefix xs = true ↔ ∃ u : List α, IsWordOverlap u ∧ u <+: xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simp only [isOverlapFreeFast.hasPrefix, Bool.false_eq_true, prefix_nil, false_iff, not_exists,
      not_and]
    rintro u hov rfl
    exact hov.ne_nil rfl
  · simp only [isOverlapFreeFast.hasPrefix, Bool.false_eq_true, false_iff, not_exists, not_and]
    rintro u hov hp
    have := hov.three_le_length
    have := hp.length_le
    simp at this
    omega
  · rw [isOverlapFreeFast.hasPrefix,
      hasPrefixOverlapGo_eq_true_iff (x :: y :: zs) zs (y :: zs) 1 Nat.one_pos rfl rfl]
    constructor
    · rintro ⟨m, hm, hm2, heq⟩
      set w := x :: y :: zs
      have hw_len : 2 * m + 1 ≤ w.length := hm2
      have htm : w.take m = (w.drop m).take m := by
        have hdl := congrArg dropLast heq
        rwa [dropLast_take (by omega), dropLast_take (by rw [length_drop]; omega),
          Nat.add_sub_cancel] at hdl
      obtain ⟨a, p, hap⟩ := exists_cons_of_ne_nil
        (ne_nil_of_length_pos (by rw [length_take_of_le (by omega)]; omega : 0 < (w.take m).length))
      have hwm : w[m] = a := by
        have h0 := congrArg (·[0]?) (htm.symm.trans hap)
        rw [getElem?_take_of_lt (by omega), getElem?_drop, Nat.add_zero,
          getElem?_eq_getElem (by omega)] at h0
        simpa only [getElem?_cons_zero, Option.some.injEq] using h0
      have htake_m1 : w.take (m + 1) = [a] ++ p ++ [a] := by
        rw [take_succ_eq_append_getElem (by omega), hap, hwm]
        simp only [cons_append, nil_append]
      have hdrop_m1 : (w.drop m).take (m + 1) = [a] ++ p ++ [a] := heq.symm.trans htake_m1
      have hw_eq : w = w.take m ++ w.drop m := (take_append_drop m w).symm
      have hdm_eq : w.drop m = (w.drop m).take (m + 1) ++ (w.drop m).drop (m + 1) :=
        (take_append_drop (m + 1) (w.drop m)).symm
      refine ⟨[a] ++ p ++ [a] ++ p ++ [a], ⟨a, p, rfl⟩, ⟨(w.drop m).drop (m + 1), ?_⟩⟩
      conv_rhs => rw [hw_eq, hdm_eq, hap, hdrop_m1]
      simp only [cons_append, nil_append, append_assoc]
    · rintro ⟨u, ⟨a, p, rfl⟩, t, ht⟩
      refine ⟨([a] ++ p).length, by simp, ?_, ?_⟩
      · have := congrArg length ht
        simp only [length_append, length_singleton] at this ⊢
        omega
      · rw [← ht, show ([a] ++ p).length + 1 = ([a] ++ p ++ [a]).length by
          simp [length_append], show [a] ++ p ++ [a] ++ p ++ [a] ++ t =
          ([a] ++ p ++ [a]) ++ (p ++ [a] ++ t) by simp [append_assoc], take_left,
          show ([a] ++ p ++ [a]) ++ (p ++ [a] ++ t) =
          ([a] ++ p) ++ ([a] ++ p ++ [a] ++ t) by simp [append_assoc], drop_left,
          show [a] ++ p ++ [a] ++ t = ([a] ++ p ++ [a]) ++ t by simp [append_assoc], take_left]

/-- Fast structural-recursion check deciding `List.IsOverlapFreeWord`. -/
def isOverlapFreeFast : List α → Bool
  | [] => true
  | x :: xs => !isOverlapFreeFast.hasPrefix (x :: xs) && isOverlapFreeFast xs

lemma isOverlapFreeFast_def (w : List α) :
    isOverlapFreeFast w = match w with
      | [] => true
      | x :: xs => !isOverlapFreeFast.hasPrefix (x :: xs) && isOverlapFreeFast xs := by
  cases w <;> rfl

/-- `List.isOverlapFreeFast w = true` holds if and only if `w.IsOverlapFreeWord`. -/
@[simp, grind =]
theorem isOverlapFreeFast_eq_true_iff (w : List α) :
    isOverlapFreeFast w = true ↔ w.IsOverlapFreeWord := by
  induction w with
  | nil => simp [isOverlapFreeFast]
  | cons x xs ih =>
    simp only [isOverlapFreeFast, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, hasPrefixOverlap_eq_true_iff, ih, isOverlapFreeWord_iff]
    constructor
    · rintro ⟨hpref, htail⟩ u hu hov
      rcases infix_cons_iff.mp hu with hpre | hsub
      · exact hpref ⟨u, hov, hpre⟩
      · exact htail u hsub hov
    · intro h
      refine ⟨?_, fun u hu hov ↦ h u (hu.trans (suffix_cons x xs).isInfix) hov⟩
      rintro ⟨u, hov, hpre⟩
      exact h u hpre.isInfix hov

/-- Auxiliary three-pointer scan for nonempty prefix cubes in `xs`. -/
def isCubefreeFast.hasPrefixGo (xs : List α) (k : ℕ) (mid1 mid2 tail3 : List α) : Bool :=
  match tail3 with
  | [] => false
  | [_] => isSquarefreeFast.eqPrefix k xs mid1 && isSquarefreeFast.eqPrefix k xs mid2
  | [_, _] => isSquarefreeFast.eqPrefix k xs mid1 && isSquarefreeFast.eqPrefix k xs mid2
  | _ :: _ :: _ :: zs =>
    (isSquarefreeFast.eqPrefix k xs mid1 && isSquarefreeFast.eqPrefix k xs mid2) ||
      isCubefreeFast.hasPrefixGo xs (k + 1) mid1.tail mid2.tail.tail zs

private lemma hasPrefixCubeGo_eq_true_iff (xs : List α) :
    ∀ (tail3 mid1 mid2 : List α) (k : ℕ),
      0 < k → mid1 = xs.drop k → mid2 = xs.drop (2 * k) → tail3 = xs.drop (3 * k - 1) →
      (isCubefreeFast.hasPrefixGo xs k mid1 mid2 tail3 = true ↔
        ∃ m : ℕ, k ≤ m ∧ 3 * m ≤ xs.length ∧
          xs.take m = (xs.drop m).take m ∧ xs.take m = (xs.drop (2 * m)).take m)
  | [], _, _, k, hk, _, _, ht3 => by
    have hlen : xs.length ≤ 3 * k - 1 := by
      have := congrArg length ht3
      simp only [length_nil, length_drop] at this
      omega
    simp only [isCubefreeFast.hasPrefixGo, Bool.false_eq_true, false_iff, not_exists, not_and]
    omega
  | [_], mid1, mid2, k, hk, hm1, hm2, ht3 => by
    have hlen : xs.length = 3 * k := by
      have := congrArg length ht3
      simp only [length_cons, length_nil, length_drop] at this
      omega
    simp only [isCubefreeFast.hasPrefixGo, Bool.and_eq_true, eqPrefix_eq_true_iff, hm1, hm2,
      length_drop]
    constructor
    · rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
      exact ⟨k, le_rfl, by omega, h1, h2⟩
    · rintro ⟨m, hkm, hm3, h1, h2⟩
      obtain rfl : m = k := by omega
      exact ⟨⟨by omega, by omega, h1⟩, ⟨by omega, by omega, h2⟩⟩
  | [_, _], mid1, mid2, k, hk, hm1, hm2, ht3 => by
    have hlen : xs.length = 3 * k + 1 := by
      have := congrArg length ht3
      simp only [length_cons, length_nil, length_drop] at this
      omega
    simp only [isCubefreeFast.hasPrefixGo, Bool.and_eq_true, eqPrefix_eq_true_iff, hm1, hm2,
      length_drop]
    constructor
    · rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
      exact ⟨k, le_rfl, by omega, h1, h2⟩
    · rintro ⟨m, hkm, hm3, h1, h2⟩
      obtain rfl : m = k := by omega
      exact ⟨⟨by omega, by omega, h1⟩, ⟨by omega, by omega, h2⟩⟩
  | _ :: _ :: _ :: zs, mid1, mid2, k, hk, hm1, hm2, ht3 => by
    have hlen : 3 * k + 2 ≤ xs.length := by
      have := congrArg length ht3
      simp only [length_cons, length_drop] at this
      omega
    have hzs : zs = xs.drop (3 * (k + 1) - 1) := by
      have h3 := congrArg (drop 3) ht3
      rw [drop_drop, show 3 * k - 1 + 3 = 3 * (k + 1) - 1 by omega] at h3
      exact h3
    have hm1' : mid1.tail = xs.drop (k + 1) := by
      rw [← drop_one, hm1, drop_drop, add_comm k 1]
    have hm2' : mid2.tail.tail = xs.drop (2 * (k + 1)) := by
      rw [← drop_one, ← drop_one, hm2, drop_drop, drop_drop,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    rw [isCubefreeFast.hasPrefixGo, Bool.or_eq_true, Bool.and_eq_true, eqPrefix_eq_true_iff,
      eqPrefix_eq_true_iff, hm1', hm2',
      hasPrefixCubeGo_eq_true_iff xs zs (xs.drop (k + 1)) (xs.drop (2 * (k + 1))) (k + 1)
        (by omega) rfl rfl hzs,
      hm1, hm2, length_drop, length_drop]
    constructor
    · rintro (⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ | ⟨m, hkm, hm3, h1, h2⟩)
      · exact ⟨k, le_rfl, by omega, h1, h2⟩
      · exact ⟨m, by omega, hm3, h1, h2⟩
    · rintro ⟨m, hkm, hm3, h1, h2⟩
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact Or.inl ⟨⟨by omega, by omega, h1⟩, ⟨by omega, by omega, h2⟩⟩
      · exact Or.inr ⟨m, by omega, hm3, h1, h2⟩

/-- Returns `true` iff `xs` starts with a nonempty cube `u ++ u ++ u`. -/
def isCubefreeFast.hasPrefix : List α → Bool
  | [] => false
  | [_] => false
  | x :: y :: zs => isCubefreeFast.hasPrefixGo (x :: y :: zs) 1 (y :: zs) zs zs

private lemma hasPrefixCube_eq_true_iff (xs : List α) :
    isCubefreeFast.hasPrefix xs = true ↔ ∃ u : List α, u ≠ [] ∧ u ++ u ++ u <+: xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simp only [isCubefreeFast.hasPrefix, Bool.false_eq_true, prefix_nil, false_iff, not_exists,
      not_and]
    intro u hu happ
    exact hu (append_eq_nil_iff.mp (append_eq_nil_iff.mp happ).1).1
  · simp only [isCubefreeFast.hasPrefix, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro u hu hp
    have := length_pos_of_ne_nil hu
    have := hp.length_le
    simp only [length_append, length_singleton] at this
    omega
  · rw [isCubefreeFast.hasPrefix,
      hasPrefixCubeGo_eq_true_iff (x :: y :: zs) zs (y :: zs) zs 1 Nat.one_pos rfl rfl rfl]
    constructor
    · rintro ⟨m, hm, hm3, h1, h2⟩
      set w := x :: y :: zs
      refine ⟨w.take m, ne_nil_of_length_pos (by simp; omega), ⟨w.drop (3 * m), ?_⟩⟩
      have hs1 : w = w.take m ++ w.drop m := (take_append_drop m w).symm
      have hs2 : w.drop m = (w.drop m).take m ++ (w.drop m).drop m :=
        (take_append_drop m (w.drop m)).symm
      have hs3 : w.drop (2 * m) = (w.drop (2 * m)).take m ++ (w.drop (2 * m)).drop m :=
        (take_append_drop m (w.drop (2 * m))).symm
      rw [drop_drop, show m + m = 2 * m by omega] at hs2
      rw [drop_drop, show 2 * m + m = 3 * m by omega, ← h2] at hs3
      rw [← h1] at hs2
      conv_rhs => rw [hs1, hs2, hs3, ← append_assoc, ← append_assoc]
    · rintro ⟨u, hu, t, ht⟩
      refine ⟨u.length, length_pos_of_ne_nil hu, ?_, ?_, ?_⟩
      · have := congrArg length ht
        simp only [length_append] at this
        omega
      · rw [← ht, append_assoc, append_assoc, take_left, drop_left, take_left]
      · rw [← ht, show 2 * u.length = (u ++ u).length by simp [length_append]; omega,
          append_assoc, append_assoc, take_left, ← append_assoc, drop_left, take_left]

/-- Fast structural-recursion check deciding `List.IsCubefreeWord`. -/
def isCubefreeFast : List α → Bool
  | [] => true
  | x :: xs => !isCubefreeFast.hasPrefix (x :: xs) && isCubefreeFast xs

lemma isCubefreeFast_def (w : List α) :
    isCubefreeFast w = match w with
      | [] => true
      | x :: xs => !isCubefreeFast.hasPrefix (x :: xs) && isCubefreeFast xs := by
  cases w <;> rfl

/-- `List.isCubefreeFast w = true` holds if and only if `w.IsCubefreeWord`. -/
@[simp, grind =]
theorem isCubefreeFast_eq_true_iff (w : List α) :
    isCubefreeFast w = true ↔ w.IsCubefreeWord := by
  induction w with
  | nil => simp [isCubefreeFast]
  | cons x xs ih =>
    simp only [isCubefreeFast, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, hasPrefixCube_eq_true_iff, ih, isCubefreeWord_iff, isWordCube_iff]
    constructor
    · rintro ⟨hpref, htail⟩ u hu ⟨y, hy, rfl⟩
      rcases infix_cons_iff.mp hu with hpre | hsub
      · exact hpref ⟨y, hy, hpre⟩
      · exact htail (y ++ y ++ y) hsub ⟨y, hy, rfl⟩
    · intro h
      refine ⟨?_, fun u hu hcb ↦ h u (hu.trans (suffix_cons x xs).isInfix) hcb⟩
      rintro ⟨y, hy, hpre⟩
      exact h (y ++ y ++ y) hpre.isInfix ⟨y, hy, rfl⟩

/-- Auxiliary two-pointer scan for prefix weak squares starting with `a₀` in `a₀ :: tl`. -/
def isWeaklySquarefreeFast.hasPrefixGo (a₀ : α) (tl : List α) (k : ℕ)
    (mid oddTail : List α) : Bool :=
  match oddTail with
  | [] => false
  | [b] => decide (a₀ = b) && isSquarefreeFast.eqPrefix k tl mid
  | b :: _ :: zs =>
    (decide (a₀ = b) && isSquarefreeFast.eqPrefix k tl mid) ||
      isWeaklySquarefreeFast.hasPrefixGo a₀ tl (k + 1) mid.tail zs

private lemma hasPrefixWeakSquareGo_eq_true_iff (a₀ : α) (tl : List α) :
    ∀ (oddTail mid : List α) (k : ℕ),
      mid = tl.drop k → oddTail = tl.drop (2 * k) →
      (isWeaklySquarefreeFast.hasPrefixGo a₀ tl k mid oddTail = true ↔
        ∃ m : ℕ, k ≤ m ∧ 2 * m + 1 ≤ tl.length ∧
          tl[2 * m]? = some a₀ ∧ tl.take m = (tl.drop m).take m)
  | [], _, k, _, hodd => by
    have hlen : tl.length ≤ 2 * k := by
      have := congrArg length hodd
      simp only [length_nil, length_drop] at this
      omega
    simp only [isWeaklySquarefreeFast.hasPrefixGo, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    omega
  | [b], mid, k, hmid, hodd => by
    have hlen : tl.length = 2 * k + 1 := by
      have := congrArg length hodd
      simp only [length_cons, length_nil, length_drop] at this
      omega
    have hget : tl[2 * k]? = some b := by
      have := congrArg (·[0]?) hodd
      simpa only [getElem?_cons_zero, getElem?_drop, Nat.add_zero] using this.symm
    simp only [isWeaklySquarefreeFast.hasPrefixGo, Bool.and_eq_true, decide_eq_true_eq,
      eqPrefix_eq_true_iff, hmid, length_drop]
    constructor
    · rintro ⟨rfl, _, _, heq⟩
      exact ⟨k, le_rfl, by omega, hget, heq⟩
    · rintro ⟨m, hkm, hm2, ha, heq⟩
      obtain rfl : m = k := by omega
      rw [hget, Option.some.injEq] at ha
      exact ⟨ha.symm, by omega, by omega, heq⟩
  | b :: _ :: zs, mid, k, hmid, hodd => by
    have hlen : 2 * k + 2 ≤ tl.length := by
      have := congrArg length hodd
      simp only [length_cons, length_drop] at this
      omega
    have hget : tl[2 * k]? = some b := by
      have := congrArg (·[0]?) hodd
      simpa only [getElem?_cons_zero, getElem?_drop, Nat.add_zero] using this.symm
    have hzs : zs = tl.drop (2 * (k + 1)) := by
      have h2 := congrArg (drop 2) hodd
      rw [drop_drop, show 2 * k + 2 = 2 * (k + 1) by omega] at h2
      exact h2
    have hmt : mid.tail = tl.drop (k + 1) := by
      rw [← drop_one, hmid, drop_drop, add_comm k 1]
    rw [isWeaklySquarefreeFast.hasPrefixGo, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, eqPrefix_eq_true_iff, hmt,
      hasPrefixWeakSquareGo_eq_true_iff a₀ tl zs (tl.drop (k + 1)) (k + 1) rfl hzs,
      hmid, length_drop]
    constructor
    · rintro (⟨rfl, _, _, heq⟩ | ⟨m, hkm, hm2, ha, heq⟩)
      · exact ⟨k, le_rfl, by omega, hget, heq⟩
      · exact ⟨m, by omega, hm2, ha, heq⟩
    · rintro ⟨m, hkm, hm2, ha, heq⟩
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rw [hget, Option.some.injEq] at ha
        exact Or.inl ⟨ha.symm, by omega, by omega, heq⟩
      · exact Or.inr ⟨m, by omega, hm2, ha, heq⟩

/-- Returns `true` iff `xs` starts with a weak square `[a] ++ x ++ x ++ [a]`. -/
def isWeaklySquarefreeFast.hasPrefix : List α → Bool
  | [] => false
  | x :: xs => isWeaklySquarefreeFast.hasPrefixGo x xs 0 xs xs

private lemma hasPrefixWeakSquare_eq_true_iff (xs : List α) :
    isWeaklySquarefreeFast.hasPrefix xs = true ↔ ∃ u : List α, IsWeakSquare u ∧ u <+: xs := by
  cases xs with
  | nil =>
    simp only [isWeaklySquarefreeFast.hasPrefix, Bool.false_eq_true, prefix_nil, false_iff,
      not_exists, not_and]
    rintro u hws rfl
    exact hws.ne_nil rfl
  | cons a tl =>
    rw [isWeaklySquarefreeFast.hasPrefix,
      hasPrefixWeakSquareGo_eq_true_iff a tl tl tl 0 rfl rfl]
    constructor
    · rintro ⟨m, _, hm2, ha, heq⟩
      refine ⟨[a] ++ tl.take m ++ tl.take m ++ [a], ⟨a, tl.take m, rfl⟩, ⟨tl.drop (2 * m + 1), ?_⟩⟩
      have hget : tl[2 * m] = a := by
        rw [getElem?_eq_getElem hm2, Option.some.injEq] at ha
        exact ha
      have hs1 : tl = tl.take m ++ tl.drop m := (take_append_drop m tl).symm
      have hs2 : tl.drop m = (tl.drop m).take m ++ (tl.drop m).drop m :=
        (take_append_drop m (tl.drop m)).symm
      have hs3 : tl.drop (2 * m) = a :: tl.drop (2 * m + 1) := by
        rw [← hget]
        exact drop_eq_getElem_cons hm2
      rw [drop_drop, show m + m = 2 * m by omega, hs3, ← heq] at hs2
      conv_rhs => rw [← singleton_append, hs1, hs2]
      simp only [cons_append, nil_append, append_assoc]
    · rintro ⟨u, ⟨b, p, rfl⟩, t, ht⟩
      have hba : a = b := (cons.inj ht).1.symm
      subst hba
      have htl : tl = p ++ p ++ [a] ++ t := by
        have ht' : a :: (p ++ p ++ [a] ++ t) = a :: tl := by
          simpa only [cons_append, nil_append, append_assoc] using ht
        exact (cons.inj ht').2.symm
      refine ⟨p.length, Nat.zero_le _, ?_, ?_, ?_⟩
      · have := congrArg length htl
        simp only [length_append, length_singleton] at this
        omega
      · rw [htl, show p ++ p ++ [a] ++ t = (p ++ p) ++ ([a] ++ t) by simp [append_assoc],
          show 2 * p.length = (p ++ p).length by simp [length_append]; omega,
          getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      · rw [htl, show p ++ p ++ [a] ++ t = p ++ (p ++ ([a] ++ t)) by simp [append_assoc],
          take_left, drop_left, take_left]

/-- Fast structural-recursion check deciding `List.IsWeaklySquarefreeWord`. -/
def isWeaklySquarefreeFast : List α → Bool
  | [] => true
  | x :: xs => !isWeaklySquarefreeFast.hasPrefix (x :: xs) && isWeaklySquarefreeFast xs

lemma isWeaklySquarefreeFast_def (w : List α) :
    isWeaklySquarefreeFast w = match w with
      | [] => true
      | x :: xs => !isWeaklySquarefreeFast.hasPrefix (x :: xs) && isWeaklySquarefreeFast xs := by
  cases w <;> rfl

/-- `List.isWeaklySquarefreeFast w = true` holds if and only if `w.IsWeaklySquarefreeWord`. -/
@[simp, grind =]
theorem isWeaklySquarefreeFast_eq_true_iff (w : List α) :
    isWeaklySquarefreeFast w = true ↔ w.IsWeaklySquarefreeWord := by
  induction w with
  | nil => simp [isWeaklySquarefreeFast]
  | cons x xs ih =>
    simp only [isWeaklySquarefreeFast, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, hasPrefixWeakSquare_eq_true_iff, ih, isWeaklySquarefreeWord_iff]
    constructor
    · rintro ⟨hpref, htail⟩ u hu hws
      rcases infix_cons_iff.mp hu with hpre | hsub
      · exact hpref ⟨u, hws, hpre⟩
      · exact htail u hsub hws
    · intro h
      refine ⟨?_, fun u hu hws ↦ h u (hu.trans (suffix_cons x xs).isInfix) hws⟩
      rintro ⟨u, hws, hpre⟩
      exact h u hpre.isInfix hws

end FastCheckers

section BinaryLengthBound

private lemma no_cubefree_weaklySquarefree_bool6 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      ¬ (isCubefreeFast [b0, b1, b2, b3, b4, b5] = true ∧
         isWeaklySquarefreeFast [b0, b1, b2, b3, b4, b5] = true) := by
  decide

/-- Over `Bool`, every cubefree and weakly squarefree word has length at most `5`. -/
lemma length_le_five_of_isCubefreeWord_of_isWeaklySquarefreeWord_bool {w : List Bool}
    (hc : IsCubefreeWord w) (hws : IsWeaklySquarefreeWord w) : w.length ≤ 5 := by
  by_contra hlt
  have h6 : 6 ≤ w.length := by omega
  rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, rest⟩⟩⟩⟩⟩⟩
  all_goals simp only [length_cons, length_nil] at h6
  all_goals try omega
  have hpref : [b0, b1, b2, b3, b4, b5] <+: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest :=
    ⟨rest, rfl⟩
  have h1 : isCubefreeFast [b0, b1, b2, b3, b4, b5] = true :=
    (isCubefreeFast_eq_true_iff _).mpr (hc.of_prefix hpref)
  have h2 : isWeaklySquarefreeFast [b0, b1, b2, b3, b4, b5] = true :=
    (isWeaklySquarefreeFast_eq_true_iff _).mpr (hws.of_prefix hpref)
  exact no_cubefree_weaklySquarefree_bool6 b0 b1 b2 b3 b4 b5 ⟨h1, h2⟩

/-- Over any alphabet with at most `2` letters, every cubefree and weakly squarefree word has
length at most `5`. -/
lemma length_le_five_of_isCubefreeWord_of_isWeaklySquarefreeWord {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 2) {w : List α}
    (hc : IsCubefreeWord w) (hws : IsWeaklySquarefreeWord w) : w.length ≤ 5 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hcard : Fintype.card α ≤ Fintype.card Bool)
  rw [← length_map (f := f)]
  exact length_le_five_of_isCubefreeWord_of_isWeaklySquarefreeWord_bool
    (hc.map_of_injective f.injective) (hws.map_of_injective f.injective)

end BinaryLengthBound

end List
