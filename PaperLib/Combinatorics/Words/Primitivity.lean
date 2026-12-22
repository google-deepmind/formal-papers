module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.Period

/-!
# Word Powers, Periodicity, Primitivity, and Conjugacy Equational Laws

This module develops foundational combinatorics on finite words (`List α`) over an arbitrary
alphabet `α`, building on `List.IsPrimitive`, `List.cyclicShift`, and `List.periodicWord`
(`PaperLib.Combinatorics.Words.Christoffel`), `List.HasPeriod`
(`Mathlib.Data.List.PeriodicityLemma`), and `List.HasBoundedPeriod`
(`PaperLib.Combinatorics.Words.Period`), together with `List.IsRotated` (`~r`) and `List.Lex`.

## Main declarations

- **Word powers and periodic/rational prefixes**:
  `List.wordPow`, `List.wordPow_def`, `List.wordPow_zero`, `List.wordPow_succ`,
  `List.wordPow_one`, `List.wordPow_succ'`, `List.wordPow_add`, `List.wordPow_mul`,
  `List.length_wordPow`, `List.wordPow_nil`, `List.wordPow_eq_nil_iff`, `List.getElem_wordPow`,
  `List.wordPow_isPrefix_of_le`, `List.wordPow_isInfix_of_le`, `List.isRotated_wordPow`,
  `List.periodicPrefix`, `List.periodicPrefix_def`, `List.periodicPrefix_zero`,
  `List.periodicPrefix_nil`, `List.periodicPrefix_mul_length`, `List.length_periodicPrefix`,
  `List.getElem_periodicPrefix`, `List.periodicPrefix_eq_ofFn_periodicWord`,
  `List.periodicPrefix_isPrefix_of_le`, `List.periodicPrefix_isInfix_wordPow`,
  `List.periodicPrefix_rotate_isInfix_rotate_wordPow_two`, `List.ratPow`, `List.ratPow_def`,
  `List.ratPow_zero`, `List.ratPow_nil`, `List.ratPow_natCast`, `List.ratPow_div_length`,
  `List.length_ratPow`.
- **Periodic-prefix bridge**:
  `List.hasPeriod_iff_periodicPrefix`.
- **Conjugacy, primitivity, and unique primitive roots**:
  `List.isRotated_iff_exists_append`, `List.IsPrimitive.ne_nil`, `List.IsPrimitive.length_pos`,
  `List.IsPrimitive.rotate_eq_iff`, `List.IsPrimitive.rotate`, `List.IsPrimitive.isRotated`,
  `List.IsPrimitive.reverse`, `List.IsPrimitive.eq_of_wordPow_eq_wordPow`,
  `List.isPrimitive_iff_not_exists_wordPow`, `List.isPrimitive_iff_forall_eq_wordPow`,
  `List.IsPrimitive.nodup_map_range_rotate`, `List.IsPrimitive.card_cyclicShifts_eq_length`,
  `List.periodicPrefix_injOn_isRotated`, `List.primitiveRoot`,
  `List.primitiveRoot_def`, `List.primitiveRoot_nil`, `List.primitiveRoot_isPrimitive`,
  `List.wordPow_primitiveRoot`, `List.existsUnique_isPrimitive_wordPow`,
  `List.eq_of_periodicPrefix_eq`.
- **Lyndon–Schützenberger equational theorems**:
  `List.eq_wordPow_of_append_eq_append`, `List.eq_wordPow_of_append_eq_append_nonempty`,
  `List.not_exists_isPrimitive_wordPow_empty_nil`, `List.eq_append_of_append_eq_append`,
  `List.not_exists_eq_append_of_nil_left`, `List.not_exists_eq_append_of_nil_right`,
  `List.lyndon_schutzenberger_three_zero_exp_witness`.
- **Lexicographic order preservation and concrete witnesses**:
  `List.lex_append_left_iff`, `List.lex_append_right_iff_of_length_eq`,
  `List.lex_wordPow_iff`, `List.lex_periodicPrefix_iff`, and concrete `List Bool` witnesses.

## References

* Srečko Brlek, Shuo Li, *On the number of squares in a finite word*, arXiv:2204.10204 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Conjugacy characterization -/

section ConjugacyBasic

variable {α : Type*}

/-- Two finite words `u` and `v` are cyclic conjugates (`u ~r v`) if and only if they decompose as
`u = x ++ y` and `v = y ++ x` for some words `x, y : List α`. -/
theorem isRotated_iff_exists_append {u v : List α} :
    u ~r v ↔ ∃ x y : List α, u = x ++ y ∧ v = y ++ x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    refine ⟨u.take (n % u.length), u.drop (n % u.length), ?_, ?_⟩
    · exact (take_append_drop (n % u.length) u).symm
    · exact rotate_eq_drop_append_take_mod
  · rintro ⟨x, y, rfl, rfl⟩
    exact isRotated_append

end ConjugacyBasic

/-! ### Word powers, periodic prefixes, and rational powers -/

section WordPowers

variable {α : Type*}

/-- The `k`-th concatenation power `u^k` of a finite word `u : List α`. -/
def wordPow (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => u ++ u.wordPow k

lemma wordPow_def (u : List α) (k : ℕ) :
    u.wordPow k = match k with
      | 0 => []
      | k + 1 => u ++ u.wordPow k := by
  cases k <;> rfl

@[simp, grind =] lemma wordPow_zero (u : List α) : u.wordPow 0 = [] := rfl

@[simp, grind =] lemma wordPow_succ (u : List α) (k : ℕ) :
    u.wordPow (k + 1) = u ++ u.wordPow k := rfl

@[grind =] lemma wordPow_one (u : List α) : u.wordPow 1 = u := append_nil u

/-- Right-associative recursion for `wordPow`: `u^(k + 1) = u^k ++ u`. -/
lemma wordPow_succ' (u : List α) (k : ℕ) : u.wordPow (k + 1) = u.wordPow k ++ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc u.wordPow (k + 2) = u ++ u.wordPow (k + 1) := rfl
      _ = u ++ (u.wordPow k ++ u) := by rw [ih]
      _ = (u ++ u.wordPow k) ++ u := (append_assoc u (u.wordPow k) u).symm
      _ = u.wordPow (k + 1) ++ u := rfl

/-- Exponent addition law for word concatenation powers: `u^(j + k) = u^j ++ u^k`. -/
lemma wordPow_add (u : List α) (j k : ℕ) : u.wordPow (j + k) = u.wordPow j ++ u.wordPow k := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, append_assoc]

/-- Exponent multiplication law for word concatenation powers: `u^(j * k) = (u^j)^k`. -/
lemma wordPow_mul (u : List α) (j k : ℕ) : u.wordPow (j * k) = (u.wordPow j).wordPow k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, wordPow_add, ih, wordPow_succ']

/-- The length of `u.wordPow k` is `k * u.length`. -/
@[simp, grind =] lemma length_wordPow (u : List α) (k : ℕ) :
    (u.wordPow k).length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [Nat.succ_mul, Nat.add_comm, ih]

@[simp, grind =] lemma wordPow_nil (k : ℕ) : ([] : List α).wordPow k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp, grind =] lemma wordPow_eq_nil_iff {u : List α} {k : ℕ} :
    u.wordPow k = [] ↔ k = 0 ∨ u = [] := by
  cases k with
  | zero => simp
  | succ k => cases u <;> simp

/-- Indexing into a word power `u.wordPow k` wraps modulo `u.length`. -/
lemma getElem_wordPow {u : List α} {k i : ℕ} (hi : i < (u.wordPow k).length) :
    (u.wordPow k)[i] =
      u[i % u.length]'(Nat.mod_lt i (by
        rw [length_wordPow] at hi
        exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi)) := by
  have hu : 0 < u.length := by
    rw [length_wordPow] at hi
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    by_cases hlt : i < u.length
    · simp only [wordPow_succ, getElem_append_left hlt, Nat.mod_eq_of_lt hlt]
    · have hle : u.length ≤ i := Nat.le_of_not_lt hlt
      have hi' : i - u.length < (u.wordPow k).length := by
        rw [length_wordPow] at hi ⊢; rw [Nat.succ_mul] at hi; omega
      simp only [wordPow_succ, getElem_append_right hle]
      rw [ih hi']
      congr 1; rw [Nat.mod_eq_sub_mod hle]

/-- Monotonicity of word powers under the prefix order. -/
lemma wordPow_isPrefix_of_le (u : List α) {j k : ℕ} (h : j ≤ k) :
    u.wordPow j <+: u.wordPow k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wordPow_add]
  exact prefix_append _ _

/-- Monotonicity of word powers under the infix (factor) order. -/
lemma wordPow_isInfix_of_le (u : List α) {j k : ℕ} (h : j ≤ k) :
    u.wordPow j <:+: u.wordPow k :=
  (wordPow_isPrefix_of_le u h).isInfix

private lemma append_wordPow_succ (x y : List α) (k : ℕ) :
    (x ++ y).wordPow (k + 1) = x ++ (y ++ x).wordPow k ++ y := by
  induction k with
  | zero => simp
  | succ k ih => rw [wordPow_succ, ih]; simp only [append_assoc, wordPow_succ]

private lemma wordPow_rotate_length (u : List α) (k : ℕ) :
    (u.wordPow k).rotate u.length = u.wordPow k := by
  cases k with
  | zero => simp
  | succ k =>
    nth_rw 1 [wordPow_succ]
    rw [rotate_append_length_eq, ← wordPow_succ']

/-- Cyclic conjugacy is preserved by taking `k`-th concatenation powers. -/
theorem isRotated_wordPow {u v : List α} (h : u ~r v) (k : ℕ) : u.wordPow k ~r v.wordPow k := by
  obtain ⟨x, y, rfl, rfl⟩ := isRotated_iff_exists_append.mp h
  cases k with
  | zero => simp
  | succ k =>
    rw [append_wordPow_succ, append_assoc]
    refine IsRotated.trans isRotated_append ?_
    rw [append_assoc, ← wordPow_succ']

/-- Length-`m` periodic prefix of a word `u`, defined as `u^(m / |u|) ++ u.take (m % |u|)`
(totalized so that `periodicPrefix [] m = []`). -/
def periodicPrefix (u : List α) (m : ℕ) : List α :=
  u.wordPow (m / u.length) ++ u.take (m % u.length)

lemma periodicPrefix_def (u : List α) (m : ℕ) :
    periodicPrefix u m = u.wordPow (m / u.length) ++ u.take (m % u.length) := rfl

@[simp, grind =] lemma periodicPrefix_zero (u : List α) : u.periodicPrefix 0 = [] := by
  simp [periodicPrefix]

@[simp, grind =] lemma periodicPrefix_nil (m : ℕ) :
    ([] : List α).periodicPrefix m = [] := by
  simp [periodicPrefix]

/-- At multiples of `u.length`, `periodicPrefix` coincides with `wordPow`. -/
lemma periodicPrefix_mul_length (u : List α) (k : ℕ) :
    u.periodicPrefix (k * u.length) = u.wordPow k := by
  rcases eq_or_ne u [] with rfl | hu
  · simp
  · simp [periodicPrefix, Nat.mul_div_cancel k (length_pos_of_ne_nil hu)]

/-- For a nonempty word `u`, `u.periodicPrefix m` has exact length `m`. -/
@[simp, grind =] lemma length_periodicPrefix {u : List α} (hu : u ≠ []) (m : ℕ) :
    (u.periodicPrefix m).length = m := by
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  simp only [periodicPrefix, length_append, length_wordPow, length_take]
  rw [Nat.min_eq_left (Nat.mod_lt m hpos).le]
  have hdiv := Nat.div_add_mod m u.length
  rw [Nat.mul_comm] at hdiv
  exact hdiv

/-- For a nonempty word `u`, the `i`-th entry of `u.periodicPrefix m` equals
`periodicWord u hu i`. -/
lemma getElem_periodicPrefix {u : List α} (hu : u ≠ []) {m i : ℕ}
    (hi : i < (u.periodicPrefix m).length) :
    (u.periodicPrefix m)[i] = periodicWord u hu i := by
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  have hm : i < m := by simpa [length_periodicPrefix hu] using hi
  simp only [periodicPrefix] at hi ⊢
  by_cases hlt : i < (u.wordPow (m / u.length)).length
  · rw [getElem_append_left hlt, getElem_wordPow hlt, periodicWord_def]
  · have hle : (u.wordPow (m / u.length)).length ≤ i := Nat.le_of_not_lt hlt
    rw [getElem_append_right hle, getElem_take, periodicWord_def]
    simp only [length_wordPow] at hle ⊢
    congr 1
    have hdiv : m / u.length * u.length + m % u.length = m := by
      have := Nat.div_add_mod m u.length; rw [Nat.mul_comm] at this; exact this
    have hlt_sub : i - m / u.length * u.length < u.length := by
      have := Nat.mod_lt m hpos; omega
    have hi_eq : i = (i - m / u.length * u.length) + m / u.length * u.length := by omega
    conv_rhs => rw [hi_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_sub]

/-- Characterization of `u.periodicPrefix m` as the length-`m` prefix `List.ofFn` of
`periodicWord u hu`. -/
lemma periodicPrefix_eq_ofFn_periodicWord {u : List α} (hu : u ≠ []) (m : ℕ) :
    u.periodicPrefix m = ofFn (fun i : Fin m ↦ periodicWord u hu i) := by
  refine ext_getElem (by simp [length_periodicPrefix hu]) fun i hi _ ↦ ?_
  simp [getElem_periodicPrefix hu hi]

/-- Prefix monotonicity of `periodicPrefix`: `m ≤ n` implies
`u.periodicPrefix m <+: u.periodicPrefix n`. -/
lemma periodicPrefix_isPrefix_of_le (u : List α) {m n : ℕ} (h : m ≤ n) :
    u.periodicPrefix m <+: u.periodicPrefix n := by
  rcases eq_or_ne u [] with rfl | hu
  · simp
  · rw [prefix_iff_eq_take]
    refine ext_getElem ?_ fun i hi _ ↦ ?_
    · simp [length_periodicPrefix hu, Nat.min_eq_left h]
    · have hi_n : i < (u.periodicPrefix n).length := by
        rw [length_periodicPrefix hu] at hi ⊢; omega
      rw [getElem_take, getElem_periodicPrefix hu hi, getElem_periodicPrefix hu hi_n]

/-- Any periodic prefix of length `m ≤ k * u.length` is a factor (in fact prefix) of
`u.wordPow k`. -/
lemma periodicPrefix_isInfix_wordPow {u : List α} {m k : ℕ} (h : m ≤ k * u.length) :
    u.periodicPrefix m <:+: u.wordPow k :=
  (by simpa [periodicPrefix_mul_length] using periodicPrefix_isPrefix_of_le u h :
    u.periodicPrefix m <+: u.wordPow k).isInfix

/-- **Rotation-window infix characterization**: for a nonempty word `u` and `i : ℕ`, if the cyclic
offsets `(r + s) % u.length` for `1 ≤ s < i` avoid `j % u.length`, then the periodic prefix
`(u.rotate r).periodicPrefix (u.length + i)` is a contiguous factor of `(u.rotate j).wordPow 2`. -/
theorem periodicPrefix_rotate_isInfix_rotate_wordPow_two {u : List α} (hu : u ≠ [])
    (r j : ℕ) {i : ℕ}
    (havoid : ∀ s, 1 ≤ s → s < i → (r + s) % u.length ≠ j % u.length) :
    (u.rotate r).periodicPrefix (u.length + i) <:+: (u.rotate j).wordPow 2 := by
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  set n := u.length
  set d := (r % n + (n - j % n)) % n
  have hd_lt : d < n := Nat.mod_lt _ hpos
  have hjd : (j + d) % n = r % n := by
    rw [Nat.add_mod, show d % n = d from Nat.mod_eq_of_lt hd_lt]
    have hj_lt : j % n < n := Nat.mod_lt j hpos
    have hsum : j % n + (r % n + (n - j % n)) = r % n + n := by omega
    rw [Nat.add_mod_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt r hpos)]
  have hdi : d + i ≤ n := by
    by_contra hgt
    have hlt : n < d + i := Nat.lt_of_not_ge hgt
    set s := n - d
    have hhit : (r + s) % n = j % n := by
      rw [Nat.add_mod, ← hjd, ← Nat.add_mod, show j + d + s = j + n by omega, Nat.add_mod_right]
    exact havoid s (by omega) (by omega) hhit
  set W := (u.rotate j).wordPow 2
  set L := (u.rotate r).periodicPrefix (n + i)
  have hWlen : W.length = 2 * n := by simp [W, n, two_mul]
  have hr_ne : u.rotate r ≠ [] := by simpa [rotate_eq_nil_iff] using hu
  have hj_ne : u.rotate j ≠ [] := by simpa [rotate_eq_nil_iff] using hu
  have hLlen : L.length = n + i := length_periodicPrefix hr_ne (n + i)
  have hLM : L = (W.drop d).take (n + i) := by
    refine ext_getElem ?_ fun t ht _ ↦ ?_
    · simp only [hLlen, length_take, length_drop, hWlen]; omega
    · have hdt_W : d + t < W.length := by rw [hWlen]; rw [hLlen] at ht; omega
      rw [getElem_take, getElem_drop]
      change L[t]'ht = W[d + t]'hdt_W
      rw [getElem_periodicPrefix hr_ne ht, periodicWord_rotate u hu, getElem_wordPow hdt_W]
      have hmod_r : (u.rotate j)[(d + t) % (u.rotate j).length]'(Nat.mod_lt _
          (length_pos_of_ne_nil hj_ne)) = periodicWord (u.rotate j) hj_ne (d + t) := by
        simp only [periodicWord_def]
      rw [hmod_r, periodicWord_rotate u hu, periodicWord_def, periodicWord_def]
      congr 1
      rw [Nat.add_mod t r, ← hjd, ← Nat.add_mod]
      exact congrArg (· % n) (by omega)
  refine ⟨W.take d, W.drop (d + (n + i)), ?_⟩
  rw [hLM, append_assoc, ← drop_drop, take_append_drop, take_append_drop]

/-- The rational power `u^q` of a word `u : List α` at exponent `q : ℚ`, defined as
`u.periodicPrefix ⌊q * u.length⌋₊` for `q ≥ 0` and `[]` for `q < 0`. -/
def ratPow (u : List α) (q : ℚ) : List α :=
  if 0 ≤ q then u.periodicPrefix ⌊q * u.length⌋₊ else []

lemma ratPow_def (u : List α) (q : ℚ) :
    u.ratPow q = if 0 ≤ q then u.periodicPrefix ⌊q * u.length⌋₊ else [] := rfl

@[simp, grind =] lemma ratPow_zero (u : List α) : u.ratPow 0 = [] := by
  simp [ratPow]

@[simp, grind =] lemma ratPow_nil (q : ℚ) : ([] : List α).ratPow q = [] := by
  by_cases hq : 0 ≤ q <;> simp [ratPow, hq]

/-- On natural-number exponents, `ratPow` agrees with `wordPow`. -/
lemma ratPow_natCast (u : List α) (n : ℕ) : u.ratPow (n : ℚ) = u.wordPow n := by
  have hq : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  simp only [ratPow, hq, ↓reduceIte, ← Nat.cast_mul, Nat.floor_natCast, periodicPrefix_mul_length]

/-- For a nonempty word `u`, `u.ratPow (m / u.length) = u.periodicPrefix m`. -/
lemma ratPow_div_length {u : List α} (hu : u ≠ []) (m : ℕ) :
    u.ratPow ((m : ℚ) / u.length) = u.periodicPrefix m := by
  have hpos : (0 : ℚ) < u.length := Nat.cast_pos.mpr (length_pos_of_ne_nil hu)
  have hq : (0 : ℚ) ≤ (m : ℚ) / u.length := div_nonneg (Nat.cast_nonneg m) hpos.le
  simp only [ratPow, hq, ↓reduceIte, div_mul_cancel₀ _ hpos.ne', Nat.floor_natCast]

/-- Exact length of `u.ratPow q` when `0 ≤ q`, `u ≠ []`, and `q * u.length` is a natural number. -/
lemma length_ratPow {u : List α} (hu : u ≠ []) {q : ℚ} (hq : 0 ≤ q)
    (hm : ∃ m : ℕ, q * u.length = m) :
    ((u.ratPow q).length : ℚ) = q * u.length := by
  rcases hm with ⟨m, hm⟩
  simp only [ratPow, hq, ↓reduceIte, hm, Nat.floor_natCast, length_periodicPrefix hu]

end WordPowers

/-! ### Periodic-prefix characterization of `List.HasPeriod` -/

section WordPeriods

variable {α : Type*}

/-- For `0 < p ≤ w.length`, `w.HasPeriod p` holds if and only if
`(w.take p).periodicPrefix w.length = w`. -/
lemma hasPeriod_iff_periodicPrefix {w : List α} {p : ℕ} (hp0 : 0 < p)
    (hp : p ≤ w.length) : w.HasPeriod p ↔ (w.take p).periodicPrefix w.length = w := by
  have htake_ne : w.take p ≠ [] := by
    intro h
    have hlen := congrArg length h
    simp only [length_take, length_nil, Nat.min_eq_left hp] at hlen
    omega
  have htake_len : (w.take p).length = p := by simp [Nat.min_eq_left hp]
  rw [hasPeriod_iff_forall_getElem?_mod]
  constructor
  · intro hper
    refine ext_getElem (by rw [length_periodicPrefix htake_ne]) fun i hi _ ↦ ?_
    have hi_w : i < w.length := by simpa [length_periodicPrefix htake_ne] using hi
    have hmod_lt : i % p < p := Nat.mod_lt i hp0
    have hmod := hper i hi_w
    rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem (by omega), Option.some.injEq] at hmod
    rw [getElem_periodicPrefix htake_ne hi, periodicWord_def]
    simp only [htake_len, getElem_take]
    exact hmod.symm
  · intro heq i hi_w
    have hmod_lt : i % p < p := Nat.mod_lt i hp0
    have hi1 : i < ((w.take p).periodicPrefix w.length).length := by
      rw [length_periodicPrefix htake_ne]; exact hi_w
    have hpref := congrArg (fun l : List α ↦ l[i]?) heq
    rw [getElem?_eq_getElem hi1, getElem?_eq_getElem hi_w, Option.some.injEq,
      getElem_periodicPrefix htake_ne hi1, periodicWord_def] at hpref
    simp only [htake_len, getElem_take] at hpref
    rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem (by omega), Option.some.injEq]
    exact hpref.symm

end WordPeriods

/-! ### Primitivity API and unique primitive roots -/

section Primitivity

variable {α : Type*}

/-- A primitive word is nonempty. -/
lemma IsPrimitive.ne_nil {w : List α} (hw : w.IsPrimitive) : w ≠ [] :=
  (isPrimitive_iff.mp hw).1

/-- A primitive word has strictly positive length. -/
lemma IsPrimitive.length_pos {w : List α} (hw : w.IsPrimitive) : 0 < w.length :=
  length_pos_of_ne_nil hw.ne_nil

/-- A primitive word `w` is fixed by `rotate d` if and only if `w.length ∣ d`. -/
lemma IsPrimitive.rotate_eq_iff {w : List α} (hw : w.IsPrimitive) {d : ℕ} :
    w.rotate d = w ↔ w.length ∣ d := by
  constructor
  · intro hrot
    have hmod : w.rotate (d % w.length) = w := by rwa [rotate_mod]
    rcases Nat.eq_zero_or_pos (d % w.length) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact absurd hmod ((isPrimitive_iff.mp hw).2 (d % w.length) hpos (Nat.mod_lt d hw.length_pos))
  · rintro ⟨k, rfl⟩
    exact rotate_length_mul w k

/-- Cyclic shifts preserve primitivity. -/
lemma IsPrimitive.rotate {w : List α} (hw : w.IsPrimitive) (k : ℕ) : (w.rotate k).IsPrimitive := by
  refine isPrimitive_iff.mpr ⟨by simpa [rotate_eq_nil_iff] using hw.ne_nil, fun d hd0 hdl hrot ↦ ?_⟩
  rw [length_rotate] at hdl
  rw [rotate_rotate, Nat.add_comm, ← rotate_rotate, rotate_eq_rotate] at hrot
  exact (isPrimitive_iff.mp hw).2 d hd0 hdl hrot

/-- Cyclic conjugacy (`~r`) preserves primitivity. -/
lemma IsPrimitive.isRotated {u v : List α} (hu : u.IsPrimitive) (h : u ~r v) : v.IsPrimitive := by
  obtain ⟨k, rfl⟩ := h
  exact hu.rotate k

/-- Reversal preserves primitivity. -/
lemma IsPrimitive.reverse {w : List α} (hw : w.IsPrimitive) : w.reverse.IsPrimitive := by
  refine isPrimitive_iff.mpr
    ⟨by simpa [reverse_eq_nil_iff] using hw.ne_nil, fun d hd0 hdl hrot ↦ ?_⟩
  rw [length_reverse] at hdl
  rw [rotate_reverse, Nat.mod_eq_of_lt hdl] at hrot
  have hrev := congrArg List.reverse hrot
  rw [reverse_reverse, reverse_reverse] at hrev
  exact (isPrimitive_iff.mp hw).2 (w.length - d) (Nat.sub_pos_of_lt hdl)
    (Nat.sub_lt hw.length_pos hd0) hrev

private lemma hasPeriod_of_rotate_eq {w : List α} {d : ℕ}
    (hrot : w.rotate d = w) : w.HasPeriod d := by
  rw [hasPeriod_iff_getElem?]
  intro i hi
  have hi_w : i < w.length := by omega
  have hid : i + d < w.length := by omega
  have h1 : (w.rotate d)[i]? = w[i]? := by simp only [hrot]
  rw [getElem?_eq_getElem (by rw [length_rotate]; exact hi_w), getElem?_eq_getElem hi_w,
    Option.some.injEq, getElem_rotate] at h1
  simp only [Nat.mod_eq_of_lt hid] at h1
  rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem hid, Option.some.injEq]
  exact h1.symm

private lemma IsPrimitive.eq_of_hasPeriod_dvd {p : List α} (hp : p.IsPrimitive) {g : ℕ}
    (hg0 : 0 < g) (hg : p.HasPeriod g) (hdvd : g ∣ p.length) : p.length = g := by
  have hle : g ≤ p.length := Nat.le_of_dvd hp.length_pos hdvd
  have hpref := (hasPeriod_iff_periodicPrefix hg0 hle).mp hg
  have htake_len : (p.take g).length = g := by simp [hle]
  have hmul : (p.length / g) * (p.take g).length = p.length := by
    rw [htake_len]; exact Nat.div_mul_cancel hdvd
  have hp_pow : (p.take g).wordPow (p.length / g) = p := by
    rw [← periodicPrefix_mul_length, hmul, hpref]
  have hrot_g : p.rotate (p.take g).length = p := calc
    p.rotate (p.take g).length
      = ((p.take g).wordPow (p.length / g)).rotate (p.take g).length := by nth_rw 1 [← hp_pow]
    _ = (p.take g).wordPow (p.length / g) := wordPow_rotate_length (p.take g) (p.length / g)
    _ = p := hp_pow
  rw [htake_len] at hrot_g
  exact Nat.dvd_antisymm (hp.rotate_eq_iff.mp hrot_g) hdvd

/-- Unique primitive power representation: if `p` and `q` are primitive and `p^i = q^j` for
positive exponents `i, j > 0`, then `p = q` and `i = j`. -/
theorem IsPrimitive.eq_of_wordPow_eq_wordPow {p q : List α} (hp : p.IsPrimitive)
    (hq : q.IsPrimitive) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (h : p.wordPow i = q.wordPow j) : p = q ∧ i = j := by
  set w := p.wordPow i
  have hw_len : w.length = i * p.length := length_wordPow p i
  have hq_len : w.length = j * q.length := by rw [h, length_wordPow]
  have hw_pos : 0 < w.length := by rw [hw_len]; exact Nat.mul_pos hi hp.length_pos
  have hper_p : w.HasPeriod p.length := by
    rw [hasPeriod_iff_getElem?]
    intro t ht
    have ht_w : t < w.length := by omega
    have htp_w : t + p.length < w.length := by omega
    have ht1 : t < (p.wordPow i).length := ht_w
    have ht2 : t + p.length < (p.wordPow i).length := htp_w
    rw [getElem?_eq_getElem ht_w, getElem?_eq_getElem htp_w, Option.some.injEq]
    change (p.wordPow i)[t]'ht1 = (p.wordPow i)[t + p.length]'ht2
    simp only [getElem_wordPow ht1, getElem_wordPow ht2, Nat.add_mod_right]
  have hper_q : w.HasPeriod q.length := by
    rw [hasPeriod_iff_getElem?]
    intro t ht
    have hw_j : w.length = (q.wordPow j).length := by rw [h]
    have ht_w : t < w.length := by omega
    have htq_w : t + q.length < w.length := by omega
    have ht1 : t < (q.wordPow j).length := hw_j ▸ ht_w
    have ht2 : t + q.length < (q.wordPow j).length := hw_j ▸ htq_w
    rw [getElem?_eq_getElem ht_w, getElem?_eq_getElem htq_w, Option.some.injEq]
    have h1 : w[t]'ht_w = (q.wordPow j)[t]'ht1 := by simp [w, h]
    have h2 : w[t + q.length]'htq_w = (q.wordPow j)[t + q.length]'ht2 := by simp [w, h]
    rw [h1, h2]
    simp only [getElem_wordPow ht1, getElem_wordPow ht2, Nat.add_mod_right]
  set g := Nat.gcd p.length q.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hp.length_pos
  have hg_dvd_p : g ∣ p.length := Nat.gcd_dvd_left _ _
  have hg_dvd_q : g ∣ q.length := Nat.gcd_dvd_right _ _
  have hlcm_dvd : Nat.lcm p.length q.length ∣ w.length :=
    Nat.lcm_dvd ⟨i, by rw [hw_len, Nat.mul_comm]⟩ ⟨j, by rw [hq_len, Nat.mul_comm]⟩
  have hlcm_le : Nat.lcm p.length q.length ≤ w.length := Nat.le_of_dvd hw_pos hlcm_dvd
  have hbound : p.length + q.length - g ≤ w.length := by
    set a := p.length / g
    set b := q.length / g
    have ha : a * g = p.length := Nat.div_mul_cancel hg_dvd_p
    have hb : b * g = q.length := Nat.div_mul_cancel hg_dvd_q
    have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hp.length_pos hg_dvd_p) hg_pos
    have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd hq.length_pos hg_dvd_q) hg_pos
    have hlcm_eq : Nat.lcm p.length q.length = a * b * g := by
      have : Nat.lcm p.length q.length * g = (a * b * g) * g := by
        rw [Nat.lcm_mul_gcd, ← ha, ← hb]; ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos this
    have h_ab' : a + b ≤ a * b + 1 := by nlinarith
    have h_ab : a + b - 1 ≤ a * b := by omega
    have h_mul_le : (a + b - 1) * g ≤ a * b * g := Nat.mul_le_mul_right g h_ab
    have h_eq : (a + b - 1) * g = p.length + q.length - g := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.add_mul, ha, hb]
    omega
  have hw_g : w.HasPeriod g := hper_p.gcd hper_q hbound
  have hp_pref : p <+: w := by
    simpa [wordPow_one] using wordPow_isPrefix_of_le p hi
  have hq_pref : q <+: w := by
    simpa [wordPow_one, ← h] using wordPow_isPrefix_of_le q hj
  have hp_g : p.length = g := hp.eq_of_hasPeriod_dvd hg_pos (hw_g.infix hp_pref.isInfix) hg_dvd_p
  have hq_g : q.length = g := hq.eq_of_hasPeriod_dvd hg_pos (hw_g.infix hq_pref.isInfix) hg_dvd_q
  have hpq_len : p.length = q.length := hp_g.trans hq_g.symm
  have hpq : p = q := by
    have ht := congrArg (List.take p.length) h
    have hp1 : (p.wordPow i).take p.length = p := by
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [wordPow_succ, take_left]
    have hq1 : (q.wordPow j).take p.length = q := by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [wordPow_succ, hpq_len, take_left]
    rwa [hp1, hq1] at ht
  have hij : i = j := by
    have hlen : i * p.length = j * p.length := by rw [← hw_len, hq_len, hpq_len]
    exact Nat.eq_of_mul_eq_mul_right hp.length_pos hlen
  exact ⟨hpq, hij⟩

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
          _ = w := by rw [Nat.div_add_mod, hb]
      exact ih (b % a) (Nat.mod_lt b hpos) a hmod ha

/-- A word `w` is primitive if and only if it is nonempty and cannot be written as `u.wordPow k`
for any `u : List α` and `2 ≤ k`. -/
theorem isPrimitive_iff_not_exists_wordPow {w : List α} :
    w.IsPrimitive ↔ w ≠ [] ∧ ¬ ∃ u : List α, ∃ k : ℕ, 2 ≤ k ∧ w = u.wordPow k := by
  constructor
  · intro hw
    refine ⟨hw.ne_nil, ?_⟩
    rintro ⟨u, k, hk, rfl⟩
    have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hw
    have hu_pos : 0 < u.length := length_pos_of_ne_nil hu_ne
    have hlt : u.length < (u.wordPow k).length := by rw [length_wordPow]; nlinarith
    exact (isPrimitive_iff.mp hw).2 u.length hu_pos hlt (wordPow_rotate_length u k)
  · rintro ⟨hw, hnopow⟩
    refine isPrimitive_iff.mpr ⟨hw, fun d hd0 hdl hrot ↦ hnopow ?_⟩
    set g := Nat.gcd d w.length
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w.length hd0
    have hg_lt : g < w.length := lt_of_le_of_lt (Nat.gcd_le_left w.length hd0) hdl
    have hg_dvd : g ∣ w.length := Nat.gcd_dvd_right d w.length
    have hpref := (hasPeriod_iff_periodicPrefix hg_pos hg_lt.le).mp
      (hasPeriod_of_rotate_eq (rotate_gcd_eq_self d w.length hrot (rotate_length w)))
    have htake_len : (w.take g).length = g := by simp [hg_lt.le]
    have hmul : (w.length / g) * (w.take g).length = w.length := by
      rw [htake_len]; exact Nat.div_mul_cancel hg_dvd
    refine ⟨w.take g, w.length / g, ?_, by rw [← periodicPrefix_mul_length, hmul, hpref]⟩
    have hmul' : (w.length / g) * g = w.length := Nat.div_mul_cancel hg_dvd
    by_contra hlt2
    have hle1 : w.length / g ≤ 1 := Nat.le_of_not_lt hlt2
    have : w.length ≤ g := calc w.length = (w.length / g) * g := hmul'.symm
      _ ≤ 1 * g := Nat.mul_le_mul_right g hle1
      _ = g := Nat.one_mul g
    omega

/-- A word `w` is primitive if and only if it is nonempty and every representation
`w = u.wordPow k` forces `u = w` and `k = 1`. -/
theorem isPrimitive_iff_forall_eq_wordPow {w : List α} :
    w.IsPrimitive ↔ w ≠ [] ∧ ∀ u : List α, ∀ k : ℕ, w = u.wordPow k → u = w ∧ k = 1 := by
  rw [isPrimitive_iff_not_exists_wordPow]
  refine and_congr_right fun hw ↦ ⟨?_, ?_⟩
  · intro hnopow u k hwk
    rcases k with _ | _ | k
    · simp only [wordPow_zero] at hwk; exact absurd hwk hw
    · simp only [wordPow_succ, wordPow_zero, append_nil] at hwk; exact ⟨hwk.symm, rfl⟩
    · exact absurd ⟨u, k + 2, Nat.le_add_left 2 k, hwk⟩ hnopow
  · rintro hforall ⟨u, k, hk, hwk⟩
    have hk1 := (hforall u k hwk).2
    omega

private lemma IsPrimitive.rotate_eq_rotate_iff {p : List α} (hp : p.IsPrimitive) {i j : ℕ} :
    p.rotate i = p.rotate j ↔ i % p.length = j % p.length := by
  rw [← rotate_mod p i, ← rotate_mod p j]
  constructor
  · intro h
    have hle : ∀ a b, a < p.length → b < p.length → a ≤ b →
        p.rotate a = p.rotate b → a = b := fun a b _ hb hab hrot ↦ by
      have hfix : (p.rotate a).rotate (b - a) = p.rotate a := by
        rw [rotate_rotate, Nat.add_sub_cancel' hab, hrot]
      have hdvd : (p.rotate a).length ∣ (b - a) := (hp.rotate a).rotate_eq_iff.mp hfix
      rw [length_rotate] at hdvd
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total (i % p.length) (j % p.length) with hab | hab
    · exact hle _ _ (Nat.mod_lt i hp.length_pos) (Nat.mod_lt j hp.length_pos) hab h
    · exact (hle _ _ (Nat.mod_lt j hp.length_pos) (Nat.mod_lt i hp.length_pos) hab h.symm).symm
  · intro h; rw [h]

/-- The list of `p.length` cyclic shifts of a primitive word `p` has no duplicates. -/
theorem IsPrimitive.nodup_map_range_rotate {p : List α} (hp : p.IsPrimitive) :
    ((range p.length).map p.rotate).Nodup := by
  rw [nodup_map_iff_inj_on nodup_range]
  intro i hi j hj h
  rw [mem_range] at hi hj
  have hmod := hp.rotate_eq_rotate_iff.mp h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

/-- A primitive word `p` has exactly `p.length` distinct cyclic shifts. -/
theorem IsPrimitive.card_cyclicShifts_eq_length [DecidableEq α] {p : List α}
    (hp : p.IsPrimitive) : ((Finset.range p.length).image p.rotate).card = p.length := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hmod := hp.rotate_eq_rotate_iff.mp h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

/-- On cyclic conjugates of a word `p`, the periodic prefix map `q ↦ q.periodicPrefix m` is
injective whenever `p.length ≤ m`. -/
theorem periodicPrefix_injOn_isRotated {p q₁ q₂ : List α} {m : ℕ}
    (hq₁ : q₁ ~r p) (hq₂ : q₂ ~r p) (hm : p.length ≤ m)
    (h : q₁.periodicPrefix m = q₂.periodicPrefix m) : q₁ = q₂ := by
  have hlen1 : q₁.length = p.length := hq₁.perm.length_eq
  have hlen2 : q₂.length = p.length := hq₂.perm.length_eq
  have htake1 : (q₁.periodicPrefix m).take p.length = q₁ := by
    have hpref : q₁ <+: q₁.periodicPrefix m := by
      have := periodicPrefix_isPrefix_of_le q₁ (hlen1.symm ▸ hm)
      rwa [← Nat.one_mul q₁.length, periodicPrefix_mul_length, wordPow_one] at this
    rw [← hlen1]
    exact (prefix_iff_eq_take.mp hpref).symm
  have htake2 : (q₂.periodicPrefix m).take p.length = q₂ := by
    have hpref : q₂ <+: q₂.periodicPrefix m := by
      have := periodicPrefix_isPrefix_of_le q₂ (hlen2.symm ▸ hm)
      rwa [← Nat.one_mul q₂.length, periodicPrefix_mul_length, wordPow_one] at this
    rw [← hlen2]
    exact (prefix_iff_eq_take.mp hpref).symm
  rw [← htake1, h, htake2]

/-- The primitive root of a finite word `w : List α` (totalized to `[]` when `w = []`), defined
as `w.take d` where `d` is the least positive cyclic rotation period of `w`. -/
noncomputable def primitiveRoot (w : List α) : List α :=
  w.take (@Nat.find (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) (by
    cases w with
    | nil => exact ⟨1, Nat.one_pos, rotate_nil 1⟩
    | cons a t =>
      exact ⟨(a :: t).length, length_pos_of_ne_nil (cons_ne_nil _ _), rotate_length _⟩))

lemma primitiveRoot_def (w : List α) :
    primitiveRoot w =
      w.take (@Nat.find (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) (by
        cases w with
        | nil => exact ⟨1, Nat.one_pos, rotate_nil 1⟩
        | cons a t =>
          exact ⟨(a :: t).length, length_pos_of_ne_nil (cons_ne_nil _ _), rotate_length _⟩)) :=
  rfl

@[simp, grind =] lemma primitiveRoot_nil : primitiveRoot ([] : List α) = [] := by
  simp [primitiveRoot]

private lemma wordPow_rotate_eq_self_of_rotate {u : List α} {e : ℕ}
    (he : e < u.length) (hrot : u.rotate e = u) (k : ℕ) :
    (u.wordPow k).rotate e = u.wordPow k := by
  cases k with
  | zero => simp
  | succ k =>
    set a := u.take e
    set b := u.drop e
    have ha_len : a.length = e := by simp [a, he.le]
    have hab : a ++ b = u := take_append_drop e u
    have hba : b ++ a = u := by rw [← rotate_eq_drop_append_take he.le]; exact hrot
    calc (u.wordPow (k + 1)).rotate e
        = ((a ++ b) ++ (a ++ b).wordPow k).rotate a.length := by rw [wordPow_succ, hab, ha_len]
      _ = (a ++ (b ++ (a ++ b).wordPow k)).rotate a.length := by rw [append_assoc]
      _ = b ++ (a ++ b).wordPow k ++ a := by rw [rotate_append_length_eq, append_assoc]
      _ = (b ++ a).wordPow (k + 1) := (append_wordPow_succ b a k).symm
      _ = u.wordPow (k + 1) := by rw [hba]

private lemma primitiveRoot_spec {w : List α} (hw : w ≠ []) :
    (primitiveRoot w).IsPrimitive ∧ ∃ k : ℕ, 1 ≤ k ∧ (primitiveRoot w).wordPow k = w := by
  have hex : ∃ d, 0 < d ∧ w.rotate d = w := by
    cases w with
    | nil => exact absurd rfl hw
    | cons a t => exact ⟨(a :: t).length, length_pos_of_ne_nil (cons_ne_nil _ _), rotate_length _⟩
  let d₀ := @Nat.find (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) hex
  have hd₀_spec : 0 < d₀ ∧ w.rotate d₀ = w :=
    @Nat.find_spec (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) hex
  have hd₀_pos : 0 < d₀ := hd₀_spec.1
  have hd₀_rot : w.rotate d₀ = w := hd₀_spec.2
  have hd₀_le : d₀ ≤ w.length :=
    @Nat.find_min' (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) hex _
      ⟨length_pos_of_ne_nil hw, rotate_length w⟩
  have hd₀_dvd : d₀ ∣ w.length := by
    set g := Nat.gcd d₀ w.length
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w.length hd₀_pos
    have hg_rot : w.rotate g = w := rotate_gcd_eq_self d₀ w.length hd₀_rot (rotate_length w)
    have hg_ge : d₀ ≤ g :=
      @Nat.find_min' (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) hex _ ⟨hg_pos, hg_rot⟩
    have hg_eq : g = d₀ := le_antisymm (Nat.gcd_le_left w.length hd₀_pos) hg_ge
    rw [← hg_eq]
    exact Nat.gcd_dvd_right d₀ w.length
  have hpref := (hasPeriod_iff_periodicPrefix hd₀_pos hd₀_le).mp
    (hasPeriod_of_rotate_eq hd₀_rot)
  have hroot_eq : primitiveRoot w = w.take d₀ := rfl
  have htake_len : (w.take d₀).length = d₀ := by simp [hd₀_le]
  set k := w.length / d₀
  have hkd₀ : k * d₀ = w.length := Nat.div_mul_cancel hd₀_dvd
  have hpow : (primitiveRoot w).wordPow k = w := by
    rw [hroot_eq, ← periodicPrefix_mul_length, htake_len, hkd₀, hpref]
  have hprim : (primitiveRoot w).IsPrimitive := by
    refine isPrimitive_iff.mpr ⟨?_, fun e he0 hel hrot_e ↦ ?_⟩
    · intro h0
      have hlen0 := congrArg length h0
      rw [hroot_eq, htake_len, length_nil] at hlen0
      omega
    · rw [hroot_eq, htake_len] at hel
      have hw_rot_e : w.rotate e = w := by
        rw [← hpow]
        exact wordPow_rotate_eq_self_of_rotate
          (by rw [hroot_eq, htake_len]; exact hel) hrot_e k
      have hd₀_le_e : d₀ ≤ e :=
        @Nat.find_min' (fun d ↦ 0 < d ∧ w.rotate d = w) (Classical.decPred _) hex _
          ⟨he0, hw_rot_e⟩
      omega
  exact ⟨hprim, k, Nat.div_pos hd₀_le hd₀_pos, hpow⟩

/-- The primitive root of any nonempty word is primitive. -/
theorem primitiveRoot_isPrimitive {w : List α} (hw : w ≠ []) : (primitiveRoot w).IsPrimitive :=
  (primitiveRoot_spec hw).1

/-- Every nonempty word is a positive integer power of its primitive root. -/
theorem wordPow_primitiveRoot {w : List α} (hw : w ≠ []) :
    ∃ k : ℕ, 1 ≤ k ∧ (primitiveRoot w).wordPow k = w :=
  (primitiveRoot_spec hw).2

/-- **Unique primitive root theorem**: every nonempty word `w` has a unique primitive word `p`
such that `w = p.wordPow k` for some `k ≥ 1`. -/
theorem existsUnique_isPrimitive_wordPow {w : List α} (hw : w ≠ []) :
    ∃! p : List α, p.IsPrimitive ∧ ∃ k : ℕ, 1 ≤ k ∧ w = p.wordPow k := by
  refine ⟨primitiveRoot w, ⟨primitiveRoot_isPrimitive hw, ?_⟩, ?_⟩
  · obtain ⟨k, hk, hpow⟩ := wordPow_primitiveRoot hw
    exact ⟨k, hk, hpow.symm⟩
  · rintro q ⟨hq, m, hm, hqm⟩
    obtain ⟨k, hk, hpow⟩ := wordPow_primitiveRoot hw
    exact ((primitiveRoot_isPrimitive hw).eq_of_wordPow_eq_wordPow hq hk hm
      (hpow.trans hqm)).1.symm

/-- **Periodic-prefix Fine–Wilf uniqueness**: if two primitive words `p` and `q` have equal
periodic prefixes of length `m ≥ p.length + q.length - Nat.gcd p.length q.length`, then
`p = q`. -/
theorem eq_of_periodicPrefix_eq {p q : List α} (hp : p.IsPrimitive) (hq : q.IsPrimitive) {m : ℕ}
    (hm : p.length + q.length - Nat.gcd p.length q.length ≤ m)
    (heq : p.periodicPrefix m = q.periodicPrefix m) : p = q := by
  set w := p.periodicPrefix m
  have hw_len : w.length = m := length_periodicPrefix hp.ne_nil m
  have hper_p : w.HasPeriod p.length := by
    rw [hasPeriod_iff_getElem?]
    intro i hi
    have hi_w : i < w.length := by omega
    have hip_w : i + p.length < w.length := by omega
    have hi1 : i < (p.periodicPrefix m).length := by
      rw [length_periodicPrefix hp.ne_nil]; rw [hw_len] at hip_w; omega
    have hi2 : i + p.length < (p.periodicPrefix m).length := hip_w
    rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem hip_w, Option.some.injEq]
    change (p.periodicPrefix m)[i]'hi1 = (p.periodicPrefix m)[i + p.length]'hi2
    rw [getElem_periodicPrefix hp.ne_nil hi1, getElem_periodicPrefix hp.ne_nil hi2,
      periodicWord_add_length]
  have hper_q : w.HasPeriod q.length := by
    rw [hasPeriod_iff_getElem?]
    intro i hi
    have hi_w : i < w.length := by omega
    have hiq_w : i + q.length < w.length := by omega
    have hi1 : i < (q.periodicPrefix m).length := by
      rw [length_periodicPrefix hq.ne_nil]; rw [hw_len] at hiq_w; omega
    have hi2 : i + q.length < (q.periodicPrefix m).length := by
      rw [length_periodicPrefix hq.ne_nil]; rw [hw_len] at hiq_w; omega
    rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem hiq_w, Option.some.injEq]
    have h1 : w[i]'hi_w = (q.periodicPrefix m)[i]'hi1 := by simp [w, heq]
    have h2 : w[i + q.length]'hiq_w = (q.periodicPrefix m)[i + q.length]'hi2 := by simp [w, heq]
    rw [h1, h2, getElem_periodicPrefix hq.ne_nil hi1, getElem_periodicPrefix hq.ne_nil hi2,
      periodicWord_add_length]
  set g := Nat.gcd p.length q.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q.length hp.length_pos
  have hg_dvd_p : g ∣ p.length := Nat.gcd_dvd_left _ _
  have hg_dvd_q : g ∣ q.length := Nat.gcd_dvd_right _ _
  have hg_le_p : g ≤ p.length := Nat.le_of_dvd hp.length_pos hg_dvd_p
  have hg_le_q : g ≤ q.length := Nat.le_of_dvd hq.length_pos hg_dvd_q
  have hp_le_m : p.length ≤ m := by omega
  have hq_le_m : q.length ≤ m := by omega
  have hw_g : w.HasPeriod g := hper_p.gcd hper_q (by omega)
  have hp_pref : p <+: w := by
    have := periodicPrefix_isPrefix_of_le p hp_le_m
    rwa [← Nat.one_mul p.length, periodicPrefix_mul_length, wordPow_one] at this
  have hq_pref : q <+: w := by
    have := periodicPrefix_isPrefix_of_le q hq_le_m
    rw [← Nat.one_mul q.length, periodicPrefix_mul_length, wordPow_one] at this
    simpa [w, heq] using this
  have hp_g : p.length = g := hp.eq_of_hasPeriod_dvd hg_pos (hw_g.infix hp_pref.isInfix) hg_dvd_p
  have hq_g : q.length = g := hq.eq_of_hasPeriod_dvd hg_pos (hw_g.infix hq_pref.isInfix) hg_dvd_q
  calc p = w.take p.length := prefix_iff_eq_take.mp hp_pref
    _ = w.take q.length := by rw [hp_g, hq_g]
    _ = q := (prefix_iff_eq_take.mp hq_pref).symm

end Primitivity

/-! ### Lyndon–Schützenberger equational theorems -/

section LyndonSchutzenberger

variable {α : Type*}

/-- **Two-word Lyndon–Schützenberger theorem**: if `x ++ y = y ++ x` and at least one of `x, y` is
nonempty, then `x` and `y` are powers of a common primitive word `p`. -/
theorem eq_wordPow_of_append_eq_append {x y : List α} (h : x ++ y = y ++ x)
    (hne : x ≠ [] ∨ y ≠ []) :
    ∃ p : List α, p.IsPrimitive ∧ ∃ i j : ℕ, x = p.wordPow i ∧ y = p.wordPow j := by
  by_cases hx : x = []
  · subst hx
    have hy : y ≠ [] := hne.resolve_left (not_not_intro rfl)
    obtain ⟨j, _, hj⟩ := wordPow_primitiveRoot hy
    exact ⟨primitiveRoot y, primitiveRoot_isPrimitive hy, 0, j, rfl, hj.symm⟩
  · by_cases hy : y = []
    · subst hy
      obtain ⟨i, _, hi⟩ := wordPow_primitiveRoot hx
      exact ⟨primitiveRoot x, primitiveRoot_isPrimitive hx, i, 0, hi.symm, rfl⟩
    · set w := x ++ y
      have hper_x : w.HasPeriod x.length := by
        rw [hasPeriod_iff_getElem?]
        intro i hi
        rw [length_append] at hi
        have hiy : i < y.length := by omega
        have hi_w : i < w.length := by rw [length_append]; omega
        have hix_w : i + x.length < w.length := by rw [length_append]; omega
        have hi_yx : i < (y ++ x).length := by rw [length_append]; omega
        rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem hix_w, Option.some.injEq]
        calc w[i]'hi_w = (y ++ x)[i]'hi_yx := by simp [w, h]
          _ = y[i]'hiy := getElem_append_left hiy
          _ = (x ++ y)[i + x.length]'hix_w := by
              rw [getElem_append_right (Nat.le_add_left x.length i)]; congr 1; omega
      have hper_y : w.HasPeriod y.length := by
        rw [hasPeriod_iff_getElem?]
        intro i hi
        rw [length_append] at hi
        have hix : i < x.length := by omega
        have hi_w : i < w.length := by rw [length_append]; omega
        have hiy_w : i + y.length < w.length := by rw [length_append]; omega
        have hi_yx : i + y.length < (y ++ x).length := by rw [length_append]; omega
        rw [getElem?_eq_getElem hi_w, getElem?_eq_getElem hiy_w, Option.some.injEq]
        calc w[i]'hi_w = x[i]'hix := getElem_append_left hix
          _ = (y ++ x)[i + y.length]'hi_yx := by
              rw [getElem_append_right (Nat.le_add_left y.length i)]; congr 1; omega
          _ = w[i + y.length]'hiy_w := by simp [w, h]
      set g := Nat.gcd x.length y.length
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y.length (length_pos_of_ne_nil hx)
      have hw_g : w.HasPeriod g := hper_x.gcd hper_y (by rw [length_append]; omega)
      have hg_x : g ≤ x.length := Nat.le_of_dvd (length_pos_of_ne_nil hx) (Nat.gcd_dvd_left _ _)
      have hg_y : g ≤ y.length := Nat.le_of_dvd (length_pos_of_ne_nil hy) (Nat.gcd_dvd_right _ _)
      set u := w.take g
      have hu_len : u.length = g := by
        simp [u, w, length_append, Nat.min_eq_left (by omega : g ≤ x.length + y.length)]
      have hu_ne : u ≠ [] := by
        intro h0
        have hlen := congrArg length h0
        rw [hu_len, length_nil] at hlen
        omega
      have hx_take : x.take g = u := by simp only [u, w, take_append_of_le_length hg_x]
      have hy_take : y.take g = u := by simp only [u, w, h, take_append_of_le_length hg_y]
      have hx_per : x.HasPeriod g := hw_g.infix (prefix_append x y).isInfix
      have hy_per : y.HasPeriod g :=
        hw_g.infix (by rw [show w = y ++ x from h]; exact (prefix_append y x).isInfix)
      have hx_pow : x = u.wordPow (x.length / g) := by
        have hp := (hasPeriod_iff_periodicPrefix hg_pos hg_x).mp hx_per
        rw [hx_take] at hp
        have hmul : (x.length / g) * u.length = x.length := by
          rw [hu_len]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        rw [← periodicPrefix_mul_length, hmul, hp]
      have hy_pow : y = u.wordPow (y.length / g) := by
        have hp := (hasPeriod_iff_periodicPrefix hg_pos hg_y).mp hy_per
        rw [hy_take] at hp
        have hmul : (y.length / g) * u.length = y.length := by
          rw [hu_len]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        rw [← periodicPrefix_mul_length, hmul, hp]
      obtain ⟨k, _, hku⟩ := wordPow_primitiveRoot hu_ne
      refine ⟨primitiveRoot u, primitiveRoot_isPrimitive hu_ne, k * (x.length / g),
        k * (y.length / g), ?_, ?_⟩
      · calc x = u.wordPow (x.length / g) := hx_pow
          _ = (u.primitiveRoot.wordPow k).wordPow (x.length / g) := by rw [hku]
          _ = u.primitiveRoot.wordPow (k * (x.length / g)) := (wordPow_mul _ _ _).symm
      · calc y = u.wordPow (y.length / g) := hy_pow
          _ = (u.primitiveRoot.wordPow k).wordPow (y.length / g) := by rw [hku]
          _ = u.primitiveRoot.wordPow (k * (y.length / g)) := (wordPow_mul _ _ _).symm

/-- Over any nonempty alphabet `α`, commuting words `x ++ y = y ++ x` are always powers of a
common primitive word `p`. -/
theorem eq_wordPow_of_append_eq_append_nonempty [Nonempty α] {x y : List α} (h : x ++ y = y ++ x) :
    ∃ p : List α, p.IsPrimitive ∧ ∃ i j : ℕ, x = p.wordPow i ∧ y = p.wordPow j := by
  by_cases hne : x ≠ [] ∨ y ≠ []
  · exact eq_wordPow_of_append_eq_append h hne
  · push Not at hne
    obtain ⟨hx, hy⟩ := hne
    obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨[a], isPrimitive_iff.mpr ⟨cons_ne_nil a [], fun d hd0 hdl ↦ by simp at hdl; omega⟩,
      0, 0, hx, hy⟩

/-- Sharpness counterexample for `eq_wordPow_of_append_eq_append` over `Empty`: `[].append [] =
[].append []` admits no primitive root `p : List Empty`. -/
theorem not_exists_isPrimitive_wordPow_empty_nil :
    ¬ ∃ p : List Empty, p.IsPrimitive ∧
      ∃ i j : ℕ, ([] : List Empty) = p.wordPow i ∧ ([] : List Empty) = p.wordPow j := by
  rintro ⟨p, hp, _⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons a _ => exact Empty.elim a

private lemma eq_append_of_append_eq_append_aux :
    ∀ m : ℕ, ∀ {x y z : List α}, y.length ≤ m → x ++ y = y ++ z → x ≠ [] → y ≠ [] →
      ∃ u v : List α, u ≠ [] ∧ ∃ k : ℕ,
        x = u ++ v ∧ y = (u ++ v).wordPow k ++ u ∧ z = v ++ u := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x y z hym h hx hy
    by_cases hyx : y.length ≤ x.length
    · have hpref : y <+: x := by
        rw [prefix_iff_eq_take]
        have ht := congrArg (List.take y.length) h
        rw [take_append_of_le_length hyx, take_left] at ht
        exact ht.symm
      set u := y
      set v := x.drop y.length
      have huv : x = u ++ v := (take_append_drop y.length x).symm.trans (by
        rw [← prefix_iff_eq_take.mp hpref])
      have hz : z = v ++ u := by
        have h' : u ++ (v ++ u) = u ++ z := by simpa [u, huv, append_assoc] using h
        exact (append_cancel_left h').symm
      exact ⟨u, v, hy, 0, huv, by simp [u], hz⟩
    · have hxy : x.length < y.length := Nat.lt_of_not_ge hyx
      have hpref : x <+: y := by
        rw [prefix_iff_eq_take]
        have ht := congrArg (List.take x.length) h
        rw [take_left, take_append_of_le_length hxy.le] at ht
        exact ht
      set y' := y.drop x.length
      have hy_decomp : y = x ++ y' := (take_append_drop x.length y).symm.trans (by
        rw [← prefix_iff_eq_take.mp hpref])
      have hy'_ne : y' ≠ [] := by
        intro h0; have hlen := congrArg length h0
        simp only [y', length_drop, length_nil] at hlen; omega
      have hy'_lt : y'.length < y.length := by
        rw [length_drop]; have := length_pos_of_ne_nil hx; omega
      have h' : x ++ y' = y' ++ z := by
        have h1 : x ++ (x ++ y') = x ++ (y' ++ z) := by simpa [hy_decomp, append_assoc] using h
        exact append_cancel_left h1
      obtain ⟨u, v, hu, k, rfl, hy'_eq, rfl⟩ :=
        ih y'.length (lt_of_lt_of_le hy'_lt hym) le_rfl h' hx hy'_ne
      refine ⟨u, v, hu, k + 1, rfl, ?_, rfl⟩
      rw [hy_decomp, hy'_eq, wordPow_succ]
      simp [append_assoc]

/-- **Three-word Lyndon–Schützenberger conjugacy theorem**: if `x ++ y = y ++ z` with `x ≠ []` and
`y ≠ []`, then there exist words `u, v : List α` with `u ≠ []` and `k : ℕ` such that `x = u ++ v`,
`y = (u ++ v).wordPow k ++ u`, and `z = v ++ u`. -/
theorem eq_append_of_append_eq_append {x y z : List α} (h : x ++ y = y ++ z) (hx : x ≠ [])
    (hy : y ≠ []) :
    ∃ u v : List α, u ≠ [] ∧ ∃ k : ℕ,
      x = u ++ v ∧ y = (u ++ v).wordPow k ++ u ∧ z = v ++ u :=
  eq_append_of_append_eq_append_aux y.length le_rfl h hx hy

/-- Sharpness of `x ≠ []` in `eq_append_of_append_eq_append`: `[] ++ [true] = [true] ++ []` has
no solution with `u ≠ []` and `[] = u ++ v`. -/
theorem not_exists_eq_append_of_nil_left :
    ([] : List Bool) ++ [true] = [true] ++ [] ∧
      ¬ ∃ u v : List Bool, u ≠ [] ∧ ([] : List Bool) = u ++ v := by
  refine ⟨rfl, ?_⟩
  rintro ⟨u, v, hu, h0⟩
  cases u with
  | nil => exact hu rfl
  | cons a t => simp at h0

/-- Sharpness of `y ≠ []` in `eq_append_of_append_eq_append`: `[true] ++ [] = [] ++ [true]` has
no solution with `u ≠ []` and `[] = (u ++ v).wordPow k ++ u`. -/
theorem not_exists_eq_append_of_nil_right :
    ([true] : List Bool) ++ [] = [] ++ [true] ∧
      ¬ ∃ u v : List Bool, u ≠ [] ∧ ∃ k : ℕ, ([] : List Bool) = (u ++ v).wordPow k ++ u := by
  refine ⟨rfl, ?_⟩
  rintro ⟨u, v, hu, k, h0⟩
  have hlen := congrArg length h0
  simp only [length_nil, length_append] at hlen
  have := length_pos_of_ne_nil hu
  omega

/-- Sharpness of allowing `k = 0` in `eq_append_of_append_eq_append`: `[true] ++ [true] =
[true] ++ [true]` forces `k = 0`. -/
theorem lyndon_schutzenberger_three_zero_exp_witness :
    ([true] : List Bool) ++ [true] = [true] ++ [true] ∧
      ∀ u v : List Bool, u ≠ [] → ∀ k : ℕ,
        [true] = u ++ v → [true] = (u ++ v).wordPow k ++ u → k = 0 := by
  refine ⟨rfl, fun u v hu k h1 h2 ↦ ?_⟩
  have hlen := congrArg length h2
  rw [← h1] at hlen
  simp only [length_singleton, length_append, length_wordPow] at hlen
  have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
  nlinarith

end LyndonSchutzenberger

/-! ### Lexicographic order preservation (`List.Lex`) -/

section LexOrder

variable {α : Type*}

private lemma not_lex_self {r : α → α → Prop} [Std.Irrefl r] (l : List α) : ¬ Lex r l l := by
  induction l with
  | nil => intro h; cases h
  | cons a l ih => exact mt lex_cons_iff.mp ih

/-- Left concatenation preserves and reflects `List.Lex r` for any irreflexive `r`. -/
theorem lex_append_left_iff {r : α → α → Prop} [Std.Irrefl r] (s t₁ t₂ : List α) :
    Lex r (s ++ t₁) (s ++ t₂) ↔ Lex r t₁ t₂ := by
  induction s with
  | nil => simp
  | cons a s ih => simpa only [cons_append, lex_cons_iff] using ih

private lemma lex_append_iff_of_length_eq {r : α → α → Prop}
    {s₁ s₂ : List α} (hlen : s₁.length = s₂.length) (t₁ t₂ : List α) :
    Lex r (s₁ ++ t₁) (s₂ ++ t₂) ↔ Lex r s₁ s₂ ∨ (s₁ = s₂ ∧ Lex r t₁ t₂) := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a s₁ ih =>
    cases s₂ with
    | nil => simp at hlen
    | cons b s₂ =>
      simp only [length_cons, Nat.add_right_cancel_iff] at hlen
      constructor
      · intro h
        cases h with
        | rel hab => exact Or.inl (Lex.rel hab)
        | cons htl =>
          rcases (ih hlen).mp htl with hs | ⟨rfl, ht⟩
          · exact Or.inl (Lex.cons hs)
          · exact Or.inr ⟨rfl, ht⟩
      · rintro (hs | ⟨hs_eq, ht⟩)
        · cases hs with
          | rel hab => exact Lex.rel hab
          | cons htl => exact Lex.cons ((ih hlen).mpr (Or.inl htl))
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hs_eq
          exact Lex.cons ((ih hlen).mpr (Or.inr ⟨rfl, ht⟩))

/-- Right concatenation by a common word `t` preserves and reflects `List.Lex r` on equal-length
prefixes `s₁, s₂` for any irreflexive `r`. -/
theorem lex_append_right_iff_of_length_eq {r : α → α → Prop} [Std.Irrefl r]
    {s₁ s₂ : List α} (hlen : s₁.length = s₂.length) (t : List α) :
    Lex r (s₁ ++ t) (s₂ ++ t) ↔ Lex r s₁ s₂ := by
  rw [lex_append_iff_of_length_eq hlen]
  exact ⟨fun h ↦ h.elim id fun ⟨_, ht⟩ ↦ absurd ht (not_lex_self t), Or.inl⟩

/-- Positive concatenation powers preserve and reflect `List.Lex r` on equal-length words for
any irreflexive `r`. -/
theorem lex_wordPow_iff {r : α → α → Prop} [Std.Irrefl r]
    {u v : List α} (hlen : u.length = v.length) {k : ℕ} (hk : 0 < k) :
    Lex r (u.wordPow k) (v.wordPow k) ↔ Lex r u v := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k =>
    rw [wordPow_succ, wordPow_succ, lex_append_iff_of_length_eq hlen]
    refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
    rintro ⟨rfl, hpow⟩
    exact absurd hpow (not_lex_self _)

/-- Periodic prefixes of length `m ≥ u.length` preserve and reflect `List.Lex r` on equal-length
words for any irreflexive `r`. -/
theorem lex_periodicPrefix_iff {r : α → α → Prop} [Std.Irrefl r]
    {u v : List α} (hlen : u.length = v.length) {m : ℕ} (hm : u.length ≤ m) :
    Lex r (u.periodicPrefix m) (v.periodicPrefix m) ↔ Lex r u v := by
  rcases eq_or_ne u [] with rfl | hu
  · have hv : v = [] := length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst hv
    simp
  · have hpos : 0 < u.length := length_pos_of_ne_nil hu
    have hk_pos : 0 < m / u.length := Nat.div_pos hm hpos
    have hpow_len : (u.wordPow (m / u.length)).length = (v.wordPow (m / u.length)).length := by
      simp [length_wordPow, hlen]
    have hdiv : m / v.length = m / u.length := by rw [hlen]
    simp only [periodicPrefix, hdiv]
    rw [lex_append_iff_of_length_eq hpow_len, lex_wordPow_iff hlen hk_pos]
    refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
    rintro ⟨hpow_eq, htake⟩
    have huv : u = v := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have ht := congrArg (List.take u.length) hpow_eq
      rw [hk', wordPow_succ, wordPow_succ, take_left, hlen, take_left] at ht
      exact ht
    subst huv
    exact absurd htake (not_lex_self _)

end LexOrder

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Primitive binary word `[false, true, true]` has `3` distinct cyclic shifts and primitive root
equal to itself. -/
theorem isPrimitive_false_true_true :
    IsPrimitive [false, true, true] ∧
      ((Finset.range ([false, true, true] : List Bool).length).image
        ([false, true, true] : List Bool).rotate).card = 3 ∧
      primitiveRoot [false, true, true] = [false, true, true] := by
  have hp : IsPrimitive [false, true, true] := by
    refine isPrimitive_iff.mpr ⟨by decide, fun d hd0 hdl hrot ↦ ?_⟩
    match d with
    | 0 => omega
    | 1 => revert hrot; decide
    | 2 => revert hrot; decide
    | _ + 3 => simp at hdl
  refine ⟨hp, hp.card_cyclicShifts_eq_length, ?_⟩
  obtain ⟨p, -, hpuniq⟩ := existsUnique_isPrimitive_wordPow (cons_ne_nil false [true, true])
  have h1 := hpuniq [false, true, true] ⟨hp, 1, le_rfl, (wordPow_one _).symm⟩
  have h2 := hpuniq (primitiveRoot [false, true, true])
    ⟨primitiveRoot_isPrimitive (cons_ne_nil _ _),
      let ⟨k, hk, hpow⟩ := wordPow_primitiveRoot (cons_ne_nil false [true, true])
      ⟨k, hk, hpow.symm⟩⟩
  exact h2.trans h1.symm

/-- Conjugacy and rational-power witness on `[false, true, true]`: `[false, true, true] ~r
[true, false, true]` and `ratPow [false, true, true] (5 / 3) = [false, true, true, false, true]`. -/
theorem conjugacy_and_ratPow_witness :
    ([false, true, true] : List Bool) ~r [true, false, true] ∧
      ([false, true, true] : List Bool).ratPow (5 / 3) = [false, true, true, false, true] := by
  refine ⟨⟨2, by decide⟩, ?_⟩
  rw [← show ((5 : ℕ) : ℚ) / ([false, true, true] : List Bool).length = 5 / 3 by norm_num,
    ratPow_div_length (u := [false, true, true]) (cons_ne_nil _ _) 5]
  decide

/-- Non-primitive binary square `[false, true, false, true] = [false, true].wordPow 2` has
primitive root `[false, true]` and only `2` distinct cyclic shifts. -/
theorem non_primitive_square_witness :
    ¬ IsPrimitive [false, true, false, true] ∧
      [false, true, false, true] = ([false, true] : List Bool).wordPow 2 ∧
      primitiveRoot [false, true, false, true] = [false, true] ∧
      ((Finset.range ([false, true, false, true] : List Bool).length).image
        ([false, true, false, true] : List Bool).rotate).card = 2 := by
  have hnot : ¬ IsPrimitive [false, true, false, true] :=
    fun h ↦ (isPrimitive_iff.mp h).2 2 (by omega) (by decide) (by decide)
  have hpow : [false, true, false, true] = ([false, true] : List Bool).wordPow 2 := rfl
  have hroot : primitiveRoot [false, true, false, true] = [false, true] := by
    have hp01 : IsPrimitive [false, true] := by
      refine isPrimitive_iff.mpr ⟨by decide, fun d hd0 hdl hrot ↦ ?_⟩
      match d with
      | 0 => omega
      | 1 => revert hrot; decide
      | _ + 2 => simp at hdl
    obtain ⟨p, -, hpuniq⟩ :=
      existsUnique_isPrimitive_wordPow (cons_ne_nil false [true, false, true])
    have h1 := hpuniq [false, true] ⟨hp01, 2, by decide, hpow⟩
    have h2 := hpuniq (primitiveRoot [false, true, false, true])
      ⟨primitiveRoot_isPrimitive (cons_ne_nil _ _),
        let ⟨k, hk, hw⟩ := wordPow_primitiveRoot (cons_ne_nil false [true, false, true])
        ⟨k, hk, hw.symm⟩⟩
    exact h2.trans h1.symm
  exact ⟨hnot, hpow, hroot, by decide⟩

/-- Rotation-window infix witness: `([false, true, true].rotate 0).periodicPrefix 5` is a
contiguous factor of `([false, true, true].rotate 2).wordPow 2`. -/
theorem periodicPrefix_rotate_infix_witness :
    (([false, true, true] : List Bool).rotate 0).periodicPrefix 5 <:+:
      (([false, true, true] : List Bool).rotate 2).wordPow 2 :=
  periodicPrefix_rotate_isInfix_rotate_wordPow_two (u := [false, true, true])
    (cons_ne_nil _ _) 0 2 (i := 2) (fun s hs1 hs2 ↦ by
      have : s = 1 := by omega
      subst this
      decide)

/-- Nontrivial `k = 2` witness for the three-word Lyndon–Schützenberger conjugacy theorem. -/
theorem lyndon_schutzenberger_three_k_two_witness :
    ([false, true] : List Bool) ++ [false, true, false, true, false] =
      [false, true, false, true, false] ++ [true, false] ∧
      ([false, true] : List Bool) = [false] ++ [true] ∧
      ([false, true, false, true, false] : List Bool) =
        ([false] ++ [true]).wordPow 2 ++ [false] ∧
      ([true, false] : List Bool) = [true] ++ [false] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Lexicographic order preservation witness on `List Bool`. -/
theorem lex_wordPow_periodicPrefix_witness :
    List.Lex (· < ·) [false, true] [true, false] ∧
      List.Lex (· < ·) ([false, true].wordPow 2) ([true, false].wordPow 2) ∧
      List.Lex (· < ·) ([false, true].periodicPrefix 3) ([true, false].periodicPrefix 3) := by
  have h0 : List.Lex (· < ·) [false, true] [true, false] := Lex.rel (by decide)
  exact ⟨h0, (lex_wordPow_iff (u := [false, true]) (v := [true, false]) rfl (by decide)).mpr h0,
    (lex_periodicPrefix_iff (u := [false, true]) (v := [true, false]) rfl (by decide)).mpr h0⟩

end Witnesses

end List
