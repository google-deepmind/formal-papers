module

public import PaperLib.Combinatorics.Words.Lyndon
public import PaperLib.Combinatorics.Words.Primitivity
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate

/-!
# Word Conjugacy, Burrows–Wheeler Transform, and Perfectly Clustering Words

This module develops rotational $\gcd$ closure, finite cyclic conjugacy classes, conjugacy
uniqueness and functoriality for Lyndon words (`List.IsLyndon` from
`PaperLib.Combinatorics.Words.Lyndon`), the Burrows–Wheeler matrix and transform, and perfectly
clustering words over arbitrary and linearly ordered alphabets (reusing `List.wordPow`,
`List.isRotated_iff_exists_append`, and `List.IsPrimitive.isRotated` from
`PaperLib.Combinatorics.Words.Primitivity`) under standard Lean axioms.

## Main declarations

- `List.rotate_gcd_eq_self`: rotational $\gcd$ closure for invariant cyclic shifts.
- `List.conjugacyClass`, `List.mem_conjugacyClass_iff`, `List.conjugacyClass_eq_of_isRotated`,
  `List.isPrimitive_iff_card_conjugacyClass`: finite conjugacy classes and cardinality
  characterization $|C(w)| = |w|$ of primitive words.
- `List.IsLyndon.le_of_isRotated`, `List.eq_of_isLyndon_of_isRotated`,
  `List.existsUnique_isLyndon_of_isPrimitive`, `List.IsLyndon.map_of_strictMono`,
  `List.isLyndon_map_orderIso_iff`: conjugacy minimality and uniqueness of Lyndon representatives
  in primitive conjugacy classes, and preservation under strictly monotone maps and order
  isomorphisms.
- `List.burrowsWheelerMatrix`, `List.burrowsWheeler`, `List.burrowsWheeler_eq_ofFn_sort`,
  `List.length_burrowsWheeler`, `List.perm_burrowsWheeler`, `List.count_burrowsWheeler`,
  `List.abelianVector_burrowsWheeler`, `List.mem_burrowsWheeler_iff`,
  `List.burrowsWheelerMatrix_eq_of_isRotated`, `List.burrowsWheeler_eq_of_isRotated`:
  Burrows–Wheeler matrix and transform, sorting formula, abelian invariance, and conjugacy
  invariance.
- `List.IsPerfectlyClustering`,
  `List.isPerfectlyClustering_iff_burrowsWheeler_eq_reverse_lexNormalForm`,
  `List.isPerfectlyClustering_iff_forall_rotate_lt`,
  `List.isPerfectlyClustering_iff_of_isRotated`, `List.burrowsWheeler_map_orderIso`,
  `List.isPerfectlyClustering_map_orderIso_iff`, `List.burrowsWheeler_map_of_strictAnti`,
  `List.isPerfectlyClustering_map_iff_of_strictAnti`,
  `List.IsPerfectlyClustering.le_of_rotate_head_lt`,
  `List.IsPerfectlyClustering.le_of_infix_pair`, `List.burrowsWheeler_witness_fin3`:
  perfectly clustering words, reversed-normal-form and pairwise-rotation characterizations,
  conjugacy invariance, order-preserving and order-reversing alphabet symmetries, cyclic and
  contiguous $2$-factor anti-inversion, and a concrete ternary witness.

## References

* Mélodie Lapointe, Nathan Plourde-Hébert, *Perfectly Clustering Words and Iterated Palindromes
  over a Ternary Alphabet*, arXiv:2406.16410 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-! ### Rotational period reduction -/

section PeriodReduction

variable {α : Type*}

private lemma rotate_mul_eq_self {w : List α} {d : ℕ}
    (h : w.rotate d = w) (k : ℕ) : w.rotate (d * k) = w := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← rotate_rotate, ih, h]

/-- If a word `w` is invariant under cyclic shifts `a` and `b`, it is invariant under
`Nat.gcd a b`. -/
theorem rotate_gcd_eq_self {w : List α} {a b : ℕ}
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (Nat.gcd a b) = w := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · simpa using hb
    · have hmod : w.rotate (b % a) = w := by
        have h1 : (w.rotate (a * (b / a))).rotate (b % a) = w := by
          rw [rotate_rotate, Nat.div_add_mod, hb]
        rwa [rotate_mul_eq_self ha] at h1
      rw [Nat.gcd_rec]
      exact ih (b % a) (Nat.mod_lt b hapos) hmod ha

end PeriodReduction

/-! ### Finite conjugacy classes -/

section ConjugacyClass

variable {α : Type*} [DecidableEq α]

/-- The finite conjugacy class $C(w)$ of all cyclic shifts of `w : List α`. -/
def conjugacyClass (w : List α) : Finset (List α) :=
  insert w ((range w.length).map w.rotate).toFinset

/-- Definitional expansion of `List.conjugacyClass`. -/
lemma conjugacyClass_def (w : List α) :
    w.conjugacyClass = insert w ((range w.length).map w.rotate).toFinset := by
  unfold conjugacyClass; rfl

/-- The conjugacy class of the empty word is the singleton `{[]}`. -/
@[simp, grind =]
lemma conjugacyClass_nil : conjugacyClass ([] : List α) = {[]} := by
  simp [conjugacyClass_def]

/-- For a nonempty word `w`, `w.conjugacyClass` is the finset of rotations `w.rotate i` for
`i < w.length`. -/
lemma conjugacyClass_eq_toFinset_of_ne_nil {w : List α} (hw : w ≠ []) :
    w.conjugacyClass = ((range w.length).map w.rotate).toFinset := by
  rw [conjugacyClass_def, Finset.insert_eq_of_mem]
  rw [mem_toFinset, mem_map]
  exact ⟨0, mem_range.mpr (length_pos_of_ne_nil hw), rotate_zero w⟩

/-- Membership in `w.conjugacyClass` is equivalent to `w.IsRotated v`. -/
@[simp, grind =]
theorem mem_conjugacyClass_iff {w v : List α} :
    v ∈ w.conjugacyClass ↔ w.IsRotated v := by
  by_cases hw : w = []
  · subst hw
    simp [conjugacyClass_def, IsRotated]
  · rw [conjugacyClass_eq_toFinset_of_ne_nil hw, mem_toFinset, mem_map]
    have hpos : 0 < w.length := length_pos_of_ne_nil hw
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n % w.length, mem_range.mpr (Nat.mod_lt n hpos), rotate_mod w n⟩

/-- Every word belongs to its own conjugacy class. -/
lemma self_mem_conjugacyClass (w : List α) : w ∈ w.conjugacyClass :=
  mem_conjugacyClass_iff.mpr (IsRotated.refl w)

/-- Every conjugacy class is nonempty. -/
lemma conjugacyClass_nonempty (w : List α) : w.conjugacyClass.Nonempty :=
  ⟨w, self_mem_conjugacyClass w⟩

/-- Conjugate words have the same conjugacy class. -/
theorem conjugacyClass_eq_of_isRotated {u v : List α} (h : u.IsRotated v) :
    u.conjugacyClass = v.conjugacyClass := by
  ext x
  simp only [mem_conjugacyClass_iff]
  exact ⟨fun hux ↦ h.symm.trans hux, fun hvx ↦ h.trans hvx⟩

/-- A word `w` is primitive if and only if it is nonempty and has exactly `w.length` distinct
conjugates. -/
theorem isPrimitive_iff_card_conjugacyClass {w : List α} :
    w.IsPrimitive ↔ w ≠ [] ∧ w.conjugacyClass.card = w.length := by
  by_cases hw : w = []
  · subst hw
    simp [isPrimitive_iff]
  · rw [isPrimitive_iff, conjugacyClass_eq_toFinset_of_ne_nil hw]
    refine and_congr_right fun _ ↦ ?_
    set L := (range w.length).map w.rotate
    have hL_len : L.length = w.length := by simp [L]
    have hcard : L.toFinset.card = L.length ↔ L.Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup (m := (L : Multiset (List α)))
    conv_rhs => rw [← hL_len, hcard, nodup_map_iff_inj_on nodup_range]
    constructor
    · intro hprim i hi j hj hij
      rw [mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hrot : w.rotate (j - i) = w := by
          have h1 := congrArg (fun l : List α ↦ l.rotate (w.length - i)) hij
          simp only [rotate_rotate] at h1
          have hi_add : i + (w.length - i) = w.length := by omega
          have hj_add : j + (w.length - i) = w.length + (j - i) := by omega
          rw [hi_add, rotate_length, hj_add, ← rotate_rotate, rotate_length] at h1
          exact h1.symm
        exact hprim (j - i) (by omega) (by omega) hrot
      · rfl
      · exfalso
        have hrot : w.rotate (i - j) = w := by
          have h1 := congrArg (fun l : List α ↦ l.rotate (w.length - j)) hij
          simp only [rotate_rotate] at h1
          have hj_add : j + (w.length - j) = w.length := by omega
          have hi_add : i + (w.length - j) = w.length + (i - j) := by omega
          rw [hj_add, rotate_length, hi_add, ← rotate_rotate, rotate_length] at h1
          exact h1
        exact hprim (i - j) (by omega) (by omega) hrot
    · intro hinj d hd_pos hd_lt hrot
      have h0 : 0 ∈ range w.length := mem_range.mpr (Nat.lt_trans hd_pos hd_lt)
      have hd : d ∈ range w.length := mem_range.mpr hd_lt
      have heq : d = 0 := hinj d hd 0 h0 (by simpa using hrot)
      omega

end ConjugacyClass

/-! ### Lyndon conjugate uniqueness and order-preserving functoriality -/

section LyndonConjugates

/-- A Lyndon word over a linear order is lexicographically at most every cyclic conjugate of
itself. -/
theorem IsLyndon.le_of_isRotated {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u.IsLyndon) (huv : u.IsRotated v) : u ≤ v := by
  rcases huv with ⟨n, rfl⟩
  rw [← rotate_mod u n]
  rcases Nat.eq_zero_or_pos (n % u.length) with hr0 | hr_pos
  · simp [hr0]
  · exact (hu.lt_rotate hr_pos (Nat.mod_lt n (length_pos_of_ne_nil hu.ne_nil))).le

/-- Two conjugate Lyndon words over a linear order are equal. -/
theorem eq_of_isLyndon_of_isRotated {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u.IsLyndon) (hv : v.IsLyndon) (huv : u.IsRotated v) : u = v :=
  le_antisymm (hu.le_of_isRotated huv) (hv.le_of_isRotated huv.symm)

/-- Every primitive word `u` over a linear order has a unique cyclic conjugate that is a Lyndon
word. -/
theorem existsUnique_isLyndon_of_isPrimitive {α : Type*} [LinearOrder α] {u : List α}
    (hu : u.IsPrimitive) : ∃! w, u.IsRotated w ∧ w.IsLyndon := by
  set w := u.conjugacyClass.min' (conjugacyClass_nonempty u)
  have hw_mem : w ∈ u.conjugacyClass := Finset.min'_mem _ _
  have huw : u.IsRotated w := mem_conjugacyClass_iff.mp hw_mem
  have hw_prim : w.IsPrimitive := hu.isRotated huw
  have hw_lyndon : w.IsLyndon := by
    rw [isLyndon_iff_isPrimitive_and_lt_rotation]
    refine ⟨hw_prim, fun z hz hzw ↦ ?_⟩
    rcases mem_map.mp hz with ⟨k, _, rfl⟩
    have huz : u.IsRotated (w.rotate k) := huw.trans ⟨k, rfl⟩
    have hle : w ≤ w.rotate k := Finset.min'_le _ _ (mem_conjugacyClass_iff.mpr huz)
    exact lt_of_le_of_ne hle hzw.symm
  refine ⟨w, ⟨huw, hw_lyndon⟩, ?_⟩
  rintro w' ⟨huw', hw'_lyndon⟩
  exact eq_of_isLyndon_of_isRotated hw'_lyndon hw_lyndon (huw'.symm.trans huw)

private lemma lex_lt_map_of_strictMono {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : StrictMono f) {u v : List α} (h : List.Lex (· < ·) u v) :
    List.Lex (· < ·) (u.map f) (v.map f) := by
  induction h with
  | nil => exact Lex.nil
  | rel hab => exact Lex.rel (hf hab)
  | cons _ ih => exact Lex.cons ih

/-- Strictly monotone maps between preordered alphabets preserve Lyndon words. -/
theorem IsLyndon.map_of_strictMono {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : StrictMono f) {w : List α} (hw : w.IsLyndon) : (w.map f).IsLyndon := by
  rw [isLyndon_iff] at hw ⊢
  refine ⟨by simp [hw.1], fun k hk0 hk ↦ ?_⟩
  rw [length_map] at hk
  rw [← map_rotate]
  exact lex_lt_map_of_strictMono hf (hw.2 k hk0 hk)

/-- Order isomorphisms preserve and reflect Lyndon words. -/
theorem isLyndon_map_orderIso_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {w : List α} : (w.map e).IsLyndon ↔ w.IsLyndon := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_strictMono e.strictMono⟩
  have h' := h.map_of_strictMono e.symm.strictMono
  simpa [List.map_map, Function.comp_def] using h'

end LyndonConjugates

/-! ### The Burrows–Wheeler transform and perfectly clustering words -/

section BurrowsWheeler

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The Burrows–Wheeler matrix $M(w)$ of `w : List α`, obtained by sorting all `w.length` cyclic
shifts `w.rotate 0, ..., w.rotate (w.length - 1)` in non-decreasing lexicographic order. -/
def burrowsWheelerMatrix (w : List α) : List (List α) :=
  ((range w.length).map w.rotate).lexNormalForm

/-- Definitional expansion of `List.burrowsWheelerMatrix`. -/
lemma burrowsWheelerMatrix_def (w : List α) :
    w.burrowsWheelerMatrix = ((range w.length).map w.rotate).lexNormalForm := by
  unfold burrowsWheelerMatrix; rfl

/-- The Burrows–Wheeler matrix of the empty word is empty. -/
@[simp, grind =]
lemma burrowsWheelerMatrix_nil : burrowsWheelerMatrix ([] : List α) = [] := by
  simp [burrowsWheelerMatrix_def]

/-- The number of rows in `w.burrowsWheelerMatrix` equals `w.length`. -/
@[simp, grind =]
lemma length_burrowsWheelerMatrix (w : List α) :
    w.burrowsWheelerMatrix.length = w.length := by
  simp [burrowsWheelerMatrix_def]

/-- The rows of `w.burrowsWheelerMatrix` form a permutation of the `w.length` cyclic shifts
`w.rotate 0, ..., w.rotate (w.length - 1)`. -/
lemma perm_burrowsWheelerMatrix (w : List α) :
    w.burrowsWheelerMatrix.Perm ((range w.length).map w.rotate) := by
  rw [burrowsWheelerMatrix_def]
  exact ((range w.length).map w.rotate).perm_lexNormalForm

/-- The rows of `w.burrowsWheelerMatrix` are sorted in non-decreasing lexicographic order. -/
lemma pairwise_le_burrowsWheelerMatrix (w : List α) :
    w.burrowsWheelerMatrix.Pairwise (· ≤ ·) := by
  rw [burrowsWheelerMatrix_def]
  exact ((range w.length).map w.rotate).pairwise_le_lexNormalForm

/-- A word `u` appears as a row of `w.burrowsWheelerMatrix` iff `w` is nonempty and `u` is a
cyclic conjugate of `w`. -/
@[simp, grind =]
lemma mem_burrowsWheelerMatrix_iff {w u : List α} :
    u ∈ w.burrowsWheelerMatrix ↔ w ≠ [] ∧ w.IsRotated u := by
  rw [(perm_burrowsWheelerMatrix w).mem_iff, mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    exact ⟨ne_nil_of_length_pos (Nat.zero_lt_of_lt hi), ⟨i, rfl⟩⟩
  · rintro ⟨hw, ⟨n, rfl⟩⟩
    have hpos : 0 < w.length := length_pos_of_ne_nil hw
    exact ⟨n % w.length, mem_range.mpr (Nat.mod_lt n hpos), rotate_mod w n⟩

/-- The Burrows–Wheeler matrix of a single-letter word `[a]` is `[[a]]`. -/
@[simp, grind =]
lemma burrowsWheelerMatrix_singleton (a : α) : burrowsWheelerMatrix [a] = [[a]] := by
  have hperm : (burrowsWheelerMatrix [a]).Perm [[a]] := by
    simpa [range_one] using perm_burrowsWheelerMatrix [a]
  exact hperm.eq_singleton

/-- The Burrows–Wheeler transform $\mathrm{bw}(w)$ of a finite word `w : List α`, formed by
taking the final letter of each sorted cyclic shift in `w.burrowsWheelerMatrix`. -/
def burrowsWheeler (w : List α) : List α :=
  w.burrowsWheelerMatrix.filterMap getLast?

/-- Definitional expansion of `List.burrowsWheeler`. -/
lemma burrowsWheeler_def (w : List α) :
    w.burrowsWheeler = w.burrowsWheelerMatrix.filterMap getLast? := by
  unfold burrowsWheeler; rfl

/-- The Burrows–Wheeler transform of the empty word is empty. -/
@[simp, grind =]
lemma burrowsWheeler_nil : burrowsWheeler ([] : List α) = [] := by
  simp [burrowsWheeler_def]

private lemma filterMap_getLast?_ofFn {γ : Type*} {n : ℕ} (f : Fin n → List γ)
    (hf : ∀ k, f k ≠ []) :
    (ofFn f).filterMap getLast? = ofFn fun k ↦ (f k).getLast (hf k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofFn_succ, filterMap_cons_some (getLast?_eq_some_getLast (hf 0)),
      ih (fun k ↦ f k.succ) (fun k ↦ hf k.succ), ofFn_succ]

private lemma map_range_rotate_eq_ofFn {γ : Type*} (w : List γ) :
    (range w.length).map w.rotate = ofFn fun i : Fin w.length ↦ w.rotate i := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Explicit `Tuple.sort` formula for `w.burrowsWheeler`: the `k`-th letter of `w.burrowsWheeler`
is the final letter of `rot (Tuple.sort rot k)` where `rot i = w.rotate i`. -/
theorem burrowsWheeler_eq_ofFn_sort (w : List α) :
    w.burrowsWheeler =
      let rot : Fin w.length → List α := fun i ↦ w.rotate i
      ofFn fun k : Fin w.length ↦
        (rot (Tuple.sort rot k)).getLast (by simp [rot, ne_nil_of_length_pos k.pos]) := by
  dsimp only
  set rot : Fin w.length → List α := fun i ↦ w.rotate i
  have hmat :
      w.burrowsWheelerMatrix = ofFn fun k : Fin w.length ↦ rot (Tuple.sort rot k) := by
    have hperm :
        w.burrowsWheelerMatrix.Perm (ofFn fun k : Fin w.length ↦ rot (Tuple.sort rot k)) := by
      refine (perm_burrowsWheelerMatrix w).trans ?_
      rw [map_range_rotate_eq_ofFn]
      exact ((Tuple.sort rot).ofFn_comp_perm rot).symm
    have hsorted_rhs :
        (ofFn fun k : Fin w.length ↦ rot (Tuple.sort rot k)).Pairwise (· ≤ ·) :=
      (Tuple.monotone_sort rot).sortedLE_ofFn.pairwise
    exact hperm.eq_of_pairwise' (pairwise_le_burrowsWheelerMatrix w) hsorted_rhs
  rw [burrowsWheeler_def, hmat]
  exact filterMap_getLast?_ofFn _ fun k ↦ by simp [rot, ne_nil_of_length_pos k.pos]

/-- The Burrows–Wheeler transform has the same length as the input word. -/
@[simp, grind =]
theorem length_burrowsWheeler (w : List α) : w.burrowsWheeler.length = w.length := by
  rw [burrowsWheeler_eq_ofFn_sort, length_ofFn]

/-- The Burrows–Wheeler transform of a single-letter word `[a]` is `[a]`. -/
@[simp, grind =]
theorem burrowsWheeler_singleton (a : α) : burrowsWheeler [a] = [a] := by
  rw [burrowsWheeler_def, burrowsWheelerMatrix_singleton]
  simp

private lemma getLast_rotate_eq_get {γ : Type*} (w : List γ) (i : Fin w.length) :
    (w.rotate i).getLast (by simp [ne_nil_of_length_pos i.pos]) =
      w[(i.val + (w.length - 1)) % w.length]'(Nat.mod_lt _ i.pos) := by
  have hne : w.rotate i ≠ [] := by simp [ne_nil_of_length_pos i.pos]
  rw [getLast_eq_getElem hne]
  simp only [length_rotate, getElem_rotate]
  congr 1
  rw [Nat.add_comm (w.length - 1) i.val]

/-- `w.burrowsWheeler` is a letter permutation of `w`. -/
theorem perm_burrowsWheeler (w : List α) : w.burrowsWheeler.Perm w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · have hpos : 0 < w.length := length_pos_of_ne_nil hw
    rw [burrowsWheeler_eq_ofFn_sort]
    dsimp only
    set rot : Fin w.length → List α := fun i ↦ w.rotate i
    let sh : Equiv.Perm (Fin w.length) :=
      { toFun := fun i ↦ ⟨(i.val + (w.length - 1)) % w.length, Nat.mod_lt _ hpos⟩
        invFun := fun i ↦ ⟨(i.val + 1) % w.length, Nat.mod_lt _ hpos⟩
        left_inv := fun i ↦ by
          ext
          dsimp only
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hpos,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i ↦ by
          ext
          dsimp only
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (w.length - 1),
            Nat.sub_add_cancel hpos, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hfn :
        (fun k : Fin w.length ↦
          (rot (Tuple.sort rot k)).getLast (by simp [rot, ne_nil_of_length_pos k.pos])) =
        w.get ∘ (Tuple.sort rot).trans sh := by
      ext1 k
      simp [Function.comp_def, rot, sh, getLast_rotate_eq_get]
    rw [hfn]
    simpa only [ofFn_get] using
      Equiv.Perm.ofFn_comp_perm ((Tuple.sort rot).trans sh) w.get

/-- Letter counts are preserved by the Burrows–Wheeler transform. -/
@[simp, grind =]
theorem count_burrowsWheeler (w : List α) (a : α) :
    w.burrowsWheeler.count a = w.count a :=
  w.perm_burrowsWheeler.count_eq a

/-- The Burrows–Wheeler transform preserves the abelian (Parikh) vector of a word. -/
@[simp, grind =]
theorem abelianVector_burrowsWheeler (w : List α) :
    w.burrowsWheeler.abelianVector = w.abelianVector :=
  abelianVector_eq_of_perm w.perm_burrowsWheeler

/-- Membership in `w.burrowsWheeler` agrees with membership in `w`. -/
@[simp, grind =]
theorem mem_burrowsWheeler_iff {w : List α} {a : α} :
    a ∈ w.burrowsWheeler ↔ a ∈ w :=
  w.perm_burrowsWheeler.mem_iff

/-- Conjugate words have the exact same Burrows–Wheeler matrix. -/
theorem burrowsWheelerMatrix_eq_of_isRotated {u v : List α} (h : u.IsRotated v) :
    u.burrowsWheelerMatrix = v.burrowsWheelerMatrix := by
  rcases h with ⟨d, rfl⟩
  rcases eq_or_ne u [] with rfl | hu
  · simp
  · have hpos : 0 < u.length := length_pos_of_ne_nil hu
    rw [burrowsWheelerMatrix_def, burrowsWheelerMatrix_def, lexNormalForm_eq_iff_perm]
    simp only [length_rotate]
    set r := d % u.length
    let σ : Equiv.Perm (Fin u.length) :=
      { toFun := fun i ↦ ⟨(i.val + r) % u.length, Nat.mod_lt _ hpos⟩
        invFun := fun i ↦ ⟨(i.val + (u.length - r)) % u.length, Nat.mod_lt _ hpos⟩
        left_inv := fun i ↦ by
          ext
          dsimp only
          have hr_le : r ≤ u.length := (Nat.mod_lt d hpos).le
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_cancel' hr_le,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i ↦ by
          ext
          dsimp only
          have hr_le : r ≤ u.length := (Nat.mod_lt d hpos).le
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hr_le,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    rw [map_range_rotate_eq_ofFn u,
      show (range u.length).map (u.rotate d).rotate =
          ofFn (fun i : Fin u.length ↦ (u.rotate d).rotate i) by
        refine ext_getElem (by simp) fun i _ _ ↦ by simp]
    have hcomp :
        (fun i : Fin u.length ↦ (u.rotate d).rotate i) =
          (fun j : Fin u.length ↦ u.rotate j) ∘ σ := by
      ext1 i
      simp only [Function.comp_apply, σ, Equiv.coe_fn_mk, rotate_rotate]
      rw [← rotate_mod u (d + i.val)]
      congr 1
      simp only [r, Nat.add_mod, Nat.mod_mod, Nat.add_comm]
    rw [hcomp]
    exact (σ.ofFn_comp_perm (fun j : Fin u.length ↦ u.rotate j)).symm

/-- Conjugate words have identical Burrows–Wheeler transforms. -/
theorem burrowsWheeler_eq_of_isRotated {u v : List α} (h : u.IsRotated v) :
    u.burrowsWheeler = v.burrowsWheeler := by
  rw [burrowsWheeler_def, burrowsWheeler_def, burrowsWheelerMatrix_eq_of_isRotated h]

/-- A finite word `w : List α` over a linearly ordered alphabet is perfectly clustering if its
Burrows–Wheeler transform is non-increasing (`Pairwise (· ≥ ·)`). -/
def IsPerfectlyClustering (w : List α) : Prop :=
  w.burrowsWheeler.Pairwise (· ≥ ·)

/-- Definitional expansion of `List.IsPerfectlyClustering`. -/
lemma isPerfectlyClustering_def (w : List α) :
    w.IsPerfectlyClustering = w.burrowsWheeler.Pairwise (· ≥ ·) := by
  unfold IsPerfectlyClustering; rfl

/-- Characterization of `List.IsPerfectlyClustering` via non-increasing `Pairwise (· ≥ ·)`. -/
lemma isPerfectlyClustering_iff {w : List α} :
    w.IsPerfectlyClustering ↔ w.burrowsWheeler.Pairwise (· ≥ ·) := Iff.rfl

/-- The empty word is perfectly clustering. -/
@[simp]
lemma isPerfectlyClustering_nil : ([] : List α).IsPerfectlyClustering := by
  simp [isPerfectlyClustering_iff]

/-- Every single-letter word `[a]` is perfectly clustering. -/
@[simp]
lemma isPerfectlyClustering_singleton (a : α) : ([a] : List α).IsPerfectlyClustering := by
  simp [isPerfectlyClustering_iff]

/-- A word `w` is perfectly clustering if and only if `w.burrowsWheeler = w.lexNormalForm.reverse`
(i.e. all occurrences of each letter cluster in non-increasing alphabet order). -/
theorem isPerfectlyClustering_iff_burrowsWheeler_eq_reverse_lexNormalForm {w : List α} :
    w.IsPerfectlyClustering ↔ w.burrowsWheeler = w.lexNormalForm.reverse := by
  have hrev_sorted : w.lexNormalForm.reverse.Pairwise (· ≥ ·) := by
    rw [pairwise_reverse]
    exact w.pairwise_le_lexNormalForm
  constructor
  · intro hpc
    have hperm : w.burrowsWheeler.Perm w.lexNormalForm.reverse :=
      w.perm_burrowsWheeler.trans (w.perm_lexNormalForm.symm.trans (reverse_perm _).symm)
    exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab) hpc hrev_sorted
  · intro heq
    rw [isPerfectlyClustering_iff, heq]
    exact hrev_sorted

/-- Pairwise cyclic-shift characterization of perfectly clustering words: `w` is perfectly
clustering if and only if whenever `w.rotate i < w.rotate j`, the final letter of `w.rotate j` is
at most the final letter of `w.rotate i`. -/
theorem isPerfectlyClustering_iff_forall_rotate_lt {w : List α} :
    w.IsPerfectlyClustering ↔
      ∀ i j : Fin w.length, w.rotate i < w.rotate j →
        (w.rotate j).getLast (by simp [ne_nil_of_length_pos j.pos]) ≤
          (w.rotate i).getLast (by simp [ne_nil_of_length_pos i.pos]) := by
  rw [isPerfectlyClustering_iff, burrowsWheeler_eq_ofFn_sort]
  dsimp only
  set rot : Fin w.length → List α := fun i ↦ w.rotate i
  set σ : Equiv.Perm (Fin w.length) := Tuple.sort rot
  rw [pairwise_iff_get]
  constructor
  · intro hpw i j hij
    set a := σ.symm i
    set b := σ.symm j
    have ha : σ a = i := σ.apply_symm_apply i
    have hb : σ b = j := σ.apply_symm_apply j
    have hab : a < b := by
      by_contra hnot
      have hba : b ≤ a := le_of_not_gt hnot
      have hle : rot (σ b) ≤ rot (σ a) := Tuple.monotone_sort rot hba
      rw [ha, hb] at hle
      exact not_lt_of_ge hle hij
    let a' : Fin (ofFn fun k : Fin w.length ↦
        (rot (σ k)).getLast (by simp [rot, ne_nil_of_length_pos k.pos])).length :=
      ⟨a.val, by simp [a.isLt]⟩
    let b' : Fin (ofFn fun k : Fin w.length ↦
        (rot (σ k)).getLast (by simp [rot, ne_nil_of_length_pos k.pos])).length :=
      ⟨b.val, by simp [b.isLt]⟩
    have hstep := hpw a' b' hab
    simp only [get_ofFn, a', b', Fin.cast_mk, Fin.eta] at hstep
    change (w.rotate ↑(σ b)).getLast _ ≤ (w.rotate ↑(σ a)).getLast _ at hstep
    simp only [ha, hb] at hstep
    exact hstep
  · intro hrot a b hab
    let a0 : Fin w.length := ⟨a.val, by simpa using a.isLt⟩
    let b0 : Fin w.length := ⟨b.val, by simpa using b.isLt⟩
    have hab0 : a0 < b0 := hab
    have hmono : rot (σ a0) ≤ rot (σ b0) := Tuple.monotone_sort rot hab0.le
    simp only [get_ofFn]
    change (rot (σ b0)).getLast _ ≤ (rot (σ a0)).getLast _
    rcases lt_or_eq_of_le hmono with hlt | heq
    · exact hrot (σ a0) (σ b0) hlt
    · exact le_of_eq (by simp [heq])

/-- Perfect clustering is invariant under cyclic conjugacy. -/
theorem isPerfectlyClustering_iff_of_isRotated {u v : List α} (h : u.IsRotated v) :
    u.IsPerfectlyClustering ↔ v.IsPerfectlyClustering := by
  rw [isPerfectlyClustering_iff, isPerfectlyClustering_iff, burrowsWheeler_eq_of_isRotated h]

private lemma map_orderIso_lexNormalForm {γ δ : Type*} [LinearOrder γ] [LinearOrder δ]
    (e : γ ≃o δ) (L : List γ) :
    (L.map e).lexNormalForm = L.lexNormalForm.map e := by
  have hperm : (L.map e).lexNormalForm.Perm (L.lexNormalForm.map e) :=
    (L.map e).perm_lexNormalForm.trans (L.perm_lexNormalForm.symm.map e)
  have hsorted : (L.lexNormalForm.map e).Pairwise (· ≤ ·) :=
    L.pairwise_le_lexNormalForm.map e fun _ _ h ↦ e.monotone h
  exact hperm.eq_of_pairwise' (L.map e).pairwise_le_lexNormalForm hsorted

/-- Order isomorphisms commute with the Burrows–Wheeler transform. -/
@[simp, grind =]
theorem burrowsWheeler_map_orderIso (e : α ≃o β) (w : List α) :
    (w.map e).burrowsWheeler = w.burrowsWheeler.map e := by
  let E : List α ≃o List β :=
    { toEquiv :=
        { toFun := List.map e
          invFun := List.map e.symm
          left_inv := fun l ↦ by simp [List.map_map, Function.comp_def]
          right_inv := fun l ↦ by simp [List.map_map, Function.comp_def] }
      map_rel_iff' := fun {u v} ↦ by
        constructor
        · intro h
          rcases lt_or_eq_of_le h with hlt | heq
          · have h' := (lt_iff_lex_lt _ _).mpr
              (lex_lt_map_of_strictMono e.symm.strictMono ((lt_iff_lex_lt _ _).mp hlt))
            exact le_of_lt (by simpa [List.map_map, Function.comp_def] using h')
          · have h' := congrArg (List.map e.symm) heq
            exact le_of_eq (by simpa [List.map_map, Function.comp_def] using h')
        · intro h
          rcases lt_or_eq_of_le h with hlt | heq
          · exact le_of_lt ((lt_iff_lex_lt _ _).mpr
              (lex_lt_map_of_strictMono e.strictMono ((lt_iff_lex_lt _ _).mp hlt)))
          · exact le_of_eq (congrArg (List.map e) heq) }
  have hmat : (w.map e).burrowsWheelerMatrix = w.burrowsWheelerMatrix.map E := by
    rw [burrowsWheelerMatrix_def, burrowsWheelerMatrix_def, length_map,
      ← map_orderIso_lexNormalForm E]
    congr 1
    rw [map_map]
    refine map_congr_left fun i _ ↦ ?_
    simp [E, map_rotate]
  rw [burrowsWheeler_def, burrowsWheeler_def, hmat]
  have hE (l : List α) : E l = l.map e := rfl
  induction w.burrowsWheelerMatrix with
  | nil => simp
  | cons l ls ih =>
    simp only [map_cons, filterMap_cons, hE, getLast?_map]
    cases l.getLast? <;> simp [ih]

/-- Order isomorphisms preserve and reflect `List.IsPerfectlyClustering`. -/
@[simp, grind =]
theorem isPerfectlyClustering_map_orderIso_iff (e : α ≃o β) {w : List α} :
    (w.map e).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  rw [isPerfectlyClustering_iff, isPerfectlyClustering_iff, burrowsWheeler_map_orderIso,
    pairwise_map]
  simp

private lemma lex_cons_lt_iff {γ : Type*} [LT γ] {x y : γ} {l₁ l₂ : List γ} :
    List.Lex (· < ·) (x :: l₁) (y :: l₂) ↔ x < y ∨ (x = y ∧ List.Lex (· < ·) l₁ l₂) := by
  constructor
  · intro h
    cases h with
    | rel hxy => exact Or.inl hxy
    | cons htail => exact Or.inr ⟨rfl, htail⟩
  · rintro (hxy | ⟨rfl, htail⟩)
    · exact List.Lex.rel hxy
    · exact List.Lex.cons htail

private lemma lex_lt_map_iff_of_strictAnti_length_eq {f : α → β} (hf : StrictAnti f)
    {u v : List α} (hlen : u.length = v.length) :
    u.map f < v.map f ↔ v < u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [map_cons]
      change Lex (· < ·) (f a :: u.map f) (f b :: v.map f) ↔ Lex (· < ·) (b :: v) (a :: u)
      rw [lex_cons_lt_iff, lex_cons_lt_iff]
      simp only [hf.lt_iff_gt, hf.injective.eq_iff, eq_comm (a := a) (b := b)]
      exact or_congr_right (and_congr_right fun _ ↦ ih hlen)

/-- Strictly antitone maps reverse the Burrows–Wheeler transform:
`(w.map f).burrowsWheeler = (w.burrowsWheeler.map f).reverse`. -/
theorem burrowsWheeler_map_of_strictAnti {f : α → β} (hf : StrictAnti f) (w : List α) :
    (w.map f).burrowsWheeler = (w.burrowsWheeler.map f).reverse := by
  have hmat :
      (w.map f).burrowsWheelerMatrix = (w.burrowsWheelerMatrix.map (List.map f)).reverse := by
    set M := w.burrowsWheelerMatrix
    have hM_perm : M.Perm ((range w.length).map w.rotate) := perm_burrowsWheelerMatrix w
    have hM_len : ∀ l ∈ M, l.length = w.length := by
      intro l hl
      rcases mem_map.mp (hM_perm.subset hl) with ⟨i, _, rfl⟩
      exact length_rotate w i
    have hperm :
        (w.map f).burrowsWheelerMatrix.Perm ((M.map (List.map f)).reverse) := by
      have h1 : ((range w.length).map (w.map f).rotate) =
          ((range w.length).map w.rotate).map (List.map f) := by
        rw [map_map]
        exact map_congr_left fun i _ ↦ (map_rotate f w i).symm
      have hperm0 := perm_burrowsWheelerMatrix (w.map f)
      rw [length_map, h1] at hperm0
      exact hperm0.trans ((hM_perm.symm.map (List.map f)).trans (reverse_perm _).symm)
    have hsorted : ((M.map (List.map f)).reverse).Pairwise (· ≤ ·) := by
      rw [pairwise_reverse, pairwise_map]
      refine Pairwise.imp_of_mem ?_ (pairwise_le_burrowsWheelerMatrix w)
      intro u v hu hv huv
      have hlen_uv : u.length = v.length := (hM_len u hu).trans (hM_len v hv).symm
      rcases lt_or_eq_of_le huv with hlt | rfl
      · exact le_of_lt ((lex_lt_map_iff_of_strictAnti_length_eq hf hlen_uv.symm).mpr hlt)
      · exact le_rfl
    exact hperm.eq_of_pairwise' (pairwise_le_burrowsWheelerMatrix (w.map f)) hsorted
  rw [burrowsWheeler_def, burrowsWheeler_def, hmat, filterMap_reverse]
  congr 1
  induction w.burrowsWheelerMatrix with
  | nil => simp
  | cons l ls ih =>
    simp only [map_cons, filterMap_cons, getLast?_map]
    cases l.getLast? <;> simp [ih]

/-- Strictly antitone alphabet maps preserve and reflect `List.IsPerfectlyClustering`. -/
@[simp, grind =]
theorem isPerfectlyClustering_map_iff_of_strictAnti {f : α → β} (hf : StrictAnti f)
    {w : List α} :
    (w.map f).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  rw [isPerfectlyClustering_iff, isPerfectlyClustering_iff, burrowsWheeler_map_of_strictAnti hf,
    pairwise_reverse, pairwise_map]
  refine ⟨Pairwise.imp fun {a b} h ↦ ?_, Pairwise.imp fun {a b} h ↦ hf.antitone h⟩
  by_contra hnot
  exact not_lt_of_ge h (hf (lt_of_not_ge hnot))

/-- Cyclic $2$-factor anti-inversion for perfectly clustering words: if rotations `i₁, i₂` of a
perfectly clustering word `w` start with `y₁ < y₂` and end with `x₁, x₂`, then `x₂ ≤ x₁`. -/
theorem IsPerfectlyClustering.le_of_rotate_head_lt {w : List α} (hw : w.IsPerfectlyClustering)
    (i₁ i₂ : Fin w.length)
    (hy : (w.rotate i₁)[0]'(by simp [i₁.pos]) < (w.rotate i₂)[0]'(by simp [i₂.pos])) :
    (w.rotate i₂).getLast (by simp [ne_nil_of_length_pos i₂.pos]) ≤
      (w.rotate i₁).getLast (by simp [ne_nil_of_length_pos i₁.pos]) := by
  refine (isPerfectlyClustering_iff_forall_rotate_lt.mp hw) i₁ i₂ ?_
  rcases h1 : w.rotate i₁ with _ | ⟨a₁, t₁⟩
  · exfalso
    exact ne_nil_of_length_pos (by simp [i₁.pos]) h1
  · rcases h2 : w.rotate i₂ with _ | ⟨a₂, t₂⟩
    · exfalso
      exact ne_nil_of_length_pos (by simp [i₂.pos]) h2
    · simp only [h1, h2, getElem_cons_zero] at hy
      change List.Lex (· < ·) (a₁ :: t₁) (a₂ :: t₂)
      exact Lex.rel hy

/-- Contiguous $2$-factor anti-inversion for perfectly clustering words: if `[x₁, y₁] <:+: w` and
`[x₂, y₂] <:+: w` with `y₁ < y₂`, then `x₂ ≤ x₁`. -/
theorem IsPerfectlyClustering.le_of_infix_pair {w : List α} (hw : w.IsPerfectlyClustering)
    {x₁ y₁ x₂ y₂ : α} (h₁ : [x₁, y₁] <:+: w) (h₂ : [x₂, y₂] <:+: w) (hy : y₁ < y₂) :
    x₂ ≤ x₁ := by
  have to_rot : ∀ {x y : α}, [x, y] <:+: w →
      ∃ i : Fin w.length,
        (w.rotate i)[0]'(by simp [i.pos]) = y ∧
          (w.rotate i).getLast (by simp [ne_nil_of_length_pos i.pos]) = x := by
    intro x y hxy
    rcases hxy with ⟨s, t, rfl⟩
    let i : Fin (s ++ [x, y] ++ t).length := ⟨s.length + 1, by simp⟩
    have hrot : (s ++ [x, y] ++ t).rotate (s.length + 1) = y :: (t ++ s ++ [x]) := by
      have hsplit : s ++ [x, y] ++ t = (s ++ [x]) ++ (y :: t) := by simp [append_assoc]
      have hlen : (s ++ [x]).length = s.length + 1 := by simp
      rw [hsplit, ← hlen, rotate_append_length_eq]
      simp [append_assoc]
    refine ⟨i, ?_, ?_⟩
    · simp only [i, hrot, getElem_cons_zero]
    · simp only [i, hrot]
      have hlast : y :: (t ++ s ++ [x]) = (y :: (t ++ s)) ++ [x] := by simp [append_assoc]
      simp only [hlast, getLast_append_singleton]
  obtain ⟨i₁, hh₁, hl₁⟩ := to_rot h₁
  obtain ⟨i₂, hh₂, hl₂⟩ := to_rot h₂
  rw [← hl₁, ← hl₂]
  exact hw.le_of_rotate_head_lt i₁ i₂ (by simpa [hh₁, hh₂] using hy)

end BurrowsWheeler

/-! ### Concrete ternary witness -/

section ConcreteWitnesses

/-- Concrete witness on `[0, 2, 1, 2, 1, 1, 2, 1, 2] : List (Fin 3)` (`acbcbbcbc`), verifying
`IsLyndon`, non-primitivity of `[0, 1, 0, 1]`, `burrowsWheeler = [2, 2, 2, 2, 1, 1, 1, 1, 0]`, and
`IsPerfectlyClustering`. -/
theorem burrowsWheeler_witness_fin3 :
    let w : List (Fin 3) := [0, 2, 1, 2, 1, 1, 2, 1, 2]
    w.IsLyndon ∧
      ¬ ([0, 1, 0, 1] : List (Fin 3)).IsPrimitive ∧
      w.burrowsWheeler = [2, 2, 2, 2, 1, 1, 1, 1, 0] ∧
      w.IsPerfectlyClustering ∧
      ¬ ([0, 1, 2] : List (Fin 3)).IsPerfectlyClustering := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [isPrimitive_iff]
    push Not
    intro _
    exact ⟨2, by decide, by decide, by decide⟩
  · have hM : w.burrowsWheelerMatrix =
        [[0, 2, 1, 2, 1, 1, 2, 1, 2],
         [1, 1, 2, 1, 2, 0, 2, 1, 2],
         [1, 2, 0, 2, 1, 2, 1, 1, 2],
         [1, 2, 1, 1, 2, 1, 2, 0, 2],
         [1, 2, 1, 2, 0, 2, 1, 2, 1],
         [2, 0, 2, 1, 2, 1, 1, 2, 1],
         [2, 1, 1, 2, 1, 2, 0, 2, 1],
         [2, 1, 2, 0, 2, 1, 2, 1, 1],
         [2, 1, 2, 1, 1, 2, 1, 2, 0]] := by
      set R := (range w.length).map w.rotate
      have hperm : R.Perm
          [[0, 2, 1, 2, 1, 1, 2, 1, 2],
           [1, 1, 2, 1, 2, 0, 2, 1, 2],
           [1, 2, 0, 2, 1, 2, 1, 1, 2],
           [1, 2, 1, 1, 2, 1, 2, 0, 2],
           [1, 2, 1, 2, 0, 2, 1, 2, 1],
           [2, 0, 2, 1, 2, 1, 1, 2, 1],
           [2, 1, 1, 2, 1, 2, 0, 2, 1],
           [2, 1, 2, 0, 2, 1, 2, 1, 1],
           [2, 1, 2, 1, 1, 2, 1, 2, 0]] := by
        simp only [R, w]
        decide
      have hsorted :
          ([[0, 2, 1, 2, 1, 1, 2, 1, 2],
            [1, 1, 2, 1, 2, 0, 2, 1, 2],
            [1, 2, 0, 2, 1, 2, 1, 1, 2],
            [1, 2, 1, 1, 2, 1, 2, 0, 2],
            [1, 2, 1, 2, 0, 2, 1, 2, 1],
            [2, 0, 2, 1, 2, 1, 1, 2, 1],
            [2, 1, 1, 2, 1, 2, 0, 2, 1],
            [2, 1, 2, 0, 2, 1, 2, 1, 1],
            [2, 1, 2, 1, 1, 2, 1, 2, 0]] : List (List (Fin 3))).Pairwise (· ≤ ·) := by
        decide
      exact ((perm_burrowsWheelerMatrix w).trans hperm).eq_of_pairwise'
        (pairwise_le_burrowsWheelerMatrix w) hsorted
    rw [burrowsWheeler_def, hM]
    decide
  · rw [isPerfectlyClustering_iff_forall_rotate_lt]
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · rw [isPerfectlyClustering_iff_forall_rotate_lt]
    push Not
    refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩

end ConcreteWitnesses

end List
