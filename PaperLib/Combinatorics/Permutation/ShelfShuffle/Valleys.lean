module

public import PaperLib.Combinatorics.Derangements.Excedance

/-!
# Interior Valleys of Finite Sequences and Permutations

This module develops the theory of interior valleys for finite sequences `w : Fin n → α` over any
`LinearOrder α` in `PaperLib.Tuple` and specializes it to permutations `w : Equiv.Perm (Fin n)` in
`PaperLib.Equiv.Perm`. An interior position $i \in \{1, \dots, n - 2\}$ is a valley of $w$ if
$w(i - 1) > w(i) < w(i + 1)$. We establish boundary and adjacency exclusion rules, order-embedding
and reversal invariance, preservation under prepending a strict minimum, the sharp upper bound
$v(w) \le \lfloor (n - 1) / 2 \rfloor$, explicit realization of every admissible valley count
$0 \le v \le \lfloor (n - 1) / 2 \rfloor$ via adjacent-pair-reversal involutions
`PaperLib.Equiv.Perm.adjPairRevPerm`, and the descent comparison $v(w) \le \mathrm{des}(w)$ with
`Equiv.Perm.descentCount`.

## Main definitions

* `PaperLib.Tuple.IsValleyAt`, `PaperLib.Tuple.valleySet`, `PaperLib.Tuple.valleyCount`:
  interior valley predicate $0 < i < n - 1$ with $w(i - 1) > w(i) < w(i + 1)$, valley finset,
  and valley count on finite sequences.
* `PaperLib.Equiv.Perm.IsValleyAt`, `PaperLib.Equiv.Perm.valleySet`,
  `PaperLib.Equiv.Perm.valleyCount`: permutation interior valley API.
* `PaperLib.Equiv.Perm.adjPairRevPerm`: adjacent-pair-reversal involution realizing every
  admissible valley count $0 \le v \le (n - 1) / 2$.

## Main results

* `PaperLib.Tuple.isValleyAt_iff`, `PaperLib.Tuple.instDecidablePredIsValleyAt`,
  `PaperLib.Tuple.not_isValleyAt_zero`, `PaperLib.Tuple.not_isValleyAt_last`,
  `PaperLib.Tuple.not_isValleyAt_of_val_eq_zero`, `PaperLib.Tuple.not_isValleyAt_of_val_eq_sub_one`,
  `PaperLib.Tuple.not_isValleyAt_of_val_eq_add_one`,
  `PaperLib.Tuple.not_isValleyAt_succ_of_isValleyAt`: characterization, decidability, and boundary
  and adjacent-position exclusion lemmas.
* `PaperLib.StrictMono.isValleyAt_comp_iff`, `PaperLib.Tuple.valleySet_comp_of_strictMono`,
  `PaperLib.Tuple.valleyCount_comp_of_strictMono`: invariance of valleys under postcomposition with
  a strictly monotone map.
* `PaperLib.Tuple.valleyCount_le_div_two`, `PaperLib.Tuple.valleySet_comp_rev`,
  `PaperLib.Tuple.valleyCount_comp_rev`: sharp upper bound `valleyCount w ≤ (n - 1) / 2` and
  left-right reversal invariance.
* `PaperLib.Tuple.not_isValleyAt_succ_zero_of_lt`, `PaperLib.Tuple.isValleyAt_succ_iff_of_lt_succ`,
  `PaperLib.Tuple.valleySet_eq_map_succ_of_lt_succ`,
  `PaperLib.Tuple.valleyCount_eq_comp_succ_of_lt_succ`, `PaperLib.Tuple.valleySet_cons_of_lt`,
  `PaperLib.Tuple.valleyCount_cons_of_lt`: invariance of valley count under prepending a strict
  minimum entry.
* `PaperLib.Equiv.Perm.valleyCount_one`, `PaperLib.Equiv.Perm.valleyCount_le_div_two`,
  `PaperLib.Equiv.Perm.valleyCount_mul_revPerm`: permutation valley count, upper bound, and reversal
  invariance.
* `PaperLib.Equiv.Perm.adjPairRevPerm_zero`, `PaperLib.Equiv.Perm.valleyCount_adjPairRevPerm`,
  `PaperLib.Equiv.Perm.exists_perm_valleyCount_eq`: realization of every admissible valley count
  $0 \le v \le (n - 1) / 2$.
* `PaperLib.Equiv.Perm.isDescentAt_pred_of_isValleyAt`,
  `PaperLib.Equiv.Perm.valleyCount_le_descentCount`: comparison $v(w) \le \mathrm{des}(w)$ linking
  interior valleys to permutation descents.

## References

- P. Diaconis, J. Fulman, and S. Holmes, *Analysis of casino shelf shuffling machines*,
  Ann. Appl. Probab. 23 (2013), no. 4, 1692–1720, DOI `10.1214/12-aap884`.
- J. Fulman, *Applications of the Brauer Complex: Card Shuffling, Permutation Statistics, and
  Dynamical Systems*, J. Algebra 243 (2001), no. 1, 96–122, DOI `10.1006/jabr.2001.8814`.
- J. Stembridge, *Enriched P-Partitions*, Trans. Amer. Math. Soc. 349 (1997), no. 2, 763–788,
  DOI `10.1090/s0002-9947-97-01804-7`.
- T. K. Petersen, *Eulerian Numbers*, Springer, 2015, DOI `10.1007/978-1-4939-3091-3`.
- M. Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC, 2022,
  DOI `10.1201/9780429274107`.
* Nicolle González, Pamela E. Harris, Gordon Rojas Kirby, Mariana Smit Vega Garcia, Bridget
  Eileen Tenner, *Pinnacle sets of signed permutations*, arXiv:2301.02628 (2023) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### Interior valleys of finite sequences -/

namespace PaperLib

namespace Tuple

section SequenceValleys

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- A finite sequence $w : \mathrm{Fin}\,n \to \alpha$ over a linear order has an interior valley at
position $i \in \mathrm{Fin}\,n$ if $0 < i$, $i + 1 < n$, and $w(i - 1) > w(i) < w(i + 1)$. -/
@[expose] def IsValleyAt (w : Fin n → α) (i : Fin n) : Prop :=
  ∃ (h1 : 0 < i.val) (h2 : i.val + 1 < n),
    w ⟨i.val - 1, by omega⟩ > w i ∧ w i < w ⟨i.val + 1, h2⟩

/-- Definitional characterization of `PaperLib.Tuple.IsValleyAt`. -/
@[grind =]
theorem isValleyAt_iff (w : Fin n → α) (i : Fin n) :
    IsValleyAt w i ↔
      ∃ (h1 : 0 < i.val) (h2 : i.val + 1 < n),
        w ⟨i.val - 1, by omega⟩ > w i ∧ w i < w ⟨i.val + 1, h2⟩ := Iff.rfl

/-- Decidability of `PaperLib.Tuple.IsValleyAt` for finite sequences over a linear order. -/
instance instDecidablePredIsValleyAt (w : Fin n → α) : DecidablePred (IsValleyAt w) :=
  fun i ↦ inferInstanceAs
    (Decidable (∃ (h1 : 0 < i.val) (h2 : i.val + 1 < n),
      w ⟨i.val - 1, by omega⟩ > w i ∧ w i < w ⟨i.val + 1, h2⟩))

/-- A position with index `0` is never an interior valley of a finite sequence. -/
theorem not_isValleyAt_of_val_eq_zero (w : Fin n → α) {i : Fin n} (hi : i.val = 0) :
    ¬ IsValleyAt w i := by
  rintro ⟨h1, _⟩
  omega

/-- A position with index `n - 1` is never an interior valley of a finite sequence. -/
theorem not_isValleyAt_of_val_eq_sub_one (w : Fin n → α) {i : Fin n} (hi : i.val = n - 1) :
    ¬ IsValleyAt w i := by
  rintro ⟨_, h2, _⟩
  omega

/-- The initial position `0` is never an interior valley of `w : Fin (n + 1) → α`. -/
theorem not_isValleyAt_zero (w : Fin (n + 1) → α) : ¬ IsValleyAt w 0 :=
  not_isValleyAt_of_val_eq_zero w rfl

/-- The final position `Fin.last n` is never an interior valley of `w : Fin (n + 1) → α`. -/
theorem not_isValleyAt_last (w : Fin (n + 1) → α) : ¬ IsValleyAt w (Fin.last n) :=
  not_isValleyAt_of_val_eq_sub_one w (by simp)

/-- Two consecutive positions `i` and `j` with `j.val = i.val + 1` cannot both be interior valleys
of `w : Fin n → α`. -/
theorem not_isValleyAt_of_val_eq_add_one {w : Fin n → α} {i j : Fin n}
    (hij : j.val = i.val + 1) (hi : IsValleyAt w i) : ¬ IsValleyAt w j := by
  rcases hi with ⟨_, h2, _, hlt_i⟩
  rintro ⟨h1', _, hgt_j, _⟩
  have hnext : (⟨i.val + 1, h2⟩ : Fin n) = j := Fin.ext hij.symm
  have hprev : (⟨j.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  rw [hnext] at hlt_i
  rw [hprev] at hgt_j
  exact lt_asymm hlt_i hgt_j

/-- Two adjacent positions `i.castSucc` and `i.succ` cannot both be interior valleys of
`w : Fin (n + 1) → α`. -/
theorem not_isValleyAt_succ_of_isValleyAt {w : Fin (n + 1) → α} {i : Fin n}
    (hi : IsValleyAt w i.castSucc) : ¬ IsValleyAt w i.succ :=
  not_isValleyAt_of_val_eq_add_one (by simp) hi

end SequenceValleys

end Tuple

namespace StrictMono

/-- Postcomposition with a strictly monotone map preserves and reflects interior valleys. -/
theorem isValleyAt_comp_iff {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : Fin n → α) (i : Fin n) :
    Tuple.IsValleyAt (f ∘ w) i ↔ Tuple.IsValleyAt w i := by
  simp [Tuple.isValleyAt_iff, hf.lt_iff_lt]

end StrictMono

namespace Tuple

section SequenceValleys

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The finset of interior valley positions of a finite sequence `w : Fin n → α`. -/
@[expose] def valleySet (w : Fin n → α) : Finset (Fin n) :=
  Finset.univ.filter (IsValleyAt w)

/-- Filtering representation of `PaperLib.Tuple.valleySet`. -/
theorem valleySet_def (w : Fin n → α) :
    valleySet w = Finset.univ.filter (IsValleyAt w) := rfl

/-- Membership in `PaperLib.Tuple.valleySet w` holds iff `PaperLib.Tuple.IsValleyAt w i`. -/
@[simp, grind =]
theorem mem_valleySet_iff (w : Fin n → α) (i : Fin n) :
    i ∈ valleySet w ↔ IsValleyAt w i := by
  simp [valleySet_def]

/-- Every sequence of length `0` has empty valley finset. -/
@[simp, grind =]
theorem valleySet_zero (w : Fin 0 → α) : valleySet w = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Every sequence of length `1` has empty valley finset. -/
@[simp, grind =]
theorem valleySet_one (w : Fin 1 → α) : valleySet w = ∅ := by
  ext i
  simp only [mem_valleySet_iff, isValleyAt_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h1, _h2, _⟩
  omega

/-- Every sequence of length `2` has empty valley finset. -/
@[simp, grind =]
theorem valleySet_two (w : Fin 2 → α) : valleySet w = ∅ := by
  ext i
  simp only [mem_valleySet_iff, isValleyAt_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h1, _h2, _⟩
  omega

/-- Postcomposing a sequence with a strictly monotone map leaves its valley finset unchanged. -/
theorem valleySet_comp_of_strictMono {β : Type*} [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    valleySet (f ∘ w) = valleySet w := by
  ext i
  simp only [mem_valleySet_iff, PaperLib.StrictMono.isValleyAt_comp_iff hf]

/-- The number of interior valleys of a finite sequence `w : Fin n → α`. -/
@[expose] def valleyCount (w : Fin n → α) : ℕ := (valleySet w).card

/-- Definitional equality `PaperLib.Tuple.valleyCount w = (PaperLib.Tuple.valleySet w).card`. -/
theorem valleyCount_def (w : Fin n → α) : valleyCount w = (valleySet w).card := rfl

/-- Every sequence of length `0` has `0` interior valleys. -/
@[simp, grind =]
theorem valleyCount_zero (w : Fin 0 → α) : valleyCount w = 0 := by
  simp [valleyCount_def]

/-- Every sequence of length `1` has `0` interior valleys. -/
@[simp, grind =]
theorem valleyCount_one (w : Fin 1 → α) : valleyCount w = 0 := by
  simp [valleyCount_def]

/-- Every sequence of length `2` has `0` interior valleys. -/
@[simp, grind =]
theorem valleyCount_two (w : Fin 2 → α) : valleyCount w = 0 := by
  simp [valleyCount_def]

/-- Postcomposing a sequence with a strictly monotone map preserves its valley count. -/
theorem valleyCount_comp_of_strictMono {β : Type*} [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    valleyCount (f ∘ w) = valleyCount w := by
  rw [valleyCount_def, valleySet_comp_of_strictMono hf, ← valleyCount_def]

/-- Every finite sequence of length `n` has at most `(n - 1) / 2` interior valleys, proved by
pairing consecutive interior positions via $i \mapsto \lfloor (i - 1) / 2 \rfloor$. -/
theorem valleyCount_le_div_two (w : Fin n → α) : valleyCount w ≤ (n - 1) / 2 := by
  rw [valleyCount_def]
  have hle : (valleySet w).card ≤ (Finset.range ((n - 1) / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ (i.val - 1) / 2) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, mem_valleySet_iff] at hi
      rcases hi with ⟨h1, h2, _⟩
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega
    · intro i hi j hj hij
      rw [Finset.mem_coe, mem_valleySet_iff] at hi hj
      have hi1 : 0 < i.val := hi.1
      have hj1 : 0 < j.val := hj.1
      dsimp only at hij
      have hcases : i.val = j.val ∨ j.val = i.val + 1 ∨ i.val = j.val + 1 := by omega
      rcases hcases with heq | hji | hij'
      · exact Fin.ext heq
      · exact absurd hj (not_isValleyAt_of_val_eq_add_one hji hi)
      · exact absurd hi (not_isValleyAt_of_val_eq_add_one hij' hj)
  simpa using hle

/-- Reversing a finite sequence left-to-right reflects interior valleys at `i.rev`. -/
theorem isValleyAt_comp_rev_iff (w : Fin n → α) (i : Fin n) :
    IsValleyAt (w ∘ Fin.rev) i ↔ IsValleyAt w i.rev := by
  constructor
  · rintro ⟨h1, h2, hgt, hlt⟩
    refine ⟨by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega, ?_, ?_⟩
    · have heq : (⟨i.rev.val - 1, by simp [Fin.val_rev]; omega⟩ : Fin n) =
          (⟨i.val + 1, h2⟩ : Fin n).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [heq]
      exact hlt
    · have heq : (⟨i.rev.val + 1, by simp [Fin.val_rev]; omega⟩ : Fin n) =
          (⟨i.val - 1, by omega⟩ : Fin n).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [heq]
      exact hgt
  · rintro ⟨h1, h2, hgt, hlt⟩
    have h1' : 0 < i.val := by simp [Fin.val_rev] at h2; omega
    have h2' : i.val + 1 < n := by simp [Fin.val_rev] at h1; omega
    refine ⟨h1', h2', ?_, ?_⟩
    · have heq : (⟨i.val - 1, by omega⟩ : Fin n).rev = ⟨i.rev.val + 1, h2⟩ := by
        ext; simp [Fin.val_rev]; omega
      simpa [Function.comp_apply, heq] using hlt
    · have heq : (⟨i.val + 1, h2'⟩ : Fin n).rev = ⟨i.rev.val - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      simpa [Function.comp_apply, heq] using hgt

/-- Left-right reversal maps the valley finset of `w` by `Fin.revPerm`. -/
theorem valleySet_comp_rev (w : Fin n → α) :
    valleySet (w ∘ Fin.rev) = (valleySet w).map Fin.revPerm.toEmbedding := by
  ext i
  simp only [mem_valleySet_iff, isValleyAt_comp_rev_iff, Finset.mem_map,
    _root_.Equiv.toEmbedding_apply, Fin.revPerm_apply]
  exact ⟨fun hi ↦ ⟨i.rev, hi, Fin.rev_rev i⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩

/-- Left-right reversal preserves the number of interior valleys of a finite sequence. -/
theorem valleyCount_comp_rev (w : Fin n → α) : valleyCount (w ∘ Fin.rev) = valleyCount w := by
  rw [valleyCount_def, valleySet_comp_rev, Finset.card_map, ← valleyCount_def]

/-- If the initial entry `w 0` is strictly smaller than `w (0 : Fin n).succ`, then the second
position `(0 : Fin n).succ` is not an interior valley. -/
theorem not_isValleyAt_succ_zero_of_lt [NeZero n] {w : Fin (n + 1) → α}
    (hw : w 0 < w (0 : Fin n).succ) : ¬ IsValleyAt w (0 : Fin n).succ := by
  rintro ⟨_, _, hgt, _⟩
  have hval : (0 : Fin n).succ.val = 1 := by rw [Fin.val_succ, Fin.val_zero]
  have hprev : (⟨(0 : Fin n).succ.val - 1, by omega⟩ : Fin (n + 1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_zero]
    dsimp only
    omega
  rw [hprev] at hgt
  exact lt_asymm hw hgt

/-- If `w 0` is strictly smaller than every later entry `w i.succ`, then `i.succ` is an interior
valley of `w : Fin (n + 1) → α` if and only if `i` is an interior valley of `w ∘ Fin.succ`. -/
theorem isValleyAt_succ_iff_of_lt_succ {w : Fin (n + 1) → α}
    (hw : ∀ i : Fin n, w 0 < w i.succ) (i : Fin n) :
    IsValleyAt w i.succ ↔ IsValleyAt (w ∘ Fin.succ) i := by
  constructor
  · rintro ⟨_, h2, hgt, hlt⟩
    have hi0 : 0 < i.val := by
      by_contra h0
      have hi_eq : i.val = 0 := by omega
      have hprev : (⟨i.succ.val - 1, by omega⟩ : Fin (n + 1)) = 0 := by
        ext; simp [hi_eq]
      rw [hprev] at hgt
      exact lt_asymm (hw i) hgt
    have h2' : i.val + 1 < n := by simp at h2; omega
    refine ⟨hi0, h2', ?_, ?_⟩
    · have hprev : (⟨i.val - 1, by omega⟩ : Fin n).succ = ⟨i.succ.val - 1, by omega⟩ := by
        ext; simp; omega
      rw [Function.comp_apply, Function.comp_apply, hprev]
      exact hgt
    · have hnext : (⟨i.val + 1, h2'⟩ : Fin n).succ = ⟨i.succ.val + 1, h2⟩ := by
        ext; simp
      rw [Function.comp_apply, Function.comp_apply, hnext]
      exact hlt
  · rintro ⟨h1, h2, hgt, hlt⟩
    have h2' : i.succ.val + 1 < n + 1 := by simp; omega
    refine ⟨by simp, h2', ?_, ?_⟩
    · have hprev : (⟨i.succ.val - 1, by omega⟩ : Fin (n + 1)) =
          (⟨i.val - 1, by omega⟩ : Fin n).succ := by
        ext; simp; omega
      rw [hprev]
      exact hgt
    · have hnext : (⟨i.succ.val + 1, h2'⟩ : Fin (n + 1)) =
          (⟨i.val + 1, h2⟩ : Fin n).succ := by
        ext; simp
      rw [hnext]
      exact hlt

/-- If `w 0` is strictly smaller than every later entry `w i.succ`, then the valley finset of `w`
is the `Fin.succEmb` shift of the valley finset of `w ∘ Fin.succ`. -/
theorem valleySet_eq_map_succ_of_lt_succ {w : Fin (n + 1) → α}
    (hw : ∀ i : Fin n, w 0 < w i.succ) :
    valleySet w = (valleySet (w ∘ Fin.succ)).map (Fin.succEmb n) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [mem_valleySet_iff, Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false,
      exists_false, iff_false]
    exact not_isValleyAt_zero w
  · simp only [mem_valleySet_iff, Finset.mem_map, Fin.coe_succEmb, Fin.succ_inj, exists_eq_right]
    exact isValleyAt_succ_iff_of_lt_succ hw i

/-- If `w 0` is strictly smaller than every later entry `w i.succ`, then `w` and `w ∘ Fin.succ`
have the same number of interior valleys. -/
theorem valleyCount_eq_comp_succ_of_lt_succ {w : Fin (n + 1) → α}
    (hw : ∀ i : Fin n, w 0 < w i.succ) :
    valleyCount w = valleyCount (w ∘ Fin.succ) := by
  rw [valleyCount_def, valleySet_eq_map_succ_of_lt_succ hw, Finset.card_map, ← valleyCount_def]

/-- Prepending a strict minimum `a` via `Fin.cons` shifts the valley finset by `Fin.succEmb n`. -/
theorem valleySet_cons_of_lt {a : α} {w : Fin n → α} (h : ∀ i : Fin n, a < w i) :
    valleySet (Fin.cons a w) = (valleySet w).map (Fin.succEmb n) := by
  simpa [Function.comp_def] using
    valleySet_eq_map_succ_of_lt_succ (w := Fin.cons a w) (fun i ↦ by simpa using h i)

/-- Prepending a strict minimum `a` via `Fin.cons` preserves the number of interior valleys. -/
theorem valleyCount_cons_of_lt {a : α} {w : Fin n → α} (h : ∀ i : Fin n, a < w i) :
    valleyCount (Fin.cons a w) = valleyCount w := by
  rw [valleyCount_def, valleySet_cons_of_lt h, Finset.card_map, ← valleyCount_def]

/-- Non-vacuity witness for `PaperLib.Tuple.IsValleyAt` on the nontrivial carrier `Fin 3 → ℕ`. -/
theorem exists_isValleyAt : ∃ (w : Fin 3 → ℕ) (i : Fin 3), IsValleyAt w i :=
  ⟨![1, 0, 2], 1, by decide⟩

/-- Non-tautology witness for `PaperLib.Tuple.IsValleyAt` on the nontrivial carrier `Fin 3 → ℕ`. -/
theorem exists_not_isValleyAt : ∃ (w : Fin 3 → ℕ) (i : Fin 3), ¬ IsValleyAt w i :=
  ⟨![0, 1, 2], 1, by decide⟩

end SequenceValleys

end Tuple

/-! ### Interior valleys of permutations -/

namespace Equiv.Perm

section PermValleys

variable {n : ℕ}

/-- A permutation $w \in \mathfrak{S}_n$ has an interior valley at position $i \in \mathrm{Fin}\,n$
if $0 < i$, $i + 1 < n$, and $w(i - 1) > w(i) < w(i + 1)$. -/
@[expose] def IsValleyAt (w : _root_.Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  Tuple.IsValleyAt (⇑w) i

/-- Definitional bridge relating `PaperLib.Equiv.Perm.IsValleyAt` to `PaperLib.Tuple.IsValleyAt`. -/
theorem isValleyAt_def (w : _root_.Equiv.Perm (Fin n)) (i : Fin n) :
    IsValleyAt w i ↔ Tuple.IsValleyAt (⇑w) i := Iff.rfl

/-- Explicit characterization of `PaperLib.Equiv.Perm.IsValleyAt`. -/
@[grind =]
theorem isValleyAt_iff (w : _root_.Equiv.Perm (Fin n)) (i : Fin n) :
    IsValleyAt w i ↔
      ∃ (h1 : 0 < i.val) (h2 : i.val + 1 < n),
        w ⟨i.val - 1, by omega⟩ > w i ∧ w i < w ⟨i.val + 1, h2⟩ := Iff.rfl

/-- Decidability of `PaperLib.Equiv.Perm.IsValleyAt` on `Fin n`. -/
instance instDecidablePredIsValleyAt (w : _root_.Equiv.Perm (Fin n)) :
    DecidablePred (IsValleyAt w) :=
  Tuple.instDecidablePredIsValleyAt (⇑w)

/-- Position `0` is never an interior valley of a permutation on `Fin (n + 1)`. -/
theorem not_isValleyAt_zero (w : _root_.Equiv.Perm (Fin (n + 1))) : ¬ IsValleyAt w 0 :=
  Tuple.not_isValleyAt_zero (⇑w)

/-- Position `Fin.last n` is never an interior valley of a permutation on `Fin (n + 1)`. -/
theorem not_isValleyAt_last (w : _root_.Equiv.Perm (Fin (n + 1))) :
    ¬ IsValleyAt w (Fin.last n) :=
  Tuple.not_isValleyAt_last (⇑w)

/-- Two adjacent positions `i.castSucc` and `i.succ` cannot both be interior valleys of a
permutation on `Fin (n + 1)`. -/
theorem not_isValleyAt_succ_of_isValleyAt {w : _root_.Equiv.Perm (Fin (n + 1))} {i : Fin n}
    (hi : IsValleyAt w i.castSucc) : ¬ IsValleyAt w i.succ :=
  Tuple.not_isValleyAt_succ_of_isValleyAt hi

/-- The finset of interior valley positions of a permutation `w : _root_.Equiv.Perm (Fin n)`. -/
@[expose] def valleySet (w : _root_.Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Tuple.valleySet (⇑w)

/-- Definitional bridge `valleySet w = Tuple.valleySet (⇑w)`. -/
theorem valleySet_def (w : _root_.Equiv.Perm (Fin n)) : valleySet w = Tuple.valleySet (⇑w) := rfl

/-- Filtering representation of `PaperLib.Equiv.Perm.valleySet`. -/
theorem valleySet_eq_filter (w : _root_.Equiv.Perm (Fin n)) :
    valleySet w = Finset.univ.filter (IsValleyAt w) := rfl

/-- Membership in `valleySet w` holds if and only if `IsValleyAt w i`. -/
@[simp, grind =]
theorem mem_valleySet_iff (w : _root_.Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ valleySet w ↔ IsValleyAt w i :=
  Tuple.mem_valleySet_iff (⇑w) i

/-- Every permutation on `Fin 0` has empty valley finset. -/
@[simp, grind =]
theorem valleySet_zero (w : _root_.Equiv.Perm (Fin 0)) : valleySet w = ∅ :=
  Tuple.valleySet_zero (⇑w)

/-- The identity permutation on `Fin n` has empty valley finset. -/
@[simp, grind =]
theorem valleySet_one : valleySet (1 : _root_.Equiv.Perm (Fin n)) = ∅ := by
  ext i
  simp only [mem_valleySet_iff, isValleyAt_iff, _root_.Equiv.Perm.one_apply,
    Finset.notMem_empty, iff_false]
  rintro ⟨h1, _, hgt, _⟩
  exact not_lt_of_ge (Fin.le_def.mpr (Nat.sub_le i.val 1)) hgt

/-- The number of interior valleys of a permutation `w : _root_.Equiv.Perm (Fin n)`. -/
@[expose] def valleyCount (w : _root_.Equiv.Perm (Fin n)) : ℕ :=
  Tuple.valleyCount (⇑w)

/-- Definitional bridge `valleyCount w = Tuple.valleyCount (⇑w)`. -/
theorem valleyCount_def (w : _root_.Equiv.Perm (Fin n)) :
    valleyCount w = Tuple.valleyCount (⇑w) := rfl

/-- Cardinality expression `valleyCount w = (valleySet w).card`. -/
theorem valleyCount_eq_card (w : _root_.Equiv.Perm (Fin n)) :
    valleyCount w = (valleySet w).card := rfl

/-- Every permutation on `Fin 0` has `0` interior valleys. -/
@[simp, grind =]
theorem valleyCount_zero (w : _root_.Equiv.Perm (Fin 0)) : valleyCount w = 0 :=
  Tuple.valleyCount_zero (⇑w)

/-- The identity permutation on `Fin n` has `0` interior valleys. -/
@[simp, grind =]
theorem valleyCount_one : valleyCount (1 : _root_.Equiv.Perm (Fin n)) = 0 := by
  simp [valleyCount_eq_card]

/-- Every permutation $w \in \mathfrak{S}_n$ has at most $\lfloor (n - 1) / 2 \rfloor$ interior
valleys. -/
theorem valleyCount_le_div_two (w : _root_.Equiv.Perm (Fin n)) :
    valleyCount w ≤ (n - 1) / 2 :=
  Tuple.valleyCount_le_div_two (⇑w)

/-- Precomposing a permutation with `Fin.revPerm` preserves its number of interior valleys. -/
theorem valleyCount_mul_revPerm (w : _root_.Equiv.Perm (Fin n)) :
    valleyCount (w * Fin.revPerm) = valleyCount w := by
  simpa [valleyCount_def, Function.comp_def] using Tuple.valleyCount_comp_rev (⇑w)

end PermValleys

/-! ### Realization of every admissible valley count -/

section Realization

/-- The adjacent-pair-reversal involution on `Fin n` with parameter $0 \le v \le (n - 1) / 2$,
swapping $(0, 1), (2, 3), \dots, (2v - 2, 2v - 1)$ and fixing $2v, \dots, n - 1$. In one-line
notation (1-indexed), this is $(2, 1, 4, 3, \dots, 2v, 2v - 1, 2v + 1, \dots, n)$. -/
@[expose] def adjPairRevPerm (n v : ℕ) (hv : v ≤ (n - 1) / 2) :
    _root_.Equiv.Perm (Fin n) where
  toFun i :=
    if hlt : i.val < 2 * v then
      if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
    else i
  invFun i :=
    if hlt : i.val < 2 * v then
      if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
    else i
  left_inv i := by
    dsimp only
    split_ifs <;> apply Fin.ext <;> dsimp only at * <;> omega
  right_inv i := by
    dsimp only
    split_ifs <;> apply Fin.ext <;> dsimp only at * <;> omega

/-- Pointwise evaluation formula for `PaperLib.Equiv.Perm.adjPairRevPerm`. -/
theorem adjPairRevPerm_apply (n v : ℕ) (hv : v ≤ (n - 1) / 2) (i : Fin n) :
    adjPairRevPerm n v hv i =
      if hlt : i.val < 2 * v then
        if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
      else i := rfl

/-- Underlying natural-number value formula for `PaperLib.Equiv.Perm.adjPairRevPerm`. -/
theorem adjPairRevPerm_val_apply (n v : ℕ) (hv : v ≤ (n - 1) / 2) (i : Fin n) :
    (adjPairRevPerm n v hv i).val =
      if i.val < 2 * v then
        if i.val % 2 = 0 then i.val + 1 else i.val - 1
      else i.val := by
  rw [adjPairRevPerm_apply]
  split_ifs <;> rfl

/-- Evaluation of `adjPairRevPerm` at an even index `i < 2 * v`. -/
theorem adjPairRevPerm_apply_of_lt_of_even {n v : ℕ} (hv : v ≤ (n - 1) / 2) {i : Fin n}
    (hlt : i.val < 2 * v) (heven : i.val % 2 = 0) :
    adjPairRevPerm n v hv i = ⟨i.val + 1, by omega⟩ := by
  apply Fin.ext
  rw [adjPairRevPerm_val_apply]
  dsimp only
  split_ifs
  rfl

/-- Evaluation of `adjPairRevPerm` at an odd index `i < 2 * v`. -/
theorem adjPairRevPerm_apply_of_lt_of_odd {n v : ℕ} (hv : v ≤ (n - 1) / 2) {i : Fin n}
    (hlt : i.val < 2 * v) (hodd : i.val % 2 = 1) :
    adjPairRevPerm n v hv i = ⟨i.val - 1, by omega⟩ := by
  apply Fin.ext
  rw [adjPairRevPerm_val_apply]
  dsimp only
  split_ifs <;> omega

/-- Evaluation of `adjPairRevPerm` on the fixed suffix `2 * v ≤ i`. -/
theorem adjPairRevPerm_apply_of_le {n v : ℕ} (hv : v ≤ (n - 1) / 2) {i : Fin n}
    (hle : 2 * v ≤ i.val) :
    adjPairRevPerm n v hv i = i := by
  apply Fin.ext
  rw [adjPairRevPerm_val_apply]
  split_ifs <;> omega

/-- For `v = 0`, `adjPairRevPerm n 0 hv` is the identity permutation. -/
@[simp, grind =]
theorem adjPairRevPerm_zero (n : ℕ) (hv : 0 ≤ (n - 1) / 2) :
    adjPairRevPerm n 0 hv = 1 := by
  ext i
  simp [adjPairRevPerm_val_apply]

/-- `adjPairRevPerm` is an involution. -/
@[simp]
theorem adjPairRevPerm_inv (n v : ℕ) (hv : v ≤ (n - 1) / 2) :
    (adjPairRevPerm n v hv)⁻¹ = adjPairRevPerm n v hv := rfl

/-- The interior valleys of `adjPairRevPerm n v hv` are precisely the odd indices strictly below
`2 * v`. -/
theorem isValleyAt_adjPairRevPerm_iff (n v : ℕ) (hv : v ≤ (n - 1) / 2) (i : Fin n) :
    IsValleyAt (adjPairRevPerm n v hv) i ↔ i.val < 2 * v ∧ i.val % 2 = 1 := by
  constructor
  · rintro ⟨h1, _, hgt, _⟩
    have hgt' : (adjPairRevPerm n v hv i).val <
        (adjPairRevPerm n v hv ⟨i.val - 1, by omega⟩).val := hgt
    rw [adjPairRevPerm_val_apply, adjPairRevPerm_val_apply] at hgt'
    dsimp only at hgt'
    split_ifs at hgt' <;> omega
  · rintro ⟨hlt, hodd⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · change (adjPairRevPerm n v hv i).val <
        (adjPairRevPerm n v hv ⟨i.val - 1, by omega⟩).val
      rw [adjPairRevPerm_val_apply, adjPairRevPerm_val_apply]
      dsimp only
      split_ifs <;> omega
    · change (adjPairRevPerm n v hv i).val <
        (adjPairRevPerm n v hv ⟨i.val + 1, by omega⟩).val
      rw [adjPairRevPerm_val_apply, adjPairRevPerm_val_apply]
      dsimp only
      split_ifs <;> omega

/-- The valley finset of `adjPairRevPerm n v hv` is the image of `Fin v` under
$k \mapsto 2k + 1$. -/
theorem valleySet_adjPairRevPerm (n v : ℕ) (hv : v ≤ (n - 1) / 2) :
    valleySet (adjPairRevPerm n v hv) =
      (Finset.univ : Finset (Fin v)).map
        ⟨fun k : Fin v ↦ (⟨2 * k.val + 1, by omega⟩ : Fin n), fun a b h ↦ by
          have hval : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val h
          exact Fin.ext (by omega)⟩ := by
  ext i
  rw [mem_valleySet_iff, isValleyAt_adjPairRevPerm_iff, Finset.mem_map]
  constructor
  · rintro ⟨hlt, hodd⟩
    refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by change 2 * (i.val / 2) + 1 = i.val; omega)
  · rintro ⟨k, _, hk⟩
    have hval : 2 * k.val + 1 = i.val := congrArg Fin.val hk
    omega

/-- The adjacent-pair-reversal permutation `adjPairRevPerm n v hv` has exactly `v` interior
valleys. -/
@[simp, grind =]
theorem valleyCount_adjPairRevPerm (n v : ℕ) (hv : v ≤ (n - 1) / 2) :
    valleyCount (adjPairRevPerm n v hv) = v := by
  rw [valleyCount_eq_card, valleySet_adjPairRevPerm, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- Every integer $0 \le v \le (n - 1) / 2$ is realized as the interior valley count of some
permutation $w \in \mathfrak{S}_n$. -/
theorem exists_perm_valleyCount_eq {n v : ℕ} (hv : v ≤ (n - 1) / 2) :
    ∃ w : _root_.Equiv.Perm (Fin n), valleyCount w = v :=
  ⟨adjPairRevPerm n v hv, valleyCount_adjPairRevPerm n v hv⟩

end Realization

/-! ### Comparison with permutation descents -/

section DescentComparison

variable {n : ℕ}

/-- Every interior valley at position `i` of a permutation `w : _root_.Equiv.Perm (Fin n)` induces a
descent at position `i - 1`. -/
theorem isDescentAt_pred_of_isValleyAt {w : _root_.Equiv.Perm (Fin n)} {i : Fin n}
    (hi : IsValleyAt w i) :
    w.IsDescentAt ⟨i.val - 1, by omega⟩ := by
  rcases hi with ⟨h1, _, hgt, _⟩
  refine ⟨by dsimp only; omega, ?_⟩
  have heq :
      (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, by dsimp only; omega⟩ : Fin n) = i := by
    ext; dsimp only; omega
  rw [heq]
  exact hgt

/-- Every permutation $w \in \mathfrak{S}_n$ has at most as many interior valleys as descents. -/
theorem valleyCount_le_descentCount (w : _root_.Equiv.Perm (Fin n)) :
    valleyCount w ≤ w.descentCount := by
  rw [valleyCount_eq_card, _root_.Equiv.Perm.descentCount_def]
  refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ ⟨i.val - 1, by omega⟩) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, mem_valleySet_iff] at hi
    rw [Finset.mem_coe, _root_.Equiv.Perm.mem_descentSet_iff]
    exact isDescentAt_pred_of_isValleyAt hi
  · intro i hi j hj hij
    rw [Finset.mem_coe, mem_valleySet_iff] at hi hj
    rcases hi with ⟨hi1, _⟩
    rcases hj with ⟨hj1, _⟩
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext (by omega)

end DescentComparison

/-! ### Concrete witnesses on `Fin 4` -/

section Witnesses

/-- The permutation $(1, 3, 2, 4)$ on `Fin 4`, represented by `_root_.Equiv.swap 1 2`, has `1`
interior valley (at position `2`). -/
theorem valleyCount_swap_one_two_fin_four :
    valleyCount (_root_.Equiv.swap (1 : Fin 4) 2) = 1 := by
  decide

/-- The permutation $(1, 3, 4, 2)$ on `Fin 4`, represented by
`_root_.Equiv.swap 1 2 * _root_.Equiv.swap 2 3`, has `0` interior valleys. -/
theorem valleyCount_swap_one_two_mul_two_three_fin_four :
    valleyCount (_root_.Equiv.swap (1 : Fin 4) 2 * _root_.Equiv.swap 2 3) = 0 := by
  decide

/-- Non-vacuity witness for `PaperLib.Equiv.Perm.IsValleyAt` on the nontrivial carrier `Fin 4`. -/
theorem exists_isValleyAt_fin_four :
    ∃ (w : _root_.Equiv.Perm (Fin 4)) (i : Fin 4), IsValleyAt w i :=
  ⟨_root_.Equiv.swap (1 : Fin 4) 2, 2, by decide⟩

/-- Non-tautology witness for `PaperLib.Equiv.Perm.IsValleyAt` on the nontrivial carrier `Fin 4`. -/
theorem exists_not_isValleyAt_fin_four :
    ∃ (w : _root_.Equiv.Perm (Fin 4)) (i : Fin 4), ¬ IsValleyAt w i :=
  ⟨_root_.Equiv.swap (1 : Fin 4) 2 * _root_.Equiv.swap 2 3, 2, by decide⟩

end Witnesses

end Equiv.Perm

end PaperLib
