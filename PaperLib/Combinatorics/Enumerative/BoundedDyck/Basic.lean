module

public import PaperLib.Combinatorics.Enumerative.Krattenthaler

/-!
# Height-Bounded Dyck Paths

General combinatorial theory of height-bounded Dyck words on top of Mathlib's `DyckWord` and
`DyckWord.height` / `DyckWord.peakFinset` from
`PaperLib.Combinatorics.Enumerative.Krattenthaler`.

## Main declarations

- `PaperLib.DyckWord.HeightBounded`: predicate `∀ k : ℕ, d.height k ≤ n` bounding the prefix height
  of `d` by `n`, together with decidability (`instDecidablePredHeightBounded`), length and peak
  characterizations (`heightBounded_iff_le_length`, `heightBounded_iff_forall_isPeak`),
  monotonicity (`heightBounded_mono`, `heightBounded_of_semilength_le`), and structural laws for
  `0`, `nest`, `+`, and `reflect`.
- `PaperLib.DyckWord.zigZag`: the unique height-`≤ 1` Dyck word `(UD)^k` of semilength `k`, with
  `eq_zigZag_of_heightBounded_one`.
- `PaperLib.DyckWord.boundedDyckCount`: count of Dyck words of semilength `k` and height at most
  `n`, with monotonicity (`boundedDyckCount_mono_left`), positivity (`boundedDyckCount_pos`), exact
  evaluations for `n = 0`, `k = 0`, `n = 1`, `n = 2` (via `PaperLib.DyckWord.heightTwoOfBoolVec`
  and the explicit bijection `PaperLib.DyckWord.heightTwoEquivFinBool`), Catalan upper bound and
  saturation for `k ≤ n`, and the first-return decomposition equivalence
  `PaperLib.DyckWord.boundedDyckFirstReturnEquiv` yielding the quadratic recurrence
  `PaperLib.DyckWord.boundedDyckCount_succ_succ`.
- `PaperLib.DyckWord.exists_heightBounded_two`, `PaperLib.DyckWord.exists_heightBounded_one_two`,
  `PaperLib.DyckWord.exists_not_heightBounded_one_two`,
  `PaperLib.DyckWord.exists_not_heightBounded_two_three`: non-vacuity positive and negative
  witnesses.

## References

- N. G. de Bruijn, D. E. Knuth, and S. O. Rice, *The Average Height of Planted Plane Trees*, in
  *Graph Theory and Computing*, Academic Press, 1972. DOI: `10.1016/b978-1-4832-3187-7.50007-6`.
- P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Mathematics 32 (1980),
  125–161. DOI: `10.1016/0012-365x(80)90050-3`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009.
  DOI: `10.1017/cbo9780511801655`.
- C. Krattenthaler, *Permutations with Restricted Patterns and Dyck Paths*, Advances in Applied
  Mathematics 27 (2001), 510–530. DOI: `10.1006/aama.2001.0747`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
* Ewa J. Infeld, *Counting Restricted Dyck Paths Through Random Walks*, arXiv:1510.05627 (2015)
  (source licensed under CC0 1.0).
-/

public section

open DyckWord DyckStep Finset

namespace PaperLib.DyckWord

/-! ### Prefix height structural lemmas -/

private theorem toList_add_eq (d₁ d₂ : DyckWord) : (d₁ + d₂).toList = d₁.toList ++ d₂.toList := rfl

private theorem toList_nest_eq (d : DyckWord) : d.nest.toList = [U] ++ d.toList ++ [D] := rfl

private theorem height_succ_of_getElem_eq_U (d : DyckWord) {k : ℕ} (hk : k < d.toList.length)
    (hU : d.toList[k]'hk = U) : d.height (k + 1) = d.height k + 1 := by
  have hk' : k + 1 ≤ 2 * d.semilength := by rw [d.two_mul_semilength_eq_length]; exact hk
  have h1 := two_mul_count_U_eq_height_add d k
  have h2 := two_mul_count_U_eq_height_add d (k + 1)
  rw [min_eq_left (by omega)] at h1
  rw [min_eq_left hk'] at h2
  have hc : (d.toList.take (k + 1)).count U = (d.toList.take k).count U + 1 := by
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hk, hU]; simp
  omega

private theorem height_succ_of_getElem_eq_D (d : DyckWord) {k : ℕ} (hk : k < d.toList.length)
    (hD : d.toList[k]'hk = D) : d.height (k + 1) + 1 = d.height k := by
  have hk' : k + 1 ≤ 2 * d.semilength := by rw [d.two_mul_semilength_eq_length]; exact hk
  have h1 := two_mul_count_U_eq_height_add d k
  have h2 := two_mul_count_U_eq_height_add d (k + 1)
  rw [min_eq_left (by omega)] at h1
  rw [min_eq_left hk'] at h2
  have hc : (d.toList.take (k + 1)).count U = (d.toList.take k).count U := by
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hk, hD]; simp
  omega

private theorem height_le_of_forall_U (d : DyckWord) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ d.toList.length)
    (hU : ∀ r (hr : r < d.toList.length), a ≤ r → r < b → d.toList[r]'hr = U) :
    d.height a ≤ d.height b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hlt : m < d.toList.length := by omega
    have hstep := height_succ_of_getElem_eq_U d hlt (hU m hlt hm (Nat.lt_succ_self m))
    have ih' := ih (by omega) fun r hr hr1 hr2 ↦ hU r hr hr1 (Nat.lt_succ_of_lt hr2)
    omega

private theorem height_le_of_forall_D (d : DyckWord) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ d.toList.length)
    (hD : ∀ r (hr : r < d.toList.length), a ≤ r → r < b → d.toList[r]'hr = D) :
    d.height b ≤ d.height a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hlt : m < d.toList.length := by omega
    have hstep := height_succ_of_getElem_eq_D d hlt (hD m hlt hm (Nat.lt_succ_self m))
    have ih' := ih (by omega) fun r hr hr1 hr2 ↦ hD r hr hr1 (Nat.lt_succ_of_lt hr2)
    omega

/-- After one step of any nonempty Dyck word `d`, the height is `1`. -/
theorem height_one_of_ne_zero {d : DyckWord} (hd : d ≠ 0) : d.height 1 = 1 := by
  have hne : d.toList ≠ [] := toList_ne_nil.mpr hd
  have hlen : 0 < d.toList.length := List.length_pos_iff.mpr hne
  have h0 : d.toList[0]'hlen = U := by
    rw [← List.head_eq_getElem_zero hne]; exact d.head_eq_U hne
  have h := height_succ_of_getElem_eq_U d hlen h0
  rw [height_zero] at h
  exact h

/-- Inside the brackets of `d.nest`, the height at step `k + 1` is `d.height k + 1`. -/
theorem height_nest_succ (d : DyckWord) {k : ℕ} (hk : k ≤ d.toList.length) :
    d.nest.height (k + 1) = d.height k + 1 := by
  have htake : d.nest.toList.take (k + 1) = U :: d.toList.take k := by
    rw [toList_nest_eq, List.take_append_of_le_length (by simp; omega),
      List.singleton_append, List.take_succ_cons]
  have hD := height_add_count_D d k
  rw [height_def, height_def, htake]
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq]
  omega

/-- On the left summand of `d₁ + d₂`, prefix height agrees with `d₁`. -/
theorem height_add_of_le (d₁ d₂ : DyckWord) {k : ℕ} (hk : k ≤ 2 * d₁.semilength) :
    (d₁ + d₂).height k = d₁.height k := by
  have hlen : k ≤ d₁.toList.length := by rwa [← d₁.two_mul_semilength_eq_length]
  rw [height_def, height_def, toList_add_eq, List.take_append_of_le_length hlen]

/-- After passing `d₁` inside `d₁ + d₂`, prefix height agrees with `d₂` shifted by
`2 * d₁.semilength`. -/
theorem height_add_of_ge (d₁ d₂ : DyckWord) {k : ℕ} (hk : 2 * d₁.semilength ≤ k) :
    (d₁ + d₂).height k = d₂.height (k - 2 * d₁.semilength) := by
  have hlen : d₁.toList.length ≤ k := by rwa [← d₁.two_mul_semilength_eq_length]
  have htake : (d₁ + d₂).toList.take k = d₁.toList ++ d₂.toList.take (k - 2 * d₁.semilength) := by
    rw [toList_add_eq, List.take_append, List.take_of_length_le hlen,
      d₁.two_mul_semilength_eq_length]
  have hD := height_add_count_D d₂ (k - 2 * d₁.semilength)
  rw [height_def, height_def, htake, List.count_append, List.count_append, d₁.count_U_eq_count_D]
  omega

/-- Prefix height of `d₁ + d₂` after `2 * d₁.semilength + k` steps equals `d₂.height k`. -/
@[grind =]
theorem height_add_left_add (d₁ d₂ : DyckWord) (k : ℕ) :
    (d₁ + d₂).height (2 * d₁.semilength + k) = d₂.height k := by
  rw [height_add_of_ge d₁ d₂ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-! ### The `HeightBounded` predicate and basic API -/

/-- A Dyck word `d` is height-bounded by `n` if its prefix height never exceeds `n`. -/
def HeightBounded (n : ℕ) (d : DyckWord) : Prop :=
  ∀ k : ℕ, d.height k ≤ n

/-- Definitional characterization of `PaperLib.DyckWord.HeightBounded`. -/
theorem heightBounded_def (n : ℕ) (d : DyckWord) :
    HeightBounded n d ↔ ∀ k : ℕ, d.height k ≤ n := Iff.rfl

/-- Height boundedness need only be checked on prefixes of length at most `d.toList.length`. -/
theorem heightBounded_iff_le_length (n : ℕ) (d : DyckWord) :
    HeightBounded n d ↔ ∀ k ≤ d.toList.length, d.height k ≤ n := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k ≤ d.toList.length
  · exact h k hk
  · rw [height_eq_zero_of_ge d (by rw [d.two_mul_semilength_eq_length]; omega)]
    exact Nat.zero_le n

/-- Height boundedness need only be checked on prefixes of length at most `2 * d.semilength`. -/
theorem heightBounded_iff_le_two_mul_semilength (n : ℕ) (d : DyckWord) :
    HeightBounded n d ↔ ∀ k ≤ 2 * d.semilength, d.height k ≤ n := by
  rw [heightBounded_iff_le_length, d.two_mul_semilength_eq_length]

/-- Height boundedness by `n` is decidable on `DyckWord`. -/
instance instDecidablePredHeightBounded (n : ℕ) : DecidablePred (HeightBounded n) := fun d ↦
  decidable_of_iff (∀ k ≤ d.toList.length, d.height k ≤ n) (heightBounded_iff_le_length n d).symm

/-- The empty Dyck word `0` has height bounded by every `n : ℕ`. -/
@[simp, grind .]
theorem heightBounded_zero_left (n : ℕ) : HeightBounded n 0 := fun k ↦ by
  rw [height_eq_zero_of_ge 0 (by simp)]
  exact Nat.zero_le n

/-- Only the empty Dyck word `0` has height bounded by `0`. -/
@[simp, grind =]
theorem heightBounded_zero_iff (d : DyckWord) : HeightBounded 0 d ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ heightBounded_zero_left 0⟩
  by_contra hne
  have h1 := height_one_of_ne_zero hne
  have hle := h 1
  omega

/-- Monotonicity of `HeightBounded` in the height bound `n`. -/
theorem heightBounded_mono {m n : ℕ} {d : DyckWord} (hmn : m ≤ n) (hd : HeightBounded m d) :
    HeightBounded n d :=
  fun k ↦ (hd k).trans hmn

/-- Every Dyck word of semilength at most `n` has height bounded by `n`. -/
theorem heightBounded_of_semilength_le {n : ℕ} {d : DyckWord} (h : d.semilength ≤ n) :
    HeightBounded n d := fun k ↦ by
  have htake : (d.toList.take k).count U ≤ d.toList.count U := by
    have hsub := d.toList.take_append_drop k
    have hc := congrArg (List.count U) hsub
    rw [List.count_append] at hc
    omega
  have hD := height_add_count_D d k
  change _ ≤ d.semilength at htake
  omega

/-- **Peak criterion for height boundedness**: `HeightBounded n d` holds if and only if every peak
of `d` has height at most `n`. -/
theorem heightBounded_iff_forall_isPeak (n : ℕ) (d : DyckWord) :
    HeightBounded n d ↔ ∀ k ∈ d.peakFinset, d.height (k + 1) ≤ n := by
  refine ⟨fun h k _ ↦ h (k + 1), fun hpeaks t ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; exact heightBounded_zero_left n t
  by_cases ht0 : t = 0
  · rw [ht0, height_zero]; exact Nat.zero_le n
  by_cases htge : 2 * d.semilength ≤ t
  · rw [height_eq_zero_of_ge d htge]; exact Nat.zero_le n
  push Not at htge
  have hne : d.toList ≠ [] := toList_ne_nil.mpr hd0
  have htlen : t < d.toList.length := by rwa [← d.two_mul_semilength_eq_length]
  rcases DyckStep.dichotomy d.toList[t] with hU | hD
  · have hlast : d.toList[d.toList.length - 1]? = some D := by
      rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne, d.getLast_eq_D hne]
    have htlt : t < d.toList.length - 1 := by
      by_contra! hle
      have hEq : t = d.toList.length - 1 := by omega
      rw [← hEq, List.getElem?_eq_getElem htlen, hU] at hlast
      cases hlast
    classical
    have hex : ∃ m, t < m ∧ m < d.toList.length ∧ d.toList[m]? = some D :=
      ⟨d.toList.length - 1, htlt, by omega, hlast⟩
    have hm := Nat.find_spec hex
    have hU_seg : ∀ r (hr : r < d.toList.length), t ≤ r → r < Nat.find hex →
        d.toList[r]'hr = U := fun r hr hr1 hr2 ↦
      (eq_or_lt_of_le hr1).elim (fun e ↦ e ▸ hU) fun hlt ↦
        (DyckStep.dichotomy _).resolve_right fun hrD ↦
          Nat.find_min hex hr2 ⟨hlt, hr, by rw [List.getElem?_eq_getElem hr, hrD]⟩
    have hpk : d.IsPeak (Nat.find hex - 1) := by
      rw [isPeak_def]
      refine ⟨?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some (hU_seg (Nat.find hex - 1) (by omega) (by omega) (by omega))
      · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
        exact hm.2.2
    have hle := height_le_of_forall_U d hm.1.le hm.2.1.le hU_seg
    have hpk_le := hpeaks (Nat.find hex - 1) ((mem_peakFinset d _).mpr hpk)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hpk_le
    exact hle.trans hpk_le
  · set F := (Finset.range t).filter (fun r ↦ d.toList[r]? = some U)
    have hneF : F.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by
      rw [List.getElem?_eq_getElem (by omega), ← List.head_eq_getElem_zero hne, d.head_eq_U hne]⟩⟩
    have hk_mem := Finset.max'_mem F hneF
    have hkt : F.max' hneF < t := mem_range.mp (mem_filter.mp hk_mem).1
    have hD_seg : ∀ r (hr : r < d.toList.length), F.max' hneF + 1 ≤ r → r < t + 1 →
        d.toList[r]'hr = D := fun r hr hr1 hr2 ↦
      (eq_or_lt_of_le (Nat.lt_succ_iff.mp hr2)).elim (fun e ↦ e ▸ hD) fun hrt ↦
        (DyckStep.dichotomy _).resolve_left fun hrU ↦ by
          have hle := Finset.le_max' F r (mem_filter.mpr
            ⟨mem_range.mpr hrt, by rw [List.getElem?_eq_getElem hr, hrU]⟩)
          omega
    have hpk : d.IsPeak (F.max' hneF) := by
      rw [isPeak_def]
      refine ⟨(mem_filter.mp hk_mem).2, ?_⟩
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (hD_seg (F.max' hneF + 1) (by omega) le_rfl (by omega))
    have hle := height_le_of_forall_D d hkt htlen.le fun r hr h1 h2 ↦
      hD_seg r hr h1 (Nat.lt_succ_of_lt h2)
    exact hle.trans (hpeaks (F.max' hneF) ((mem_peakFinset d _).mpr hpk))

/-- Nesting shifts the height bound by `1`:
`HeightBounded (n + 1) d.nest ↔ HeightBounded n d`. -/
@[simp, grind =]
theorem heightBounded_nest_iff (n : ℕ) (d : DyckWord) :
    HeightBounded (n + 1) d.nest ↔ HeightBounded n d := by
  refine ⟨fun h ↦ (heightBounded_iff_le_length n d).mpr fun k hk ↦ ?_,
    fun h ↦ (heightBounded_iff_le_length (n + 1) d.nest).mpr fun k hk ↦ ?_⟩
  · have hsucc := h (k + 1)
    rw [height_nest_succ d hk] at hsucc
    omega
  · rcases k with _ | k
    · rw [height_zero]; exact Nat.zero_le _
    · have hlen : d.nest.toList.length = d.toList.length + 2 := by
        rw [← d.nest.two_mul_semilength_eq_length, semilength_nest,
          ← d.two_mul_semilength_eq_length]; omega
      rw [hlen] at hk
      rcases Nat.lt_or_eq_of_le hk with hlt | heq
      · rw [height_nest_succ d (by omega)]; exact Nat.succ_le_succ (h k)
      · rw [heq, ← hlen, ← d.nest.two_mul_semilength_eq_length, height_two_mul_semilength]
        exact Nat.zero_le _

/-- No nested Dyck word has height bounded by `0`. -/
theorem not_heightBounded_nest_zero (d : DyckWord) : ¬ HeightBounded 0 d.nest := by
  rw [heightBounded_zero_iff]
  exact d.nest_ne_zero

/-- Concatenation preserves height bounds: `HeightBounded n (d₁ + d₂)` iff both `d₁` and `d₂`
have height bounded by `n`. -/
@[simp, grind =]
theorem heightBounded_add_iff (n : ℕ) (d₁ d₂ : DyckWord) :
    HeightBounded n (d₁ + d₂) ↔ HeightBounded n d₁ ∧ HeightBounded n d₂ := by
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
  · by_cases hk : k ≤ 2 * d₁.semilength
    · rw [← height_add_of_le d₁ d₂ hk]; exact h k
    · rw [height_eq_zero_of_ge d₁ (by omega)]; exact Nat.zero_le n
  · rw [← height_add_left_add d₁ d₂ k]; exact h _
  · by_cases hk : k ≤ 2 * d₁.semilength
    · rw [height_add_of_le d₁ d₂ hk]; exact h1 k
    · rw [height_add_of_ge d₁ d₂ (by omega)]; exact h2 _

/-- Reversal preserves height boundedness:
`HeightBounded n (reflect d) ↔ HeightBounded n d`. -/
@[simp, grind =]
theorem heightBounded_reflect_iff (n : ℕ) (d : DyckWord) :
    HeightBounded n (reflect d) ↔ HeightBounded n d := by
  have hfwd : ∀ q : DyckWord, HeightBounded n q → HeightBounded n (reflect q) := by
    intro q hq
    rw [heightBounded_iff_le_length]
    intro k hk
    rw [← (reflect q).two_mul_semilength_eq_length, semilength_reflect] at hk
    rw [height_reflect q hk]
    exact hq _
  exact ⟨fun h ↦ by simpa only [reflect_reflect] using hfwd (reflect d) h, hfwd d⟩

/-! ### Height `1` uniqueness and `zigZag` -/

/-- The zigzag Dyck word `(UD)^k` of semilength `k` and height at most `1`. -/
def zigZag : ℕ → DyckWord
  | 0 => 0
  | k + 1 => nest 0 + zigZag k

/-- `zigZag 0` is the empty Dyck word `0`. -/
@[simp]
theorem zigZag_zero : zigZag 0 = 0 := by rfl

/-- Step recurrence `zigZag (k + 1) = nest 0 + zigZag k`. -/
theorem zigZag_succ (k : ℕ) : zigZag (k + 1) = nest 0 + zigZag k := by rfl

/-- The semilength of `zigZag k` is `k`. -/
@[simp]
theorem semilength_zigZag (k : ℕ) : (zigZag k).semilength = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [zigZag_succ, semilength_add, semilength_nest, semilength_zero, ih]; omega

/-- Every `zigZag k` has height bounded by `1`. -/
@[simp]
theorem heightBounded_zigZag_one (k : ℕ) : HeightBounded 1 (zigZag k) := by
  induction k with
  | zero => exact heightBounded_zero_left 1
  | succ k ih =>
    rw [zigZag_succ, heightBounded_add_iff]
    exact ⟨(heightBounded_nest_iff 0 0).mpr (heightBounded_zero_left 0), ih⟩

/-- Every `zigZag k` has height bounded by any `n ≥ 1`. -/
theorem heightBounded_zigZag {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : HeightBounded n (zigZag k) :=
  heightBounded_mono hn (heightBounded_zigZag_one k)

/-- **Uniqueness of height-`1` Dyck words**: every Dyck word of height at most `1` equals
`zigZag d.semilength`. -/
theorem eq_zigZag_of_heightBounded_one {d : DyckWord} (hd : HeightBounded 1 d) :
    d = zigZag d.semilength := by
  by_cases h0 : d = 0
  · subst h0; simp
  · have hdecomp := nest_insidePart_add_outsidePart h0
    have hbd : HeightBounded 1 d.insidePart.nest ∧ HeightBounded 1 d.outsidePart := by
      rw [← heightBounded_add_iff 1, hdecomp]; exact hd
    have hin : d.insidePart = 0 :=
      (heightBounded_zero_iff _).mp ((heightBounded_nest_iff 0 _).mp hbd.1)
    have hout : d.outsidePart = zigZag d.outsidePart.semilength :=
      eq_zigZag_of_heightBounded_one hbd.2
    have hsemi := semilength_insidePart_add_semilength_outsidePart_add_one h0
    rw [hin, semilength_zero, zero_add] at hsemi
    conv_lhs => rw [← hdecomp, hin, hout]
    rw [← hsemi, zigZag_succ]
termination_by d.semilength
decreasing_by exact semilength_outsidePart_lt h0

/-! ### Enumeration, small heights, Catalan saturation, and first-return recurrence -/

/-- Number of Dyck words of semilength `k` whose prefix height never exceeds `n`. -/
def boundedDyckCount (n k : ℕ) : ℕ :=
  #{d : {d : DyckWord // d.semilength = k} | HeightBounded n d.val}

/-- Definitional formula for `PaperLib.DyckWord.boundedDyckCount`. -/
theorem boundedDyckCount_def (n k : ℕ) :
    boundedDyckCount n k = #{d : {d : DyckWord // d.semilength = k} | HeightBounded n d.val} := by
  rfl

/-- `boundedDyckCount n k` as the cardinality of the `Fintype` of height-bounded Dyck words of
semilength `k`. -/
theorem boundedDyckCount_eq_card (n k : ℕ) :
    boundedDyckCount n k =
      Fintype.card {d : {d : DyckWord // d.semilength = k} // HeightBounded n d.val} := by
  rw [boundedDyckCount_def, Fintype.card_subtype]

/-- There is a unique height-bounded Dyck word of semilength `0` for every `n : ℕ`. -/
@[simp, grind =]
theorem boundedDyckCount_zero_right (n : ℕ) : boundedDyckCount n 0 = 1 := by
  rw [boundedDyckCount_eq_card, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨0, semilength_zero⟩, heightBounded_zero_left n⟩, fun ⟨⟨d, hd⟩, _⟩ ↦ ?_⟩
  apply Subtype.ext; apply Subtype.ext
  have hlen : d.toList.length = 0 := by rw [← d.two_mul_semilength_eq_length, hd]
  exact toList_eq_nil.mp (List.length_eq_zero_iff.mp hlen)

/-- Only the empty Dyck word has height bounded by `0`. -/
@[simp, grind =]
theorem boundedDyckCount_zero_left (k : ℕ) :
    boundedDyckCount 0 k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), boundedDyckCount_eq_card,
      Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨d, hd⟩, hb⟩ ↦ ?_⟩
    have hd0 : d = 0 := (heightBounded_zero_iff d).mp hb
    rw [hd0, semilength_zero] at hd
    exact Nat.succ_ne_zero k hd.symm

/-- For every semilength `k`, there is a unique Dyck word of height at most `1` (`zigZag k`). -/
@[simp, grind =]
theorem boundedDyckCount_one (k : ℕ) : boundedDyckCount 1 k = 1 := by
  rw [boundedDyckCount_eq_card, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨zigZag k, semilength_zigZag k⟩, heightBounded_zigZag_one k⟩, fun ⟨⟨d, hd⟩, hb⟩ ↦ ?_⟩
  apply Subtype.ext; apply Subtype.ext
  exact (eq_zigZag_of_heightBounded_one hb).trans (congrArg zigZag hd)

/-- Monotonicity of `boundedDyckCount` in the height bound `n`. -/
theorem boundedDyckCount_mono_left {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    boundedDyckCount m k ≤ boundedDyckCount n k := by
  rw [boundedDyckCount_def, boundedDyckCount_def]
  exact Finset.card_le_card fun d hd ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact heightBounded_mono hmn hd

/-- For `n ≥ 1`, there is at least one Dyck word of semilength `k` and height at most `n`. -/
theorem boundedDyckCount_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 < boundedDyckCount n k := by
  calc
    0 < boundedDyckCount 1 k := by rw [boundedDyckCount_one]; exact Nat.zero_lt_one
    _ ≤ boundedDyckCount n k := boundedDyckCount_mono_left hn k

private def midSteps (xs : List Bool) : List DyckStep :=
  xs.flatMap fun b ↦ if b then [D, U] else [U, D]

private theorem midSteps_nil : midSteps [] = [] := rfl

private theorem midSteps_cons (b : Bool) (xs : List Bool) :
    midSteps (b :: xs) = (if b then [D, U] else [U, D]) ++ midSteps xs := rfl

private theorem length_midSteps (xs : List Bool) : (midSteps xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [midSteps_nil]
  | cons b xs ih =>
    have hlen : (if b then [D, U] else [U, D]).length = 2 := by cases b <;> rfl
    rw [midSteps_cons, List.length_append, hlen, ih, List.length_cons]
    omega

private theorem count_U_midSteps (xs : List Bool) : (midSteps xs).count U = xs.length := by
  induction xs with
  | nil => simp [midSteps_nil]
  | cons b xs ih =>
    have hU : (if b then [D, U] else [U, D]).count U = 1 := by cases b <;> rfl
    rw [midSteps_cons, List.count_append, hU, ih, List.length_cons]
    omega

private theorem count_D_midSteps (xs : List Bool) : (midSteps xs).count D = xs.length := by
  induction xs with
  | nil => simp [midSteps_nil]
  | cons b xs ih =>
    have hD : (if b then [D, U] else [U, D]).count D = 1 := by cases b <;> rfl
    rw [midSteps_cons, List.count_append, hD, ih, List.length_cons]
    omega

private theorem count_take_midSteps (xs : List Bool) (t : ℕ) :
    ((midSteps xs).take t).count D ≤ ((midSteps xs).take t).count U + 1 ∧
      ((midSteps xs).take t).count U ≤ ((midSteps xs).take t).count D + 1 := by
  induction xs generalizing t with
  | nil => simp [midSteps_nil]
  | cons b xs ih =>
    rcases t with _ | _ | t
    · simp
    · cases b <;> simp [midSteps_cons]
    · have hlen : (if b then [D, U] else [U, D]).length = 2 := by cases b <;> rfl
      have hU : (if b then [D, U] else [U, D]).count U = 1 := by cases b <;> rfl
      have hD : (if b then [D, U] else [U, D]).count D = 1 := by cases b <;> rfl
      have htake : (midSteps (b :: xs)).take (t + 2) =
          (if b then [D, U] else [U, D]) ++ (midSteps xs).take t := by
        rw [midSteps_cons, List.take_append, List.take_of_length_le (by omega), hlen]
        simp
      rw [htake, List.count_append, List.count_append, hU, hD]
      have ih' := ih t
      omega

private theorem count_take_midSteps_two_mul_add_one (xs : List Bool) {j : ℕ}
    (hj : j < xs.length) :
    ((midSteps xs).take (2 * j + 1)).count U = (if xs[j]'hj then j else j + 1) ∧
      ((midSteps xs).take (2 * j + 1)).count D = (if xs[j]'hj then j + 1 else j) := by
  induction xs generalizing j with
  | nil => cases hj
  | cons b xs ih =>
    rcases j with _ | j
    · cases b <;> simp [midSteps_cons]
    · have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      have hlen : (if b then [D, U] else [U, D]).length = 2 := by cases b <;> rfl
      have hU : (if b then [D, U] else [U, D]).count U = 1 := by cases b <;> rfl
      have hD : (if b then [D, U] else [U, D]).count D = 1 := by cases b <;> rfl
      have htake : (midSteps (b :: xs)).take (2 * (j + 1) + 1) =
          (if b then [D, U] else [U, D]) ++ (midSteps xs).take (2 * j + 1) := by
        rw [midSteps_cons, List.take_append, List.take_of_length_le (by omega), hlen]
        simp [show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega]
      have hget : (b :: xs)[j + 1]'hj = xs[j]'hj' := rfl
      obtain ⟨ihU, ihD⟩ := ih hj'
      rw [htake, List.count_append, List.count_append, hU, hD, ihU, ihD, hget]
      cases xs[j]'hj' <;> simp <;> omega

private theorem height_two_mul_add_one_of_heightBounded_two {d : DyckWord}
    (hb : HeightBounded 2 d) {r : ℕ} (hr : 2 * r + 1 ≤ 2 * d.semilength) :
    d.height (2 * r + 1) = 1 := by
  have hpar := two_mul_count_U_eq_height_add d (2 * r + 1)
  rw [min_eq_left hr] at hpar
  have hle := hb (2 * r + 1)
  omega

private theorem height_two_mul_of_heightBounded_two {d : DyckWord}
    (hb : HeightBounded 2 d) {r : ℕ} (hr : 2 * r ≤ 2 * d.semilength) :
    d.height (2 * r) = 0 ∨ d.height (2 * r) = 2 := by
  have hpar := two_mul_count_U_eq_height_add d (2 * r)
  rw [min_eq_left hr] at hpar
  have hle := hb (2 * r)
  omega

/-- Explicit Dyck word of semilength `k + 1` and height at most `2` associated to a boolean
vector `v : Fin k → Bool`, returning to height `0` at `2 * (j + 1)` if and only if `v j = true`.
-/
def heightTwoOfBoolVec {k : ℕ} (v : Fin k → Bool) : DyckWord where
  toList := U :: (List.ofFn v).flatMap (fun b ↦ if b then [D, U] else [U, D]) ++ [D]
  count_U_eq_count_D := by
    have hU := count_U_midSteps (List.ofFn v)
    have hD := count_D_midSteps (List.ofFn v)
    change ([U] ++ midSteps (List.ofFn v) ++ [D]).count U =
      ([U] ++ midSteps (List.ofFn v) ++ [D]).count D
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      reduceCtorEq, beq_iff_eq, hU, hD]
    omega
  count_D_le_count_U t := by
    rcases t with _ | t
    · simp
    · have hlen : (List.ofFn v).length = k := List.length_ofFn
      change (([U] ++ midSteps (List.ofFn v) ++ [D]).take (t + 1)).count D ≤
        (([U] ++ midSteps (List.ofFn v) ++ [D]).take (t + 1)).count U
      by_cases ht : t ≤ 2 * k
      · have hlen' : ([U] ++ midSteps (List.ofFn v)).length = 2 * k + 1 := by
          simp [length_midSteps, hlen]
        have htake : ([U] ++ midSteps (List.ofFn v) ++ [D]).take (t + 1) =
            U :: (midSteps (List.ofFn v)).take t := by
          rw [List.take_append_of_le_length (by omega), List.singleton_append, List.take_succ_cons]
        have hmid := (count_take_midSteps (List.ofFn v) t).1
        rw [htake]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq]
        omega
      · have hfull : ([U] ++ midSteps (List.ofFn v) ++ [D]).take (t + 1) =
            [U] ++ midSteps (List.ofFn v) ++ [D] :=
          List.take_of_length_le (by simp [length_midSteps, hlen]; omega)
        have hU := count_U_midSteps (List.ofFn v)
        have hD := count_D_midSteps (List.ofFn v)
        rw [hfull]
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          reduceCtorEq, beq_iff_eq, hU, hD]
        omega

/-- The semilength of `heightTwoOfBoolVec v` for `v : Fin k → Bool` is `k + 1`. -/
@[simp, grind =]
theorem semilength_heightTwoOfBoolVec {k : ℕ} (v : Fin k → Bool) :
    (heightTwoOfBoolVec v).semilength = k + 1 := by
  have hlen : (heightTwoOfBoolVec v).toList.length = 2 * (k + 1) := by
    change (U :: midSteps (List.ofFn v) ++ [D]).length = _
    simp [length_midSteps]
    omega
  have h2 := (heightTwoOfBoolVec v).two_mul_semilength_eq_length
  omega

/-- Every `heightTwoOfBoolVec v` has height bounded by `2`. -/
@[simp, grind .]
theorem heightBounded_heightTwoOfBoolVec {k : ℕ} (v : Fin k → Bool) :
    HeightBounded 2 (heightTwoOfBoolVec v) := by
  intro t
  rcases t with _ | t
  · rw [height_zero]; exact Nat.zero_le 2
  · have hlen : (List.ofFn v).length = k := List.length_ofFn
    by_cases ht : t ≤ 2 * k
    · have hlen' : ([U] ++ midSteps (List.ofFn v)).length = 2 * k + 1 := by
        simp [length_midSteps, hlen]
      have htake : (heightTwoOfBoolVec v).toList.take (t + 1) =
          U :: (midSteps (List.ofFn v)).take t := by
        change ([U] ++ midSteps (List.ofFn v) ++ [D]).take (t + 1) = _
        rw [List.take_append_of_le_length (by omega), List.singleton_append, List.take_succ_cons]
      have hmid := (count_take_midSteps (List.ofFn v) t).2
      rw [height_def, htake]
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq]
      omega
    · rw [height_eq_zero_of_ge _ (by rw [semilength_heightTwoOfBoolVec]; omega)]
      exact Nat.zero_le 2

/-- At each interior even index `2 * (j + 1)`, `heightTwoOfBoolVec v` has height `0` if
`v j = true` and height `2` if `v j = false`. -/
@[simp, grind =]
theorem height_two_mul_succ_heightTwoOfBoolVec {k : ℕ} (v : Fin k → Bool) (j : Fin k) :
    (heightTwoOfBoolVec v).height (2 * (j.val + 1)) = if v j then 0 else 2 := by
  have hj : j.val < (List.ofFn v).length := by rw [List.length_ofFn]; exact j.isLt
  have hlen : ([U] ++ midSteps (List.ofFn v)).length = 2 * (List.ofFn v).length + 1 := by
    simp [length_midSteps]
  have htake : (heightTwoOfBoolVec v).toList.take (2 * (j.val + 1)) =
      U :: (midSteps (List.ofFn v)).take (2 * j.val + 1) := by
    change ([U] ++ midSteps (List.ofFn v) ++ [D]).take (2 * (j.val + 1)) = _
    rw [List.take_append_of_le_length (by omega), List.singleton_append,
      show 2 * (j.val + 1) = (2 * j.val + 1) + 1 by omega, List.take_succ_cons]
  obtain ⟨hU, hD⟩ := count_take_midSteps_two_mul_add_one (List.ofFn v) hj
  rw [List.getElem_ofFn] at hU hD
  rw [height_def, htake]
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq, hU, hD]
  cases v j <;> simp; omega

/-- **Height-`2` boolean vector bijection**: height-`≤ 2` Dyck words of semilength `k + 1` biject
explicitly with boolean vectors `Fin k → Bool`, where `j ↦ true` records that the path touches
ground (`height (2 * (j + 1)) = 0`) at the `j`-th interior even step. -/
def heightTwoEquivFinBool (k : ℕ) :
    {d : {d : DyckWord // d.semilength = k + 1} // HeightBounded 2 d.val} ≃ (Fin k → Bool) where
  toFun d j := decide (d.val.val.height (2 * (j.val + 1)) = 0)
  invFun v :=
    ⟨⟨heightTwoOfBoolVec v, semilength_heightTwoOfBoolVec v⟩, heightBounded_heightTwoOfBoolVec v⟩
  left_inv d := by
    apply Subtype.ext; apply Subtype.ext
    set v : Fin k → Bool := fun j ↦ decide (d.val.val.height (2 * (j.val + 1)) = 0)
    set d' := heightTwoOfBoolVec v
    have hd'_semi : d'.semilength = k + 1 := semilength_heightTwoOfBoolVec v
    have hsemi : d'.semilength = d.val.val.semilength := hd'_semi.trans d.val.property.symm
    have hht : ∀ t : ℕ, d'.height t = d.val.val.height t := fun t ↦ by
      by_cases ht : 2 * (k + 1) ≤ t
      · rw [height_eq_zero_of_ge d' (by omega), height_eq_zero_of_ge d.val.val
          (by rw [d.val.property]; omega)]
      · push Not at ht
        rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
        · rcases r with _ | j
          · simp
          · have hj : j < k := by omega
            have h1 := height_two_mul_succ_heightTwoOfBoolVec v ⟨j, hj⟩
            have h2 := height_two_mul_of_heightBounded_two d.property (r :=
                j + 1) (by rw [d.val.property]; omega)
            rcases h2 with h0 | h2
            · simp [d', v, h1, h0]
            · simp [d', v, h1, h2]
        · rw [height_two_mul_add_one_of_heightBounded_two (heightBounded_heightTwoOfBoolVec v)
              (by rw [hd'_semi]; omega),
            height_two_mul_add_one_of_heightBounded_two d.property (by rw [d.val.property]; omega)]
    exact heightLe_antisymm
      ((heightLe_def _ _).mpr ⟨hsemi, fun t ↦ (hht t).le⟩)
      ((heightLe_def _ _).mpr ⟨hsemi.symm, fun t ↦ (hht t).ge⟩)
  right_inv v := by
    ext j
    dsimp only
    rw [height_two_mul_succ_heightTwoOfBoolVec]
    cases v j <;> simp

/-- Forward evaluation of `heightTwoEquivFinBool`. -/
@[simp, grind =]
theorem heightTwoEquivFinBool_apply (k : ℕ)
    (d : {d : {d : DyckWord // d.semilength = k + 1} // HeightBounded 2 d.val}) (j : Fin k) :
    heightTwoEquivFinBool k d j = decide (d.val.val.height (2 * (j.val + 1)) = 0) := by rfl

/-- Underlying Dyck word of `(heightTwoEquivFinBool k).symm v`. -/
theorem val_heightTwoEquivFinBool_symm (k : ℕ) (v : Fin k → Bool) :
    ((heightTwoEquivFinBool k).symm v).val.val = heightTwoOfBoolVec v := by rfl

/-- At each interior even index `2 * (j + 1)`, the Dyck word `(heightTwoEquivFinBool k).symm v`
has height `0` if `v j = true` and `2` if `v j = false`. -/
@[simp, grind =]
theorem height_heightTwoEquivFinBool_symm (k : ℕ) (v : Fin k → Bool) (j : Fin k) :
    ((heightTwoEquivFinBool k).symm v).val.val.height (2 * (j.val + 1)) = if v j then 0 else 2 :=
  height_two_mul_succ_heightTwoOfBoolVec v j

/-- Enumeration of Dyck words of semilength `k` and height at most `2`: `1` for `k = 0`, and
`2 ^ (k - 1)` for `k ≥ 1`. -/
theorem boundedDyckCount_two (k : ℕ) :
    boundedDyckCount 2 k = if k = 0 then 1 else 2 ^ (k - 1) := by
  rcases k with _ | k
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), boundedDyckCount_eq_card,
      Fintype.card_congr (heightTwoEquivFinBool k), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.add_sub_cancel]

/-- The number of height-bounded Dyck words of semilength `k` never exceeds the `k`-th Catalan
number. -/
theorem boundedDyckCount_le_catalan (n k : ℕ) : boundedDyckCount n k ≤ catalan k := by
  rw [boundedDyckCount_def, ← card_dyckWord_semilength_eq_catalan k]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- When the height bound `n` is at least the semilength `k`, every Dyck word of semilength `k`
is height-bounded, so `boundedDyckCount n k = catalan k`. -/
theorem boundedDyckCount_eq_catalan_of_le {n k : ℕ} (h : k ≤ n) :
    boundedDyckCount n k = catalan k := by
  rw [boundedDyckCount_def, ← card_dyckWord_semilength_eq_catalan k,
    Finset.filter_eq_self.mpr (fun d _ ↦ heightBounded_of_semilength_le (d.property.le.trans h)),
    Finset.card_univ]

private theorem boundedDyckSigma_ext {n k : ℕ}
    {s₁ s₂ : Σ i : Fin (k + 1),
      {d₁ : {d : DyckWord // d.semilength = i.val} // HeightBounded n d₁.val} ×
      {d₂ : {d : DyckWord // d.semilength = k - i.val} // HeightBounded (n + 1) d₂.val}}
    (hi : s₁.1 = s₂.1) (h1 : s₁.2.1.val.val = s₂.2.1.val.val) (h2 : s₁.2.2.val.val =
        s₂.2.2.val.val) :
    s₁ = s₂ := by
  rcases s₁ with ⟨i₁, ⟨⟨d₁, hd₁⟩, hb₁⟩, ⟨⟨e₁, he₁⟩, hc₁⟩⟩
  rcases s₂ with ⟨i₂, ⟨⟨d₂, hd₂⟩, hb₂⟩, ⟨⟨e₂, he₂⟩, hc₂⟩⟩
  dsimp only at hi h1 h2
  subst hi h1 h2
  rfl

/-- **First-return decomposition for height-bounded Dyck words**: every nonempty Dyck word `d` of
semilength `k + 1` with height at most `n + 1` decomposes uniquely via `d = d₁.nest + d₂` into
the inside part `d₁` of semilength `i < k + 1` with height at most `n` and the outside part `d₂`
of semilength `k - i` with height at most `n + 1`. -/
def boundedDyckFirstReturnEquiv (n k : ℕ) :
    {d : {d : DyckWord // d.semilength = k + 1} // HeightBounded (n + 1) d.val} ≃
      Σ i : Fin (k + 1),
        {d₁ : {d : DyckWord // d.semilength = i.val} // HeightBounded n d₁.val} ×
        {d₂ : {d : DyckWord // d.semilength = k - i.val} // HeightBounded (n + 1) d₂.val} where
  toFun d :=
    have hd0 : d.val.val ≠ 0 := fun h0 ↦ by
      have h := d.val.property; rw [h0, semilength_zero] at h; omega
    have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hd0
    have hbd : HeightBounded (n + 1) d.val.val.insidePart.nest ∧
        HeightBounded (n + 1) d.val.val.outsidePart := by
      rw [← heightBounded_add_iff (n + 1), nest_insidePart_add_outsidePart hd0]
      exact d.property
    let i : Fin (k + 1) := ⟨d.val.val.insidePart.semilength, by have := d.val.property; omega⟩
    ⟨i,
      ⟨⟨d.val.val.insidePart, rfl⟩, (heightBounded_nest_iff n _).mp hbd.1⟩,
      ⟨⟨d.val.val.outsidePart, by
        change d.val.val.outsidePart.semilength = k - d.val.val.insidePart.semilength
        have := d.val.property; omega⟩, hbd.2⟩⟩
  invFun s :=
    ⟨⟨s.2.1.val.val.nest + s.2.2.val.val, by
      rw [semilength_add, semilength_nest, s.2.1.val.property, s.2.2.val.property]
      have hi := s.1.isLt; omega⟩,
      (heightBounded_add_iff (n + 1) _ _).mpr
        ⟨(heightBounded_nest_iff n _).mpr s.2.1.property, s.2.2.property⟩⟩
  left_inv d := by
    apply Subtype.ext; apply Subtype.ext
    have hd0 : d.val.val ≠ 0 := fun h0 ↦ by
      have h := d.val.property; rw [h0, semilength_zero] at h; omega
    exact nest_insidePart_add_outsidePart hd0
  right_inv s := by
    refine boundedDyckSigma_ext ?_ ?_ ?_
    · ext; dsimp only
      rw [insidePart_add nest_ne_zero, insidePart_nest, s.2.1.val.property]
    · dsimp only
      rw [insidePart_add nest_ne_zero, insidePart_nest]
    · dsimp only
      rw [outsidePart_add nest_ne_zero, outsidePart_nest, zero_add]

/-- Semilength index of `boundedDyckFirstReturnEquiv` is `d.1.1.insidePart.semilength`. -/
@[simp]
theorem val_boundedDyckFirstReturnEquiv_fst (n k : ℕ)
    (d : {d : {d : DyckWord // d.semilength = k + 1} // HeightBounded (n + 1) d.val}) :
    ((boundedDyckFirstReturnEquiv n k d).1 : ℕ) = d.val.val.insidePart.semilength := by rfl

/-- Inside component of `boundedDyckFirstReturnEquiv` is `d.1.1.insidePart`. -/
@[simp]
theorem val_boundedDyckFirstReturnEquiv_snd_fst (n k : ℕ)
    (d : {d : {d : DyckWord // d.semilength = k + 1} // HeightBounded (n + 1) d.val}) :
    (boundedDyckFirstReturnEquiv n k d).2.1.val.val = d.val.val.insidePart := by rfl

/-- Outside component of `boundedDyckFirstReturnEquiv` is `d.1.1.outsidePart`. -/
@[simp]
theorem val_boundedDyckFirstReturnEquiv_snd_snd (n k : ℕ)
    (d : {d : {d : DyckWord // d.semilength = k + 1} // HeightBounded (n + 1) d.val}) :
    (boundedDyckFirstReturnEquiv n k d).2.2.val.val = d.val.val.outsidePart := by rfl

/-- Reconstruction under `(boundedDyckFirstReturnEquiv n k).symm` is `d₁.nest + d₂`. -/
@[simp]
theorem val_boundedDyckFirstReturnEquiv_symm (n k : ℕ)
    (s : Σ i : Fin (k + 1),
      {d₁ : {d : DyckWord // d.semilength = i.val} // HeightBounded n d₁.val} ×
      {d₂ : {d : DyckWord // d.semilength = k - i.val} // HeightBounded (n + 1) d₂.val}) :
    ((boundedDyckFirstReturnEquiv n k).symm s).val.val = s.2.1.val.val.nest + s.2.2.val.val := by
        rfl

/-- **First-return recurrence for height-bounded Dyck words**:
`boundedDyckCount (n + 1) (k + 1) = ∑ i ∈ range (k + 1), boundedDyckCount n i *
boundedDyckCount (n + 1) (k - i)`. -/
theorem boundedDyckCount_succ_succ (n k : ℕ) :
    boundedDyckCount (n + 1) (k + 1) =
      ∑ i ∈ Finset.range (k + 1), boundedDyckCount n i * boundedDyckCount (n + 1) (k - i) := by
  rw [boundedDyckCount_eq_card, Fintype.card_congr (boundedDyckFirstReturnEquiv n k),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, ← boundedDyckCount_eq_card]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ boundedDyckCount n i * boundedDyckCount (n + 1) (k - i)) (k + 1)

/-! ### Non-vacuity positive and negative witnesses -/

/-- Positive witness for `HeightBounded` at semilength `2`: `nest (nest 0)` (`UUDD`) has
semilength `2` and height bounded by `2`. -/
theorem exists_heightBounded_two : ∃ d : DyckWord, d.semilength = 2 ∧ HeightBounded 2 d :=
  ⟨nest (nest 0), by simp, heightBounded_of_semilength_le (by simp)⟩

/-- Positive witness for `HeightBounded 1` at semilength `2`: `zigZag 2` (`UDUD`) has
semilength `2` and height bounded by `1`. -/
theorem exists_heightBounded_one_two : ∃ d : DyckWord, d.semilength = 2 ∧ HeightBounded 1 d :=
  ⟨zigZag 2, semilength_zigZag 2, heightBounded_zigZag_one 2⟩

/-- Negative witness for `HeightBounded 1` at semilength `2`: `nest (nest 0)` (`UUDD`) has
height `2` at prefix `2` and hence fails `HeightBounded 1`. -/
theorem exists_not_heightBounded_one_two :
    ∃ d : DyckWord, d.semilength = 2 ∧ ¬ HeightBounded 1 d := by
  refine ⟨nest (nest 0), by simp, fun h ↦ ?_⟩
  have h2 := h 2
  rw [height_nest_succ (nest 0) (by simp [← two_mul_semilength_eq_length]),
    height_nest_succ 0 (by simp), height_zero] at h2
  omega

/-- Negative witness for `HeightBounded 2` at semilength `3`: `nest (nest (nest 0))` (`UUUDDD`)
has height `3` at prefix `3` and hence fails `HeightBounded 2`. -/
theorem exists_not_heightBounded_two_three :
    ∃ d : DyckWord, d.semilength = 3 ∧ ¬ HeightBounded 2 d := by
  refine ⟨nest (nest (nest 0)), by simp, fun h ↦ ?_⟩
  have h3 := h 3
  rw [height_nest_succ (nest (nest 0)) (by simp [← two_mul_semilength_eq_length]),
    height_nest_succ (nest 0) (by simp [← two_mul_semilength_eq_length]),
    height_nest_succ 0 (by simp), height_zero] at h3
  omega

end PaperLib.DyckWord

end
