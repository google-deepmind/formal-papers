module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Data.ENat.Lattice

/-!
# Appearance Functions of One-Sided Infinite Words

This module develops the start-appearance function `InfiniteWord.startAppearance` ($S_w(n)$)
and the prefix-contained appearance function `InfiniteWord.appearance` ($A_w(n)$) for
one-sided infinite words $w : \mathbb{N} \to \alpha$ over an arbitrary alphabet $\alpha$:

1. **Definitions and finite-range finiteness**: `startAppearanceENat`, `startAppearance`,
   `appearanceENat`, `appearance`, `firstOccurrence`, `IsLastFactorAt`, values at `n = 0`,
   finiteness of `oneSidedLanguageOfLength w n` and of both appearance functions whenever
   `(Set.range w).Finite` (and in particular whenever `[Finite α]`), and sharp extremal
   specifications.
2. **Shift identity, last factors, monotonicity, and complexity**: the fundamental identity
   $A_w(n) = S_w(n) + n - 1$, characterization of `startAppearance w n` via last-appearing
   length-$n$ factors, monotonicity of `startAppearance` and strict monotonicity of `appearance`
   for `n ≥ 1`, the complexity lower bounds `oneSidedComplexity w n ≤ startAppearance w n` and
   `oneSidedComplexity w n + n - 1 ≤ appearance w n`, and invariance under injective alphabet maps.
3. **Concrete witnesses**: evaluations on the constant Boolean word, the alternating period-$2$
   word, and a period-$3$ indicator word showing strict growth of `startAppearance`.

## Main declarations

* `InfiniteWord.startAppearanceENat`, `InfiniteWord.startAppearance`,
  `InfiniteWord.appearanceENat`, `InfiniteWord.appearance`, `InfiniteWord.firstOccurrence`,
  `InfiniteWord.IsLastFactorAt`.
* `InfiniteWord.oneSidedLanguageOfLength_finite_of_ne_top`,
  `InfiniteWord.startAppearanceENat_ne_top_of_finite_range`,
  `InfiniteWord.appearanceENat_ne_top_of_finite_range`, `InfiniteWord.startAppearance_spec`,
  `InfiniteWord.appearance_spec`, `InfiniteWord.startAppearance_eq_iff`,
  `InfiniteWord.appearance_eq_iff`.
* `InfiniteWord.appearanceENat_eq_startAppearanceENat_add_of_pos`,
  `InfiniteWord.appearance_eq_startAppearance_add_sub_one_of_ne_top`,
  `InfiniteWord.appearance_eq_startAppearance_add_sub_one`,
  `InfiniteWord.startAppearance_eq_firstOccurrence_add_one_of_isLastFactorAt`,
  `InfiniteWord.startAppearance_mono`, `InfiniteWord.appearance_strictMono_of_pos`,
  `InfiniteWord.oneSidedComplexity_le_startAppearance_of_ne_top`,
  `InfiniteWord.oneSidedComplexity_le_startAppearance`,
  `InfiniteWord.oneSidedComplexity_add_sub_one_le_appearance_of_ne_top`,
  `InfiniteWord.oneSidedComplexity_add_sub_one_le_appearance`,
  `InfiniteWord.startAppearance_comp_of_injective`, `InfiniteWord.appearance_comp_of_injective`.

## References

* Rob Burns, *The appearance function for paper-folding words*, arXiv:2210.14719 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace InfiniteWord

section Definitions

variable {α : Type*}

/-- Extended-natural start-appearance function `S_w^∞(n) : ℕ∞` of a one-sided infinite word
`w : ℕ → α`: the infimum of all `k : ℕ` such that every length-`n` factor of `w` occurs starting
at some offset `i < k`. -/
noncomputable def startAppearanceENat (w : ℕ → α) (n : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u),
    (k : ℕ∞)

/-- Definitional unfolding of `startAppearanceENat`. -/
theorem startAppearanceENat_def (w : ℕ → α) (n : ℕ) :
    startAppearanceENat w n =
      ⨅ (k : ℕ) (_ : ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u),
        (k : ℕ∞) := rfl

/-- Natural-valued start-appearance function `S_w(n) = (startAppearanceENat w n).toNat` of a
one-sided infinite word `w : ℕ → α`. -/
noncomputable def startAppearance (w : ℕ → α) (n : ℕ) : ℕ :=
  (startAppearanceENat w n).toNat

/-- Definitional unfolding of `startAppearance`. -/
theorem startAppearance_def (w : ℕ → α) (n : ℕ) :
    startAppearance w n = (startAppearanceENat w n).toNat := rfl

/-- Extended-natural appearance function `A_w^∞(n) : ℕ∞` of a one-sided infinite word `w : ℕ → α`:
the infimum of all prefix lengths `k : ℕ` containing a copy of every length-`n` factor of `w`
(`∃ i, i + n ≤ k ∧ infSlice w i n = u`). -/
noncomputable def appearanceENat (w : ℕ → α) (n : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u),
    (k : ℕ∞)

/-- Definitional unfolding of `appearanceENat`. -/
theorem appearanceENat_def (w : ℕ → α) (n : ℕ) :
    appearanceENat w n =
      ⨅ (k : ℕ) (_ : ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u),
        (k : ℕ∞) := rfl

/-- Natural-valued appearance function `A_w(n) = (appearanceENat w n).toNat` of a one-sided
infinite word `w : ℕ → α`. -/
noncomputable def appearance (w : ℕ → α) (n : ℕ) : ℕ :=
  (appearanceENat w n).toNat

/-- Definitional unfolding of `appearance`. -/
theorem appearance_def (w : ℕ → α) (n : ℕ) :
    appearance w n = (appearanceENat w n).toNat := rfl

/-- Least `0`-based starting index at which the finite word `u` occurs as a factor of `w` (or
`0` if `u ∉ oneSidedWordFactors w`). -/
noncomputable def firstOccurrence (w : ℕ → α) (u : List α) : ℕ :=
  sInf {i : ℕ | infSlice w i u.length = u}

/-- Definitional unfolding of `firstOccurrence`. -/
theorem firstOccurrence_def (w : ℕ → α) (u : List α) :
    firstOccurrence w u = sInf {i : ℕ | infSlice w i u.length = u} := rfl

/-- Predicate expressing that `u` is a length-`n` factor of `w` whose first occurrence is at
least as late as that of every other length-`n` factor of `w`. -/
def IsLastFactorAt (w : ℕ → α) (n : ℕ) (u : List α) : Prop :=
  u ∈ oneSidedLanguageOfLength w n ∧
    ∀ v ∈ oneSidedLanguageOfLength w n, firstOccurrence w v ≤ firstOccurrence w u

/-- Definitional unfolding of `IsLastFactorAt`. -/
theorem isLastFactorAt_def (w : ℕ → α) (n : ℕ) (u : List α) :
    IsLastFactorAt w n u =
      (u ∈ oneSidedLanguageOfLength w n ∧
        ∀ v ∈ oneSidedLanguageOfLength w n, firstOccurrence w v ≤ firstOccurrence w u) := rfl

/-- Characterization of `IsLastFactorAt`. -/
@[simp, grind =]
theorem isLastFactorAt_iff {w : ℕ → α} {n : ℕ} {u : List α} :
    IsLastFactorAt w n u ↔
      u ∈ oneSidedLanguageOfLength w n ∧
        ∀ v ∈ oneSidedLanguageOfLength w n, firstOccurrence w v ≤ firstOccurrence w u := Iff.rfl

end Definitions

/-! ### 1. First Occurrences, Finiteness, and Extremal Specifications -/

section BasicAPI

variable {α : Type*}

private lemma iInf_enat_eq_natFind {P : ℕ → Prop} [DecidablePred P] (h : ∃ k : ℕ, P k) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ((Nat.find h : ℕ) : ℕ∞) :=
  le_antisymm (iInf_le_of_le (Nat.find h) (iInf_le_of_le (Nat.find_spec h) le_rfl))
    (le_iInf fun _ ↦ le_iInf fun hk ↦ Nat.cast_le.2 (Nat.find_min' h hk))

/-- Every factor `u ∈ oneSidedWordFactors w` occurs at `firstOccurrence w u`. -/
theorem infSlice_firstOccurrence {w : ℕ → α} {u : List α} (hu : u ∈ oneSidedWordFactors w) :
    infSlice w (firstOccurrence w u) u.length = u :=
  Nat.sInf_mem (s := {i : ℕ | infSlice w i u.length = u}) (mem_oneSidedWordFactors_iff.1 hu)

/-- If `u` occurs at offset `i`, then `firstOccurrence w u ≤ i`. -/
theorem firstOccurrence_le {w : ℕ → α} {u : List α} {i : ℕ} (hi : infSlice w i u.length = u) :
    firstOccurrence w u ≤ i :=
  Nat.sInf_le hi

/-- If no offset `< k` produces `u ∈ oneSidedWordFactors w`, then `k ≤ firstOccurrence w u`. -/
theorem le_firstOccurrence {w : ℕ → α} {u : List α} {k : ℕ} (hu : u ∈ oneSidedWordFactors w)
    (hk : ∀ i < k, infSlice w i u.length ≠ u) : k ≤ firstOccurrence w u := by
  by_contra! hlt
  exact hk (firstOccurrence w u) hlt (infSlice_firstOccurrence hu)

/-- Characterization of `firstOccurrence w u = k`. -/
theorem firstOccurrence_eq_iff {w : ℕ → α} {u : List α} {k : ℕ} (hu : u ∈ oneSidedWordFactors w) :
    firstOccurrence w u = k ↔
      infSlice w k u.length = u ∧ ∀ i < k, infSlice w i u.length ≠ u := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hlt⟩ ↦
    le_antisymm (firstOccurrence_le hk) (le_firstOccurrence hu hlt)⟩
  subst h
  refine ⟨infSlice_firstOccurrence hu, fun i hi heq ↦ ?_⟩
  have hle := firstOccurrence_le heq
  omega

/-- Every length-`n` factor belongs to `oneSidedWordFactors w`. -/
theorem mem_oneSidedWordFactors_of_mem_language {w : ℕ → α} {n : ℕ} {u : List α}
    (hu : u ∈ oneSidedLanguageOfLength w n) : u ∈ oneSidedWordFactors w := by
  obtain ⟨i, rfl⟩ := hu
  exact ⟨i, by simp⟩

/-- At `n = 0`, `startAppearanceENat w 0 = 1`. -/
@[simp, grind =]
theorem startAppearanceENat_zero (w : ℕ → α) : startAppearanceENat w 0 = 1 := by
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le 1 (iInf_le_of_le (fun u hu ↦ ?_) le_rfl)
    rw [oneSidedLanguageOfLength_zero, Set.mem_singleton_iff] at hu
    exact ⟨0, Nat.zero_lt_one, by simp [hu]⟩
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
    obtain ⟨i, hi, _⟩ := hk [] (by simp)
    exact Nat.one_le_cast.2 (by omega)

/-- At `n = 0`, `startAppearance w 0 = 1`. -/
@[simp, grind =]
theorem startAppearance_zero (w : ℕ → α) : startAppearance w 0 = 1 := by
  simp [startAppearance]

/-- At `n = 0`, `appearanceENat w 0 = 0`. -/
@[simp, grind =]
theorem appearanceENat_zero (w : ℕ → α) : appearanceENat w 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le 0 (iInf_le_of_le (fun u hu ↦ ?_) le_rfl)
  rw [oneSidedLanguageOfLength_zero, Set.mem_singleton_iff] at hu
  exact ⟨0, by simp, by simp [hu]⟩

/-- At `n = 0`, `appearance w 0 = 0`. -/
@[simp, grind =]
theorem appearance_zero (w : ℕ → α) : appearance w 0 = 0 := by
  simp [appearance]

/-- Finiteness characterization for `startAppearanceENat w n`. -/
theorem startAppearanceENat_ne_top_iff {w : ℕ → α} {n : ℕ} :
    startAppearanceENat w n ≠ ⊤ ↔
      ∃ k : ℕ, ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u := by
  classical
  refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hno
    apply hne
    refine le_antisymm le_top (le_iInf fun k ↦ le_iInf fun hk ↦ ?_)
    obtain ⟨u, hu, hnu⟩ := hno k
    obtain ⟨i, hi, hi_eq⟩ := hk u hu
    exact absurd hi_eq (hnu i hi)
  · rw [startAppearanceENat, iInf_enat_eq_natFind h]
    exact ENat.natCast_ne_top _

/-- Finiteness characterization for `appearanceENat w n`. -/
theorem appearanceENat_ne_top_iff {w : ℕ → α} {n : ℕ} :
    appearanceENat w n ≠ ⊤ ↔
      ∃ k : ℕ, ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u := by
  classical
  refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hno
    apply hne
    refine le_antisymm le_top (le_iInf fun k ↦ le_iInf fun hk ↦ ?_)
    obtain ⟨u, hu, hnu⟩ := hno k
    obtain ⟨i, hi, hi_eq⟩ := hk u hu
    exact absurd hi_eq (hnu i hi)
  · rw [appearanceENat, iInf_enat_eq_natFind h]
    exact ENat.natCast_ne_top _

/-- If `w : ℕ → α` has finite range, then `oneSidedLanguageOfLength w n` is finite for every
`n : ℕ`. -/
theorem oneSidedLanguageOfLength_finite_of_finite_range {w : ℕ → α} (hw : (Set.range w).Finite)
    (n : ℕ) : (oneSidedLanguageOfLength w n).Finite := by
  have : Finite (Set.range w) := hw.to_subtype
  have hsub : oneSidedLanguageOfLength w n ⊆
      Set.range (fun g : Fin n → Set.range w ↦ List.ofFn fun j ↦ (g j).val) := by
    rintro u ⟨i, rfl⟩
    refine ⟨fun j : Fin n ↦ ⟨w (i + j), Set.mem_range_self _⟩, rfl⟩
  exact (Set.finite_range (fun g : Fin n → Set.range w ↦ List.ofFn fun j ↦ (g j).val)).subset hsub

/-- If `w` has finite range, then `startAppearanceENat w n ≠ ⊤` for every `n : ℕ`. -/
theorem startAppearanceENat_ne_top_of_finite_range {w : ℕ → α} (hw : (Set.range w).Finite)
    (n : ℕ) : startAppearanceENat w n ≠ ⊤ := by
  classical
  rw [startAppearanceENat_ne_top_iff]
  have hfin := oneSidedLanguageOfLength_finite_of_finite_range hw n
  refine ⟨hfin.toFinset.sup (fun u ↦ firstOccurrence w u) + 1, fun u hu ↦ ?_⟩
  have hle : firstOccurrence w u ≤ hfin.toFinset.sup (fun u ↦ firstOccurrence w u) :=
    Finset.le_sup (f := fun u ↦ firstOccurrence w u) (hfin.mem_toFinset.2 hu)
  have hlen : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
  refine ⟨firstOccurrence w u, by omega, ?_⟩
  simpa only [hlen] using infSlice_firstOccurrence (mem_oneSidedWordFactors_of_mem_language hu)

/-- If `[Finite α]`, then `startAppearanceENat w n ≠ ⊤` for every `n : ℕ`. -/
theorem startAppearanceENat_ne_top_of_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    startAppearanceENat w n ≠ ⊤ :=
  startAppearanceENat_ne_top_of_finite_range (Set.toFinite _) n

/-- Whenever `startAppearanceENat w n ≠ ⊤`, every length-`n` factor starts at some index
`< startAppearance w n`. -/
theorem startAppearance_spec_of_ne_top {w : ℕ → α} {n : ℕ} (hne : startAppearanceENat w n ≠ ⊤) :
    ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < startAppearance w n ∧ infSlice w i n = u := by
  classical
  have hex := startAppearanceENat_ne_top_iff.1 hne
  have heq : startAppearance w n = Nat.find hex := by
    rw [startAppearance, startAppearanceENat, iInf_enat_eq_natFind hex, ENat.toNat_natCast]
  rw [heq]
  exact Nat.find_spec hex

/-- Over a finite-range word, every length-`n` factor starts at some index
`< startAppearance w n`. -/
theorem startAppearance_spec {w : ℕ → α} (hw : (Set.range w).Finite) (n : ℕ) :
    ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < startAppearance w n ∧ infSlice w i n = u :=
  startAppearance_spec_of_ne_top (startAppearanceENat_ne_top_of_finite_range hw n)

/-- Upper bound on `startAppearance w n` from any prefix index `k` capturing all length-`n`
factors. -/
theorem startAppearance_le {w : ℕ → α} {n k : ℕ}
    (hk : ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u) :
    startAppearance w n ≤ k := by
  classical
  have hex : ∃ k' : ℕ, ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k' ∧ infSlice w i n = u :=
    ⟨k, hk⟩
  rw [startAppearance, startAppearanceENat, iInf_enat_eq_natFind hex, ENat.toNat_natCast]
  exact Nat.find_min' hex hk

/-- Lower bound on `startAppearance w n` whenever `startAppearanceENat w n ≠ ⊤`. -/
theorem le_startAppearance_of_ne_top {w : ℕ → α} {n k : ℕ} (hne : startAppearanceENat w n ≠ ⊤)
    (hk : ∀ r : ℕ, (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < r ∧ infSlice w i n = u) →
      k ≤ r) :
    k ≤ startAppearance w n :=
  hk (startAppearance w n) (startAppearance_spec_of_ne_top hne)

/-- Strict lower bound on `startAppearance w n` from a length-`n` factor missing below `k`. -/
theorem lt_startAppearance_of_exists_missing {w : ℕ → α} {n k : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤)
    (hmiss : ∃ u ∈ oneSidedLanguageOfLength w n, ∀ i < k, infSlice w i n ≠ u) :
    k < startAppearance w n := by
  by_contra! hle
  obtain ⟨u, hu, hno⟩ := hmiss
  obtain ⟨i, hi, hi_eq⟩ := startAppearance_spec_of_ne_top hne u hu
  exact hno i (hi.trans_le hle) hi_eq

/-- Characterization of `startAppearance w n = k` when `startAppearanceENat w n ≠ ⊤`. -/
theorem startAppearance_eq_iff_of_ne_top {w : ℕ → α} {n k : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    startAppearance w n = k ↔
      (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u) ∧
        (k = 0 ∨ ∃ u ∈ oneSidedLanguageOfLength w n, ∀ i < k - 1, infSlice w i n ≠ u) := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, hge⟩ ↦ ?_⟩
  · subst h
    refine ⟨startAppearance_spec_of_ne_top hne, ?_⟩
    rcases Nat.eq_zero_or_pos (startAppearance w n) with h0 | hpos
    · exact Or.inl h0
    · right
      by_contra! hall
      have hle : startAppearance w n ≤ startAppearance w n - 1 := startAppearance_le hall
      omega
  · refine le_antisymm (startAppearance_le hle) ?_
    rcases hge with rfl | hmiss
    · exact Nat.zero_le _
    · have hlt := lt_startAppearance_of_exists_missing hne hmiss
      omega

/-- Characterization of `startAppearance w n = k` for finite-range words. -/
theorem startAppearance_eq_iff {w : ℕ → α} (hw : (Set.range w).Finite) {n k : ℕ} :
    startAppearance w n = k ↔
      (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u) ∧
        (k = 0 ∨ ∃ u ∈ oneSidedLanguageOfLength w n, ∀ i < k - 1, infSlice w i n ≠ u) :=
  startAppearance_eq_iff_of_ne_top (startAppearanceENat_ne_top_of_finite_range hw n)

/-- Whenever `startAppearanceENat w n ≠ ⊤`, `1 ≤ startAppearance w n`. -/
theorem startAppearance_pos_of_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) : 1 ≤ startAppearance w n := by
  obtain ⟨i, hi, _⟩ := startAppearance_spec_of_ne_top hne (infSlice w 0 n) ⟨0, rfl⟩
  omega

/-- Over a finite-range word, `1 ≤ startAppearance w n` for every `n : ℕ`. -/
theorem startAppearance_pos {w : ℕ → α} (hw : (Set.range w).Finite) (n : ℕ) :
    1 ≤ startAppearance w n :=
  startAppearance_pos_of_ne_top (startAppearanceENat_ne_top_of_finite_range hw n)

/-- Whenever `appearanceENat w n ≠ ⊤`, every length-`n` factor is contained in the prefix of
length `appearance w n`. -/
theorem appearance_spec_of_ne_top {w : ℕ → α} {n : ℕ} (hne : appearanceENat w n ≠ ⊤) :
    ∀ u ∈ oneSidedLanguageOfLength w n,
      ∃ i : ℕ, i + n ≤ appearance w n ∧ infSlice w i n = u := by
  classical
  have hex := appearanceENat_ne_top_iff.1 hne
  have heq : appearance w n = Nat.find hex := by
    rw [appearance, appearanceENat, iInf_enat_eq_natFind hex, ENat.toNat_natCast]
  rw [heq]
  exact Nat.find_spec hex

/-- Upper bound on `appearance w n` from any prefix length `k` containing all length-`n`
factors. -/
theorem appearance_le {w : ℕ → α} {n k : ℕ}
    (hk : ∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u) :
    appearance w n ≤ k := by
  classical
  have hex : ∃ k' : ℕ, ∀ u ∈ oneSidedLanguageOfLength w n,
      ∃ i : ℕ, i + n ≤ k' ∧ infSlice w i n = u := ⟨k, hk⟩
  rw [appearance, appearanceENat, iInf_enat_eq_natFind hex, ENat.toNat_natCast]
  exact Nat.find_min' hex hk

/-- Strict lower bound on `appearance w n` from a length-`n` factor not contained in the
length-`k` prefix. -/
theorem lt_appearance_of_exists_missing {w : ℕ → α} {n k : ℕ} (hne : appearanceENat w n ≠ ⊤)
    (hmiss : ∃ u ∈ oneSidedLanguageOfLength w n, ∀ i : ℕ, i + n ≤ k → infSlice w i n ≠ u) :
    k < appearance w n := by
  by_contra! hle
  obtain ⟨u, hu, hno⟩ := hmiss
  obtain ⟨i, hi, hi_eq⟩ := appearance_spec_of_ne_top hne u hu
  exact hno i (hi.trans hle) hi_eq

end BasicAPI

/-! ### 2. Connection Identity, Last Factors, Monotonicity, Complexity, and Relabelling -/

section MainResults

variable {α : Type*}

/-- **Connection formula in `ℕ∞`**: for `1 ≤ n`, `appearanceENat w n = startAppearanceENat w n +
(n - 1 : ℕ)`. -/
theorem appearanceENat_eq_startAppearanceENat_add_of_pos {w : ℕ → α} {n : ℕ} (hn : 1 ≤ n) :
    appearanceENat w n = startAppearanceENat w n + ((n - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [startAppearanceENat, ENat.iInf_add]
    refine le_iInf fun k ↦ ?_
    rw [ENat.iInf_add]
    refine le_iInf fun hk ↦ ?_
    refine iInf_le_of_le (k + (n - 1)) (iInf_le_of_le (fun u hu ↦ ?_) ?_)
    · obtain ⟨i, hi, hi_eq⟩ := hk u hu
      exact ⟨i, by omega, hi_eq⟩
    · norm_cast
  · refine le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    obtain ⟨i₀, hi₀, _⟩ := hm (infSlice w 0 n) ⟨0, rfl⟩
    have hmn : n - 1 ≤ m := by omega
    have hm_eq : ((m : ℕ) : ℕ∞) = ((m - (n - 1) : ℕ) : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) := by
      norm_cast
      omega
    rw [hm_eq]
    have hstep : startAppearanceENat w n ≤ ((m - (n - 1) : ℕ) : ℕ∞) := by
      refine iInf_le_of_le (m - (n - 1)) (iInf_le_of_le (fun u hu ↦ ?_) le_rfl)
      obtain ⟨i, hi, hi_eq⟩ := hm u hu
      exact ⟨i, by omega, hi_eq⟩
    gcongr

/-- Whenever `startAppearanceENat w n ≠ ⊤`, `appearanceENat w n ≠ ⊤` as well (for all `n : ℕ`). -/
theorem appearanceENat_ne_top_of_startAppearanceENat_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) : appearanceENat w n ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [appearanceENat_eq_startAppearanceENat_add_of_pos hn]
    simp [hne]

/-- If `w` has finite range, then `appearanceENat w n ≠ ⊤` for every `n : ℕ`. -/
theorem appearanceENat_ne_top_of_finite_range {w : ℕ → α} (hw : (Set.range w).Finite)
    (n : ℕ) : appearanceENat w n ≠ ⊤ :=
  appearanceENat_ne_top_of_startAppearanceENat_ne_top
    (startAppearanceENat_ne_top_of_finite_range hw n)

/-- If `[Finite α]`, then `appearanceENat w n ≠ ⊤` for every `n : ℕ`. -/
theorem appearanceENat_ne_top_of_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    appearanceENat w n ≠ ⊤ :=
  appearanceENat_ne_top_of_finite_range (Set.toFinite _) n

/-- Over a finite-range word, every length-`n` factor is contained in the prefix of length
`appearance w n`. -/
theorem appearance_spec {w : ℕ → α} (hw : (Set.range w).Finite) (n : ℕ) :
    ∀ u ∈ oneSidedLanguageOfLength w n,
      ∃ i : ℕ, i + n ≤ appearance w n ∧ infSlice w i n = u :=
  appearance_spec_of_ne_top (appearanceENat_ne_top_of_finite_range hw n)

/-- **Connection formula in `ℕ`**: whenever `startAppearanceENat w n ≠ ⊤` (for all `n : ℕ`,
including `n = 0`), `appearance w n = startAppearance w n + n - 1`. -/
theorem appearance_eq_startAppearance_add_sub_one_of_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    appearance w n = startAppearance w n + n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : 1 ≤ startAppearance w n := startAppearance_pos_of_ne_top hne
    rw [appearance, startAppearance, appearanceENat_eq_startAppearanceENat_add_of_pos hn,
      ENat.toNat_add hne (ENat.natCast_ne_top _), ENat.toNat_natCast]
    omega

/-- **Connection formula for finite-range words**: `A_w(n) = S_w(n) + n - 1` for all `n : ℕ`. -/
theorem appearance_eq_startAppearance_add_sub_one {w : ℕ → α} (hw : (Set.range w).Finite)
    (n : ℕ) : appearance w n = startAppearance w n + n - 1 :=
  appearance_eq_startAppearance_add_sub_one_of_ne_top
    (startAppearanceENat_ne_top_of_finite_range hw n)

/-- Characterization of `appearance w n = k` when `startAppearanceENat w n ≠ ⊤`. -/
theorem appearance_eq_iff_of_ne_top {w : ℕ → α} {n k : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    appearance w n = k ↔
      (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u) ∧
        (k = 0 ∨ ∃ u ∈ oneSidedLanguageOfLength w n, ∀ i : ℕ, i + n ≤ k - 1 → infSlice w i n ≠ u) :=
  by
  have hneA := appearanceENat_ne_top_of_startAppearanceENat_ne_top hne
  refine ⟨fun h ↦ ?_, fun ⟨hle, hge⟩ ↦ ?_⟩
  · subst h
    refine ⟨appearance_spec_of_ne_top hneA, ?_⟩
    rcases Nat.eq_zero_or_pos (appearance w n) with h0 | hpos
    · exact Or.inl h0
    · right
      by_contra! hall
      have hle : appearance w n ≤ appearance w n - 1 := appearance_le hall
      omega
  · refine le_antisymm (appearance_le hle) ?_
    rcases hge with rfl | hmiss
    · exact Nat.zero_le _
    · have hlt := lt_appearance_of_exists_missing hneA hmiss
      omega

/-- Characterization of `appearance w n = k` for finite-range words. -/
theorem appearance_eq_iff {w : ℕ → α} (hw : (Set.range w).Finite) {n k : ℕ} :
    appearance w n = k ↔
      (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u) ∧
        (k = 0 ∨ ∃ u ∈ oneSidedLanguageOfLength w n,
          ∀ i : ℕ, i + n ≤ k - 1 → infSlice w i n ≠ u) :=
  appearance_eq_iff_of_ne_top (startAppearanceENat_ne_top_of_finite_range hw n)

/-- Every length-`n` factor `u` has `firstOccurrence w u < startAppearance w n` whenever
`startAppearanceENat w n ≠ ⊤`. -/
theorem firstOccurrence_lt_startAppearance_of_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) {u : List α} (hu : u ∈ oneSidedLanguageOfLength w n) :
    firstOccurrence w u < startAppearance w n := by
  obtain ⟨i, hi, hi_eq⟩ := startAppearance_spec_of_ne_top hne u hu
  have hlen : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
  exact (firstOccurrence_le (by simpa only [hlen] using hi_eq)).trans_lt hi

/-- Whenever `startAppearanceENat w n ≠ ⊤`, there exists a length-`n` factor whose first
occurrence is `startAppearance w n - 1`. -/
theorem exists_firstOccurrence_eq_startAppearance_sub_one {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    ∃ u ∈ oneSidedLanguageOfLength w n, firstOccurrence w u + 1 = startAppearance w n := by
  have hpos : 1 ≤ startAppearance w n := startAppearance_pos_of_ne_top hne
  have hmiss : ∃ u ∈ oneSidedLanguageOfLength w n,
      ∀ i < startAppearance w n - 1, infSlice w i n ≠ u := by
    by_contra! hall
    have hle := startAppearance_le hall
    omega
  obtain ⟨u, hu, hno⟩ := hmiss
  have hlen : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
  have hlt := firstOccurrence_lt_startAppearance_of_ne_top hne hu
  have hge := le_firstOccurrence (mem_oneSidedWordFactors_of_mem_language hu)
    (fun i hi ↦ by simpa only [hlen] using hno i hi)
  exact ⟨u, hu, by omega⟩

/-- If `IsLastFactorAt w n u`, then `startAppearance w n = firstOccurrence w u + 1`. -/
theorem startAppearance_eq_firstOccurrence_add_one_of_isLastFactorAt {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) {u : List α} (hlast : IsLastFactorAt w n u) :
    startAppearance w n = firstOccurrence w u + 1 := by
  obtain ⟨hu, hmax⟩ := hlast
  have hlt := firstOccurrence_lt_startAppearance_of_ne_top hne hu
  obtain ⟨v, hv, hv_eq⟩ := exists_firstOccurrence_eq_startAppearance_sub_one hne
  have hle := hmax v hv
  omega

/-- A length-`n` factor `u` is a last factor iff `firstOccurrence w u + 1 = startAppearance w n`
(when `startAppearanceENat w n ≠ ⊤`). -/
theorem isLastFactorAt_iff_firstOccurrence_eq_startAppearance_sub_one {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) {u : List α} (hu : u ∈ oneSidedLanguageOfLength w n) :
    IsLastFactorAt w n u ↔ firstOccurrence w u + 1 = startAppearance w n := by
  refine ⟨fun hlast ↦ (startAppearance_eq_firstOccurrence_add_one_of_isLastFactorAt hne hlast).symm,
    fun heq ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  have hlt := firstOccurrence_lt_startAppearance_of_ne_top hne hv
  omega

/-- Monotonicity of `startAppearance w`: if `m ≤ n` and `startAppearanceENat w n ≠ ⊤`, then
`startAppearance w m ≤ startAppearance w n`. -/
theorem startAppearance_mono_of_ne_top {w : ℕ → α} {m n : ℕ} (hmn : m ≤ n)
    (hne : startAppearanceENat w n ≠ ⊤) : startAppearance w m ≤ startAppearance w n := by
  refine startAppearance_le fun u ⟨i, hi⟩ ↦ ?_
  obtain ⟨j, hj, hj_eq⟩ := startAppearance_spec_of_ne_top hne (infSlice w i n) ⟨i, rfl⟩
  refine ⟨j, hj, ?_⟩
  have htake := congrArg (List.take m) hj_eq
  rw [infSlice_take, infSlice_take, Nat.min_eq_left hmn, hi] at htake
  exact htake

/-- Monotonicity of `startAppearance w` for finite-range words. -/
theorem startAppearance_mono {w : ℕ → α} (hw : (Set.range w).Finite) :
    Monotone (startAppearance w) := fun _ _ hmn ↦
  startAppearance_mono_of_ne_top hmn (startAppearanceENat_ne_top_of_finite_range hw _)

/-- Strict monotonicity of `appearance w` on `1 ≤ m < n` whenever `startAppearanceENat w n ≠ ⊤`. -/
theorem appearance_strictMono_of_pos {w : ℕ → α} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hne : startAppearanceENat w n ≠ ⊤) : appearance w m < appearance w n := by
  have hne_m : startAppearanceENat w m ≠ ⊤ := by
    rw [startAppearanceENat_ne_top_iff]
    refine ⟨startAppearance w n, fun u ⟨i, hi⟩ ↦ ?_⟩
    obtain ⟨j, hj, hj_eq⟩ := startAppearance_spec_of_ne_top hne (infSlice w i n) ⟨i, rfl⟩
    have htake := congrArg (List.take m) hj_eq
    rw [infSlice_take, infSlice_take, Nat.min_eq_left hmn.le, hi] at htake
    exact ⟨j, hj, htake⟩
  rw [appearance_eq_startAppearance_add_sub_one_of_ne_top hne_m,
    appearance_eq_startAppearance_add_sub_one_of_ne_top hne]
  have hle := startAppearance_mono_of_ne_top hmn.le hne
  have hm_pos := startAppearance_pos_of_ne_top hne_m
  have hn_pos := startAppearance_pos_of_ne_top hne
  omega

/-- Whenever `startAppearanceENat w n ≠ ⊤`, `oneSidedLanguageOfLength w n` is finite. -/
theorem oneSidedLanguageOfLength_finite_of_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    (oneSidedLanguageOfLength w n).Finite := by
  have hsub : oneSidedLanguageOfLength w n ⊆
      (fun i : ℕ ↦ infSlice w i n) '' (Finset.range (startAppearance w n) : Set ℕ) := by
    intro u hu
    obtain ⟨i, hi, hi_eq⟩ := startAppearance_spec_of_ne_top hne u hu
    exact ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), hi_eq⟩
  exact ((Finset.finite_toSet _).image _).subset hsub

/-- Subword complexity lower bound: `oneSidedComplexity w n ≤ startAppearance w n` whenever
`startAppearanceENat w n ≠ ⊤`. -/
theorem oneSidedComplexity_le_startAppearance_of_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    oneSidedComplexity w n ≤ startAppearance w n := by
  have hfin := oneSidedLanguageOfLength_finite_of_ne_top hne
  rw [oneSidedComplexity_def, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hcard : hfin.toFinset.card ≤ (Finset.range (startAppearance w n)).card := by
    refine Finset.card_le_card_of_injOn (firstOccurrence w) (fun u hu ↦ ?_) (fun u hu v hv heq ↦ ?_)
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hu
      exact Finset.mem_coe.2
        (Finset.mem_range.2 (firstOccurrence_lt_startAppearance_of_ne_top hne hu))
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hu hv
      have hlu := length_eq_of_mem_oneSidedLanguageOfLength hu
      have hlv := length_eq_of_mem_oneSidedLanguageOfLength hv
      have h1 := infSlice_firstOccurrence (mem_oneSidedWordFactors_of_mem_language hu)
      have h2 := infSlice_firstOccurrence (mem_oneSidedWordFactors_of_mem_language hv)
      rw [hlu] at h1
      rw [hlv, ← heq] at h2
      exact h1.symm.trans h2
  simpa only [Finset.card_range] using hcard

/-- Subword complexity lower bound for finite-range words: `oneSidedComplexity w n ≤
startAppearance w n`. -/
theorem oneSidedComplexity_le_startAppearance {w : ℕ → α} (hw : (Set.range w).Finite) (n : ℕ) :
    oneSidedComplexity w n ≤ startAppearance w n :=
  oneSidedComplexity_le_startAppearance_of_ne_top (startAppearanceENat_ne_top_of_finite_range hw n)

/-- Subword complexity bound for `appearance`: whenever `startAppearanceENat w n ≠ ⊤` (for all
`n : ℕ`, including `n = 0`), `oneSidedComplexity w n + n - 1 ≤ appearance w n`. -/
theorem oneSidedComplexity_add_sub_one_le_appearance_of_ne_top {w : ℕ → α} {n : ℕ}
    (hne : startAppearanceENat w n ≠ ⊤) :
    oneSidedComplexity w n + n - 1 ≤ appearance w n := by
  rw [appearance_eq_startAppearance_add_sub_one_of_ne_top hne]
  exact Nat.sub_le_sub_right
    (Nat.add_le_add_right (oneSidedComplexity_le_startAppearance_of_ne_top hne) n) 1

/-- Subword complexity bound for `appearance` on finite-range words: `oneSidedComplexity w n +
n - 1 ≤ appearance w n`. -/
theorem oneSidedComplexity_add_sub_one_le_appearance {w : ℕ → α} (hw : (Set.range w).Finite)
    (n : ℕ) : oneSidedComplexity w n + n - 1 ≤ appearance w n :=
  oneSidedComplexity_add_sub_one_le_appearance_of_ne_top
    (startAppearanceENat_ne_top_of_finite_range hw n)

private lemma infSlice_comp_eq_map {β : Type*} (g : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (g ∘ w) i n = (infSlice w i n).map g := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [getElem_infSlice, Function.comp_apply, List.getElem_map]

/-- Injective relabelling preserves `startAppearanceENat`. -/
theorem startAppearanceENat_comp_of_injective {β : Type*} {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (n : ℕ) : startAppearanceENat (g ∘ w) n = startAppearanceENat w n := by
  have hiff : ∀ k : ℕ,
      (∀ u ∈ oneSidedLanguageOfLength (g ∘ w) n, ∃ i : ℕ, i < k ∧ infSlice (g ∘ w) i n = u) ↔
      (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i < k ∧ infSlice w i n = u) := by
    intro k
    refine ⟨fun h u ⟨j, hj⟩ ↦ ?_, fun h u ⟨j, hj⟩ ↦ ?_⟩
    · obtain ⟨i, hi, hi_eq⟩ := h (infSlice (g ∘ w) j n) ⟨j, rfl⟩
      rw [infSlice_comp_eq_map, infSlice_comp_eq_map] at hi_eq
      exact ⟨i, hi, List.map_injective_iff.2 hg hi_eq |>.trans hj⟩
    · obtain ⟨i, hi, hi_eq⟩ := h (infSlice w j n) ⟨j, rfl⟩
      refine ⟨i, hi, ?_⟩
      rw [infSlice_comp_eq_map, hi_eq, ← hj, infSlice_comp_eq_map]
  simp only [startAppearanceENat_def, hiff]

/-- Injective relabelling preserves `startAppearance`. -/
theorem startAppearance_comp_of_injective {β : Type*} {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (n : ℕ) : startAppearance (g ∘ w) n = startAppearance w n := by
  rw [startAppearance, startAppearance, startAppearanceENat_comp_of_injective hg]

/-- Injective relabelling preserves `appearanceENat`. -/
theorem appearanceENat_comp_of_injective {β : Type*} {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (n : ℕ) : appearanceENat (g ∘ w) n = appearanceENat w n := by
  have hiff : ∀ k : ℕ,
      (∀ u ∈ oneSidedLanguageOfLength (g ∘ w) n,
        ∃ i : ℕ, i + n ≤ k ∧ infSlice (g ∘ w) i n = u) ↔
      (∀ u ∈ oneSidedLanguageOfLength w n, ∃ i : ℕ, i + n ≤ k ∧ infSlice w i n = u) := by
    intro k
    refine ⟨fun h u ⟨j, hj⟩ ↦ ?_, fun h u ⟨j, hj⟩ ↦ ?_⟩
    · obtain ⟨i, hi, hi_eq⟩ := h (infSlice (g ∘ w) j n) ⟨j, rfl⟩
      rw [infSlice_comp_eq_map, infSlice_comp_eq_map] at hi_eq
      exact ⟨i, hi, List.map_injective_iff.2 hg hi_eq |>.trans hj⟩
    · obtain ⟨i, hi, hi_eq⟩ := h (infSlice w j n) ⟨j, rfl⟩
      refine ⟨i, hi, ?_⟩
      rw [infSlice_comp_eq_map, hi_eq, ← hj, infSlice_comp_eq_map]
  simp only [appearanceENat_def, hiff]

/-- Injective relabelling preserves `appearance`. -/
theorem appearance_comp_of_injective {β : Type*} {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (n : ℕ) : appearance (g ∘ w) n = appearance w n := by
  rw [appearance, appearance, appearanceENat_comp_of_injective hg]

end MainResults

/-! ### 3. Concrete Witnesses -/

section Witnesses

private def altBoolWord (i : ℕ) : Bool := decide (i % 2 = 0)

private def modThreeBoolWord (i : ℕ) : Bool := decide (i % 3 = 0)

private lemma infSlice_altBoolWord_mod (i n : ℕ) :
    infSlice altBoolWord i n = infSlice altBoolWord (i % 2) n :=
  List.ext_getElem (by simp) fun j _ _ ↦ by
    simp only [getElem_infSlice, altBoolWord, decide_eq_decide]
    omega

private lemma infSlice_modThreeBoolWord_mod (i n : ℕ) :
    infSlice modThreeBoolWord i n = infSlice modThreeBoolWord (i % 3) n :=
  List.ext_getElem (by simp) fun j _ _ ↦ by
    simp only [getElem_infSlice, modThreeBoolWord, decide_eq_decide]
    omega

/-- The constant Boolean word `fun _ ↦ false` has `startAppearance (fun _ ↦ false) n = 1` for
all `n : ℕ`. -/
theorem startAppearance_const_false (n : ℕ) : startAppearance (fun _ : ℕ ↦ false) n = 1 := by
  refine le_antisymm (startAppearance_le fun u ⟨i, hi⟩ ↦ ?_)
    (startAppearance_pos (Set.toFinite _) n)
  refine ⟨0, Nat.zero_lt_one, ?_⟩
  rw [← hi]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- The constant Boolean word `fun _ ↦ false` has `appearance (fun _ ↦ false) n = n` for all
`n : ℕ`. -/
theorem appearance_const_false (n : ℕ) : appearance (fun _ : ℕ ↦ false) n = n := by
  rw [appearance_eq_startAppearance_add_sub_one (Set.toFinite _),
    startAppearance_const_false]
  omega

/-- The alternating Boolean word `i ↦ decide (i % 2 = 0)` has `startAppearance _ n = 2` for every
`n ≥ 1`. -/
theorem startAppearance_alternating {n : ℕ} (hn : 1 ≤ n) :
    startAppearance (fun i : ℕ ↦ decide (i % 2 = 0)) n = 2 := by
  change startAppearance altBoolWord n = 2
  rw [startAppearance_eq_iff (Set.toFinite _)]
  refine ⟨fun u ⟨i, hi⟩ ↦ ⟨i % 2, Nat.mod_lt i (by decide), ?_⟩, Or.inr ⟨infSlice altBoolWord 1 n,
    ⟨1, rfl⟩, fun i hi heq ↦ ?_⟩⟩
  · rw [← hi, ← infSlice_altBoolWord_mod]
  · obtain rfl : i = 0 := by omega
    have h0 := congrArg (·[0]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      getElem_infSlice, getElem_infSlice] at h0
    simp [altBoolWord] at h0

/-- The alternating Boolean word `i ↦ decide (i % 2 = 0)` has `appearance _ n = n + 1` for every
`n ≥ 1`. -/
theorem appearance_alternating {n : ℕ} (hn : 1 ≤ n) :
    appearance (fun i : ℕ ↦ decide (i % 2 = 0)) n = n + 1 := by
  rw [appearance_eq_startAppearance_add_sub_one (Set.toFinite _),
    startAppearance_alternating hn]
  omega

/-- The period-`3` indicator word `i ↦ decide (i % 3 = 0)` has `startAppearance _ 1 = 2`. -/
theorem startAppearance_periodThree_one :
    startAppearance (fun i : ℕ ↦ decide (i % 3 = 0)) 1 = 2 := by
  change startAppearance modThreeBoolWord 1 = 2
  rw [startAppearance_eq_iff (Set.toFinite _)]
  refine ⟨fun u ⟨i, hi⟩ ↦ ?_, Or.inr ⟨[false], ⟨1, rfl⟩, fun i hi heq ↦ ?_⟩⟩
  · have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hm with h | h | h
    · exact ⟨0, by decide, by rw [← hi, infSlice_modThreeBoolWord_mod i 1, h]⟩
    · exact ⟨1, by decide, by rw [← hi, infSlice_modThreeBoolWord_mod i 1, h]⟩
    · refine ⟨1, by decide, ?_⟩
      rw [← hi, infSlice_modThreeBoolWord_mod i 1, h]
      decide
  · obtain rfl : i = 0 := by omega
    simp [infSlice_one, modThreeBoolWord] at heq

/-- The period-`3` indicator word `i ↦ decide (i % 3 = 0)` has `startAppearance _ 2 = 3`. -/
theorem startAppearance_periodThree_two :
    startAppearance (fun i : ℕ ↦ decide (i % 3 = 0)) 2 = 3 := by
  change startAppearance modThreeBoolWord 2 = 3
  rw [startAppearance_eq_iff (Set.toFinite _)]
  refine ⟨fun u ⟨i, hi⟩ ↦ ⟨i % 3, Nat.mod_lt i (by decide), by
      rw [← hi, ← infSlice_modThreeBoolWord_mod]⟩,
    Or.inr ⟨infSlice modThreeBoolWord 2 2, ⟨2, rfl⟩, fun i hi heq ↦ ?_⟩⟩
  have h01 : i = 0 ∨ i = 1 := by omega
  rcases h01 with rfl | rfl <;> exact absurd heq (by decide)

/-- The period-`3` indicator word has `appearance _ 1 = 2` and `appearance _ 2 = 4`. -/
theorem appearance_periodThree_one_and_two :
    appearance (fun i : ℕ ↦ decide (i % 3 = 0)) 1 = 2 ∧
      appearance (fun i : ℕ ↦ decide (i % 3 = 0)) 2 = 4 := by
  rw [appearance_eq_startAppearance_add_sub_one (Set.toFinite _),
    appearance_eq_startAppearance_add_sub_one (Set.toFinite _),
    startAppearance_periodThree_one, startAppearance_periodThree_two]
  norm_num

end Witnesses

end InfiniteWord
