module

public import PaperLib.GroupTheory.Perm.LehmerCode
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Product
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Lehmer Code Bijection, Code Spectra, Short Permutations, and Type-A Dynkin Components

This module extends `PaperLib.GroupTheory.Perm.LehmerCode` on finite symmetric groups
`Equiv.Perm (Fin n)` with the type-`A_{n-1}` Coxeter system `TauCeti.permCoxeterSystem n`:

1. **Lehmer code bijection**: `Equiv.Perm.lehmerCodeEquiv` identifies `Equiv.Perm (Fin n)` with
   `{ c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val }`, relates the code sum to Coxeter length,
   and gives the explicit Lehmer code update under right multiplication by a non-descent `s k`.
2. **Lehmer code spectrum**: `Equiv.Perm.codeSpectrum` records each `i : Fin (n - 1)` with
   multiplicity `σ.lehmerCode i`, yielding `Equiv.Perm.codeSpectrumEquiv` onto sorted lists in
   `Fin (n - 1)` with multiplicity `< n - i` and length equal to Coxeter length.
3. **Permutations of Coxeter length at most 3**: complete classification of lengths `0, 1, 2, 3`
   into 1, 1, 2, and 4 reduced-word families via code spectra, with exact
   `CoxeterSystem.IsMinimalCosetRep` characterizations.
4. **Type-`A_{n-1}` Dynkin subdiagram components**: `TauCeti.typeADynkinComponents Θ` counts
   connected components of the induced path graph `TauCeti.typeADynkinGraph (n - 1)` on `Θ`,
   yielding for `3 ≤ n` the exact count
   `((typeALengthTwoCycleIndex n).filter ...).card =
   (n - Θ.card - 1).choose 2 + typeADynkinComponents Θ - 1`.

## Main declarations

- `Equiv.Perm.lehmerCode_injective`, `Equiv.Perm.lehmerCodeEquiv`,
  `Equiv.Perm.lehmerCodeEquiv_apply`, `Equiv.Perm.sum_lehmerCode_eq_permCoxeterSystem_length`,
  `Equiv.Perm.lehmerCode_mul_simple_of_lt`: Lehmer code bijection and update law.
- `Equiv.Perm.codeSpectrum`, `Equiv.Perm.codeSpectrum_def`, `Equiv.Perm.codeSpectrum_sorted`,
  `Equiv.Perm.count_codeSpectrum`, `Equiv.Perm.count_codeSpectrum_lt`,
  `Equiv.Perm.length_codeSpectrum`, `Equiv.Perm.codeSpectrum_one`,
  `Equiv.Perm.codeSpectrum_injective`, `Equiv.Perm.codeSpectrumEquiv`,
  `Equiv.Perm.codeSpectrumEquiv_apply`: code spectrum API and bijection.
- `Equiv.Perm.codeSpectrum_eq_nil_iff`, `Equiv.Perm.codeSpectrum_simple`,
  `Equiv.Perm.permCoxeterSystem_length_eq_one_iff`, `Equiv.Perm.isMinimalCosetRep_simple_iff`,
  `Equiv.Perm.codeSpectrum_simple_mul_simple_of_lt`,
  `Equiv.Perm.codeSpectrum_simple_succ_mul_simple`,
  `Equiv.Perm.permCoxeterSystem_length_eq_two_iff`,
  `Equiv.Perm.isMinimalCosetRep_simple_mul_simple_of_add_one_lt`,
  `Equiv.Perm.isMinimalCosetRep_simple_mul_simple_succ`,
  `Equiv.Perm.isMinimalCosetRep_simple_succ_mul_simple`,
  `Equiv.Perm.codeSpectrum_simple_mul_simple_mul_simple_of_lt`,
  `Equiv.Perm.codeSpectrum_simple_succ_mul_simple_mul_simple`,
  `Equiv.Perm.codeSpectrum_simple_mul_simple_succ_mul_simple`,
  `Equiv.Perm.codeSpectrum_simple_add_two_mul_simple_succ_mul_simple`,
  `Equiv.Perm.permCoxeterSystem_length_eq_three_iff`,
  `Equiv.Perm.isMinimalCosetRep_simple_mul_simple_pred_mul_simple`,
  `Equiv.Perm.isMinimalCosetRep_simple_mul_simple_add_two_mul_simple_succ`: length `≤ 3`
  classification and minimal-coset-representative characterizations.
- `TauCeti.typeADynkinGraph`, `TauCeti.typeADynkinComponents`,
  `TauCeti.typeADynkinComponents_eq_card_leftEndpoints`,
  `TauCeti.typeADynkinComponents_eq_card_rightEndpoints`, `TauCeti.typeADynkinComponents_empty`,
  `TauCeti.typeADynkinComponents_univ`, `TauCeti.typeADynkinComponents_insert_of_gt`,
  `TauCeti.typeALengthTwoCycleIndex`, `TauCeti.one_le_choose_add_typeADynkinComponents`,
  `TauCeti.card_typeALengthTwoCycleIndex_isMinimalCosetRep`: type-`A` Dynkin components and
  length-2 cycle-index counting identity.
- `Equiv.Perm.codeSpectrum_witness_five`, `TauCeti.typeADynkinComponents_witness_four`:
  concrete `[Nontrivial]` witnesses on `Fin 5` and `Fin 4`.
-/

@[expose] public section

open TauCeti TauCeti.BraidGroup

section LehmerCodeBijection

namespace Equiv.Perm

variable {n : ℕ}

/-- The Lehmer code entry at the last position `n - 1` is always zero. -/
theorem lehmerCode_eq_zero_of_eq_sub_one (σ : Perm (Fin n)) {i : Fin n} (hi : i.val = n - 1) :
    σ.lehmerCode i = 0 := by
  have hlt := σ.lehmerCode_lt i; omega

private lemma eq_of_card_filter_lt_eq {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S)
    (h : (S.filter (· < a)).card = (S.filter (· < b)).card) : a = b := by
  have hlt_ne : ∀ {x y : α}, x ∈ S → x < y →
      (S.filter (· < x)).card < (S.filter (· < y)).card := fun {x y} hx hxy ↦
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun z hz ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        lt_trans (Finset.mem_filter.mp hz).2 hxy⟩).mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (hlt_ne ha hab).ne
  · rfl
  · exact absurd h.symm (hlt_ne hb hba).ne

/-- A permutation of `Fin n` is uniquely determined by its Lehmer code. -/
theorem lehmerCode_injective : Function.Injective (lehmerCode (k := n)) := by
  intro σ τ h
  suffices ∀ m : ℕ, ∀ hm : m < n, σ ⟨m, hm⟩ = τ ⟨m, hm⟩ by
    ext i; exact congrArg Fin.val (this i.val i.isLt)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hrem : σ.remainingVals m = τ.remainingVals m := by
      ext x
      rw [mem_remainingVals_iff, mem_remainingVals_iff]
      have hlt_iff : ∀ ρ : Perm (Fin n),
          (ρ.symm x).val < m ↔ ∃ j : Fin n, j.val < m ∧ ρ j = x := fun ρ ↦
        ⟨fun hlt ↦ ⟨ρ.symm x, hlt, ρ.apply_symm_apply x⟩,
          fun ⟨j, hj, hjeq⟩ ↦ by simpa [← hjeq] using hj⟩
      have hiff : (σ.symm x).val < m ↔ (τ.symm x).val < m := by
        rw [hlt_iff σ, hlt_iff τ]
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by
          rw [show σ j = τ j from ih j.val hj j.isLt]
      omega
    have hcard : ((σ.remainingVals m).filter (· < σ ⟨m, hm⟩)).card =
        ((σ.remainingVals m).filter (· < τ ⟨m, hm⟩)).card := by
      rw [← lehmerCode_eq_card_lt_remainingVals σ ⟨m, hm⟩, hrem,
        ← lehmerCode_eq_card_lt_remainingVals τ ⟨m, hm⟩]
      exact congrFun h ⟨m, hm⟩
    exact eq_of_card_filter_lt_eq
      ((apply_mem_remainingVals_iff σ m ⟨m, hm⟩).mpr le_rfl)
      (hrem ▸ (apply_mem_remainingVals_iff τ m ⟨m, hm⟩).mpr le_rfl) hcard

theorem lehmerCode_eq_iff {σ τ : Perm (Fin n)} : σ.lehmerCode = τ.lehmerCode ↔ σ = τ :=
  lehmerCode_injective.eq_iff

theorem lehmerCode_eq_zero_iff {σ : Perm (Fin n)} : (∀ i : Fin n, σ.lehmerCode i = 0) ↔ σ = 1 := by
  rw [← lehmerCode_eq_iff]
  exact ⟨fun h ↦ funext fun i ↦ by rw [h i, lehmerCode_one], fun h i ↦ by rw [h, lehmerCode_one]⟩

private lemma prod_sub_fin (n : ℕ) : (∏ i : Fin n, (n - i.val)) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- Canonical bijection between `Equiv.Perm (Fin n)` and bounded Lehmer code functions
`{ c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val }`. -/
noncomputable def lehmerCodeEquiv (n : ℕ) :
    Perm (Fin n) ≃ { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } :=
  Equiv.ofBijective (fun σ ↦ ⟨σ.lehmerCode, σ.lehmerCode_lt⟩) <| by
    let e : { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } ≃ ∀ i : Fin n, Fin (n - i.val) :=
      { toFun := fun c i ↦ ⟨c.val i, c.property i⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).isLt⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext fun _ ↦ Fin.ext rfl }
    have : Finite { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val } :=
      Finite.of_equiv _ e.symm
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h ↦ lehmerCode_injective (congrArg Subtype.val h), ?_⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin, prod_sub_fin]

@[simp, grind =]
theorem lehmerCodeEquiv_apply (σ : Perm (Fin n)) : (lehmerCodeEquiv n σ).val = σ.lehmerCode := rfl

@[simp, grind =]
theorem lehmerCode_lehmerCodeEquiv_symm
    (c : { c : Fin n → ℕ // ∀ i : Fin n, c i < n - i.val }) :
    ((lehmerCodeEquiv n).symm c).lehmerCode = c.val :=
  congrArg Subtype.val ((lehmerCodeEquiv n).apply_symm_apply c)

/-- The sum of the Lehmer code entries of `σ : Equiv.Perm (Fin n)` equals its Coxeter length in
`TauCeti.permCoxeterSystem n`. -/
theorem sum_lehmerCode_eq_permCoxeterSystem_length (σ : Perm (Fin n)) :
    ∑ i : Fin n, σ.lehmerCode i = (permCoxeterSystem n).length σ := by
  rw [sum_lehmerCode_eq_card_inversions, Finset.inversions_univ,
    permCoxeterSystem_length_eq_card_inversion]

/-- Right multiplication by a non-descent simple reflection `s k` swaps the Lehmer code entries at
`k` and `k + 1` and increments position `k` by `1`, leaving all other entries unchanged. -/
theorem lehmerCode_mul_simple_of_lt {σ : Perm (Fin n)} {k : Fin (n - 1)}
    (h : σ (strand k) < σ (strandSucc k)) (x : Fin n) :
    (σ * (permCoxeterSystem n).simple k).lehmerCode x =
      if x = strand k then σ.lehmerCode (strandSucc k) + 1
      else if x = strandSucc k then σ.lehmerCode (strand k)
      else σ.lehmerCode x := by
  rw [permCoxeterSystem_simple]
  set τ : Perm (Fin n) := σ * transposition k
  have hrem_eq : ∀ m : ℕ, m ≠ k.val + 1 → τ.remainingVals m = σ.remainingVals m := by
    intro m hm
    ext y
    rw [mem_remainingVals_iff, mem_remainingVals_iff]
    have hsymm : τ.symm y = transposition k (σ.symm y) := by
      change (σ * transposition k)⁻¹ y = transposition k (σ⁻¹ y)
      rw [mul_inv_rev, Equiv.Perm.mul_apply,
        inv_eq_of_mul_eq_one_right (transposition_mul_self k)]
    rw [hsymm, val_transposition_apply]
    split_ifs <;> omega
  have hrem_erase : ∀ (ρ : Perm (Fin n)) (i : Fin n),
      ρ.remainingVals (i.val + 1) = (ρ.remainingVals i.val).erase (ρ i) := by
    intro ρ i; ext y
    rw [Finset.mem_erase, mem_remainingVals_iff, mem_remainingVals_iff]
    refine ⟨fun hle ↦ ⟨fun hy ↦ ?_, by omega⟩, fun ⟨hne, hle⟩ ↦ ?_⟩
    · have : ρ.symm y = i := by rw [hy, ρ.symm_apply_apply]
      omega
    · have : (ρ.symm y).val ≠ i.val := fun hv ↦ hne (by rw [← Fin.ext hv, ρ.apply_symm_apply])
      omega
  split_ifs with hxk hxks
  · subst hxk
    rw [lehmerCode_eq_card_lt_remainingVals τ (strand k),
      lehmerCode_eq_card_lt_remainingVals σ (strandSucc k),
      hrem_eq (strand k).val (by simp), val_strand, val_strandSucc]
    have hτk : τ (strand k) = σ (strandSucc k) := by simp [τ]
    rw [hτk, ← val_strand k, hrem_erase σ (strand k)]
    have hmem : σ (strand k) ∈ (σ.remainingVals (strand k).val).filter (· < σ (strandSucc k)) :=
      Finset.mem_filter.mpr ⟨(apply_mem_remainingVals_iff σ _ _).mpr le_rfl, h⟩
    have hfilt : ((σ.remainingVals (strand k).val).erase (σ (strand k))).filter
        (· < σ (strandSucc k)) =
        ((σ.remainingVals (strand k).val).filter (· < σ (strandSucc k))).erase (σ (strand k)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem hmem]
    have hpos : 0 < ((σ.remainingVals (strand k).val).filter (· < σ (strandSucc k))).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · subst hxks
    rw [lehmerCode_eq_card_lt_remainingVals τ (strandSucc k),
      lehmerCode_eq_card_lt_remainingVals σ (strand k), val_strandSucc, ← val_strand k,
      hrem_erase τ (strand k), hrem_eq (strand k).val (by simp)]
    have hτk : τ (strand k) = σ (strandSucc k) := by simp [τ]
    have hτks : τ (strandSucc k) = σ (strand k) := by simp [τ]
    rw [hτk, hτks]
    congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, hlt⟩ ↦ ⟨hy, hlt⟩,
      fun ⟨hy, hlt⟩ ↦ ⟨⟨fun heq ↦ lt_asymm h (heq ▸ hlt), hy⟩, hlt⟩⟩
  · rw [lehmerCode_eq_card_lt_remainingVals τ x, lehmerCode_eq_card_lt_remainingVals σ x]
    have hxm : x.val ≠ k.val + 1 := fun hv ↦ hxks (Fin.ext (by simpa using hv))
    have hτx : τ x = σ x := by
      have hx1 : x.val ≠ k.val := fun hv ↦ hxk (Fin.ext (by simpa using hv))
      have htx : transposition k x = x :=
        Fin.ext (by rw [val_transposition_apply]; split_ifs <;> omega)
      simp [τ, htx]
    rw [hrem_eq x.val hxm, hτx]

end Equiv.Perm

end LehmerCodeBijection

section CodeSpectrum

namespace Equiv.Perm

variable {n : ℕ}

/-- The Lehmer code spectrum of `σ : Equiv.Perm (Fin n)`: the sorted list of indices
`i : Fin (n - 1)` where each `i` appears with multiplicity `σ.lehmerCode ⟨i.val, _⟩`. -/
def codeSpectrum (σ : Perm (Fin n)) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).flatMap fun i ↦ List.replicate (σ.lehmerCode ⟨i.val, by omega⟩) i

theorem codeSpectrum_def (σ : Perm (Fin n)) :
    σ.codeSpectrum =
      (List.finRange (n - 1)).flatMap fun i ↦ List.replicate (σ.lehmerCode ⟨i.val, by omega⟩) i :=
  rfl

/-- The Lehmer code spectrum of any permutation is nondecreasing (`Pairwise (· ≤ ·)`). -/
theorem codeSpectrum_sorted (σ : Perm (Fin n)) : σ.codeSpectrum.Pairwise (· ≤ ·) := by
  rw [codeSpectrum_def, List.pairwise_flatMap]
  refine ⟨fun _ _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl),
    (List.pairwise_lt_finRange (n - 1)).imp fun hij _ ha _ hb ↦ ?_⟩
  rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
  exact hij.le

/-- The multiplicity of `i : Fin (n - 1)` in `σ.codeSpectrum` is `σ.lehmerCode ⟨i.val, _⟩`. -/
@[simp, grind =]
theorem count_codeSpectrum (σ : Perm (Fin n)) (i : Fin (n - 1)) :
    σ.codeSpectrum.count i = σ.lehmerCode ⟨i.val, by omega⟩ := by
  rw [codeSpectrum_def, List.count_flatMap]
  have hsum : ((List.finRange (n - 1)).map
      (List.count i ∘ fun j ↦ List.replicate (σ.lehmerCode ⟨j.val, by omega⟩) j)).sum =
      ∑ j : Fin (n - 1), (if j = i then σ.lehmerCode ⟨j.val, by omega⟩ else 0) := by
    rw [Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, List.count_replicate]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Each index `i : Fin (n - 1)` appears fewer than `n - i.val` times in `σ.codeSpectrum`. -/
theorem count_codeSpectrum_lt (σ : Perm (Fin n)) (i : Fin (n - 1)) :
    σ.codeSpectrum.count i < n - i.val := by
  rw [count_codeSpectrum]; exact σ.lehmerCode_lt ⟨i.val, by omega⟩

/-- The length of `σ.codeSpectrum` equals the Coxeter length `(permCoxeterSystem n).length σ`. -/
theorem length_codeSpectrum (σ : Perm (Fin n)) :
    σ.codeSpectrum.length = (permCoxeterSystem n).length σ := by
  rw [← sum_lehmerCode_eq_permCoxeterSystem_length, codeSpectrum_def, List.length_flatMap]
  have hsum : ((List.finRange (n - 1)).map fun i ↦
      (List.replicate (σ.lehmerCode ⟨i.val, by omega⟩) i).length).sum =
      ∑ i : Fin (n - 1), σ.lehmerCode ⟨i.val, by omega⟩ := by
    rw [Fin.sum_univ_def]; simp only [List.length_replicate]
  rw [hsum]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, σ.lehmerCode_eq_zero_of_eq_sub_one (by simp), add_zero]; rfl

@[simp, grind =]
theorem codeSpectrum_one : (1 : Perm (Fin n)).codeSpectrum = [] := by
  rw [codeSpectrum_def, List.flatMap_eq_nil_iff]; intro _ _; simp

/-- A permutation of `Fin n` is uniquely determined by its Lehmer code spectrum. -/
theorem codeSpectrum_injective : Function.Injective (codeSpectrum (n := n)) := by
  intro σ τ h
  apply lehmerCode_injective; ext i
  by_cases hi : i.val < n - 1
  · simpa [count_codeSpectrum] using congrArg (List.count ⟨i.val, hi⟩) h
  · have hlast : i.val = n - 1 := by omega
    rw [σ.lehmerCode_eq_zero_of_eq_sub_one hlast, τ.lehmerCode_eq_zero_of_eq_sub_one hlast]

private lemma eq_of_pairwise_le_of_count_eq {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hc : ∀ x, l₁.count x = l₂.count x) : l₁ = l₂ :=
  (List.perm_iff_count.mpr hc).eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) h₁ h₂

/-- A permutation has sorted code spectrum `l` iff its Lehmer code agrees with `l.count` on
`Fin (n - 1)`. -/
theorem codeSpectrum_eq_iff {σ : Perm (Fin n)} {l : List (Fin (n - 1))}
    (hl : l.Pairwise (· ≤ ·)) :
    σ.codeSpectrum = l ↔ ∀ i : Fin (n - 1), σ.lehmerCode ⟨i.val, by omega⟩ = l.count i :=
  ⟨fun h i ↦ by rw [← count_codeSpectrum, h],
    fun h ↦ eq_of_pairwise_le_of_count_eq σ.codeSpectrum_sorted hl fun i ↦ by
      rw [count_codeSpectrum, h i]⟩

/-- Canonical bijection between `Equiv.Perm (Fin n)` and valid Lehmer code spectra: sorted lists
of elements of `Fin (n - 1)` in which each `i` occurs fewer than `n - i.val` times. -/
noncomputable def codeSpectrumEquiv (n : ℕ) :
    Perm (Fin n) ≃
      { l : List (Fin (n - 1)) // l.Pairwise (· ≤ ·) ∧ ∀ i : Fin (n - 1), l.count i < n - i.val }
    where
  toFun σ := ⟨σ.codeSpectrum, σ.codeSpectrum_sorted, σ.count_codeSpectrum_lt⟩
  invFun l :=
    (lehmerCodeEquiv n).symm
      ⟨fun i ↦ if hi : i.val < n - 1 then l.val.count ⟨i.val, hi⟩ else 0, fun i ↦ by
        dsimp only; split_ifs with hi
        · exact l.property.2 ⟨i.val, hi⟩
        · omega⟩
  left_inv σ := by
    apply lehmerCode_injective; rw [lehmerCode_lehmerCodeEquiv_symm]; ext i
    dsimp only; split_ifs with hi
    · exact σ.count_codeSpectrum ⟨i.val, hi⟩
    · exact (σ.lehmerCode_eq_zero_of_eq_sub_one (by omega)).symm
  right_inv l := by
    apply Subtype.ext; dsimp only; rw [codeSpectrum_eq_iff l.property.1]; intro i
    rw [lehmerCode_lehmerCodeEquiv_symm]; simp [i.isLt]

@[simp, grind =]
theorem codeSpectrumEquiv_apply (σ : Perm (Fin n)) :
    (codeSpectrumEquiv n σ).val = σ.codeSpectrum := rfl

@[simp, grind =]
theorem codeSpectrum_codeSpectrumEquiv_symm
    (l : { l : List (Fin (n - 1)) //
      l.Pairwise (· ≤ ·) ∧ ∀ i : Fin (n - 1), l.count i < n - i.val }) :
    ((codeSpectrumEquiv n).symm l).codeSpectrum = l.val :=
  congrArg Subtype.val ((codeSpectrumEquiv n).apply_symm_apply l)

end Equiv.Perm

end CodeSpectrum

section ShortPermutations

namespace Equiv.Perm

variable {n : ℕ}

private lemma count_cons_eq {α : Type*} [DecidableEq α] (x a : α) (l : List α) :
    (a :: l).count x = (if x = a then 1 else 0) + l.count x := by
  rw [List.count_cons, add_comm]
  by_cases h : x = a
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma mk_eq_strand_iff (x i : Fin (n - 1)) :
    (⟨x.val, by omega⟩ : Fin n) = strand i ↔ x = i := by simp [Fin.ext_iff]

private lemma mk_eq_strandSucc_iff (x i : Fin (n - 1)) :
    (⟨x.val, by omega⟩ : Fin n) = strandSucc i ↔ x.val = i.val + 1 := by simp [Fin.ext_iff]

/-- Adjacent-transposition action on `ℕ`, used for fast algebraic right-descent evaluation. -/
private def swapNat (i x : ℕ) : ℕ :=
  if x = i then i + 1 else if x = i + 1 then i else x

private lemma val_transposition_eq_swapNat (i : Fin (n - 1)) (x : Fin n) :
    (transposition i x : ℕ) = swapNat i.val x.val :=
  val_transposition_apply i x

private lemma not_isRightDescent_wordProd_of_notMem {ω : List (Fin (n - 1))} {k : Fin (n - 1)}
    (hk : k ∉ ω) : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd ω) k := by
  have hpres : ∀ (l : List (Fin (n - 1))), k ∉ l → ∀ y : Fin n,
      (((l.map transposition).prod y : Fin n).val ≤ k.val ↔ y.val ≤ k.val) := by
    intro l
    induction l with
    | nil => intro _ y; simp
    | cons a l ih =>
      intro hnot y
      have ha : a.val ≠ k.val := fun hv ↦ hnot (Fin.ext hv ▸ List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, val_transposition_apply,
        ← ih (fun hm ↦ hnot (List.mem_cons_of_mem a hm))]
      split_ifs <;> omega
  rw [isRightDescent_permCoxeterSystem_iff, permCoxeterSystem_wordProd, Fin.lt_def]
  have h1 := (hpres ω hk (strand k)).mpr (by simp)
  have h2 : ¬ (((ω.map transposition).prod (strandSucc k) : Fin n).val ≤ k.val) := by
    rw [hpres ω hk (strandSucc k)]; simp
  omega

private lemma isMinimalCosetRep_two_iff {Θ : Set (Fin (n - 1))} (a b : Fin (n - 1)) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple a * (permCoxeterSystem n).simple b) ↔
      (a ∈ Θ → ¬ swapNat a.val (swapNat b.val (a.val + 1)) <
          swapNat a.val (swapNat b.val a.val)) ∧
      (b ∈ Θ → ¬ swapNat a.val (swapNat b.val (b.val + 1)) <
          swapNat a.val (swapNat b.val b.val)) := by
  have hw : (permCoxeterSystem n).simple a * (permCoxeterSystem n).simple b =
      (permCoxeterSystem n).wordProd [a, b] := by simp [CoxeterSystem.wordProd_cons]
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  have hdesc : ∀ k : Fin (n - 1),
      (permCoxeterSystem n).IsRightDescent
          ((permCoxeterSystem n).simple a * (permCoxeterSystem n).simple b) k ↔
        swapNat a.val (swapNat b.val (k.val + 1)) < swapNat a.val (swapNat b.val k.val) := by
    intro k
    rw [isRightDescent_permCoxeterSystem_iff, permCoxeterSystem_simple, permCoxeterSystem_simple,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.lt_def, val_transposition_eq_swapNat,
      val_transposition_eq_swapNat, val_transposition_eq_swapNat, val_transposition_eq_swapNat,
      val_strand, val_strandSucc]
  refine ⟨fun h ↦ ⟨fun ha ↦ (hdesc a).not.mp (h a ha), fun hb ↦ (hdesc b).not.mp (h b hb)⟩,
    fun ⟨ha, hb⟩ k hk hd ↦ ?_⟩
  by_cases hka : k = a
  · exact ha (hka ▸ hk) ((hdesc a).mp (hka ▸ hd))
  · by_cases hkb : k = b
    · exact hb (hkb ▸ hk) ((hdesc b).mp (hkb ▸ hd))
    · exact not_isRightDescent_wordProd_of_notMem (ω := [a, b]) (by simp [hka, hkb]) (hw ▸ hd)

private lemma isMinimalCosetRep_three_iff {Θ : Set (Fin (n - 1))} (a b c : Fin (n - 1)) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple a * (permCoxeterSystem n).simple b *
          (permCoxeterSystem n).simple c) ↔
      (a ∈ Θ → ¬ swapNat a.val (swapNat b.val (swapNat c.val (a.val + 1))) <
          swapNat a.val (swapNat b.val (swapNat c.val a.val))) ∧
      (b ∈ Θ → ¬ swapNat a.val (swapNat b.val (swapNat c.val (b.val + 1))) <
          swapNat a.val (swapNat b.val (swapNat c.val b.val))) ∧
      (c ∈ Θ → ¬ swapNat a.val (swapNat b.val (swapNat c.val (c.val + 1))) <
          swapNat a.val (swapNat b.val (swapNat c.val c.val))) := by
  have hw : (permCoxeterSystem n).simple a * (permCoxeterSystem n).simple b *
      (permCoxeterSystem n).simple c = (permCoxeterSystem n).wordProd [a, b, c] := by
    simp [CoxeterSystem.wordProd_cons, mul_assoc]
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  have hdesc : ∀ k : Fin (n - 1),
      (permCoxeterSystem n).IsRightDescent
          ((permCoxeterSystem n).simple a * (permCoxeterSystem n).simple b *
            (permCoxeterSystem n).simple c) k ↔
        swapNat a.val (swapNat b.val (swapNat c.val (k.val + 1))) <
          swapNat a.val (swapNat b.val (swapNat c.val k.val)) := by
    intro k
    rw [isRightDescent_permCoxeterSystem_iff, permCoxeterSystem_simple, permCoxeterSystem_simple,
      permCoxeterSystem_simple, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Fin.lt_def, val_transposition_eq_swapNat, val_transposition_eq_swapNat,
      val_transposition_eq_swapNat, val_transposition_eq_swapNat, val_transposition_eq_swapNat,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
  refine ⟨fun h ↦ ⟨fun ha ↦ (hdesc a).not.mp (h a ha), fun hb ↦ (hdesc b).not.mp (h b hb),
      fun hc ↦ (hdesc c).not.mp (h c hc)⟩, fun ⟨ha, hb, hc⟩ k hk hd ↦ ?_⟩
  by_cases hka : k = a
  · exact ha (hka ▸ hk) ((hdesc a).mp (hka ▸ hd))
  · by_cases hkb : k = b
    · exact hb (hkb ▸ hk) ((hdesc b).mp (hkb ▸ hd))
    · by_cases hkc : k = c
      · exact hc (hkc ▸ hk) ((hdesc c).mp (hkc ▸ hd))
      · exact not_isRightDescent_wordProd_of_notMem (ω := [a, b, c]) (by simp [hka, hkb, hkc])
          (hw ▸ hd)

/-- A permutation has empty code spectrum iff it is the identity. -/
theorem codeSpectrum_eq_nil_iff {w : Perm (Fin n)} : w.codeSpectrum = [] ↔ w = 1 :=
  ⟨fun h ↦ codeSpectrum_injective (h.trans codeSpectrum_one.symm), fun h ↦ h ▸ codeSpectrum_one⟩

/-! ### Length 1 -/

private lemma lehmerCode_simple (i : Fin (n - 1)) (x : Fin n) :
    ((permCoxeterSystem n).simple i).lehmerCode x = if x = strand i then 1 else 0 := by
  have h1 : (1 : Perm (Fin n)) (strand i) < (1 : Perm (Fin n)) (strandSucc i) := by
    simp [Fin.lt_def]
  have h := lehmerCode_mul_simple_of_lt (σ := (1 : Perm (Fin n))) (k := i) h1 x
  simp only [one_mul, lehmerCode_one, zero_add] at h
  rw [h]; split_ifs <;> rfl

/-- The code spectrum of the simple reflection `s i` is `[i]`. -/
theorem codeSpectrum_simple (i : Fin (n - 1)) :
    ((permCoxeterSystem n).simple i).codeSpectrum = [i] := by
  rw [codeSpectrum_eq_iff (List.pairwise_singleton _ _)]
  intro x
  rw [lehmerCode_simple, count_cons_eq, List.count_nil, add_zero]
  simp only [mk_eq_strand_iff]

/-- The code spectrum of the adjacent transposition `transposition i` is `[i]`. -/
@[simp, grind =]
theorem codeSpectrum_transposition (i : Fin (n - 1)) :
    (transposition i).codeSpectrum = [i] := by
  simpa only [permCoxeterSystem_simple] using codeSpectrum_simple i

/-- A permutation has Coxeter length `1` iff it is a simple reflection `s i`. -/
theorem permCoxeterSystem_length_eq_one_iff {w : Perm (Fin n)} :
    (permCoxeterSystem n).length w = 1 ↔ ∃ i : Fin (n - 1), w = (permCoxeterSystem n).simple i := by
  constructor
  · intro hw
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (length_codeSpectrum w |>.trans hw)
    exact ⟨i, codeSpectrum_injective (hi.trans (codeSpectrum_simple i).symm)⟩
  · rintro ⟨i, rfl⟩
    rw [← length_codeSpectrum, codeSpectrum_simple, List.length_singleton]

/-- `s i` is a minimal coset representative for `Θ` iff `i ∉ Θ`. -/
theorem isMinimalCosetRep_simple_iff (Θ : Set (Fin (n - 1))) (i : Fin (n - 1)) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ ((permCoxeterSystem n).simple i) ↔ i ∉ Θ := by
  have hw : (permCoxeterSystem n).simple i = (permCoxeterSystem n).wordProd [i] := by simp
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  refine ⟨fun h hi ↦ h i hi (by
    rw [isRightDescent_permCoxeterSystem_iff, permCoxeterSystem_simple, Fin.lt_def]
    simp), fun hi k hk hd ↦ ?_⟩
  by_cases hki : k = i
  · exact hi (hki ▸ hk)
  · exact not_isRightDescent_wordProd_of_notMem (ω := [i]) (by simp [hki]) (hw ▸ hd)

/-! ### Length 2 -/

private lemma lehmerCode_simple_mul_simple_of_lt {i j : Fin (n - 1)} (hij : i < j) (x : Fin n) :
    ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j).lehmerCode x =
      if x = strand i ∨ x = strand j then 1 else 0 := by
  have hij' : i.val < j.val := hij
  have hlt : (permCoxeterSystem n).simple i (strand j) <
      (permCoxeterSystem n).simple i (strandSucc j) := by
    rw [permCoxeterSystem_simple, Fin.lt_def, val_transposition_eq_swapNat,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
    grind [swapNat]
  rw [lehmerCode_mul_simple_of_lt hlt x, lehmerCode_simple, lehmerCode_simple, lehmerCode_simple]
  have h1 : strandSucc j ≠ strand i := by simp [Fin.ext_iff]; omega
  have h2 : strand j ≠ strand i := by simp [Fin.ext_iff]; omega
  have h3 : strandSucc j ≠ strand j := (strand_ne_strandSucc j).symm
  simp only [h1, h2, ↓reduceIte, zero_add]
  by_cases hx1 : x = strand j
  · simp [hx1]
  · by_cases hx2 : x = strandSucc j
    · simp [hx2, h1, h3]
    · simp [hx1, hx2]

/-- For `i < j`, the code spectrum of `s i * s j` is `[i, j]`. -/
theorem codeSpectrum_simple_mul_simple_of_lt {i j : Fin (n - 1)} (hij : i < j) :
    ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j).codeSpectrum = [i, j] := by
  rw [codeSpectrum_eq_iff (by simp [hij.le])]
  intro x
  rw [lehmerCode_simple_mul_simple_of_lt hij, count_cons_eq, count_cons_eq, List.count_nil,
    add_zero]
  simp only [mk_eq_strand_iff]
  have hne : i ≠ j := hij.ne
  grind

/-- For `i < j`, `s i * s j` has Coxeter length `2`. -/
theorem permCoxeterSystem_length_simple_mul_simple_of_lt {i j : Fin (n - 1)} (hij : i < j) :
    (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j) = 2 := by
  rw [← length_codeSpectrum, codeSpectrum_simple_mul_simple_of_lt hij]; rfl

private lemma lehmerCode_simple_succ_mul_simple {i : Fin (n - 1)} (h : i.val + 1 < n - 1)
    (x : Fin n) :
    ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i).lehmerCode x =
      if x = strand i then 2 else 0 := by
  have hlt : (permCoxeterSystem n).simple ⟨i.val + 1, h⟩ (strand i) <
      (permCoxeterSystem n).simple ⟨i.val + 1, h⟩ (strandSucc i) := by
    rw [permCoxeterSystem_simple, Fin.lt_def, val_transposition_eq_swapNat,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
    grind [swapNat]
  rw [lehmerCode_mul_simple_of_lt hlt x, lehmerCode_simple, lehmerCode_simple, lehmerCode_simple]
  have h1 : strandSucc i = strand ⟨i.val + 1, h⟩ := Fin.ext (by simp)
  have h2 : strand i ≠ strand ⟨i.val + 1, h⟩ := by simp [Fin.ext_iff]
  simp only [h1, h2, ↓reduceIte]
  split_ifs <;> rfl

/-- For `i + 1 < n - 1`, the code spectrum of `s (i + 1) * s i` is `[i, i]`. -/
theorem codeSpectrum_simple_succ_mul_simple {i : Fin (n - 1)} (h : i.val + 1 < n - 1) :
    ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i).codeSpectrum =
      [i, i] := by
  rw [codeSpectrum_eq_iff (by simp)]
  intro x
  rw [lehmerCode_simple_succ_mul_simple h, count_cons_eq, count_cons_eq, List.count_nil, add_zero]
  simp only [mk_eq_strand_iff]; split_ifs <;> rfl

/-- For `i + 1 < n - 1`, `s (i + 1) * s i` has Coxeter length `2`. -/
theorem permCoxeterSystem_length_simple_succ_mul_simple {i : Fin (n - 1)} (h : i.val + 1 < n - 1) :
    (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i) = 2 := by
  rw [← length_codeSpectrum, codeSpectrum_simple_succ_mul_simple h]; rfl

/-- The two length-2 families `s i * s j` (`i < j`) and `s (k + 1) * s k` are disjoint. -/
theorem simple_mul_simple_ne_simple_succ_mul_simple {i j k : Fin (n - 1)} (hij : i < j)
    (hk : k.val + 1 < n - 1) :
    (permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j ≠
      (permCoxeterSystem n).simple ⟨k.val + 1, hk⟩ * (permCoxeterSystem n).simple k := by
  intro heq
  have hs := congrArg codeSpectrum heq
  rw [codeSpectrum_simple_mul_simple_of_lt hij, codeSpectrum_simple_succ_mul_simple hk] at hs
  simp only [List.cons.injEq, and_true] at hs
  exact hij.ne (hs.1.trans hs.2.symm)

/-- Complete classification of permutations of Coxeter length `2` in `Equiv.Perm (Fin n)`. -/
theorem permCoxeterSystem_length_eq_two_iff {w : Perm (Fin n)} :
    (permCoxeterSystem n).length w = 2 ↔
      (∃ i j : Fin (n - 1), i < j ∧
        w = (permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j) ∨
      (∃ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
        w = (permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i) := by
  constructor
  · intro hw
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (length_codeSpectrum w |>.trans hw)
    have hsort : a ≤ b := by
      have hs := w.codeSpectrum_sorted; rw [hab] at hs; simpa using hs
    rcases lt_or_eq_of_le hsort with hlt | rfl
    · exact Or.inl ⟨a, b, hlt, codeSpectrum_injective
        (hab.trans (codeSpectrum_simple_mul_simple_of_lt hlt).symm)⟩
    · have hcnt : w.codeSpectrum.count a < n - a.val := w.count_codeSpectrum_lt a
      rw [hab, List.count_cons_self, List.count_singleton_self] at hcnt
      have h : a.val + 1 < n - 1 := by omega
      exact Or.inr ⟨a, h, codeSpectrum_injective
        (hab.trans (codeSpectrum_simple_succ_mul_simple h).symm)⟩
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, h, rfl⟩)
    · exact permCoxeterSystem_length_simple_mul_simple_of_lt hij
    · exact permCoxeterSystem_length_simple_succ_mul_simple h

/-- For non-adjacent `i + 1 < j`, `s i * s j` is a minimal coset representative for `Θ` iff
`i ∉ Θ ∧ j ∉ Θ`. -/
theorem isMinimalCosetRep_simple_mul_simple_of_add_one_lt (Θ : Set (Fin (n - 1)))
    {i j : Fin (n - 1)} (hij : i.val + 1 < j.val) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j) ↔
      i ∉ Θ ∧ j ∉ Θ := by
  rw [isMinimalCosetRep_two_iff]
  grind [swapNat]

/-- For adjacent indices `i` and `i + 1`, `s i * s (i + 1)` is a minimal coset representative for
`Θ` iff `i + 1 ∉ Θ`. -/
theorem isMinimalCosetRep_simple_mul_simple_succ (Θ : Set (Fin (n - 1)))
    {i : Fin (n - 1)} (h : i.val + 1 < n - 1) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨i.val + 1, h⟩) ↔
      (⟨i.val + 1, h⟩ : Fin (n - 1)) ∉ Θ := by
  rw [isMinimalCosetRep_two_iff]
  grind [swapNat]

/-- For adjacent indices `i + 1` and `i`, `s (i + 1) * s i` is a minimal coset representative for
`Θ` iff `i ∉ Θ`. -/
theorem isMinimalCosetRep_simple_succ_mul_simple (Θ : Set (Fin (n - 1)))
    {i : Fin (n - 1)} (h : i.val + 1 < n - 1) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i) ↔
      i ∉ Θ := by
  rw [isMinimalCosetRep_two_iff]
  grind [swapNat]

/-! ### Length 3 -/

/-- For `i < j < k`, the code spectrum of `s i * s j * s k` is `[i, j, k]`. -/
theorem codeSpectrum_simple_mul_simple_mul_simple_of_lt {i j k : Fin (n - 1)}
    (hij : i < j) (hjk : j < k) :
    ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j *
        (permCoxeterSystem n).simple k).codeSpectrum = [i, j, k] := by
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hlt : ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j) (strand k) <
      ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j) (strandSucc k) := by
    simp only [permCoxeterSystem_simple, Equiv.Perm.mul_apply, Fin.lt_def,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
    grind [swapNat]
  rw [codeSpectrum_eq_iff (by simp [hij.le, hjk.le, (lt_trans hij hjk).le])]
  intro x
  rw [lehmerCode_mul_simple_of_lt hlt, lehmerCode_simple_mul_simple_of_lt hij,
    lehmerCode_simple_mul_simple_of_lt hij, lehmerCode_simple_mul_simple_of_lt hij,
    count_cons_eq, count_cons_eq, count_cons_eq, List.count_nil, add_zero]
  have h1 : ¬ (strandSucc k = strand i ∨ strandSucc k = strand j) := by
    simp only [Fin.ext_iff, val_strand, val_strandSucc, not_or]; omega
  have h2 : ¬ (strand k = strand i ∨ strand k = strand j) := by
    simp only [Fin.ext_iff, val_strand, not_or]; omega
  simp only [h1, h2, ↓reduceIte, zero_add, mk_eq_strand_iff, mk_eq_strandSucc_iff]
  grind [Fin.ext_iff]

/-- For `i < j < k`, `s i * s j * s k` has Coxeter length `3`. -/
theorem permCoxeterSystem_length_simple_mul_simple_mul_simple_of_lt {i j k : Fin (n - 1)}
    (hij : i < j) (hjk : j < k) :
    (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j *
        (permCoxeterSystem n).simple k) = 3 := by
  rw [← length_codeSpectrum, codeSpectrum_simple_mul_simple_mul_simple_of_lt hij hjk]; rfl

/-- For `i < k` and `i + 1 < n - 1`, the code spectrum of `s (i + 1) * s i * s k` is `[i, i, k]`. -/
theorem codeSpectrum_simple_succ_mul_simple_mul_simple {i k : Fin (n - 1)}
    (h : i.val + 1 < n - 1) (hik : i < k) :
    ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i *
        (permCoxeterSystem n).simple k).codeSpectrum = [i, i, k] := by
  have hik' : i.val < k.val := hik
  have hlt : ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i)
        (strand k) <
      ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i)
        (strandSucc k) := by
    simp only [permCoxeterSystem_simple, Equiv.Perm.mul_apply, Fin.lt_def,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
    grind [swapNat]
  rw [codeSpectrum_eq_iff (by simp [hik.le])]
  intro x
  rw [lehmerCode_mul_simple_of_lt hlt, lehmerCode_simple_succ_mul_simple h,
    lehmerCode_simple_succ_mul_simple h, lehmerCode_simple_succ_mul_simple h,
    count_cons_eq, count_cons_eq, count_cons_eq, List.count_nil, add_zero]
  have h1 : strandSucc k ≠ strand i := by simp [Fin.ext_iff]; omega
  have h2 : strand k ≠ strand i := by simp [Fin.ext_iff]; omega
  simp only [h1, h2, ↓reduceIte, zero_add, mk_eq_strand_iff, mk_eq_strandSucc_iff]
  grind [Fin.ext_iff]

/-- For `i < k` and `i + 1 < n - 1`, `s (i + 1) * s i * s k` has Coxeter length `3`. -/
theorem permCoxeterSystem_length_simple_succ_mul_simple_mul_simple {i k : Fin (n - 1)}
    (h : i.val + 1 < n - 1) (hik : i < k) :
    (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i *
        (permCoxeterSystem n).simple k) = 3 := by
  rw [← length_codeSpectrum, codeSpectrum_simple_succ_mul_simple_mul_simple h hik]; rfl

/-- For `i < j` and `j + 1 < n - 1`, the code spectrum of `s i * s (j + 1) * s j` is `[i, j, j]`. -/
theorem codeSpectrum_simple_mul_simple_succ_mul_simple {i j : Fin (n - 1)}
    (hij : i < j) (h : j.val + 1 < n - 1) :
    ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val + 1, h⟩ *
        (permCoxeterSystem n).simple j).codeSpectrum = [i, j, j] := by
  have hij' : i.val < j.val := hij
  have hij1 : i < (⟨j.val + 1, h⟩ : Fin (n - 1)) := by rw [Fin.lt_def]; dsimp; omega
  have hlt : ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val + 1, h⟩)
        (strand j) <
      ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val + 1, h⟩)
        (strandSucc j) := by
    simp only [permCoxeterSystem_simple, Equiv.Perm.mul_apply, Fin.lt_def,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
    grind [swapNat]
  rw [codeSpectrum_eq_iff (by simp [hij.le])]
  intro x
  rw [lehmerCode_mul_simple_of_lt hlt, lehmerCode_simple_mul_simple_of_lt hij1,
    lehmerCode_simple_mul_simple_of_lt hij1, lehmerCode_simple_mul_simple_of_lt hij1,
    count_cons_eq, count_cons_eq, count_cons_eq, List.count_nil, add_zero]
  have h1 : strandSucc j = strand ⟨j.val + 1, h⟩ := Fin.ext (by simp)
  have h2 : ¬ (strand j = strand i ∨ strand j = strand ⟨j.val + 1, h⟩) := by
    simp only [Fin.ext_iff, val_strand, not_or]; omega
  simp only [h1, h2, or_true, ↓reduceIte, mk_eq_strand_iff]
  grind [Fin.ext_iff]

/-- For `i < j` and `j + 1 < n - 1`, `s i * s (j + 1) * s j` has Coxeter length `3`. -/
theorem permCoxeterSystem_length_simple_mul_simple_succ_mul_simple {i j : Fin (n - 1)}
    (hij : i < j) (h : j.val + 1 < n - 1) :
    (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val + 1, h⟩ *
        (permCoxeterSystem n).simple j) = 3 := by
  rw [← length_codeSpectrum, codeSpectrum_simple_mul_simple_succ_mul_simple hij h]; rfl

/-- For `i + 2 < n - 1`, the code spectrum of `s (i + 2) * s (i + 1) * s i` is `[i, i, i]`. -/
theorem codeSpectrum_simple_add_two_mul_simple_succ_mul_simple {i : Fin (n - 1)}
    (h2 : i.val + 2 < n - 1) :
    ((permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
        (permCoxeterSystem n).simple ⟨i.val + 1, by omega⟩ *
        (permCoxeterSystem n).simple i).codeSpectrum = [i, i, i] := by
  have h1 : i.val + 1 < n - 1 := by omega
  have hlt : ((permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
        (permCoxeterSystem n).simple ⟨i.val + 1, h1⟩) (strand i) <
      ((permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
        (permCoxeterSystem n).simple ⟨i.val + 1, h1⟩) (strandSucc i) := by
    simp only [permCoxeterSystem_simple, Equiv.Perm.mul_apply, Fin.lt_def,
      val_transposition_eq_swapNat, val_strand, val_strandSucc]
    grind [swapNat]
  rw [codeSpectrum_eq_iff (by simp)]
  intro x
  have hsub := lehmerCode_simple_succ_mul_simple (i := ⟨i.val + 1, h1⟩) h2
  rw [lehmerCode_mul_simple_of_lt hlt, hsub, hsub, hsub,
    count_cons_eq, count_cons_eq, count_cons_eq, List.count_nil, add_zero]
  have hs1 : strandSucc i = strand ⟨i.val + 1, h1⟩ := Fin.ext (by simp)
  have hs2 : strand i ≠ strand ⟨i.val + 1, h1⟩ := by simp [Fin.ext_iff]
  simp only [hs1, hs2, ↓reduceIte, mk_eq_strand_iff]
  grind [Fin.ext_iff]

/-- For `i + 2 < n - 1`, `s (i + 2) * s (i + 1) * s i` has Coxeter length `3`. -/
theorem permCoxeterSystem_length_simple_add_two_mul_simple_succ_mul_simple {i : Fin (n - 1)}
    (h2 : i.val + 2 < n - 1) :
    (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
        (permCoxeterSystem n).simple ⟨i.val + 1, by omega⟩ *
        (permCoxeterSystem n).simple i) = 3 := by
  rw [← length_codeSpectrum, codeSpectrum_simple_add_two_mul_simple_succ_mul_simple h2]; rfl

/-- Complete classification of permutations of Coxeter length `3` in `Equiv.Perm (Fin n)` into
four disjoint reduced-word families. -/
theorem permCoxeterSystem_length_eq_three_iff {w : Perm (Fin n)} :
    (permCoxeterSystem n).length w = 3 ↔
      (∃ i j k : Fin (n - 1), i < j ∧ j < k ∧
        w = (permCoxeterSystem n).simple i * (permCoxeterSystem n).simple j *
          (permCoxeterSystem n).simple k) ∨
      (∃ (i k : Fin (n - 1)) (h : i.val + 1 < n - 1), i < k ∧
        w = (permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i *
          (permCoxeterSystem n).simple k) ∨
      (∃ (i j : Fin (n - 1)) (h : j.val + 1 < n - 1), i < j ∧
        w = (permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val + 1, h⟩ *
          (permCoxeterSystem n).simple j) ∨
      (∃ (i : Fin (n - 1)) (h2 : i.val + 2 < n - 1),
        w = (permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
          (permCoxeterSystem n).simple ⟨i.val + 1, by omega⟩ *
          (permCoxeterSystem n).simple i) := by
  constructor
  · intro hw
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (length_codeSpectrum w |>.trans hw)
    have hsort : a ≤ b ∧ b ≤ c := by
      have hs := w.codeSpectrum_sorted; rw [habc] at hs
      have h1 := List.pairwise_cons.mp hs
      exact ⟨h1.1 b List.mem_cons_self, (List.pairwise_cons.mp h1.2).1 c List.mem_cons_self⟩
    rcases lt_or_eq_of_le hsort.1 with hab | rfl <;> rcases lt_or_eq_of_le hsort.2 with hbc | rfl
    · exact Or.inl ⟨a, b, c, hab, hbc, codeSpectrum_injective
        (habc.trans (codeSpectrum_simple_mul_simple_mul_simple_of_lt hab hbc).symm)⟩
    · have hcnt := w.count_codeSpectrum_lt b
      rw [habc, List.count_cons, List.count_cons_self, List.count_singleton_self] at hcnt
      have h : b.val + 1 < n - 1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨a, b, h, hab, codeSpectrum_injective
        (habc.trans (codeSpectrum_simple_mul_simple_succ_mul_simple hab h).symm)⟩))
    · have hcnt := w.count_codeSpectrum_lt a
      rw [habc, List.count_cons_self, List.count_cons_self] at hcnt
      have h : a.val + 1 < n - 1 := by omega
      exact Or.inr (Or.inl ⟨a, c, h, hbc, codeSpectrum_injective
        (habc.trans (codeSpectrum_simple_succ_mul_simple_mul_simple h hbc).symm)⟩)
    · have hcnt := w.count_codeSpectrum_lt a
      rw [habc, List.count_cons_self, List.count_cons_self, List.count_singleton_self] at hcnt
      have h2 : a.val + 2 < n - 1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨a, h2, codeSpectrum_injective
        (habc.trans (codeSpectrum_simple_add_two_mul_simple_succ_mul_simple h2).symm)⟩))
  · rintro (⟨i, j, k, hij, hjk, rfl⟩ | ⟨i, k, h, hik, rfl⟩ |
      ⟨i, j, h, hij, rfl⟩ | ⟨i, h2, rfl⟩)
    · exact permCoxeterSystem_length_simple_mul_simple_mul_simple_of_lt hij hjk
    · exact permCoxeterSystem_length_simple_succ_mul_simple_mul_simple h hik
    · exact permCoxeterSystem_length_simple_mul_simple_succ_mul_simple hij h
    · exact permCoxeterSystem_length_simple_add_two_mul_simple_succ_mul_simple h2

/-- Characterization of `IsMinimalCosetRep Θ` for `s i * s (j - 1) * s j` when `i + 1 < j`:
`j` is always a right descent, `j - 1` is never a right descent, and `i` is a right descent iff
`i + 2 < j`. -/
theorem isMinimalCosetRep_simple_mul_simple_pred_mul_simple (Θ : Set (Fin (n - 1)))
    {i j : Fin (n - 1)} (hij : i.val + 1 < j.val) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val - 1, by omega⟩ *
          (permCoxeterSystem n).simple j) ↔
      (i.val + 2 < j.val → i ∉ Θ) ∧ j ∉ Θ := by
  rw [isMinimalCosetRep_three_iff]
  grind [swapNat]

/-- For `i + 2 < j`, `s i * s (j - 1) * s j` is a minimal coset representative for `Θ` iff
`i ∉ Θ ∧ j ∉ Θ`. -/
theorem isMinimalCosetRep_simple_mul_simple_pred_mul_simple_of_add_two_lt (Θ : Set (Fin (n - 1)))
    {i j : Fin (n - 1)} (hij : i.val + 2 < j.val) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨j.val - 1, by omega⟩ *
          (permCoxeterSystem n).simple j) ↔
      i ∉ Θ ∧ j ∉ Θ := by
  rw [isMinimalCosetRep_simple_mul_simple_pred_mul_simple Θ (by omega)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 hij, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, h2⟩⟩

/-- For `i + 2 < n - 1`, `s i * s (i + 1) * s (i + 2)` is a minimal coset representative for `Θ`
iff `i + 2 ∉ Θ`. -/
theorem isMinimalCosetRep_simple_mul_simple_succ_mul_simple_add_two (Θ : Set (Fin (n - 1)))
    {i : Fin (n - 1)} (h2 : i.val + 2 < n - 1) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨i.val + 1, by omega⟩ *
          (permCoxeterSystem n).simple ⟨i.val + 2, h2⟩) ↔
      (⟨i.val + 2, h2⟩ : Fin (n - 1)) ∉ Θ := by
  rw [isMinimalCosetRep_three_iff]
  grind [swapNat]

/-- For `i + 2 < n - 1`, `s i * s (i + 2) * s (i + 1)` is a minimal coset representative for `Θ`
iff `i + 1 ∉ Θ`. -/
theorem isMinimalCosetRep_simple_mul_simple_add_two_mul_simple_succ (Θ : Set (Fin (n - 1)))
    {i : Fin (n - 1)} (h2 : i.val + 2 < n - 1) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
          (permCoxeterSystem n).simple ⟨i.val + 1, by omega⟩) ↔
      (⟨i.val + 1, by omega⟩ : Fin (n - 1)) ∉ Θ := by
  rw [isMinimalCosetRep_three_iff]
  grind [swapNat]

/-- For `i < k` and `i + 1 < n - 1`, `s (i + 1) * s i * s k` is a minimal coset representative
for `Θ` iff `i ∉ Θ ∧ k ∉ Θ`. -/
theorem isMinimalCosetRep_simple_succ_mul_simple_mul_simple (Θ : Set (Fin (n - 1)))
    {i k : Fin (n - 1)} (h : i.val + 1 < n - 1) (hik : i < k) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple ⟨i.val + 1, h⟩ * (permCoxeterSystem n).simple i *
          (permCoxeterSystem n).simple k) ↔
      i ∉ Θ ∧ k ∉ Θ := by
  have hik' : i.val < k.val := hik
  rw [isMinimalCosetRep_three_iff]
  by_cases hki : k = ⟨i.val + 1, h⟩
  · subst hki; grind [swapNat]
  · have hne : k.val ≠ i.val + 1 := fun hv ↦ hki (Fin.ext (by dsimp; omega))
    grind [swapNat]

/-- For `i + 2 < n - 1`, `s (i + 2) * s (i + 1) * s i` is a minimal coset representative for `Θ`
iff `i ∉ Θ`. -/
theorem isMinimalCosetRep_simple_add_two_mul_simple_succ_mul_simple (Θ : Set (Fin (n - 1)))
    {i : Fin (n - 1)} (h2 : i.val + 2 < n - 1) :
    (permCoxeterSystem n).IsMinimalCosetRep Θ
        ((permCoxeterSystem n).simple ⟨i.val + 2, h2⟩ *
          (permCoxeterSystem n).simple ⟨i.val + 1, by omega⟩ *
          (permCoxeterSystem n).simple i) ↔
      i ∉ Θ := by
  rw [isMinimalCosetRep_three_iff]
  grind [swapNat]

end Equiv.Perm

end ShortPermutations

section TypeADynkinComponents

namespace TauCeti

/-- The type-`A_m` Dynkin diagram as a simple graph on `Fin m`, where `i` and `j` are adjacent
iff `|i - j| = 1`. -/
def typeADynkinGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem typeADynkinGraph_adj {m : ℕ} (i j : Fin m) :
    (typeADynkinGraph m).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- The number of connected components of the induced type-`A_{n-1}` Dynkin subdiagram on
`Θ : Finset (Fin (n - 1))`. -/
noncomputable def typeADynkinComponents {n : ℕ} (Θ : Finset (Fin (n - 1))) : ℕ :=
  Nat.card ((typeADynkinGraph (n - 1)).induce (Θ : Set (Fin (n - 1)))).ConnectedComponent

theorem typeADynkinComponents_def {n : ℕ} (Θ : Finset (Fin (n - 1))) :
    typeADynkinComponents Θ =
      Nat.card ((typeADynkinGraph (n - 1)).induce (Θ : Set (Fin (n - 1)))).ConnectedComponent := rfl

private lemma reachable_induce_typeADynkinGraph_iff {m : ℕ} (Θ : Finset (Fin m))
    (x y : (Θ : Set (Fin m))) :
    ((typeADynkinGraph m).induce (Θ : Set (Fin m))).Reachable x y ↔
      ∀ k : Fin m, min x.val y.val ≤ k → k ≤ max x.val y.val → k ∈ Θ := by
  set G := (typeADynkinGraph m).induce (Θ : Set (Fin m))
  constructor
  · rintro ⟨p⟩
    induction p with
    | @nil u =>
      intro k h1 h2; simp only [min_self, max_self] at h1 h2
      exact (le_antisymm h2 h1) ▸ u.property
    | @cons u v w huv p ih =>
      intro k h1 h2
      rcases eq_or_ne k u.val with rfl | hku
      · exact u.property
      · have hadj : u.val.val + 1 = v.val.val ∨ v.val.val + 1 = u.val.val :=
          (typeADynkinGraph_adj u.val v.val).mp huv
        have hne : k.val ≠ u.val.val := fun hv ↦ hku (Fin.ext hv)
        have h1' : u.val.val ≤ k.val ∨ w.val.val ≤ k.val := by
          simpa only [min_le_iff, Fin.le_def] using h1
        have h2' : k.val ≤ u.val.val ∨ k.val ≤ w.val.val := by
          simpa only [le_max_iff, Fin.le_def] using h2
        apply ih k
        · rw [min_le_iff, Fin.le_def, Fin.le_def]
          rcases h1' with h1' | h1' <;> rcases hadj with hadj | hadj <;> omega
        · rw [le_max_iff, Fin.le_def, Fin.le_def]
          rcases h2' with h2' | h2' <;> rcases hadj with hadj | hadj <;> omega
  · suffices ∀ (a b : (Θ : Set (Fin m))), a.val ≤ b.val →
        (∀ k : Fin m, a.val ≤ k → k ≤ b.val → k ∈ Θ) → G.Reachable a b by
      intro h
      rcases le_total x.val y.val with hxy | hyx
      · exact this x y hxy fun k h1 h2 ↦
          h k (by rwa [min_eq_left hxy]) (by rwa [max_eq_right hxy])
      · exact (this y x hyx fun k h1 h2 ↦
          h k (by rwa [min_eq_right hyx]) (by rwa [max_eq_left hyx])).symm
    intro a b hab hmem
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val.val - a.val.val = d := ⟨_, rfl⟩
    induction d generalizing a with
    | zero =>
      have : a = b := Subtype.ext (Fin.ext (by have : a.val.val ≤ b.val.val := hab; omega))
      subst this; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      have hlt : a.val.val < b.val.val := by have : a.val.val ≤ b.val.val := hab; omega
      let z : Fin m := ⟨a.val.val + 1, by omega⟩
      have hz : z ∈ Θ := hmem z (Fin.le_def.mpr (by dsimp [z]; omega))
        (Fin.le_def.mpr (by dsimp [z]; omega))
      have hadj : G.Adj a ⟨z, hz⟩ := (typeADynkinGraph_adj a.val z).mpr (Or.inl rfl)
      exact hadj.reachable.trans (ih ⟨z, hz⟩ (Fin.le_def.mpr (by dsimp [z]; omega))
        (fun k h1 h2 ↦ hmem k (le_trans (Fin.le_def.mpr (by dsimp [z]; omega)) h1) h2)
        (by dsimp [z]; omega))

/-- The number of connected components of the induced type-`A_{n-1}` Dynkin subdiagram on `Θ`
equals the number of left endpoints of maximal contiguous intervals in `Θ`. -/
theorem typeADynkinComponents_eq_card_leftEndpoints {n : ℕ} (Θ : Finset (Fin (n - 1))) :
    typeADynkinComponents Θ =
      (Θ.filter fun i : Fin (n - 1) ↦ ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Θ).card := by
  classical
  set G := (typeADynkinGraph (n - 1)).induce (Θ : Set (Fin (n - 1)))
  set L : Finset (Fin (n - 1)) :=
    Θ.filter fun i ↦ ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Θ
  let φ : L → G.ConnectedComponent :=
    fun x ↦ G.connectedComponentMk ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hreach := (reachable_induce_typeADynkinGraph_iff Θ _ _).mp
        (SimpleGraph.ConnectedComponent.exact hxy)
      rcases lt_trichotomy x.val y.val with hlt | heq | hgt
      · exact absurd (hreach ⟨y.val.val - 1, by omega⟩
          (by rw [min_eq_left hlt.le, Fin.le_def]; have : x.val.val < y.val.val :=
            hlt; dsimp; omega)
          (by rw [max_eq_right hlt.le, Fin.le_def]; dsimp; omega))
          ((Finset.mem_filter.mp y.property).2 (by have : x.val.val < y.val.val := hlt; omega))
      · exact Subtype.ext heq
      · exact absurd (hreach ⟨x.val.val - 1, by omega⟩
          (by rw [min_eq_right hgt.le, Fin.le_def]; have : y.val.val < x.val.val :=
            hgt; dsimp; omega)
          (by rw [max_eq_left hgt.le, Fin.le_def]; dsimp; omega))
          ((Finset.mem_filter.mp x.property).2 (by have : y.val.val < x.val.val := hgt; omega))
    · intro c
      obtain ⟨⟨x, hx⟩, rfl⟩ := c.exists_rep
      let S : Finset (Fin (n - 1)) :=
        Θ.filter fun y ↦ ∃ hy : y ∈ Θ, G.connectedComponentMk ⟨y, hy⟩ =
          G.connectedComponentMk ⟨x, hx⟩
      have hSne : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hx, rfl⟩⟩
      let a := S.min' hSne
      obtain ⟨haΘ, _, hac⟩ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have haL : a ∈ L := by
        refine Finset.mem_filter.mpr ⟨haΘ, fun hpos hmem ↦ ?_⟩
        let a' : Fin (n - 1) := ⟨a.val - 1, by omega⟩
        have hadj : G.Adj ⟨a', hmem⟩ ⟨a, haΘ⟩ :=
          (typeADynkinGraph_adj a' a).mpr (Or.inl (by dsimp [a']; omega))
        have hle : a.val ≤ a.val - 1 := Finset.min'_le S a' (Finset.mem_filter.mpr
          ⟨hmem, hmem, (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hac⟩)
        omega
      exact ⟨⟨a, haL⟩, hac⟩
  rw [typeADynkinComponents_def, ← Nat.card_congr (Equiv.ofBijective φ hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of connected components of the induced type-`A_{n-1}` Dynkin subdiagram on `Θ`
equals the number of right endpoints of maximal contiguous intervals in `Θ`. -/
theorem typeADynkinComponents_eq_card_rightEndpoints {n : ℕ} (Θ : Finset (Fin (n - 1))) :
    typeADynkinComponents Θ =
      (Θ.filter fun i : Fin (n - 1) ↦
        ∀ h : i.val + 1 < n - 1, ⟨i.val + 1, h⟩ ∉ Θ).card := by
  classical
  rw [typeADynkinComponents_eq_card_leftEndpoints]
  have hL := Finset.card_filter_add_card_filter_not (s := Θ)
    (fun i : Fin (n - 1) ↦ ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Θ)
  have hR := Finset.card_filter_add_card_filter_not (s := Θ)
    (fun i : Fin (n - 1) ↦ ∀ h : i.val + 1 < n - 1, ⟨i.val + 1, h⟩ ∉ Θ)
  have hbij : (Θ.filter fun i : Fin (n - 1) ↦
      ¬ ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Θ).card =
      (Θ.filter fun i : Fin (n - 1) ↦
        ¬ ∀ h : i.val + 1 < n - 1, ⟨i.val + 1, h⟩ ∉ Θ).card := by
    refine Finset.card_bij (fun i _ ↦ (⟨i.val - 1, by omega⟩ : Fin (n - 1))) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiΘ, hnot⟩ := Finset.mem_filter.mp hi
      push Not at hnot
      obtain ⟨hpos, hmem⟩ := hnot
      refine Finset.mem_filter.mpr ⟨hmem, fun hforall ↦ ?_⟩
      have hsucc : (⟨(⟨i.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by dsimp; omega⟩ :
          Fin (n - 1)) = i := Fin.ext (by dsimp; omega)
      exact hforall (by dsimp; omega) (hsucc ▸ hiΘ)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : 0 < i₁.val := by
        have := (Finset.mem_filter.mp hi₁).2; push Not at this; exact this.1
      have h2 : 0 < i₂.val := by
        have := (Finset.mem_filter.mp hi₂).2; push Not at this; exact this.1
      have hv := congrArg Fin.val heq; dsimp at hv
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨hjΘ, hnot⟩ := Finset.mem_filter.mp hj
      push Not at hnot
      obtain ⟨hlt, hmem⟩ := hnot
      refine ⟨⟨j.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨hmem, fun hforall ↦ ?_⟩,
        Fin.ext (by dsimp)⟩
      have hpred : (⟨(⟨j.val + 1, hlt⟩ : Fin (n - 1)).val - 1, by dsimp; omega⟩ :
          Fin (n - 1)) = j := Fin.ext (by dsimp)
      exact hforall (by dsimp; omega) (hpred ▸ hjΘ)
  omega

@[simp, grind =]
theorem typeADynkinComponents_empty {n : ℕ} :
    typeADynkinComponents (n := n) ∅ = 0 := by
  rw [typeADynkinComponents_eq_card_leftEndpoints]; simp

/-- The full type-`A_{n-1}` Dynkin diagram is connected for `1 < n`. -/
theorem typeADynkinComponents_univ {n : ℕ} (hn : 1 < n) :
    typeADynkinComponents (n := n) Finset.univ = 1 := by
  rw [typeADynkinComponents_eq_card_leftEndpoints]
  have hfilt : (Finset.univ.filter fun i : Fin (n - 1) ↦
      ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ (Finset.univ : Finset (Fin (n - 1)))) =
      {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h ↦ by by_contra hne; exact h (Nat.pos_of_ne_zero hne) trivial, fun h _ ↦ by omega⟩
  rw [hfilt, Finset.card_singleton]

/-- Inserting a new maximum vertex `k` into `Δ` increases the number of connected components by `1`
if `k` has no left neighbor in `Δ`, and by `0` otherwise. -/
theorem typeADynkinComponents_insert_of_gt {n : ℕ} {Δ : Finset (Fin (n - 1))} {k : Fin (n - 1)}
    (hk : ∀ i ∈ Δ, i < k) :
    typeADynkinComponents (insert k Δ) =
      typeADynkinComponents Δ +
        if ∀ h : 0 < k.val, ⟨k.val - 1, by omega⟩ ∉ Δ then 1 else 0 := by
  rw [typeADynkinComponents_eq_card_leftEndpoints, typeADynkinComponents_eq_card_leftEndpoints]
  have hknot : k ∉ Δ := fun h ↦ (hk k h).false
  have hpred_ne : ∀ (i : Fin (n - 1)), i ∈ Δ → ∀ h : 0 < i.val,
      (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ k := fun i hi _ heq ↦ by
    have hlt : i.val < k.val := hk i hi
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hpred_k_ne : ∀ h : 0 < k.val, (⟨k.val - 1, by omega⟩ : Fin (n - 1)) ≠ k := fun _ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hfilt_Δ : (Δ.filter fun i : Fin (n - 1) ↦
      ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ insert k Δ) =
      (Δ.filter fun i : Fin (n - 1) ↦ ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Δ) :=
    Finset.filter_congr fun i hi ↦ forall_congr' fun hpos ↦ by
      simp [Finset.mem_insert, hpred_ne i hi hpos]
  rw [Finset.filter_insert]
  have hcond : (∀ h : 0 < k.val, ⟨k.val - 1, by omega⟩ ∉ insert k Δ) ↔
      (∀ h : 0 < k.val, ⟨k.val - 1, by omega⟩ ∉ Δ) :=
    forall_congr' fun hpos ↦ by simp [Finset.mem_insert, hpred_k_ne hpos]
  by_cases hc : ∀ h : 0 < k.val, ⟨k.val - 1, by omega⟩ ∉ Δ
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hfilt_Δ, Finset.card_insert_of_notMem]
    exact fun hmem ↦ hknot (Finset.mem_filter.mp hmem).1
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, hfilt_Δ, add_zero]

/-- The index set `{(i, j) | i < j} \ {(n - 3, n - 2)}` of length-2 simple-reflection pairs
`s i * s j` in `S_n`. -/
def typeALengthTwoCycleIndex (n : ℕ) : Finset (Fin (n - 1) × Fin (n - 1)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ¬ (p.1.val + 2 = n - 1 ∧ p.2.val + 1 = n - 1)

theorem typeALengthTwoCycleIndex_def (n : ℕ) :
    typeALengthTwoCycleIndex n =
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ¬ (p.1.val + 2 = n - 1 ∧ p.2.val + 1 = n - 1) := rfl

@[simp, grind =]
theorem mem_typeALengthTwoCycleIndex_iff {n : ℕ} (p : Fin (n - 1) × Fin (n - 1)) :
    p ∈ typeALengthTwoCycleIndex n ↔
      p.1 < p.2 ∧ ¬ (p.1.val + 2 = n - 1 ∧ p.2.val + 1 = n - 1) := by
  simp [typeALengthTwoCycleIndex]

/-- Positivity bound guarding the subtraction in `card_typeALengthTwoCycleIndex_isMinimalCosetRep`:
for `3 ≤ n` and any `Θ : Finset (Fin (n - 1))`,
`1 ≤ (n - Θ.card - 1).choose 2 + typeADynkinComponents Θ`. -/
theorem one_le_choose_add_typeADynkinComponents {n : ℕ} (hn : 3 ≤ n)
    (Θ : Finset (Fin (n - 1))) :
    1 ≤ (n - Θ.card - 1).choose 2 + typeADynkinComponents Θ := by
  by_cases hne : Θ.Nonempty
  · rw [typeADynkinComponents_eq_card_leftEndpoints]
    have hmin : Θ.min' hne ∈ Θ.filter fun i : Fin (n - 1) ↦
        ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Θ := by
      refine Finset.mem_filter.mpr ⟨Finset.min'_mem Θ hne, fun hpos hmem ↦ ?_⟩
      have hle : (Θ.min' hne).val ≤ (Θ.min' hne).val - 1 := Finset.min'_le Θ _ hmem
      omega
    have hpos : 1 ≤ (Θ.filter fun i : Fin (n - 1) ↦
        ∀ h : 0 < i.val, ⟨i.val - 1, by omega⟩ ∉ Θ).card := Finset.card_pos.mpr ⟨_, hmin⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.sub_zero,
      typeADynkinComponents_empty, add_zero]
    exact Nat.choose_le_choose 2 (show 2 ≤ n - 1 by omega)

private lemma card_pairs_lt_notMem {n : ℕ} (Θ : Finset (Fin (n - 1))) :
    (Finset.univ.filter fun p : Fin (n - 1) × Fin (n - 1) ↦
      p.1 < p.2 ∧ p.1 ∉ Θ ∧ p.2 ∉ Θ).card = (n - Θ.card - 1).choose 2 := by
  have hcomp : Θᶜ.card = n - Θ.card - 1 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  rw [← hcomp, ← Finset.card_powersetCard 2 Θᶜ]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin (n - 1)))) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hlt, h1, h2⟩ := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, Finset.card_pair hlt.ne⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_compl.mpr h1
    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_compl.mpr h2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2.1
    have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2.1
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin (n - 1))) := heq ▸ Finset.mem_insert_self _ _
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin (n - 1))) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact absurd (h11.trans h21.symm) h1.ne
    · exact Prod.ext h11 h22
    · rw [h12, h21] at h1; exact absurd h1 (lt_asymm h2)
    · exact absurd (h12.trans h22.symm) h1.ne
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    have ha : a ∉ Θ := Finset.mem_compl.mp (hs.1 (Finset.mem_insert_self _ _))
    have hb : b ∉ Θ :=
      Finset.mem_compl.mp (hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ha, hb⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hb, ha⟩, Finset.pair_comm b a⟩

private lemma card_adj_cycleIndex_eq_rightEndpoints {n : ℕ} (Θ : Finset (Fin (n - 1))) :
    ((typeALengthTwoCycleIndex n).filter fun p ↦
        p.1 ∈ Θ ∧ p.1.val + 1 = p.2.val ∧ p.2 ∉ Θ).card =
      ((Θ.filter fun i : Fin (n - 1) ↦
        ∀ h : i.val + 1 < n - 1, ⟨i.val + 1, h⟩ ∉ Θ).filter fun i ↦ i.val + 2 < n - 1).card := by
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpI, h1, hadj, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hlast⟩ := (mem_typeALengthTwoCycleIndex_iff p).mp hpI
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, fun hlt' ↦ ?_⟩, ?_⟩
    · have : (⟨p.1.val + 1, hlt'⟩ : Fin (n - 1)) = p.2 := Fin.ext hadj
      rwa [this]
    · by_contra hge; exact hlast ⟨by omega, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1.val + 1 = p₁.2.val := (Finset.mem_filter.mp hp₁).2.2.1
    have h2 : p₂.1.val + 1 = p₂.2.val := (Finset.mem_filter.mp hp₂).2.2.1
    exact Prod.ext heq (Fin.ext (by rw [← h1, ← h2, heq]))
  · intro i hi
    obtain ⟨hiR, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiΘ, hinot⟩ := Finset.mem_filter.mp hiR
    let j : Fin (n - 1) := ⟨i.val + 1, by omega⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hiΘ, rfl, hinot (by omega)⟩, rfl⟩
    rw [mem_typeALengthTwoCycleIndex_iff]
    exact ⟨Fin.lt_def.mpr (by dsimp [j]; omega), fun ⟨h1, _⟩ ↦ by dsimp [j] at h1; omega⟩

/-- Exact counting identity for length-2 minimal coset representatives in
`typeALengthTwoCycleIndex`: for `3 ≤ n` and any `Θ : Finset (Fin (n - 1))`, the number of pairs
`(i, j) ∈ typeALengthTwoCycleIndex n` such that `s i * s j` is a minimal coset representative
for `Θ` equals `(n - Θ.card - 1).choose 2 + typeADynkinComponents Θ - 1`. -/
theorem card_typeALengthTwoCycleIndex_isMinimalCosetRep {n : ℕ} (hn : 3 ≤ n)
    (Θ : Finset (Fin (n - 1)))
    [DecidablePred fun p : Fin (n - 1) × Fin (n - 1) ↦
      (permCoxeterSystem n).IsMinimalCosetRep (Θ : Set (Fin (n - 1)))
        ((permCoxeterSystem n).simple p.1 * (permCoxeterSystem n).simple p.2)] :
    ((typeALengthTwoCycleIndex n).filter fun p ↦
        (permCoxeterSystem n).IsMinimalCosetRep (Θ : Set (Fin (n - 1)))
          ((permCoxeterSystem n).simple p.1 * (permCoxeterSystem n).simple p.2)).card =
      (n - Θ.card - 1).choose 2 + typeADynkinComponents Θ - 1 := by
  classical
  let pLast : Fin (n - 1) × Fin (n - 1) := (⟨n - 1 - 2, by omega⟩, ⟨n - 1 - 1, by omega⟩)
  let A : Finset (Fin (n - 1) × Fin (n - 1)) :=
    (typeALengthTwoCycleIndex n).filter fun p ↦ p.1 ∉ Θ ∧ p.2 ∉ Θ
  let B : Finset (Fin (n - 1) × Fin (n - 1)) :=
    (typeALengthTwoCycleIndex n).filter fun p ↦ p.1 ∈ Θ ∧ p.1.val + 1 = p.2.val ∧ p.2 ∉ Θ
  have hsplit : ((typeALengthTwoCycleIndex n).filter fun p ↦
      (permCoxeterSystem n).IsMinimalCosetRep (Θ : Set (Fin (n - 1)))
        ((permCoxeterSystem n).simple p.1 * (permCoxeterSystem n).simple p.2)) = A ∪ B := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_union, A, B, mem_typeALengthTwoCycleIndex_iff]
    constructor
    · rintro ⟨⟨hij, hlast⟩, hmin⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt (show i.val < j.val from hij)) with hgap | hadj
      · have hcond := (Equiv.Perm.isMinimalCosetRep_simple_mul_simple_of_add_one_lt
          (Θ : Set (Fin (n - 1))) hgap).mp hmin
        exact Or.inl ⟨⟨hij, hlast⟩, hcond.1, hcond.2⟩
      · have hjlt : i.val + 1 < n - 1 := by omega
        have hj : j = ⟨i.val + 1, hjlt⟩ := Fin.ext hadj.symm
        rw [hj] at hmin ⊢
        have hcond := (Equiv.Perm.isMinimalCosetRep_simple_mul_simple_succ
          (Θ : Set (Fin (n - 1))) hjlt).mp hmin
        by_cases hi : i ∈ Θ
        · exact Or.inr ⟨⟨hj ▸ hij, hj ▸ hlast⟩, hi, rfl, hcond⟩
        · exact Or.inl ⟨⟨hj ▸ hij, hj ▸ hlast⟩, hi, hcond⟩
    · rintro (⟨⟨hij, hlast⟩, hi, hj⟩ | ⟨⟨hij, hlast⟩, hi, hadj, hj⟩)
      · refine ⟨⟨hij, hlast⟩, ?_⟩
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt (show i.val < j.val from hij)) with hgap | hadj
        · exact (Equiv.Perm.isMinimalCosetRep_simple_mul_simple_of_add_one_lt
            (Θ : Set (Fin (n - 1))) hgap).mpr ⟨hi, hj⟩
        · have hjlt : i.val + 1 < n - 1 := by omega
          have hjeq : j = ⟨i.val + 1, hjlt⟩ := Fin.ext hadj.symm
          rw [hjeq] at hj ⊢
          exact (Equiv.Perm.isMinimalCosetRep_simple_mul_simple_succ
            (Θ : Set (Fin (n - 1))) hjlt).mpr hj
      · refine ⟨⟨hij, hlast⟩, ?_⟩
        have hjlt : i.val + 1 < n - 1 := by omega
        have hjeq : j = ⟨i.val + 1, hjlt⟩ := Fin.ext hadj.symm
        rw [hjeq] at hj ⊢
        exact (Equiv.Perm.isMinimalCosetRep_simple_mul_simple_succ
          (Θ : Set (Fin (n - 1))) hjlt).mpr hj
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hpA hpB ↦
    (Finset.mem_filter.mp hpA).2.1 (Finset.mem_filter.mp hpB).2.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  let A₀ : Finset (Fin (n - 1) × Fin (n - 1)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ Θ ∧ p.2 ∉ Θ
  have hA_eq : A = A₀.erase pLast := by
    ext ⟨i, j⟩
    simp only [A, A₀, pLast, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_typeALengthTwoCycleIndex_iff, ne_eq, Prod.mk.injEq, Fin.ext_iff]
    exact ⟨fun ⟨⟨hij, hlast⟩, hi, hj⟩ ↦ ⟨fun ⟨h1, h2⟩ ↦ hlast ⟨by omega, by omega⟩, hij, hi, hj⟩,
      fun ⟨hne, hij, hi, hj⟩ ↦ ⟨⟨hij, fun ⟨h1, h2⟩ ↦ hne ⟨by omega, by omega⟩⟩, hi, hj⟩⟩
  have hA₀_card : A₀.card = (n - Θ.card - 1).choose 2 := card_pairs_lt_notMem Θ
  let R : Finset (Fin (n - 1)) := Θ.filter fun i ↦ ∀ h : i.val + 1 < n - 1, ⟨i.val + 1, h⟩ ∉ Θ
  have hR_card : R.card = typeADynkinComponents Θ :=
    (typeADynkinComponents_eq_card_rightEndpoints Θ).symm
  let R' : Finset (Fin (n - 1)) := R.filter fun i ↦ i.val + 2 < n - 1
  rw [hA_eq, card_adj_cycleIndex_eq_rightEndpoints Θ]
  change (A₀.erase pLast).card + R'.card = _
  by_cases htop : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) ∈ Θ
  · have hpLast_not : pLast ∉ A₀ := fun h ↦ (Finset.mem_filter.mp h).2.2.2 htop
    have hR'_eq : R' = R.erase ⟨n - 1 - 1, by omega⟩ := by
      ext i
      simp only [R', Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff]
      refine ⟨fun ⟨hiR, h2⟩ ↦ ⟨by omega, hiR⟩, fun ⟨hne, hiR⟩ ↦ ⟨hiR, ?_⟩⟩
      by_contra hge
      have hnot := (Finset.mem_filter.mp hiR).2 (by omega)
      have htop_eq : (⟨i.val + 1, by omega⟩ : Fin (n - 1)) = ⟨n - 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact hnot (htop_eq ▸ htop)
    have htopR : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) ∈ R :=
      Finset.mem_filter.mpr ⟨htop, fun h ↦ by dsimp at h; omega⟩
    have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨_, htopR⟩
    rw [Finset.erase_eq_of_notMem hpLast_not, hA₀_card, hR'_eq, Finset.card_erase_of_mem htopR,
      hR_card]
    omega
  · by_cases hmid : (⟨n - 1 - 2, by omega⟩ : Fin (n - 1)) ∈ Θ
    · have hpLast_not : pLast ∉ A₀ := fun h ↦ (Finset.mem_filter.mp h).2.2.1 hmid
      have hR'_eq : R' = R.erase ⟨n - 1 - 2, by omega⟩ := by
        ext i
        simp only [R', Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff]
        refine ⟨fun ⟨hiR, h2⟩ ↦ ⟨by omega, hiR⟩, fun ⟨hne, hiR⟩ ↦ ⟨hiR, ?_⟩⟩
        have hiΘ : i ∈ Θ := (Finset.mem_filter.mp hiR).1
        have hne_top : i.val ≠ n - 1 - 1 := fun hv ↦
          htop ((show i = ⟨n - 1 - 1, by omega⟩ from Fin.ext hv) ▸ hiΘ)
        omega
      have hmidR : (⟨n - 1 - 2, by omega⟩ : Fin (n - 1)) ∈ R := by
        refine Finset.mem_filter.mpr ⟨hmid, fun h ↦ ?_⟩
        have htop_eq : (⟨(⟨n - 1 - 2, by omega⟩ : Fin (n - 1)).val + 1, h⟩ : Fin (n - 1)) =
            ⟨n - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [htop_eq]
      have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨_, hmidR⟩
      rw [Finset.erase_eq_of_notMem hpLast_not, hA₀_card, hR'_eq, Finset.card_erase_of_mem hmidR,
        hR_card]
      omega
    · have hpLast_mem : pLast ∈ A₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [pLast]; omega),
          hmid, htop⟩
      have hR'_eq : R' = R := by
        ext i
        simp only [R', Finset.mem_filter, and_iff_left_iff_imp]
        intro hiR
        have hiΘ : i ∈ Θ := (Finset.mem_filter.mp hiR).1
        have hne1 : i.val ≠ n - 1 - 1 := fun hv ↦
          htop ((show i = ⟨n - 1 - 1, by omega⟩ from Fin.ext hv) ▸ hiΘ)
        have hne2 : i.val ≠ n - 1 - 2 := fun hv ↦
          hmid ((show i = ⟨n - 1 - 2, by omega⟩ from Fin.ext hv) ▸ hiΘ)
        omega
      have hA₀pos : 1 ≤ A₀.card := Finset.card_pos.mpr ⟨_, hpLast_mem⟩
      rw [Finset.card_erase_of_mem hpLast_mem, hA₀_card, hR'_eq, hR_card]
      rw [hA₀_card] at hA₀pos
      omega

end TauCeti

end TypeADynkinComponents

section Witnesses

namespace Equiv.Perm

/-- Concrete `[Nontrivial]` code spectrum witness in `S_5`: `s 2 * s 1 * s 3` has Lehmer code
`(0, 2, 0, 1, 0)`, code spectrum `[1, 1, 3]`, and Coxeter length `3`. -/
theorem codeSpectrum_witness_five :
    let w : Perm (Fin 5) :=
      (permCoxeterSystem 5).simple 2 * (permCoxeterSystem 5).simple 1 *
        (permCoxeterSystem 5).simple 3
    w.codeSpectrum = [1, 1, 3] ∧
      (w.lehmerCode 0 = 0 ∧ w.lehmerCode 1 = 2 ∧ w.lehmerCode 2 = 0 ∧
        w.lehmerCode 3 = 1 ∧ w.lehmerCode 4 = 0) ∧
      (permCoxeterSystem 5).length w = 3 := by
  dsimp only
  set w : Perm (Fin 5) :=
    (permCoxeterSystem 5).simple 2 * (permCoxeterSystem 5).simple 1 *
      (permCoxeterSystem 5).simple 3
  have hspec : w.codeSpectrum = [1, 1, 3] :=
    codeSpectrum_simple_succ_mul_simple_mul_simple (n := 5) (i := 1) (k := 3)
      (by decide) (by decide)
  have hlen : (permCoxeterSystem 5).length w = 3 :=
    permCoxeterSystem_length_simple_succ_mul_simple_mul_simple (n := 5) (i := 1) (k := 3)
      (by decide) (by decide)
  have h0 : w.lehmerCode 0 = 0 := by
    have := w.count_codeSpectrum 0; rw [hspec] at this; exact this.symm
  have h1 : w.lehmerCode 1 = 2 := by
    have := w.count_codeSpectrum 1; rw [hspec] at this; exact this.symm
  have h2 : w.lehmerCode 2 = 0 := by
    have := w.count_codeSpectrum 2; rw [hspec] at this; exact this.symm
  have h3 : w.lehmerCode 3 = 1 := by
    have := w.count_codeSpectrum 3; rw [hspec] at this; exact this.symm
  have h4 : w.lehmerCode 4 = 0 := w.lehmerCode_eq_zero_of_eq_sub_one rfl
  exact ⟨hspec, ⟨h0, h1, h2, h3, h4⟩, hlen⟩

end Equiv.Perm

namespace TauCeti

/-- Concrete `[Nontrivial]` witnesses for `typeADynkinComponents` and the length-2 counting
identity on `n = 4` (`Fin 3`): `{0, 2}` has `2` connected components (giving `1` minimal length-2
cycle-index pair), `{0, 1}` has `1` connected component, and `Finset.univ` has `1`. -/
theorem typeADynkinComponents_witness_four
    [DecidablePred fun p : Fin 3 × Fin 3 ↦
      (permCoxeterSystem 4).IsMinimalCosetRep (({0, 2} : Finset (Fin 3)) : Set (Fin 3))
        ((permCoxeterSystem 4).simple p.1 * (permCoxeterSystem 4).simple p.2)] :
    typeADynkinComponents (n := 4) ({0, 2} : Finset (Fin 3)) = 2 ∧
      typeADynkinComponents (n := 4) ({0, 1} : Finset (Fin 3)) = 1 ∧
      typeADynkinComponents (n := 4) (Finset.univ : Finset (Fin 3)) = 1 ∧
      ((typeALengthTwoCycleIndex 4).filter fun p ↦
        (permCoxeterSystem 4).IsMinimalCosetRep (({0, 2} : Finset (Fin 3)) : Set (Fin 3))
          ((permCoxeterSystem 4).simple p.1 * (permCoxeterSystem 4).simple p.2)).card = 1 := by
  have h2 : typeADynkinComponents (n := 4) ({0, 2} : Finset (Fin 3)) = 2 := by
    rw [typeADynkinComponents_eq_card_leftEndpoints]; decide
  have h1 : typeADynkinComponents (n := 4) ({0, 1} : Finset (Fin 3)) = 1 := by
    rw [typeADynkinComponents_eq_card_leftEndpoints]; decide
  have hcard : ((typeALengthTwoCycleIndex 4).filter fun p ↦
      (permCoxeterSystem 4).IsMinimalCosetRep (({0, 2} : Finset (Fin 3)) : Set (Fin 3))
        ((permCoxeterSystem 4).simple p.1 * (permCoxeterSystem 4).simple p.2)).card = 1 := by
    rw [card_typeALengthTwoCycleIndex_isMinimalCosetRep (n := 4) (by omega)
      ({0, 2} : Finset (Fin 3)), h2]
    decide
  exact ⟨h2, h1, typeADynkinComponents_univ (by omega), hcard⟩

end TauCeti

end Witnesses
