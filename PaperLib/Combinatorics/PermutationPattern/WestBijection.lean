module

public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.Enumerative.Krattenthaler

import Mathlib.Data.Finset.Sort

/-!
# West's Generating-Tree Bijection Between 123- and 132-Avoiding Permutations

Develops Julian West's generating-tree framework for pattern avoidance (`IsActiveSite`,
`activeSites`, `activeSiteCountFor`, smallest-element restrictions `restrictSmallest`, and the
generating-tree signature `westSignature`), explicit active-site characterizations on
`123`-avoiding and `132`-avoiding permutations of `Fin n`, West's signature-preserving bijection
`Equiv.Perm.westBijection` between `123`-avoiding and `132`-avoiding permutations, and the
resulting Catalan enumeration `Equiv.Perm.card_avoidsPattern_perm132_eq_catalan`.

## Main declarations

- `Equiv.Perm.IsActiveSite`, `Equiv.Perm.activeSites`, `Equiv.Perm.activeSiteCountFor`: active
  insertion sites for a pattern `π` on `Equiv.Perm (Fin n)`.
- `Equiv.Perm.restrictSmallest`, `Equiv.Perm.westSignature`: iterated maximum-deletion
  restrictions and West's length-`(n - 1)` signature of active-site counts.
- `Equiv.Perm.activeSites_perm123_revPerm`,
  `Equiv.Perm.mem_activeSites_perm123_of_apply_zero_ne_last`,
  `Equiv.Perm.mem_activeSites_perm123_of_apply_zero_eq_last`,
  `Equiv.Perm.activeSiteCountFor_perm123_insertMax`,
  `Equiv.Perm.image_activeSiteCountFor_perm123_insertMax`: active-site and generating-tree
  structure for `123`-avoiding permutations.
- `Equiv.Perm.mem_activeSites_perm132_iff`, `Equiv.Perm.mem_activeSites_perm132_succ_iff`,
  `Equiv.Perm.activeSiteCountFor_perm132_insertMax`,
  `Equiv.Perm.activeSiteCountFor_perm132_insertMax_orderEmbOfFin`,
  `Equiv.Perm.image_activeSiteCountFor_perm132_insertMax`: prefix and generating-tree structure for
  `132`-avoiding permutations.
- `Equiv.Perm.westSignature_perm123_injOn`, `Equiv.Perm.westSignature_perm132_injOn`,
  `Equiv.Perm.IsWestSignature`, `Equiv.Perm.isWestSignature_iff_getElem`,
  `Equiv.Perm.mem_image_westSignature_iff`, `Equiv.Perm.mem_image_westSignature_perm123_iff`,
  `Equiv.Perm.mem_image_westSignature_perm132_iff`,
  `Equiv.Perm.image_westSignature_perm123_eq_perm132`, `Equiv.Perm.westBijection`,
  `Equiv.Perm.westSignature_westBijection`, `Equiv.Perm.eq_westBijection_of_westSignature`,
  `Equiv.Perm.westBijection_unique`, `Equiv.Perm.card_avoidsPattern_perm132_eq_catalan`:
  injectivity, explicit signature characterization, shared signature image, West's unique
  signature-preserving bijection, and Catalan enumeration of `132`-avoiding permutations.

## References

* Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, Owen Zhang, *On a conjecture on
  pattern-avoiding machines*, arXiv:2308.09344 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

open PatternPerm

section ActiveSitesAndRestrictions

/-- Position `j : Fin (n + 1)` is an active insertion site of `ω : Perm (Fin n)` with respect to
pattern `π` if inserting `Fin.last n` at index `j` produces a `π`-avoiding permutation. -/
def IsActiveSite (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) (j : Fin (n + 1)) : Prop :=
  (insertMax ω j).AvoidsPattern π

/-- Computable decidability of `IsActiveSite`. -/
instance instDecidableIsActiveSite (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n))
    (j : Fin (n + 1)) : Decidable (IsActiveSite π ω j) :=
  inferInstanceAs (Decidable ((insertMax ω j).AvoidsPattern π))

theorem isActiveSite_def (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) (j : Fin (n + 1)) :
    IsActiveSite π ω j ↔ (insertMax ω j).AvoidsPattern π := Iff.rfl

/-- The finset of active insertion sites of `ω : Perm (Fin n)` for pattern `π`. -/
def activeSites (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (IsActiveSite π ω)

/-- The number of active insertion sites of `ω : Perm (Fin n)` for pattern `π`. -/
def activeSiteCountFor (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : ℕ :=
  (activeSites π ω).card

theorem activeSiteCountFor_def (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    activeSiteCountFor π ω = (activeSites π ω).card := rfl

@[simp, grind =] theorem mem_activeSites (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n))
    (j : Fin (n + 1)) : j ∈ activeSites π ω ↔ IsActiveSite π ω j := by
  simp [activeSites]

theorem activeSiteCountFor_le (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    activeSiteCountFor π ω ≤ n + 1 :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (n + 1))

theorem activeSites_fin0 (π : PatternPerm) (ω : Perm (Fin 0)) (hπ : 1 < π.size) :
    activeSites π ω = Finset.univ := by
  ext j; simp only [mem_activeSites, isActiveSite_def, Finset.mem_univ, iff_true]
  exact avoidsPattern_of_lt _ hπ

theorem activeSiteCountFor_fin0 (π : PatternPerm) (ω : Perm (Fin 0)) (hπ : 1 < π.size) :
    activeSiteCountFor π ω = 1 := by
  rw [activeSiteCountFor_def, activeSites_fin0 π ω hπ, Finset.card_univ, Fintype.card_fin]

theorem activeSites_fin1 (π : PatternPerm) (ω : Perm (Fin 1)) (hπ : 2 < π.size) :
    activeSites π ω = Finset.univ := by
  ext j; simp only [mem_activeSites, isActiveSite_def, Finset.mem_univ, iff_true]
  exact avoidsPattern_of_lt _ hπ

theorem activeSiteCountFor_fin1 (π : PatternPerm) (ω : Perm (Fin 1)) (hπ : 2 < π.size) :
    activeSiteCountFor π ω = 2 := by
  rw [activeSiteCountFor_def, activeSites_fin1 π ω hπ, Finset.card_univ, Fintype.card_fin]

/-- Restrict `ω : Perm (Fin n)` to its `k` smallest values `{0, ..., k - 1}` (for `k ≤ n`) by
iterating `deleteMax` `n - k` times. -/
def restrictSmallest : {n : ℕ} → (k : ℕ) → k ≤ n → Perm (Fin n) → Perm (Fin k)
  | 0, k, hk, ω => Nat.eq_zero_of_le_zero hk ▸ ω
  | n + 1, k, hk, ω =>
    if h : k = n + 1 then
      h ▸ ω
    else
      restrictSmallest k (by omega) (deleteMax ω)

@[simp, grind =] theorem restrictSmallest_self {n : ℕ} (ω : Perm (Fin n)) :
    restrictSmallest n le_rfl ω = ω := by
  cases n <;> simp [restrictSmallest]

@[simp, grind =] theorem restrictSmallest_deleteMax {n k : ℕ} (hk : k ≤ n)
    (ω : Perm (Fin (n + 1))) :
    restrictSmallest k hk (deleteMax ω) = restrictSmallest k (by omega) ω := by
  conv_rhs => unfold restrictSmallest
  rw [dite_eq_right (fun h : k = n + 1 ↦ by omega)]

@[simp, grind =] theorem restrictSmallest_insertMax {n k : ℕ} (hk : k ≤ n) (ω : Perm (Fin n))
    (j : Fin (n + 1)) :
    restrictSmallest k (by omega) (insertMax ω j) = restrictSmallest k hk ω := by
  rw [← restrictSmallest_deleteMax hk (insertMax ω j), deleteMax_insertMax]

@[simp, grind =] theorem restrictSmallest_succ_self {n : ℕ} (ω : Perm (Fin (n + 1))) :
    restrictSmallest n (Nat.le_succ n) ω = deleteMax ω := by
  rw [← restrictSmallest_deleteMax le_rfl ω, restrictSmallest_self]

/-- Deleting the maximum element preserves avoidance of any pattern `π`. -/
theorem AvoidsPattern.deleteMax {π : PatternPerm} {n : ℕ} {u : Perm (Fin (n + 1))}
    (hu : u.AvoidsPattern π) : (Equiv.Perm.deleteMax u).AvoidsPattern π := by
  rw [avoidsPattern_iff, containsPattern_iff_exists_orderEmbedding] at hu ⊢
  rintro ⟨e, hiso⟩
  let m := u.symm (Fin.last n)
  refine hu ⟨e.trans (Fin.succAboveOrderEmb m), fun i j ↦ ?_⟩
  change (u (m.succAbove (e i))).val < (u (m.succAbove (e j))).val ↔ (π.perm i).val < (π.perm j).val
  rw [← castSucc_deleteMax, ← castSucc_deleteMax]
  exact hiso i j

/-- Restricting to the `k` smallest values preserves avoidance of any pattern `π`. -/
theorem AvoidsPattern.restrictSmallest {π : PatternPerm} {n k : ℕ} (hk : k ≤ n)
    {ω : Perm (Fin n)} (hω : ω.AvoidsPattern π) :
    (Equiv.Perm.restrictSmallest k hk ω).AvoidsPattern π := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [restrictSmallest_self] using hω
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; simpa only [restrictSmallest_self] using hω
    · rw [← restrictSmallest_deleteMax (by omega)]
      exact ih (by omega) hω.deleteMax

private lemma activeSiteCountFor_restrictSmallest_insertMax (π : PatternPerm) {n k k' : ℕ}
    (heq : k' = k) (hk : k ≤ n) (hk' : k' ≤ n + 1) (ω : Perm (Fin n)) (j : Fin (n + 1)) :
    activeSiteCountFor π (restrictSmallest k' hk' (insertMax ω j)) =
      activeSiteCountFor π (restrictSmallest k hk ω) := by
  subst heq
  rw [restrictSmallest_insertMax hk ω j]

/-- West's generating-tree signature of `ω : Perm (Fin n)` for pattern `π`: the length-`(n - 1)`
list of active-site counts on `restrictSmallest k _ ω` for `k = n, n - 1, ..., 2`. -/
def westSignature (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin (n - 1) ↦ activeSiteCountFor π (restrictSmallest (n - i.val) (by omega) ω)

@[simp, grind =] theorem length_westSignature (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    (westSignature π ω).length = n - 1 := List.length_ofFn

@[simp, grind =] theorem westSignature_zero (π : PatternPerm) (ω : Perm (Fin 0)) :
    westSignature π ω = [] := by simp [westSignature]

@[simp, grind =] theorem westSignature_one (π : PatternPerm) (ω : Perm (Fin 1)) :
    westSignature π ω = [] := by simp [westSignature]

@[simp, grind =] theorem westSignature_insertMax (π : PatternPerm) {n : ℕ}
    (ω : Perm (Fin (n + 1))) (j : Fin (n + 2)) :
    westSignature π (insertMax ω j) =
      activeSiteCountFor π (insertMax ω j) :: westSignature π ω := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_cons, length_westSignature] at hi₂
  cases i with
  | zero => simp [westSignature]
  | succ i =>
    simp only [westSignature, List.getElem_ofFn, List.getElem_cons_succ]
    exact activeSiteCountFor_restrictSmallest_insertMax
      π (by omega) (by omega) (by omega) ω j

theorem westSignature_succ (π : PatternPerm) {n : ℕ} (u : Perm (Fin (n + 2))) :
    westSignature π u = activeSiteCountFor π u :: westSignature π (deleteMax u) := by
  conv_lhs => rw [← insertMax_deleteMax u]
  rw [westSignature_insertMax, insertMax_deleteMax]

end ActiveSitesAndRestrictions

section Perm123ActiveSites

/-- Equivalence between `AvoidsPattern PatternPerm.perm123` and `Equiv.Perm.Avoids123`. -/
theorem avoidsPattern_perm123_iff_avoids123 {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm123 ↔ ω.Avoids123 := by
  rw [avoidsPattern_perm123_iff, avoids123_iff]
  exact ⟨fun h i j k hij hjk h1 ↦ lt_of_le_of_ne (not_lt.mp fun h2 ↦ h i j k hij hjk ⟨h1, h2⟩)
      (fun e ↦ hjk.ne (ω.injective e).symm),
    fun h i j k hij hjk ⟨h1, h2⟩ ↦ (h i j k hij hjk h1).not_gt h2⟩

private lemma ne_of_insertMax_lt_left {n : ℕ} {w : Perm (Fin n)} {j x y : Fin (n + 1)}
    (h : insertMax w j x < insertMax w j y) : x ≠ j := by
  intro hx; subst hx; rw [insertMax_apply_self] at h; exact not_lt_of_ge (Fin.le_last _) h

private lemma eq_of_fin_one {ω₁ ω₂ : Perm (Fin 1)} : ω₁ = ω₂ := Subsingleton.elim ω₁ ω₂

/-- For a `123`-avoiding permutation `ω`, site `j` is active iff `ω` is strictly decreasing on
all indices strictly preceding `j`. -/
theorem mem_activeSites_perm123_iff_strictAntiOn {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (j : Fin (n + 1)) :
    j ∈ activeSites PatternPerm.perm123 ω ↔ ∀ a b : Fin n, a < b → b.val < j.val → ω b < ω a := by
  rw [mem_activeSites, isActiveSite_def, avoidsPattern_perm123_iff]
  rw [avoidsPattern_perm123_iff] at hω
  constructor
  · intro hu a b hab hbj
    have hbj' : b.castSucc < j := Fin.lt_def.mpr hbj
    have hab' : j.succAbove a < j.succAbove b := Fin.succAbove_lt_succAbove_iff.mpr hab
    have hbj'' : j.succAbove b < j := by rwa [Fin.succAbove_of_castSucc_lt j b hbj']
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ hu (j.succAbove a) (j.succAbove b) j hab' hbj'' ?_)
      fun hEq ↦ hab.ne' (ω.injective hEq)
    simp only [insertMax_apply_succAbove, insertMax_apply_self, Fin.castSucc_lt_castSucc_iff]
    exact ⟨hlt, Fin.castSucc_lt_last _⟩
  · intro hanti p q r hpq hqr ⟨hpq', hqr'⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt_left hpq')
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt_left hqr')
    have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp hpq
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hpq'
    by_cases hrj : r = j
    · subst hrj
      have hbj : b.castSucc < r := by
        by_contra hle
        rw [Fin.succAbove_of_le_castSucc r b (not_lt.mp hle)] at hqr
        exact not_lt.mpr (not_lt.mp hle) (Fin.castSucc_lt_succ.trans hqr)
      exact (hanti a b hab hbj).not_gt hpq'
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hrj
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hqr'
      exact hω a b c hab (Fin.succAbove_lt_succAbove_iff.mp hqr) ⟨hpq', hqr'⟩

/-- Every insertion site of `Fin.revPerm` is active for `perm123`. -/
theorem activeSites_perm123_revPerm (n : ℕ) :
    activeSites PatternPerm.perm123 (Fin.revPerm (n := n)) = Finset.univ := by
  have hrev : (Fin.revPerm (n := n)).AvoidsPattern PatternPerm.perm123 :=
    (avoidsPattern_perm123_iff_avoids123 _).mpr (avoids123_revPerm n)
  ext j; simp only [mem_activeSites_perm123_iff_strictAntiOn hrev, Finset.mem_univ, iff_true]
  intro a b hab _; simp [Fin.rev_lt_rev.mpr hab]

/-- `Fin.revPerm : Perm (Fin n)` has `n + 1` active sites for `perm123`. -/
theorem activeSiteCountFor_perm123_revPerm (n : ℕ) :
    activeSiteCountFor PatternPerm.perm123 (Fin.revPerm (n := n)) = n + 1 := by
  rw [activeSiteCountFor_def, activeSites_perm123_revPerm, Finset.card_univ, Fintype.card_fin]

/-- When `ω : Perm (Fin (m + 1))` avoids `123` and `ω 0 ≠ Fin.last m`, the active sites for
`perm123` are `{j | j.val ≤ (ω.symm (Fin.last m)).val}`. -/
theorem mem_activeSites_perm123_of_apply_zero_ne_last {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (h0 : ω 0 ≠ Fin.last m) (j : Fin (m + 2)) :
    j ∈ activeSites PatternPerm.perm123 ω ↔ j.val ≤ (ω.symm (Fin.last m)).val := by
  rw [mem_activeSites_perm123_iff_strictAntiOn hω]
  let p := ω.symm (Fin.last m)
  have hp_ne : p ≠ 0 := fun hp ↦ h0 (by rw [← hp]; simp [p])
  have hp_pos : 0 < p.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hp_ne)
  rw [avoidsPattern_perm123_iff] at hω
  constructor
  · intro hanti
    by_contra! hgt
    have h0lt : ω 0 < ω p := by
      rw [Equiv.apply_symm_apply]
      exact lt_of_le_of_ne (Fin.le_last _) h0
    exact (hanti 0 p (Fin.lt_def.mpr hp_pos) hgt).not_gt h0lt
  · intro hle a b hab hbj
    have hbp : b < p := Fin.lt_def.mpr (by omega)
    have hbp_val : ω b < ω p := by
      rw [Equiv.apply_symm_apply]
      exact lt_of_le_of_ne (Fin.le_last _) fun h ↦ hbp.ne (ω.injective (h.trans (by simp [p])))
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ hω a b p hab hbp ⟨hlt, hbp_val⟩)
      fun hEq ↦ hab.ne' (ω.injective hEq)

/-- When `ω : Perm (Fin (m + 1))` avoids `123` and `ω 0 ≠ Fin.last m`, the active-site count for
`perm123` is `(ω.symm (Fin.last m)).val + 1`. -/
theorem activeSiteCountFor_perm123_of_apply_zero_ne_last {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (h0 : ω 0 ≠ Fin.last m) :
    activeSiteCountFor PatternPerm.perm123 ω = (ω.symm (Fin.last m)).val + 1 := by
  let p := ω.symm (Fin.last m)
  rw [activeSiteCountFor_def]
  have hsub : activeSites PatternPerm.perm123 ω =
      Finset.univ.filter fun j : Fin (m + 2) ↦ j.val ≤ p.val := by
    ext j; simp [mem_activeSites_perm123_of_apply_zero_ne_last hω h0, p]
  rw [hsub]
  refine (Finset.card_bij (fun j hj ↦ (⟨j.val, by
        have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (p.val + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun k _ ↦ ?_)).trans
    (Finset.card_fin _)
  exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩

/-- When `ω : Perm (Fin (m + 1))` avoids `123` and `ω 0 = Fin.last m`, the active sites for
`perm123` are `0` together with the successors of active sites of `deleteMax ω`. -/
theorem mem_activeSites_perm123_of_apply_zero_eq_last {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (h0 : ω 0 = Fin.last m) (j : Fin (m + 2)) :
    j ∈ activeSites PatternPerm.perm123 ω ↔
      j = 0 ∨ ∃ j' ∈ activeSites PatternPerm.perm123 (deleteMax ω), j = j'.succ := by
  have hp0 : ω.symm (Fin.last m) = 0 := (Equiv.symm_apply_eq ω).mpr h0.symm
  rw [mem_activeSites_perm123_iff_strictAntiOn hω]
  cases j using Fin.cases with
  | zero => simp
  | succ j' =>
    simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right',
      mem_activeSites_perm123_iff_strictAntiOn hω.deleteMax, Fin.val_succ]
    constructor
    · intro hanti a' b' hab' hbj'
      have hlt := hanti a'.succ b'.succ (Fin.succ_lt_succ_iff.mpr hab') (by simpa using hbj')
      rw [← Fin.castSucc_lt_castSucc_iff, castSucc_deleteMax, castSucc_deleteMax, hp0]
      simpa using hlt
    · intro hanti a b hab hbj
      cases a using Fin.cases with
      | zero =>
        rw [h0]
        exact lt_of_le_of_ne (Fin.le_last _) fun h ↦ hab.ne' (ω.injective (h.trans h0.symm))
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b' =>
          have hlt := hanti a' b' (Fin.succ_lt_succ_iff.mp hab) (by simpa using hbj)
          rw [← Fin.castSucc_lt_castSucc_iff, castSucc_deleteMax, castSucc_deleteMax, hp0] at hlt
          simpa using hlt

private def finSuccEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succ, Fin.succ_injective n⟩

/-- When `ω : Perm (Fin (m + 1))` avoids `123` and `ω 0 = Fin.last m`, the active-site count for
`perm123` equals `activeSiteCountFor perm123 (deleteMax ω) + 1`. -/
theorem activeSiteCountFor_perm123_of_apply_zero_eq_last {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (h0 : ω 0 = Fin.last m) :
    activeSiteCountFor PatternPerm.perm123 ω =
      activeSiteCountFor PatternPerm.perm123 (deleteMax ω) + 1 := by
  rw [activeSiteCountFor_def, activeSiteCountFor_def]
  have hsub : activeSites PatternPerm.perm123 ω =
      insert 0 ((activeSites PatternPerm.perm123 (deleteMax ω)).map (finSuccEmb (m + 1))) := by
    ext j; simp only [mem_activeSites_perm123_of_apply_zero_eq_last hω h0, Finset.mem_insert,
      Finset.mem_map, finSuccEmb, Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ h.imp id fun ⟨j', hj', heq⟩ ↦ ⟨j', hj', heq.symm⟩,
      fun h ↦ h.imp id fun ⟨j', hj', heq⟩ ↦ ⟨j', hj', heq.symm⟩⟩
  rw [hsub, Finset.card_insert_of_notMem (by simp [finSuccEmb]), Finset.card_map]

/-- For every `123`-avoiding `ω : Perm (Fin (m + 1))`, `activeSites perm123 ω` is the initial
segment `{j : Fin (m + 2) | j.val < activeSiteCountFor perm123 ω}`. -/
theorem activeSites_perm123_eq_filter_lt {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    activeSites PatternPerm.perm123 ω =
      Finset.univ.filter
        fun j : Fin (m + 2) ↦ j.val < activeSiteCountFor PatternPerm.perm123 ω := by
  induction m with
  | zero =>
    have h1 : ω = Fin.revPerm := eq_of_fin_one
    subst h1; rw [activeSites_perm123_revPerm, activeSiteCountFor_perm123_revPerm]
    ext j; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; exact j.isLt
  | succ m ih =>
    by_cases h0 : ω 0 = Fin.last (m + 1)
    · rw [activeSiteCountFor_perm123_of_apply_zero_eq_last hω h0]
      ext j; rw [mem_activeSites_perm123_of_apply_zero_eq_last hω h0]
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        rw [ih hω.deleteMax]
        simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right', Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right]
    · rw [activeSiteCountFor_perm123_of_apply_zero_ne_last hω h0]
      ext j; rw [mem_activeSites_perm123_of_apply_zero_ne_last hω h0, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; omega

/-- Every `123`-avoiding permutation of positive length has at least `2` active sites. -/
theorem two_le_activeSiteCountFor_perm123 {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    2 ≤ activeSiteCountFor PatternPerm.perm123 ω := by
  have h1_lt : 1 < m + 2 := by omega
  have h0 : (0 : Fin (m + 2)) ∈ activeSites PatternPerm.perm123 ω := by
    rw [mem_activeSites_perm123_iff_strictAntiOn hω]; intro _ _ _ hb; exact absurd hb (by simp)
  have h1 : (1 : Fin (m + 2)) ∈ activeSites PatternPerm.perm123 ω := by
    rw [mem_activeSites_perm123_iff_strictAntiOn hω]; intro a b hab hb
    have hb_lt : b.val < 1 := by simpa [Fin.val_one', Nat.mod_eq_of_lt h1_lt] using hb
    have ha : a.val < b.val := hab; omega
  have hne : (0 : Fin (m + 2)) ≠ 1 :=
    Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt h1_lt])
  have hsub : ({0, 1} : Finset (Fin (m + 2))) ⊆ activeSites PatternPerm.perm123 ω := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [activeSiteCountFor_def]
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- Exact generating-tree child label for `perm123` upon inserting `Fin.last (m + 1)` at an
active site `j`. -/
theorem activeSiteCountFor_perm123_insertMax {m : ℕ} {ω : Perm (Fin (m + 1))} {j : Fin (m + 2)}
    (hj : j ∈ activeSites PatternPerm.perm123 ω) :
    activeSiteCountFor PatternPerm.perm123 (insertMax ω j) =
      if j = 0 then activeSiteCountFor PatternPerm.perm123 ω + 1 else j.val + 1 := by
  have hu : (insertMax ω j).AvoidsPattern PatternPerm.perm123 := (mem_activeSites _ _ _).mp hj
  split_ifs with hj0
  · subst hj0
    rw [activeSiteCountFor_perm123_of_apply_zero_eq_last hu (insertMax_apply_self ω 0),
      deleteMax_insertMax]
  · have h0 : insertMax ω j 0 ≠ Fin.last (m + 1) := by
      intro h; exact hj0 ((insertMax ω j).injective (h.trans (insertMax_apply_self ω j).symm)).symm
    rw [activeSiteCountFor_perm123_of_apply_zero_ne_last hu h0, insertMax_symm_last]

/-- On `123`-avoiding `ω`, distinct active sites produce distinct child active-site counts. -/
theorem injOn_activeSiteCountFor_perm123_insertMax {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    Set.InjOn (fun j : Fin (m + 2) ↦ activeSiteCountFor PatternPerm.perm123 (insertMax ω j))
      (activeSites PatternPerm.perm123 ω) := by
  intro j₁ hj₁ j₂ hj₂ heq
  dsimp only at heq
  rw [activeSiteCountFor_perm123_insertMax hj₁, activeSiteCountFor_perm123_insertMax hj₂] at heq
  have hj₁_lt : j₁.val < activeSiteCountFor PatternPerm.perm123 ω := by
    rw [activeSites_perm123_eq_filter_lt hω] at hj₁; exact (Finset.mem_filter.mp hj₁).2
  have hj₂_lt : j₂.val < activeSiteCountFor PatternPerm.perm123 ω := by
    rw [activeSites_perm123_eq_filter_lt hω] at hj₂; exact (Finset.mem_filter.mp hj₂).2
  split_ifs at heq with h1 h2 h2
  · exact h1.trans h2.symm
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- The set of child labels of a `123`-avoiding permutation `ω` with `c` active sites is
precisely `Finset.Icc 2 (c + 1)`. -/
theorem image_activeSiteCountFor_perm123_insertMax {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    (activeSites PatternPerm.perm123 ω).image
        (fun j : Fin (m + 2) ↦ activeSiteCountFor PatternPerm.perm123 (insertMax ω j)) =
      Finset.Icc 2 (activeSiteCountFor PatternPerm.perm123 ω + 1) := by
  have hc_le := activeSiteCountFor_le PatternPerm.perm123 ω
  have h2_le := two_le_activeSiteCountFor_perm123 hω
  ext a; simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [activeSiteCountFor_perm123_insertMax hj]
    have hj_lt : j.val < activeSiteCountFor PatternPerm.perm123 ω := by
      rw [activeSites_perm123_eq_filter_lt hω] at hj; exact (Finset.mem_filter.mp hj).2
    split_ifs with hj0
    · omega
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
      omega
  · rintro ⟨ha2, hac⟩
    by_cases htop : a = activeSiteCountFor PatternPerm.perm123 ω + 1
    · have h0_mem : (0 : Fin (m + 2)) ∈ activeSites PatternPerm.perm123 ω := by
        rw [activeSites_perm123_eq_filter_lt hω, Finset.mem_filter]; simp; omega
      refine ⟨0, h0_mem, ?_⟩
      rw [activeSiteCountFor_perm123_insertMax h0_mem]; simp [htop]
    · let j : Fin (m + 2) := ⟨a - 1, by omega⟩
      have hj : j ∈ activeSites PatternPerm.perm123 ω := by
        rw [activeSites_perm123_eq_filter_lt hω, Finset.mem_filter]; simp [j]; omega
      refine ⟨j, hj, ?_⟩
      rw [activeSiteCountFor_perm123_insertMax hj,
        ite_eq_right_iff.mpr (fun h ↦ by simp [Fin.ext_iff, j] at h; omega)]
      dsimp [j]; omega

end Perm123ActiveSites

section Perm132ActiveSites

/-- For a `132`-avoiding permutation `ω : Perm (Fin n)`, site `j` is active iff the length-`j`
prefix of `ω` consists of the `j` largest values `{n - j, ..., n - 1}`. -/
theorem mem_activeSites_perm132_iff {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132) (j : Fin (n + 1)) :
    j ∈ activeSites PatternPerm.perm132 ω ↔ ∀ i : Fin n, i.val < j.val → n - j.val ≤ (ω i).val := by
  rw [mem_activeSites, isActiveSite_def, avoidsPattern_perm132_iff]
  rw [avoidsPattern_perm132_iff] at hω
  constructor
  · intro hu i hij
    let R : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ j.val ≤ a.val
    have hR_card : R.card = n - j.val := by
      refine (Finset.card_bij (fun a ha ↦
          (⟨a.val - j.val, by
            have := (Finset.mem_filter.mp ha).2; have := a.isLt; omega⟩ : Fin (n - j.val)))
        (fun _ _ ↦ Finset.mem_univ _) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun k _ ↦ ?_)).trans
        (Finset.card_fin _)
      · have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
        have hv : a₁.val - j.val = a₂.val - j.val := by simpa [Fin.ext_iff] using h
        exact Fin.ext (by omega)
      · exact ⟨⟨j.val + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    have himg : R.image ω ⊆ Finset.Iio (ω i) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      have hja : j.val ≤ a.val := (Finset.mem_filter.mp ha).2
      have hne : a ≠ i := Fin.ne_of_val_ne (Nat.ne_of_gt (lt_of_lt_of_le hij hja))
      rw [Finset.mem_Iio]
      refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) fun hEq ↦ hne (ω.injective hEq)
      have hij' : j.succAbove i < j := by
        rw [Fin.succAbove_of_castSucc_lt j i (Fin.lt_def.mpr hij)]; exact Fin.lt_def.mpr hij
      have hja' : j < j.succAbove a := by
        rw [Fin.succAbove_of_le_castSucc j a (Fin.le_iff_val_le_val.mpr hja)]
        exact Fin.lt_def.mpr (by simp; omega)
      refine hu (j.succAbove i) j (j.succAbove a) hij' hja' ?_
      simp only [insertMax_apply_succAbove, insertMax_apply_self, Fin.castSucc_lt_castSucc_iff]
      exact ⟨hlt, Fin.castSucc_lt_last _⟩
    have hle :=
      (Finset.card_image_of_injective R ω.injective).symm.trans_le (Finset.card_le_card himg)
    rw [hR_card, Fin.card_Iio] at hle; exact hle
  · intro hpref
    let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < j.val
    let T : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ n - j.val ≤ v.val
    have hL_card : L.card = j.val := by
      refine (Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun k _ ↦ ?_)).trans (Finset.card_fin _)
      exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
    have hT_card : T.card = j.val := by
      refine (Finset.card_bij (fun v hv ↦ (⟨v.val - (n - j.val), by
            have := (Finset.mem_filter.mp hv).2; have := v.isLt; omega⟩ : Fin j.val))
          (fun _ _ ↦ Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun k _ ↦ ?_)).trans
        (Finset.card_fin _)
      · have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
        have hv : v₁.val - (n - j.val) = v₂.val - (n - j.val) := by simpa [Fin.ext_iff] using h
        exact Fin.ext (by omega)
      · exact ⟨⟨(n - j.val) + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    have himg_eq : L.image ω = T := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref i (Finset.mem_filter.mp hi).2⟩)
      (by rw [Finset.card_image_of_injective L ω.injective, hL_card, hT_card])
    intro p q r hpq hqr ⟨hpr, hrq⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt_left hpr)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_insertMax_lt_left hrq)
    by_cases hqj : q = j
    · subst hqj
      have hi_lt : i.val < q.val := by
        by_contra hle
        rw [Fin.succAbove_of_le_castSucc q i (Fin.le_iff_val_le_val.mpr (not_lt.mp hle))] at hpq
        have hlt := Fin.lt_def.mp hpq; have hq_lt := q.isLt; simp at hlt; omega
      have hk_ge : q.val ≤ k.val := by
        by_contra hlt
        rw [Fin.succAbove_of_castSucc_lt q k (Fin.lt_def.mpr (not_le.mp hlt))] at hqr
        exact lt_asymm (Fin.lt_def.mpr (not_le.mp hlt)) hqr
      have hk_not_T : ω k ∉ T := by
        rw [← himg_eq, Finset.mem_image]; rintro ⟨i', hi', hEq⟩
        have := ω.injective hEq; have := (Finset.mem_filter.mp hi').2; omega
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk_not_T
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hpr
      have := hpref i hi_lt; omega
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hqj
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hpr hrq
      exact hω i b k (Fin.succAbove_lt_succAbove_iff.mp hpq)
        (Fin.succAbove_lt_succAbove_iff.mp hqr) ⟨hpr, hrq⟩

/-- Generating-tree step characterization for `perm132`: inserting `Fin.last (n + 1)` at `j`
into `u : Perm (Fin (n + 1))` preserves `132`-avoidance iff `j = 0` or `j = j'.succ` for an
active site `j'` of `deleteMax u` with `(u.symm (Fin.last n)).val ≤ j'.val`. -/
theorem mem_activeSites_perm132_succ_iff {n : ℕ} {u : Perm (Fin (n + 1))}
    (hu : u.AvoidsPattern PatternPerm.perm132) (j : Fin (n + 2)) :
    j ∈ activeSites PatternPerm.perm132 u ↔
      j = 0 ∨ ∃ j' ∈ activeSites PatternPerm.perm132 (deleteMax u),
        (u.symm (Fin.last n)).val ≤ j'.val ∧ j = j'.succ := by
  rw [mem_activeSites_perm132_iff hu]
  let posMax := u.symm (Fin.last n)
  cases j using Fin.cases with
  | zero => simp
  | succ j' =>
    simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj,
      mem_activeSites_perm132_iff hu.deleteMax, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    constructor
    · intro hpref
      have hpos_le : posMax.val ≤ j'.val := by
        by_contra! hlt
        let L : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.val ≤ j'.val
        let T : Finset (Fin (n + 1)) := Finset.univ.filter fun v : Fin (n + 1) ↦
          n - j'.val ≤ v.val ∧ v.val < n
        have hL_card : L.card = j'.val + 1 := by
          refine (Finset.card_bij
              (fun i hi ↦ (⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩ :
                Fin (j'.val + 1))) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun k _ ↦ ?_)).trans
            (Finset.card_fin _)
          exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext rfl⟩
        have hT_card : T.card = j'.val := by
          refine (Finset.card_bij (fun v hv ↦ (⟨v.val - (n - j'.val), by
              have := (Finset.mem_filter.mp hv).2; omega⟩ : Fin j'.val))
            (fun _ _ ↦ Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun k _ ↦ ?_)).trans
            (Finset.card_fin _)
          · have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
            have hv : v₁.val - (n - j'.val) = v₂.val - (n - j'.val) := by
              simpa [Fin.ext_iff] using h
            exact Fin.ext (by omega)
          · exact ⟨⟨(n - j'.val) + k.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
        have himg : L.image u ⊆ T := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          have hi_le := (Finset.mem_filter.mp hi).2
          have hi_ne : i ≠ posMax := fun h ↦ by subst h; omega
          have hui_lt : (u i).val < n := by
            have hne_last : u i ≠ Fin.last n :=
              fun h ↦ hi_ne (u.injective (h.trans (by simp [posMax])))
            have := (u i).isLt; have := Fin.val_ne_of_ne hne_last; simp at this; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref i (by omega), hui_lt⟩
        have hle :=
          (Finset.card_image_of_injective L u.injective).symm.trans_le (Finset.card_le_card himg)
        rw [hL_card, hT_card] at hle; omega
      refine ⟨j', fun a haj' ↦ ?_, hpos_le, rfl⟩
      have ha_lt : (posMax.succAbove a).val < j'.val + 1 := by
        by_cases h : a.castSucc < posMax
        · rw [Fin.succAbove_of_castSucc_lt posMax a h]; simp; omega
        · rw [Fin.succAbove_of_le_castSucc posMax a (not_lt.mp h)]; simp; omega
      have h1 := hpref (posMax.succAbove a) ha_lt
      have hcast : (deleteMax u a).val = ((deleteMax u a).castSucc).val := rfl
      rw [hcast, castSucc_deleteMax]
      exact h1
    · rintro ⟨j'₁, hpref, hpos_le, rfl⟩ i hij'
      by_cases hip : i = posMax
      · subst hip; simp [posMax]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hip
        have ha_lt : a.val < j'.val := by
          by_cases h : a.castSucc < posMax
          · rw [Fin.succAbove_of_castSucc_lt posMax a h] at hij'
            have hlt : a.val < posMax.val := h
            have hpos' : posMax.val ≤ j'.val := hpos_le
            have hij'' : a.val < j'.val + 1 := hij'
            omega
          · rw [Fin.succAbove_of_le_castSucc posMax a (not_lt.mp h)] at hij'
            exact Nat.lt_of_succ_lt_succ hij'
        have h1 := hpref a ha_lt
        have hcast : (deleteMax u a).val = ((deleteMax u a).castSucc).val := rfl
        rw [hcast, castSucc_deleteMax] at h1
        exact h1

/-- Every `132`-avoiding permutation of positive length has at least `2` active sites (`0` and
`Fin.last (m + 1)`). -/
theorem two_le_activeSiteCountFor_perm132 {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    2 ≤ activeSiteCountFor PatternPerm.perm132 ω := by
  have h0 : (0 : Fin (m + 2)) ∈ activeSites PatternPerm.perm132 ω := by
    rw [mem_activeSites_perm132_iff hω]; intro _ hi; exact absurd hi (by simp)
  have hlast : Fin.last (m + 1) ∈ activeSites PatternPerm.perm132 ω := by
    rw [mem_activeSites_perm132_iff hω]; intro _ _; simp
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  have hsub : ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))) ⊆
      activeSites PatternPerm.perm132 ω := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [activeSiteCountFor_def]
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- Exact generating-tree child label for `perm132` upon inserting `Fin.last (m + 1)` at an
active site `j`. -/
theorem activeSiteCountFor_perm132_insertMax {m : ℕ} {ω : Perm (Fin (m + 1))} {j : Fin (m + 2)}
    (hj : j ∈ activeSites PatternPerm.perm132 ω) :
    activeSiteCountFor PatternPerm.perm132 (insertMax ω j) =
      1 + ((activeSites PatternPerm.perm132 ω).filter
        fun s' : Fin (m + 2) ↦ j.val ≤ s'.val).card := by
  have hu : (insertMax ω j).AvoidsPattern PatternPerm.perm132 := (mem_activeSites _ _ _).mp hj
  rw [activeSiteCountFor_def]
  let S := (activeSites PatternPerm.perm132 ω).filter fun s' : Fin (m + 2) ↦ j.val ≤ s'.val
  have hsub : activeSites PatternPerm.perm132 (insertMax ω j) =
      insert 0 (S.map (finSuccEmb (m + 2))) := by
    ext s
    rw [mem_activeSites_perm132_succ_iff hu, deleteMax_insertMax, insertMax_symm_last]
    simp only [S, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
      finSuccEmb, Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ h.imp id fun ⟨s', hs', hle, heq⟩ ↦ ⟨s', ⟨hs', hle⟩, heq.symm⟩,
      fun h ↦ h.imp id fun ⟨s', ⟨hs', hle⟩, heq⟩ ↦ ⟨s', hs', hle, heq.symm⟩⟩
  rw [hsub, Finset.card_insert_of_notMem (by simp [finSuccEmb]), Finset.card_map, add_comm]

/-- On `132`-avoiding `ω`, distinct active sites produce distinct child active-site counts. -/
theorem injOn_activeSiteCountFor_perm132_insertMax {m : ℕ} {ω : Perm (Fin (m + 1))} :
    Set.InjOn (fun j : Fin (m + 2) ↦ activeSiteCountFor PatternPerm.perm132 (insertMax ω j))
      (activeSites PatternPerm.perm132 ω) := by
  intro j₁ hj₁ j₂ hj₂ heq
  dsimp only at heq
  rw [activeSiteCountFor_perm132_insertMax hj₁, activeSiteCountFor_perm132_insertMax hj₂] at heq
  have hcard :
      ((activeSites PatternPerm.perm132 ω).filter
          fun s' : Fin (m + 2) ↦ j₁.val ≤ s'.val).card =
        ((activeSites PatternPerm.perm132 ω).filter
          fun s' : Fin (m + 2) ↦ j₂.val ≤ s'.val).card := by omega
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hss :
        (activeSites PatternPerm.perm132 ω).filter (fun s' : Fin (m + 2) ↦ j₂.val ≤ s'.val) ⊂
          (activeSites PatternPerm.perm132 ω).filter (fun s' : Fin (m + 2) ↦ j₁.val ≤ s'.val) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun s' hs' ↦ by
        simp only [Finset.mem_filter] at hs' ⊢; exact ⟨hs'.1, le_of_lt (lt_of_lt_of_le hlt hs'.2)⟩,
        fun hEq ↦ by
          have hj₁_mem : j₁ ∈
              (activeSites PatternPerm.perm132 ω).filter (fun s' : Fin (m + 2) ↦ j₁.val ≤ s'.val) :=
            Finset.mem_filter.mpr ⟨hj₁, le_rfl⟩
          rw [← hEq, Finset.mem_filter] at hj₁_mem
          exact (Fin.lt_def.mp hlt).not_ge hj₁_mem.2⟩
    have hlt_card := Finset.card_lt_card hss
    omega
  · rfl
  · have hss :
        (activeSites PatternPerm.perm132 ω).filter (fun s' : Fin (m + 2) ↦ j₁.val ≤ s'.val) ⊂
          (activeSites PatternPerm.perm132 ω).filter (fun s' : Fin (m + 2) ↦ j₂.val ≤ s'.val) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun s' hs' ↦ by
        simp only [Finset.mem_filter] at hs' ⊢; exact ⟨hs'.1, le_of_lt (lt_of_lt_of_le hgt hs'.2)⟩,
        fun hEq ↦ by
          have hj₂_mem : j₂ ∈
              (activeSites PatternPerm.perm132 ω).filter (fun s' : Fin (m + 2) ↦ j₂.val ≤ s'.val) :=
            Finset.mem_filter.mpr ⟨hj₂, le_rfl⟩
          rw [← hEq, Finset.mem_filter] at hj₂_mem
          exact (Fin.lt_def.mp hgt).not_ge hj₂_mem.2⟩
    have hlt_card := Finset.card_lt_card hss
    omega

private lemma card_filter_activeSites_perm132_orderEmbOfFin {m : ℕ} {ω : Perm (Fin (m + 1))}
    (r : Fin (activeSites PatternPerm.perm132 ω).card) :
    ((activeSites PatternPerm.perm132 ω).filter fun s' ↦
        ((activeSites PatternPerm.perm132 ω).orderEmbOfFin rfl r).val ≤ s'.val).card =
      (activeSites PatternPerm.perm132 ω).card - r.val := by
  let S := activeSites PatternPerm.perm132 ω
  let c := S.card
  let e : Fin c ↪o Fin (m + 2) := S.orderEmbOfFin rfl
  refine (Finset.card_bij (fun s' hs' ↦ (⟨((S.orderIsoOfFin rfl).symm
        ⟨s', (Finset.mem_filter.mp hs').1⟩).val - r.val, by
      have h1 := (Finset.mem_filter.mp hs').2
      let r' := (S.orderIsoOfFin rfl).symm ⟨s', (Finset.mem_filter.mp hs').1⟩
      have hr_le : r.val ≤ r'.val := Fin.le_iff_val_le_val.mp (e.le_iff_le.mp (by
        have happly : e r' = s' :=
          congrArg Subtype.val
            ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s', (Finset.mem_filter.mp hs').1⟩)
        change e r ≤ e r'; rw [happly]; exact h1))
      have hlt := r'.isLt; omega⟩ : Fin (c - r.val)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun k _ ↦ ?_)).trans (Finset.card_fin _)
  · have h1 := (Finset.mem_filter.mp hs₁).2; have h2 := (Finset.mem_filter.mp hs₂).2
    let r₁ := (S.orderIsoOfFin rfl).symm ⟨s₁, (Finset.mem_filter.mp hs₁).1⟩
    let r₂ := (S.orderIsoOfFin rfl).symm ⟨s₂, (Finset.mem_filter.mp hs₂).1⟩
    have happly₁ : e r₁ = s₁ :=
      congrArg Subtype.val
        ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s₁, (Finset.mem_filter.mp hs₁).1⟩)
    have happly₂ : e r₂ = s₂ :=
      congrArg Subtype.val
        ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s₂, (Finset.mem_filter.mp hs₂).1⟩)
    have hr₁ : r.val ≤ r₁.val := Fin.le_iff_val_le_val.mp (e.le_iff_le.mp (by
      change e r ≤ e r₁; rw [happly₁]; exact h1))
    have hr₂ : r.val ≤ r₂.val := Fin.le_iff_val_le_val.mp (e.le_iff_le.mp (by
      change e r ≤ e r₂; rw [happly₂]; exact h2))
    have hv : r₁.val - r.val = r₂.val - r.val := by simpa [Fin.ext_iff] using h
    have hr_eq : r₁ = r₂ := Fin.ext (by omega)
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective hr_eq)
  · let r' : Fin c := ⟨r.val + k.val, by omega⟩
    refine ⟨e r', Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S rfl r',
      e.monotone (Fin.le_iff_val_le_val.mpr (by simp [r']))⟩, ?_⟩
    have hsymm : (S.orderIsoOfFin rfl).symm ⟨e r', Finset.orderEmbOfFin_mem S rfl r'⟩ = r' :=
      (S.orderIsoOfFin rfl).symm_apply_apply r'
    ext; simp [hsymm, r']

/-- If `s₀ < s₁ < ... < s_{c-1}` lists `activeSites PatternPerm.perm132 ω` in increasing
order (`(activeSites PatternPerm.perm132 ω).orderEmbOfFin rfl`), then inserting `Fin.last (m + 1)`
at the `r`-th active site produces child label `c + 1 - r`. -/
theorem activeSiteCountFor_perm132_insertMax_orderEmbOfFin {m : ℕ}
    {ω : Perm (Fin (m + 1))} (r : Fin (activeSites PatternPerm.perm132 ω).card) :
    activeSiteCountFor PatternPerm.perm132
        (insertMax ω ((activeSites PatternPerm.perm132 ω).orderEmbOfFin rfl r)) =
      activeSiteCountFor PatternPerm.perm132 ω + 1 - r.val := by
  rw [activeSiteCountFor_perm132_insertMax (Finset.orderEmbOfFin_mem _ rfl r),
    card_filter_activeSites_perm132_orderEmbOfFin r, activeSiteCountFor_def]
  have := r.isLt; omega

/-- The set of child labels of a `132`-avoiding permutation `ω` with `c` active sites is
precisely `Finset.Icc 2 (c + 1)`. -/
theorem image_activeSiteCountFor_perm132_insertMax {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (activeSites PatternPerm.perm132 ω).image
        (fun j : Fin (m + 2) ↦ activeSiteCountFor PatternPerm.perm132 (insertMax ω j)) =
      Finset.Icc 2 (activeSiteCountFor PatternPerm.perm132 ω + 1) := by
  have h2_le := two_le_activeSiteCountFor_perm132 hω
  let S := activeSites PatternPerm.perm132 ω
  let c := S.card
  let e : Fin c ↪o Fin (m + 2) := S.orderEmbOfFin rfl
  ext a; simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    let r := (S.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hje : e r = j := Subtype.ext_iff.mp ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    rw [← hje, activeSiteCountFor_perm132_insertMax_orderEmbOfFin r]
    have hr_lt : r.val < activeSiteCountFor PatternPerm.perm132 ω := r.isLt
    change 2 ≤ activeSiteCountFor PatternPerm.perm132 ω + 1 - r.val ∧
      activeSiteCountFor PatternPerm.perm132 ω + 1 - r.val ≤
        activeSiteCountFor PatternPerm.perm132 ω + 1
    omega
  · rintro ⟨ha2, hac⟩
    let r : Fin c := ⟨activeSiteCountFor PatternPerm.perm132 ω + 1 - a, by
      dsimp [c, S]; rw [← activeSiteCountFor_def]; omega⟩
    refine ⟨e r, Finset.orderEmbOfFin_mem S rfl r, ?_⟩
    rw [activeSiteCountFor_perm132_insertMax_orderEmbOfFin r]
    dsimp [r]; omega

end Perm132ActiveSites

section WestBijection

/-- `westSignature PatternPerm.perm123` is injective on `123`-avoiding permutations of `Fin n`. -/
theorem westSignature_perm123_injOn (n : ℕ) :
    Set.InjOn (westSignature PatternPerm.perm123)
      {ω : Perm (Fin n) | ω.AvoidsPattern PatternPerm.perm123} := by
  induction n with
  | zero => intro u₁ _ u₂ _ _; exact Subsingleton.elim u₁ u₂
  | succ n ih =>
    cases n with
    | zero => intro u₁ _ u₂ _ _; exact eq_of_fin_one
    | succ m =>
      intro u₁ hu₁ u₂ hu₂ heq
      rw [westSignature_succ, westSignature_succ, List.cons.injEq] at heq
      have hw : deleteMax u₁ = deleteMax u₂ := ih hu₁.deleteMax hu₂.deleteMax heq.2
      let j₁ := u₁.symm (Fin.last (m + 1))
      let j₂ := u₂.symm (Fin.last (m + 1))
      have hj₁ : j₁ ∈ activeSites PatternPerm.perm123 (deleteMax u₁) := by
        rw [mem_activeSites, isActiveSite_def, insertMax_deleteMax]; exact hu₁
      have hj₂ : j₂ ∈ activeSites PatternPerm.perm123 (deleteMax u₁) := by
        rw [mem_activeSites, isActiveSite_def, hw, insertMax_deleteMax]; exact hu₂
      have hhead : activeSiteCountFor PatternPerm.perm123 (insertMax (deleteMax u₁) j₁) =
          activeSiteCountFor PatternPerm.perm123 (insertMax (deleteMax u₁) j₂) := by
        have h1 : insertMax (deleteMax u₁) j₁ = u₁ := insertMax_deleteMax u₁
        have h2 : insertMax (deleteMax u₁) j₂ = u₂ := by rw [hw]; exact insertMax_deleteMax u₂
        rw [h1, h2]; exact heq.1
      have hj_eq : j₁ = j₂ :=
        injOn_activeSiteCountFor_perm123_insertMax hu₁.deleteMax hj₁ hj₂ hhead
      rw [← insertMax_deleteMax u₁, ← insertMax_deleteMax u₂, hw]
      exact congrArg (insertMax (deleteMax u₂)) hj_eq

/-- `westSignature PatternPerm.perm132` is injective on `132`-avoiding permutations of `Fin n`. -/
theorem westSignature_perm132_injOn (n : ℕ) :
    Set.InjOn (westSignature PatternPerm.perm132)
      {ω : Perm (Fin n) | ω.AvoidsPattern PatternPerm.perm132} := by
  induction n with
  | zero => intro u₁ _ u₂ _ _; exact Subsingleton.elim u₁ u₂
  | succ n ih =>
    cases n with
    | zero => intro u₁ _ u₂ _ _; exact eq_of_fin_one
    | succ m =>
      intro u₁ hu₁ u₂ hu₂ heq
      rw [westSignature_succ, westSignature_succ, List.cons.injEq] at heq
      have hw : deleteMax u₁ = deleteMax u₂ := ih hu₁.deleteMax hu₂.deleteMax heq.2
      let j₁ := u₁.symm (Fin.last (m + 1))
      let j₂ := u₂.symm (Fin.last (m + 1))
      have hj₁ : j₁ ∈ activeSites PatternPerm.perm132 (deleteMax u₁) := by
        rw [mem_activeSites, isActiveSite_def, insertMax_deleteMax]; exact hu₁
      have hj₂ : j₂ ∈ activeSites PatternPerm.perm132 (deleteMax u₁) := by
        rw [mem_activeSites, isActiveSite_def, hw, insertMax_deleteMax]; exact hu₂
      have hhead : activeSiteCountFor PatternPerm.perm132 (insertMax (deleteMax u₁) j₁) =
          activeSiteCountFor PatternPerm.perm132 (insertMax (deleteMax u₁) j₂) := by
        have h1 : insertMax (deleteMax u₁) j₁ = u₁ := insertMax_deleteMax u₁
        have h2 : insertMax (deleteMax u₁) j₂ = u₂ := by rw [hw]; exact insertMax_deleteMax u₂
        rw [h1, h2]; exact heq.1
      have hj_eq : j₁ = j₂ := injOn_activeSiteCountFor_perm132_insertMax hj₁ hj₂ hhead
      rw [← insertMax_deleteMax u₁, ← insertMax_deleteMax u₂, hw]
      exact congrArg (insertMax (deleteMax u₂)) hj_eq

private lemma two_lt_size_perm123 : 2 < PatternPerm.perm123.size := by
  rw [size_perm123]; decide

private lemma two_lt_size_perm132 : 2 < PatternPerm.perm132.size := by
  rw [size_perm132]; decide

private lemma one_lt_size_perm123 : 1 < PatternPerm.perm123.size := by
  rw [size_perm123]; decide

private lemma one_lt_size_perm132 : 1 < PatternPerm.perm132.size := by
  rw [size_perm132]; decide

private lemma headD_westSignature_eq_activeSiteCountFor {π : PatternPerm} (hπ : 2 < π.size)
    {m : ℕ} (ω : Perm (Fin (m + 1))) :
    (westSignature π ω).headD 2 = activeSiteCountFor π ω := by
  cases m with
  | zero => rw [westSignature_one, List.headD_nil, activeSiteCountFor_fin1 π ω hπ]
  | succ m => rw [westSignature_succ, List.headD_cons]

/-- Predicate characterizing valid length-`n` West generating-tree signatures in `List ℕ`:
empty for `n ≤ 1`, and for `n ≥ 2` recursively `a :: s'` with `2 ≤ a ≤ s'.headD 2 + 1`. -/
def IsWestSignature : ℕ → List ℕ → Prop
  | 0, s => s = []
  | 1, s => s = []
  | m + 2, s => ∃ a s', s = a :: s' ∧ IsWestSignature (m + 1) s' ∧ 2 ≤ a ∧ a ≤ s'.headD 2 + 1

@[simp, grind =] theorem isWestSignature_zero (s : List ℕ) : IsWestSignature 0 s ↔ s = [] :=
  Iff.rfl

@[simp, grind =] theorem isWestSignature_one (s : List ℕ) : IsWestSignature 1 s ↔ s = [] :=
  Iff.rfl

theorem isWestSignature_succ_succ_def (m : ℕ) (s : List ℕ) :
    IsWestSignature (m + 2) s ↔
      ∃ a s', s = a :: s' ∧ IsWestSignature (m + 1) s' ∧ 2 ≤ a ∧ a ≤ s'.headD 2 + 1 :=
  Iff.rfl

@[simp, grind =] theorem isWestSignature_succ_succ (m a : ℕ) (s' : List ℕ) :
    IsWestSignature (m + 2) (a :: s') ↔
      IsWestSignature (m + 1) s' ∧ 2 ≤ a ∧ a ≤ s'.headD 2 + 1 := by
  simp only [isWestSignature_succ_succ_def, List.cons.injEq]
  exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ ↦ h, fun h ↦ ⟨a, s', ⟨rfl, rfl⟩, h⟩⟩

@[simp] theorem not_isWestSignature_succ_succ_nil (m : ℕ) : ¬ IsWestSignature (m + 2) [] := by
  rintro ⟨_, _, h, _⟩
  cases h

/-- Any sequence satisfying `IsWestSignature n s` has length `n - 1`. -/
theorem length_eq_of_isWestSignature {n : ℕ} {s : List ℕ} (hs : IsWestSignature n s) :
    s.length = n - 1 := by
  induction n generalizing s with
  | zero => rw [isWestSignature_zero] at hs; simp [hs]
  | succ n ih =>
    cases n with
    | zero => rw [isWestSignature_one] at hs; simp [hs]
    | succ m =>
      rcases hs with ⟨_, s', rfl, hs', _⟩
      simp [ih hs']

/-- Explicit elementwise characterization of valid length-`n` West generating-tree signatures:
`s` has length `n - 1` (hence `[]` when `n ≤ 1`), its final entry (when `2 ≤ n`) satisfies
`2 ≤ s[s.length - 1] ≤ 3`, and every adjacent pair satisfies `2 ≤ s[i] ≤ s[i + 1] + 1`. -/
theorem isWestSignature_iff_getElem (n : ℕ) (s : List ℕ) :
    IsWestSignature n s ↔
      s.length = n - 1 ∧
        (∀ hs : 0 < s.length, 2 ≤ s[s.length - 1] ∧ s[s.length - 1] ≤ 3) ∧
        (∀ (i : ℕ) (hi : i + 1 < s.length), 2 ≤ s[i] ∧ s[i] ≤ s[i + 1] + 1) := by
  induction n generalizing s with
  | zero =>
    simp only [isWestSignature_zero, Nat.zero_sub, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun hs ↦ by simp [h] at hs, fun _ hi ↦ by simp [h] at hi⟩,
      fun h ↦ h.1⟩
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, isWestSignature_one, Nat.sub_self, List.length_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h, fun hs ↦ by simp [h] at hs, fun _ hi ↦ by simp [h] at hi⟩,
        fun h ↦ h.1⟩
    | succ m =>
      constructor
      · intro hs
        rcases hs with ⟨a, s', rfl, hs', ha2, hac⟩
        obtain ⟨hlen, hlast, hadj⟩ := (ih s').mp hs'
        have hlen_s' : s'.length = m := hlen
        refine ⟨by simp [hlen_s'], fun _ ↦ ?_, fun i hi ↦ ?_⟩
        · cases s' with
          | nil => simpa using ⟨ha2, hac⟩
          | cons b t =>
            have hb_pos : 0 < (b :: t).length := by simp
            simpa [List.length_cons] using hlast hb_pos
        · cases i with
          | zero =>
            cases s' with
            | nil => simp at hi
            | cons b t =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              simpa [List.headD_cons] using ⟨ha2, hac⟩
          | succ j =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
            simpa using hadj j hi
      · rintro ⟨hlen, hlast, hadj⟩
        cases s with
        | nil => simp at hlen
        | cons a s' =>
          have hlen_s' : s'.length = m := by simp at hlen; omega
          cases m with
          | zero =>
            obtain rfl : s' = [] := List.length_eq_zero_iff.mp hlen_s'
            have h0 := hlast (by simp)
            exact ⟨a, [], rfl, (isWestSignature_one []).mpr rfl, h0.1, by simpa using h0.2⟩
          | succ k =>
            cases s' with
            | nil => simp at hlen_s'
            | cons b t =>
              have hs' : IsWestSignature (k + 2) (b :: t) := (ih (b :: t)).mpr
                ⟨hlen_s',
                 fun _ ↦ by simpa [List.length_cons] using hlast (by simp),
                 fun j hj ↦ by
                   have h1 := hadj (j + 1) (by simp at hj ⊢; omega)
                   exact h1⟩
              have h0 := hadj 0 (by simp [hlen_s'])
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
              exact ⟨a, b :: t, rfl, hs', h0.1, by simpa [List.headD_cons] using h0.2⟩

/-- For any pattern `π` with `2 < π.size` obeying the West generating-tree label transition rule
`Finset.Icc 2 (c + 1)`, the image of `π`-avoiding permutations of `Fin n` under `westSignature π`
equals `{s : List ℕ | IsWestSignature n s}`. -/
theorem mem_image_westSignature_iff {π : PatternPerm} (hπ : 2 < π.size)
    (himg : ∀ {m : ℕ} {w : Perm (Fin (m + 1))}, w.AvoidsPattern π →
      (activeSites π w).image (fun j : Fin (m + 2) ↦ activeSiteCountFor π (insertMax w j)) =
        Finset.Icc 2 (activeSiteCountFor π w + 1))
    (n : ℕ) (s : List ℕ) :
    s ∈ (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π).image (westSignature π) ↔
      IsWestSignature n s := by
  induction n generalizing s with
  | zero =>
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, westSignature_zero,
      isWestSignature_zero]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, avoidsPattern_zero _ _, h.symm⟩⟩
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        westSignature_one, isWestSignature_one]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, avoidsPattern_of_lt _ (by omega), h.symm⟩⟩
    | succ m =>
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        isWestSignature_succ_succ_def]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨activeSiteCountFor π u, westSignature π (deleteMax u), westSignature_succ π u,
          (ih _).mp (Finset.mem_image.mpr ⟨deleteMax u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.deleteMax⟩, rfl⟩), ?_⟩
        rw [headD_westSignature_eq_activeSiteCountFor hπ]
        have hj : u.symm (Fin.last (m + 1)) ∈ activeSites π (deleteMax u) := by
          rw [mem_activeSites, isActiveSite_def, insertMax_deleteMax]; exact hu
        have hmem := Finset.mem_image_of_mem
          (fun j : Fin (m + 2) ↦ activeSiteCountFor π (insertMax (deleteMax u) j)) hj
        rw [himg hu.deleteMax, Finset.mem_Icc, insertMax_deleteMax] at hmem
        exact hmem
      · rintro ⟨a, s', rfl, hs', ha2, hac⟩
        obtain ⟨w, hw_mem, rfl⟩ := Finset.mem_image.mp ((ih s').mpr hs')
        have hw : w.AvoidsPattern π := (Finset.mem_filter.mp hw_mem).2
        rw [headD_westSignature_eq_activeSiteCountFor hπ] at hac
        have ha_mem : a ∈ Finset.Icc 2 (activeSiteCountFor π w + 1) :=
          Finset.mem_Icc.mpr ⟨ha2, hac⟩
        rw [← himg hw, Finset.mem_image] at ha_mem
        obtain ⟨j, hj, hja⟩ := ha_mem
        refine ⟨insertMax w j, (mem_activeSites _ _ _).mp hj, ?_⟩
        rw [westSignature_insertMax, hja]

/-- Exact characterization of the `perm123` West signature image via `IsWestSignature`. -/
theorem mem_image_westSignature_perm123_iff (n : ℕ) (s : List ℕ) :
    s ∈ (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123).image
        (westSignature PatternPerm.perm123) ↔
      IsWestSignature n s :=
  mem_image_westSignature_iff two_lt_size_perm123 image_activeSiteCountFor_perm123_insertMax n s

/-- Exact characterization of the `perm132` West signature image via `IsWestSignature`. -/
theorem mem_image_westSignature_perm132_iff (n : ℕ) (s : List ℕ) :
    s ∈ (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132).image
        (westSignature PatternPerm.perm132) ↔
      IsWestSignature n s :=
  mem_image_westSignature_iff two_lt_size_perm132 image_activeSiteCountFor_perm132_insertMax n s

/-- The image of `123`-avoiding permutations of `Fin n` under `westSignature PatternPerm.perm123`
coincides with the image of `132`-avoiding permutations under
`westSignature PatternPerm.perm132`. -/
theorem image_westSignature_perm123_eq_perm132 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123).image
        (westSignature PatternPerm.perm123) =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132).image
        (westSignature PatternPerm.perm132) := by
  ext s
  rw [mem_image_westSignature_perm123_iff, mem_image_westSignature_perm132_iff]

private def nthActiveSite132 {m : ℕ} (ω : Perm (Fin (m + 1))) (k : ℕ)
    (hk : k < activeSiteCountFor PatternPerm.perm132 ω) : Fin (m + 2) :=
  (activeSites PatternPerm.perm132 ω).orderEmbOfFin rfl ⟨k, hk⟩

private lemma nthActiveSite132_mem {m : ℕ} (ω : Perm (Fin (m + 1))) (k : ℕ)
    (hk : k < activeSiteCountFor PatternPerm.perm132 ω) :
    nthActiveSite132 ω k hk ∈ activeSites PatternPerm.perm132 ω :=
  Finset.orderEmbOfFin_mem _ rfl ⟨k, hk⟩

private lemma activeSiteCountFor_perm132_insertMax_nthActiveSite132 {m : ℕ}
    (ω : Perm (Fin (m + 1))) (k : ℕ) (hk : k < activeSiteCountFor PatternPerm.perm132 ω) :
    activeSiteCountFor PatternPerm.perm132 (insertMax ω (nthActiveSite132 ω k hk)) =
      activeSiteCountFor PatternPerm.perm132 ω + 1 - k :=
  activeSiteCountFor_perm132_insertMax_orderEmbOfFin ⟨k, hk⟩

private def siteForLabel123 {m : ℕ} (ω : Perm (Fin (m + 1))) (a : ℕ)
    (ha : a ≤ activeSiteCountFor PatternPerm.perm123 ω + 1) : Fin (m + 2) :=
  if h : a = activeSiteCountFor PatternPerm.perm123 ω + 1 then 0
  else ⟨a - 1, by have := activeSiteCountFor_le PatternPerm.perm123 ω; omega⟩

private lemma siteForLabel123_mem {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (a : ℕ)
    (ha : a ≤ activeSiteCountFor PatternPerm.perm123 ω + 1) :
    siteForLabel123 ω a ha ∈ activeSites PatternPerm.perm123 ω := by
  have h2 := two_le_activeSiteCountFor_perm123 hω
  rw [activeSites_perm123_eq_filter_lt hω, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  dsimp [siteForLabel123]; split_ifs <;> simp <;> omega

private lemma activeSiteCountFor_perm123_insertMax_siteForLabel123 {m : ℕ}
    {ω : Perm (Fin (m + 1))} (hω : ω.AvoidsPattern PatternPerm.perm123) (a : ℕ)
    (ha2 : 2 ≤ a) (ha : a ≤ activeSiteCountFor PatternPerm.perm123 ω + 1) :
    activeSiteCountFor PatternPerm.perm123 (insertMax ω (siteForLabel123 ω a ha)) = a := by
  rw [activeSiteCountFor_perm123_insertMax (siteForLabel123_mem hω a ha)]
  dsimp [siteForLabel123]
  split_ifs with h1 h2 h2
  · omega
  · exact absurd rfl h2
  · exfalso; simp [Fin.ext_iff] at h2; omega
  · dsimp; omega

private lemma activeSiteCountFor_perm123_bounds {m : ℕ}
    {u : Perm (Fin (m + 2))} (hu : u.AvoidsPattern PatternPerm.perm123) :
    2 ≤ activeSiteCountFor PatternPerm.perm123 u ∧
      activeSiteCountFor PatternPerm.perm123 u ≤
        activeSiteCountFor PatternPerm.perm123 (deleteMax u) + 1 := by
  have hj : u.symm (Fin.last (m + 1)) ∈ activeSites PatternPerm.perm123 (deleteMax u) := by
    rw [mem_activeSites, isActiveSite_def, insertMax_deleteMax]; exact hu
  have hmem := Finset.mem_image_of_mem
    (fun j : Fin (m + 2) ↦ activeSiteCountFor PatternPerm.perm123 (insertMax (deleteMax u) j)) hj
  rw [image_activeSiteCountFor_perm123_insertMax hu.deleteMax, Finset.mem_Icc,
    insertMax_deleteMax] at hmem
  exact hmem

private lemma activeSiteCountFor_perm132_bounds {m : ℕ}
    {u : Perm (Fin (m + 2))} (hu : u.AvoidsPattern PatternPerm.perm132) :
    2 ≤ activeSiteCountFor PatternPerm.perm132 u ∧
      activeSiteCountFor PatternPerm.perm132 u ≤
        activeSiteCountFor PatternPerm.perm132 (deleteMax u) + 1 := by
  have hj : u.symm (Fin.last (m + 1)) ∈ activeSites PatternPerm.perm132 (deleteMax u) := by
    rw [mem_activeSites, isActiveSite_def, insertMax_deleteMax]; exact hu
  have hmem := Finset.mem_image_of_mem
    (fun j : Fin (m + 2) ↦ activeSiteCountFor PatternPerm.perm132 (insertMax (deleteMax u) j)) hj
  rw [image_activeSiteCountFor_perm132_insertMax hu.deleteMax, Finset.mem_Icc,
    insertMax_deleteMax] at hmem
  exact hmem

private lemma westSignature_insertMax_eq (π : PatternPerm) {n : ℕ}
    (w : Perm (Fin (n + 1))) (j : Fin (n + 2)) (c : ℕ) (s : List ℕ)
    (hc : activeSiteCountFor π (insertMax w j) = c) (hs : westSignature π w = s) :
    westSignature π (insertMax w j) = c :: s := by
  rw [westSignature_insertMax, hc, hs]

private def westBijectionFwdFun : (n : ℕ) → Perm (Fin n) → Perm (Fin n)
  | 0, _ => 1
  | 1, _ => 1
  | _ + 2, u =>
    let w := deleteMax u
    let y' := westBijectionFwdFun _ w
    let a := activeSiteCountFor PatternPerm.perm123 u
    let c := activeSiteCountFor PatternPerm.perm132 y'
    if hk : c + 1 - a < c then
      insertMax y' (nthActiveSite132 y' (c + 1 - a) hk)
    else
      insertMax y' 0

private theorem westBijectionFwdFun_succ_succ (m : ℕ) (u : Perm (Fin (m + 2))) :
    westBijectionFwdFun (m + 2) u =
      let w := deleteMax u
      let y' := westBijectionFwdFun (m + 1) w
      let a := activeSiteCountFor PatternPerm.perm123 u
      let c := activeSiteCountFor PatternPerm.perm132 y'
      if hk : c + 1 - a < c then
        insertMax y' (nthActiveSite132 y' (c + 1 - a) hk)
      else
        insertMax y' 0 := rfl

private def westBijectionBwdFun : (n : ℕ) → Perm (Fin n) → Perm (Fin n)
  | 0, _ => 1
  | 1, _ => 1
  | _ + 2, u =>
    let w := deleteMax u
    let x' := westBijectionBwdFun _ w
    let a := activeSiteCountFor PatternPerm.perm132 u
    let c := activeSiteCountFor PatternPerm.perm123 x'
    if hle : a ≤ c + 1 then
      insertMax x' (siteForLabel123 x' a hle)
    else
      insertMax x' 0

private theorem westBijectionBwdFun_succ_succ (m : ℕ) (u : Perm (Fin (m + 2))) :
    westBijectionBwdFun (m + 2) u =
      let w := deleteMax u
      let x' := westBijectionBwdFun (m + 1) w
      let a := activeSiteCountFor PatternPerm.perm132 u
      let c := activeSiteCountFor PatternPerm.perm123 x'
      if hle : a ≤ c + 1 then
        insertMax x' (siteForLabel123 x' a hle)
      else
        insertMax x' 0 := rfl

private theorem westBijectionFwd_spec (n : ℕ) (ω : Perm (Fin n))
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    (westBijectionFwdFun n ω).AvoidsPattern PatternPerm.perm132 ∧
      westSignature PatternPerm.perm132 (westBijectionFwdFun n ω) =
        westSignature PatternPerm.perm123 ω := by
  induction n with
  | zero => exact ⟨avoidsPattern_zero _ _, by simp [westBijectionFwdFun]⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨avoidsPattern_of_lt _ one_lt_size_perm132, by simp [westBijectionFwdFun]⟩
    | succ m =>
      obtain ⟨hy'_av, hy'_sig⟩ := ih (deleteMax ω) hω.deleteMax
      have hc_eq :
          activeSiteCountFor PatternPerm.perm132 (westBijectionFwdFun (m + 1) (deleteMax ω)) =
            activeSiteCountFor PatternPerm.perm123 (deleteMax ω) := by
        rw [← headD_westSignature_eq_activeSiteCountFor two_lt_size_perm132, hy'_sig,
          headD_westSignature_eq_activeSiteCountFor two_lt_size_perm123]
      have ha := activeSiteCountFor_perm123_bounds hω
      have hk : activeSiteCountFor PatternPerm.perm132 (westBijectionFwdFun (m + 1) (deleteMax ω)) +
          1 - activeSiteCountFor PatternPerm.perm123 ω <
          activeSiteCountFor PatternPerm.perm132 (westBijectionFwdFun (m + 1) (deleteMax ω)) := by
        omega
      have hunfold : westBijectionFwdFun (m + 2) ω =
          insertMax (westBijectionFwdFun (m + 1) (deleteMax ω))
            (nthActiveSite132 (westBijectionFwdFun (m + 1) (deleteMax ω)) _ hk) := by
        rw [westBijectionFwdFun_succ_succ, dite_eq_left hk]
      rw [hunfold]
      refine ⟨(mem_activeSites _ _ _).mp (nthActiveSite132_mem _ _ hk), ?_⟩
      rw [westSignature_succ PatternPerm.perm123 ω]
      refine westSignature_insertMax_eq _ _ _ _ _ ?_ hy'_sig
      rw [activeSiteCountFor_perm132_insertMax_nthActiveSite132]
      omega

private theorem westBijectionBwd_spec (n : ℕ) (ω : Perm (Fin n))
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (westBijectionBwdFun n ω).AvoidsPattern PatternPerm.perm123 ∧
      westSignature PatternPerm.perm123 (westBijectionBwdFun n ω) =
        westSignature PatternPerm.perm132 ω := by
  induction n with
  | zero => exact ⟨avoidsPattern_zero _ _, by simp [westBijectionBwdFun]⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨avoidsPattern_of_lt _ one_lt_size_perm123, by simp [westBijectionBwdFun]⟩
    | succ m =>
      obtain ⟨hx'_av, hx'_sig⟩ := ih (deleteMax ω) hω.deleteMax
      have hc_eq :
          activeSiteCountFor PatternPerm.perm123 (westBijectionBwdFun (m + 1) (deleteMax ω)) =
            activeSiteCountFor PatternPerm.perm132 (deleteMax ω) := by
        rw [← headD_westSignature_eq_activeSiteCountFor two_lt_size_perm123, hx'_sig,
          headD_westSignature_eq_activeSiteCountFor two_lt_size_perm132]
      have ha := activeSiteCountFor_perm132_bounds hω
      have hle : activeSiteCountFor PatternPerm.perm132 ω ≤
          activeSiteCountFor PatternPerm.perm123
            (westBijectionBwdFun (m + 1) (deleteMax ω)) + 1 := by
        omega
      have hunfold : westBijectionBwdFun (m + 2) ω =
          insertMax (westBijectionBwdFun (m + 1) (deleteMax ω))
            (siteForLabel123 (westBijectionBwdFun (m + 1) (deleteMax ω)) _ hle) := by
        rw [westBijectionBwdFun_succ_succ, dite_eq_left hle]
      rw [hunfold]
      refine ⟨(mem_activeSites _ _ _).mp (siteForLabel123_mem hx'_av _ hle), ?_⟩
      rw [westSignature_succ PatternPerm.perm132 ω]
      exact westSignature_insertMax_eq _ _ _ _ _
        (activeSiteCountFor_perm123_insertMax_siteForLabel123 hx'_av _ ha.1 hle) hx'_sig

end WestBijection

end Equiv.Perm

end

public section

namespace Equiv.Perm

section WestBijectionPublic

/-- **West's bijection** (West 1995): canonical signature-preserving bijection between
`123`-avoiding permutations of `Fin n` and `132`-avoiding permutations of `Fin n`. -/
def westBijection (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132} where
  toFun x := ⟨westBijectionFwdFun n x.val, (westBijectionFwd_spec n x.val x.property).1⟩
  invFun y := ⟨westBijectionBwdFun n y.val, (westBijectionBwd_spec n y.val y.property).1⟩
  left_inv x := Subtype.ext <| westSignature_perm123_injOn n
    (westBijectionBwd_spec n (westBijectionFwdFun n x.val)
        (westBijectionFwd_spec n x.val x.property).1).1 x.property
    ((westBijectionBwd_spec n (westBijectionFwdFun n x.val)
      (westBijectionFwd_spec n x.val x.property).1).2.trans
          (westBijectionFwd_spec n x.val x.property).2)
  right_inv y := Subtype.ext <| westSignature_perm132_injOn n
    (westBijectionFwd_spec n (westBijectionBwdFun n y.val)
        (westBijectionBwd_spec n y.val y.property).1).1 y.property
    ((westBijectionFwd_spec n (westBijectionBwdFun n y.val)
      (westBijectionBwd_spec n y.val y.property).1).2.trans
          (westBijectionBwd_spec n y.val y.property).2)

/-- `westBijection n` preserves West's generating-tree signature. -/
theorem westSignature_westBijection (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123}) :
    westSignature PatternPerm.perm132 (westBijection n x).val =
      westSignature PatternPerm.perm123 x.val :=
  (westBijectionFwd_spec n x.val x.property).2

/-- Any signature-preserving map from `123`-avoiding permutations to `132`-avoiding permutations
agrees pointwise with `westBijection n`. -/
theorem eq_westBijection_of_westSignature (n : ℕ)
    (f : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123} →
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132})
    (hsig : ∀ x,
      westSignature PatternPerm.perm132 (f x).val = westSignature PatternPerm.perm123 x.val)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123}) :
    f x = westBijection n x :=
  Subtype.ext <| westSignature_perm132_injOn n (f x).property (westBijection n x).property
    ((hsig x).trans (westSignature_westBijection n x).symm)

/-- Uniqueness of West's bijection: `westBijection n` is the unique equivalence between
`123`-avoiding and `132`-avoiding permutations of `Fin n` preserving the generating-tree
signature. -/
theorem westBijection_unique (n : ℕ)
    (e : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132})
    (hsig : ∀ x,
      westSignature PatternPerm.perm132 (e x).val = westSignature PatternPerm.perm123 x.val) :
    e = westBijection n :=
  Equiv.ext fun x ↦ eq_westBijection_of_westSignature n e hsig x

/-- **Catalan enumeration of `132`-avoiding permutations**: the number of `132`-avoiding
permutations of `Fin n` equals `catalan n`. -/
private theorem card_avoidsPattern_perm132_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132).card =
      catalan n := by
  have h123 :
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123).card =
        catalan n := by
    have hfilt : (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123) =
        Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.Avoids123 := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact avoidsPattern_perm123_iff_avoids123 ω
    rw [hfilt, card_avoids123_eq_catalan]
  rw [← h123, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (westBijection n)).symm

end WestBijectionPublic

end Equiv.Perm

end

@[expose] public section

namespace Equiv.Perm

section WestWitnesses

/-- The `132`-avoiding permutation `45231` (`[3, 4, 1, 2, 0]`) of `Fin 5`. -/
def perm45231 : Perm (Fin 5) where
  toFun := ![3, 4, 1, 2, 0]
  invFun := ![4, 2, 3, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- The `123`-avoiding permutation `42153` (`[3, 1, 0, 4, 2]`) of `Fin 5`. -/
def perm42153 : Perm (Fin 5) where
  toFun := ![3, 1, 0, 4, 2]
  invFun := ![2, 1, 4, 0, 3]
  left_inv := by decide
  right_inv := by decide

/-- `perm45231` avoids `132`. -/
theorem perm45231_avoidsPattern_perm132 : perm45231.AvoidsPattern PatternPerm.perm132 := by
  decide

/-- `perm42153` avoids `123`. -/
theorem perm42153_avoidsPattern_perm123 : perm42153.AvoidsPattern PatternPerm.perm123 := by
  decide

/-- `45231` has `132`-generating-tree signature `[4, 4, 3, 3]`. -/
theorem westSignature_perm45231 :
    westSignature PatternPerm.perm132 perm45231 = [4, 4, 3, 3] := by
  simp only [westSignature, restrictSmallest, List.ofFn_succ, List.ofFn_zero]
  decide

/-- `42153` has `123`-generating-tree signature `[4, 4, 3, 3]`. -/
theorem westSignature_perm42153 :
    westSignature PatternPerm.perm123 perm42153 = [4, 4, 3, 3] := by
  simp only [westSignature, restrictSmallest, List.ofFn_succ, List.ofFn_zero]
  decide

/-- Under `westBijection 5`, `42153` (`[3, 1, 0, 4, 2]`) maps to `45231` (`[3, 4, 1, 2, 0]`). -/
theorem westBijection_perm42153 :
    (westBijection 5 ⟨perm42153, perm42153_avoidsPattern_perm123⟩).val = perm45231 :=
  westSignature_perm132_injOn 5
    (westBijection 5 ⟨perm42153, perm42153_avoidsPattern_perm123⟩).property
    perm45231_avoidsPattern_perm132
    ((westSignature_westBijection 5 ⟨perm42153, perm42153_avoidsPattern_perm123⟩).trans
      (westSignature_perm42153.trans westSignature_perm45231.symm))

end WestWitnesses

end Equiv.Perm

end
