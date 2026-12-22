module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity

/-!
# Matroid Truncation, Uniform Witnesses, and Weak $4$-Connectivity

This module develops three reusable pillars of structural matroid theory on canonical `Matroid α`
carriers:

1. **General Rank-$s$ Truncation (`Matroid.truncation`)**: universe-polymorphic truncation of an
   arbitrary (possibly infinite) matroid `M : Matroid α` to independent sets of `ℕ∞`-cardinality at
   most `s`, together with extended and natural-number rank formulas, idempotence, restriction and
   deletion commutation, simplicity preservation for `2 ≤ s`, flat classification, and `mapEquiv`
   transport. Unlike `PaperLib.Combinatorics.MatroidHodge.MatroidTrunc.truncateTo` (which is
   restricted to `Type 0` and `[Finite α]` via `IndepMatroid.ofFinite`), `Matroid.truncation`
   applies at every universe level without finiteness hypotheses and carries no `MatroidHodge`
   dependency.
2. **Equivalence Transport (`Matroid.mapEquiv`)**: functoriality of `Matroid.mapEquiv` with respect
   to extended/natural-number rank, duality, deletion, contraction, minors, truncation, uniform
   witnesses, and weak/internal $4$-connectivity.
3. **$s$-Uniform Witnesses and Breadth Parameter (`Matroid.IsUniformWitness`,
   `Matroid.IsSpanningUniformRestriction`, `Matroid.maxUniformWitnessCard`)**: subsets whose
   `≤ s`-element subsets are independent, spanning uniform restrictions, and the maximum witness
   cardinality `β_s(M)` with monotonicity under restriction, deletion, and truncation.
4. **Weak $4$-Connectivity (`Matroid.WeaklyFourConnected`)**: Tutte `3`-connected matroids whose
   Tutte `3`-separations have a side of cardinality at most `4`, bridging directly to
   `Matroid.IsTutteSeparation`, `Matroid.ThreeConnected`, and `Matroid.InternallyFourConnected`,
   with Whitney duality and isomorphism invariance.

## Main declarations

- Truncation: `Matroid.truncation`, `Matroid.truncation_def`, `Matroid.truncation_ground`,
  `Matroid.truncation_indep_iff`, `Matroid.instRankFiniteTruncation`,
  `Matroid.instFiniteTruncation`, `Matroid.truncation_eRk_eq`, `Matroid.truncation_eRank_eq`,
  `Matroid.truncation_rk_eq`, `Matroid.truncation_rank_eq`, `Matroid.truncation_eq_self`,
  `Matroid.truncation_truncation`, `Matroid.truncation_restrict`, `Matroid.truncation_delete`,
  `Matroid.truncation_simple`, `Matroid.truncation_isFlat_iff`.
- Equivalence transport: `Matroid.mapEquiv_symm_mapEquiv`, `Matroid.mapEquiv_eRk_eq`,
  `Matroid.mapEquiv_rk_eq`, `Matroid.mapEquiv_rank_eq`, `Matroid.mapEquiv_dual`,
  `Matroid.mapEquiv_delete`, `Matroid.mapEquiv_contract`, `Matroid.mapEquiv_isMinor`,
  `Matroid.mapEquiv_isMinor_iff`, `Matroid.isMinor_mapEquiv_iff`, `Matroid.mapEquiv_truncation`.
- Uniform witnesses: `Matroid.IsUniformWitness`, `Matroid.isUniformWitness_def`,
  `Matroid.isUniformWitness_iff`, `Matroid.isUniformWitness_iff_truncation_restrict_eq_unifOn`,
  `Matroid.isUniformWitness_truncation_iff`, `Matroid.isUniformWitness_restrict_iff`,
  `Matroid.IsUniformWitness.mono_restrict`, `Matroid.isUniformWitness_delete_iff`,
  `Matroid.mapEquiv_isUniformWitness_iff`, `Matroid.IsSpanningUniformRestriction`,
  `Matroid.isSpanningUniformRestriction_def`, `Matroid.isSpanningUniformRestriction_iff`,
  `Matroid.isSpanningUniformRestriction_iff_isUniformWitness`, `Matroid.maxUniformWitnessCard`,
  `Matroid.maxUniformWitnessCard_def`, `Matroid.le_maxUniformWitnessCard`,
  `Matroid.maxUniformWitnessCard_le`, `Matroid.exists_isUniformWitness_ncard_eq`,
  `Matroid.maxUniformWitnessCard_eq_zero_iff`, `Matroid.maxUniformWitnessCard_truncation`,
  `Matroid.maxUniformWitnessCard_restrict_mono`, `Matroid.maxUniformWitnessCard_delete_le`,
  `Matroid.mapEquiv_maxUniformWitnessCard_eq`.
- Weak $4$-connectivity: `Matroid.WeaklyFourConnected`, `Matroid.weaklyFourConnected_def`,
  `Matroid.weaklyFourConnected_iff`, `Matroid.weaklyFourConnected_iff_isTutteSeparation`,
  `Matroid.InternallyFourConnected.weaklyFourConnected`,
  `Matroid.internallyFourConnected_iff_forall_tutteConn`, `Matroid.weaklyFourConnected_dual_iff`,
  `Matroid.Iso.weaklyFourConnected_iff`, `Matroid.IsIso.weaklyFourConnected_iff`,
  `Matroid.mapEquiv_weaklyFourConnected_iff`, `Matroid.mapEquiv_internallyFourConnected_iff`.
- Non-vacuity and non-tautology witnesses: `Matroid.unif_two_four_weaklyFourConnected`,
  `Matroid.exists_weaklyFourConnected_and_not`, `Matroid.exists_isUniformWitness_and_not`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. General Rank-$s$ Truncation -/

section Truncation

variable {α : Type*} {M : Matroid α} {I X D R F : Set α} {s s₁ s₂ : ℕ}

/-- The rank-`s` truncation of an arbitrary matroid `M : Matroid α`, whose ground set is `M.E` and
whose independent sets are the `M`-independent sets of `ℕ∞`-cardinality at most `s`. -/
def truncation (M : Matroid α) (s : ℕ) : Matroid α :=
  (IndepMatroid.ofBddAugment M.E (fun I ↦ M.Indep I ∧ I.encard ≤ s)
    ⟨M.empty_indep, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hJ.1.subset hIJ, (encard_mono hIJ).trans hJ.2⟩)
    (fun {I J} hI hJ hIJ ↦ by
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 hIJ
      exact ⟨e, heJ, heI, hins,
        (encard_insert_of_notMem heI).trans_le (Order.add_one_le_of_lt (hIJ.trans_le hJ.2))⟩)
    ⟨s, fun _ hI ↦ hI.2⟩ (fun _ hI ↦ hI.1.subset_ground)).matroid

/-- Unfolded characterization of `Matroid.truncation` via its ground set and independent sets. -/
lemma truncation_def (M : Matroid α) (s : ℕ) :
    (M.truncation s).E = M.E ∧ ∀ I, (M.truncation s).Indep I ↔ M.Indep I ∧ I.encard ≤ s :=
  ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- The ground set of `M.truncation s` is `M.E`. -/
@[simp, grind =] lemma truncation_ground (M : Matroid α) (s : ℕ) :
    (M.truncation s).E = M.E := rfl

/-- Independence characterization of `M.truncation s`: a set `I` is independent in `M.truncation s`
if and only if `M.Indep I` and `I.encard ≤ s`. -/
@[simp, grind =] lemma truncation_indep_iff :
    (M.truncation s).Indep I ↔ M.Indep I ∧ I.encard ≤ s := Iff.rfl

/-- Every rank-`s` truncation `M.truncation s` has finite rank. -/
instance instRankFiniteTruncation (M : Matroid α) (s : ℕ) : RankFinite (M.truncation s) := by
  rw [truncation]; infer_instance

/-- The rank-`s` truncation of a finite matroid is finite. -/
instance instFiniteTruncation (M : Matroid α) [M.Finite] (s : ℕ) : (M.truncation s).Finite :=
  ⟨M.ground_finite⟩

/-- Extended subset rank formula for truncation: `(M.truncation s).eRk X = min (M.eRk X) s`. -/
@[simp] theorem truncation_eRk_eq (M : Matroid α) (s : ℕ) (X : Set α) :
    (M.truncation s).eRk X = min (M.eRk X) s := by
  refine le_antisymm
    (le_min (eRk_le_iff.mpr fun I hIX hI ↦ hI.1.encard_le_eRk_of_subset hIX)
      (eRk_le_iff.mpr fun _ _ hI ↦ hI.2)) ?_
  obtain ⟨I, hIX, hI, hIcard⟩ := le_eRk_iff.mp (min_le_left (M.eRk X) (s : ℕ∞))
  exact le_eRk_iff.mpr ⟨I, hIX, ⟨hI, hIcard.trans_le (min_le_right _ _)⟩, hIcard⟩

/-- Extended ambient rank formula for truncation: `(M.truncation s).eRank = min M.eRank s`. -/
@[simp] theorem truncation_eRank_eq (M : Matroid α) (s : ℕ) :
    (M.truncation s).eRank = min M.eRank s := by
  rw [eRank_def, truncation_ground, truncation_eRk_eq, eRk_ground]

/-- Natural-number subset rank formula for truncation in a finite-rank matroid. -/
theorem truncation_rk_eq (M : Matroid α) [RankFinite M] (s : ℕ) (X : Set α) :
    (M.truncation s).rk X = min (M.rk X) s := by
  rw [rk_def, truncation_eRk_eq, ← cast_rk_eq (M.isRkFinite_set X)]
  rcases le_total (M.rk X) s with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle, ENat.toNat_natCast]
  · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle, ENat.toNat_natCast]

/-- Natural-number ambient rank formula for truncation in a finite-rank matroid. -/
theorem truncation_rank_eq (M : Matroid α) [RankFinite M] (s : ℕ) :
    (M.truncation s).rank = min M.rank s := by
  rw [← rk_ground, truncation_ground, truncation_rk_eq, rk_ground]

/-- Truncating a finite-rank matroid at any rank `s ≥ M.rank` leaves the matroid unchanged. -/
theorem truncation_eq_self (M : Matroid α) [RankFinite M] (hs : M.rank ≤ s) :
    M.truncation s = M := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [truncation_indep_iff, and_iff_left_iff_imp]
  intro hI
  exact hI.encard_le_eRank.trans (M.cast_rank_eq ▸ Nat.cast_le.mpr hs)

/-- Iterated truncation collapses to the minimum rank threshold. -/
@[simp] theorem truncation_truncation (M : Matroid α) (s₁ s₂ : ℕ) :
    (M.truncation s₁).truncation s₂ = M.truncation (min s₁ s₂) := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [truncation_indep_iff, truncation_indep_iff, truncation_indep_iff, and_assoc]
  rcases le_total s₁ s₂ with h | h
  · rw [min_eq_left h]
    exact and_congr_right fun _ ↦
      ⟨And.left, fun h1 ↦ ⟨h1, h1.trans (Nat.cast_le.mpr h)⟩⟩
  · rw [min_eq_right h]
    exact and_congr_right fun _ ↦
      ⟨And.right, fun h2 ↦ ⟨h2.trans (Nat.cast_le.mpr h), h2⟩⟩

/-- Truncation commutes with restriction to any set `R`. -/
theorem truncation_restrict (M : Matroid α) (s : ℕ) (R : Set α) :
    (M.truncation s) ↾ R = (M ↾ R).truncation s := by
  refine ext_indep rfl fun I _ ↦ ?_
  simp only [restrict_indep_iff, truncation_indep_iff]
  tauto

/-- Truncation commutes with deletion of any set `D`. -/
theorem truncation_delete (M : Matroid α) (s : ℕ) (D : Set α) :
    (M.truncation s) ＼ D = (M ＼ D).truncation s := by
  refine ext_indep rfl fun I _ ↦ ?_
  simp only [delete_indep_iff, truncation_indep_iff]
  tauto

/-- Truncating a simple matroid to any rank `s ≥ 2` yields a simple matroid. -/
theorem truncation_simple (M : Matroid α) [M.Simple] (hs : 2 ≤ s) :
    (M.truncation s).Simple where
  indep_of_encard_le_two _ hIE hcard :=
    ⟨M.indep_of_encard_le_two hIE hcard, hcard.trans (Nat.cast_le.mpr hs)⟩

private lemma truncation_rk_lt_of_isFlat_ssubset {N : Matroid α} [RankFinite N]
    {A B : Set α} (hA : N.IsFlat A) (hBE : B ⊆ N.E) (hss : A ⊂ B) : N.rk A < N.rk B := by
  obtain ⟨e, heB, heA⟩ := exists_of_ssubset hss
  have heE : e ∈ N.E := hBE heB
  have hne : N.rk (insert e A) ≠ N.rk A := fun heq ↦
    heA (hA.closure ▸ (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set A) heE).mpr heq)
  have h1 : N.rk A ≤ N.rk (insert e A) := N.rk_mono (subset_insert e A)
  have h2 : N.rk (insert e A) ≤ N.rk B := N.rk_mono (insert_subset heB hss.subset)
  omega

/-- Flat classification of `M.truncation s` in a finite-rank matroid: `F` is a flat of
`M.truncation s` if and only if either `F = M.E` or `F` is a flat of `M` with `M.rk F < s`. -/
theorem truncation_isFlat_iff (M : Matroid α) [RankFinite M] (s : ℕ) :
    (M.truncation s).IsFlat F ↔ F = M.E ∨ (M.IsFlat F ∧ M.rk F < s) := by
  constructor
  · intro hF
    have hFE : F ⊆ M.E := hF.subset_ground
    by_cases hEq : F = M.E
    · exact Or.inl hEq
    · right
      obtain ⟨e₀, he₀E, he₀F⟩ := exists_of_ssubset (hFE.ssubset_of_ne hEq)
      have hlt₀ := truncation_rk_lt_of_isFlat_ssubset hF (insert_subset he₀E hFE)
        (ssubset_insert he₀F)
      rw [truncation_rk_eq, truncation_rk_eq] at hlt₀
      refine ⟨isFlat_iff_closure_eq.mpr
        (Subset.antisymm (fun x hx ↦ by_contra fun hxF ↦ ?_) (M.subset_closure F hFE)),
        by omega⟩
      have hxE : x ∈ M.E := M.closure_subset_ground F hx
      have hlt := truncation_rk_lt_of_isFlat_ssubset hF (insert_subset hxE hFE) (ssubset_insert hxF)
      rw [truncation_rk_eq, truncation_rk_eq,
        (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) hxE).mp hx] at hlt
      exact lt_irrefl _ hlt
  · rintro (rfl | ⟨hF, hFs⟩)
    · exact (M.truncation s).ground_isFlat
    · rw [isFlat_iff_closure_eq]
      refine Subset.antisymm (fun x hx ↦ by_contra fun hxF ↦ ?_)
        ((M.truncation s).subset_closure F hF.subset_ground)
      have hxE : x ∈ M.E := (M.truncation s).closure_subset_ground F hx
      have hreq := ((M.truncation s).mem_closure_iff_rk_insert_eq
        ((M.truncation s).isRkFinite_set F) hxE).mp hx
      have hlt := truncation_rk_lt_of_isFlat_ssubset hF (insert_subset hxE hF.subset_ground)
        (ssubset_insert hxF)
      rw [truncation_rk_eq, truncation_rk_eq] at hreq
      omega

end Truncation

/-! ### 2. `mapEquiv` Functoriality for Rank, Duality, Minors, and Truncation -/

section MapEquiv

variable {α β : Type*} {M N : Matroid α}

/-- Applying `mapEquiv e` followed by `mapEquiv e.symm` recovers `M`. -/
@[simp] theorem mapEquiv_symm_mapEquiv (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).mapEquiv e.symm = M := by
  refine ext_indep (by simp [Equiv.symm_image_image]) fun I _ ↦ by simp

/-- Extended subset rank is preserved by `mapEquiv`. -/
theorem mapEquiv_eRk_eq (M : Matroid α) (e : α ≃ β) (X : Set β) :
    (M.mapEquiv e).eRk X = M.eRk (e.symm '' X) := by
  refine le_antisymm ?_ ?_
  · refine eRk_le_iff.mpr fun I hIX hI ↦ ?_
    rw [mapEquiv_indep_iff] at hI
    rw [← e.symm.injective.encard_image I]
    exact hI.encard_le_eRk_of_subset (image_mono hIX)
  · refine eRk_le_iff.mpr fun I hIX hI ↦ ?_
    have hI' : (M.mapEquiv e).Indep (e '' I) := by
      simpa [mapEquiv_indep_iff, Equiv.symm_image_image] using hI
    have hsub : e '' I ⊆ X := by
      simpa [Equiv.image_symm_image] using image_mono (f := e) hIX
    rw [← e.injective.encard_image I]
    exact hI'.encard_le_eRk_of_subset hsub

/-- Natural-number subset rank is preserved by `mapEquiv`. -/
theorem mapEquiv_rk_eq (M : Matroid α) (e : α ≃ β) (X : Set β) :
    (M.mapEquiv e).rk X = M.rk (e.symm '' X) := by
  rw [rk_def, rk_def, mapEquiv_eRk_eq]

/-- Natural-number ambient rank is preserved by `mapEquiv`. -/
@[simp] theorem mapEquiv_rank_eq (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).rank = M.rank :=
  (Iso.ofEquiv (M := M) (f := e) rfl).rank_eq.symm

/-- `mapEquiv` commutes with Whitney duality. -/
theorem mapEquiv_dual (M : Matroid α) (e : α ≃ β) :
    M✶.mapEquiv e = (M.mapEquiv e)✶ := by
  rw [mapEquiv_eq_map, mapEquiv_eq_map, map_dual]

/-- `mapEquiv` commutes with deletion. -/
theorem mapEquiv_delete (M : Matroid α) (e : α ≃ β) (D : Set α) :
    (M ＼ D).mapEquiv e = (M.mapEquiv e) ＼ (e '' D) := by
  refine ext_indep (by simp [image_sdiff e.injective]) fun I _ ↦ ?_
  simp only [mapEquiv_indep_iff, delete_indep_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← disjoint_image_iff e.symm.injective, Equiv.symm_image_image]

/-- `mapEquiv` commutes with contraction. -/
theorem mapEquiv_contract (M : Matroid α) (e : α ≃ β) (C : Set α) :
    (M ／ C).mapEquiv e = (M.mapEquiv e) ／ (e '' C) := by
  rw [← dual_delete_dual, ← dual_delete_dual, mapEquiv_dual, mapEquiv_delete, mapEquiv_dual]

/-- `mapEquiv` preserves the minor order. -/
theorem mapEquiv_isMinor (h : N ≤m M) (e : α ≃ β) : N.mapEquiv e ≤m M.mapEquiv e := by
  obtain ⟨C, D, rfl⟩ := h
  refine ⟨e '' C, e '' D, ?_⟩
  rw [mapEquiv_delete, mapEquiv_contract]

/-- `mapEquiv` reflects and preserves the minor order. -/
theorem mapEquiv_isMinor_iff (e : α ≃ β) : N.mapEquiv e ≤m M.mapEquiv e ↔ N ≤m M :=
  ⟨fun h ↦ by
      have h' := mapEquiv_isMinor h e.symm
      rwa [mapEquiv_symm_mapEquiv, mapEquiv_symm_mapEquiv] at h',
    fun h ↦ mapEquiv_isMinor h e⟩

/-- A matroid `K` is a minor of `M.mapEquiv e` if and only if `K.mapEquiv e.symm` is a minor of
`M`. -/
theorem isMinor_mapEquiv_iff {K : Matroid β} (e : α ≃ β) :
    K ≤m M.mapEquiv e ↔ K.mapEquiv e.symm ≤m M := by
  constructor
  · intro h
    have h' := mapEquiv_isMinor h e.symm
    rwa [mapEquiv_symm_mapEquiv] at h'
  · intro h
    have h' := mapEquiv_isMinor h e
    rwa [show (K.mapEquiv e.symm).mapEquiv e = K from mapEquiv_symm_mapEquiv K e.symm] at h'

/-- `mapEquiv` commutes with rank-`s` truncation. -/
theorem mapEquiv_truncation (M : Matroid α) (e : α ≃ β) (s : ℕ) :
    (M.truncation s).mapEquiv e = (M.mapEquiv e).truncation s := by
  refine ext_indep rfl fun I _ ↦ ?_
  simp only [mapEquiv_indep_iff, truncation_indep_iff, e.symm.injective.encard_image]

end MapEquiv

/-! ### 3. $s$-Uniform Witnesses, Spanning Uniform Restrictions, and Breadth Parameter -/

section UniformWitness

variable {α β : Type*} {M : Matroid α} {W R D X : Set α} {s : ℕ}

/-- A subset `W ⊆ M.E` is an *`s`-uniform witness* in `M` if `s ≤ W.encard` and every subset
`X ⊆ W` of `ℕ∞`-cardinality at most `s` is independent in `M`. -/
def IsUniformWitness (M : Matroid α) (s : ℕ) (W : Set α) : Prop :=
  W ⊆ M.E ∧ (s : ℕ∞) ≤ W.encard ∧
    ∀ ⦃X : Set α⦄, X ⊆ W → X.encard ≤ s → M.Indep X

/-- Unfolded definition of `Matroid.IsUniformWitness`. -/
lemma isUniformWitness_def (M : Matroid α) (s : ℕ) (W : Set α) :
    M.IsUniformWitness s W ↔
      W ⊆ M.E ∧ (s : ℕ∞) ≤ W.encard ∧
        ∀ ⦃X : Set α⦄, X ⊆ W → X.encard ≤ s → M.Indep X :=
  Iff.rfl

/-- Characterization of `Matroid.IsUniformWitness`. -/
@[simp, grind =] lemma isUniformWitness_iff :
    M.IsUniformWitness s W ↔
      W ⊆ M.E ∧ (s : ℕ∞) ≤ W.encard ∧
        ∀ ⦃X : Set α⦄, X ⊆ W → X.encard ≤ s → M.Indep X :=
  Iff.rfl

/-- Ground-set containment of an `s`-uniform witness. -/
lemma IsUniformWitness.subset_ground (hW : M.IsUniformWitness s W) : W ⊆ M.E := hW.1

/-- Cardinality lower bound `s ≤ W.encard` of an `s`-uniform witness. -/
lemma IsUniformWitness.le_encard (hW : M.IsUniformWitness s W) : (s : ℕ∞) ≤ W.encard := hW.2.1

/-- Independence of every `≤ s`-element subset of an `s`-uniform witness. -/
lemma IsUniformWitness.indep_of_subset (hW : M.IsUniformWitness s W) (hXW : X ⊆ W)
    (hcard : X.encard ≤ s) : M.Indep X := hW.2.2 hXW hcard

/-- Cardinality lower bound `s ≤ W.ncard` for a finite `s`-uniform witness. -/
lemma IsUniformWitness.le_ncard [M.Finite] (hW : M.IsUniformWitness s W) : s ≤ W.ncard := by
  have h := hW.le_encard
  rw [← (M.set_finite W hW.subset_ground).cast_ncard_eq] at h
  exact Nat.cast_le.mp h

/-- Equivalence with truncated restriction to a uniform matroid: for `W ⊆ M.E` with
`s ≤ W.encard`, `W` is an `s`-uniform witness in `M` if and only if
`(M.truncation s) ↾ W = unifOn W s`. -/
theorem isUniformWitness_iff_truncation_restrict_eq_unifOn (hWE : W ⊆ M.E)
    (hcard : (s : ℕ∞) ≤ W.encard) :
    M.IsUniformWitness s W ↔ (M.truncation s) ↾ W = unifOn W s := by
  rw [isUniformWitness_iff, and_iff_right hWE, and_iff_right hcard]
  refine ⟨fun h ↦ ext_indep rfl fun I (hIW : I ⊆ W) ↦ ?_, fun hEq X hXW hXs ↦ ?_⟩
  · simp only [restrict_indep_iff, truncation_indep_iff, unifOn_indep_iff, hIW, and_true, true_and]
    exact ⟨fun hI ↦ hI.2, fun hIs ↦ ⟨h hIW hIs, hIs⟩⟩
  · have hind : ((M.truncation s) ↾ W).Indep X := by
      rw [hEq, unifOn_indep_iff]; exact ⟨hXW, hXs⟩
    exact (truncation_indep_iff.mp (restrict_indep_iff.mp hind).1).1

/-- `s`-uniform witnesses are invariant under rank-`s` truncation. -/
theorem isUniformWitness_truncation_iff :
    (M.truncation s).IsUniformWitness s W ↔ M.IsUniformWitness s W := by
  simp only [isUniformWitness_iff, truncation_ground, truncation_indep_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun X hXW hcard ↦ (h3 hXW hcard).1⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun X hXW hcard ↦ ⟨h3 hXW hcard, hcard⟩⟩⟩

/-- Characterization of `s`-uniform witnesses in a restriction `M ↾ R` for `R ⊆ M.E`. -/
theorem isUniformWitness_restrict_iff (hR : R ⊆ M.E) :
    (M ↾ R).IsUniformWitness s W ↔ W ⊆ R ∧ M.IsUniformWitness s W := by
  simp only [isUniformWitness_iff, restrict_ground_eq, restrict_indep_iff]
  refine ⟨fun ⟨hWR, hcard, hind⟩ ↦
      ⟨hWR, hWR.trans hR, hcard, fun X hXW hXcard ↦ (hind hXW hXcard).1⟩,
    fun ⟨hWR, _, hcard, hind⟩ ↦
      ⟨hWR, hcard, fun X hXW hXcard ↦ ⟨hind hXW hXcard, hXW.trans hWR⟩⟩⟩

/-- Upward monotonicity of `s`-uniform witnesses across nested restrictions. -/
lemma IsUniformWitness.mono_restrict {R₁ R₂ : Set α} (hR : R₁ ⊆ R₂)
    (hW : (M ↾ R₁).IsUniformWitness s W) : (M ↾ R₂).IsUniformWitness s W := by
  refine ⟨hW.subset_ground.trans hR, hW.le_encard, fun X hXW hcard ↦ ?_⟩
  have h := hW.indep_of_subset hXW hcard
  exact ⟨h.of_restrict, hXW.trans (hW.subset_ground.trans hR)⟩

/-- Characterization of `s`-uniform witnesses in a deletion `M ＼ D`. -/
theorem isUniformWitness_delete_iff :
    (M ＼ D).IsUniformWitness s W ↔ Disjoint W D ∧ M.IsUniformWitness s W := by
  simp only [isUniformWitness_iff, delete_ground, delete_indep_iff, subset_sdiff]
  refine ⟨fun ⟨⟨hWE, hWD⟩, hcard, hind⟩ ↦
      ⟨hWD, hWE, hcard, fun X hXW hXcard ↦ (hind hXW hXcard).1⟩,
    fun ⟨hWD, hWE, hcard, hind⟩ ↦
      ⟨⟨hWE, hWD⟩, hcard, fun X hXW hXcard ↦ ⟨hind hXW hXcard, hWD.mono_left hXW⟩⟩⟩

/-- `s`-uniform witnesses transfer across `mapEquiv`. -/
theorem mapEquiv_isUniformWitness_iff (M : Matroid α) (e : α ≃ β) (s : ℕ) (W : Set α) :
    (M.mapEquiv e).IsUniformWitness s (e '' W) ↔ M.IsUniformWitness s W := by
  constructor
  · intro hW
    refine ⟨?_, ?_, fun X hXW hXcard ↦ ?_⟩
    · have h := image_mono (f := e.symm) hW.subset_ground
      simpa [mapEquiv_ground_eq, Equiv.symm_image_image] using h
    · simpa [e.injective.encard_image] using hW.le_encard
    · have hind := hW.indep_of_subset (image_mono hXW) (by rwa [e.injective.encard_image])
      simpa [mapEquiv_indep_iff, Equiv.symm_image_image] using hind
  · intro hW
    refine ⟨?_, ?_, fun X hXW hXcard ↦ ?_⟩
    · rw [mapEquiv_ground_eq]
      exact image_mono hW.subset_ground
    · simpa [e.injective.encard_image] using hW.le_encard
    · rw [mapEquiv_indep_iff]
      exact hW.indep_of_subset
        (by simpa [Equiv.symm_image_image] using image_mono (f := e.symm) hXW)
        (by rwa [e.symm.injective.encard_image])

/-- A restriction `M ↾ W` is a *spanning uniform restriction* of `M` if `1 ≤ M.rank`,
`W ⊆ M.E`, `M.rank ≤ W.encard`, and `M ↾ W = unifOn W M.rank`. -/
def IsSpanningUniformRestriction (M : Matroid α) (W : Set α) : Prop :=
  1 ≤ M.rank ∧ W ⊆ M.E ∧ (M.rank : ℕ∞) ≤ W.encard ∧ M ↾ W = unifOn W M.rank

/-- Unfolded definition of `Matroid.IsSpanningUniformRestriction`. -/
lemma isSpanningUniformRestriction_def (M : Matroid α) (W : Set α) :
    M.IsSpanningUniformRestriction W ↔
      1 ≤ M.rank ∧ W ⊆ M.E ∧ (M.rank : ℕ∞) ≤ W.encard ∧ M ↾ W = unifOn W M.rank :=
  Iff.rfl

/-- Characterization of `Matroid.IsSpanningUniformRestriction`. -/
@[simp, grind =] lemma isSpanningUniformRestriction_iff :
    M.IsSpanningUniformRestriction W ↔
      1 ≤ M.rank ∧ W ⊆ M.E ∧ (M.rank : ℕ∞) ≤ W.encard ∧ M ↾ W = unifOn W M.rank :=
  Iff.rfl

/-- For any matroid `M`, `M ↾ W` is a spanning uniform restriction if and only if
`1 ≤ M.rank` and `W` is an `M.rank`-uniform witness in `M`. -/
theorem isSpanningUniformRestriction_iff_isUniformWitness :
    M.IsSpanningUniformRestriction W ↔ 1 ≤ M.rank ∧ M.IsUniformWitness M.rank W := by
  rw [isSpanningUniformRestriction_iff]
  refine and_congr_right fun hr ↦ ?_
  have hrf : M.RankFinite := M.eRank_ne_top_iff.mp fun htop ↦ by
    rw [rank_def, htop, ENat.toNat_top] at hr; omega
  have htr : M.truncation M.rank = M := M.truncation_eq_self le_rfl
  constructor
  · rintro ⟨hWE, hcard, hEq⟩
    exact (isUniformWitness_iff_truncation_restrict_eq_unifOn hWE hcard).mpr (by rw [htr, hEq])
  · intro hW
    have hEq := (isUniformWitness_iff_truncation_restrict_eq_unifOn hW.subset_ground
      hW.le_encard).mp hW
    rw [htr] at hEq
    exact ⟨hW.subset_ground, hW.le_encard, hEq⟩

/-- Maximum cardinality `β_s(M)` of an `s`-uniform witness in `M` (defaulting to `0` when no
`s`-uniform witness exists). -/
noncomputable def maxUniformWitnessCard (M : Matroid α) (s : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ W : Set α, M.IsUniformWitness s W ∧ W.ncard = n}

/-- Unfolded definition of `Matroid.maxUniformWitnessCard`. -/
lemma maxUniformWitnessCard_def (M : Matroid α) (s : ℕ) :
    M.maxUniformWitnessCard s =
      sSup {n : ℕ | ∃ W : Set α, M.IsUniformWitness s W ∧ W.ncard = n} := rfl

private lemma bddAbove_uniformWitnessCard_set (M : Matroid α) [M.Finite] (s : ℕ) :
    BddAbove {n : ℕ | ∃ W : Set α, M.IsUniformWitness s W ∧ W.ncard = n} :=
  ⟨M.E.ncard, by
    rintro _ ⟨W, hW, rfl⟩
    exact ncard_le_ncard hW.subset_ground M.ground_finite⟩

/-- Every `s`-uniform witness `W` in a finite matroid `M` satisfies
`W.ncard ≤ M.maxUniformWitnessCard s`. -/
lemma le_maxUniformWitnessCard [M.Finite] (hW : M.IsUniformWitness s W) :
    W.ncard ≤ M.maxUniformWitnessCard s :=
  le_csSup (bddAbove_uniformWitnessCard_set M s) ⟨W, hW, rfl⟩

/-- Universal upper bound for `M.maxUniformWitnessCard s`. -/
lemma maxUniformWitnessCard_le {b : ℕ}
    (hb : ∀ W, M.IsUniformWitness s W → W.ncard ≤ b) : M.maxUniformWitnessCard s ≤ b := by
  rw [maxUniformWitnessCard_def]
  set S : Set ℕ := {n : ℕ | ∃ W : Set α, M.IsUniformWitness s W ∧ W.ncard = n}
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · rw [hEmp, sSup_empty]; exact Nat.zero_le b
  · exact csSup_le hNe (by rintro _ ⟨W, hW, rfl⟩; exact hb W hW)

/-- Attainment of `M.maxUniformWitnessCard s`: whenever `0 < M.maxUniformWitnessCard s` in a finite
matroid `M`, there exists an `s`-uniform witness of exact cardinality
`M.maxUniformWitnessCard s`. -/
theorem exists_isUniformWitness_ncard_eq [M.Finite] (hpos : 0 < M.maxUniformWitnessCard s) :
    ∃ W, M.IsUniformWitness s W ∧ W.ncard = M.maxUniformWitnessCard s := by
  rw [maxUniformWitnessCard_def] at hpos ⊢
  set S : Set ℕ := {n : ℕ | ∃ W : Set α, M.IsUniformWitness s W ∧ W.ncard = n}
  have hne : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, sSup_empty, Nat.bot_eq_zero] at hpos
    omega
  exact Nat.sSup_mem hne (bddAbove_uniformWitnessCard_set M s)

/-- For `1 ≤ s`, a finite matroid `M` has `M.maxUniformWitnessCard s = 0` if and only if it admits
no `s`-uniform witness. -/
theorem maxUniformWitnessCard_eq_zero_iff [M.Finite] (hs : 1 ≤ s) :
    M.maxUniformWitnessCard s = 0 ↔ ∀ W, ¬ M.IsUniformWitness s W := by
  refine ⟨fun h0 W hW ↦ ?_, fun hno ↦
    Nat.eq_zero_of_le_zero (maxUniformWitnessCard_le fun W hW ↦ (hno W hW).elim)⟩
  have h1 : s ≤ W.ncard := hW.le_ncard
  have h2 : W.ncard ≤ M.maxUniformWitnessCard s := le_maxUniformWitnessCard hW
  omega

/-- Rank-`s` truncation preserves `M.maxUniformWitnessCard s`. -/
@[simp] theorem maxUniformWitnessCard_truncation (M : Matroid α) (s : ℕ) :
    (M.truncation s).maxUniformWitnessCard s = M.maxUniformWitnessCard s := by
  simp only [maxUniformWitnessCard_def, isUniformWitness_truncation_iff]

/-- Restriction monotonicity of `maxUniformWitnessCard`: if `R₁ ⊆ R₂ ⊆ M.E`, then
`(M ↾ R₁).maxUniformWitnessCard s ≤ (M ↾ R₂).maxUniformWitnessCard s`. -/
theorem maxUniformWitnessCard_restrict_mono [M.Finite] {R₁ R₂ : Set α}
    (hR : R₁ ⊆ R₂) (hR₂ : R₂ ⊆ M.E) :
    (M ↾ R₁).maxUniformWitnessCard s ≤ (M ↾ R₂).maxUniformWitnessCard s := by
  have _ : (M ↾ R₁).Finite := restrict_finite (M.ground_finite.subset (hR.trans hR₂))
  have _ : (M ↾ R₂).Finite := restrict_finite (M.ground_finite.subset hR₂)
  exact maxUniformWitnessCard_le fun W hW ↦ le_maxUniformWitnessCard (hW.mono_restrict hR)

/-- Deleting any set `D` does not increase `M.maxUniformWitnessCard s`. -/
theorem maxUniformWitnessCard_delete_le [M.Finite] (D : Set α) :
    (M ＼ D).maxUniformWitnessCard s ≤ M.maxUniformWitnessCard s :=
  maxUniformWitnessCard_le fun _ hW ↦
    le_maxUniformWitnessCard (isUniformWitness_delete_iff.mp hW).2

/-- `mapEquiv` preserves `maxUniformWitnessCard`. -/
theorem mapEquiv_maxUniformWitnessCard_eq (M : Matroid α) (e : α ≃ β) (s : ℕ) :
    (M.mapEquiv e).maxUniformWitnessCard s = M.maxUniformWitnessCard s := by
  rw [maxUniformWitnessCard_def, maxUniformWitnessCard_def]
  congr 1; ext n
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨e.symm '' W, ?_, ncard_image_of_injective W e.symm.injective⟩
    rwa [← mapEquiv_isUniformWitness_iff M e s, Equiv.image_symm_image]
  · rintro ⟨W, hW, rfl⟩
    exact ⟨e '' W, (mapEquiv_isUniformWitness_iff M e s W).mpr hW,
      ncard_image_of_injective W e.injective⟩

/-- Non-vacuity and non-tautology witnesses for `Matroid.IsUniformWitness` on any nontrivial carrier
`α`: `freeOn {a, b}` has `{a, b}` as a `2`-uniform witness, whereas `loopyOn {a, b}` has no
`1`-uniform witness. -/
theorem exists_isUniformWitness_and_not (α : Type*) [Nontrivial α] :
    (∃ (M : Matroid α) (W : Set α), M.Finite ∧ M.IsUniformWitness 2 W) ∧
    (∃ (M : Matroid α), M.Finite ∧ M.Nonempty ∧ ∀ W, ¬ M.IsUniformWitness 1 W) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  refine ⟨⟨freeOn {a, b}, {a, b}, ⟨hfin⟩, Subset.rfl, by rw [encard_pair hab]; exact le_rfl,
      fun X hX _ ↦ freeOn_indep hX⟩,
    ⟨loopyOn {a, b}, ⟨hfin⟩, ⟨⟨a, mem_insert a {b}⟩⟩, fun W hW ↦ ?_⟩⟩
  have hne : W.Nonempty := nonempty_of_encard_ne_zero (by
    intro h0; have h1 := hW.le_encard; rw [h0] at h1; exact absurd h1 (by decide))
  obtain ⟨x, hxW⟩ := hne
  have hind := hW.indep_of_subset (singleton_subset_iff.mpr hxW) (by simp)
  rw [loopyOn_indep_iff] at hind
  exact (singleton_nonempty x).ne_empty hind

end UniformWitness

/-! ### 4. Weak $4$-Connectivity -/

section WeaklyFourConnected

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X : Set α}

/-- A matroid `M` is *weakly `4`-connected* if it is Tutte `3`-connected and every subset
`X ⊆ M.E` with `5 ≤ X.ncard` and `5 ≤ (M.E \ X).ncard` satisfies `3 ≤ M.tutteConn X`. -/
def WeaklyFourConnected (M : Matroid α) : Prop :=
  M.ThreeConnected ∧
    ∀ ⦃X : Set α⦄, X ⊆ M.E → 5 ≤ X.ncard → 5 ≤ (M.E \ X).ncard →
      3 ≤ M.tutteConn X

/-- Unfolded definition of `Matroid.WeaklyFourConnected`. -/
theorem weaklyFourConnected_def (M : Matroid α) :
    M.WeaklyFourConnected =
      (M.ThreeConnected ∧
        ∀ ⦃X : Set α⦄, X ⊆ M.E → 5 ≤ X.ncard → 5 ≤ (M.E \ X).ncard →
          3 ≤ M.tutteConn X) :=
  rfl

/-- Characterization of `Matroid.WeaklyFourConnected`. -/
@[simp, grind =] theorem weaklyFourConnected_iff :
    M.WeaklyFourConnected ↔
      M.ThreeConnected ∧
        ∀ ⦃X : Set α⦄, X ⊆ M.E → 5 ≤ X.ncard → 5 ≤ (M.E \ X).ncard →
          3 ≤ M.tutteConn X :=
  Iff.rfl

/-- Every weakly `4`-connected matroid is Tutte `3`-connected. -/
lemma WeaklyFourConnected.threeConnected (h : M.WeaklyFourConnected) : M.ThreeConnected := h.1

/-- Equivalence between `WeaklyFourConnected` and the Tutte `3`-separation formulation: `M` is
weakly `4`-connected if and only if it is `3`-connected and every Tutte `3`-separation
`(X, M.E \ X)` has `X.ncard ≤ 4 ∨ (M.E \ X).ncard ≤ 4`. -/
theorem weaklyFourConnected_iff_isTutteSeparation :
    M.WeaklyFourConnected ↔
      M.ThreeConnected ∧
        ∀ X, M.IsTutteSeparation 3 X → X.ncard ≤ 4 ∨ (M.E \ X).ncard ≤ 4 := by
  rw [weaklyFourConnected_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h X hsep ↦ by_contra fun hnot ↦ ?_, fun h X hXE hX hXc ↦ ?_⟩
  · push Not at hnot
    have hconn := h hsep.subset_ground (by omega) (by omega)
    have hle := hsep.tutteConn_le
    omega
  · by_contra hlt
    have hsep : M.IsTutteSeparation 3 X :=
      isTutteSeparation_iff.mpr ⟨by omega, hXE, by omega, by omega, by omega⟩
    rcases h X hsep with h1 | h2 <;> omega

/-- Equivalent Tutte-connectivity formulation of `InternallyFourConnected`: `M` is internally
`4`-connected if and only if it is `3`-connected and `3 ≤ M.tutteConn X` whenever `X ⊆ M.E` with
`4 ≤ X.ncard` and `4 ≤ (M.E \ X).ncard`. -/
theorem internallyFourConnected_iff_forall_tutteConn :
    M.InternallyFourConnected ↔
      M.ThreeConnected ∧
        ∀ ⦃X : Set α⦄, X ⊆ M.E → 4 ≤ X.ncard → 4 ≤ (M.E \ X).ncard →
          3 ≤ M.tutteConn X := by
  rw [internallyFourConnected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h X hXE hX hXc ↦ by_contra fun hlt ↦ ?_,
    fun h X hsep ↦ by_contra fun hnot ↦ ?_⟩
  · have hsep : M.IsTutteSeparation 3 X :=
      isTutteSeparation_iff.mpr ⟨by omega, hXE, by omega, by omega, by omega⟩
    rcases h X hsep with h1 | h2 <;> omega
  · push Not at hnot
    have hconn := h hsep.subset_ground (by omega) (by omega)
    have hle := hsep.tutteConn_le
    omega

/-- Every internally `4`-connected matroid is weakly `4`-connected. -/
lemma InternallyFourConnected.weaklyFourConnected (h : M.InternallyFourConnected) :
    M.WeaklyFourConnected := by
  rw [weaklyFourConnected_iff_isTutteSeparation]
  exact ⟨h.threeConnected, fun X hsep ↦ (h.2 X hsep).imp (by omega) (by omega)⟩

/-- Whitney duality preserves weak `4`-connectivity on finite matroids. -/
lemma WeaklyFourConnected.dual [M.Finite] (h : M.WeaklyFourConnected) :
    M✶.WeaklyFourConnected := by
  rw [weaklyFourConnected_iff_isTutteSeparation] at h ⊢
  exact ⟨h.1.dual, fun X hsep ↦ by
    rw [dual_ground]; exact h.2 X (isTutteSeparation_dual_iff.mp hsep)⟩

/-- Weak `4`-connectivity of a finite matroid is invariant under Whitney duality. -/
theorem weaklyFourConnected_dual_iff [M.Finite] :
    M✶.WeaklyFourConnected ↔ M.WeaklyFourConnected :=
  ⟨fun h ↦ by simpa using h.dual, WeaklyFourConnected.dual⟩

private lemma WeaklyFourConnected.iso (h : M.WeaklyFourConnected) (e : M.Iso N) :
    N.WeaklyFourConnected := by
  rw [weaklyFourConnected_iff_isTutteSeparation] at h ⊢
  refine ⟨e.threeConnected_iff.mp h.1, fun Y hsep ↦ ?_⟩
  have hX := h.2 (e.symm.image Y) (hsep.iso_image e.symm)
  rwa [e.symm.ncard_image hsep.subset_ground, ← e.symm.image_ground, ← e.symm.image_sdiff,
    e.symm.ncard_image sdiff_subset] at hX

/-- Bundled matroid isomorphisms preserve weak `4`-connectivity. -/
theorem Iso.weaklyFourConnected_iff (e : M.Iso N) :
    M.WeaklyFourConnected ↔ N.WeaklyFourConnected :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves weak `4`-connectivity. -/
theorem IsIso.weaklyFourConnected_iff (h : M.IsIso N) :
    M.WeaklyFourConnected ↔ N.WeaklyFourConnected :=
  let ⟨e⟩ := h; e.weaklyFourConnected_iff

/-- `mapEquiv` preserves weak `4`-connectivity. -/
theorem mapEquiv_weaklyFourConnected_iff (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).WeaklyFourConnected ↔ M.WeaklyFourConnected :=
  (Iso.ofEquiv (M := M) (f := e) rfl).weaklyFourConnected_iff.symm

/-- `mapEquiv` preserves internal `4`-connectivity. -/
theorem mapEquiv_internallyFourConnected_iff (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).InternallyFourConnected ↔ M.InternallyFourConnected :=
  (Iso.ofEquiv (M := M) (f := e) rfl).internallyFourConnected_iff.symm

/-- The four-point line `unif 2 4` ($U_{2,4}$) is weakly `4`-connected. -/
theorem unif_two_four_weaklyFourConnected : (unif 2 4).WeaklyFourConnected :=
  unif_two_four_internallyFourConnected.weaklyFourConnected

/-- Non-vacuity and non-tautology witnesses for `Matroid.WeaklyFourConnected` on any nontrivial
carrier `α`. -/
theorem exists_weaklyFourConnected_and_not (α : Type*) [Nontrivial α] :
    (∃ M : Matroid α, M.Finite ∧ M.WeaklyFourConnected) ∧
    (∃ M : Matroid α, M.Finite ∧ ¬ M.WeaklyFourConnected) := by
  obtain ⟨M₁, _, hfin₁, _, _, _, h4⟩ :=
    exists_not_isTutteSeparation_and_internallyFourConnected α
  obtain ⟨M₂, _, hfin₂, _, hnot3, _⟩ :=
    exists_isTutteSeparation_and_not_internallyFourConnected α
  exact ⟨⟨M₁, hfin₁, h4.weaklyFourConnected⟩,
    ⟨M₂, hfin₂, fun hw ↦ hnot3 hw.threeConnected⟩⟩

end WeaklyFourConnected

end Matroid
