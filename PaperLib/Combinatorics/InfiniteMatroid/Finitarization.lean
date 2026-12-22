module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Combinatorics.Matroid.Minor.Order

/-!
# Finitarization, Cofinitarization, and Nearly Finitary Infinite Matroids

This module develops the finitarization and cofinitarization functors on arbitrary infinite
matroids `Matroid α` together with the minor-closed hierarchy of finitary, cofinitary, nearly
finitary, and nearly cofinitary matroids:

1. **Cofinitary matroids**: `Matroid.Cofinitary` characterizes matroids whose dual `M✶` is
   finitary (equivalently, every cocircuit of `M` is finite), with unconditional closure under
   restrictions, deletions, contractions, and arbitrary minors.
2. **Finitarization and cofinitarization**: `Matroid.finitarize` equips `M.E` with the finitary
   matroid whose independent sets are the subsets of `M.E` all of whose finite subsets are
   `M`-independent, so its circuits are precisely the finite circuits of `M` and every base of
   `M.finitarize` spans `M`. Dualizing defines `Matroid.cofinitarize`, whose independent sets are
   `M`-independent and whose cocircuits are the finite cocircuits of `M`. We establish compatibility
   with restrictions, deletions, and contractions, together with contraction rank comparisons.
3. **Nearly finitary and nearly cofinitary matroids**: `Matroid.NearlyFinitary` and
   `Matroid.NearlyCofinitary` capture matroids whose bases extend by finitely many elements to
   bases of `M.finitarize` (respectively, duals thereof). Via strong circuit elimination we prove
   the basis-trimming theorem `Matroid.NearlyFinitary.finite_diff_of_finitarize_indep_isBasis`,
   deduce simultaneous finite trimming for pairs of nearly finitary matroids, unconditional minor
   closure of all four classes (and cardinal-bounded minor closure), and finite-rank contraction
   transfer from `M.cofinitarize` and `M.finitarize` back to `M`.
4. **Class separations**: infinite uniform matroids `unifOn Set.univ 1` on `ℕ`, their duals, and
   countable direct sums `Matroid.sum'` on `ℕ × ℕ` strictly separate `Finitary`, `Cofinitary`,
   `NearlyFinitary`, and `NearlyCofinitary` under standard Lean axioms.

## Main declarations
- `Matroid.Cofinitary`, `Matroid.cofinitary_iff_forall_isCocircuit_finite`: cofinitary matroid
  typeclass and finite-cocircuit characterization.
- `Matroid.finitarize`, `Matroid.finitarize_isCircuit_iff`,
  `Matroid.IsBase.spanning_of_finitarize`, `Matroid.Indep.finitarize_contract`,
  `Matroid.contract_eRank_le_finitarize_contract_eRank`: finitarization construction, circuit
  characterization, spanning bases, and contraction rank bounds.
- `Matroid.cofinitarize`, `Matroid.Indep.of_cofinitarize`,
  `Matroid.cofinitarize_isCocircuit_iff`: cofinitarization construction, independence transfer,
  and finite-cocircuit characterization.
- `Matroid.NearlyFinitary`, `Matroid.NearlyCofinitary`,
  `Matroid.NearlyFinitary.finite_diff_of_finitarize_indep_isBasis`,
  `Matroid.NearlyFinitary.exists_common_indep_finite_diff`,
  `Matroid.isMinor_closed_cardinal_lt`,
  `Matroid.NearlyCofinitary.eRank_restrict_contract_lt_top`,
  `Matroid.eRank_restrict_contract_lt_top_of_finite_diff`: nearly (co)finitary classes, basis
  trimming, minor closure, and finite-rank contraction transfer.
- `Matroid.sum_dual`, `Matroid.sum_finitarize`, `Matroid.sum_cofinitarize`,
  `Matroid.sum_finitary_iff`, `Matroid.sum_cofinitary_iff`,
  `Matroid.sum_nearlyFinitary_iff`, `Matroid.sum_nearlyCofinitary_iff`,
  `Matroid.mapEquiv_symm`, `Matroid.mapEquiv_finitarize`, `Matroid.mapEquiv_cofinitarize`,
  `Matroid.mapEquiv_finitary_iff`, `Matroid.mapEquiv_cofinitary_iff`,
  `Matroid.mapEquiv_nearlyFinitary_iff`, `Matroid.mapEquiv_nearlyCofinitary_iff`: direct-sum and
  ground-equivalence functoriality and class-invariance equivalences.
- `Matroid.exists_finitary_nearlyCofinitary_not_cofinitary`,
  `Matroid.exists_cofinitary_nearlyFinitary_not_finitary`,
  `Matroid.exists_finitary_not_nearlyCofinitary`,
  `Matroid.exists_cofinitary_not_nearlyFinitary`: standard Lean axioms separation witnesses on `ℕ`
  and `ℕ × ℕ`.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Cofinitary Matroids and Minor Closure -/

section Cofinitary

variable {α : Type*} {M N : Matroid α} {C D E R K : Set α}

/-- A matroid `M` is cofinitary if its dual `M✶` is finitary, or equivalently if every cocircuit
of `M` is finite. -/
@[mk_iff] class Cofinitary (M : Matroid α) : Prop where
  /-- The dual matroid `M✶` is finitary. -/
  finitary_dual : M✶.Finitary

/-- Unfolded characterization of `Matroid.Cofinitary`. -/
lemma cofinitary_def : M.Cofinitary ↔ M✶.Finitary := cofinitary_iff M

/-- The dual of a cofinitary matroid is finitary. -/
instance instFinitaryDual [M.Cofinitary] : M✶.Finitary := Cofinitary.finitary_dual

/-- The dual of a finitary matroid is cofinitary. -/
instance instCofinitaryDual [M.Finitary] : M✶.Cofinitary :=
  ⟨by rwa [dual_dual]⟩

/-- Dualizing swaps `Cofinitary` with `Finitary`. -/
@[simp, grind =] lemma dual_cofinitary_iff : M✶.Cofinitary ↔ M.Finitary := by
  rw [cofinitary_iff, dual_dual]

/-- Every matroid on a finite ground set is cofinitary. -/
instance instCofinitaryOfFinite [M.Finite] : M.Cofinitary := ⟨inferInstance⟩

/-- Every loopy matroid `loopyOn E` is cofinitary. -/
instance instCofinitaryLoopyOn (E : Set α) : (loopyOn E).Cofinitary :=
  ⟨by rw [loopyOn_dual_eq]; infer_instance⟩

/-- Every free matroid `freeOn E` is cofinitary. -/
instance instCofinitaryFreeOn (E : Set α) : (freeOn E).Cofinitary :=
  ⟨by rw [freeOn_dual_eq]; infer_instance⟩

/-- Every cocircuit of a cofinitary matroid is finite. -/
lemma IsCocircuit.finite [M.Cofinitary] (hK : M.IsCocircuit K) : K.Finite :=
  IsCircuit.finite hK

/-- A matroid is cofinitary if and only if all of its cocircuits are finite. -/
theorem cofinitary_iff_forall_isCocircuit_finite :
    M.Cofinitary ↔ ∀ C, M.IsCocircuit C → C.Finite := by
  rw [cofinitary_iff, finitary_iff_forall_isCircuit_finite]

private lemma dual_restrict_indep_iff (M : Matroid α) (R I : Set α) :
    (M ↾ R)✶.Indep I ↔ I ⊆ R ∧ (M✶ ／ (M.E \ R)).Indep (I ∩ M.E) := by
  by_cases hIR : I ⊆ R
  · have hEq : M✶ ／ (M.E \ R) = (M ↾ (R ∩ M.E))✶ := by
      rw [← dual_delete, delete_eq_restrict, sdiff_sdiff_right_self, inter_comm]
    rw [and_iff_right hIR, hEq, ← coindep_def, ← coindep_def,
      coindep_iff_compl_spanning (by rwa [restrict_ground_eq]),
      coindep_iff_compl_spanning
        (by rw [restrict_ground_eq]; exact inter_subset_inter_left M.E hIR),
      restrict_ground_eq, restrict_ground_eq, restrict_spanning_iff',
      and_iff_left sdiff_subset, restrict_spanning_iff sdiff_subset inter_subset_right]
    have hcl : M.closure (R \ I) = M.closure ((R ∩ M.E) \ (I ∩ M.E)) := by
      rw [← M.closure_inter_ground (R \ I)]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      tauto
    rw [hcl]
  · refine iff_of_false (fun h ↦ hIR ?_) (fun h ↦ hIR h.1)
    simpa using h.subset_ground

/-- Every restriction `M ↾ R` of a cofinitary matroid is cofinitary (even when `R` contains
elements outside `M.E`, which become loops in `M ↾ R` and hence coloops in `(M ↾ R)✶`). -/
instance instCofinitaryRestrict [M.Cofinitary] (R : Set α) : (M ↾ R).Cofinitary := by
  refine ⟨⟨fun I hI ↦ (dual_restrict_indep_iff M R I).mpr ⟨fun e heI ↦ ?_, ?_⟩⟩⟩
  · have he := (dual_restrict_indep_iff M R {e}).mp
      (hI {e} (singleton_subset_iff.mpr heI) (finite_singleton e))
    exact singleton_subset_iff.mp he.1
  · refine indep_of_forall_finite_subset_indep (I ∩ M.E) fun J hJ hJfin ↦ ?_
    have hJM : J ∩ M.E = J := inter_eq_self_of_subset_left (hJ.trans inter_subset_right)
    have hJR := ((dual_restrict_indep_iff M R J).mp (hI J (hJ.trans inter_subset_left) hJfin)).2
    rwa [hJM] at hJR

/-- Every deletion `M ＼ D` of a cofinitary matroid is cofinitary. -/
instance instCofinitaryDelete [M.Cofinitary] (D : Set α) : (M ＼ D).Cofinitary :=
  inferInstanceAs (M ↾ (M.E \ D)).Cofinitary

/-- Every contraction `M ／ C` of a cofinitary matroid is cofinitary. -/
instance instCofinitaryContract [M.Cofinitary] (C : Set α) : (M ／ C).Cofinitary :=
  ⟨by rw [dual_contract]; infer_instance⟩

/-- Finitariness is preserved under taking minors. -/
theorem IsMinor.finitary [M.Finitary] (hNM : N ≤m M) : N.Finitary := by
  obtain ⟨C, D, rfl⟩ := hNM
  infer_instance

/-- Cofinitariness is preserved under restrictions. -/
theorem IsRestriction.cofinitary [M.Cofinitary] (hNM : N ≤r M) : N.Cofinitary := by
  obtain ⟨R, -, rfl⟩ := hNM
  infer_instance

/-- Cofinitariness is preserved under taking minors. -/
theorem IsMinor.cofinitary [M.Cofinitary] (hNM : N ≤m M) : N.Cofinitary := by
  obtain ⟨C, D, rfl⟩ := hNM
  infer_instance

end Cofinitary

/-! ### 2. Finitarization and Cofinitarization -/

section Finitarize

variable {α : Type*} {M : Matroid α} {I J B C D R S X E₀ : Set α}

/-- The finitarization of a matroid `M`, defined on ground set `M.E` so that a subset `I ⊆ M.E`
is independent if and only if every finite subset of `I` is independent in `M`. -/
def finitarize (M : Matroid α) : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment M.E
    (fun I ↦ I ⊆ M.E ∧ ∀ J ⊆ I, J.Finite → M.Indep J)
    ⟨empty_subset M.E, fun J hJ _ ↦ by rw [subset_empty_iff.mp hJ]; exact M.empty_indep⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, fun K hKI hKfin ↦ hJ.2 K (hKI.trans hIJ) hKfin⟩)
    (fun {I J} hI hIfin hJ hJfin hlt ↦ by
      have hIm : M.Indep I := hI.2 I Subset.rfl hIfin
      have hJm : M.Indep J := hJ.2 J Subset.rfl hJfin
      have henc : I.encard < J.encard := by
        rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq]
        exact Nat.cast_lt.mpr hlt
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hIm.augment hJm henc
      exact ⟨e, heJ, heI, hins.subset_ground, fun K hK _ ↦ hins.subset hK⟩)
    (fun I hI ↦
      ⟨fun e heI ↦
        ((hI {e} (singleton_subset_iff.mpr heI) (finite_singleton e)).2 {e} Subset.rfl
          (finite_singleton e)).subset_ground (mem_singleton e),
        fun J hJI hJfin ↦ (hI J hJI hJfin).2 J Subset.rfl hJfin⟩)
    (fun _ hI ↦ hI.1)).matroid

/-- The finitarization `M.finitarize` has the same ground set as `M`. -/
@[simp, grind =] lemma finitarize_ground (M : Matroid α) : M.finitarize.E = M.E := rfl

/-- Extensional characterization of `Matroid.finitarize` by its ground set and independent sets. -/
lemma finitarize_def (M : Matroid α) :
    M.finitarize.E = M.E ∧
      ∀ I, M.finitarize.Indep I ↔ I ⊆ M.E ∧ ∀ J ⊆ I, J.Finite → M.Indep J :=
  ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- A set `I` is independent in `M.finitarize` iff `I ⊆ M.E` and all finite subsets of `I` are
independent in `M`. -/
@[simp, grind =] lemma finitarize_indep_iff :
    M.finitarize.Indep I ↔ I ⊆ M.E ∧ ∀ J ⊆ I, J.Finite → M.Indep J := Iff.rfl

/-- Unfolded characterization of independence in `M.finitarize` for subsets of `M.E`. -/
lemma finitarize_indep_iff_of_subset_ground (hI : I ⊆ M.E := by aesop_mat) :
    M.finitarize.Indep I ↔ ∀ J ⊆ I, J.Finite → M.Indep J := by
  rw [finitarize_indep_iff, and_iff_right hI]

/-- The finitarization of any matroid is finitary. -/
instance instFinitaryFinitarize (M : Matroid α) : M.finitarize.Finitary := by
  rw [finitarize]
  infer_instance

/-- Every `M`-independent set is independent in `M.finitarize`. -/
lemma Indep.finitarize (hI : M.Indep I) : M.finitarize.Indep I :=
  finitarize_indep_iff.mpr ⟨hI.subset_ground, fun _ hJI _ ↦ hI.subset hJI⟩

/-- On finite sets, independence in `M.finitarize` coincides with independence in `M`. -/
lemma finitarize_indep_iff_of_finite (hI : I.Finite) : M.finitarize.Indep I ↔ M.Indep I :=
  ⟨fun h ↦ (finitarize_indep_iff.mp h).2 I Subset.rfl hI, Indep.finitarize⟩

/-- A set `D` is dependent in `M.finitarize` iff `D ⊆ M.E` and `D` contains a finite `M`-dependent
subset. -/
lemma finitarize_dep_iff : M.finitarize.Dep D ↔ D ⊆ M.E ∧ ∃ C ⊆ D, C.Finite ∧ M.Dep C := by
  rw [Dep, finitarize_ground, finitarize_indep_iff]
  refine ⟨fun ⟨hnot, hDE⟩ ↦ ⟨hDE, ?_⟩, fun ⟨hDE, C, hCD, hCfin, hC⟩ ↦
    ⟨fun h ↦ hC.not_indep (h.2 C hCD hCfin), hDE⟩⟩
  have hex : ∃ C ⊆ D, C.Finite ∧ ¬ M.Indep C := by
    by_contra! hall
    exact hnot ⟨hDE, hall⟩
  obtain ⟨C, hCD, hCfin, hC⟩ := hex
  exact ⟨C, hCD, hCfin, hC, hCD.trans hDE⟩

/-- On finite sets, dependence in `M.finitarize` coincides with dependence in `M`. -/
lemma finitarize_dep_iff_of_finite (hD : D.Finite) : M.finitarize.Dep D ↔ M.Dep D := by
  rw [Dep, Dep, finitarize_ground, finitarize_indep_iff_of_finite hD]

/-- The circuits of `M.finitarize` are precisely the finite circuits of `M`. -/
@[simp, grind =] theorem finitarize_isCircuit_iff :
    M.finitarize.IsCircuit C ↔ M.IsCircuit C ∧ C.Finite := by
  refine ⟨fun hC ↦ ?_, fun ⟨hC, hCfin⟩ ↦ ?_⟩
  · have hCfin : C.Finite := hC.finite
    refine ⟨isCircuit_iff_forall_ssubset.mpr ⟨(finitarize_dep_iff_of_finite hCfin).mp hC.dep,
      fun I hIC ↦ (finitarize_indep_iff_of_finite (hCfin.subset hIC.subset)).mp
        (hC.ssubset_indep hIC)⟩, hCfin⟩
  · exact isCircuit_iff_forall_ssubset.mpr
      ⟨(finitarize_dep_iff_of_finite hCfin).mpr hC.dep,
        fun I hIC ↦ (hC.ssubset_indep hIC).finitarize⟩

/-- Every base of `M.finitarize` is spanning in `M`. -/
theorem IsBase.spanning_of_finitarize (hB : M.finitarize.IsBase B) : M.Spanning B := by
  have hBE : B ⊆ M.E := finitarize_ground M ▸ hB.subset_ground
  rw [spanning_iff_ground_subset_closure hBE]
  intro e heE
  by_cases heB : e ∈ B
  · exact M.subset_closure B hBE heB
  · have hecl : e ∈ M.finitarize.closure B := by
      rw [hB.closure_eq, finitarize_ground]
      exact heE
    obtain ⟨C, hCB, hCf, heC⟩ := (mem_closure_iff_exists_isCircuit heB).mp hecl
    exact (mem_closure_iff_exists_isCircuit heB).mpr
      ⟨C, hCB, (finitarize_isCircuit_iff.mp hCf).1, heC⟩

/-- Every spanning set of `M.finitarize` is spanning in `M`. -/
lemma Spanning.of_finitarize (hS : M.finitarize.Spanning S) : M.Spanning S := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_isBase_subset
  exact hB.spanning_of_finitarize.superset hBS (finitarize_ground M ▸ hS.subset_ground)

/-- Finitarization fixes finitary matroids. -/
@[simp] lemma finitarize_eq_self (M : Matroid α) [M.Finitary] : M.finitarize = M :=
  ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ by
    rw [finitarize_indep_iff, and_iff_right hIE, ← indep_iff_forall_finite_subset_indep]

/-- A matroid equals its finitarization if and only if it is finitary. -/
lemma finitarize_eq_self_iff : M.finitarize = M ↔ M.Finitary :=
  ⟨fun h ↦ h ▸ inferInstance, fun _ ↦ M.finitarize_eq_self⟩

/-- Finitarization is idempotent. -/
lemma finitarize_finitarize (M : Matroid α) : M.finitarize.finitarize = M.finitarize :=
  M.finitarize.finitarize_eq_self

/-- Finitarization commutes with restriction to any set `R`. -/
@[simp] theorem restrict_finitarize (M : Matroid α) (R : Set α) :
    (M ↾ R).finitarize = M.finitarize ↾ R := by
  refine ext_indep rfl fun I (hIR : I ⊆ R) ↦ ?_
  rw [finitarize_indep_iff, restrict_ground_eq, restrict_indep_iff, finitarize_indep_iff,
    and_iff_right hIR, and_iff_left hIR]
  refine ⟨fun h ↦ ⟨fun e heI ↦ ?_, fun J hJI hJfin ↦ (h J hJI hJfin).1⟩,
    fun h J hJI hJfin ↦ ⟨h.2 J hJI hJfin, hJI.trans hIR⟩⟩
  exact (h {e} (singleton_subset_iff.mpr heI) (finite_singleton e)).1.subset_ground
    (mem_singleton e)

/-- Finitarization commutes with deletion of any set `D`. -/
@[simp] theorem delete_finitarize (M : Matroid α) (D : Set α) :
    (M ＼ D).finitarize = M.finitarize ＼ D := by
  rw [delete_eq_restrict, delete_eq_restrict, restrict_finitarize, finitarize_ground]

/-- Every set independent in `M ／ X` remains independent in `M.finitarize ／ X`. -/
theorem Indep.finitarize_contract (hJ : (M ／ X).Indep J) : (M.finitarize ／ X).Indep J := by
  obtain ⟨BX', hBX'⟩ := M.finitarize.exists_isBasis' X
  have hJG : J ⊆ M.E \ X := hJ.subset_ground
  have hdj : Disjoint X J := (subset_sdiff.mp hJG).2.symm
  rw [hBX'.contract_indep_iff]
  refine ⟨finitarize_indep_iff.mpr ⟨union_subset (hJG.trans sdiff_subset)
    (finitarize_ground M ▸ hBX'.indep.subset_ground), fun F hF hFfin ↦ ?_⟩, hdj⟩
  have hFB : M.Indep (F ∩ BX') :=
    (finitarize_indep_iff.mp hBX'.indep).2 (F ∩ BX') inter_subset_right (hFfin.inter_of_left BX')
  obtain ⟨BX, hBX, hsub⟩ := hFB.subset_isBasis'_of_subset (inter_subset_right.trans hBX'.subset)
  have hJBX : M.Indep (J ∪ BX) := (hBX.contract_indep_iff.mp hJ).1
  refine hJBX.subset fun e heF ↦ ?_
  rcases hF heF with heJ | heBX'
  · exact Or.inl heJ
  · exact Or.inr (hsub ⟨heF, heBX'⟩)

/-- Independence in `(M ／ X).finitarize` implies independence in `M.finitarize ／ X`. -/
theorem Indep.finitarize_contract_of_contract_finitarize (hJ : (M ／ X).finitarize.Indep J) :
    (M.finitarize ／ X).Indep J :=
  indep_of_forall_finite_subset_indep J fun F hFJ hFfin ↦
    ((finitarize_indep_iff.mp hJ).2 F hFJ hFfin).finitarize_contract

/-- The `ℕ∞`-rank of `M` is at most the `ℕ∞`-rank of `M.finitarize`. -/
lemma le_finitarize_eRank (M : Matroid α) : M.eRank ≤ M.finitarize.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rw [← hB.encard_eq_eRank]
  exact hB.indep.finitarize.encard_le_eRank

/-- Contracting `X` in `M` has `ℕ∞`-rank at most that of contracting `X` in `M.finitarize`. -/
theorem contract_eRank_le_finitarize_contract_eRank (M : Matroid α) (X : Set α) :
    (M ／ X).eRank ≤ (M.finitarize ／ X).eRank := by
  obtain ⟨B, hB⟩ := (M ／ X).exists_isBase
  rw [← hB.encard_eq_eRank]
  exact hB.indep.finitarize_contract.encard_le_eRank

/-- Restricting to `E₀` and contracting `X` in `M` has `ℕ∞`-rank at most the corresponding minor
of `M.finitarize`. -/
theorem restrict_contract_eRank_le_finitarize (M : Matroid α) (E₀ X : Set α) :
    ((M ↾ E₀) ／ X).eRank ≤ ((M.finitarize ↾ E₀) ／ X).eRank := by
  rw [← restrict_finitarize]
  exact contract_eRank_le_finitarize_contract_eRank (M ↾ E₀) X

/-- The cofinitarization of `M`, defined as the dual of the finitarization of `M✶`. -/
def cofinitarize (M : Matroid α) : Matroid α := (M✶.finitarize)✶

/-- Unfolded definition of `Matroid.cofinitarize`. -/
lemma cofinitarize_def (M : Matroid α) : M.cofinitarize = (M✶.finitarize)✶ := rfl

/-- The cofinitarization `M.cofinitarize` has the same ground set as `M`. -/
@[simp, grind =] lemma cofinitarize_ground (M : Matroid α) : M.cofinitarize.E = M.E := rfl

/-- The cofinitarization of any matroid is cofinitary. -/
instance instCofinitaryCofinitarize (M : Matroid α) : M.cofinitarize.Cofinitary :=
  ⟨by rw [cofinitarize_def, dual_dual]; infer_instance⟩

/-- Cofinitarizing `M✶` equals dualizing `M.finitarize`. -/
@[simp] lemma cofinitarize_dual (M : Matroid α) : M✶.cofinitarize = (M.finitarize)✶ := by
  rw [cofinitarize_def, dual_dual]

/-- Finitarizing `M✶` equals dualizing `M.cofinitarize`. -/
@[simp] lemma finitarize_dual (M : Matroid α) : M✶.finitarize = (M.cofinitarize)✶ := by
  rw [cofinitarize_def, dual_dual]

/-- Dualizing `M.cofinitarize` recovers `M✶.finitarize`. -/
lemma dual_cofinitarize (M : Matroid α) : M.cofinitarize✶ = M✶.finitarize := by
  rw [cofinitarize_def, dual_dual]

/-- Every set independent in `M.cofinitarize` is independent in `M`. -/
theorem Indep.of_cofinitarize (hI : M.cofinitarize.Indep I) : M.Indep I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBE : B ⊆ M.E := cofinitarize_ground M ▸ hB.subset_ground
  have hBdual : M✶.finitarize.IsBase (M.E \ B) := by
    rw [cofinitarize_def, dual_isBase_iff'] at hB
    exact hB.1
  have hspan : M✶.Spanning (M.E \ B) := hBdual.spanning_of_finitarize
  have hco : M✶.Coindep (M✶.E \ (M.E \ B)) := hspan.compl_coindep
  rw [dual_coindep_iff, dual_ground, sdiff_sdiff_cancel_left hBE] at hco
  exact hco.subset hIB

/-- Coindependence in `M.cofinitarize` holds iff every finite subset is coindependent in `M`. -/
@[simp, grind =] lemma cofinitarize_coindep_iff :
    M.cofinitarize.Coindep X ↔ X ⊆ M.E ∧ ∀ J ⊆ X, J.Finite → M.Coindep J := by
  rw [coindep_def, cofinitarize_def, dual_dual, finitarize_indep_iff, dual_ground]

/-- The cocircuits of `M.cofinitarize` are precisely the finite cocircuits of `M`. -/
@[simp, grind =] theorem cofinitarize_isCocircuit_iff :
    M.cofinitarize.IsCocircuit C ↔ M.IsCocircuit C ∧ C.Finite := by
  rw [isCocircuit_def, cofinitarize_def, dual_dual, finitarize_isCircuit_iff, isCocircuit_def]

/-- Cofinitarization fixes cofinitary matroids. -/
@[simp] lemma cofinitarize_eq_self (M : Matroid α) [M.Cofinitary] : M.cofinitarize = M := by
  rw [cofinitarize_def, finitarize_eq_self, dual_dual]

/-- A matroid equals its cofinitarization if and only if it is cofinitary. -/
lemma cofinitarize_eq_self_iff : M.cofinitarize = M ↔ M.Cofinitary :=
  ⟨fun h ↦ h ▸ inferInstance, fun _ ↦ M.cofinitarize_eq_self⟩

/-- Cofinitarization is idempotent. -/
lemma cofinitarize_cofinitarize (M : Matroid α) : M.cofinitarize.cofinitarize = M.cofinitarize :=
  M.cofinitarize.cofinitarize_eq_self

/-- Cofinitarization commutes with contraction of any set `C`. -/
@[simp] theorem contract_cofinitarize (M : Matroid α) (C : Set α) :
    (M ／ C).cofinitarize = M.cofinitarize ／ C := by
  rw [cofinitarize_def, dual_contract, delete_finitarize, finitarize_dual, dual_delete_dual]

end Finitarize

/-! ### 3. Nearly Finitary & Nearly Cofinitary Matroids, Minor Closure, and Rank Transfer -/

section NearlyFinitary

variable {α : Type*} {M : Matroid α} {I I' B : Set α}

/-- A matroid `M` is nearly finitary if every base of `M` can be extended to a base of
`M.finitarize` by adding finitely many elements. -/
@[mk_iff] class NearlyFinitary (M : Matroid α) : Prop where
  /-- Every base of `M` extends to a base of `M.finitarize` with finite set difference. -/
  exists_isBase_finitarize :
    ∀ ⦃B⦄, M.IsBase B → ∃ B', M.finitarize.IsBase B' ∧ B ⊆ B' ∧ (B' \ B).Finite

/-- Unfolded characterization of `Matroid.NearlyFinitary`. -/
lemma nearlyFinitary_def :
    M.NearlyFinitary ↔
      ∀ ⦃B⦄, M.IsBase B → ∃ B', M.finitarize.IsBase B' ∧ B ⊆ B' ∧ (B' \ B).Finite :=
  nearlyFinitary_iff M

/-- Every base of a nearly finitary matroid `M` extends by finitely many elements to a base of
`M.finitarize`. -/
lemma IsBase.exists_isBase_finitarize [M.NearlyFinitary] (hB : M.IsBase B) :
    ∃ B', M.finitarize.IsBase B' ∧ B ⊆ B' ∧ (B' \ B).Finite :=
  NearlyFinitary.exists_isBase_finitarize hB

/-- A matroid `M` is nearly cofinitary if its dual `M✶` is nearly finitary. -/
@[mk_iff] class NearlyCofinitary (M : Matroid α) : Prop where
  /-- The dual matroid `M✶` is nearly finitary. -/
  nearlyFinitary_dual : M✶.NearlyFinitary

/-- Unfolded characterization of `Matroid.NearlyCofinitary`. -/
lemma nearlyCofinitary_def : M.NearlyCofinitary ↔ M✶.NearlyFinitary := nearlyCofinitary_iff M

/-- Every finitary matroid is nearly finitary. -/
instance instNearlyFinitaryOfFinitary [M.Finitary] : M.NearlyFinitary :=
  ⟨fun B hB ↦ ⟨B, by rwa [finitarize_eq_self], Subset.rfl, by simp⟩⟩

/-- The dual of a nearly cofinitary matroid is nearly finitary. -/
instance instNearlyFinitaryDual [M.NearlyCofinitary] : M✶.NearlyFinitary :=
  NearlyCofinitary.nearlyFinitary_dual

/-- The dual of a nearly finitary matroid is nearly cofinitary. -/
instance instNearlyCofinitaryDual [M.NearlyFinitary] : M✶.NearlyCofinitary :=
  ⟨by rwa [dual_dual]⟩

/-- Dualizing swaps `NearlyCofinitary` with `NearlyFinitary`. -/
@[simp, grind =] lemma dual_nearlyCofinitary_iff : M✶.NearlyCofinitary ↔ M.NearlyFinitary := by
  rw [nearlyCofinitary_iff, dual_dual]

/-- Every cofinitary matroid is nearly cofinitary. -/
instance instNearlyCofinitaryOfCofinitary [M.Cofinitary] : M.NearlyCofinitary :=
  ⟨inferInstance⟩

/-- Every matroid on a finite ground set is nearly finitary. -/
instance instNearlyFinitaryOfFinite [M.Finite] : M.NearlyFinitary := inferInstance

/-- Every matroid on a finite ground set is nearly cofinitary. -/
instance instNearlyCofinitaryOfFinite [M.Finite] : M.NearlyCofinitary := inferInstance

/-- Every finite-rank matroid is nearly cofinitary: each base `B` of `M✶` has finite complement
`M.E \ B`, so any extension of `B` inside `M.E` adds only finitely many elements. -/
instance instNearlyCofinitaryOfRankFinite [M.RankFinite] : M.NearlyCofinitary := by
  refine ⟨⟨fun B hB ↦ ?_⟩⟩
  have hcompl : (M.E \ B).Finite := hB.compl_isBase_of_dual.finite
  obtain ⟨B', hB', hBB'⟩ := hB.indep.finitarize.exists_isBase_superset
  have hB'E : B' ⊆ M.E := by simpa using hB'.subset_ground
  exact ⟨B', hB', hBB', hcompl.subset (sdiff_subset_sdiff_left hB'E)⟩

private lemma not_isCircuit_mem_sdiff_subset_union {B I I' C : Set α} {b : α}
    (hB : M.Indep B) (hI : M.IsBasis I I') (hIB : I ⊆ B) (hb : b ∈ B \ I')
    (hC : M.IsCircuit C) (hbC : b ∈ C) (hCsub : C ⊆ B ∪ I') (hfin : (C ∩ (I' \ I)).Finite) :
    False := by
  have haux : ∀ m : ℕ, ∀ D : Set α, M.IsCircuit D → b ∈ D → D ⊆ B ∪ I' →
      (D ∩ (I' \ I)).Finite → (D ∩ (I' \ I)).ncard = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro D hD hbD hDsub hDfin hcard
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hemp : D ∩ (I' \ I) = ∅ := (ncard_eq_zero hDfin).mp hcard
        have hDB : D ⊆ B := by
          intro z hzD
          rcases hDsub hzD with hzB | hzI'
          · exact hzB
          · by_cases hzI : z ∈ I
            · exact hIB hzI
            · exact False.elim (eq_empty_iff_forall_notMem.mp hemp z ⟨hzD, hzI', hzI⟩)
        exact hD.not_indep (hB.subset hDB)
      · have hne : (D ∩ (I' \ I)).Nonempty := nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨x, hxD, hxI', hxI⟩ := hne
        have hC₀ : M.IsCircuit (M.fundCircuit x I) :=
          hI.indep.fundCircuit_isCircuit (hI.subset_closure hxI') hxI
        have hxC₀ : x ∈ M.fundCircuit x I := M.mem_fundCircuit x I
        have hC₀I' : M.fundCircuit x I ⊆ I' :=
          (M.fundCircuit_subset_insert x I).trans (insert_subset hxI' hI.subset)
        have hbC₀ : b ∉ M.fundCircuit x I := fun hb0 ↦ hb.2 (hC₀I' hb0)
        obtain ⟨D', hD'sub, hD', hbD'⟩ := hD.strong_elimination hC₀ hxD hxC₀ hbD hbC₀
        have hD'BU : D' ⊆ B ∪ I' :=
          hD'sub.trans (sdiff_subset.trans (union_subset hDsub (hC₀I'.trans subset_union_right)))
        have hD'inter : D' ∩ (I' \ I) ⊆ (D ∩ (I' \ I)) \ {x} := by
          rintro z ⟨hzD', hzI', hzI⟩
          obtain ⟨hzU, hzx⟩ := hD'sub hzD'
          refine ⟨⟨?_, hzI', hzI⟩, hzx⟩
          rcases hzU with hzD | hzC₀
          · exact hzD
          · rcases M.fundCircuit_subset_insert x I hzC₀ with rfl | hzImem
            · exact False.elim (hzx rfl)
            · exact False.elim (hzI hzImem)
        have hD'fin : (D' ∩ (I' \ I)).Finite := hDfin.sdiff.subset hD'inter
        have hlt : (D' ∩ (I' \ I)).ncard < m := by
          calc
            (D' ∩ (I' \ I)).ncard ≤ ((D ∩ (I' \ I)) \ {x}).ncard :=
              ncard_le_ncard hD'inter hDfin.sdiff
            _ < (D ∩ (I' \ I)).ncard := ncard_sdiff_singleton_lt_of_mem ⟨hxD, hxI', hxI⟩ hDfin
            _ = m := hcard
        exact ih _ hlt D' hD' hbD' hD'BU hD'fin rfl
  exact haux _ C hC hbC hCsub hfin rfl

/-- **Basis-Trimming for Nearly Finitary Matroids**: if `M` is nearly finitary, `I'` is
independent in `M.finitarize`, and `I` is a basis of `I'` in `M`, then `I' \ I` is finite. -/
theorem NearlyFinitary.finite_diff_of_finitarize_indep_isBasis [M.NearlyFinitary]
    (hI' : M.finitarize.Indep I') (hI : M.IsBasis I I') : (I' \ I).Finite := by
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hBI' : B ∩ I' = I :=
    (hI.eq_of_subset_indep (hB.indep.subset inter_subset_left) (subset_inter hIB hI.subset)
      inter_subset_right).symm
  have hBUI' : M.finitarize.Indep (B ∪ I') := by
    by_contra hnot
    have hdep : M.finitarize.Dep (B ∪ I') :=
      (not_indep_iff (union_subset (by simpa using hB.subset_ground) hI'.subset_ground)).mp hnot
    obtain ⟨C, hCsub, hCf⟩ := hdep.exists_isCircuit_subset
    obtain ⟨hC, hCfin⟩ := finitarize_isCircuit_iff.mp hCf
    have hnotCI' : ¬ C ⊆ I' := fun hCI' ↦ hCf.not_indep (hI'.subset hCI')
    obtain ⟨b, hbC, hbI'⟩ := not_subset.mp hnotCI'
    have hbB : b ∈ B := (hCsub hbC).resolve_right hbI'
    exact not_isCircuit_mem_sdiff_subset_union hB.indep hI hIB ⟨hbB, hbI'⟩ hC hbC hCsub
      (hCfin.subset inter_subset_left)
  obtain ⟨B', hB', hBB', hB'fin⟩ := hB.exists_isBase_finitarize
  have hB'con : (M.finitarize ／ B).IsBase (B' \ B) :=
    hB.indep.finitarize.contract_isBase_iff.mpr ⟨by rwa [sdiff_union_of_subset hBB'],
      disjoint_sdiff_left⟩
  have hrf : (M.finitarize ／ B).RankFinite := ⟨B' \ B, hB'con, hB'fin⟩
  have hIcon : (M.finitarize ／ B).Indep (I' \ B) :=
    hB.indep.finitarize.contract_indep_iff.mpr
      ⟨disjoint_sdiff_left, by rwa [sdiff_union_self, union_comm]⟩
  have hsdiff_eq : I' \ I = I' \ B := by ext x; simp [← hBI']
  rw [hsdiff_eq]
  exact hIcon.finite

/-- Simultaneous finite-deletion trimming for two nearly finitary matroids: any set `I'`
independent in both `M₀.finitarize` and `M₁.finitarize` contains a common independent subset
`I ⊆ I'` of `M₀` and `M₁` with `I' \ I` finite. -/
theorem NearlyFinitary.exists_common_indep_finite_diff {M₀ M₁ : Matroid α}
    [M₀.NearlyFinitary] [M₁.NearlyFinitary] (h₀ : M₀.finitarize.Indep I')
    (h₁ : M₁.finitarize.Indep I') :
    ∃ I ⊆ I', M₀.Indep I ∧ M₁.Indep I ∧ (I' \ I).Finite := by
  have hI'E₀ : I' ⊆ M₀.E := finitarize_ground M₀ ▸ h₀.subset_ground
  obtain ⟨I₁, hI₁⟩ := M₀.exists_isBasis I'
  have hfin₁ : (I' \ I₁).Finite := NearlyFinitary.finite_diff_of_finitarize_indep_isBasis h₀ hI₁
  have h₁_sub : M₁.finitarize.Indep I₁ := h₁.subset hI₁.subset
  have hI₁E₁ : I₁ ⊆ M₁.E := finitarize_ground M₁ ▸ h₁_sub.subset_ground
  obtain ⟨I, hI⟩ := M₁.exists_isBasis I₁
  have hfin₂ : (I₁ \ I).Finite :=
    NearlyFinitary.finite_diff_of_finitarize_indep_isBasis h₁_sub hI
  refine ⟨I, hI.subset.trans hI₁.subset, hI₁.indep.subset hI.subset, hI.indep, ?_⟩
  refine (hfin₁.union hfin₂).subset fun x hx ↦ ?_
  by_cases hx₁ : x ∈ I₁
  · exact Or.inr ⟨hx₁, hx.2⟩
  · exact Or.inl ⟨hx.1, hx₁⟩

end NearlyFinitary

section MinorClosure

variable {α : Type*} {M N : Matroid α}

/-- Every restriction `M ↾ R` of a nearly finitary matroid is nearly finitary. -/
instance instNearlyFinitaryRestrict [M.NearlyFinitary] (R : Set α) :
    (M ↾ R).NearlyFinitary := by
  refine ⟨fun B hB ↦ ?_⟩
  have hBbasis : M.IsBasis B (R ∩ M.E) :=
    isBasis'_iff_isBasis_inter_ground.mp (isBase_restrict_iff'.mp hB)
  obtain ⟨B', hB', hBB'⟩ := hB.indep.finitarize.exists_isBase_superset
  have hB'ind : (M.finitarize ↾ R).Indep B' := by
    simpa only [restrict_finitarize] using hB'.indep
  obtain ⟨hB'f, hB'R⟩ := restrict_indep_iff.mp hB'ind
  have hB'RE : B' ⊆ R ∩ M.E :=
    subset_inter hB'R (finitarize_ground M ▸ hB'f.subset_ground)
  have hBB'basis : M.IsBasis B B' := hBbasis.isBasis_subset hBB' hB'RE
  exact ⟨B', hB', hBB', NearlyFinitary.finite_diff_of_finitarize_indep_isBasis hB'f hBB'basis⟩

/-- Every deletion `M ＼ D` of a nearly finitary matroid is nearly finitary. -/
instance instNearlyFinitaryDelete [M.NearlyFinitary] (D : Set α) :
    (M ＼ D).NearlyFinitary :=
  inferInstanceAs (M ↾ (M.E \ D)).NearlyFinitary

private lemma IsBasis'.contract_isBase_iff {I X J : Set α} (hI : M.IsBasis' I X) :
    (M ／ X).IsBase J ↔ M.IsBase (J ∪ I) ∧ Disjoint X J := by
  rw [isBase_iff_maximal_indep, isBase_iff_maximal_indep, maximal_subset_iff, maximal_subset_iff]
  simp_rw [hI.contract_indep_iff]
  refine ⟨fun ⟨⟨hJI, hdj⟩, hmax⟩ ↦ ⟨⟨hJI, fun K hK hJIK ↦ ?_⟩, hdj⟩,
    fun ⟨⟨hJI, hmax⟩, hdj⟩ ↦ ⟨⟨hJI, hdj⟩, fun K ⟨hKI, hdjK⟩ hJK ↦ ?_⟩⟩
  · have hIKX : K ∩ X = I :=
      (hI.eq_of_subset_indep (hK.subset inter_subset_left)
        (subset_inter (subset_union_right.trans hJIK) hI.subset) inter_subset_right).symm
    have hKunion : (K \ X) ∪ I = K := by
      rw [← hIKX, sdiff_union_inter]
    have hKcon : M.Indep ((K \ X) ∪ I) ∧ Disjoint X (K \ X) :=
      ⟨by rwa [hKunion], disjoint_sdiff_right⟩
    have hJKX : J ⊆ K \ X :=
      subset_sdiff.mpr ⟨subset_union_left.trans hJIK, hdj.symm⟩
    have hJeq : J = K \ X := hmax hKcon hJKX
    rw [← hKunion, ← hJeq]
  · have hEq : J ∪ I = K ∪ I := hmax hKI (union_subset_union_left I hJK)
    have hdjJI : Disjoint J I := (hdj.mono_left hI.subset).symm
    have hdjKI : Disjoint K I := (hdjK.mono_left hI.subset).symm
    have hsdiff := congr_arg (· \ I) hEq
    rwa [union_sdiff_distrib, hdjJI.sdiff_eq_left, sdiff_self, union_empty,
      union_sdiff_distrib, hdjKI.sdiff_eq_left, sdiff_self, union_empty] at hsdiff

/-- Every contraction `M ／ C` of a nearly finitary matroid is nearly finitary. -/
instance instNearlyFinitaryContract [M.NearlyFinitary] (C : Set α) :
    (M ／ C).NearlyFinitary := by
  refine ⟨fun J hJ ↦ ?_⟩
  obtain ⟨J', hJ', hJJ'⟩ := hJ.indep.finitarize.exists_isBase_superset
  have hJ'con : (M.finitarize ／ C).Indep J' :=
    hJ'.indep.finitarize_contract_of_contract_finitarize
  obtain ⟨BC, hBC⟩ := M.exists_isBasis' C
  obtain ⟨hJBC, _⟩ := (hBC.contract_isBase_iff.mp hJ)
  obtain ⟨BC', hBC', hBCsub⟩ := hBC.indep.finitarize.subset_isBasis'_of_subset hBC.subset
  obtain ⟨hJ'BC', hdjCJ'⟩ := hBC'.contract_indep_iff.mp hJ'con
  have hsub : J ∪ BC ⊆ J' ∪ BC' := union_subset_union hJJ' hBCsub
  have hU_ground : J' ∪ BC' ⊆ M.E := finitarize_ground M ▸ hJ'BC'.subset_ground
  have hbasis : M.IsBasis (J ∪ BC) (J' ∪ BC') :=
    hJBC.isBasis_ground.isBasis_subset hsub hU_ground
  have hfin : ((J' ∪ BC') \ (J ∪ BC)).Finite :=
    NearlyFinitary.finite_diff_of_finitarize_indep_isBasis hJ'BC' hbasis
  refine ⟨J', hJ', hJJ', hfin.subset fun x hx ↦ ⟨Or.inl hx.1, fun hxU ↦ ?_⟩⟩
  rcases hxU with hxJ | hxBC
  · exact hx.2 hxJ
  · exact hdjCJ'.ne_of_mem (hBC.subset hxBC) hx.1 rfl

/-- Every deletion `M ＼ D` of a nearly cofinitary matroid is nearly cofinitary. -/
instance instNearlyCofinitaryDelete [M.NearlyCofinitary] (D : Set α) :
    (M ＼ D).NearlyCofinitary :=
  ⟨by rw [dual_delete]; infer_instance⟩

/-- Every contraction `M ／ C` of a nearly cofinitary matroid is nearly cofinitary. -/
instance instNearlyCofinitaryContract [M.NearlyCofinitary] (C : Set α) :
    (M ／ C).NearlyCofinitary :=
  ⟨by rw [dual_contract]; infer_instance⟩

private lemma isBase_of_indep_inter_iff {P N : Matroid α} {R E B : Set α}
    (hNE : N.E = R ∩ E) (hP : ∀ I, P.Indep I ↔ I ⊆ R ∧ N.Indep (I ∩ E)) :
    P.IsBase B ↔ R \ E ⊆ B ∧ B ⊆ R ∧ N.IsBase (B ∩ E) := by
  rw [isBase_iff_maximal_indep, isBase_iff_maximal_indep, maximal_subset_iff, maximal_subset_iff]
  simp_rw [hP]
  refine ⟨fun ⟨⟨hBR, hBE⟩, hmax⟩ ↦ ⟨fun x hx ↦ ?_, hBR, hBE, fun K hK hBK ↦ ?_⟩,
    fun ⟨hRE, hBR, hBE, hmax⟩ ↦ ⟨⟨hBR, hBE⟩, fun I ⟨hIR, hIE⟩ hBI ↦ ?_⟩⟩
  · have hins : insert x B ⊆ R ∧ N.Indep (insert x B ∩ E) := by
      refine ⟨insert_subset hx.1 hBR, ?_⟩
      rwa [insert_inter_of_notMem hx.2]
    exact hmax hins (subset_insert x B) ▸ mem_insert x B
  · have hKRE : K ⊆ R ∩ E := hNE ▸ hK.subset_ground
    have hKR : K ∪ (R \ E) ⊆ R := union_subset (hKRE.trans inter_subset_left) sdiff_subset
    have hKE_eq : (K ∪ (R \ E)) ∩ E = K := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty,
        inter_eq_self_of_subset_left (hKRE.trans inter_subset_right)]
    have hBKu : B ⊆ K ∪ (R \ E) := fun y hy ↦ by
      by_cases hyE : y ∈ E
      · exact Or.inl (hBK ⟨hy, hyE⟩)
      · exact Or.inr ⟨hBR hy, hyE⟩
    have hEq := hmax ⟨hKR, by rwa [hKE_eq]⟩ hBKu
    rw [← hKE_eq, ← hEq]
  · have hBE_eq : B ∩ E = I ∩ E := hmax hIE (inter_subset_inter_left E hBI)
    refine hBI.antisymm fun y hyI ↦ ?_
    by_cases hyE : y ∈ E
    · exact (hBE_eq.symm ▸ ⟨hyI, hyE⟩ : y ∈ B ∩ E).1
    · exact hRE ⟨hIR hyI, hyE⟩

/-- Every restriction `M ↾ R` of a nearly cofinitary matroid is nearly cofinitary (unconditionally
for all `R : Set α`). -/
instance instNearlyCofinitaryRestrict [M.NearlyCofinitary] (R : Set α) :
    (M ↾ R).NearlyCofinitary := by
  refine ⟨⟨fun B hB ↦ ?_⟩⟩
  set N := M✶ ／ (M.E \ R)
  have hNE : N.E = R ∩ M.E := by
    change M.E \ (M.E \ R) = R ∩ M.E
    rw [sdiff_sdiff_right_self, inter_comm]
  have hPf : ∀ I, ((M ↾ R)✶).finitarize.Indep I ↔ I ⊆ R ∧ N.finitarize.Indep (I ∩ M.E) := by
    intro I
    rw [finitarize_indep_iff, dual_ground, restrict_ground_eq, finitarize_indep_iff, hNE]
    simp_rw [dual_restrict_indep_iff]
    refine ⟨fun ⟨hIR, hfin⟩ ↦ ⟨hIR, inter_subset_inter_left M.E hIR, fun K hK hKfin ↦ ?_⟩,
      fun ⟨hIR, _, hfin⟩ ↦ ⟨hIR, fun J hJI hJfin ↦ ⟨hJI.trans hIR,
        hfin (J ∩ M.E) (inter_subset_inter_left M.E hJI) (hJfin.inter_of_left M.E)⟩⟩⟩
    have hKM : K ∩ M.E = K := inter_eq_self_of_subset_left (hK.trans inter_subset_right)
    simpa only [hKM] using (hfin K (hK.trans inter_subset_left) hKfin).2
  obtain ⟨hREB, hBR, hBN⟩ :=
    (isBase_of_indep_inter_iff hNE (dual_restrict_indep_iff M R)).mp hB
  obtain ⟨B₀', hB₀', hBB₀', hfin₀⟩ := hBN.exists_isBase_finitarize
  have hB₀'RE : B₀' ⊆ R ∩ M.E := hNE ▸ finitarize_ground N ▸ hB₀'.subset_ground
  refine ⟨B₀' ∪ (R \ M.E), (isBase_of_indep_inter_iff (finitarize_ground N ▸ hNE) hPf).mpr
    ⟨subset_union_right, union_subset (hB₀'RE.trans inter_subset_left) sdiff_subset, ?_⟩,
    fun x hx ↦ ?_, hfin₀.subset fun x hx ↦ ?_⟩
  · have hEq : (B₀' ∪ (R \ M.E)) ∩ M.E = B₀' := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty,
        inter_eq_self_of_subset_left (hB₀'RE.trans inter_subset_right)]
    rwa [hEq]
  · by_cases hxE : x ∈ M.E
    · exact Or.inl (hBB₀' ⟨hx, hxE⟩)
    · exact Or.inr ⟨hBR hx, hxE⟩
  · rcases hx.1 with hxB₀' | hxRE
    · exact ⟨hxB₀', fun hxBM ↦ hx.2 hxBM.1⟩
    · exact False.elim (hx.2 (hREB hxRE))

/-- Nearly finitariness is preserved under taking minors. -/
theorem IsMinor.nearlyFinitary [M.NearlyFinitary] (hNM : N ≤m M) : N.NearlyFinitary := by
  obtain ⟨C, D, rfl⟩ := hNM
  infer_instance

/-- Nearly cofinitariness is preserved under taking minors. -/
theorem IsMinor.nearlyCofinitary [M.NearlyCofinitary] (hNM : N ≤m M) : N.NearlyCofinitary := by
  obtain ⟨C, D, rfl⟩ := hNM
  infer_instance

/-- If a matroid property `P` is closed under taking minors, then for any cardinal `κ`,
the class of matroids satisfying `P` with ground-set cardinality strictly less than `κ` is also
closed under taking minors. -/
theorem isMinor_closed_cardinal_lt {P : Matroid α → Prop}
    (hP : ∀ ⦃N M : Matroid α⦄, N ≤m M → P M → P N) (κ : Cardinal) ⦃N M : Matroid α⦄
    (hNM : N ≤m M) (hM : P M ∧ Cardinal.mk M.E < κ) :
    P N ∧ Cardinal.mk N.E < κ :=
  ⟨hP hNM hM.1, (Cardinal.mk_le_mk_of_subset hNM.subset).trans_lt hM.2⟩

end MinorClosure

section RankTransfer

variable {α : Type*} {M : Matroid α} {E₀ X : Set α}

private lemma restrict_contract_eRank_inter_ground (K : Matroid α) (E₀ X : Set α) :
    ((K ↾ E₀) ／ X).eRank = ((K ↾ (E₀ ∩ K.E)) ／ (X ∩ (E₀ ∩ K.E))).eRank := by
  have hcon : (K ↾ (E₀ ∩ K.E)) ／ (X ∩ (E₀ ∩ K.E)) = (K ↾ (E₀ ∩ K.E)) ／ X :=
    (K ↾ (E₀ ∩ K.E)).contract_inter_ground_eq X
  rw [hcon]
  have hind : (K ↾ E₀).Indep = (K ↾ (E₀ ∩ K.E)).Indep := by
    ext I
    simp only [restrict_indep_iff, subset_inter_iff]
    exact ⟨fun ⟨hI, hIE₀⟩ ↦ ⟨hI, hIE₀, hI.subset_ground⟩, fun ⟨hI, hIE₀, _⟩ ↦ ⟨hI, hIE₀⟩⟩
  have hbasis : (K ↾ E₀).IsBasis' = (K ↾ (E₀ ∩ K.E)).IsBasis' := by
    ext I Y
    simp only [IsBasis', hind]
  obtain ⟨BX, hBX⟩ := (K ↾ E₀).exists_isBasis' X
  have hBX' : (K ↾ (E₀ ∩ K.E)).IsBasis' BX X := hbasis ▸ hBX
  have hcon_ind : ((K ↾ E₀) ／ X).Indep = ((K ↾ (E₀ ∩ K.E)) ／ X).Indep := by
    ext J
    rw [hBX.contract_indep_iff, hBX'.contract_indep_iff, hind]
  have hcon_base : ((K ↾ E₀) ／ X).IsBase = ((K ↾ (E₀ ∩ K.E)) ／ X).IsBase := by
    ext B
    simp only [isBase_iff_maximal_indep, hcon_ind]
  obtain ⟨B, hB⟩ := ((K ↾ E₀) ／ X).exists_isBase
  have hB' : ((K ↾ (E₀ ∩ K.E)) ／ X).IsBase B := hcon_base ▸ hB
  rw [← hB.encard_eq_eRank, ← hB'.encard_eq_eRank]

private lemma eRank_restrict_contract_lt_top_of_subset [M.NearlyCofinitary]
    (hE₀ : E₀ ⊆ M.E) (hr : ((M.cofinitarize ↾ E₀) ／ X).eRank < ⊤) :
    ((M ↾ E₀) ／ X).eRank < ⊤ := by
  set N := M✶
  have hE₀_cf : E₀ ⊆ M.cofinitarize.E := hE₀
  have hdual_M : ((M ↾ E₀) ／ X)✶ = (N ／ (M.E \ E₀)) ↾ (E₀ \ X) := by
    rw [← delete_compl hE₀, dual_delete_contract, delete_eq_restrict, contract_ground,
      dual_ground, sdiff_sdiff_cancel_left hE₀]
  have hdual_cf : ((M.cofinitarize ↾ E₀) ／ X)✶ = (N.finitarize ／ (M.E \ E₀)) ↾ (E₀ \ X) := by
    rw [← delete_compl hE₀_cf, dual_delete_contract, dual_cofinitarize, cofinitarize_ground,
      delete_eq_restrict, contract_ground, finitarize_ground, dual_ground,
      sdiff_sdiff_cancel_left hE₀]
  have hrf : ((M.cofinitarize ↾ E₀) ／ X).RankFinite := eRank_lt_top_iff.mp hr
  obtain ⟨F, hF⟩ := ((M.cofinitarize ↾ E₀) ／ X).exists_isBase
  have hFfin : F.Finite := hF.finite
  have hFE₀X : F ⊆ E₀ \ X := hF.subset_ground
  set G := (E₀ \ X) \ F
  have hGdual : ((N.finitarize ／ (M.E \ E₀)) ↾ (E₀ \ X)).IsBase G := by
    rw [← hdual_cf]
    exact hF.compl_isBase_dual
  have hGind : (N.finitarize ／ (M.E \ E₀)).Indep G := hGdual.indep.of_restrict
  have hGE₀X : G ⊆ E₀ \ X := sdiff_subset
  obtain ⟨BY, hBY⟩ := N.exists_isBasis (M.E \ E₀)
  have hYEf : M.E \ E₀ ⊆ N.finitarize.E := sdiff_subset
  obtain ⟨BY', hBY', hBYsub⟩ := hBY.indep.finitarize.subset_isBasis_of_subset hBY.subset hYEf
  obtain ⟨hGBY', hdjYG⟩ := hBY'.contract_indep_iff.mp hGind
  have hGBY_f : N.finitarize.Indep (G ∪ BY) := hGBY'.subset (union_subset_union_right G hBYsub)
  have hGBY_E : G ∪ BY ⊆ N.E := finitarize_ground N ▸ hGBY_f.subset_ground
  obtain ⟨I, hI, hBYI⟩ := hBY.indep.subset_isBasis_of_subset subset_union_right hGBY_E
  have hIfin : ((G ∪ BY) \ I).Finite :=
    NearlyFinitary.finite_diff_of_finitarize_indep_isBasis hGBY_f hI
  set G₀ := I \ BY
  have hG₀G : G₀ ⊆ G := by
    intro x hx
    exact (hI.subset hx.1).resolve_right hx.2
  have hG₀con : (N ／ (M.E \ E₀)).Indep G₀ := by
    have hIind : N.Indep I := hI.indep
    rw [hBY.contract_indep_iff]
    exact ⟨by rwa [sdiff_union_of_subset hBYI], hdjYG.mono_right hG₀G⟩
  have hG₀dual : ((M ↾ E₀) ／ X)✶.Indep G₀ := by
    rw [hdual_M]
    exact hG₀con.indep_restrict_of_subset (hG₀G.trans hGE₀X)
  have hGG₀fin : (G \ G₀).Finite := by
    refine hIfin.subset fun x hx ↦ ⟨Or.inl hx.1, fun hxI ↦ hx.2 ⟨hxI, ?_⟩⟩
    exact fun hxBY ↦ hdjYG.ne_of_mem (hBY.subset hxBY) hx.1 rfl
  obtain ⟨G₁, hG₁, hG₀₁⟩ := hG₀dual.exists_isBase_superset
  have hB₁ : ((M ↾ E₀) ／ X).IsBase ((E₀ \ X) \ G₁) := hG₁.compl_isBase_of_dual
  have hB₁fin : ((E₀ \ X) \ G₁).Finite := by
    refine (hFfin.union hGG₀fin).subset fun x hx ↦ ?_
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · exact Or.inr ⟨⟨hx.1, hxF⟩, fun hxG₀ ↦ hx.2 (hG₀₁ hxG₀)⟩
  have hrf_out : ((M ↾ E₀) ／ X).RankFinite := ⟨(E₀ \ X) \ G₁, hB₁, hB₁fin⟩
  exact eRank_lt_top_iff.mpr hrf_out

/-- **Finite-Rank Contraction Transfer for Nearly Cofinitary Matroids**: if `M` is nearly
cofinitary and `((M.cofinitarize ↾ E₀) ／ X)` has finite rank, then `((M ↾ E₀) ／ X)` also has
finite rank. -/
theorem NearlyCofinitary.eRank_restrict_contract_lt_top [M.NearlyCofinitary]
    (hr : ((M.cofinitarize ↾ E₀) ／ X).eRank < ⊤) :
    ((M ↾ E₀) ／ X).eRank < ⊤ := by
  rw [restrict_contract_eRank_inter_ground M.cofinitarize E₀ X, cofinitarize_ground] at hr
  rw [restrict_contract_eRank_inter_ground M E₀ X]
  exact eRank_restrict_contract_lt_top_of_subset inter_subset_right hr

/-- If `M` is nearly cofinitary and `M.cofinitarize ／ X` has finite rank, then `M ／ X` has finite
rank. -/
theorem NearlyCofinitary.eRank_contract_lt_top [M.NearlyCofinitary]
    (hr : (M.cofinitarize ／ X).eRank < ⊤) : (M ／ X).eRank < ⊤ := by
  have hr' : ((M.cofinitarize ↾ M.E) ／ X).eRank < ⊤ := by
    rwa [← cofinitarize_ground M, restrict_ground_eq_self]
  simpa only [restrict_ground_eq_self] using NearlyCofinitary.eRank_restrict_contract_lt_top hr'

/-- Finite-rank contraction transfer across finite set deletion: for any matroid `M`, if `X ⊆ X'`
with `X' \ X` finite and `((M.finitarize ↾ E₀) ／ X')` has finite rank, then `((M ↾ E₀) ／ X)`
also has finite rank. -/
theorem eRank_restrict_contract_lt_top_of_finite_diff (M : Matroid α)
    {E₀ X X' : Set α} (hXX' : X ⊆ X') (hfin : (X' \ X).Finite)
    (hr : ((M.finitarize ↾ E₀) ／ X').eRank < ⊤) :
    ((M ↾ E₀) ／ X).eRank < ⊤ := by
  set K := (M.finitarize ↾ E₀) ／ X
  have hcon : K ／ (X' \ X) = (M.finitarize ↾ E₀) ／ X' := by
    rw [contract_contract, union_sdiff_self, union_eq_self_of_subset_left hXX']
  have hrf' : (K ／ (X' \ X)).RankFinite := eRank_lt_top_iff.mp (hcon ▸ hr)
  obtain ⟨L, hL⟩ := (K ／ (X' \ X)).exists_isBase
  obtain ⟨J, hJ⟩ := K.exists_isBasis' (X' \ X)
  obtain ⟨hLJ, _⟩ := hJ.contract_isBase_iff.mp hL
  have hKfin : K.RankFinite := ⟨L ∪ J, hLJ, hL.finite.union (hfin.subset hJ.subset)⟩
  exact (restrict_contract_eRank_le_finitarize M E₀ X).trans_lt (eRank_lt_top_iff.mpr hKfin)

end RankTransfer

/-! ### 4. Direct Sums and Ground-Set Equivalences -/

section SumAndEquiv

variable {α β : Type*}

/-- Disjoint union of bases in `M₁` and `M₂` forms a base of `M₁.sum M₂`. -/
theorem sum_isBase_inl_inr {M₁ : Matroid α} {M₂ : Matroid β} {B₁ : Set α} {B₂ : Set β}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    (M₁.sum M₂).IsBase (Sum.inl '' B₁ ∪ Sum.inr '' B₂) := by
  rw [sum_isBase_iff]
  have hp₁ : Sum.inl ⁻¹' (Sum.inl '' B₁ ∪ Sum.inr '' B₂) = B₁ := by ext a; simp
  have hp₂ : Sum.inr ⁻¹' (Sum.inl '' B₁ ∪ Sum.inr '' B₂) = B₂ := by ext b; simp
  rw [hp₁, hp₂]
  exact ⟨hB₁, hB₂⟩

/-- Duality commutes with binary disjoint sum `Matroid.sum`. -/
theorem sum_dual (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂)✶ = M₁✶.sum M₂✶ := by
  refine ext_isBase (by simp) fun B hBE ↦ ?_
  rw [dual_ground] at hBE
  have hBE' : B ⊆ Sum.inl '' M₁.E ∪ Sum.inr '' M₂.E := by simpa using hBE
  have hinlB : Sum.inl ⁻¹' B ⊆ M₁.E := fun a ha ↦ by simpa using hBE' ha
  have hinrB : Sum.inr ⁻¹' B ⊆ M₂.E := fun b hb ↦ by simpa using hBE' hb
  rw [dual_isBase_iff hBE, sum_isBase_iff, sum_isBase_iff, dual_isBase_iff hinlB,
    dual_isBase_iff hinrB, sum_ground]
  have hpre₁ :
      Sum.inl ⁻¹' ((Sum.inl '' M₁.E ∪ Sum.inr '' M₂.E) \ B) = M₁.E \ (Sum.inl ⁻¹' B) := by
    ext a; simp
  have hpre₂ :
      Sum.inr ⁻¹' ((Sum.inl '' M₁.E ∪ Sum.inr '' M₂.E) \ B) = M₂.E \ (Sum.inr ⁻¹' B) := by
    ext b; simp
  rw [hpre₁, hpre₂]

/-- Finitarization commutes with binary disjoint sum `Matroid.sum`. -/
theorem sum_finitarize (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂).finitarize = M₁.finitarize.sum M₂.finitarize := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [finitarize_ground] at hIE
  have hIE' : I ⊆ Sum.inl '' M₁.E ∪ Sum.inr '' M₂.E := by simpa using hIE
  have hinl : Sum.inl ⁻¹' I ⊆ M₁.E := fun a ha ↦ by simpa using hIE' ha
  have hinr : Sum.inr ⁻¹' I ⊆ M₂.E := fun b hb ↦ by simpa using hIE' hb
  rw [finitarize_indep_iff, and_iff_right hIE, sum_indep_iff, finitarize_indep_iff,
    finitarize_indep_iff, and_iff_right hinl, and_iff_right hinr]
  refine ⟨fun h ↦ ⟨fun F₁ hF₁ hF₁fin ↦ ?_, fun F₂ hF₂ hF₂fin ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ F hFI hFfin ↦ (sum_indep_iff _ _).mpr
      ⟨h₁ (Sum.inl ⁻¹' F) (preimage_mono hFI) (hFfin.preimage Sum.inl_injective.injOn),
       h₂ (Sum.inr ⁻¹' F) (preimage_mono hFI) (hFfin.preimage Sum.inr_injective.injOn)⟩⟩
  · have himg :=
      (sum_indep_iff _ _).mp (h (Sum.inl '' F₁) (image_subset_iff.mpr hF₁) (hF₁fin.image _))
    simpa only [preimage_image_eq _ Sum.inl_injective] using himg.1
  · have himg :=
      (sum_indep_iff _ _).mp (h (Sum.inr '' F₂) (image_subset_iff.mpr hF₂) (hF₂fin.image _))
    simpa only [preimage_image_eq _ Sum.inr_injective] using himg.2

/-- Cofinitarization commutes with binary disjoint sum `Matroid.sum`. -/
theorem sum_cofinitarize (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂).cofinitarize = M₁.cofinitarize.sum M₂.cofinitarize := by
  rw [cofinitarize_def, sum_dual, sum_finitarize, sum_dual, ← cofinitarize_def, ← cofinitarize_def]

/-- `M₁.sum M₂` is finitary if and only if both `M₁` and `M₂` are finitary. -/
theorem sum_finitary_iff {M₁ : Matroid α} {M₂ : Matroid β} :
    (M₁.sum M₂).Finitary ↔ M₁.Finitary ∧ M₂.Finitary := by
  rw [← finitarize_eq_self_iff, ← finitarize_eq_self_iff, ← finitarize_eq_self_iff, sum_finitarize]
  refine ⟨fun h ↦ ⟨ext_indep rfl fun I _ ↦ ?_, ext_indep rfl fun I _ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · have hind := (congr_arg (fun K : Matroid (α ⊕ β) ↦ K.Indep (Sum.inl '' I)) h).to_iff
    simpa only [sum_indep_iff, preimage_image_eq _ Sum.inl_injective,
      show Sum.inr ⁻¹' (Sum.inl '' I : Set (α ⊕ β)) = ∅ by ext; simp, empty_indep,
      and_true] using hind
  · have hind := (congr_arg (fun K : Matroid (α ⊕ β) ↦ K.Indep (Sum.inr '' I)) h).to_iff
    simpa only [sum_indep_iff, preimage_image_eq _ Sum.inr_injective,
      show Sum.inl ⁻¹' (Sum.inr '' I : Set (α ⊕ β)) = ∅ by ext; simp, empty_indep,
      true_and] using hind

/-- `M₁.sum M₂` is cofinitary if and only if both `M₁` and `M₂` are cofinitary. -/
theorem sum_cofinitary_iff {M₁ : Matroid α} {M₂ : Matroid β} :
    (M₁.sum M₂).Cofinitary ↔ M₁.Cofinitary ∧ M₂.Cofinitary := by
  rw [cofinitary_iff, sum_dual, sum_finitary_iff, ← cofinitary_iff, ← cofinitary_iff]

/-- `M₁.sum M₂` is nearly finitary if and only if both `M₁` and `M₂` are nearly finitary. -/
theorem sum_nearlyFinitary_iff {M₁ : Matroid α} {M₂ : Matroid β} :
    (M₁.sum M₂).NearlyFinitary ↔ M₁.NearlyFinitary ∧ M₂.NearlyFinitary := by
  refine ⟨fun hNF ↦ ⟨⟨fun B₁ hB₁ ↦ ?_⟩, ⟨fun B₂ hB₂ ↦ ?_⟩⟩,
    fun ⟨hNF₁, hNF₂⟩ ↦ ⟨fun B hB ↦ ?_⟩⟩
  · obtain ⟨B₂, hB₂⟩ := M₂.exists_isBase
    obtain ⟨B', hB', hsub, hfin⟩ :=
      @IsBase.exists_isBase_finitarize _ _ _ hNF (sum_isBase_inl_inr hB₁ hB₂)
    rw [sum_finitarize, sum_isBase_iff] at hB'
    refine ⟨Sum.inl ⁻¹' B', hB'.1, fun a ha ↦ hsub (Or.inl ⟨a, ha, rfl⟩),
      (hfin.preimage Sum.inl_injective.injOn).subset ?_⟩
    rintro a ⟨haB', haB₁⟩
    exact ⟨haB', by simp [haB₁]⟩
  · obtain ⟨B₁, hB₁⟩ := M₁.exists_isBase
    obtain ⟨B', hB', hsub, hfin⟩ :=
      @IsBase.exists_isBase_finitarize _ _ _ hNF (sum_isBase_inl_inr hB₁ hB₂)
    rw [sum_finitarize, sum_isBase_iff] at hB'
    refine ⟨Sum.inr ⁻¹' B', hB'.2, fun b hb ↦ hsub (Or.inr ⟨b, hb, rfl⟩),
      (hfin.preimage Sum.inr_injective.injOn).subset ?_⟩
    rintro b ⟨hbB', hbB₂⟩
    exact ⟨hbB', by simp [hbB₂]⟩
  · obtain ⟨hB₁, hB₂⟩ := sum_isBase_iff.mp hB
    obtain ⟨B₁', hB₁', hsub₁, hfin₁⟩ := @IsBase.exists_isBase_finitarize _ _ _ hNF₁ hB₁
    obtain ⟨B₂', hB₂', hsub₂, hfin₂⟩ := @IsBase.exists_isBase_finitarize _ _ _ hNF₂ hB₂
    refine ⟨Sum.inl '' B₁' ∪ Sum.inr '' B₂', sum_finitarize M₁ M₂ ▸ sum_isBase_inl_inr hB₁' hB₂',
      fun x hx ↦ ?_, ((hfin₁.image Sum.inl).union (hfin₂.image Sum.inr)).subset ?_⟩
    · rcases x with a | b
      · exact Or.inl ⟨a, hsub₁ hx, rfl⟩
      · exact Or.inr ⟨b, hsub₂ hx, rfl⟩
    · rintro x ⟨hx', hxB⟩
      rcases hx' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ⟨ha, hxB⟩, rfl⟩
      · exact Or.inr ⟨b, ⟨hb, hxB⟩, rfl⟩

/-- `M₁.sum M₂` is nearly cofinitary if and only if both `M₁` and `M₂` are nearly cofinitary. -/
theorem sum_nearlyCofinitary_iff {M₁ : Matroid α} {M₂ : Matroid β} :
    (M₁.sum M₂).NearlyCofinitary ↔ M₁.NearlyCofinitary ∧ M₂.NearlyCofinitary := by
  rw [nearlyCofinitary_iff, nearlyCofinitary_iff, nearlyCofinitary_iff, sum_dual,
    sum_nearlyFinitary_iff]

/-- Transporting `M` along `e : α ≃ β` and then `e.symm` recovers `M`. -/
theorem mapEquiv_symm (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).mapEquiv e.symm = M := by
  refine ext_indep (by simp [Equiv.symm_image_image]) fun I _ ↦ ?_
  simp

/-- Finitarization commutes with `Matroid.mapEquiv`. -/
theorem mapEquiv_finitarize (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).finitarize = M.finitarize.mapEquiv e := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [finitarize_ground] at hIE
  have hIE' : e.symm '' I ⊆ M.E := by
    rintro x ⟨y, hyI, rfl⟩
    obtain ⟨z, hzE, rfl⟩ : y ∈ e '' M.E := by simpa using hIE hyI
    simpa using hzE
  rw [finitarize_indep_iff, and_iff_right hIE, mapEquiv_indep_iff, finitarize_indep_iff,
    and_iff_right hIE']
  refine ⟨fun h G hGI hGfin ↦ ?_, fun h F hFI hFfin ↦
    mapEquiv_indep_iff.mpr (h (e.symm '' F) (image_mono hFI) (hFfin.image _))⟩
  have himg := mapEquiv_indep_iff.mp
    (h (e '' G) (by rwa [← Equiv.subset_symm_image]) (hGfin.image _))
  rwa [Equiv.symm_image_image] at himg

/-- Cofinitarization commutes with `Matroid.mapEquiv`. -/
theorem mapEquiv_cofinitarize (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).cofinitarize = M.cofinitarize.mapEquiv e := by
  have hdual : ∀ K : Matroid α, (K.mapEquiv e)✶ = K✶.mapEquiv e := fun K ↦ by
    rw [mapEquiv_eq_map, mapEquiv_eq_map, map_dual]
  rw [cofinitarize_def, hdual, mapEquiv_finitarize, hdual, ← cofinitarize_def]

/-- `Matroid.mapEquiv` preserves and reflects `Matroid.Finitary`. -/
theorem mapEquiv_finitary_iff (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).Finitary ↔ M.Finitary :=
  ⟨fun _ ↦ mapEquiv_symm M e ▸ inferInstanceAs ((M.mapEquiv e).mapEquiv e.symm).Finitary,
    fun _ ↦ inferInstance⟩

/-- `Matroid.mapEquiv` preserves and reflects `Matroid.Cofinitary`. -/
theorem mapEquiv_cofinitary_iff (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).Cofinitary ↔ M.Cofinitary := by
  have hdual : (M.mapEquiv e)✶ = M✶.mapEquiv e := by
    rw [mapEquiv_eq_map, mapEquiv_eq_map, map_dual]
  rw [cofinitary_iff, hdual, mapEquiv_finitary_iff, ← cofinitary_iff]

/-- `Matroid.NearlyFinitary` is preserved under `Matroid.mapEquiv`. -/
theorem NearlyFinitary.mapEquiv {M : Matroid α} (hNF : M.NearlyFinitary) (e : α ≃ β) :
    (M.mapEquiv e).NearlyFinitary := by
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨B', hB', hsub, hfin⟩ :=
    @IsBase.exists_isBase_finitarize _ _ _ hNF (mapEquiv_isBase_iff.mp hB)
  refine ⟨e '' B', ?_, ?_, (hfin.image e).subset ?_⟩
  · rw [mapEquiv_finitarize, mapEquiv_isBase_iff, Equiv.symm_image_image]
    exact hB'
  · rwa [← Equiv.symm_image_subset]
  · rintro y ⟨⟨x, hxB', rfl⟩, hyB⟩
    exact ⟨x, ⟨hxB', fun ⟨z, hzB, hzx⟩ ↦ hyB (by simpa [← hzx] using hzB)⟩, rfl⟩

/-- `Matroid.mapEquiv` preserves and reflects `Matroid.NearlyFinitary`. -/
theorem mapEquiv_nearlyFinitary_iff (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).NearlyFinitary ↔ M.NearlyFinitary :=
  ⟨fun h ↦ mapEquiv_symm M e ▸ h.mapEquiv e.symm, fun h ↦ h.mapEquiv e⟩

/-- `Matroid.mapEquiv` preserves and reflects `Matroid.NearlyCofinitary`. -/
theorem mapEquiv_nearlyCofinitary_iff (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).NearlyCofinitary ↔ M.NearlyCofinitary := by
  have hdual : (M.mapEquiv e)✶ = M✶.mapEquiv e := by
    rw [mapEquiv_eq_map, mapEquiv_eq_map, map_dual]
  rw [nearlyCofinitary_iff, nearlyCofinitary_iff, hdual, mapEquiv_nearlyFinitary_iff]

end SumAndEquiv

/-! ### 5. Concrete Standard Lean axioms Class Separation Witnesses -/

section Separations

/-- In the infinite rank-`1` uniform matroid `unifOn Set.univ 1` on `ℕ`, `Set.univ` is a
cocircuit. -/
theorem unifOn_univ_nat_one_isCocircuit_univ :
    (unifOn (univ : Set ℕ) 1).IsCocircuit univ := by
  have h1le : (1 : ℕ∞) ≤ (univ : Set ℕ).encard := by simp
  rw [isCocircuit_iff_minimal_compl_nonspanning, minimal_subset_iff, unifOn_ground, sdiff_self]
  refine ⟨fun hsp ↦ ?_, fun X hX _ ↦ ?_⟩
  · obtain ⟨B, hB, hBempty⟩ := hsp.exists_isBase_subset
    rw [subset_empty_iff.mp hBempty, unifOn_isBase_iff_of_le h1le] at hB
    simp at hB
  · refine subset_univ X |>.antisymm' fun n _ ↦ by_contra fun hnX ↦ hX ?_
    have hBn : (unifOn (univ : Set ℕ) 1).IsBase {n} :=
      (unifOn_isBase_iff_of_le h1le).mpr ⟨subset_univ {n}, by simp⟩
    exact hBn.spanning_of_superset (singleton_subset_iff.mpr ⟨mem_univ n, hnX⟩) (subset_univ _)

/-- The infinite uniform matroid `unifOn Set.univ 1` on `ℕ` is finitary and nearly cofinitary,
but not cofinitary. -/
theorem not_cofinitary_unifOn_univ_nat_one :
    ¬ (unifOn (univ : Set ℕ) 1).Cofinitary :=
  fun h ↦ infinite_univ (@IsCocircuit.finite _ _ _ h unifOn_univ_nat_one_isCocircuit_univ)

/-- The dual `(unifOn Set.univ 1)✶` on `ℕ` is cofinitary and nearly finitary, but not finitary. -/
theorem not_finitary_dual_unifOn_univ_nat_one :
    ¬ ((unifOn (univ : Set ℕ) 1)✶).Finitary :=
  fun h ↦ not_cofinitary_unifOn_univ_nat_one ⟨h⟩

/-- The countable direct sum of copies of `unifOn Set.univ 1` on `ℕ × ℕ` is finitary. -/
lemma finitary_sum'_unifOn_univ_nat_one :
    (Matroid.sum' (fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1)).Finitary :=
  Finitary.sum' fun _ ↦ inferInstance

/-- The dual of the countable direct sum `Matroid.sum' (fun _ : ℕ ↦ unifOn Set.univ 1)` on `ℕ × ℕ`
is cofinitary, but not nearly finitary. -/
theorem not_nearlyFinitary_dual_sum'_unifOn_univ_nat_one :
    ¬ (Matroid.sum' (fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1))✶.NearlyFinitary := by
  intro hNF
  set N₀ : Matroid (ℕ × ℕ) := Matroid.sum' (fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1)
  have h1le : (1 : ℕ∞) ≤ (univ : Set ℕ).encard := by simp
  have hE : N₀.E = univ := by ext ⟨i, j⟩; simp [N₀]
  have hB₀ : N₀.IsBase {p : ℕ × ℕ | p.2 = 0} := by
    rw [sum'_isBase_iff]
    intro i
    have hpre : Prod.mk i ⁻¹' {p : ℕ × ℕ | p.2 = 0} = ({0} : Set ℕ) := by ext j; simp
    rw [hpre, unifOn_isBase_iff_of_le h1le]
    exact ⟨subset_univ {0}, by simp⟩
  have hB : N₀✶.IsBase (univ \ {p : ℕ × ℕ | p.2 = 0}) := hE ▸ hB₀.compl_isBase_dual
  have hfree : N₀✶.finitarize = freeOn univ := by
    rw [eq_freeOn_iff]
    refine ⟨by simp [hE], finitarize_indep_iff.mpr ⟨by simp [hE], fun J _ hJfin ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := (infinite_univ.sdiff (hJfin.image Prod.snd)).nonempty
    have hmnot : m ∉ Prod.snd '' J := hm.2
    rw [dual_indep_iff_exists']
    refine ⟨by simp [hE], {p : ℕ × ℕ | p.2 = m}, ?_, disjoint_left.mpr fun p hpJ hpB ↦
      hmnot ⟨p, hpJ, hpB⟩⟩
    rw [sum'_isBase_iff]
    intro i
    have hpre : Prod.mk i ⁻¹' {p : ℕ × ℕ | p.2 = m} = ({m} : Set ℕ) := by ext j; simp
    rw [hpre, unifOn_isBase_iff_of_le h1le]
    exact ⟨subset_univ {m}, by simp⟩
  obtain ⟨B', hB', _, hB'fin⟩ := @IsBase.exists_isBase_finitarize _ N₀✶ _ hNF hB
  rw [hfree, freeOn_isBase_iff] at hB'
  subst hB'
  have hsdiff : univ \ (univ \ {p : ℕ × ℕ | p.2 = 0}) = range (fun n : ℕ ↦ (n, (0 : ℕ))) := by
    ext ⟨i, j⟩; simp [eq_comm]
  rw [hsdiff] at hB'fin
  have hinj : Function.Injective (fun n : ℕ ↦ (n, (0 : ℕ))) := fun a b hab ↦ (Prod.mk.inj hab).1
  have hfin_nat : (univ : Set ℕ).Finite := by
    simpa [preimage_range] using hB'fin.preimage hinj.injOn
  exact infinite_univ hfin_nat

/-- The countable direct sum `Matroid.sum' (fun _ : ℕ ↦ unifOn Set.univ 1)` on `ℕ × ℕ` is finitary,
but not nearly cofinitary. -/
theorem not_nearlyCofinitary_sum'_unifOn_univ_nat_one :
    ¬ (Matroid.sum' (fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1)).NearlyCofinitary :=
  fun h ↦ not_nearlyFinitary_dual_sum'_unifOn_univ_nat_one h.nearlyFinitary_dual

/-- Witness (under standard Lean axioms) of a matroid on `ℕ` that is finitary (hence nearly
  finitary) and nearly
cofinitary, yet not cofinitary. -/
theorem exists_finitary_nearlyCofinitary_not_cofinitary :
    ∃ M : Matroid ℕ, M.Finitary ∧ M.NearlyCofinitary ∧ ¬ M.Cofinitary :=
  ⟨unifOn univ 1, inferInstance, inferInstance, not_cofinitary_unifOn_univ_nat_one⟩

/-- Witness (under standard Lean axioms) of a matroid on `ℕ` that is cofinitary (hence nearly
  cofinitary) and nearly
finitary, yet not finitary. -/
theorem exists_cofinitary_nearlyFinitary_not_finitary :
    ∃ M : Matroid ℕ, M.Cofinitary ∧ M.NearlyFinitary ∧ ¬ M.Finitary :=
  ⟨(unifOn univ 1)✶, inferInstance, inferInstance, not_finitary_dual_unifOn_univ_nat_one⟩

/-- Witness (under standard Lean axioms) of a finitary matroid on `ℕ × ℕ` that is not nearly
  cofinitary. -/
theorem exists_finitary_not_nearlyCofinitary :
    ∃ M : Matroid (ℕ × ℕ), M.Finitary ∧ ¬ M.NearlyCofinitary :=
  ⟨Matroid.sum' (fun _ : ℕ ↦ unifOn univ 1), finitary_sum'_unifOn_univ_nat_one,
    not_nearlyCofinitary_sum'_unifOn_univ_nat_one⟩

/-- Witness (under standard Lean axioms) of a cofinitary matroid on `ℕ × ℕ` that is not nearly
  finitary. -/
theorem exists_cofinitary_not_nearlyFinitary :
    ∃ M : Matroid (ℕ × ℕ), M.Cofinitary ∧ ¬ M.NearlyFinitary :=
  ⟨(Matroid.sum' (fun _ : ℕ ↦ unifOn univ 1))✶,
    ⟨by rw [dual_dual]; exact finitary_sum'_unifOn_univ_nat_one⟩,
    not_nearlyFinitary_dual_sum'_unifOn_univ_nat_one⟩

end Separations

end Matroid
