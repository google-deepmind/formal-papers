module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Ternary Matroids, Circuit–Hyperplane Relaxation, and Two-Sum Minors

Foundational matroid theory for ternary and binary-or-ternary classes, circuit–hyperplane
relaxation on arbitrary matroids, and parallel connections and two-sums with summand minor
embeddings.

## Main declarations

- **Ternary & binary-or-ternary**: `IsTernary`, `IsBinaryOrTernary`, permanence lemmas,
  `isTernary_unif_two_four`, `not_isTernary_fanoMatroid`, `not_isTernary_fanoMatroid_dual`,
  `not_isBinaryOrTernary_of_hasIsoMinor`.
- **Circuit–hyperplane relaxation**: `IsCircuitHyperplane`, `relax`, `IsRelaxation`,
  `exists_matroid_relax`, base/indep/rank/circuit (`relax_isCircuit_iff`)/loop/coloop/duality/minor
  laws, `Iso.relax`, `IsBinary.not_indep_symmDiff_of_isCircuit`,
  `relax_not_isBinary_of_disjoint_isCircuitHyperplane`.
- **Parallel connections & two-sums**: `parallelConnIndep`, `parallelConn`, `parallelConnSum`,
  `twoSum`, `twoSumSum`, `parallelConn_isBase_iff`, `parallelConn_rk`, `twoSum_rk`, `twoSumSum_rk`,
  cardinality/rank formulas, `twoSum_hasIsoMinor_left`/`_right`,
  `twoSumSum_hasIsoMinor_left`/`_right`, `not_isBinaryOrTernary_twoSumSum`.
- **Witnesses**: `[Nontrivial α]` witnesses for `IsTernary`, `IsBinaryOrTernary`,
  `IsCircuitHyperplane`, and `twoSum`.

## References

* Michaela Coleman, Anton Dochtermann, Nathan Geist, Suho Oh, *Completing and extending
  shellings of vertex decomposable complexes*, arXiv:2011.12225 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Ternary and Binary-or-Ternary Matroids -/

section TernaryAndBinaryOrTernary

universe u
variable {α β : Type*} {M N : Matroid α} {P : Matroid β}

/-- A matroid `M` is *ternary* if it is linearly representable over `ZMod 3`. -/
def IsTernary (M : Matroid α) : Prop := M.IsRepresentableOver (ZMod 3)
/-- Unfolded definition of `Matroid.IsTernary`. -/
theorem isTernary_def (M : Matroid α) : M.IsTernary = M.IsRepresentableOver (ZMod 3) := rfl
/-- Characterization of `Matroid.IsTernary` as linear representability over `ZMod 3`. -/
@[simp, grind =] theorem isTernary_iff : M.IsTernary ↔ M.IsRepresentableOver (ZMod 3) := Iff.rfl
/-- Every ternary matroid is finitary. -/
theorem IsTernary.finitary (hM : M.IsTernary) : M.Finitary := IsRepresentableOver.finitary hM
/-- Every free matroid `freeOn E` is ternary. -/
theorem isTernary_freeOn (E : Set α) : (freeOn E).IsTernary := isRepresentableOver_freeOn (ZMod 3) E
/-- Restricting a ternary matroid to a subset `R ⊆ M.E` preserves ternarity. -/
theorem IsTernary.restrict {R : Set α} (hR : R ⊆ M.E) (hM : M.IsTernary) : (M ↾ R).IsTernary :=
  IsRepresentableOver.restrict hR hM
/-- Deleting any set `D` from a ternary matroid preserves ternarity. -/
theorem IsTernary.delete (hM : M.IsTernary) (D : Set α) : (M ＼ D).IsTernary :=
  IsRepresentableOver.delete hM D
/-- Contracting any set `C` in a ternary matroid preserves ternarity. -/
theorem IsTernary.contract (hM : M.IsTernary) (C : Set α) : (M ／ C).IsTernary :=
  IsRepresentableOver.contract hM C
/-- Every minor of a ternary matroid is ternary. -/
theorem IsTernary.minor (hNM : N ≤m M) (hM : M.IsTernary) : N.IsTernary :=
  IsRepresentableOver.minor hNM hM
/-- The dual of a finite ternary matroid is ternary. -/
theorem IsTernary.dual [M.Finite] (hM : M.IsTernary) : M✶.IsTernary := IsRepresentableOver.dual hM
/-- A finite matroid `M` is ternary if and only if its dual `M✶` is ternary. -/
theorem isTernary_dual_iff [M.Finite] : M✶.IsTernary ↔ M.IsTernary :=
  isRepresentableOver_dual_iff
/-- Bundled matroid isomorphisms preserve ternarity. -/
theorem Iso.isTernary_iff (e : M.Iso P) : M.IsTernary ↔ P.IsTernary := e.isRepresentableOver_iff
/-- Propositional matroid isomorphism (`IsIso`) preserves ternarity. -/
theorem IsIso.isTernary_iff (h : M.IsIso P) : M.IsTernary ↔ P.IsTernary := h.isRepresentableOver_iff
/-- Ternarity is inherited by isomorphic minors. -/
theorem IsTernary.of_hasIsoMinor (hM : M.IsTernary) (h : M.HasIsoMinor P) : P.IsTernary :=
  IsRepresentableOver.of_hasIsoMinor hM h
/-- The disjoint direct sum of two ternary matroids is ternary. -/
theorem IsTernary.disjointSum (h : Disjoint M.E N.E) (hM : M.IsTernary) (hN : N.IsTernary) :
    (M.disjointSum N h).IsTernary := IsRepresentableOver.disjointSum h hM hN
/-- A disjoint direct sum `M.disjointSum N h` is ternary iff both summands are ternary. -/
theorem isTernary_disjointSum_iff (h : Disjoint M.E N.E) :
    (M.disjointSum N h).IsTernary ↔ M.IsTernary ∧ N.IsTernary :=
  ⟨fun hS ↦ ⟨disjointSum_restrict_left M N h ▸ hS.restrict (by simp),
      disjointSum_restrict_right M N h ▸ hS.restrict (by simp)⟩,
    fun ⟨hM, hN⟩ ↦ hM.disjointSum h hN⟩
/-- Ternary matroids form a minor-closed class in every universe. -/
theorem isMinorClosedClass_isTernary :
    IsMinorClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsTernary) :=
  fun hMN hM ↦ hM.of_hasIsoMinor hMN
/-- Ternary matroids form a dual-closed class on finite matroids in every universe. -/
theorem isDualClosedClass_isTernary :
    IsDualClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsTernary) := fun _ hM ↦ hM.dual
/-- The four-point line `unif 2 4` ($U_{2,4}$) is ternary. -/
theorem isTernary_unif_two_four : (unif 2 4).IsTernary :=
  isRepresentableOver_unif_two_four_zmod_three
/-- The Fano matroid $F_7$ (`fanoMatroid`) is not ternary. -/
theorem not_isTernary_fanoMatroid : ¬ fanoMatroid.IsTernary := by
  rw [isTernary_iff, fanoMatroid_isRepresentableOver_iff]; decide
/-- The dual Fano matroid $F_7^*$ (`fanoMatroid✶`) is not ternary. -/
theorem not_isTernary_fanoMatroid_dual : ¬ fanoMatroid✶.IsTernary := by
  rw [isTernary_iff, fanoMatroid_dual_isRepresentableOver_iff]; decide

/-- A matroid `M` is *binary or ternary* if it is representable over `ZMod 2` or `ZMod 3`. -/
def IsBinaryOrTernary (M : Matroid α) : Prop := M.IsBinary ∨ M.IsTernary
/-- Unfolded definition of `Matroid.IsBinaryOrTernary`. -/
theorem isBinaryOrTernary_def (M : Matroid α) :
    M.IsBinaryOrTernary = (M.IsBinary ∨ M.IsTernary) := rfl
/-- Characterization of `Matroid.IsBinaryOrTernary`. -/
@[simp, grind =] theorem isBinaryOrTernary_iff :
    M.IsBinaryOrTernary ↔ M.IsBinary ∨ M.IsTernary := Iff.rfl
/-- Every binary matroid is binary or ternary. -/
theorem IsBinary.isBinaryOrTernary (hM : M.IsBinary) : M.IsBinaryOrTernary := Or.inl hM
/-- Every ternary matroid is binary or ternary. -/
theorem IsTernary.isBinaryOrTernary (hM : M.IsTernary) : M.IsBinaryOrTernary := Or.inr hM
/-- Restricting a binary-or-ternary matroid to `R ⊆ M.E` preserves `IsBinaryOrTernary`. -/
theorem IsBinaryOrTernary.restrict {R : Set α} (hR : R ⊆ M.E) (hM : M.IsBinaryOrTernary) :
    (M ↾ R).IsBinaryOrTernary := hM.imp (IsRepresentableOver.restrict hR) (IsTernary.restrict hR)
/-- Deleting any set `D` preserves `IsBinaryOrTernary`. -/
theorem IsBinaryOrTernary.delete (hM : M.IsBinaryOrTernary) (D : Set α) :
    (M ＼ D).IsBinaryOrTernary := hM.imp (IsRepresentableOver.delete · D) (·.delete D)
/-- Contracting any set `C` preserves `IsBinaryOrTernary`. -/
theorem IsBinaryOrTernary.contract (hM : M.IsBinaryOrTernary) (C : Set α) :
    (M ／ C).IsBinaryOrTernary := hM.imp (IsRepresentableOver.contract · C) (·.contract C)
/-- Every minor of a binary-or-ternary matroid is binary or ternary. -/
theorem IsBinaryOrTernary.minor (hNM : N ≤m M) (hM : M.IsBinaryOrTernary) :
    N.IsBinaryOrTernary := hM.imp (IsBinary.minor hNM) (IsTernary.minor hNM)
/-- The dual of a finite binary-or-ternary matroid is binary or ternary. -/
theorem IsBinaryOrTernary.dual [M.Finite] (hM : M.IsBinaryOrTernary) : M✶.IsBinaryOrTernary :=
  hM.imp IsBinary.dual IsTernary.dual
/-- A finite matroid `M` is binary or ternary iff its dual `M✶` is binary or ternary. -/
theorem isBinaryOrTernary_dual_iff [M.Finite] :
    M✶.IsBinaryOrTernary ↔ M.IsBinaryOrTernary :=
  ⟨fun h ↦ M.dual_dual ▸ h.dual, IsBinaryOrTernary.dual⟩
/-- Bundled matroid isomorphisms preserve `IsBinaryOrTernary`. -/
theorem Iso.isBinaryOrTernary_iff (e : M.Iso P) : M.IsBinaryOrTernary ↔ P.IsBinaryOrTernary :=
  or_congr e.isBinary_iff e.isTernary_iff
/-- Propositional matroid isomorphism (`IsIso`) preserves `IsBinaryOrTernary`. -/
theorem IsIso.isBinaryOrTernary_iff (h : M.IsIso P) : M.IsBinaryOrTernary ↔ P.IsBinaryOrTernary :=
  or_congr h.isBinary_iff h.isTernary_iff
/-- Being binary or ternary is inherited by isomorphic minors. -/
theorem IsBinaryOrTernary.of_hasIsoMinor (hM : M.IsBinaryOrTernary) (h : M.HasIsoMinor P) :
    P.IsBinaryOrTernary := hM.imp (·.of_hasIsoMinor h) (·.of_hasIsoMinor h)
/-- Binary-or-ternary matroids form a minor-closed class in every universe. -/
theorem isMinorClosedClass_isBinaryOrTernary :
    IsMinorClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsBinaryOrTernary) :=
  fun hMN hM ↦ hM.of_hasIsoMinor hMN
/-- Binary-or-ternary matroids form a dual-closed class on finite matroids in every universe. -/
theorem isDualClosedClass_isBinaryOrTernary :
    IsDualClosedClass (fun {γ : Type u} (M : Matroid γ) ↦ M.IsBinaryOrTernary) :=
  fun _ hM ↦ hM.dual
/-- **Mixed-Obstruction Exclusion**: if `M` contains a non-binary isomorphic minor `N₁` and a
non-ternary isomorphic minor `N₂`, then `M` is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_of_hasIsoMinor {γ : Type*} {N₁ : Matroid β} {N₂ : Matroid γ}
    (h₁ : M.HasIsoMinor N₁) (hn₁ : ¬ N₁.IsBinary)
    (h₂ : M.HasIsoMinor N₂) (hn₂ : ¬ N₂.IsTernary) : ¬ M.IsBinaryOrTernary :=
  fun hM ↦ hM.elim (fun hB ↦ hn₁ (hB.of_hasIsoMinor h₁)) (fun hT ↦ hn₂ (hT.of_hasIsoMinor h₂))

end TernaryAndBinaryOrTernary

/-! ### 2. Circuit–Hyperplane Relaxation -/

section CircuitHyperplaneRelaxation

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {H J K B C I : Set α} {e x y : α}

/-- A subset `H` of `M.E` is a *circuit–hyperplane* of `M` if `H` is simultaneously a circuit and
a hyperplane of `M`. -/
def IsCircuitHyperplane (M : Matroid α) (H : Set α) : Prop := M.IsCircuit H ∧ M.IsHyperplane H
/-- Unfolded definition of `Matroid.IsCircuitHyperplane`. -/
theorem isCircuitHyperplane_def (M : Matroid α) (H : Set α) :
    M.IsCircuitHyperplane H ↔ M.IsCircuit H ∧ M.IsHyperplane H := Iff.rfl
/-- Characterization of `Matroid.IsCircuitHyperplane`. -/
@[simp, grind =] theorem isCircuitHyperplane_iff :
    M.IsCircuitHyperplane H ↔ M.IsCircuit H ∧ M.IsHyperplane H := Iff.rfl
/-- Every circuit–hyperplane of `M` is a circuit of `M`. -/
lemma IsCircuitHyperplane.isCircuit (hH : M.IsCircuitHyperplane H) : M.IsCircuit H := hH.1
/-- Every circuit–hyperplane of `M` is a hyperplane of `M`. -/
lemma IsCircuitHyperplane.isHyperplane (hH : M.IsCircuitHyperplane H) : M.IsHyperplane H := hH.2
/-- Every circuit–hyperplane of `M` is a flat of `M`. -/
lemma IsCircuitHyperplane.isFlat (hH : M.IsCircuitHyperplane H) : M.IsFlat H := hH.2.isFlat
/-- Every circuit–hyperplane of `M` is contained in `M.E`. -/
lemma IsCircuitHyperplane.subset_ground (hH : M.IsCircuitHyperplane H) : H ⊆ M.E :=
  hH.1.subset_ground
/-- Every circuit–hyperplane of `M` is nonempty. -/
lemma IsCircuitHyperplane.nonempty (hH : M.IsCircuitHyperplane H) : H.Nonempty := hH.1.nonempty
/-- Every circuit–hyperplane of `M` is a strict subset of `M.E`. -/
lemma IsCircuitHyperplane.ssubset_ground (hH : M.IsCircuitHyperplane H) : H ⊂ M.E :=
  hH.2.ssubset_ground

/-- Exchanging any element `y ∈ H` of a circuit–hyperplane `H` for any external element
`x ∈ M.E \ H` yields a base of `M` (unconditional on rank finiteness). -/
theorem IsCircuitHyperplane.isBase_insert_sdiff (hH : M.IsCircuitHyperplane H)
    (hy : y ∈ H) (hx : x ∈ M.E \ H) : M.IsBase (insert x (H \ {y})) := by
  have hcl : M.closure (H \ {y}) = H := by
    rw [(M.mem_closure_sdiff_singleton_iff_closure hy (hH.subset_ground hy)).mp
      (hH.1.mem_closure_sdiff_singleton_of_mem hy), hH.isFlat.closure]
  refine (((hH.1.sdiff_singleton_indep hy).insert_indep_iff_of_notMem (fun h ↦ hx.2 h.1)).mpr
    ⟨hx.1, hcl.symm ▸ hx.2⟩).isBase_of_spanning ?_
  rw [spanning_iff_closure_eq (insert_subset hx.1 (sdiff_subset.trans hH.subset_ground)),
    ← closure_insert_closure_eq_closure_insert, hcl, hH.2.closure_insert_eq_ground hx]
/-- Every circuit–hyperplane of a finite-rank matroid `M` has `ncard` equal to `M.rank`. -/
theorem IsCircuitHyperplane.ncard_eq_rank [RankFinite M] (hH : M.IsCircuitHyperplane H) :
    H.ncard = M.rank := by
  obtain ⟨y, hy⟩ := hH.nonempty; obtain ⟨x, hxE, hxH⟩ := exists_of_ssubset hH.ssubset_ground
  have hfin : (H \ {y}).Finite := (hH.1.sdiff_singleton_indep hy).finite
  have hHfin : H.Finite := (hfin.insert y).subset (by simp [insert_sdiff_singleton])
  have h1 := (hH.isBase_insert_sdiff hy ⟨hxE, hxH⟩).ncard_eq_rank
  have hxnot : x ∉ H \ {y} := fun h ↦ hxH h.1
  rwa [ncard_insert_of_notMem hxnot hfin, ncard_sdiff_singleton_add_one hy hHfin] at h1
/-- Dual symmetry of circuit–hyperplanes (unconditional on finiteness). -/
theorem IsCircuitHyperplane.compl_dual (hH : M.IsCircuitHyperplane H) :
    M✶.IsCircuitHyperplane (M.E \ H) := by
  refine ⟨(isHyperplane_iff_compl_isCocircuit.mp hH.2).1, ?_⟩
  rw [isHyperplane_iff_compl_isCocircuit, dual_ground, sdiff_sdiff_cancel_left hH.subset_ground,
    dual_isCocircuit_iff]
  exact ⟨hH.1, sdiff_subset⟩
/-- Bundled matroid isomorphisms preserve circuit–hyperplanes on subsets of `M.E`. -/
lemma Iso.isCircuitHyperplane_image_iff (e : M.Iso P) (hH : H ⊆ M.E) :
    P.IsCircuitHyperplane (e.image H) ↔ M.IsCircuitHyperplane H := by
  rw [isCircuitHyperplane_iff, isCircuitHyperplane_iff, e.isCircuit_image_iff hH]
  refine and_congr_right fun _ ↦ ?_
  rw [isHyperplane_iff_compl_isCocircuit, isHyperplane_iff_compl_isCocircuit,
    and_iff_left (e.image_subset_ground H), and_iff_left hH, ← e.image_ground, ← e.image_sdiff,
    isCocircuit_def, isCocircuit_def, ← e.dual_image,
    e.dual.isCircuit_image_iff (show M.E \ H ⊆ M✶.E from sdiff_subset)]

private lemma indep_sdiff_singleton_of_closure_eq_circuit
    (hC : M.IsCircuit C) (hI : M.Indep I) (hIC : I ⊆ C) (hcl : M.closure I = M.closure C) :
    ∃ y ∈ C \ I, I = C \ {y} := by
  obtain ⟨y, hyC, hyI⟩ := not_subset.mp fun hsub ↦ hC.not_indep ((Subset.antisymm hIC hsub) ▸ hI)
  refine ⟨y, ⟨hyC, hyI⟩, Subset.antisymm (subset_sdiff_singleton hIC hyI) fun z hz ↦ by_contra
    fun hzI ↦ ((hI.insert_indep_iff_of_notMem hzI).mp ((hC.sdiff_singleton_indep hyC).subset
      (insert_subset hz (subset_sdiff_singleton hIC hyI)))).2
        (hcl.symm ▸ M.mem_closure_of_mem' hz.1 (hC.subset_ground hz.1))⟩

/-- **Existence of Circuit–Hyperplane Relaxation** (unconditional on rank finiteness): for any
circuit–hyperplane `H` of `M`, adjoining `H` to the bases of `M` produces a matroid on `M.E`. -/
theorem exists_matroid_relax (hH : M.IsCircuitHyperplane H) :
    ∃ M' : Matroid α, M'.E = M.E ∧ ∀ B, M'.IsBase B ↔ M.IsBase B ∨ B = H := by
  let IsB : Set α → Prop := fun B ↦ M.IsBase B ∨ B = H
  have hsub : ∀ B, IsB B → B ⊆ M.E := fun _ hB ↦ hB.elim IsBase.subset_ground (· ▸ hH.subset_ground)
  have hexch : ExchangeProperty IsB := by
    intro B₁ B₂ hB₁ hB₂ a ha
    rcases hB₁ with hB₁ | hB₁eq <;> rcases hB₂ with hB₂ | hB₂eq
    · obtain ⟨b, hb, hB⟩ := hB₁.exchange hB₂ ha; exact ⟨b, hb, Or.inl hB⟩
    · rw [hB₂eq] at ha ⊢
      have hcl_hyp : M.IsHyperplane (M.closure (B₁ \ {a})) := isHyperplane_iff_compl_isCocircuit.mpr
        ⟨hB₁.compl_closure_sdiff_singleton_isCocircuit ha.1, M.closure_subset_ground _⟩
      by_cases hHsub : H ⊆ M.closure (B₁ \ {a})
      · have hEqF : H = M.closure (B₁ \ {a}) :=
          Subset.antisymm hHsub (hH.2.2 ⟨hcl_hyp.isFlat, hcl_hyp.ssubset_ground⟩ hHsub)
        obtain ⟨b, hb, hB₁eq⟩ := indep_sdiff_singleton_of_closure_eq_circuit hH.1
          (hB₁.indep.sdiff {a})
          (hEqF ▸ M.subset_closure (B₁ \ {a}) (sdiff_subset.trans hB₁.subset_ground))
          (by rw [← hEqF, hH.isFlat.closure])
        exact ⟨b, ⟨hb.1, fun hbB₁ ↦ hb.2 ⟨hbB₁, fun hba ↦ ha.2 (hba ▸ hb.1)⟩⟩,
          Or.inr (by rw [hB₁eq, insert_sdiff_singleton, insert_eq_of_mem hb.1])⟩
      · obtain ⟨b, hbH, hbnot⟩ := not_subset.mp hHsub
        have hbB₁ : b ∉ B₁ := fun hbB₁ ↦ (eq_or_ne b a).elim (fun h ↦ ha.2 (h ▸ hbH)) fun hba ↦
          hbnot (M.mem_closure_of_mem' ⟨hbB₁, hba⟩ (hB₁.subset_ground hbB₁))
        refine ⟨b, ⟨hbH, hbB₁⟩, Or.inl ((((hB₁.indep.sdiff {a}).insert_indep_iff_of_notMem
          (fun h ↦ hbB₁ h.1)).mpr ⟨hH.subset_ground hbH, hbnot⟩).isBase_of_spanning ?_)⟩
        rw [spanning_iff_closure_eq (insert_subset (hH.subset_ground hbH)
            (sdiff_subset.trans hB₁.subset_ground)), ← closure_insert_closure_eq_closure_insert,
          hcl_hyp.closure_insert_eq_ground ⟨hH.subset_ground hbH, hbnot⟩]
    · rw [hB₁eq] at ha ⊢
      obtain ⟨b, hbB₂, hbH⟩ := not_subset.mp fun hs ↦
        hH.2.not_spanning (hB₂.spanning.superset hs hH.subset_ground)
      exact ⟨b, ⟨hbB₂, hbH⟩, Or.inl (hH.isBase_insert_sdiff ha.1 ⟨hB₂.subset_ground hbB₂, hbH⟩)⟩
    · rw [hB₁eq, hB₂eq] at ha; exact (ha.2 ha.1).elim
  have hmax : ∀ X, X ⊆ M.E →
      Matroid.ExistsMaximalSubsetProperty (fun I ↦ ∃ B, IsB B ∧ I ⊆ B) X := by
    intro X hXE I hI hIX
    have hP_iff : ∀ Y, (∃ B, IsB B ∧ Y ⊆ B) ↔ M.Indep Y ∨ Y = H := fun Y ↦
      ⟨fun ⟨_, hB, hYB⟩ ↦ hB.elim (fun hBm ↦ Or.inl (hBm.indep.subset hYB)) fun hEq ↦
          (eq_or_ne Y H).elim Or.inr fun hne ↦
            Or.inl (hH.1.ssubset_indep (ssubset_of_subset_of_ne (hEq ▸ hYB) hne)),
        fun hY ↦ hY.elim (fun hYm ↦ let ⟨B, hB, hYB⟩ := hYm.exists_isBase_superset
            ⟨B, Or.inl hB, hYB⟩) (fun hEq ↦ ⟨H, Or.inr rfl, hEq.le⟩)⟩
    by_cases hHok : H ⊆ X ∧ I ⊆ H
    · exact ⟨H, hHok.2, ⟨⟨H, Or.inr rfl, Subset.rfl⟩, hHok.1⟩, fun K ⟨hK, _⟩ hHK ↦
        ((hP_iff K).mp hK).elim (fun hKm ↦ (hH.1.not_indep (hKm.subset hHK)).elim) (· ▸ Subset.rfl)⟩
    · have hIm : M.Indep I := ((hP_iff I).mp hI).resolve_right fun hEq ↦
        hHok ⟨hEq ▸ hIX, hEq.subset⟩
      obtain ⟨J, hIJ, hJmax⟩ := M.maximality X hXE I hIm hIX
      exact ⟨J, hIJ, ⟨(hP_iff J).mpr (Or.inl hJmax.1.1), hJmax.1.2⟩, fun K ⟨hK, hKX⟩ hJK ↦
        ((hP_iff K).mp hK).elim (fun hKm ↦ hJmax.2 ⟨hKm, hKX⟩ hJK)
          (fun hEq ↦ (hHok ⟨hEq ▸ hKX, hIJ.trans (hJK.trans hEq.subset)⟩).elim)⟩
  exact ⟨Matroid.ofBase M.E IsB (let ⟨B, hB⟩ := M.exists_isBase; ⟨B, Or.inl hB⟩) hexch hmax hsub,
    rfl, fun _ ↦ Iff.rfl⟩

/-- Circuit–hyperplane relaxation `M.relax H` of `M` along `H`: returns the matroid with bases
`{B | M.IsBase B ∨ B = H}` when one exists on `M.E`, and defaults to `M` otherwise. -/
noncomputable def relax (M : Matroid α) (H : Set α) : Matroid α :=
  @dite _ (∃ M' : Matroid α, M'.E = M.E ∧ ∀ B, M'.IsBase B ↔ M.IsBase B ∨ B = H)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ M)
/-- Unfolded definition of `Matroid.relax`. -/
theorem relax_def (M : Matroid α) (H : Set α) :
    M.relax H = @dite _ (∃ M' : Matroid α, M'.E = M.E ∧ ∀ B, M'.IsBase B ↔ M.IsBase B ∨ B = H)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ M) := rfl
/-- The ground set of `M.relax H` is always `M.E`. -/
@[simp] theorem relax_ground (M : Matroid α) (H : Set α) : (M.relax H).E = M.E := by
  rw [relax_def]; split_ifs with h; exacts [h.choose_spec.1, rfl]
/-- Finiteness is preserved by `M.relax H`. -/
instance instFiniteRelax [M.Finite] (H : Set α) : (M.relax H).Finite :=
  ⟨by rw [relax_ground]; exact M.ground_finite⟩
/-- Base characterization of `M.relax H` for a circuit–hyperplane `H`. -/
theorem IsCircuitHyperplane.relax_isBase_iff (hH : M.IsCircuitHyperplane H) :
    (M.relax H).IsBase B ↔ M.IsBase B ∨ B = H := by
  rw [relax_def]; split_ifs with h; exacts [h.choose_spec.2 B, (h (exists_matroid_relax hH)).elim]
/-- The circuit–hyperplane `H` becomes a base of `M.relax H`. -/
lemma IsCircuitHyperplane.relax_isBase (hH : M.IsCircuitHyperplane H) : (M.relax H).IsBase H :=
  hH.relax_isBase_iff.mpr (Or.inr rfl)
/-- Every base of `M` remains a base of `M.relax H`. -/
lemma IsCircuitHyperplane.relax_isBase_of_isBase (hH : M.IsCircuitHyperplane H) (hB : M.IsBase B) :
    (M.relax H).IsBase B := hH.relax_isBase_iff.mpr (Or.inl hB)
/-- Independence characterization of `M.relax H` for a circuit–hyperplane `H`. -/
theorem IsCircuitHyperplane.relax_indep_iff (hH : M.IsCircuitHyperplane H) :
    (M.relax H).Indep I ↔ M.Indep I ∨ I = H := by
  rw [indep_iff]
  exact ⟨fun ⟨_, hB, hIB⟩ ↦ (hH.relax_isBase_iff.mp hB).elim
      (fun hBm ↦ Or.inl (hBm.indep.subset hIB))
      fun hEq ↦ (eq_or_ne I H).elim Or.inr fun hne ↦
        Or.inl (hH.1.ssubset_indep (ssubset_of_subset_of_ne (hEq ▸ hIB) hne)),
    fun hI ↦ hI.elim (fun hIm ↦ let ⟨B, hB, hIB⟩ := hIm.exists_isBase_superset
        ⟨B, hH.relax_isBase_of_isBase hB, hIB⟩) (fun hEq ↦ ⟨H, hH.relax_isBase, hEq.le⟩)⟩
/-- `RankFinite` is preserved by circuit–hyperplane relaxation. -/
theorem IsCircuitHyperplane.relax_rankFinite [RankFinite M] (hH : M.IsCircuitHyperplane H) :
    RankFinite (M.relax H) :=
  let ⟨_, hB⟩ := M.exists_isBase; (hH.relax_isBase_of_isBase hB).rankFinite_of_finite hB.finite
/-- Circuit–hyperplane relaxation preserves extended matroid rank `eRank`. -/
theorem IsCircuitHyperplane.relax_eRank (hH : M.IsCircuitHyperplane H) :
    (M.relax H).eRank = M.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rw [← (hH.relax_isBase_of_isBase hB).encard_eq_eRank, ← hB.encard_eq_eRank]
/-- Circuit–hyperplane relaxation preserves natural-number matroid rank `rank`. -/
theorem IsCircuitHyperplane.relax_rank (hH : M.IsCircuitHyperplane H) :
    (M.relax H).rank = M.rank := by rw [rank_def, hH.relax_eRank, rank_def]

/-- Every circuit of `M` distinct from `H` remains a circuit of `M.relax H`. -/
theorem IsCircuitHyperplane.relax_isCircuit_of_ne (hH : M.IsCircuitHyperplane H)
    (hC : M.IsCircuit C) (hCH : C ≠ H) : (M.relax H).IsCircuit C := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, relax_ground, hH.relax_indep_iff]
  exact ⟨⟨fun h ↦ h.elim hC.not_indep hCH, hC.subset_ground⟩,
    fun _ heC ↦ hH.relax_indep_iff.mpr (Or.inl (hC.sdiff_singleton_indep heC))⟩
/-- For any `x ∈ M.E \ H`, `insert x H` is a circuit of `M.relax H`. -/
theorem IsCircuitHyperplane.relax_isCircuit_insert (hH : M.IsCircuitHyperplane H)
    (hx : x ∈ M.E \ H) : (M.relax H).IsCircuit (insert x H) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, relax_ground, hH.relax_indep_iff]
  refine ⟨⟨fun h ↦ h.elim (fun hind ↦ hH.1.not_indep (hind.subset (subset_insert x H)))
      (fun hEq ↦ hx.2 (hEq ▸ mem_insert x H)),
    insert_subset hx.1 hH.subset_ground⟩, fun e he ↦ ?_⟩
  rw [hH.relax_indep_iff]
  rcases mem_insert_iff.mp he with rfl | heH
  · exact Or.inr (by simp [hx.2])
  · left
    have hEq : insert x H \ {e} = insert x (H \ {e}) :=
      insert_sdiff_of_notMem _ fun h ↦ hx.2 (mem_singleton_iff.mp h ▸ heH)
    exact hEq ▸ (hH.isBase_insert_sdiff heH hx).indep
/-- Exact circuit characterization of `M.relax H` for a circuit–hyperplane `H`: the circuits of
`M.relax H` are the circuits of `M` distinct from `H`, together with `insert x H` for all
`x ∈ M.E \ H`. -/
theorem IsCircuitHyperplane.relax_isCircuit_iff (hH : M.IsCircuitHyperplane H) :
    (M.relax H).IsCircuit C ↔
      (M.IsCircuit C ∧ C ≠ H) ∨ ∃ x ∈ M.E \ H, C = insert x H := by
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (fun ⟨hC, hne⟩ ↦ hH.relax_isCircuit_of_ne hC hne)
    (fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hH.relax_isCircuit_insert hx)⟩
  have hCsub : C ⊆ M.E := relax_ground M H ▸ hC.subset_ground
  have hCnotI : ¬ M.Indep C ∧ C ≠ H := by
    have h := hC.not_indep; rw [hH.relax_indep_iff] at h; exact not_or.mp h
  by_cases hHsub : H ⊆ C
  · obtain ⟨x, hxC, hxH⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hHsub hCnotI.2.symm)
    have hx : x ∈ M.E \ H := ⟨hCsub hxC, hxH⟩
    exact Or.inr ⟨x, hx, (hC.eq_of_dep_subset (hH.relax_isCircuit_insert hx).dep
      (insert_subset hxC hHsub)).symm⟩
  · refine Or.inl ⟨isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
      ⟨dep_iff.mpr ⟨hCnotI.1, hCsub⟩, fun e heC ↦ ?_⟩, hCnotI.2⟩
    exact (hH.relax_indep_iff.mp (hC.sdiff_singleton_indep heC)).resolve_right
      fun hEq ↦ hHsub (hEq ▸ sdiff_subset)
/-- A circuit–hyperplane relaxation `M.relax H` has no coloops. -/
theorem IsCircuitHyperplane.relax_not_isColoop (hH : M.IsCircuitHyperplane H) (e : α) :
    ¬ (M.relax H).IsColoop e := fun hco ↦ by
  by_cases heH : e ∈ H
  · obtain ⟨x, hxE, hxH⟩ := exists_of_ssubset hH.ssubset_ground
    rcases mem_insert_iff.mp (hco.mem_of_isBase
        (hH.relax_isBase_of_isBase (hH.isBase_insert_sdiff heH ⟨hxE, hxH⟩))) with rfl | he'
    exacts [hxH heH, he'.2 rfl]
  · exact heH (hco.mem_of_isBase hH.relax_isBase)
/-- Any circuit–hyperplane relaxation `M.relax H` is loopless (unconditionally, even if `M` has
loops). -/
theorem IsCircuitHyperplane.relax_loopless (hH : M.IsCircuitHyperplane H) :
    (M.relax H).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e _ hloop
  rcases hH.relax_isCircuit_iff.mp hloop.isCircuit with ⟨hCe, hne⟩ | ⟨x, hx, hEq⟩
  · have heH : e ∈ H := hH.isFlat.loops_subset (singleton_isCircuit.mp hCe)
    exact hCe.not_indep (hH.1.ssubset_indep (ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr heH, hne⟩))
  · obtain ⟨y, hy⟩ := hH.nonempty
    have hye : y = e := mem_singleton_iff.mp (hEq ▸ mem_insert_of_mem x hy)
    have hxe : x = e := mem_singleton_iff.mp (hEq ▸ mem_insert x H)
    exact hx.2 (hxe ▸ hye ▸ hy)
/-- Duality of circuit–hyperplane relaxation: `(M.relax H)✶ = M✶.relax (M.E \ H)`. -/
theorem IsCircuitHyperplane.relax_dual (hH : M.IsCircuitHyperplane H) :
    (M.relax H)✶ = M✶.relax (M.E \ H) := by
  refine ext_isBase (by simp) fun B hBE ↦ ?_
  rw [dual_ground, relax_ground] at hBE
  rw [dual_isBase_iff (by simpa using hBE), relax_ground, hH.relax_isBase_iff,
    hH.compl_dual.relax_isBase_iff, dual_isBase_iff hBE]
  exact or_congr Iff.rfl ⟨fun hEq ↦ by rw [← sdiff_sdiff_cancel_left hBE, hEq],
    fun hEq ↦ by rw [hEq, sdiff_sdiff_cancel_left hH.subset_ground]⟩
/-- Deleting an element `e ∈ H` from `M.relax H` yields `M ＼ {e}`. -/
theorem IsCircuitHyperplane.relax_deleteElem_of_mem (hH : M.IsCircuitHyperplane H) (he : e ∈ H) :
    (M.relax H) ＼ {e} = M ＼ {e} := ext_indep (by simp) fun _ _ ↦ by
  rw [delete_indep_iff, delete_indep_iff, hH.relax_indep_iff]
  exact ⟨fun ⟨hI, hd⟩ ↦ ⟨hI.resolve_right fun hEq ↦ disjoint_singleton_right.mp hd (hEq ▸ he), hd⟩,
    fun ⟨hI, hd⟩ ↦ ⟨Or.inl hI, hd⟩⟩
/-- Contracting an element `e ∈ M.E \ H` from `M.relax H` yields `M ／ {e}`. -/
theorem IsCircuitHyperplane.relax_contractElem_of_notMem (hH : M.IsCircuitHyperplane H)
    (he : e ∈ M.E \ H) : (M.relax H) ／ {e} = M ／ {e} := by
  rw [← dual_delete_dual, ← dual_delete_dual (M := M), hH.relax_dual,
    hH.compl_dual.relax_deleteElem_of_mem he]

/-- If `e ∈ H` and `(H \ {e}).Nonempty`, then `H \ {e}` is a circuit–hyperplane of `M ／ {e}`. -/
theorem IsCircuitHyperplane.contractElem_sdiff (hH : M.IsCircuitHyperplane H)
    (he : e ∈ H) (hne : (H \ {e}).Nonempty) : (M ／ {e}).IsCircuitHyperplane (H \ {e}) := by
  obtain ⟨f, hfH, hfe⟩ := hne
  have henl : M.IsNonloop e :=
    hH.1.isNonloop_of_mem ⟨e, he, f, hfH, Ne.symm (mem_singleton_iff.not.mp hfe)⟩ he
  refine ⟨?_, ?_⟩
  · rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, contract_ground,
      henl.contractElem_indep_iff]
    refine ⟨⟨fun ⟨_, hins⟩ ↦ hH.1.not_indep (by rwa [insert_sdiff_singleton, insert_eq_of_mem he]
        at hins), sdiff_subset_sdiff_left hH.subset_ground⟩, fun g hg ↦ ?_⟩
    rw [henl.contractElem_indep_iff]
    exact ⟨fun h ↦ h.1.2 rfl, (hH.1.sdiff_singleton_indep hg.1).subset fun _ hz ↦
      (mem_insert_iff.mp hz).elim (· ▸ ⟨he, fun h ↦ hg.2 h.symm⟩) fun hz' ↦ ⟨hz'.1.1, hz'.2⟩⟩
  · rw [isHyperplane_iff_compl_isCocircuit, contract_ground, isCocircuit_def, dual_contract,
      delete_isCircuit_iff, show (M.E \ {e}) \ (H \ {e}) = M.E \ H by
        ext z; simp only [mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨⟨hzE, hze⟩, hn⟩ ↦ ⟨hzE, fun hzH ↦ hn ⟨hzH, hze⟩⟩,
          fun ⟨hzE, hzH⟩ ↦ ⟨⟨hzE, fun hze ↦ hzH (hze ▸ he)⟩, fun h ↦ hzH h.1⟩⟩]
    exact ⟨⟨(isHyperplane_iff_compl_isCocircuit.mp hH.2).1,
      disjoint_singleton_right.mpr (·.2 he)⟩, sdiff_subset_sdiff_left hH.subset_ground⟩
/-- If `e ∈ H` and `(H \ {e}).Nonempty`, then `(M.relax H) ／ {e} = (M ／ {e}).relax (H \ {e})`. -/
theorem IsCircuitHyperplane.relax_contractElem_of_mem (hH : M.IsCircuitHyperplane H)
    (he : e ∈ H) (hne : (H \ {e}).Nonempty) : (M.relax H) ／ {e} = (M ／ {e}).relax (H \ {e}) := by
  obtain ⟨f, hfH, hfe⟩ := hne
  have henl : M.IsNonloop e :=
    hH.1.isNonloop_of_mem ⟨e, he, f, hfH, Ne.symm (mem_singleton_iff.not.mp hfe)⟩ he
  have henlR : (M.relax H).IsNonloop e :=
    indep_singleton.mp (hH.relax_indep_iff.mpr (Or.inl henl.indep))
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [henlR.contractElem_indep_iff, hH.relax_indep_iff,
    (hH.contractElem_sdiff he ⟨f, hfH, hfe⟩).relax_indep_iff, henl.contractElem_indep_iff]
  refine ⟨fun ⟨heI, hI⟩ ↦ hI.elim (fun h ↦ Or.inl ⟨heI, h⟩) fun hEq ↦ Or.inr ?_,
    fun h ↦ h.elim (fun ⟨heI, hI⟩ ↦ ⟨heI, Or.inl hI⟩) fun hEq ↦
      ⟨fun he' ↦ (hEq ▸ he').2 rfl,
        Or.inr (by rw [hEq, insert_sdiff_singleton, insert_eq_of_mem he])⟩⟩
  rw [← hEq]; ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun hz ↦ ⟨Or.inr hz, fun h ↦ heI (h ▸ hz)⟩, fun ⟨hz, hn⟩ ↦ hz.resolve_left hn⟩
/-- If `e ∈ M.E \ H` is not a coloop of `M`, then `H` remains a circuit–hyperplane of `M ＼ {e}`. -/
theorem IsCircuitHyperplane.deleteElem_of_not_isColoop (hH : M.IsCircuitHyperplane H)
    (he : e ∈ M.E \ H) (hnco : ¬ M.IsColoop e) : (M ＼ {e}).IsCircuitHyperplane H := by
  have hne : ((M.E \ H) \ {e}).Nonempty := by_contra fun hemp ↦
    hnco (singleton_isCocircuit.mp <|
      Subset.antisymm (fun z hz ↦ by_contra fun hze ↦ hemp ⟨z, hz, hze⟩)
        (singleton_subset_iff.mpr he) ▸ (isHyperplane_iff_compl_isCocircuit.mp hH.2).1)
  have hd := (hH.compl_dual.contractElem_sdiff he hne).compl_dual
  rw [dual_contract, dual_dual, contract_ground, dual_ground] at hd
  rwa [show (M.E \ {e}) \ ((M.E \ H) \ {e}) = H by
    ext z; simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨⟨hzE, hze⟩, hn⟩ ↦ by_contra fun hzH ↦ hn ⟨⟨hzE, hzH⟩, hze⟩,
      fun hzH ↦ ⟨⟨hH.subset_ground hzH, fun hze ↦ he.2 (hze ▸ hzH)⟩, (·.1.2 hzH)⟩⟩] at hd
/-- If `e ∈ M.E \ H` is not a coloop of `M`, then `(M.relax H) ＼ {e} = (M ＼ {e}).relax H`. -/
theorem IsCircuitHyperplane.relax_deleteElem_of_notMem (hH : M.IsCircuitHyperplane H)
    (he : e ∈ M.E \ H) (hnco : ¬ M.IsColoop e) : (M.relax H) ＼ {e} = (M ＼ {e}).relax H := by
  have hH' := hH.deleteElem_of_not_isColoop he hnco
  refine ext_indep (by simp) fun _ _ ↦ ?_
  rw [delete_indep_iff, hH.relax_indep_iff, hH'.relax_indep_iff, delete_indep_iff]
  exact ⟨fun ⟨hI, hd⟩ ↦ hI.elim (fun h ↦ Or.inl ⟨h, hd⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨hI, hd⟩ ↦ ⟨Or.inl hI, hd⟩) fun hEq ↦
      ⟨Or.inr hEq, hEq ▸ disjoint_singleton_right.mpr he.2⟩⟩

/-- Relational predicate for circuit–hyperplane relaxation: `M` is the relaxation of `N` along
circuit–hyperplane `H`. -/
def IsRelaxation (M N : Matroid α) (H : Set α) : Prop := N.IsCircuitHyperplane H ∧ M = N.relax H
/-- Unfolded definition of `Matroid.IsRelaxation`. -/
theorem isRelaxation_def (M N : Matroid α) (H : Set α) :
    IsRelaxation M N H ↔ N.IsCircuitHyperplane H ∧ M = N.relax H := Iff.rfl
/-- Characterization of `Matroid.IsRelaxation`. -/
@[simp, grind =] theorem isRelaxation_iff :
    IsRelaxation M N H ↔ N.IsCircuitHyperplane H ∧ M = N.relax H := Iff.rfl
/-- Bundled matroid isomorphism functoriality for circuit–hyperplane relaxation. -/
noncomputable def Iso.relax (e : M.Iso P) (hH : M.IsCircuitHyperplane H) :
    (M.relax H).Iso (P.relax (e.image H)) :=
  have hH' : P.IsCircuitHyperplane (e.image H) :=
    (e.isCircuitHyperplane_image_iff hH.subset_ground).mpr hH
  let g : (M.relax H).E ≃ (P.relax (e.image H)).E :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.val, relax_ground M H ▸ x.property⟩).val,
        (relax_ground P (e.image H)).symm ▸ (e.toEquiv _).property⟩
      invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.val, relax_ground P (e.image H) ▸ y.property⟩).val,
        (relax_ground M H).symm ▸ (e.toEquiv.symm _).property⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  Iso.ofForallIndep g fun I ↦ by
    have hIE : ((↑) '' I : Set α) ⊆ M.E := fun _ ⟨x, _, h⟩ ↦ h ▸ (relax_ground M H ▸ x.property)
    have himg : ((↑) '' (g '' I) : Set β) = e.image ((↑) '' I) := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨e.toEquiv ⟨x.val, relax_ground M H ▸ x.property⟩,
          ⟨⟨x.val, relax_ground M H ▸ x.property⟩, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨_, _⟩, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hxI, rfl⟩, rfl⟩
    rw [himg, hH.relax_indep_iff, hH'.relax_indep_iff, e.indep_image_iff hIE]
    refine or_congr Iff.rfl ⟨fun hEq ↦ by rw [hEq], fun hEq ↦ ?_⟩
    have h' := congr_arg e.symm.image hEq
    rwa [e.symm_image_image hIE, e.symm_image_image hH.subset_ground] at h'
/-- Isomorphism invariance of `IsRelaxation`. -/
theorem IsRelaxation.iso (h : IsRelaxation M N H) (e : N.Iso P) :
    M.IsIso (P.relax (e.image H)) := h.2 ▸ ⟨e.relax h.1⟩

/-- **Binary Symmetric-Difference Dependence**: in any binary matroid, the symmetric difference of
two distinct circuits is never independent. -/
theorem IsBinary.not_indep_symmDiff_of_isCircuit (hM : M.IsBinary) {C₁ C₂ : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    ¬ M.Indep (symmDiff C₁ C₂) := fun hind ↦ by
  obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
  obtain ⟨e, he₁, he₂⟩ := not_subset.mp fun h ↦ hne (hC₂.eq_of_dep_subset hC₁.dep h)
  have heB : e ∈ B := hsub (Or.inl ⟨he₁, he₂⟩)
  let K := M.E \ M.closure (B \ {e})
  have hK : M.IsCocircuit K := hB.compl_closure_sdiff_singleton_isCocircuit heB
  have hKe : e ∈ K := ⟨hB.subset_ground heB, ((hB.indep.sdiff {e}).insert_indep_iff_of_notMem
    (·.2 rfl)).mp (by rw [insert_sdiff_singleton, insert_eq_of_mem heB]; exact hB.indep) |>.2⟩
  have hK_notB : ∀ x ∈ B, x ≠ e → x ∉ K := fun x hxB hxe hxK ↦
    hxK.2 (M.mem_closure_of_mem' ⟨hxB, hxe⟩ (hB.subset_ground hxB))
  have hC₁K_eq : C₁ ∩ K = insert e (C₁ ∩ C₂ ∩ K) := Subset.antisymm (fun x ⟨hx₁, hxK⟩ ↦
      (eq_or_ne x e).elim Or.inl fun hxe ↦ (em (x ∈ C₂)).elim (fun hx₂ ↦ Or.inr ⟨⟨hx₁, hx₂⟩, hxK⟩)
        fun hx₂ ↦ (hK_notB x (hsub (Or.inl ⟨hx₁, hx₂⟩)) hxe hxK).elim)
    (insert_subset ⟨he₁, hKe⟩ fun _ h ↦ ⟨h.1.1, h.2⟩)
  have hC₂K_eq : C₂ ∩ K = C₁ ∩ C₂ ∩ K := Subset.antisymm (fun x ⟨hx₂, hxK⟩ ↦
      (em (x ∈ C₁)).elim (fun hx₁ ↦ ⟨⟨hx₁, hx₂⟩, hxK⟩) fun hx₁ ↦
        (hK_notB x (hsub (Or.inr ⟨hx₂, hx₁⟩)) (fun h ↦ hx₁ (h ▸ he₁)) hxK).elim)
    fun _ h ↦ ⟨h.1.2, h.2⟩
  have hev₁ := hM.even_ncard_inter_of_isCircuit_of_isCocircuit hC₁ hK
  have hev₂ := hM.even_ncard_inter_of_isCircuit_of_isCocircuit hC₂ hK
  have hnot : e ∉ C₁ ∩ C₂ ∩ K := fun h ↦ he₂ h.1.2
  have hfin : (C₁ ∩ C₂ ∩ K).Finite := (hM.finite_of_isCircuit hC₁).subset fun _ h ↦ h.1.1
  rw [hC₁K_eq, ncard_insert_of_notMem hnot hfin] at hev₁
  rw [hC₂K_eq] at hev₂; obtain ⟨k₁, hk₁⟩ := hev₁; obtain ⟨k₂, hk₂⟩ := hev₂; omega

/-- **Disjoint Circuit–Hyperplane Relaxation Non-Binarity**: if a finite-rank matroid `N` of rank
at least `3` has two disjoint circuit–hyperplanes `J` and `K`, then `N.relax J` is not binary. -/
theorem relax_not_isBinary_of_disjoint_isCircuitHyperplane [RankFinite N]
    (hJ : N.IsCircuitHyperplane J) (hK : N.IsCircuitHyperplane K)
    (hdisj : Disjoint J K) (hrk : 3 ≤ N.rank) : ¬ (N.relax J).IsBinary := fun hbin ↦ by
  have hKcard : K.ncard = N.rank := hK.ncard_eq_rank
  obtain ⟨x₁, hx₁K⟩ := hK.nonempty
  obtain ⟨x₂, hx₂K, hx₂₁⟩ : (K \ {x₁}).Nonempty := by_contra fun h ↦ by
    have : K.ncard ≤ 1 := by
      simpa using ncard_le_ncard (fun z hz ↦ by_contra fun hz1 ↦ h ⟨z, hz, hz1⟩)
        (finite_singleton x₁)
    omega
  have hx₁₂ : x₁ ≠ x₂ := Ne.symm (mem_singleton_iff.not.mp hx₂₁)
  have hx₁J : x₁ ∈ N.E \ J := ⟨hK.subset_ground hx₁K, disjoint_right.mp hdisj hx₁K⟩
  have hx₂J : x₂ ∈ N.E \ J := ⟨hK.subset_ground hx₂K, disjoint_right.mp hdisj hx₂K⟩
  have hsymm : symmDiff (insert x₁ J) (insert x₂ J) = {x₁, x₂} := by
    ext z; simp only [Set.mem_symmDiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hz, hn⟩ ↦ hz.elim Or.inl fun hj ↦ (hn (Or.inr hj)).elim)
        (fun ⟨hz, hn⟩ ↦ hz.elim Or.inr fun hj ↦ (hn (Or.inr hj)).elim),
      by rintro (rfl | rfl)
         exacts [Or.inl ⟨Or.inl rfl, fun h' ↦ h'.elim hx₁₂ hx₁J.2⟩,
           Or.inr ⟨Or.inl rfl, fun h' ↦ h'.elim hx₁₂.symm hx₂J.2⟩]⟩
  exact hbin.not_indep_symmDiff_of_isCircuit (hJ.relax_isCircuit_insert hx₁J)
    (hJ.relax_isCircuit_insert hx₂J) (fun hEq ↦ (mem_insert_iff.mp (hEq ▸ mem_insert x₁ J)).elim
      hx₁₂ hx₁J.2)
    (hsymm ▸ hJ.relax_indep_iff.mpr (Or.inl (hK.1.ssubset_indep (ssubset_of_subset_of_ne
      (pair_subset hx₁K hx₂K) fun hEq ↦ by have : K.ncard = 2 := by rw [← hEq, ncard_pair hx₁₂]
                                           omega))))

end CircuitHyperplaneRelaxation

/-! ### 3. Parallel Connections and Two-Sums -/

section ParallelConnAndTwoSum

variable {α β γ : Type*} {M M₁ M₂ : Matroid α} {I J : Set α} {p e : α}

private lemma eq_of_inter_singleton {A B : Set α} {q x : α} (h : A ∩ B = {q})
    (h1 : x ∈ A) (h2 : x ∈ B) : x = q := mem_singleton_iff.mp (h.subset ⟨h1, h2⟩)
private lemma union_inter_self {X₁ X₂ : Set α} (hI : I ⊆ X₁ ∪ X₂) : (I ∩ X₁) ∪ (I ∩ X₂) = I := by
  rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hI]
private lemma ncard_inter_add_disj {X₁ X₂ : Set α} (hi : X₁ ∩ X₂ = {p}) (hI : I ⊆ X₁ ∪ X₂)
    (hpI : p ∉ I) (h1 : (I ∩ X₁).Finite) (h2 : (I ∩ X₂).Finite) :
    (I ∩ X₁).ncard + (I ∩ X₂).ncard = I.ncard := by
  have hdj : Disjoint (I ∩ X₁) (I ∩ X₂) :=
    disjoint_left.mpr fun _ ⟨hx, a⟩ ⟨_, b⟩ ↦ hpI (eq_of_inter_singleton hi a b ▸ hx)
  rw [← ncard_union_eq hdj h1 h2, union_inter_self hI]
private lemma ncard_inter_add_mem {X₁ X₂ : Set α} (hi : X₁ ∩ X₂ = {p}) (hI : I ⊆ X₁ ∪ X₂)
    (hpI : p ∈ I) (h1 : (I ∩ X₁).Finite) (h2 : (I ∩ X₂).Finite) :
    I.ncard + 1 = (I ∩ X₁).ncard + (I ∩ X₂).ncard := by
  have h := ncard_union_add_ncard_inter (I ∩ X₁) (I ∩ X₂) h1 h2
  rwa [union_inter_self hI, show (I ∩ X₁) ∩ (I ∩ X₂) = {p} from subset_antisymm
    (fun _ ⟨⟨_, a⟩, ⟨_, b⟩⟩ ↦ hi.subset ⟨a, b⟩)
    (singleton_subset_iff.mpr ⟨⟨hpI, (hi.symm.subset rfl).1⟩, ⟨hpI, (hi.symm.subset rfl).2⟩⟩),
    ncard_singleton] at h
private lemma union_inter_left_of_inter_eq {X₁ X₂ A B : Set α} (hi : X₁ ∩ X₂ = {p})
    (hA : A ⊆ X₁) (hB : B ⊆ X₂) (hp : p ∈ B → p ∈ A) : (A ∪ B) ∩ X₁ = A :=
  subset_antisymm (fun _ ⟨h, h1⟩ ↦ h.elim id fun h2 ↦
    (eq_of_inter_singleton hi h1 (hB h2)).symm ▸ hp (eq_of_inter_singleton hi h1 (hB h2) ▸ h2))
    (subset_inter subset_union_left hA)
private lemma indep_exists_insert [RankFinite M] (hI : M.Indep I) (hJ : M.Indep J)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J \ I, M.Indep (insert e I) :=
  hI.exists_insert_of_encard_lt hJ
    (by rwa [← hI.finite.cast_ncard_eq, ← hJ.finite.cast_ncard_eq, Nat.cast_lt])
private lemma exists_isBase_mem (hp : M.IsNonloop p) : ∃ B, M.IsBase B ∧ p ∈ B :=
  let ⟨B, hB, hpB⟩ := hp.indep.subset_isBasis_of_subset (singleton_subset_iff.mpr hp.mem_ground)
  ⟨B, isBasis_ground_iff.mp hB, hpB rfl⟩

/-- Independence predicate of the parallel connection of `M₁` and `M₂` across basepoint `p`. -/
def parallelConnIndep (M₁ M₂ : Matroid α) (p : α) (I : Set α) : Prop :=
  I ⊆ M₁.E ∪ M₂.E ∧ M₁.Indep (I ∩ M₁.E) ∧ M₂.Indep (I ∩ M₂.E) ∧
    (M₁.Indep (insert p (I ∩ M₁.E)) ∨ M₂.Indep (insert p (I ∩ M₂.E)))
/-- Unfolded definition of `Matroid.parallelConnIndep`. -/
lemma parallelConnIndep_def : parallelConnIndep M₁ M₂ p I ↔ I ⊆ M₁.E ∪ M₂.E ∧
    M₁.Indep (I ∩ M₁.E) ∧ M₂.Indep (I ∩ M₂.E) ∧
      (M₁.Indep (insert p (I ∩ M₁.E)) ∨ M₂.Indep (insert p (I ∩ M₂.E))) := Iff.rfl
/-- Symmetry of `parallelConnIndep` in the two summands. -/
lemma parallelConnIndep_comm : parallelConnIndep M₁ M₂ p I ↔ parallelConnIndep M₂ M₁ p I := by
  simp only [parallelConnIndep_def, union_comm M₁.E M₂.E, or_comm]; tauto

private lemma parallelConnIndep.subset (hJ : parallelConnIndep M₁ M₂ p J) (hIJ : I ⊆ J) :
    parallelConnIndep M₁ M₂ p I :=
  ⟨hIJ.trans hJ.1, hJ.2.1.subset (inter_subset_inter_left _ hIJ),
    hJ.2.2.1.subset (inter_subset_inter_left _ hIJ),
    hJ.2.2.2.imp (·.subset (insert_subset_insert (inter_subset_inter_left _ hIJ)))
      (·.subset (insert_subset_insert (inter_subset_inter_left _ hIJ)))⟩
private lemma parallelConnIndep.finite [RankFinite M₁] [RankFinite M₂]
    (hI : parallelConnIndep M₁ M₂ p I) : I.Finite :=
  union_inter_self hI.1 ▸ hI.2.1.finite.union hI.2.2.1.finite
private lemma parallelConnIndep.insert_left (hI : parallelConnIndep M₁ M₂ p I)
    (hi : M₁.E ∩ M₂.E = {p}) (he : e ∈ M₁.E \ {p}) (h1 : M₁.Indep (insert e (I ∩ M₁.E)))
    (h3 : M₁.Indep (insert p (insert e (I ∩ M₁.E))) ∨ M₂.Indep (insert p (I ∩ M₂.E))) :
    parallelConnIndep M₁ M₂ p (insert e I) := by
  have h1' := insert_inter_of_mem (s := I) he.1
  have h2' := insert_inter_of_notMem (s := I) fun h2 ↦ he.2 (eq_of_inter_singleton hi he.1 h2)
  exact ⟨insert_subset (.inl he.1) hI.1, h1'.symm ▸ h1, h2'.symm ▸ hI.2.2.1, by rwa [h1', h2']⟩
private lemma parallelConnIndep.exists_pair_indep [RankFinite M₁] [RankFinite M₂]
    (hJ : parallelConnIndep M₁ M₂ p J) (hi : M₁.E ∩ M₂.E = {p}) :
    ∃ V₁ V₂, M₁.Indep V₁ ∧ M₂.Indep V₂ ∧ V₁ \ {p} = (J ∩ M₁.E) \ {p} ∧
      V₂ \ {p} = (J ∩ M₂.E) \ {p} ∧ J.ncard + 1 = V₁.ncard + V₂.ncard := by
  by_cases hpJ : p ∈ J
  · exact ⟨J ∩ M₁.E, J ∩ M₂.E, hJ.2.1, hJ.2.2.1, rfl, rfl,
      ncard_inter_add_mem hi hJ.1 hpJ hJ.2.1.finite hJ.2.2.1.finite⟩
  · have := ncard_inter_add_disj hi hJ.1 hpJ hJ.2.1.finite hJ.2.2.1.finite
    rcases hJ.2.2.2 with h1 | h2
    · exact ⟨insert p (J ∩ M₁.E), J ∩ M₂.E, h1, hJ.2.2.1, by simp, rfl, by
        rw [ncard_insert_of_notMem (fun hx : p ∈ J ∩ M₁.E ↦ hpJ hx.1) hJ.2.1.finite]; omega⟩
    · exact ⟨J ∩ M₁.E, insert p (J ∩ M₂.E), hJ.2.1, h2, rfl, by simp, by
        rw [ncard_insert_of_notMem (fun hx : p ∈ J ∩ M₂.E ↦ hpJ hx.1) hJ.2.2.1.finite]; omega⟩
private lemma parallelConnIndep.aug_comm
    (h : ∃ e ∈ J, e ∉ I ∧ parallelConnIndep M₂ M₁ p (insert e I)) :
    ∃ e ∈ J, e ∉ I ∧ parallelConnIndep M₁ M₂ p (insert e I) :=
  let ⟨e, h1, h2, h3⟩ := h; ⟨e, h1, h2, parallelConnIndep_comm.mp h3⟩
private lemma parallelConnIndep.aug_step_left [RankFinite M₁]
    (hI : parallelConnIndep M₁ M₂ p I) (hi : M₁.E ∩ M₂.E = {p}) {V₁ : Set α}
    (hV1 : M₁.Indep V₁) (hV1d : V₁ \ {p} = (J ∩ M₁.E) \ {p})
    (hlt : (I ∩ M₁.E).ncard < V₁.ncard) (h2 : M₂.Indep (insert p (I ∩ M₂.E)))
    (hnep : ∀ e ∈ V₁ \ (I ∩ M₁.E), M₁.Indep (insert e (I ∩ M₁.E)) → e ≠ p) :
    ∃ e ∈ J, e ∉ I ∧ parallelConnIndep M₁ M₂ p (insert e I) := by
  obtain ⟨e, heV, he_ind⟩ := indep_exists_insert hI.2.1 hV1 hlt
  have hep := hnep e heV he_ind; have heJ1 : e ∈ (J ∩ M₁.E) \ {p} := hV1d ▸ ⟨heV.1, hep⟩
  exact ⟨e, heJ1.1.1, (heV.2 ⟨·, heJ1.1.2⟩), hI.insert_left hi ⟨heJ1.1.2, hep⟩ he_ind (.inr h2)⟩
private lemma parallelConnIndep.aug_of_not_left [RankFinite M₁] [RankFinite M₂]
    (hI : parallelConnIndep M₁ M₂ p I) (hJ : parallelConnIndep M₁ M₂ p J)
    (hi : M₁.E ∩ M₂.E = {p}) (hlt : I.ncard < J.ncard)
    (hn1 : ¬ M₁.Indep (insert p (I ∩ M₁.E))) :
    ∃ e ∈ J, e ∉ I ∧ parallelConnIndep M₁ M₂ p (insert e I) := by
  have h2 := hI.2.2.2.resolve_left hn1
  have hpI : p ∉ I := fun hp ↦ hn1 (by
    rw [insert_eq_of_mem (⟨hp, (hi.symm.subset rfl).1⟩ : p ∈ I ∩ M₁.E)]; exact hI.2.1)
  have := ncard_inter_add_disj hi hI.1 hpI hI.2.1.finite hI.2.2.1.finite
  have := ncard_insert_of_notMem (fun hx : p ∈ I ∩ M₂.E ↦ hpI hx.1) hI.2.2.1.finite
  obtain ⟨V₁, V₂, hV1, hV2, hV1d, hV2d, _⟩ := hJ.exists_pair_indep hi
  rcases (by omega : (I ∩ M₁.E).ncard < V₁.ncard ∨
      (insert p (I ∩ M₂.E)).ncard < V₂.ncard) with hlt1 | hlt2
  · exact hI.aug_step_left hi hV1 hV1d hlt1 h2 fun _ _ he_ind hep ↦ hn1 (hep ▸ he_ind)
  · obtain ⟨e, ⟨heV2, heI2⟩, he_ind⟩ := indep_exists_insert h2 hV2 hlt2
    have hep : e ≠ p := fun h ↦ heI2 (h ▸ mem_insert _ _)
    have heJ2 : e ∈ (J ∩ M₂.E) \ {p} := hV2d ▸ ⟨heV2, hep⟩
    have he_ind' : M₂.Indep (insert p (insert e (I ∩ M₂.E))) := by rwa [insert_comm]
    exact parallelConnIndep.aug_comm ⟨e, heJ2.1.1, (heI2 <| mem_insert_of_mem p ⟨·, heJ2.1.2⟩),
      (parallelConnIndep_comm.mp hI).insert_left (inter_comm _ _ ▸ hi) ⟨heJ2.1.2, hep⟩
        (he_ind'.subset (subset_insert p _)) (.inl he_ind')⟩
private lemma parallelConnIndep.aug [RankFinite M₁] [RankFinite M₂]
    (hI : parallelConnIndep M₁ M₂ p I) (hJ : parallelConnIndep M₁ M₂ p J)
    (hi : M₁.E ∩ M₂.E = {p}) (hlt : I.encard < J.encard) :
    ∃ e ∈ J, e ∉ I ∧ parallelConnIndep M₁ M₂ p (insert e I) := by
  have hp1 : p ∈ M₁.E := (hi.symm.subset rfl).1; have hp2 : p ∈ M₂.E := (hi.symm.subset rfl).2
  have hlt_n : I.ncard < J.ncard := by
    rwa [← hI.finite.cast_ncard_eq, ← hJ.finite.cast_ncard_eq, Nat.cast_lt] at hlt
  by_cases hn1 : M₁.Indep (insert p (I ∩ M₁.E))
  · by_cases hn2 : M₂.Indep (insert p (I ∩ M₂.E))
    · have hpair {V₁ V₂} (hV1 : M₁.Indep V₁) (hV2 : M₂.Indep V₂)
          (hV1d : V₁ \ {p} = (J ∩ M₁.E) \ {p}) (hV2d : V₂ \ {p} = (J ∩ M₂.E) \ {p})
          (hor : (I ∩ M₁.E).ncard < V₁.ncard ∨ (I ∩ M₂.E).ncard < V₂.ncard)
          (hok : p ∈ I ∨ p ∉ V₁ ∧ p ∉ V₂) := hor.elim
        (fun hlt1 ↦ hI.aug_step_left hi hV1 hV1d hlt1 hn2 fun _ heV _ hep ↦
          hok.elim (fun h ↦ heV.2 (hep ▸ ⟨h, hp1⟩)) (fun h ↦ h.1 (hep ▸ heV.1)))
        (fun hlt2 ↦ parallelConnIndep.aug_comm <| (parallelConnIndep_comm.mp hI).aug_step_left
          (inter_comm _ _ ▸ hi) hV2 hV2d hlt2 hn1 fun _ heV _ hep ↦
            hok.elim (fun h ↦ heV.2 (hep ▸ ⟨h, hp2⟩)) (fun h ↦ h.2 (hep ▸ heV.1)))
      by_cases hpI : p ∈ I
      · have := ncard_inter_add_mem hi hI.1 hpI hI.2.1.finite hI.2.2.1.finite
        obtain ⟨V₁, V₂, hV1, hV2, hV1d, hV2d, _⟩ := hJ.exists_pair_indep hi
        exact hpair hV1 hV2 hV1d hV2d (by omega) (.inl hpI)
      · by_cases hpJ : p ∈ J
        · exact ⟨p, hpJ, hpI, insert_subset (.inl hp1) hI.1, by rwa [insert_inter_of_mem hp1],
            by rwa [insert_inter_of_mem hp2], .inl (by rwa [insert_inter_of_mem hp1, insert_idem])⟩
        · have := ncard_inter_add_disj hi hI.1 hpI hI.2.1.finite hI.2.2.1.finite
          have := ncard_inter_add_disj hi hJ.1 hpJ hJ.2.1.finite hJ.2.2.1.finite
          exact hpair hJ.2.1 hJ.2.2.1 rfl rfl (by omega) (.inr ⟨(hpJ ·.1), (hpJ ·.1)⟩)
    · exact parallelConnIndep.aug_comm <| (parallelConnIndep_comm.mp hI).aug_of_not_left
        (parallelConnIndep_comm.mp hJ) (inter_comm _ _ ▸ hi) hlt_n hn2
  · exact hI.aug_of_not_left hJ hi hlt_n hn1

/-- When `M₁, M₂` have finite rank, `M₁.E ∩ M₂.E = {p}`, and `p` is a nonloop in one summand,
`parallelConnIndep M₁ M₂ p` defines a matroid on `M₁.E ∪ M₂.E`. -/
theorem exists_matroid_parallelConnIndep [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp : M₁.IsNonloop p ∨ M₂.IsNonloop p) :
    ∃ M : Matroid α, M.E = M₁.E ∪ M₂.E ∧ ∀ I, M.Indep I ↔ parallelConnIndep M₁ M₂ p I :=
  ⟨(IndepMatroid.ofBddAugment (E := M₁.E ∪ M₂.E) (Indep := parallelConnIndep M₁ M₂ p)
    (indep_empty := ⟨empty_subset _, by simp, by simp,
      hp.imp (by simpa using ·.indep) (by simpa using ·.indep)⟩)
    (indep_subset := fun _ _ hJ hIJ ↦ hJ.subset hIJ)
    (indep_aug := fun _ _ hI hJ hlt ↦ hI.aug hJ hinter hlt)
    (indep_bdd := ⟨M₁.rank + M₂.rank, fun _ hI ↦ by
      rw [← union_inter_self hI.1, Nat.cast_add, M₁.cast_rank_eq, M₂.cast_rank_eq]
      exact (encard_union_le _ _).trans <| hI.2.1.eRk_eq_encard ▸ hI.2.2.1.eRk_eq_encard ▸
        add_le_add (M₁.eRk_le_eRank _) (M₂.eRk_le_eRank _)⟩)
    (subset_ground := fun _ hI ↦ hI.1)).matroid, rfl, fun _ ↦ Iff.rfl⟩

/-- External parallel connection $P(M_1, M_2; p)$ across basepoint `p`; defaults to
`loopyOn (M₁.E ∪ M₂.E)` when `parallelConnIndep M₁ M₂ p` does not define a matroid. -/
noncomputable def parallelConn (M₁ M₂ : Matroid α) (p : α) : Matroid α :=
  @dite _ (∃ M : Matroid α, M.E = M₁.E ∪ M₂.E ∧ ∀ I, M.Indep I ↔ parallelConnIndep M₁ M₂ p I)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ loopyOn (M₁.E ∪ M₂.E))
/-- Unfolded definition of `Matroid.parallelConn`. -/
lemma parallelConn_def (M₁ M₂ : Matroid α) (p : α) :
    parallelConn M₁ M₂ p = @dite _ (∃ M : Matroid α, M.E = M₁.E ∪ M₂.E ∧
      ∀ I, M.Indep I ↔ parallelConnIndep M₁ M₂ p I) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ loopyOn (M₁.E ∪ M₂.E)) := rfl
/-- The ground set of `parallelConn M₁ M₂ p` is `M₁.E ∪ M₂.E`. -/
@[simp] lemma parallelConn_ground (M₁ M₂ : Matroid α) (p : α) :
    (parallelConn M₁ M₂ p).E = M₁.E ∪ M₂.E := by
  rw [parallelConn_def]; split_ifs with h; exacts [h.choose_spec.1, rfl]
/-- Finiteness of `parallelConn M₁ M₂ p` when both summands are finite. -/
instance instFiniteParallelConn [M₁.Finite] [M₂.Finite] : (parallelConn M₁ M₂ p).Finite :=
  ⟨by rw [parallelConn_ground]; exact M₁.ground_finite.union M₂.ground_finite⟩
/-- Independence characterization of `parallelConn M₁ M₂ p`. -/
lemma parallelConn_indep_iff [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp : M₁.IsNonloop p ∨ M₂.IsNonloop p) :
    (parallelConn M₁ M₂ p).Indep I ↔ parallelConnIndep M₁ M₂ p I := by
  rw [parallelConn_def]; split_ifs with h'
  exacts [h'.choose_spec.2 I, (h' (exists_matroid_parallelConnIndep hinter hp)).elim]
/-- Commutativity of `parallelConn` when `M₁.E ∩ M₂.E = {p}` and `p` is a nonloop in one summand. -/
lemma parallelConn_comm [RankFinite M₁] [RankFinite M₂] (hinter : M₁.E ∩ M₂.E = {p})
    (hp : M₁.IsNonloop p ∨ M₂.IsNonloop p) : parallelConn M₁ M₂ p = parallelConn M₂ M₁ p :=
  ext_indep (by simp [union_comm]) fun _ _ ↦ by
    rw [parallelConn_indep_iff hinter hp,
      parallelConn_indep_iff (inter_comm _ _ ▸ hinter) hp.symm, parallelConnIndep_comm]
/-- `RankFinite` for `parallelConn M₁ M₂ p`. -/
lemma parallelConn_rankFinite [RankFinite M₁] [RankFinite M₂] (hinter : M₁.E ∩ M₂.E = {p})
    (hp : M₁.IsNonloop p ∨ M₂.IsNonloop p) : RankFinite (parallelConn M₁ M₂ p) :=
  let ⟨_, hB⟩ := (parallelConn M₁ M₂ p).exists_isBase
  hB.rankFinite_of_finite (((parallelConn_indep_iff hinter hp).mp hB.indep).finite)
/-- Rank formula for `parallelConn M₁ M₂ p`. -/
lemma parallelConn_rank_add_one [RankFinite M₁] [RankFinite M₂] (hinter : M₁.E ∩ M₂.E = {p})
    (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p) :
    (parallelConn M₁ M₂ p).rank + 1 = M₁.rank + M₂.rank := by
  have : RankFinite (parallelConn M₁ M₂ p) := parallelConn_rankFinite hinter (.inl hp₁)
  obtain ⟨B, hB⟩ := (parallelConn M₁ M₂ p).exists_isBase
  obtain ⟨V₁, V₂, hV1, hV2, -, -, _⟩ :=
    ((parallelConn_indep_iff hinter (.inl hp₁)).mp hB.indep).exists_pair_indep hinter
  have := hV1.rk_eq_ncard ▸ M₁.rk_le_rank V₁; have := hV2.rk_eq_ncard ▸ M₂.rk_le_rank V₂
  have := hB.ncard_eq_rank
  obtain ⟨B₁, hB1, hp1'⟩ := exists_isBase_mem hp₁; obtain ⟨B₂, hB2, hp2'⟩ := exists_isBase_mem hp₂
  have hi1 := union_inter_left_of_inter_eq hinter hB1.subset_ground hB2.subset_ground fun _ ↦ hp1'
  have hi2 := union_comm B₁ B₂ ▸ union_inter_left_of_inter_eq (inter_comm _ _ ▸ hinter)
    hB2.subset_ground hB1.subset_ground fun _ ↦ hp2'
  have hindU : (parallelConn M₁ M₂ p).Indep (B₁ ∪ B₂) :=
    (parallelConn_indep_iff hinter (.inl hp₁)).mpr
      ⟨union_subset_union hB1.subset_ground hB2.subset_ground, hi1.symm ▸ hB1.indep,
        hi2.symm ▸ hB2.indep, .inl (by rw [hi1, insert_eq_of_mem hp1']; exact hB1.indep)⟩
  have hnc := ncard_union_add_ncard_inter B₁ B₂ hB1.finite hB2.finite
  rw [show B₁ ∩ B₂ = {p} from subset_antisymm (fun _ ⟨h1, h2⟩ ↦
      hinter.subset ⟨hB1.subset_ground h1, hB2.subset_ground h2⟩)
      (singleton_subset_iff.mpr ⟨hp1', hp2'⟩),
    ncard_singleton, hB1.ncard_eq_rank, hB2.ncard_eq_rank] at hnc
  have := hindU.rk_eq_ncard ▸ (parallelConn M₁ M₂ p).rk_le_rank (B₁ ∪ B₂); omega

private lemma indep_isBase_of_rank_le [RankFinite M] (hI : M.Indep I) (h : M.rank ≤ I.ncard) :
    M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  exact (eq_of_subset_of_ncard_le hIB (hB.ncard_eq_rank ▸ h) hB.finite) ▸ hB

/-- Base characterization of `parallelConn M₁ M₂ p`: a subset `B` is a base of
`parallelConn M₁ M₂ p` iff `B ⊆ M₁.E ∪ M₂.E` and either `p ∈ B` with both restrictions bases of
`M₁` and `M₂`, or `p ∉ B` with one restriction a base of `Mᵢ` and the other a base of
`Mⱼ ／ {p}`. -/
theorem parallelConn_isBase_iff [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p) {B : Set α} :
    (parallelConn M₁ M₂ p).IsBase B ↔ B ⊆ M₁.E ∪ M₂.E ∧
      ((p ∈ B ∧ M₁.IsBase (B ∩ M₁.E) ∧ M₂.IsBase (B ∩ M₂.E)) ∨
        (p ∉ B ∧ M₁.IsBase (B ∩ M₁.E) ∧ (M₂ ／ {p}).IsBase (B ∩ M₂.E)) ∨
        (p ∉ B ∧ (M₁ ／ {p}).IsBase (B ∩ M₁.E) ∧ M₂.IsBase (B ∩ M₂.E))) := by
  have : RankFinite (parallelConn M₁ M₂ p) := parallelConn_rankFinite hinter (.inl hp₁)
  have hrk := parallelConn_rank_add_one hinter hp₁ hp₂
  constructor
  · intro hB
    have hI := (parallelConn_indep_iff hinter (.inl hp₁)).mp hB.indep
    have hBc : B.ncard + 1 = M₁.rank + M₂.rank := by rw [hB.ncard_eq_rank, hrk]
    have hle1 : (B ∩ M₁.E).ncard ≤ M₁.rank := hI.2.1.rk_eq_ncard ▸ M₁.rk_le_rank _
    have hle2 : (B ∩ M₂.E).ncard ≤ M₂.rank := hI.2.2.1.rk_eq_ncard ▸ M₂.rk_le_rank _
    refine ⟨hI.1, ?_⟩
    by_cases hpB : p ∈ B
    · have hnc := ncard_inter_add_mem hinter hI.1 hpB hI.2.1.finite hI.2.2.1.finite
      exact Or.inl ⟨hpB, indep_isBase_of_rank_le hI.2.1 (by omega),
        indep_isBase_of_rank_le hI.2.2.1 (by omega)⟩
    · have hnc := ncard_inter_add_disj hinter hI.1 hpB hI.2.1.finite hI.2.2.1.finite
      rcases hI.2.2.2 with h1p | h2p
      · have hnot1 : p ∉ B ∩ M₁.E := (hpB ·.1)
        have h1c := ncard_insert_of_notMem hnot1 hI.2.1.finite
        have h1le : (insert p (B ∩ M₁.E)).ncard ≤ M₁.rank := h1p.rk_eq_ncard ▸ M₁.rk_le_rank _
        refine Or.inr (Or.inr ⟨hpB, ?_, indep_isBase_of_rank_le hI.2.2.1 (by omega)⟩)
        rw [hp₁.indep.contract_isBase_iff, union_singleton, disjoint_singleton_right]
        exact ⟨indep_isBase_of_rank_le h1p (by omega), hnot1⟩
      · have hnot2 : p ∉ B ∩ M₂.E := (hpB ·.1)
        have h2c := ncard_insert_of_notMem hnot2 hI.2.2.1.finite
        have h2le : (insert p (B ∩ M₂.E)).ncard ≤ M₂.rank := h2p.rk_eq_ncard ▸ M₂.rk_le_rank _
        refine Or.inr (Or.inl ⟨hpB, indep_isBase_of_rank_le hI.2.1 (by omega), ?_⟩)
        rw [hp₂.indep.contract_isBase_iff, union_singleton, disjoint_singleton_right]
        exact ⟨indep_isBase_of_rank_le h2p (by omega), hnot2⟩
  · rintro ⟨hBsub, ⟨hpB, hB1, hB2⟩ | ⟨hpB, hB1, hB2⟩ | ⟨hpB, hB1, hB2⟩⟩
    · have hI : (parallelConn M₁ M₂ p).Indep B :=
        (parallelConn_indep_iff hinter (.inl hp₁)).mpr ⟨hBsub, hB1.indep, hB2.indep,
          .inl (by rw [insert_eq_of_mem (⟨hpB, hp₁.mem_ground⟩ : p ∈ B ∩ M₁.E)]; exact hB1.indep)⟩
      have hnc := ncard_inter_add_mem hinter hBsub hpB hB1.finite hB2.finite
      rw [hB1.ncard_eq_rank, hB2.ncard_eq_rank] at hnc
      exact indep_isBase_of_rank_le hI (by omega)
    · rw [hp₂.indep.contract_isBase_iff, union_singleton, disjoint_singleton_right] at hB2
      have h2fin : (B ∩ M₂.E).Finite := hB2.1.finite.subset (subset_insert p _)
      have hI : (parallelConn M₁ M₂ p).Indep B :=
        (parallelConn_indep_iff hinter (.inl hp₁)).mpr
          ⟨hBsub, hB1.indep, hB2.1.indep.subset (subset_insert p _), .inr hB2.1.indep⟩
      have hnc := ncard_inter_add_disj hinter hBsub hpB hB1.finite h2fin
      have hnc2 := ncard_insert_of_notMem hB2.2 h2fin
      rw [hB1.ncard_eq_rank] at hnc; rw [hB2.1.ncard_eq_rank] at hnc2
      exact indep_isBase_of_rank_le hI (by omega)
    · rw [hp₁.indep.contract_isBase_iff, union_singleton, disjoint_singleton_right] at hB1
      have h1fin : (B ∩ M₁.E).Finite := hB1.1.finite.subset (subset_insert p _)
      have hI : (parallelConn M₁ M₂ p).Indep B :=
        (parallelConn_indep_iff hinter (.inl hp₁)).mpr
          ⟨hBsub, hB1.1.indep.subset (subset_insert p _), hB2.indep, .inl hB1.1.indep⟩
      have hnc := ncard_inter_add_disj hinter hBsub hpB h1fin hB2.finite
      have hnc1 := ncard_insert_of_notMem hB1.2 h1fin
      rw [hB2.ncard_eq_rank] at hnc; rw [hB1.1.ncard_eq_rank] at hnc1
      exact indep_isBase_of_rank_le hI (by omega)

/-- Subset rank formula for `parallelConn M₁ M₂ p`: for every `X : Set α`,
`(parallelConn M₁ M₂ p).rk X = min (M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E))
  (M₁.rk (insert p (X ∩ M₁.E)) + M₂.rk (insert p (X ∩ M₂.E)) - 1)`. -/
theorem parallelConn_rk [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p) (X : Set α) :
    (parallelConn M₁ M₂ p).rk X =
      min (M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E))
        (M₁.rk (insert p (X ∩ M₁.E)) + M₂.rk (insert p (X ∩ M₂.E)) - 1) := by
  have : RankFinite (parallelConn M₁ M₂ p) := parallelConn_rankFinite hinter (.inl hp₁)
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (parallelConn M₁ M₂ p).exists_isBasis' X
    have hIp := (parallelConn_indep_iff hinter (.inl hp₁)).mp hI.indep
    have h1le : (I ∩ M₁.E).ncard ≤ M₁.rk (X ∩ M₁.E) :=
      hIp.2.1.rk_eq_ncard ▸ M₁.rk_mono (inter_subset_inter_left _ hI.subset)
    have h2le : (I ∩ M₂.E).ncard ≤ M₂.rk (X ∩ M₂.E) :=
      hIp.2.2.1.rk_eq_ncard ▸ M₂.rk_mono (inter_subset_inter_left _ hI.subset)
    have hsum : I.ncard ≤ (I ∩ M₁.E).ncard + (I ∩ M₂.E).ncard := by
      calc I.ncard = ((I ∩ M₁.E) ∪ (I ∩ M₂.E)).ncard := by rw [union_inter_self hIp.1]
        _ ≤ _ := ncard_union_le _ _
    obtain ⟨V₁, V₂, hV1, hV2, hV1d, hV2d, hcard⟩ := hIp.exists_pair_indep hinter
    have hV1sub : V₁ ⊆ insert p (X ∩ M₁.E) := fun x hx ↦ (eq_or_ne x p).elim
      (fun h ↦ h.symm ▸ mem_insert p _) fun hne ↦ by
        have hx' : x ∈ (I ∩ M₁.E) \ {p} := hV1d ▸ ⟨hx, hne⟩
        exact mem_insert_of_mem p (inter_subset_inter_left _ hI.subset hx'.1)
    have hV2sub : V₂ ⊆ insert p (X ∩ M₂.E) := fun x hx ↦ (eq_or_ne x p).elim
      (fun h ↦ h.symm ▸ mem_insert p _) fun hne ↦ by
        have hx' : x ∈ (I ∩ M₂.E) \ {p} := hV2d ▸ ⟨hx, hne⟩
        exact mem_insert_of_mem p (inter_subset_inter_left _ hI.subset hx'.1)
    have hV1le : V₁.ncard ≤ M₁.rk (insert p (X ∩ M₁.E)) := hV1.rk_eq_ncard ▸ M₁.rk_mono hV1sub
    have hV2le : V₂.ncard ≤ M₂.rk (insert p (X ∩ M₂.E)) := hV2.rk_eq_ncard ▸ M₂.rk_mono hV2sub
    rw [hI.rk_eq_ncard]
    exact le_min (by omega) (by omega)
  · by_cases hpX : p ∈ X
    · have hpX1 : p ∈ X ∩ M₁.E := ⟨hpX, hp₁.mem_ground⟩
      have hpX2 : p ∈ X ∩ M₂.E := ⟨hpX, hp₂.mem_ground⟩
      obtain ⟨I₁, hI1, hpI1⟩ := hp₁.indep.subset_isBasis_of_subset
        (singleton_subset_iff.mpr hpX1) inter_subset_right
      obtain ⟨I₂, hI2, hpI2⟩ := hp₂.indep.subset_isBasis_of_subset
        (singleton_subset_iff.mpr hpX2) inter_subset_right
      have hJsub : I₁ ∪ I₂ ⊆ M₁.E ∪ M₂.E :=
        union_subset_union hI1.indep.subset_ground hI2.indep.subset_ground
      have hi1 := union_inter_left_of_inter_eq hinter hI1.indep.subset_ground
        hI2.indep.subset_ground fun _ ↦ hpI1 rfl
      have hi2 := union_comm I₁ I₂ ▸ union_inter_left_of_inter_eq (inter_comm _ _ ▸ hinter)
        hI2.indep.subset_ground hI1.indep.subset_ground fun _ ↦ hpI2 rfl
      have hJind : (parallelConn M₁ M₂ p).Indep (I₁ ∪ I₂) :=
        (parallelConn_indep_iff hinter (.inl hp₁)).mpr ⟨hJsub, hi1.symm ▸ hI1.indep,
          hi2.symm ▸ hI2.indep, .inl (by rw [hi1, insert_eq_of_mem (hpI1 rfl)]; exact hI1.indep)⟩
      have hnc := ncard_inter_add_mem hinter hJsub (Or.inl (hpI1 rfl))
        (hi1.symm ▸ hI1.indep.finite) (hi2.symm ▸ hI2.indep.finite)
      rw [hi1, hi2, ← hI1.rk_eq_ncard, ← hI2.rk_eq_ncard] at hnc
      have hle : (I₁ ∪ I₂).ncard ≤ (parallelConn M₁ M₂ p).rk X :=
        hJind.rk_eq_ncard ▸ (parallelConn M₁ M₂ p).rk_mono
          (union_subset (hI1.subset.trans inter_subset_left) (hI2.subset.trans inter_subset_left))
      rw [insert_eq_of_mem hpX1, insert_eq_of_mem hpX2]
      exact (min_le_right _ _).trans (by omega)
    · have hbuild {I₁ I₂ : Set α} (hI1X : I₁ ⊆ X ∩ M₁.E) (hI2X : I₂ ⊆ X ∩ M₂.E)
          (hI1 : M₁.Indep I₁) (hI2 : M₂.Indep I₂)
          (hor : M₁.Indep (insert p I₁) ∨ M₂.Indep (insert p I₂)) :
          I₁.ncard + I₂.ncard ≤ (parallelConn M₁ M₂ p).rk X := by
        have hJsub : I₁ ∪ I₂ ⊆ M₁.E ∪ M₂.E :=
          union_subset_union hI1.subset_ground hI2.subset_ground
        have hi1 := union_inter_left_of_inter_eq hinter hI1.subset_ground hI2.subset_ground
          fun h ↦ (hpX (hI2X h).1).elim
        have hi2 := union_comm I₁ I₂ ▸ union_inter_left_of_inter_eq (inter_comm _ _ ▸ hinter)
          hI2.subset_ground hI1.subset_ground fun h ↦ (hpX (hI1X h).1).elim
        have hJind : (parallelConn M₁ M₂ p).Indep (I₁ ∪ I₂) :=
          (parallelConn_indep_iff hinter (.inl hp₁)).mpr
            ⟨hJsub, hi1.symm ▸ hI1, hi2.symm ▸ hI2, by rwa [hi1, hi2]⟩
        have hpJ : p ∉ I₁ ∪ I₂ := fun h ↦
          h.elim (fun h1 ↦ hpX (hI1X h1).1) (fun h2 ↦ hpX (hI2X h2).1)
        have hnc := ncard_inter_add_disj hinter hJsub hpJ (hi1.symm ▸ hI1.finite)
          (hi2.symm ▸ hI2.finite)
        rw [hi1, hi2] at hnc
        exact hnc ▸ hJind.rk_eq_ncard ▸ (parallelConn M₁ M₂ p).rk_mono
          (union_subset (hI1X.trans inter_subset_left) (hI2X.trans inter_subset_left))
      obtain ⟨I₁, hI1⟩ := M₁.exists_isBasis (X ∩ M₁.E)
      obtain ⟨I₂, hI2⟩ := M₂.exists_isBasis (X ∩ M₂.E)
      by_cases hcl1 : p ∈ M₁.closure (X ∩ M₁.E)
      · by_cases hcl2 : p ∈ M₂.closure (X ∩ M₂.E)
        · obtain ⟨J₁, hJ1, hpJ1⟩ := hp₁.indep.subset_isBasis_of_subset
            (singleton_subset_iff.mpr (mem_insert p (X ∩ M₁.E)))
            (insert_subset hp₁.mem_ground inter_subset_right)
          have hJ1sub : J₁ \ {p} ⊆ X ∩ M₁.E := fun x ⟨hxJ, hxp⟩ ↦
            (mem_insert_iff.mp (hJ1.subset hxJ)).resolve_left hxp
          have hJ1ins : insert p (J₁ \ {p}) = J₁ := by
            rw [insert_sdiff_singleton, insert_eq_of_mem (hpJ1 rfl)]
          have hle := hbuild hJ1sub hI2.subset (hJ1.indep.subset sdiff_subset) hI2.indep
            (.inl (hJ1ins.symm ▸ hJ1.indep))
          have hnc1 := ncard_sdiff_singleton_add_one (hpJ1 rfl) hJ1.indep.finite
          have hrk2 : M₂.rk (insert p (X ∩ M₂.E)) = M₂.rk (X ∩ M₂.E) :=
            (M₂.mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set _) hp₂.mem_ground).mp hcl2
          rw [← hJ1.rk_eq_ncard] at hnc1; rw [← hI2.rk_eq_ncard] at hle
          exact (min_le_right _ _).trans (by omega)
        · have h2ins : M₂.Indep (insert p I₂) :=
            (hI2.indep.insert_indep_iff_of_notMem fun h ↦ hpX (hI2.subset h).1).mpr
              ⟨hp₂.mem_ground, hI2.closure_eq_closure ▸ hcl2⟩
          have hle := hbuild hI1.subset hI2.subset hI1.indep hI2.indep (.inr h2ins)
          rw [← hI1.rk_eq_ncard, ← hI2.rk_eq_ncard] at hle
          exact (min_le_left _ _).trans hle
      · have h1ins : M₁.Indep (insert p I₁) :=
          (hI1.indep.insert_indep_iff_of_notMem fun h ↦ hpX (hI1.subset h).1).mpr
            ⟨hp₁.mem_ground, hI1.closure_eq_closure ▸ hcl1⟩
        have hle := hbuild hI1.subset hI2.subset hI1.indep hI2.indep (.inl h1ins)
        rw [← hI1.rk_eq_ncard, ← hI2.rk_eq_ncard] at hle
        exact (min_le_left _ _).trans hle

/-- Embedding `β ↪ α ⊕ β` sending `p₂` to `Sum.inl p₁` and every other element `y` to `Sum.inr y`.
-/
noncomputable def parallelConnRightEmb (p₁ : α) (p₂ : β) : β ↪ α ⊕ β where
  toFun y := @ite _ (y = p₂) (Classical.propDecidable _) (Sum.inl p₁) (Sum.inr y)
  inj' y₁ y₂ h := by
    classical dsimp only at h; by_cases h1 : y₁ = p₂ <;> by_cases h2 : y₂ = p₂ <;> simp_all
/-- `parallelConnRightEmb p₁ p₂` maps `p₂` to `Sum.inl p₁`. -/
@[simp] lemma parallelConnRightEmb_self (p₁ : α) (p₂ : β) :
    parallelConnRightEmb p₁ p₂ p₂ = Sum.inl p₁ :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (absurd rfl ·)
/-- `parallelConnRightEmb p₁ p₂` maps `y ≠ p₂` to `Sum.inr y`. -/
lemma parallelConnRightEmb_of_ne (p₁ : α) {p₂ y : β} (hy : y ≠ p₂) :
    parallelConnRightEmb p₁ p₂ y = Sum.inr y :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (absurd · hy)
/-- External parallel connection of `M₁ : Matroid α` and `M₂ : Matroid β` across basepoints
`p₁` and `p₂`, realized on `α ⊕ β` by identifying `p₂` with `Sum.inl p₁`. -/
noncomputable def parallelConnSum (M₁ : Matroid α) (M₂ : Matroid β) (p₁ : α) (p₂ : β) :
    Matroid (α ⊕ β) :=
  parallelConn (M₁.mapEmbedding Function.Embedding.inl)
    (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) (Sum.inl p₁)
/-- Unfolded definition of `Matroid.parallelConnSum`. -/
lemma parallelConnSum_def (M₁ : Matroid α) (M₂ : Matroid β) (p₁ : α) (p₂ : β) :
    parallelConnSum M₁ M₂ p₁ p₂ = parallelConn (M₁.mapEmbedding Function.Embedding.inl)
      (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) (Sum.inl p₁) := rfl
/-- The two embedded ground sets of `parallelConnSum` intersect in `{Sum.inl p₁}`. -/
lemma parallelConnSum_inter_ground {N₁ : Matroid α} {N₂ : Matroid β} {p₁ : α} {p₂ : β}
    (hp₁ : p₁ ∈ N₁.E) (hp₂ : p₂ ∈ N₂.E) : (N₁.mapEmbedding Function.Embedding.inl).E ∩
      (N₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E = {Sum.inl p₁} := by
  refine subset_antisymm ?_ (singleton_subset_iff.mpr
    ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, parallelConnRightEmb_self p₁ p₂⟩⟩)
  rintro _ ⟨⟨_, _, rfl⟩, ⟨y, _, hy⟩⟩; by_cases hyp : y = p₂
  · subst hyp; rw [parallelConnRightEmb_self] at hy; exact mem_singleton_iff.mpr hy.symm
  · rw [parallelConnRightEmb_of_ne p₁ hyp] at hy; exact absurd hy.symm Sum.inl_ne_inr

private noncomputable def isoMapEmbedding (N : Matroid α) (f : α ↪ β) :
    N.Iso (N.mapEmbedding f) :=
  let g : N.E ≃ (N.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
      invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective (mem_image_of_mem f x.property).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2 }
  Iso.ofForallIndep g fun I ↦ by
    rw [show ((↑) '' (g '' I) : Set β) = f '' ((↑) '' I) by
      ext y; constructor
      · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, h, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, h, rfl⟩, rfl⟩,
      mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
      and_iff_left (image_subset_range _ _)]
private lemma mapEmbedding_isNonloop {N : Matroid α} (f : α ↪ β) {a : α} (ha : N.IsNonloop a) :
    (N.mapEmbedding f).IsNonloop (f a) := by
  rw [← indep_singleton, mapEmbedding_indep_iff,
    show f ⁻¹' {f a} = {a} by ext x; simp [f.injective.eq_iff], indep_singleton]
  exact ⟨ha, singleton_subset_iff.mpr ⟨a, rfl⟩⟩
private lemma mapEmbedding_not_isColoop {N : Matroid α} (f : α ↪ β) {a : α}
    (ha : ¬ N.IsColoop a) : ¬ (N.mapEmbedding f).IsColoop (f a) := fun hco ↦ ha <| by
  rw [isColoop_iff_forall_mem_isBase] at hco ⊢
  intro _ hB; obtain ⟨_, hxB, hxEq⟩ := hco (hB.mapEmbedding f); exact f.injective hxEq ▸ hxB
private lemma mapEmbedding_rk_image {N : Matroid α} (f : α ↪ β) {S : Set α} (hS : S ⊆ N.E) :
    (N.mapEmbedding f).rk (f '' S) = N.rk S := by
  have himg : (isoMapEmbedding N f).image S = f '' S := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨x.val, hxS, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨⟨f x, mem_image_of_mem f (hS hxS)⟩, ⟨⟨x, hS hxS⟩, hxS, rfl⟩, rfl⟩
  rw [← himg, (isoMapEmbedding N f).rk_image hS]

/-- The two-sum $M_1 \oplus_2 M_2$ across basepoint `p`, defined by deleting `p` from
`parallelConn M₁ M₂ p`. -/
noncomputable def twoSum (M₁ M₂ : Matroid α) (p : α) : Matroid α := (parallelConn M₁ M₂ p) ＼ {p}
/-- Unfolded definition of `Matroid.twoSum`. -/
lemma twoSum_def (M₁ M₂ : Matroid α) (p : α) : twoSum M₁ M₂ p = (parallelConn M₁ M₂ p) ＼ {p} := rfl
/-- The ground set of `twoSum M₁ M₂ p` is `(M₁.E ∪ M₂.E) \ {p}`. -/
@[simp] lemma twoSum_ground (M₁ M₂ : Matroid α) (p : α) :
    (twoSum M₁ M₂ p).E = (M₁.E ∪ M₂.E) \ {p} := by simp [twoSum_def]
/-- Finiteness of `twoSum M₁ M₂ p` when both summands are finite. -/
instance instFiniteTwoSum [M₁.Finite] [M₂.Finite] : (twoSum M₁ M₂ p).Finite :=
  ⟨by rw [twoSum_ground]; exact (M₁.ground_finite.union M₂.ground_finite).sdiff⟩
/-- Ground-set cardinality formula for `twoSum M₁ M₂ p`:
`(twoSum M₁ M₂ p).E.ncard + 2 = M₁.E.ncard + M₂.E.ncard`. -/
theorem twoSum_ncard_ground [M₁.Finite] [M₂.Finite] (hinter : M₁.E ∩ M₂.E = {p}) :
    (twoSum M₁ M₂ p).E.ncard + 2 = M₁.E.ncard + M₂.E.ncard := by
  have h1 := ncard_sdiff_singleton_add_one (Or.inl (hinter.symm.subset rfl).1 : p ∈ M₁.E ∪ M₂.E)
    (M₁.ground_finite.union M₂.ground_finite)
  have h2 := ncard_union_add_ncard_inter M₁.E M₂.E M₁.ground_finite M₂.ground_finite
  rw [hinter, ncard_singleton] at h2; rw [twoSum_ground]; omega
private lemma twoSum_rank_of_not_coloop_left [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (hnc : ¬ M₁.IsColoop p) : (twoSum M₁ M₂ p).rank + 1 = M₁.rank + M₂.rank := by
  have : RankFinite (parallelConn M₁ M₂ p) := parallelConn_rankFinite hinter (.inl hp₁)
  have : RankFinite (twoSum M₁ M₂ p) := by rw [twoSum_def]; infer_instance
  have hle : (twoSum M₁ M₂ p).rank ≤ (parallelConn M₁ M₂ p).rank := by
    rw [← rk_ground, twoSum_def, delete_ground, delete_rk_eq]
    exact (parallelConn M₁ M₂ p).rk_le_rank _
  rw [isColoop_iff_forall_mem_isBase] at hnc; push Not at hnc
  obtain ⟨B₁, hB₁, hpB₁⟩ := hnc; obtain ⟨B₂, hB₂, hpB₂'⟩ := exists_isBase_mem hp₂
  have hi1 := union_inter_left_of_inter_eq hinter hB₁.subset_ground
    (sdiff_subset.trans hB₂.subset_ground) (absurd (mem_singleton p) ·.2)
  have hi2 := union_comm B₁ (B₂ \ {p}) ▸ union_inter_left_of_inter_eq (inter_comm _ _ ▸ hinter)
    (sdiff_subset.trans hB₂.subset_ground) hB₁.subset_ground (absurd · hpB₁)
  have hind : (twoSum M₁ M₂ p).Indep (B₁ ∪ (B₂ \ {p})) := by
    rw [twoSum_def, delete_indep_iff, parallelConn_indep_iff hinter (.inl hp₁),
      disjoint_singleton_right]
    exact ⟨⟨union_subset_union hB₁.subset_ground (sdiff_subset.trans hB₂.subset_ground),
        hi1.symm ▸ hB₁.indep, hi2.symm ▸ hB₂.indep.subset sdiff_subset, .inr (by
          rw [hi2, insert_sdiff_singleton, insert_eq_of_mem hpB₂']; exact hB₂.indep)⟩,
      (·.elim hpB₁ (·.2 rfl))⟩
  have hdj : Disjoint B₁ (B₂ \ {p}) := disjoint_left.mpr fun _ h1 ⟨h2, n⟩ ↦
    n (eq_of_inter_singleton hinter (hB₁.subset_ground h1) (hB₂.subset_ground h2))
  have hc := ncard_union_eq hdj hB₁.finite (hB₂.indep.subset sdiff_subset).finite
  have hc2 := ncard_sdiff_singleton_add_one hpB₂' hB₂.finite
  have := hind.rk_eq_ncard ▸ (twoSum M₁ M₂ p).rk_le_rank _
  have := parallelConn_rank_add_one hinter hp₁ hp₂
  rw [hB₁.ncard_eq_rank] at hc; rw [hB₂.ncard_eq_rank] at hc2; omega

/-- Subset rank formula for `twoSum M₁ M₂ p` on any subset `X` avoiding `p`. -/
theorem twoSum_rk [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    {X : Set α} (hpX : p ∉ X) :
    (twoSum M₁ M₂ p).rk X =
      min (M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E))
        (M₁.rk (insert p (X ∩ M₁.E)) + M₂.rk (insert p (X ∩ M₂.E)) - 1) := by
  rw [twoSum_def, delete_rk_eq, sdiff_singleton_eq_self hpX, parallelConn_rk hinter hp₁ hp₂]

/-- Rank formula for `twoSum M₁ M₂ p` when `p` is not a coloop of both summands:
`(twoSum M₁ M₂ p).rank + 1 = M₁.rank + M₂.rank`. -/
theorem twoSum_rank [RankFinite M₁] [RankFinite M₂] (hinter : M₁.E ∩ M₂.E = {p})
    (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p) (hnc : ¬ M₁.IsColoop p ∨ ¬ M₂.IsColoop p) :
    (twoSum M₁ M₂ p).rank + 1 = M₁.rank + M₂.rank :=
  hnc.elim (twoSum_rank_of_not_coloop_left hinter hp₁ hp₂) fun h2 ↦ by
    rw [twoSum_def, parallelConn_comm hinter (.inl hp₁), ← twoSum_def, add_comm M₁.rank M₂.rank]
    exact twoSum_rank_of_not_coloop_left (inter_comm _ _ ▸ hinter) hp₂ hp₁ h2
/-- Disjoint-sum two-sum `twoSumSum M₁ M₂ p₁ p₂` on `α ⊕ β`, obtained by deleting `Sum.inl p₁`
from `parallelConnSum M₁ M₂ p₁ p₂`. -/
noncomputable def twoSumSum (M₁ : Matroid α) (M₂ : Matroid β) (p₁ : α) (p₂ : β) :
    Matroid (α ⊕ β) := (parallelConnSum M₁ M₂ p₁ p₂) ＼ {Sum.inl p₁}
/-- Unfolded definition of `Matroid.twoSumSum`. -/
lemma twoSumSum_def (M₁ : Matroid α) (M₂ : Matroid β) (p₁ : α) (p₂ : β) :
    twoSumSum M₁ M₂ p₁ p₂ = (parallelConnSum M₁ M₂ p₁ p₂) ＼ {Sum.inl p₁} := rfl
/-- Finiteness of `twoSumSum M₁ M₂ p₁ p₂` when both summands are finite. -/
instance instFiniteTwoSumSum {N₁ : Matroid α} {N₂ : Matroid β} [N₁.Finite] [N₂.Finite]
    {p₁ : α} {p₂ : β} : (twoSumSum N₁ N₂ p₁ p₂).Finite := by
  rw [twoSumSum_def, parallelConnSum_def]; exact instFiniteTwoSum
/-- Ground-set cardinality formula for `twoSumSum`:
`(twoSumSum M₁ M₂ p₁ p₂).E.ncard + 2 = M₁.E.ncard + M₂.E.ncard`. -/
theorem twoSumSum_ncard_ground {N₁ : Matroid α} {N₂ : Matroid β} [N₁.Finite] [N₂.Finite]
    {p₁ : α} {p₂ : β} (hp₁ : p₁ ∈ N₁.E) (hp₂ : p₂ ∈ N₂.E) :
    (twoSumSum N₁ N₂ p₁ p₂).E.ncard + 2 = N₁.E.ncard + N₂.E.ncard := by
  rw [twoSumSum_def, parallelConnSum_def, ← twoSum_def]
  have h := twoSum_ncard_ground (parallelConnSum_inter_ground hp₁ hp₂)
  have h1 := (isoMapEmbedding N₁ (Function.Embedding.inl (β := β))).ncard_image Subset.rfl
  have h2 := (isoMapEmbedding N₂ (parallelConnRightEmb p₁ p₂)).ncard_image Subset.rfl
  rw [Iso.image_ground] at h1 h2; rwa [h1, h2] at h
/-- Subset rank formula for `twoSumSum N₁ N₂ p₁ p₂` on `Sum.inl '' X₁ ∪ Sum.inr '' X₂` for subsets
`X₁`, `X₂` avoiding `p₁`, `p₂`. -/
theorem twoSumSum_rk {N₁ : Matroid α} {N₂ : Matroid β} [RankFinite N₁] [RankFinite N₂]
    {p₁ : α} {p₂ : β} (hp₁ : N₁.IsNonloop p₁) (hp₂ : N₂.IsNonloop p₂)
    {X₁ : Set α} {X₂ : Set β} (hp₁X : p₁ ∉ X₁) (hp₂X : p₂ ∉ X₂) :
    (twoSumSum N₁ N₂ p₁ p₂).rk (Sum.inl '' X₁ ∪ Sum.inr '' X₂) =
      min (N₁.rk X₁ + N₂.rk X₂) (N₁.rk (insert p₁ X₁) + N₂.rk (insert p₂ X₂) - 1) := by
  rw [twoSumSum_def, parallelConnSum_def, ← twoSum_def]
  have hnotp : Sum.inl p₁ ∉ Sum.inl '' X₁ ∪ Sum.inr '' X₂ := by
    rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
    exacts [hp₁X (Sum.inl.inj h ▸ ha), Sum.inr_ne_inl h]
  rw [twoSum_rk (parallelConnSum_inter_ground hp₁.mem_ground hp₂.mem_ground)
    (mapEmbedding_isNonloop (Function.Embedding.inl (β := β)) hp₁)
    (parallelConnRightEmb_self p₁ p₂ ▸ mapEmbedding_isNonloop (parallelConnRightEmb p₁ p₂) hp₂)
    hnotp]
  have h1 : (Sum.inl '' X₁ ∪ Sum.inr '' X₂) ∩ (N₁.mapEmbedding Function.Embedding.inl).E =
      Function.Embedding.inl '' (X₁ ∩ N₁.E) := by
    ext z; constructor
    · rintro ⟨(⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩), ⟨a', ha', hEq⟩⟩
      · exact ⟨a', ⟨Sum.inl.inj hEq ▸ ha, ha'⟩, hEq⟩
      · exact absurd hEq Sum.inl_ne_inr
    · rintro ⟨a, ⟨haX, haE⟩, rfl⟩; exact ⟨Or.inl ⟨a, haX, rfl⟩, ⟨a, haE, rfl⟩⟩
  have h2 : (Sum.inl '' X₁ ∪ Sum.inr '' X₂) ∩
      (N₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E =
      parallelConnRightEmb p₁ p₂ '' (X₂ ∩ N₂.E) := by
    ext z; constructor
    · rintro ⟨hz, ⟨b, hbE, rfl⟩⟩
      by_cases hbp : b = p₂
      · subst hbp; rw [parallelConnRightEmb_self] at hz; exact (hnotp hz).elim
      · rw [parallelConnRightEmb_of_ne p₁ hbp] at hz
        rcases hz with ⟨a, _, h⟩ | ⟨b', hb', h⟩
        · exact absurd h Sum.inl_ne_inr
        · exact ⟨b, ⟨Sum.inr.inj h ▸ hb', hbE⟩, rfl⟩
    · rintro ⟨b, ⟨hbX, hbE⟩, rfl⟩
      have hbp : b ≠ p₂ := fun h ↦ hp₂X (h ▸ hbX)
      exact ⟨Or.inr ⟨b, hbX, (parallelConnRightEmb_of_ne p₁ hbp).symm⟩, ⟨b, hbE, rfl⟩⟩
  have h1p : insert (Sum.inl p₁) (Function.Embedding.inl (β := β) '' (X₁ ∩ N₁.E)) =
      Function.Embedding.inl (β := β) '' (insert p₁ (X₁ ∩ N₁.E)) := (image_insert_eq ..).symm
  have h2p : insert (Sum.inl p₁) (parallelConnRightEmb p₁ p₂ '' (X₂ ∩ N₂.E)) =
      parallelConnRightEmb p₁ p₂ '' (insert p₂ (X₂ ∩ N₂.E)) := by
    rw [image_insert_eq, parallelConnRightEmb_self]
  rw [h1, h2, h1p, h2p, mapEmbedding_rk_image _ inter_subset_right,
    mapEmbedding_rk_image _ inter_subset_right,
    mapEmbedding_rk_image _ (insert_subset hp₁.mem_ground inter_subset_right),
    mapEmbedding_rk_image _ (insert_subset hp₂.mem_ground inter_subset_right),
    ← insert_inter_of_mem hp₁.mem_ground, ← insert_inter_of_mem hp₂.mem_ground,
    rk_inter_ground, rk_inter_ground, rk_inter_ground, rk_inter_ground]
/-- Rank formula for `twoSumSum`: `(twoSumSum M₁ M₂ p₁ p₂).rank + 1 = M₁.rank + M₂.rank`. -/
theorem twoSumSum_rank {N₁ : Matroid α} {N₂ : Matroid β} [RankFinite N₁] [RankFinite N₂]
    {p₁ : α} {p₂ : β} (hp₁ : N₁.IsNonloop p₁) (hp₂ : N₂.IsNonloop p₂)
    (hnc : ¬ N₁.IsColoop p₁ ∨ ¬ N₂.IsColoop p₂) :
    (twoSumSum N₁ N₂ p₁ p₂).rank + 1 = N₁.rank + N₂.rank := by
  rw [twoSumSum_def, parallelConnSum_def, ← twoSum_def]
  have h := twoSum_rank (parallelConnSum_inter_ground hp₁.mem_ground hp₂.mem_ground)
    (mapEmbedding_isNonloop (Function.Embedding.inl (β := β)) hp₁)
    (parallelConnRightEmb_self p₁ p₂ ▸ mapEmbedding_isNonloop (parallelConnRightEmb p₁ p₂) hp₂)
    (hnc.imp (mapEmbedding_not_isColoop (Function.Embedding.inl (β := β)))
      (parallelConnRightEmb_self p₁ p₂ ▸ mapEmbedding_not_isColoop (parallelConnRightEmb p₁ p₂) ·))
  rwa [← (isoMapEmbedding N₁ (Function.Embedding.inl (β := β))).rank_eq,
    ← (isoMapEmbedding N₂ (parallelConnRightEmb p₁ p₂)).rank_eq] at h

/-- **Left Summand Minor of Two-Sum**: if `M₁.E ∩ M₂.E = {p}` and `p` is neither a loop nor a
coloop in `M₂` (and a nonloop in `M₁`), then `twoSum M₁ M₂ p` contains an isomorphic `M₁`-minor. -/
theorem twoSum_hasIsoMinor_left [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (hnc₂ : ¬ M₂.IsColoop p) : (twoSum M₁ M₂ p).HasIsoMinor M₁ := by
  classical
  obtain ⟨C₂, hC₂, hpC₂⟩ := exists_mem_isCircuit_of_not_isColoop hp₂.mem_ground hnc₂
  obtain ⟨q, hqC₂, hqp⟩ : (C₂ \ {p}).Nonempty := by_contra fun hemp ↦ hp₂.not_isLoop <|
    singleton_isCircuit.mp (Subset.antisymm (fun z hz ↦ by_contra fun hzp ↦ hemp ⟨z, hz, hzp⟩)
      (singleton_subset_iff.mpr hpC₂) ▸ hC₂)
  have hqp' : q ≠ p := mem_singleton_iff.not.mp hqp
  let K := C₂ \ {p, q}; let D := (M₂.E \ {p}) \ (C₂ \ {p}); let N := (twoSum M₁ M₂ p) ／ K ＼ D
  have hK_sub : K ⊆ M₂.E := sdiff_subset.trans hC₂.subset_ground
  have hK_notM₁ : Disjoint K M₁.E := disjoint_left.mpr fun _ hxK hx₁ ↦
    hxK.2 (Or.inl (eq_of_inter_singleton hinter hx₁ (hK_sub hxK)))
  have hq_notM₁ : q ∉ M₁.E := fun hq₁ ↦
    hqp' (eq_of_inter_singleton hinter hq₁ (hC₂.subset_ground hqC₂))
  have hK_ind : M₂.Indep K :=
    (hC₂.sdiff_singleton_indep hpC₂).subset fun _ hx ↦ ⟨hx.1, (hx.2 <| Or.inl ·)⟩
  have hKp_ind : M₂.Indep (insert p K) := (hC₂.sdiff_singleton_indep hqC₂).subset <|
    insert_subset ⟨hpC₂, (hqp' ·.symm)⟩ fun _ hx ↦ ⟨hx.1, (hx.2 <| Or.inr ·)⟩
  have hKq_ind : M₂.Indep (insert q K) := (hC₂.sdiff_singleton_indep hpC₂).subset <|
    insert_subset ⟨hqC₂, hqp⟩ fun _ hx ↦ ⟨hx.1, (hx.2 <| Or.inl ·)⟩
  have hKpq : insert p (insert q K) = C₂ := by
    ext x; simp only [K, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (· ▸ hpC₂) (·.elim (· ▸ hqC₂) (·.1)), fun hx ↦ (eq_or_ne x p).elim Or.inl
      fun hxp ↦ (eq_or_ne x q).elim (Or.inr ∘ Or.inl) fun hxq ↦
        Or.inr (Or.inr ⟨hx, (·.elim hxp hxq)⟩)⟩
  have hK_T : (twoSum M₁ M₂ p).Indep K := by
    rw [twoSum_def, delete_indep_iff, parallelConn_indep_iff hinter (.inl hp₁),
      disjoint_singleton_right]
    exact ⟨⟨hK_sub.trans subset_union_right, by rw [hK_notM₁.inter_eq]; exact M₁.empty_indep,
        by rwa [inter_eq_self_of_subset_left hK_sub],
        .inl (by rw [hK_notM₁.inter_eq, insert_empty_eq, indep_singleton]; exact hp₁)⟩,
      (·.2 <| .inl rfl)⟩
  have hNE : N.E = insert q (M₁.E \ {p}) := by
    simp only [N, delete_ground, contract_ground, twoSum_ground, K, D]
    ext x; simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨⟨hx, hxp⟩, hxK⟩, hxD⟩ ↦ hx.elim (fun hx₁ ↦ Or.inr ⟨hx₁, hxp⟩) fun hx₂ ↦
        (em (x ∈ C₂)).elim (fun hxC₂ ↦ (eq_or_ne x q).elim Or.inl fun hxq ↦
          (hxK ⟨hxC₂, (·.elim hxp hxq)⟩).elim) (fun hxC₂ ↦ (hxD ⟨⟨hx₂, hxp⟩, (hxC₂ ·.1)⟩).elim), ?_⟩
    rintro (rfl | ⟨hx₁, hxp⟩)
    · exact ⟨⟨⟨Or.inr (hC₂.subset_ground hqC₂), hqp'⟩, (·.2 <| .inr rfl)⟩, (·.2 ⟨hqC₂, hqp'⟩)⟩
    · have hx₂ : x ∉ M₂.E := fun hx₂ ↦ hxp (eq_of_inter_singleton hinter hx₁ hx₂)
      exact ⟨⟨⟨Or.inl hx₁, hxp⟩, fun h ↦ hx₂ (hC₂.subset_ground h.1)⟩, (hx₂ ·.1.1)⟩
  let f : N.E ≃ M₁.E :=
    { toFun := fun x ↦ if hxq : x.val = q then ⟨p, hp₁.mem_ground⟩ else
        ⟨x.val, ((hNE ▸ x.property : x.val ∈ insert q (M₁.E \ {p})).resolve_left hxq).1⟩
      invFun := fun y ↦ if hyp : y.val = p then ⟨q, hNE.symm ▸ mem_insert q _⟩ else
        ⟨y.val, hNE.symm ▸ mem_insert_of_mem q ⟨y.property, hyp⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; by_cases hxq : x.val = q
        · simp [hxq]
        · have hxp : x.val ≠ p := mem_singleton_iff.not.mp
            ((hNE ▸ x.property : x.val ∈ insert q (M₁.E \ {p})).resolve_left hxq).2
          simp [hxq, hxp]
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only; by_cases hyp : y.val = p
        · simp [hyp]
        · have hyq : y.val ≠ q := fun h ↦ hq_notM₁ (h ▸ y.property); simp [hyp, hyq] }
  refine ⟨N, contract_delete_isMinor _ _ _, ⟨Iso.ofForallIndep f fun S ↦ ?_⟩⟩
  set I : Set α := (↑) '' S; set J : Set α := (↑) '' (f '' S)
  have hIE : I ⊆ insert q (M₁.E \ {p}) := fun _ ⟨x, _, h⟩ ↦ h ▸ (hNE ▸ x.property)
  have hIK : Disjoint K I := disjoint_left.mpr fun _ hxK hxI ↦
    (hIE hxI).elim (fun h ↦ hxK.2 (.inr h)) fun ⟨hx₁, _⟩ ↦ disjoint_left.mp hK_notM₁ hxK hx₁
  have hID : Disjoint I D := disjoint_left.mpr fun _ hxI hxD ↦
    (hIE hxI).elim (fun h ↦ (h ▸ hxD).2 ⟨hqC₂, hqp⟩) fun ⟨hx₁, hxp⟩ ↦
      hxp (eq_of_inter_singleton hinter hx₁ hxD.1.1)
  have hJ_notq : q ∉ I → J = I := fun hqI ↦ by
    ext x; constructor
    · rintro ⟨_, ⟨a, haS, rfl⟩, rfl⟩
      exact ⟨a, haS, by simp [f, show a.val ≠ q from fun h ↦ hqI ⟨a, haS, h⟩]⟩
    · rintro ⟨a, haS, rfl⟩
      exact ⟨f a, ⟨a, haS, rfl⟩, by simp [f, show a.val ≠ q from fun h ↦ hqI ⟨a, haS, h⟩]⟩
  have hJ_q : q ∈ I → J = insert p (I \ {q}) := fun hqI ↦ by
    ext x; constructor
    · rintro ⟨_, ⟨a, haS, rfl⟩, rfl⟩
      by_cases haq : a.val = q
      · exact Or.inl (by simp [f, haq])
      · exact Or.inr ⟨⟨a, haS, by simp [f, haq]⟩, fun h ↦ by simp [f, haq] at h⟩
    · rintro (rfl | ⟨⟨a, haS, rfl⟩, haq⟩)
      · rcases hqI with ⟨a, haS, haq⟩; exact ⟨f a, ⟨a, haS, rfl⟩, by simp [f, haq]⟩
      · exact ⟨f a, ⟨a, haS, rfl⟩, by simp [f, mem_singleton_iff.not.mp haq]⟩
  have hIK_M₁ : (I ∪ K) ∩ M₁.E = I \ {q} := by
    rw [union_inter_distrib_right, hK_notM₁.inter_eq, union_empty]
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hxI, hx₁⟩ ↦ ⟨hxI, fun h ↦ hq_notM₁ (h ▸ hx₁)⟩,
      fun ⟨hxI, hxq⟩ ↦ ⟨hxI, ((hIE hxI).resolve_left hxq).1⟩⟩
  have hIK_M₂ : (I ∪ K) ∩ M₂.E = if q ∈ I then insert q K else K := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hK_sub]
    have hI2 : I ∩ M₂.E = if q ∈ I then {q} else ∅ := by
      split_ifs with hqI
      · ext x; simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨hxI, hx₂⟩ ↦ (hIE hxI).resolve_right fun ⟨hx₁, hxp⟩ ↦
            hxp (eq_of_inter_singleton hinter hx₁ hx₂),
          fun h ↦ h ▸ ⟨hqI, hC₂.subset_ground hqC₂⟩⟩
      · ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hxI hx₂ ↦ (hIE hxI).elim (fun h ↦ hqI (h ▸ hxI)) fun ⟨hx₁, hxp⟩ ↦
          hxp (eq_of_inter_singleton hinter hx₁ hx₂)
    rw [hI2]; split_ifs <;> simp
  have hIK_notp : p ∉ I ∪ K := fun hp ↦
    hp.elim (fun hpI ↦ (hIE hpI).elim hqp'.symm (·.2 rfl)) (·.2 <| .inl rfl)
  rw [show N.Indep I ↔ (twoSum M₁ M₂ p).Indep (I ∪ K) by
      rw [delete_indep_iff, and_iff_left hID, hK_T.contract_indep_iff, and_iff_right hIK.symm],
    twoSum_def, delete_indep_iff, disjoint_singleton_right, and_iff_left hIK_notp,
    parallelConn_indep_iff hinter (.inl hp₁), parallelConnIndep_def, hIK_M₁, hIK_M₂,
    and_iff_right (union_subset (hIE.trans (insert_subset (Or.inr (hC₂.subset_ground hqC₂))
      (sdiff_subset.trans subset_union_left))) (hK_sub.trans subset_union_right))]
  by_cases hqI : q ∈ I
  · simp only [hqI, ↓reduceIte]; rw [hJ_q hqI, hKpq]
    exact ⟨fun ⟨_, _, h3⟩ ↦ h3.resolve_right hC₂.not_indep,
      fun hJ ↦ ⟨hJ.subset (subset_insert p _), hKq_ind, Or.inl hJ⟩⟩
  · simp only [hqI, ↓reduceIte]
    rw [hJ_notq hqI, sdiff_eq_left.mpr (disjoint_singleton_right.mpr hqI)]
    exact ⟨fun ⟨h1, _, _⟩ ↦ h1, fun hI ↦ ⟨hI, hK_ind, Or.inr hKp_ind⟩⟩

/-- **Right Summand Minor of Two-Sum**: symmetric to `twoSum_hasIsoMinor_left`. -/
theorem twoSum_hasIsoMinor_right [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (hnc₁ : ¬ M₁.IsColoop p) : (twoSum M₁ M₂ p).HasIsoMinor M₂ := by
  rw [twoSum_def, parallelConn_comm hinter (.inl hp₁), ← twoSum_def]
  exact twoSum_hasIsoMinor_left (inter_comm _ _ ▸ hinter) hp₂ hp₁ hnc₁
/-- **Left Summand Minor of Disjoint-Sum Two-Sum**: `twoSumSum M₁ M₂ p₁ p₂` has an `M₁`-minor. -/
theorem twoSumSum_hasIsoMinor_left {N₁ : Matroid α} {N₂ : Matroid β} [RankFinite N₁] [RankFinite N₂]
    {p₁ : α} {p₂ : β} (hp₁ : N₁.IsNonloop p₁) (hp₂ : N₂.IsNonloop p₂)
    (hnc₂ : ¬ N₂.IsColoop p₂) : (twoSumSum N₁ N₂ p₁ p₂).HasIsoMinor N₁ := by
  rw [twoSumSum_def, parallelConnSum_def, ← twoSum_def]
  exact (twoSum_hasIsoMinor_left (parallelConnSum_inter_ground hp₁.mem_ground hp₂.mem_ground)
    (mapEmbedding_isNonloop (Function.Embedding.inl (β := β)) hp₁)
    (parallelConnRightEmb_self p₁ p₂ ▸ mapEmbedding_isNonloop (parallelConnRightEmb p₁ p₂) hp₂)
    (parallelConnRightEmb_self p₁ p₂ ▸ mapEmbedding_not_isColoop (parallelConnRightEmb p₁ p₂) hnc₂))
    |>.trans (IsIso.hasIsoMinor ⟨(isoMapEmbedding N₁ (Function.Embedding.inl (β := β))).symm⟩)
/-- **Right Summand Minor of Disjoint-Sum Two-Sum**: `twoSumSum M₁ M₂ p₁ p₂` has an `M₂`-minor. -/
theorem twoSumSum_hasIsoMinor_right {N₁ : Matroid α} {N₂ : Matroid β} [RankFinite N₁]
    [RankFinite N₂] {p₁ : α} {p₂ : β} (hp₁ : N₁.IsNonloop p₁) (hp₂ : N₂.IsNonloop p₂)
    (hnc₁ : ¬ N₁.IsColoop p₁) : (twoSumSum N₁ N₂ p₁ p₂).HasIsoMinor N₂ := by
  rw [twoSumSum_def, parallelConnSum_def, ← twoSum_def]
  exact (twoSum_hasIsoMinor_right (parallelConnSum_inter_ground hp₁.mem_ground hp₂.mem_ground)
    (mapEmbedding_isNonloop (Function.Embedding.inl (β := β)) hp₁)
    (parallelConnRightEmb_self p₁ p₂ ▸ mapEmbedding_isNonloop (parallelConnRightEmb p₁ p₂) hp₂)
    (mapEmbedding_not_isColoop (Function.Embedding.inl (β := β)) hnc₁)).trans
    (IsIso.hasIsoMinor ⟨(isoMapEmbedding N₂ (parallelConnRightEmb p₁ p₂)).symm⟩)
/-- **Mixed Obstruction for Two-Sums**: if `M₁` is non-binary and `M₂` is non-ternary (with
nonloop, non-coloop basepoints `p₁`, `p₂`), then `twoSumSum M₁ M₂ p₁ p₂` is neither binary nor
ternary. -/
theorem not_isBinaryOrTernary_twoSumSum {N₁ : Matroid α} {N₂ : Matroid β} [RankFinite N₁]
    [RankFinite N₂] {p₁ : α} {p₂ : β} (hp₁ : N₁.IsNonloop p₁) (hp₂ : N₂.IsNonloop p₂)
    (hnc₁ : ¬ N₁.IsColoop p₁) (hnc₂ : ¬ N₂.IsColoop p₂)
    (hn₁ : ¬ N₁.IsBinary) (hn₂ : ¬ N₂.IsTernary) :
    ¬ (twoSumSum N₁ N₂ p₁ p₂).IsBinaryOrTernary :=
  not_isBinaryOrTernary_of_hasIsoMinor (twoSumSum_hasIsoMinor_left hp₁ hp₂ hnc₂) hn₁
    (twoSumSum_hasIsoMinor_right hp₁ hp₂ hnc₁) hn₂

end ParallelConnAndTwoSum

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

variable (α : Type*) [Nontrivial α]

/-- Non-vacuity and non-tautology witnesses for `Matroid.IsTernary`. -/
theorem exists_nonempty_isTernary_and_not_isTernary :
    (∃ M : Matroid α, M.Nonempty ∧ M.IsTernary) ∧
      ∃ N : Matroid (Fin 7), N.Nonempty ∧ ¬ N.IsTernary := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  exact ⟨⟨freeOn {a, b}, ⟨⟨a, mem_insert a _⟩⟩, isTernary_freeOn {a, b}⟩,
    ⟨fanoMatroid, ⟨⟨0, mem_univ 0⟩⟩, not_isTernary_fanoMatroid⟩⟩
/-- Positive and negative witnesses for `Matroid.IsBinaryOrTernary`: `freeOn {a, b}` on any
nontrivial carrier `α` is binary-or-ternary, whereas `twoSumSum (unif 2 4) fanoMatroid 0 0` is
neither binary nor ternary. -/
theorem exists_isBinaryOrTernary_and_not_isBinaryOrTernary :
    (∃ M : Matroid α, M.Nonempty ∧ M.IsBinaryOrTernary) ∧
      ∃ N : Matroid (Fin 4 ⊕ Fin 7), N.Nonempty ∧ ¬ N.IsBinaryOrTernary := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  have hp₁ : (unif 2 4).IsNonloop (0 : Fin 4) := by
    rw [← indep_singleton, unif_indep_iff, encard_singleton]; decide
  have hnc₁ : ¬ (unif 2 4).IsColoop (0 : Fin 4) := by
    rw [isColoop_iff_forall_mem_isBase]; push Not
    exact ⟨{1, 2}, (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num),
      by decide⟩
  have : fanoMatroid.Connected := fanoMatroid_connected
  have hne7 : fanoMatroid.E ≠ {0} := fun hEq ↦
    absurd (hEq ▸ mem_univ (1 : Fin 7) : (1 : Fin 7) ∈ ({0} : Set (Fin 7))) (by decide)
  refine ⟨⟨freeOn {a, b}, ⟨⟨a, mem_insert a _⟩⟩, (isBinary_freeOn {a, b}).isBinaryOrTernary⟩,
    ⟨twoSumSum (unif 2 4) fanoMatroid 0 0, ⟨⟨Sum.inl 1, ?_⟩⟩,
      not_isBinaryOrTernary_twoSumSum hp₁
        ((not_isLoop_iff (mem_univ 0)).mp (hne7 <| ·.eq_singleton_of_connected)) hnc₁
        (hne7 <| ·.eq_singleton_of_connected) not_isBinary_unif_two_four not_isTernary_fanoMatroid⟩⟩
  rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground]
  exact ⟨Or.inl ⟨1, mem_univ 1, rfl⟩, by decide⟩
/-- Non-vacuity and non-tautology witnesses for `Matroid.IsCircuitHyperplane` on any nontrivial
carrier `α`. -/
theorem exists_isCircuitHyperplane_and_not_isCircuitHyperplane :
    (∃ (M : Matroid α) (H : Set α), M.Nonempty ∧ M.IsCircuitHyperplane H) ∧
      ∃ (M : Matroid α) (H : Set α), M.Nonempty ∧ H ⊂ M.E ∧ ¬ M.IsCircuitHyperplane H := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨⟨freeOn {b} ↾ {a, b}, {a}, ⟨⟨a, mem_insert a _⟩⟩, ?_⟩,
    ⟨freeOn {a, b}, {a}, ⟨⟨a, mem_insert a _⟩⟩,
      ssubset_of_subset_of_ne (singleton_subset_iff.mpr (mem_insert a _)) fun hEq ↦
        hab (mem_singleton_iff.mp (hEq ▸ mem_insert_of_mem a rfl)).symm,
      fun hH ↦ hH.1.not_indep (freeOn_indep (singleton_subset_iff.mpr (mem_insert a _)))⟩⟩
  have hloop : (freeOn {b} ↾ {a, b}).IsLoop a :=
    restrict_isLoop_iff.mpr ⟨mem_insert a _, Or.inr fun h ↦ hab (mem_singleton_iff.mp h)⟩
  have hcoloop : (freeOn {b} ↾ {a, b}).IsColoop b :=
    isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by_contra fun hbB ↦ by
      have hBempty : B = ∅ := eq_empty_of_forall_notMem fun _ hx ↦
        hloop.not_indep_of_mem (mem_singleton a) (hB.indep.subset (singleton_subset_iff.mpr
          (((hB.subset_ground hx).resolve_right fun hxb ↦ hbB (hxb ▸ hx)) ▸ hx)))
      exact notMem_empty b (hBempty ▸ (hB.eq_of_subset_indep (restrict_indep_iff.mpr
        ⟨freeOn_indep Subset.rfl, singleton_subset_iff.mpr (mem_insert_of_mem a rfl)⟩)
        (hBempty ▸ empty_subset _)) ▸ mem_singleton b)
  refine ⟨hloop.isCircuit, ?_⟩
  rw [isHyperplane_iff_compl_isCocircuit, restrict_ground_eq, show ({a, b} : Set α) \ {a} = {b} by
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h, hna⟩ ↦ h.resolve_left hna, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩]
  exact ⟨hcoloop.isCocircuit, singleton_subset_iff.mpr (mem_insert a _)⟩
/-- Non-vacuity witness for `Matroid.twoSum` on any nontrivial carrier `α`: gluing two rank-1
circuits `unifOn` on distinct pairs yields a nonempty matroid of rank `1`. -/
theorem exists_twoSum_witness :
    ∃ (M₁ M₂ : Matroid (α ⊕ α)) (p : α ⊕ α),
      M₁.E ∩ M₂.E = {p} ∧ M₁.IsNonloop p ∧ M₂.IsNonloop p ∧
        (twoSum M₁ M₂ p).Nonempty ∧ (twoSum M₁ M₂ p).rank = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let p : α ⊕ α := Sum.inl a; let q₁ : α ⊕ α := Sum.inl b; let q₂ : α ⊕ α := Sum.inr b
  have hpq₁ : p ≠ q₁ := fun h ↦ hab (Sum.inl_injective h)
  let M₁ := unifOn ({p, q₁} : Set (α ⊕ α)) 1; let M₂ := unifOn ({p, q₂} : Set (α ⊕ α)) 1
  have hinter : M₁.E ∩ M₂.E = {p} := by
    ext x; simp only [M₁, M₂, unifOn_ground, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hq ↦ h2.elim id fun hq' ↦
        (Sum.inl_ne_inr (hq.symm.trans hq')).elim, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
  have hp₁ : M₁.IsNonloop p := by
    rw [← indep_singleton, unifOn_indep_iff, encard_singleton]
    exact ⟨singleton_subset_iff.mpr (mem_insert p _), le_rfl⟩
  have hp₂ : M₂.IsNonloop p := by
    rw [← indep_singleton, unifOn_indep_iff, encard_singleton]
    exact ⟨singleton_subset_iff.mpr (mem_insert p _), le_rfl⟩
  have hnc₁ : ¬ M₁.IsColoop p := by
    rw [isColoop_iff_forall_mem_isBase]; push Not
    exact ⟨{q₁}, (unifOn_isBase_iff_of_le (by rw [encard_pair hpq₁]; decide)).mpr
      ⟨singleton_subset_iff.mpr (mem_insert_of_mem p rfl), by simp⟩, fun h ↦ hpq₁ h⟩
  have hrk := twoSum_rank hinter hp₁ hp₂ (Or.inl hnc₁)
  have hr₁ : M₁.rank = 1 := by rw [rank_def, unifOn_eRank_eq, encard_pair hpq₁]; decide
  have hr₂ : M₂.rank = 1 := by rw [rank_def, unifOn_eRank_eq, encard_pair Sum.inl_ne_inr]; decide
  exact ⟨M₁, M₂, p, hinter, hp₁, hp₂,
    ⟨⟨q₁, by rw [twoSum_ground]; exact ⟨Or.inl (mem_insert_of_mem p rfl), hpq₁.symm⟩⟩⟩, by omega⟩

end Witnesses

end Matroid
