module

public import PaperLib.Algebra.MVAlgebra.Polyhedra.WeylMinkowski
public import PaperLib.Algebra.MVAlgebra.Filter
public import PaperLib.Algebra.MVAlgebra.Representation
public import PaperLib.Logic.ManyValued.Lukasiewicz

import PaperLib.Algebra.MVAlgebra.PolyhedralBound

/-!
# Onesets, Polyhedral Quotients, MV-Algebra Duality, and Cabrer–Mundici Projectivity

Develops onesets (`oneset`), the formula–polyhedron correspondence, polyhedral filters and ideals
(`polyFilter`, `polyIdeal`), restricted McNaughton algebras (`McNaughtonOn`), the duality between
rational polyhedra `P ⊆ [0, 1]^n` and finitely presented quotients
`FreeMVAlgebra (Fin n) / polyFilter P`, and **Cabrer–Mundici Theorem 1.2** characterizing finitely
generated projective MV-algebras via `ℤ`-retracts.

## Main declarations

- `MVAlgebra.FreeMVAlgebra.oneset`, `McNaughton.McNaughtonFun.oneset`, `MVTerm.oneset`,
  `McNaughton.exists_freeMV_oneset_eq_of_isRationalPolyhedronCube`,
  `McNaughton.exists_term_oneset_eq_of_isRationalPolyhedronCube`,
  `MVAlgebra.FreeMVAlgebra.isRationalPolyhedronCube_oneset`,
  `LukasiewiczLogic.derivable_singleton_iff_oneset_subset`,
  `MVAlgebra.FreeMVAlgebra.filter_principal_le_iff_oneset_subset`.
- `MVAlgebra.FreeMVAlgebra.polyFilter`, `MVAlgebra.FreeMVAlgebra.polyIdeal`,
  `MVAlgebra.FreeMVAlgebra.polyFilter_principal_eq_of_oneset`,
  `MVAlgebra.FreeMVAlgebra.polyFilter_sup_eq_inter`, `McNaughton.McNaughtonOn`,
  `McNaughton.McNaughtonFun.restrictOn`, `MVAlgebra.FreeMVAlgebra.polyQuotientEquivMcNaughtonOn`,
  `MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron`,
  `MVAlgebra.FreeMVAlgebra.polyQuotientMVEquivOfZHomeomorph`,
  `MVAlgebra.FreeMVAlgebra.polyQuotient_mvEquiv_iff_nonempty_zHomeomorph`.
- `MVCongruence.span`, `MVAlgebra.FreeMVAlgebra.polyQuotientCongruenceEquivInter`,
  `MVAlgebra.FreeMVAlgebra.polyQuotientPrincipalEquivInter`,
  `MVAlgebra.FreeMVAlgebra.exists_polyQuotient_mvEquiv_inter_of_fg_congruence`.
- `McNaughton.isRationalPolyhedronCube_of_isZRetract`,
  `MVAlgebra.FreeMVAlgebra.isProjectiveMV_polyQuotient_of_isZRetract`,
  `MVAlgebra.isProjectiveMV_iff_mvEquiv_polyQuotient_isZRetract`,
  `MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset`,
  `MVAlgebra.FreeMVAlgebra.polyQuotient_surjective_of_subset`.

## References

* Tommaso Flaminio, Sara Ugolini, *Encoding de Finetti's coherence within Lukasiewicz logic and
  MV-algebras*, arXiv:2303.06963 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Onesets and the Formula–Polyhedron Correspondence -/
section OnesetsAndPropPolyForm
namespace MVAlgebra.FreeMVAlgebra
/-- Oneset `{x ∈ [0, 1]^n | f.evalCube x = mvOne}` of `f : FreeMVAlgebra (Fin n)`. -/
def oneset {n : ℕ} (f : FreeMVAlgebra (Fin n)) : Set (Fin n → unitInterval) :=
  {x : Fin n → unitInterval | evalCube f x = MVAlgebra.mvOne}

/-- Definitional unfolding of `FreeMVAlgebra.oneset`. -/
theorem oneset_def {n : ℕ} (f : FreeMVAlgebra (Fin n)) :
    f.oneset = {x : Fin n → unitInterval | evalCube f x = MVAlgebra.mvOne} := rfl

@[simp, grind =] theorem mem_oneset_iff {n : ℕ} {f : FreeMVAlgebra (Fin n)}
    {x : Fin n → unitInterval} : x ∈ f.oneset ↔ evalCube f x = MVAlgebra.mvOne := Iff.rfl

@[simp] theorem oneset_mvOne (n : ℕ) :
    (MVAlgebra.mvOne : FreeMVAlgebra (Fin n)).oneset = Set.univ := by ext x; simp

@[simp] theorem oneset_mvZero (n : ℕ) :
    (MVAlgebra.mvZero : FreeMVAlgebra (Fin n)).oneset = ∅ := by
  ext x; simp only [mem_oneset_iff, evalCube_mvZero, Set.mem_empty_iff_false, iff_false]
  intro h; have hc := congrArg Subtype.val h; rw [coe_mvZero_icc, coe_mvOne_icc] at hc
  exact zero_ne_one hc

private lemma unitInterval_mvInf_eq_one_iff (a b : unitInterval) :
    MVAlgebra.mvInf a b = MVAlgebra.mvOne ↔ a = MVAlgebra.mvOne ∧ b = MVAlgebra.mvOne := by
  rw [← MVAlgebra.one_mvLe_iff, MVAlgebra.le_mvInf_iff, MVAlgebra.one_mvLe_iff,
    MVAlgebra.one_mvLe_iff]

private lemma unitInterval_mvSup_eq_one_iff (a b : unitInterval) :
    MVAlgebra.mvSup a b = MVAlgebra.mvOne ↔ a = MVAlgebra.mvOne ∨ b = MVAlgebra.mvOne := by
  constructor
  · intro h; have hc := congrArg Subtype.val h; rw [coe_mvSup_icc, coe_mvOne_icc, max_eq_iff] at hc
    rcases hc with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact Or.inl (Subtype.ext (ha.trans coe_mvOne_icc.symm))
    · exact Or.inr (Subtype.ext (hb.trans coe_mvOne_icc.symm))
  · rintro (rfl | rfl)
    · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _) (MVAlgebra.mvLe_mvSup_left _ _)
    · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _) (MVAlgebra.mvLe_mvSup_right _ _)

@[simp] theorem oneset_mvInf {n : ℕ} (f g : FreeMVAlgebra (Fin n)) :
    (MVAlgebra.mvInf f g).oneset = f.oneset ∩ g.oneset := by
  ext x; simp [unitInterval_mvInf_eq_one_iff]

@[simp] theorem oneset_mvSup {n : ℕ} (f g : FreeMVAlgebra (Fin n)) :
    (MVAlgebra.mvSup f g).oneset = f.oneset ∪ g.oneset := by
  ext x; simp [unitInterval_mvSup_eq_one_iff]

/-- Oneset of any positive MV-power `(mvPow f (k + 1)).oneset` equals `f.oneset`. -/
theorem oneset_mvPow_succ {n : ℕ} (f : FreeMVAlgebra (Fin n)) (k : ℕ) :
    (MVAlgebra.mvPow f (k + 1)).oneset = f.oneset := by
  ext x; simp only [mem_oneset_iff, evalCube_def, eval_def, MVHom.map_mvPow]
  induction k with
  | zero => rw [MVAlgebra.mvPow_one]
  | succ k ih =>
    rw [MVAlgebra.mvPow_succ]
    refine ⟨fun h ↦ MVAlgebra.one_mvLe_iff.mp (h ▸ MVAlgebra.mvMul_le_right _ _), fun h ↦ ?_⟩
    rw [ih.mpr h, MVAlgebra.one_mvMul, h]

/-- Oneset of `f` equals the unit-cube zero locus of `mvNeg f`. -/
theorem oneset_eq_zeroLocus_mvNeg {n : ℕ} (f : FreeMVAlgebra (Fin n)) :
    f.oneset = {x : Fin n → unitInterval | evalCube (MVAlgebra.mvNeg f) x = MVAlgebra.mvZero} := by
  ext x; simp only [mem_oneset_iff, evalCube_mvNeg, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by rw [h, MVAlgebra.mvNeg_one], fun h ↦ by
    have h' := congrArg MVAlgebra.mvNeg h; rwa [MVAlgebra.mvNeg_neg, ← MVAlgebra.mvOne_def] at h'⟩
end MVAlgebra.FreeMVAlgebra

namespace McNaughton
/-- Oneset `{x ∈ [0, 1]^n | f x = mvOne}` of a bundled McNaughton function `f : McNaughtonFun n`.
-/
def McNaughtonFun.oneset {n : ℕ} (f : McNaughtonFun n) : Set (Fin n → unitInterval) :=
  {x : Fin n → unitInterval | f x = MVAlgebra.mvOne}

/-- Definitional unfolding of `McNaughtonFun.oneset`. -/
theorem McNaughtonFun.oneset_def {n : ℕ} (f : McNaughtonFun n) :
    f.oneset = {x : Fin n → unitInterval | f x = MVAlgebra.mvOne} := rfl

@[simp, grind =] theorem McNaughtonFun.mem_oneset_iff {n : ℕ} {f : McNaughtonFun n}
    {x : Fin n → unitInterval} : x ∈ f.oneset ↔ f x = MVAlgebra.mvOne := Iff.rfl
end McNaughton

namespace MVAlgebra.FreeMVAlgebra
@[simp] theorem oneset_toMcNaughtonFun {n : ℕ} (f : FreeMVAlgebra (Fin n)) :
    (toMcNaughtonFun n f).oneset = f.oneset := by ext x; simp
end MVAlgebra.FreeMVAlgebra

namespace MVTerm
/-- Oneset `{x ∈ [0, 1]^n | φ.eval x = mvOne}` of a syntactic MV-term `φ : MVTerm (Fin n)`. -/
def oneset {n : ℕ} (φ : MVTerm (Fin n)) : Set (Fin n → unitInterval) :=
  MVAlgebra.FreeMVAlgebra.oneset (MVAlgebra.FreeMVAlgebra.mk φ)

/-- Definitional unfolding of `MVTerm.oneset`. -/
theorem oneset_def {n : ℕ} (φ : MVTerm (Fin n)) :
    φ.oneset = MVAlgebra.FreeMVAlgebra.oneset (MVAlgebra.FreeMVAlgebra.mk φ) := rfl

@[simp, grind =] theorem mem_oneset_iff {n : ℕ} {φ : MVTerm (Fin n)}
    {x : Fin n → unitInterval} : x ∈ φ.oneset ↔ φ.eval x = MVAlgebra.mvOne := by simp [oneset_def]
end MVTerm

namespace McNaughton
private lemma oneSub_sharp_eq_one_iff {n : ℕ} (h : IntAffineForm n) (x : Fin n → unitInterval) :
    McNaughtonFun.ofSharp h.oneSub x = MVAlgebra.mvOne ↔ h.evalReal (fun i ↦ (x i : ℝ)) ≤ 0 := by
  rw [← Subtype.coe_inj, McNaughtonFun.coe_ofSharp_apply, coe_mvOne_icc, IntAffineForm.sharp_apply,
    IntAffineForm.evalReal_oneSub]
  constructor
  · intro heq; rcases le_total (1 - h.evalReal fun i ↦ (x i : ℝ)) 1 with hle | hge
    · rw [min_eq_right hle] at heq
      have hnonneg : 0 ≤ 1 - h.evalReal fun i ↦ (x i : ℝ) := by
        by_contra hlt; push Not at hlt; rw [max_eq_left hlt.le] at heq; linarith
      rw [max_eq_right hnonneg] at heq; linarith
    · linarith
  · intro hle; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Every rational polyhedron `P ⊆ [0, 1]^n` is the oneset of an element of
`FreeMVAlgebra (Fin n)`. -/
theorem exists_freeMV_oneset_eq_of_isRationalPolyhedronCube {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : IsRationalPolyhedronCube n P) :
    ∃ f : MVAlgebra.FreeMVAlgebra (Fin n), f.oneset = P := by
  classical
  obtain ⟨C, rfl⟩ := isRationalPolyhedronCube_iff_exists_finset_polyhedronOfForms.mp hP
  choose fSharp hfSharp using fun h : IntAffineForm n ↦ h.oneSub.ofSharp_mem_range_toMcNaughtonFun
  let cellTerm (S : Finset (IntAffineForm n)) : MVAlgebra.FreeMVAlgebra (Fin n) :=
    S.toList.foldr (fun h acc ↦ MVAlgebra.mvInf (fSharp h) acc) MVAlgebra.mvOne
  have hcell (S : Finset (IntAffineForm n)) (x : Fin n → unitInterval) :
      x ∈ (cellTerm S).oneset ↔ ∀ h ∈ S, h.evalReal (fun i ↦ (x i : ℝ)) ≤ 0 := by
    have hl : ∀ l : List (IntAffineForm n),
        x ∈ (l.foldr (fun h acc ↦ MVAlgebra.mvInf (fSharp h) acc) MVAlgebra.mvOne).oneset ↔
          ∀ h ∈ l, h.evalReal (fun i ↦ (x i : ℝ)) ≤ 0 := fun l ↦ by
      induction l with
      | nil => simp
      | cons h l ih =>
        rw [List.foldr_cons, MVAlgebra.FreeMVAlgebra.oneset_mvInf, Set.mem_inter_iff, ih,
          List.forall_mem_cons]
        exact and_congr_left fun _ ↦ by
          rw [← MVAlgebra.FreeMVAlgebra.oneset_toMcNaughtonFun, hfSharp h,
            McNaughtonFun.mem_oneset_iff, oneSub_sharp_eq_one_iff]
    simpa [cellTerm, Finset.mem_toList] using hl S.toList
  refine ⟨C.toList.foldr (fun S acc ↦ MVAlgebra.mvSup (cellTerm S) acc) MVAlgebra.mvZero, ?_⟩
  ext x
  have hF : ∀ l : List (Finset (IntAffineForm n)),
      x ∈ (l.foldr (fun S acc ↦ MVAlgebra.mvSup (cellTerm S) acc) MVAlgebra.mvZero).oneset ↔
        ∃ S ∈ l, ∀ h ∈ S, h.evalReal (fun i ↦ (x i : ℝ)) ≤ 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons S l ih =>
      rw [List.foldr_cons, MVAlgebra.FreeMVAlgebra.oneset_mvSup, Set.mem_union, ih, hcell S x]
      simp only [List.mem_cons, exists_eq_or_imp]
  simpa [Finset.mem_toList] using hF C.toList

/-- Every rational polyhedron `P ⊆ [0, 1]^n` is the oneset of a Łukasiewicz formula
`φ : MVTerm (Fin n)`. -/
theorem exists_term_oneset_eq_of_isRationalPolyhedronCube {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : IsRationalPolyhedronCube n P) :
    ∃ φ : MVTerm (Fin n), φ.oneset = P := by
  obtain ⟨f, hf⟩ := exists_freeMV_oneset_eq_of_isRationalPolyhedronCube hP
  obtain ⟨φ, rfl⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective (Fin n) f; exact ⟨φ, hf⟩
end McNaughton

namespace MVAlgebra.FreeMVAlgebra
/-- The oneset of every `f : FreeMVAlgebra (Fin n)` is a rational polyhedron in `[0, 1]^n`. -/
theorem isRationalPolyhedronCube_oneset {n : ℕ} (f : FreeMVAlgebra (Fin n)) :
    McNaughton.IsRationalPolyhedronCube n f.oneset := by
  obtain ⟨τ, ⟨H, hτ⟩, hfeq⟩ := (toMcNaughtonFun n (MVAlgebra.mvNeg f)).isMcNaughton'
  obtain ⟨cells, hcov⟩ := hτ.exists_polyhedral_cover_of_cubeZeroLocus
  rw [McNaughton.isRationalPolyhedronCube_iff,
    McNaughton.isRationalPolyhedron_iff_exists_finset_polyhedronOfForms]
  refine ⟨cells, ?_⟩; rw [hcov, oneset_eq_zeroLocus_mvNeg]; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, McNaughton.mem_cubeZeroLocus_iff,
    McNaughton.coe_unitCubeEquiv_apply]
  refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨fun i ↦ (x i).property, ?_⟩, fun ⟨hy, hτ0⟩ ↦
    ⟨fun i ↦ ⟨y i, hy i⟩, Subtype.ext ?_, rfl⟩⟩
  · have hv := congrArg Subtype.val hx
    rwa [coe_mvZero_icc, ← toMcNaughtonFun_apply, ← McNaughton.McNaughtonFun.toFun_eq_coe,
      hfeq x] at hv
  · rwa [coe_mvZero_icc, ← toMcNaughtonFun_apply, ← McNaughton.McNaughtonFun.toFun_eq_coe, hfeq]

/-- Inclusion of principal MV-filters in `FreeMVAlgebra (Fin n)` corresponds contravariantly to
inclusion of onesets. -/
theorem filter_principal_le_iff_oneset_subset {n : ℕ} (f g : FreeMVAlgebra (Fin n)) :
    MVAlgebra.Filter.principal f ≤ MVAlgebra.Filter.principal g ↔ g.oneset ⊆ f.oneset := by
  rw [MVAlgebra.Filter.principal_le_iff, MVAlgebra.Filter.mem_principal_iff]
  have hpow : (∃ k : ℕ, MVAlgebra.mvLe (MVAlgebra.mvPow g k) f) ↔
      ∃ k : ℕ, MVAlgebra.mvLe (MVAlgebra.mvNeg f) (MVAlgebra.mvNSMul k (MVAlgebra.mvNeg g)) :=
    exists_congr fun k ↦ by rw [← MVAlgebra.mvNeg_mvPow, MVAlgebra.mvNeg_mvLe_mvNeg_iff]
  rw [hpow, ← zeroLocus_subset_iff_exists_mvLe_mvNSMul, oneset_eq_zeroLocus_mvNeg,
    oneset_eq_zeroLocus_mvNeg]
end MVAlgebra.FreeMVAlgebra

/-- The oneset of every `f : McNaughtonFun n` is a rational polyhedron in `[0, 1]^n`. -/
theorem McNaughton.McNaughtonFun.isRationalPolyhedronCube_oneset {n : ℕ} (f : McNaughtonFun n) :
    IsRationalPolyhedronCube n f.oneset := by
  obtain ⟨g, rfl⟩ := MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_surjective n f
  rw [MVAlgebra.FreeMVAlgebra.oneset_toMcNaughtonFun]; exact g.isRationalPolyhedronCube_oneset

/-- The oneset of every `φ : MVTerm (Fin n)` is a rational polyhedron in `[0, 1]^n`. -/
theorem MVTerm.isRationalPolyhedronCube_oneset {n : ℕ} (φ : MVTerm (Fin n)) :
    McNaughton.IsRationalPolyhedronCube n φ.oneset :=
  (MVAlgebra.FreeMVAlgebra.mk φ).isRationalPolyhedronCube_oneset

/-- Singleton syntactic derivability in Łukasiewicz logic is equivalent to inclusion of onesets.
-/
theorem LukasiewiczLogic.derivable_singleton_iff_oneset_subset {n : ℕ} (φ ψ : MVTerm (Fin n)) :
    Derivable ({φ} : Set (MVTerm (Fin n))) ψ ↔ φ.oneset ⊆ ψ.oneset := by
  have hset : ({φ} : Set (MVTerm (Fin n))) = ↑({φ} : Finset (MVTerm (Fin n))) := by simp
  rw [hset, derivable_finset_iff_forall_eval_eq_one]; simp only [Finset.mem_singleton, forall_eq]
  exact Iff.rfl
end OnesetsAndPropPolyForm

/-! ### Section 2: Polyhedral Filters, Quotients, `McNaughtonOn`, and Duality -/
section PolyhedralFiltersAndQuotients
namespace MVAlgebra.FreeMVAlgebra

/-- The MV-filter `{f : FreeMVAlgebra (Fin n) | P ⊆ f.oneset}` of functions equal to `1` on
`P ⊆ [0, 1]^n`. -/
def polyFilter {n : ℕ} (P : Set (Fin n → unitInterval)) :
    MVAlgebra.Filter (FreeMVAlgebra (Fin n)) where
  carrier := {f : FreeMVAlgebra (Fin n) | P ⊆ f.oneset}
  mvOne_mem' := fun _ _ ↦ by simp
  mvMul_mem' {f g} hf hg x hx := by
    change evalCube (MVAlgebra.mvMul f g) x = MVAlgebra.mvOne
    rw [evalCube_mvMul, hf hx, hg hx, MVAlgebra.mvMul_one]
  mem_of_mvLe' {f g} hfg hf x hx := by
    change evalCube g x = MVAlgebra.mvOne
    have hle := eval_mono hfg x
    rw [← evalCube_def, ← evalCube_def, hf hx, MVAlgebra.one_mvLe_iff] at hle; exact hle

/-- Definitional unfolding of `FreeMVAlgebra.polyFilter`. -/
theorem polyFilter_def {n : ℕ} (P : Set (Fin n → unitInterval)) :
    (polyFilter P : Set (FreeMVAlgebra (Fin n))) = {f | P ⊆ f.oneset} := rfl

@[simp, grind =] theorem mem_polyFilter_iff {n : ℕ} {P : Set (Fin n → unitInterval)}
    {f : FreeMVAlgebra (Fin n)} : f ∈ polyFilter P ↔ P ⊆ f.oneset := Iff.rfl

@[simp] theorem polyFilter_empty (n : ℕ) :
    polyFilter (∅ : Set (Fin n → unitInterval)) = ⊤ := MVAlgebra.Filter.ext fun _ ↦ by simp

@[simp] theorem polyFilter_univ (n : ℕ) :
    polyFilter (Set.univ : Set (Fin n → unitInterval)) = ⊥ := by
  refine MVAlgebra.Filter.ext fun f ↦ ?_
  rw [mem_polyFilter_iff, MVAlgebra.Filter.mem_bot, Set.univ_subset_iff]
  exact ⟨fun h ↦ (eq_iff_evalCube_eq _ _).mpr fun x ↦
      (Set.eq_univ_iff_forall.mp h x).trans (evalCube_mvOne x).symm,
    fun h ↦ by rw [h, oneset_mvOne]⟩

/-- `polyFilter` is antitone with respect to subset inclusion. -/
theorem polyFilter_anti {n : ℕ} {P Q : Set (Fin n → unitInterval)} (hPQ : P ⊆ Q) :
    polyFilter Q ≤ polyFilter P := fun _ hf _ hx ↦ hf (hPQ hx)

/-- `polyFilter` maps set unions to filter meets. -/
theorem polyFilter_union {n : ℕ} (P Q : Set (Fin n → unitInterval)) :
    polyFilter (P ∪ Q) = polyFilter P ⊓ polyFilter Q := by ext f; simp [Set.union_subset_iff]

/-- `polyFilter P` is proper if and only if `P` is nonempty. -/
theorem polyFilter_isProper_iff_nonempty {n : ℕ} (P : Set (Fin n → unitInterval)) :
    (polyFilter P).IsProper ↔ P.Nonempty := by
  rw [MVAlgebra.Filter.isProper_iff, mem_polyFilter_iff, oneset_mvZero, Set.subset_empty_iff]
  exact Set.ne_empty_iff_nonempty

/-- Dual MV-ideal `{f : FreeMVAlgebra (Fin n) | ∀ x ∈ P, f.evalCube x = mvZero}` of `polyFilter P`.
-/
def polyIdeal {n : ℕ} (P : Set (Fin n → unitInterval)) :
    MVAlgebra.Ideal (FreeMVAlgebra (Fin n)) := MVAlgebra.Filter.negEquivIdeal (polyFilter P)

/-- Definitional unfolding of `FreeMVAlgebra.polyIdeal`. -/
theorem polyIdeal_def {n : ℕ} (P : Set (Fin n → unitInterval)) :
    polyIdeal P = MVAlgebra.Filter.negEquivIdeal (polyFilter P) := rfl

@[simp, grind =] theorem mem_polyIdeal_iff {n : ℕ} {P : Set (Fin n → unitInterval)}
    {f : FreeMVAlgebra (Fin n)} :
    f ∈ polyIdeal P ↔ ∀ x ∈ P, evalCube f x = MVAlgebra.mvZero := by
  rw [polyIdeal_def, MVAlgebra.Filter.mem_negEquivIdeal, mem_polyFilter_iff,
    oneset_eq_zeroLocus_mvNeg]; simp only [Set.subset_def, Set.mem_ofPred_eq, MVAlgebra.mvNeg_neg]

/-- When `P = f.oneset`, `polyFilter P` is the principal filter generated by `f`. -/
theorem polyFilter_principal_eq_of_oneset {n : ℕ} {f : FreeMVAlgebra (Fin n)}
    {P : Set (Fin n → unitInterval)} (hf : f.oneset = P) :
    polyFilter P = MVAlgebra.Filter.principal f := by
  subst hf; refine MVAlgebra.Filter.ext fun g ↦ ?_
  rw [mem_polyFilter_iff, ← filter_principal_le_iff_oneset_subset,
    MVAlgebra.Filter.principal_le_iff]

/-- On rational polyhedra `P, Q ⊆ [0, 1]^n`, `polyFilter P ⊔ polyFilter Q = polyFilter (P ∩ Q)`. -/
theorem polyFilter_sup_eq_inter {n : ℕ} {P Q : Set (Fin n → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube n P)
    (hQ : McNaughton.IsRationalPolyhedronCube n Q) :
    polyFilter P ⊔ polyFilter Q = polyFilter (P ∩ Q) := by
  obtain ⟨f, hf⟩ := McNaughton.exists_freeMV_oneset_eq_of_isRationalPolyhedronCube hP
  obtain ⟨g, hg⟩ := McNaughton.exists_freeMV_oneset_eq_of_isRationalPolyhedronCube hQ
  rw [polyFilter_principal_eq_of_oneset hf, polyFilter_principal_eq_of_oneset hg,
    MVAlgebra.Filter.principal_sup]
  exact (polyFilter_principal_eq_of_oneset (by rw [oneset_mvInf, hf, hg])).symm

end MVAlgebra.FreeMVAlgebra

namespace McNaughton
/-- Restrictions of McNaughton functions on `[0, 1]^n` to a subset `P : Set (Fin n → unitInterval)`.
-/
structure McNaughtonOn {n : ℕ} (P : Set (Fin n → unitInterval)) where
  /-- Underlying function `P → unitInterval`. -/
  toFun : P → unitInterval
  /-- Witness that `toFun` extends to a global McNaughton function on `[0, 1]^n`. -/
  exists_mcNaughton' : ∃ f : McNaughtonFun n, ∀ x : P, toFun x = f x.val

namespace McNaughtonOn
variable {n : ℕ} {P : Set (Fin n → unitInterval)}
/-- Function coercion for `McNaughtonOn P`. -/
instance instFunLike : FunLike (McNaughtonOn P) P unitInterval where
  coe := McNaughtonOn.toFun; coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[simp] theorem toFun_eq_coe (f : McNaughtonOn P) : f.toFun = f := rfl

@[simp] theorem coe_mk (f : P → unitInterval) (hf) : ⇑(⟨f, hf⟩ : McNaughtonOn P) = f := rfl

/-- Extensionality for `McNaughtonOn P` by pointwise equality on `P`. -/
@[ext] theorem ext {f g : McNaughtonOn P} (h : ∀ x : P, f x = g x) : f = g := DFunLike.ext f g h

/-- Pointwise `MVAlgebra` structure on `McNaughtonOn P`. -/
instance instMVAlgebra : MVAlgebra (McNaughtonOn P) where
  mvAdd f g := ⟨fun x ↦ MVAlgebra.mvAdd (f x) (g x), by
    obtain ⟨f', hf'⟩ := f.exists_mcNaughton'; obtain ⟨g', hg'⟩ := g.exists_mcNaughton'
    exact ⟨MVAlgebra.mvAdd f' g', fun x ↦ by rw [McNaughtonFun.mvAdd_apply, ← hf' x, ← hg' x]; rfl⟩⟩
  mvNeg f := ⟨fun x ↦ MVAlgebra.mvNeg (f x), by
    obtain ⟨f', hf'⟩ := f.exists_mcNaughton'
    exact ⟨MVAlgebra.mvNeg f', fun x ↦ by rw [McNaughtonFun.mvNeg_apply, ← hf' x]; rfl⟩⟩
  mvZero := ⟨fun _ ↦ MVAlgebra.mvZero, ⟨MVAlgebra.mvZero, fun _ ↦ rfl⟩⟩
  mvAdd_assoc f g h := ext fun x ↦ MVAlgebra.mvAdd_assoc (f x) (g x) (h x)
  mvAdd_comm f g := ext fun x ↦ MVAlgebra.mvAdd_comm (f x) (g x)
  mvAdd_zero f := ext fun x ↦ MVAlgebra.mvAdd_zero (f x)
  mvNeg_neg f := ext fun x ↦ MVAlgebra.mvNeg_neg (f x)
  mvAdd_neg_zero f := ext fun x ↦ MVAlgebra.mvAdd_neg_zero (f x)
  lukasiewicz f g := ext fun x ↦ MVAlgebra.lukasiewicz (f x) (g x)
section SimpApply
open MVAlgebra
@[simp, grind =] theorem mvZero_apply (x : P) : (mvZero : McNaughtonOn P) x = mvZero := rfl

@[simp, grind =] theorem mvOne_apply (x : P) : (mvOne : McNaughtonOn P) x = mvOne := rfl

@[simp, grind =] theorem mvNeg_apply (f : McNaughtonOn P) (x : P) : (mvNeg f) x = mvNeg (f x) := rfl

@[simp, grind =] theorem mvAdd_apply (f g : McNaughtonOn P) (x : P) :
    (mvAdd f g) x = mvAdd (f x) (g x) := rfl

@[simp, grind =] theorem mvMul_apply (f g : McNaughtonOn P) (x : P) :
    (mvMul f g) x = mvMul (f x) (g x) := rfl

@[simp, grind =] theorem mvSub_apply (f g : McNaughtonOn P) (x : P) :
    (mvSub f g) x = mvSub (f x) (g x) := rfl

@[simp, grind =] theorem mvImp_apply (f g : McNaughtonOn P) (x : P) :
    (mvImp f g) x = mvImp (f x) (g x) := rfl

@[simp, grind =] theorem mvSup_apply (f g : McNaughtonOn P) (x : P) :
    (mvSup f g) x = mvSup (f x) (g x) := rfl

@[simp, grind =] theorem mvInf_apply (f g : McNaughtonOn P) (x : P) :
    (mvInf f g) x = mvInf (f x) (g x) := rfl

@[simp, grind =] theorem mvLe_iff {f g : McNaughtonOn P} : mvLe f g ↔ ∀ x : P, f x ≤ g x := by
  rw [mvLe_def, DFunLike.ext_iff]
  simp only [mvAdd_apply, mvNeg_apply, mvOne_apply, ← mvLe_def, mvLe_icc_iff]
end SimpApply
/-- Point evaluation `f ↦ f x` at `x : P` as a bundled MV-homomorphism into `unitInterval`. -/
def evalMVHom (x : P) : MVHom (McNaughtonOn P) unitInterval where
  toFun f := f x; map_mvZero' := rfl; map_mvNeg' _ := rfl; map_mvAdd' _ _ := rfl

@[simp, grind =] theorem evalMVHom_apply (x : P) (f : McNaughtonOn P) : evalMVHom x f = f x := rfl
end McNaughtonOn

namespace McNaughtonFun
/-- Restriction MV-homomorphism `McNaughtonFun n → McNaughtonOn P` onto `P ⊆ [0, 1]^n`. -/
def restrictOn {n : ℕ} (P : Set (Fin n → unitInterval)) :
    MVHom (McNaughtonFun n) (McNaughtonOn P) where
  toFun f := ⟨fun x ↦ f x.val, ⟨f, fun _ ↦ rfl⟩⟩
  map_mvZero' := McNaughtonOn.ext fun _ ↦ rfl; map_mvNeg' _ := McNaughtonOn.ext fun _ ↦ rfl
  map_mvAdd' _ _ := McNaughtonOn.ext fun _ ↦ rfl

/-- Definitional unfolding of `McNaughtonFun.restrictOn`. -/
theorem restrictOn_def {n : ℕ} (P : Set (Fin n → unitInterval)) (f : McNaughtonFun n) :
    f.restrictOn P = ⟨fun x ↦ f x.val, ⟨f, fun _ ↦ rfl⟩⟩ := rfl

@[simp, grind =] theorem restrictOn_apply {n : ℕ} (P : Set (Fin n → unitInterval))
    (f : McNaughtonFun n) (x : P) : f.restrictOn P x = f x.val := rfl

/-- The restriction MV-homomorphism `McNaughtonFun.restrictOn P` is surjective. -/
theorem restrictOn_surjective {n : ℕ} (P : Set (Fin n → unitInterval)) :
    Function.Surjective (restrictOn (n := n) P) := by
  rintro ⟨g, f, hf⟩; exact ⟨f, McNaughtonOn.ext fun x ↦ (hf x).symm⟩
end McNaughtonFun
end McNaughton

namespace MVAlgebra.FreeMVAlgebra
section QuotientAndDuality

/-- Canonical MV-algebra isomorphism `(polyFilter P).Quotient ≃_MV McNaughtonOn P` for any subset
`P : Set (Fin n → unitInterval)`. -/
noncomputable def polyQuotientEquivMcNaughtonOn {n : ℕ} (P : Set (Fin n → unitInterval)) :
    MVEquiv (polyFilter P).Quotient (McNaughton.McNaughtonOn P) :=
  let φ := (McNaughton.McNaughtonFun.restrictOn P).comp (toMcNaughtonFun n)
  let ψ := (polyFilter P).quotientLift φ fun f hf ↦ by
    rw [MVAlgebra.Filter.mem_coker]; refine McNaughton.McNaughtonOn.ext fun x ↦ ?_
    change toMcNaughtonFun n f x.val = MVAlgebra.mvOne
    rw [toMcNaughtonFun_apply]; exact hf x.property
  MVEquiv.ofBijective ψ ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using MVAlgebra.Filter.quotient_induction_on with | _ f =>
    induction q₂ using MVAlgebra.Filter.quotient_induction_on with | _ g =>
    rw [MVAlgebra.Filter.quotientMk_eq_iff, mem_polyFilter_iff, mem_polyFilter_iff]
    have hfg (x : P) : evalCube f x.val = evalCube g x.val := by
      have hx := congrArg (fun u : McNaughton.McNaughtonOn P ↦ u x) hq; simpa [ψ, φ] using hx
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
      rw [mem_oneset_iff, ← toMcNaughtonFun_apply, (toMcNaughtonFun n).map_mvImp,
        McNaughton.McNaughtonFun.mvImp_apply, toMcNaughtonFun_apply, toMcNaughtonFun_apply,
        hfg ⟨x, hx⟩, MVAlgebra.mvImp_self],
    fun g ↦ let ⟨h, hh⟩ := McNaughton.McNaughtonFun.restrictOn_surjective P g
      let ⟨f, hf⟩ := toMcNaughtonFun_surjective n h
      ⟨(polyFilter P).quotientMk f, by simp [ψ, φ, hf, hh]⟩⟩

@[simp, grind =] theorem polyQuotientEquivMcNaughtonOn_quotientMk {n : ℕ}
    (P : Set (Fin n → unitInterval)) (f : FreeMVAlgebra (Fin n)) :
    polyQuotientEquivMcNaughtonOn P ((polyFilter P).quotientMk f) =
      (toMcNaughtonFun n f).restrictOn P := rfl

@[simp] theorem polyQuotientEquivMcNaughtonOn_symm_restrictOn {n : ℕ}
    (P : Set (Fin n → unitInterval)) (f : FreeMVAlgebra (Fin n)) :
    (polyQuotientEquivMcNaughtonOn P).symm ((toMcNaughtonFun n f).restrictOn P) =
      (polyFilter P).quotientMk f := by
  rw [← polyQuotientEquivMcNaughtonOn_quotientMk, MVEquiv.symm_apply_apply]

/-- Point evaluation at `x : P` vanishes on `polyFilter P` (in the MV-filter sense). -/
theorem polyFilter_le_coker_lift {n : ℕ} {P : Set (Fin n → unitInterval)} (x : P) :
    polyFilter P ≤ MVAlgebra.Filter.coker (lift x.val) :=
  fun _ hf ↦ (mem_polyFilter_iff.mp hf) x.property

/-- For any rational polyhedron `P ⊆ [0, 1]^n`, MV-homomorphisms `(polyFilter P).Quotient → [0, 1]`
correspond bijectively to points of `P`. -/
noncomputable def homUnitIntervalEquivPolyhedron {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube n P) :
    MVHom (polyFilter P).Quotient unitInterval ≃ P where
  toFun ψ := ⟨fun i ↦ ψ ((polyFilter P).quotientMk (var i)), by
    obtain ⟨f₀, hf₀⟩ := McNaughton.exists_freeMV_oneset_eq_of_isRationalPolyhedronCube hP
    suffices hmem : (fun i ↦ ψ ((polyFilter P).quotientMk (var i))) ∈ f₀.oneset by rwa [hf₀] at hmem
    have hcomp : lift (fun i ↦ ψ ((polyFilter P).quotientMk (var i))) =
        ψ.comp (polyFilter P).quotientMkHom := by ext i; simp
    rw [mem_oneset_iff, evalCube_def, eval_def, hcomp, MVHom.comp_apply,
      MVAlgebra.Filter.quotientMkHom_apply,
      ((polyFilter P).quotientMk_eq_one_iff).mpr (by rw [mem_polyFilter_iff, hf₀]), ψ.map_mvOne]⟩
  invFun x := (polyFilter P).quotientLift (lift x.val) (polyFilter_le_coker_lift x)
  left_inv ψ := ((polyFilter P).quotientLift_unique _ (by ext i; simp)).symm
  right_inv x := Subtype.ext (funext fun i ↦ by
    dsimp only; rw [MVAlgebra.Filter.quotientLift_quotientMk, lift_var])

@[simp, grind =] theorem coe_homUnitIntervalEquivPolyhedron_apply {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : McNaughton.IsRationalPolyhedronCube n P)
    (ψ : MVHom (polyFilter P).Quotient unitInterval) (i : Fin n) :
    ((homUnitIntervalEquivPolyhedron hP ψ : P) : Fin n → unitInterval) i =
      ψ ((polyFilter P).quotientMk (var i)) := rfl

@[simp, grind =] theorem homUnitIntervalEquivPolyhedron_symm_apply_quotientMk {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : McNaughton.IsRationalPolyhedronCube n P)
    (x : P) (f : FreeMVAlgebra (Fin n)) :
    (homUnitIntervalEquivPolyhedron hP).symm x ((polyFilter P).quotientMk f) =
      evalCube f x.val := rfl

/-- Any `ℤ`-homeomorphism `P ≃_ℤ Q` induces an MV-algebra isomorphism
`(polyFilter P).Quotient ≃_MV (polyFilter Q).Quotient`. -/
noncomputable def polyQuotientMVEquivOfZHomeomorph {m n : ℕ}
    {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (z : McNaughton.ZHomeomorph P Q) :
    MVEquiv (polyFilter P).Quotient (polyFilter Q).Quotient :=
  let pull {a b : ℕ} {A : Set (Fin a → unitInterval)} {B : Set (Fin b → unitInterval)}
      (η : McNaughton.ZMap a b) (hη : ∀ ⦃x⦄, x ∈ A → η x ∈ B) :
      MVHom (McNaughton.McNaughtonOn B) (McNaughton.McNaughtonOn A) :=
    { toFun := fun g ↦ ⟨fun x ↦ g ⟨η x.val, hη x.property⟩, by
        obtain ⟨h, hh⟩ := g.exists_mcNaughton'
        exact ⟨η.pullbackMVHom h, fun x ↦ by
          rw [McNaughton.ZMap.pullbackMVHom_apply]; exact hh ⟨η x.val, hη x.property⟩⟩⟩
      map_mvZero' := McNaughton.McNaughtonOn.ext fun _ ↦ rfl
      map_mvNeg' := fun _ ↦ McNaughton.McNaughtonOn.ext fun _ ↦ rfl
      map_mvAdd' := fun _ _ ↦ McNaughton.McNaughtonOn.ext fun _ ↦ rfl }
  let fwd := pull z.toZMap z.mapsTo; let bwd := pull z.invZMap z.invMapsTo
  let eOn : MVEquiv (McNaughton.McNaughtonOn P) (McNaughton.McNaughtonOn Q) :=
    { toFun := bwd, invFun := fwd
      left_inv := fun f ↦
        McNaughton.McNaughtonOn.ext fun x ↦ congrArg f (Subtype.ext (z.left_inv x.property))
      right_inv := fun g ↦
        McNaughton.McNaughtonOn.ext fun y ↦ congrArg g (Subtype.ext (z.right_inv y.property))
      map_mvZero' := bwd.map_mvZero, map_mvNeg' := bwd.map_mvNeg, map_mvAdd' := bwd.map_mvAdd }
  ((polyQuotientEquivMcNaughtonOn P).trans eOn).trans (polyQuotientEquivMcNaughtonOn Q).symm

private lemma zMap_half_mapsTo_and_left_inv {m n : ℕ}
    {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube m P) (hQ : McNaughton.IsRationalPolyhedronCube n Q)
    (e : MVEquiv (polyFilter P).Quotient (polyFilter Q).Quotient)
    (u : Fin n → FreeMVAlgebra (Fin m))
    (hu : ∀ j : Fin n, (polyFilter P).quotientMk (u j) = e.symm ((polyFilter Q).quotientMk (var j)))
    (v : Fin m → FreeMVAlgebra (Fin n))
    (hv : ∀ i : Fin m, (polyFilter Q).quotientMk (v i) = e ((polyFilter P).quotientMk (var i))) :
    (∀ ⦃x : Fin m → unitInterval⦄, x ∈ P →
      (⟨fun j ↦ toMcNaughtonFun m (u j)⟩ : McNaughton.ZMap m n) x ∈ Q) ∧
    (∀ ⦃x : Fin m → unitInterval⦄, x ∈ P →
      (⟨fun i ↦ toMcNaughtonFun n (v i)⟩ : McNaughton.ZMap n m)
        ((⟨fun j ↦ toMcNaughtonFun m (u j)⟩ : McNaughton.ZMap m n) x) = x) := by
  let toZ : McNaughton.ZMap m n := ⟨fun j ↦ toMcNaughtonFun m (u j)⟩
  let invZ : McNaughton.ZMap n m := ⟨fun i ↦ toMcNaughtonFun n (v i)⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let α := (homUnitIntervalEquivPolyhedron hP).symm ⟨x, hx⟩
    let y : Q := homUnitIntervalEquivPolyhedron hQ (α.comp e.symm.toMVHom)
    have hxy : toZ x = y.val := funext fun j ↦ by
      change toMcNaughtonFun m (u j) x = y.val j
      rw [toMcNaughtonFun_apply, coe_homUnitIntervalEquivPolyhedron_apply, MVHom.comp_apply,
        MVEquiv.toMVHom_apply, ← hu j, homUnitIntervalEquivPolyhedron_symm_apply_quotientMk]
    exact hxy ▸ y.property
  · let α := (homUnitIntervalEquivPolyhedron hP).symm ⟨x, hx⟩
    let φ₁ : MVHom (FreeMVAlgebra (Fin n)) unitInterval := lift (toZ x)
    have hφ : φ₁ = (α.comp e.symm.toMVHom).comp (polyFilter Q).quotientMkHom := ext_hom fun j ↦ by
      change toMcNaughtonFun m (u j) x = α (e.symm ((polyFilter Q).quotientMk (var j)))
      rw [toMcNaughtonFun_apply, ← hu j, homUnitIntervalEquivPolyhedron_symm_apply_quotientMk]
    refine funext fun i ↦ ?_
    have hval : invZ (toZ x) i = φ₁ (v i) := by
      change toMcNaughtonFun n (v i) (toZ x) = lift (toZ x) (v i)
      rw [toMcNaughtonFun_apply, evalCube_def, eval_def]
    rw [hval, hφ]
    change α (e.symm ((polyFilter Q).quotientMk (v i))) = x i
    rw [hv i, MVEquiv.symm_apply_apply, homUnitIntervalEquivPolyhedron_symm_apply_quotientMk,
      evalCube_var]

/-- **Duality of Finitely Presented MV-Algebras and Rational Polyhedra**: for rational polyhedra
`P ⊆ [0, 1]^m` and `Q ⊆ [0, 1]^n`, `(polyFilter P).Quotient` and `(polyFilter Q).Quotient` are
MV-isomorphic if and only if `P` and `Q` are `ℤ`-homeomorphic. -/
theorem polyQuotient_mvEquiv_iff_nonempty_zHomeomorph {m n : ℕ}
    {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube m P)
    (hQ : McNaughton.IsRationalPolyhedronCube n Q) :
    Nonempty (MVEquiv (polyFilter P).Quotient (polyFilter Q).Quotient) ↔
      Nonempty (McNaughton.ZHomeomorph P Q) := by
  classical
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨z⟩ ↦ ⟨polyQuotientMVEquivOfZHomeomorph z⟩⟩
  choose u hu using fun j : Fin n ↦
    (polyFilter P).quotientMk_surjective (e.symm ((polyFilter Q).quotientMk (var j)))
  choose v hv using fun i : Fin m ↦
    (polyFilter Q).quotientMk_surjective (e ((polyFilter P).quotientMk (var i)))
  have h1 := zMap_half_mapsTo_and_left_inv hP hQ e u hu v hv
  have h2 := zMap_half_mapsTo_and_left_inv hQ hP e.symm v
    (fun i ↦ by rw [MVEquiv.symm_symm]; exact hv i) u (fun j ↦ hu j)
  exact ⟨⟨⟨fun j ↦ toMcNaughtonFun m (u j)⟩, ⟨fun i ↦ toMcNaughtonFun n (v i)⟩,
    h1.1, h2.1, h1.2, h2.2⟩⟩

end QuotientAndDuality
end MVAlgebra.FreeMVAlgebra

/-! ### Section 3: Congruences and Iterated Polyhedral Quotients -/

namespace MVCongruence
section SpanCongruence
variable {A : Type*} [MVAlgebra A]

/-- MV-congruence generated by a set of pairs `R : Set (A × A)`. -/
def span (R : Set (A × A)) : MVCongruence A :=
  (MVAlgebra.Filter.span (⋃ p ∈ R, {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1})).toCongruence

/-- Definitional unfolding of `MVCongruence.span`. -/
theorem span_def (R : Set (A × A)) : span R = (MVAlgebra.Filter.span
    (⋃ p ∈ R, {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1})).toCongruence := rfl

@[simp, grind =] theorem toFilter_span (R : Set (A × A)) : (span R).toFilter =
    MVAlgebra.Filter.span (⋃ p ∈ R, {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1}) := by
  rw [span_def, MVAlgebra.Filter.toFilter_toCongruence]

/-- Every generating pair `p ∈ R` belongs to `MVCongruence.span R`. -/
theorem subset_span (R : Set (A × A)) : R ⊆ span R := fun ⟨x, y⟩ hxy ↦ by
  change (x, y) ∈ span R
  rw [← toCongruence_toFilter (span R), MVAlgebra.Filter.mem_toCongruence, toFilter_span]
  exact ⟨MVAlgebra.Filter.subset_span _ (Set.mem_biUnion hxy (Set.mem_insert _ _)),
    MVAlgebra.Filter.subset_span _ (Set.mem_biUnion hxy (Set.mem_insert_of_mem _ rfl))⟩

/-- Adjunction characterizing congruences containing `MVCongruence.span R`. -/
@[simp, grind =] theorem span_le {R : Set (A × A)} {c : MVCongruence A} : span R ≤ c ↔ R ⊆ c := by
  rw [← orderIsoFilter.le_iff_le, orderIsoFilter_apply, orderIsoFilter_apply, toFilter_span,
    MVAlgebra.Filter.span_le]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ ?_, fun h _ hz ↦ ?_⟩
  · change (x, y) ∈ c; rw [← toCongruence_toFilter c, MVAlgebra.Filter.mem_toCongruence]
    exact ⟨h (Set.mem_biUnion hxy (Set.mem_insert _ _)),
      h (Set.mem_biUnion hxy (Set.mem_insert_of_mem _ rfl))⟩
  · rcases Set.mem_iUnion₂.mp hz with ⟨⟨x, y⟩, hxy, hz'⟩
    have hc : (x, y) ∈ c := h hxy
    rw [← toCongruence_toFilter c, MVAlgebra.Filter.mem_toCongruence] at hc
    rcases Set.mem_insert_iff.mp hz' with rfl | h'
    · exact hc.1
    · rw [Set.mem_singleton_iff.mp h']; exact hc.2

/-- Congruence generated by `(g, mvOne)` corresponds to `Filter.principal g`. -/
theorem span_singleton_mvOne (g : A) :
    span ({(g, MVAlgebra.mvOne)} : Set (A × A)) = (MVAlgebra.Filter.principal g).toCongruence := by
  apply orderIsoFilter.injective
  rw [orderIsoFilter_apply, orderIsoFilter_apply, toFilter_span,
    MVAlgebra.Filter.toFilter_toCongruence]
  refine le_antisymm ?_ (MVAlgebra.Filter.principal_le_iff.mpr (MVAlgebra.Filter.subset_span _
    (Set.mem_biUnion (Set.mem_singleton _) (by simp [MVAlgebra.one_mvImp]))))
  rw [MVAlgebra.Filter.span_le]; rintro _ hz
  rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, hz'⟩; rw [Set.mem_singleton_iff] at hp; subst hp
  · rcases Set.mem_insert_iff.mp hz' with rfl | h'
    · rw [MVAlgebra.mvImp_one]; exact (MVAlgebra.Filter.principal g).mvOne_mem
    · rw [Set.mem_singleton_iff.mp h', MVAlgebra.one_mvImp]
      exact MVAlgebra.Filter.mem_principal_self g

end SpanCongruence
end MVCongruence

namespace MVAlgebra.FreeMVAlgebra
section QuotientCongruenceInter

private lemma filter_map_span {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (f : MVHom A B) (S : Set A) :
    (MVAlgebra.Filter.span S).map f = MVAlgebra.Filter.span (f '' S) := by
  refine le_antisymm ?_ ?_
  · rw [MVAlgebra.Filter.gc_map_comap f, MVAlgebra.Filter.span_le]
    exact Set.image_subset_iff.mp (MVAlgebra.Filter.subset_span _)
  · rw [MVAlgebra.Filter.span_le, Set.image_subset_iff]
    exact fun x hx ↦ (MVAlgebra.Filter.gc_map_comap f).le_u_l _ (MVAlgebra.Filter.subset_span S hx)

private lemma comap_map_quotientMkHom_eq_sup {A : Type*} [MVAlgebra A] (F G : MVAlgebra.Filter A) :
    (G.map F.quotientMkHom).comap F.quotientMkHom = F ⊔ G := by
  ext x; rw [MVAlgebra.Filter.mem_comap,
    MVAlgebra.Filter.mem_map_iff_of_surjective F.quotientMkHom_surjective]
  refine ⟨fun ⟨y, hyG, hyx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [MVAlgebra.Filter.quotientMkHom_apply, MVAlgebra.Filter.quotientMkHom_apply,
      F.quotientMk_eq_iff] at hyx
    have hmul : MVAlgebra.mvLe (MVAlgebra.mvMul y (MVAlgebra.mvImp y x)) x :=
      (MVAlgebra.mvInf_eq_mvMul_mvImp y x).symm ▸ MVAlgebra.mvInf_le_right y x
    exact (F ⊔ G).mem_of_mvLe hmul ((F ⊔ G).mvMul_mem
      ((@le_sup_right (MVAlgebra.Filter A) _ _ _) hyG)
      ((@le_sup_left (MVAlgebra.Filter A) _ _ _) hyx.1))
  · obtain ⟨u, huF, v, hvG, huvx⟩ := MVAlgebra.Filter.mem_sup_iff.mp hx
    refine ⟨MVAlgebra.mvSup x v, G.mvSup_mem_right x hvG, ?_⟩
    rw [MVAlgebra.Filter.quotientMkHom_apply, MVAlgebra.Filter.quotientMkHom_apply,
      F.quotientMk_eq_iff]
    refine ⟨?_, by
      rw [MVAlgebra.mvLe_iff_mvImp_eq_one.mp (MVAlgebra.mvLe_mvSup_left x v)]; exact F.mvOne_mem⟩
    rw [MVAlgebra.mvMul_comm] at huvx
    have hvx : MVAlgebra.mvImp v x ∈ F :=
      F.mem_of_mvLe (MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp.mp huvx) huF
    have hsup : MVAlgebra.mvImp (MVAlgebra.mvSup x v) x =
        MVAlgebra.mvInf (MVAlgebra.mvImp x x) (MVAlgebra.mvImp v x) := by
      rw [MVAlgebra.mvImp_def, MVAlgebra.mvNeg_mvSup, MVAlgebra.mvInf_mvAdd,
        ← MVAlgebra.mvImp_def, ← MVAlgebra.mvImp_def]
    rw [hsup]; exact F.mvInf_mem_iff.mpr ⟨F.mvImp_self_mem x, hvx⟩

/-- Canonical MV-algebra isomorphism `H.Quotient ≃_MV B` induced by a surjective MV-homomorphism
`φ : MVHom A B` whose cokernel equals `H`. -/
noncomputable def quotientEquivOfSurjective {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    {H : MVAlgebra.Filter A} (φ : MVHom A B) (hsurj : Function.Surjective φ)
    (hcok : H = MVAlgebra.Filter.coker φ) : MVEquiv H.Quotient B :=
  MVEquiv.ofBijective (H.quotientLift φ hcok.le) ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using MVAlgebra.Filter.quotient_induction_on with | _ x =>
    induction q₂ using MVAlgebra.Filter.quotient_induction_on with | _ y =>
    have hxy : φ x = φ y := hq
    rw [MVAlgebra.Filter.quotientMk_eq_iff, hcok, MVAlgebra.Filter.mem_coker,
      MVAlgebra.Filter.mem_coker, φ.map_mvImp, φ.map_mvImp, hxy, MVAlgebra.mvImp_self]
    exact ⟨rfl, rfl⟩,
    fun b ↦ let ⟨a, ha⟩ := hsurj b; ⟨H.quotientMk a, ha⟩⟩

/-- Canonical MV-algebra isomorphism `F.Quotient ≃_MV G.Quotient` when `F = G`. -/
noncomputable def quotientEquivOfFilterEq {A : Type*} [MVAlgebra A]
    {F G : MVAlgebra.Filter A} (h : F = G) : MVEquiv F.Quotient G.Quotient :=
  h ▸ MVEquiv.refl F.Quotient

/-- Iterated filter-quotient isomorphism `(G.map F.quotientMkHom).Quotient ≃_MV (F ⊔ G).Quotient`.
-/
noncomputable def quotientMapQuotientEquivSup {A : Type*} [MVAlgebra A] (F G : MVAlgebra.Filter A) :
    MVEquiv (G.map F.quotientMkHom).Quotient (F ⊔ G).Quotient :=
  let π := (G.map F.quotientMkHom).quotientMkHom.comp F.quotientMkHom
  (quotientEquivOfSurjective π
    ((G.map F.quotientMkHom).quotientMkHom_surjective.comp F.quotientMkHom_surjective) (by
      ext x; rw [MVAlgebra.Filter.mem_coker, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply,
        MVAlgebra.Filter.quotientMk_eq_one_iff, ← MVAlgebra.Filter.mem_comap,
        comap_map_quotientMkHom_eq_sup])).symm

/-- Iterated quotient `(polyFilter P).Quotient / c` modulo the congruence `c` generated by the
images of a generating set `R` for `(polyFilter Q).toCongruence` is MV-isomorphic to
`(polyFilter (P ∩ Q)).Quotient`. -/
noncomputable def polyQuotientCongruenceEquivInter {n : ℕ}
    {P Q : Set (Fin n → unitInterval)} (hP : McNaughton.IsRationalPolyhedronCube n P)
    (hQ : McNaughton.IsRationalPolyhedronCube n Q)
    {R : Set (FreeMVAlgebra (Fin n) × FreeMVAlgebra (Fin n))}
    (hR : MVCongruence.span R = (polyFilter Q).toCongruence) :
    MVEquiv
      (MVCongruence.span ((fun p : FreeMVAlgebra (Fin n) × FreeMVAlgebra (Fin n) ↦
        ((polyFilter P).quotientMk p.1, (polyFilter P).quotientMk p.2)) '' R)).toFilter.Quotient
      (polyFilter (P ∩ Q)).Quotient :=
  let π := (polyFilter P).quotientMkHom
  let R' : Set ((polyFilter P).Quotient × (polyFilter P).Quotient) :=
    (fun p : FreeMVAlgebra (Fin n) × FreeMVAlgebra (Fin n) ↦
      ((polyFilter P).quotientMk p.1, (polyFilter P).quotientMk p.2)) '' R
  have himg : (⋃ q ∈ R', {MVAlgebra.mvImp q.1 q.2, MVAlgebra.mvImp q.2 q.1}) =
      π '' (⋃ p ∈ R, {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1}) := by
    ext z; simp only [R', Set.mem_iUnion, Set.mem_image, Prod.exists, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, ⟨a, b, hab, hq⟩, hz⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      rcases hz with rfl | rfl
      · exact ⟨_, ⟨a, b, hab, Or.inl rfl⟩, rfl⟩
      · exact ⟨_, ⟨a, b, hab, Or.inr rfl⟩, rfl⟩
    · rintro ⟨w, ⟨a, b, hab, hw⟩, rfl⟩; refine ⟨π a, π b, ⟨a, b, hab, rfl⟩, ?_⟩
      rcases hw with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hfilter : (MVCongruence.span R').toFilter = (polyFilter Q).map π := by
    rw [MVCongruence.toFilter_span, himg, ← filter_map_span, ← MVCongruence.toFilter_span, hR,
      MVAlgebra.Filter.toFilter_toCongruence]
  (quotientEquivOfFilterEq hfilter).trans
    ((quotientMapQuotientEquivSup (polyFilter P) (polyFilter Q)).trans
      (quotientEquivOfFilterEq (polyFilter_sup_eq_inter hP hQ)))

/-- Principal-filter intersection isomorphism: quotienting `(polyFilter P).Quotient` by the
principal filter generated by `[g]_P` yields an MV-algebra isomorphic to
`(polyFilter (P ∩ g.oneset)).Quotient`. -/
noncomputable def polyQuotientPrincipalEquivInter {n : ℕ}
    (P : Set (Fin n → unitInterval)) (g : FreeMVAlgebra (Fin n))
    (hP : McNaughton.IsRationalPolyhedronCube n P) :
    MVEquiv (MVAlgebra.Filter.principal ((polyFilter P).quotientMk g)).Quotient
      (polyFilter (P ∩ g.oneset)).Quotient :=
  have hR : MVCongruence.span ({(g, MVAlgebra.mvOne)} :
      Set (FreeMVAlgebra (Fin n) × FreeMVAlgebra (Fin n))) =
        (polyFilter g.oneset).toCongruence := by
    rw [MVCongruence.span_singleton_mvOne, polyFilter_principal_eq_of_oneset rfl]
  have hF_eq : MVAlgebra.Filter.principal ((polyFilter P).quotientMk g) =
      (MVCongruence.span ((fun p : FreeMVAlgebra (Fin n) × FreeMVAlgebra (Fin n) ↦
        ((polyFilter P).quotientMk p.1, (polyFilter P).quotientMk p.2)) ''
          {(g, MVAlgebra.mvOne)})).toFilter := by
    rw [Set.image_singleton, MVCongruence.toFilter_span, Set.biUnion_singleton,
      MVAlgebra.Filter.quotientMk_mvOne, MVAlgebra.mvImp_one, MVAlgebra.one_mvImp]
    refine le_antisymm
      (MVAlgebra.Filter.principal_le_iff.mpr (MVAlgebra.Filter.subset_span _ (Or.inr rfl)))
      (MVAlgebra.Filter.span_le.mpr fun z hz ↦ ?_)
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact (MVAlgebra.Filter.principal _).mvOne_mem
    · rw [Set.mem_singleton_iff.mp hz']; exact MVAlgebra.Filter.mem_principal_self _
  (quotientEquivOfFilterEq hF_eq).trans
    (polyQuotientCongruenceEquivInter hP g.isRationalPolyhedronCube_oneset hR)

/-- Principal-filter intersection isomorphism specialized to `g` with `g.oneset = Q`. -/
noncomputable def polyQuotientPrincipalEquivInterOfOneset {n : ℕ}
    {P Q : Set (Fin n → unitInterval)} {g : FreeMVAlgebra (Fin n)}
    (hP : McNaughton.IsRationalPolyhedronCube n P) (hg : g.oneset = Q) :
    MVEquiv (MVAlgebra.Filter.principal ((polyFilter P).quotientMk g)).Quotient
      (polyFilter (P ∩ Q)).Quotient :=
  hg ▸ polyQuotientPrincipalEquivInter P g hP

/-- Every quotient of `(polyFilter P).Quotient` by a finitely generated congruence is MV-isomorphic
to `(polyFilter (P ∩ Q)).Quotient` for some rational polyhedron `Q ⊆ [0, 1]^n`. -/
theorem exists_polyQuotient_mvEquiv_inter_of_fg_congruence {n : ℕ}
    {P : Set (Fin n → unitInterval)} (hP : McNaughton.IsRationalPolyhedronCube n P)
    (S : Finset ((polyFilter P).Quotient × (polyFilter P).Quotient)) :
    ∃ Q : Set (Fin n → unitInterval), McNaughton.IsRationalPolyhedronCube n Q ∧
      Nonempty (MVEquiv (MVCongruence.span
        (S : Set ((polyFilter P).Quotient × (polyFilter P).Quotient))).toFilter.Quotient
        (polyFilter (P ∩ Q)).Quotient) := by
  classical
  let T : Finset (polyFilter P).Quotient :=
    S.biUnion fun p ↦ {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1}
  have hT_set : (T : Set (polyFilter P).Quotient) =
      ⋃ p ∈ (S : Set ((polyFilter P).Quotient × (polyFilter P).Quotient)),
        {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1} := by ext z; simp [T]
  have hspan : (MVCongruence.span
      (S : Set ((polyFilter P).Quotient × (polyFilter P).Quotient))).toFilter =
      MVAlgebra.Filter.principal (T.toList.foldr MVAlgebra.mvInf MVAlgebra.mvOne) := by
    rw [MVCongruence.toFilter_span, ← hT_set, MVAlgebra.Filter.span_finset_eq_principal_foldr_mvInf]
  obtain ⟨g, hg⟩ :=
    (polyFilter P).quotientMk_surjective (T.toList.foldr MVAlgebra.mvInf MVAlgebra.mvOne)
  refine ⟨g.oneset, g.isRationalPolyhedronCube_oneset, ⟨?_⟩⟩
  rw [← hg] at hspan
  exact (quotientEquivOfFilterEq hspan).trans (polyQuotientPrincipalEquivInter P g hP)
end QuotientCongruenceInter
end MVAlgebra.FreeMVAlgebra

/-! ### Section 4: Cabrer–Mundici Theorem 1.2 and Polyhedral Quotient Epimorphisms -/
section CabrerMundiciTheorem
namespace McNaughton
/-- Every `ℤ`-retract `P` of `[0, 1]^n` is a rational polyhedron (`P = {x | η x = x}` expressed
as a finite intersection of onesets `(η_i ↔ x_i)`). -/
theorem isRationalPolyhedronCube_of_isZRetract {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsZRetract P) : IsRationalPolyhedronCube n P := by
  classical
  obtain ⟨η, hidem, rfl⟩ := (isZRetract_iff P).mp hP
  choose f hf using fun i : Fin n ↦
    MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_surjective n (η.coords i)
  let eqTerm (i : Fin n) : MVAlgebra.FreeMVAlgebra (Fin n) :=
    MVAlgebra.mvMul (MVAlgebra.mvImp (f i) (MVAlgebra.FreeMVAlgebra.var i))
      (MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.var i) (f i))
  let F : MVAlgebra.FreeMVAlgebra (Fin n) :=
    (List.finRange n).foldr (fun i acc ↦ MVAlgebra.mvInf (eqTerm i) acc) MVAlgebra.mvOne
  have heqTerm (i : Fin n) (x : Fin n → unitInterval) : x ∈ (eqTerm i).oneset ↔ η x i = x i := by
    rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff]
    simp only [eqTerm, MVAlgebra.FreeMVAlgebra.evalCube_def, MVAlgebra.FreeMVAlgebra.eval_mvMul,
      MVAlgebra.FreeMVAlgebra.eval_mvImp, MVAlgebra.FreeMVAlgebra.eval_var]
    have hfx : MVAlgebra.FreeMVAlgebra.eval (f i) x = η x i := by
      rw [← MVAlgebra.FreeMVAlgebra.evalCube_def, ← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply,
        hf i]; rfl
    rw [hfx]; refine ⟨fun h ↦ MVAlgebra.mvLe_antisymm ?_ ?_, fun h ↦ ?_⟩
    · exact MVAlgebra.mvLe_iff_mvImp_eq_one.mpr
        (MVAlgebra.one_mvLe_iff.mp (h ▸ MVAlgebra.mvMul_le_left _ _))
    · exact MVAlgebra.mvLe_iff_mvImp_eq_one.mpr
        (MVAlgebra.one_mvLe_iff.mp (h ▸ MVAlgebra.mvMul_le_right _ _))
    · rw [h, MVAlgebra.mvImp_self, MVAlgebra.mvMul_one]
  have hF_list : ∀ (l : List (Fin n)) (x : Fin n → unitInterval),
      x ∈ (l.foldr (fun i acc ↦ MVAlgebra.mvInf (eqTerm i) acc) MVAlgebra.mvOne).oneset ↔
        ∀ i ∈ l, η x i = x i := fun l x ↦ by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, MVAlgebra.FreeMVAlgebra.oneset_mvInf, Set.mem_inter_iff, ih,
        List.forall_mem_cons, heqTerm]
  have hF : F.oneset = Set.range η := by
    ext x; rw [hF_list (List.finRange n) x]
    simp only [List.mem_finRange, true_implies, Set.mem_range]
    exact ⟨fun hx ↦ ⟨x, funext hx⟩, fun ⟨y, hy⟩ i ↦ congrFun (hy ▸ hidem y) i⟩
  exact hF ▸ F.isRationalPolyhedronCube_oneset
end McNaughton

namespace MVAlgebra.FreeMVAlgebra
/-- If `McNaughton.IsZRetract P`, then `(polyFilter P).Quotient` is a projective MV-algebra. -/
theorem isProjectiveMV_polyQuotient_of_isZRetract {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : McNaughton.IsZRetract P) : MVAlgebra.IsProjectiveMV (polyFilter P).Quotient := by
  obtain ⟨η, hidem, rfl⟩ := (McNaughton.isZRetract_iff P).mp hP
  let φ : MVHom (FreeMVAlgebra (Fin n)) (FreeMVAlgebra (Fin n)) :=
    (equivMcNaughtonFun n).symm.toMVHom.comp (η.pullbackMVHom.comp (toMcNaughtonFun n))
  have hφ_eval (f : FreeMVAlgebra (Fin n)) (x : Fin n → unitInterval) :
      evalCube (φ f) x = evalCube f (η x) := by
    rw [← toMcNaughtonFun_apply]
    change toMcNaughtonFun n
        ((equivMcNaughtonFun n).symm.toMVHom (η.pullbackMVHom (toMcNaughtonFun n f))) x = _
    rw [← equivMcNaughtonFun_apply, MVEquiv.toMVHom_apply, MVEquiv.apply_symm_apply,
      McNaughton.ZMap.pullbackMVHom_apply, toMcNaughtonFun_apply]
  have hcoker : polyFilter (Set.range η) ≤ MVAlgebra.Filter.coker φ := fun f hf ↦ by
    rw [MVAlgebra.Filter.mem_coker, eq_iff_evalCube_eq]; intro x
    rw [hφ_eval, evalCube_mvOne]; exact (mem_polyFilter_iff.mp hf) ⟨x, rfl⟩
  let σ : MVHom (polyFilter (Set.range η)).Quotient (FreeMVAlgebra (Fin n)) :=
    (polyFilter (Set.range η)).quotientLift φ hcoker
  have hret : (polyFilter (Set.range η)).quotientMkHom.comp σ =
      MVHom.id (polyFilter (Set.range η)).Quotient := by
    ext q; induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
    rw [MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply]
    change (polyFilter (Set.range η)).quotientMk (φ f) = (polyFilter (Set.range η)).quotientMk f
    rw [MVAlgebra.Filter.quotientMk_eq_iff, mem_polyFilter_iff, mem_polyFilter_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> rcases hx with ⟨y, rfl⟩ <;>
      rw [mem_oneset_iff, evalCube_def, eval_mvImp, ← evalCube_def, ← evalCube_def, hφ_eval,
        hidem y, MVAlgebra.mvImp_self]
  exact @MVAlgebra.isProjectiveMV_of_retract_free (Fin n) (polyFilter (Set.range η)).Quotient
    inferInstance (polyFilter (Set.range η)).quotientMkHom σ hret

/-- Canonical quotient MV-homomorphism `(polyFilter Q).Quotient → (polyFilter P).Quotient`
induced by `P ⊆ Q`. -/
def polyQuotientMapOfSubset {n : ℕ} {P Q : Set (Fin n → unitInterval)} (hPQ : P ⊆ Q) :
    MVHom (polyFilter Q).Quotient (polyFilter P).Quotient :=
  (polyFilter Q).quotientLift (polyFilter P).quotientMkHom fun _ hf ↦ by
    rw [MVAlgebra.Filter.mem_coker, MVAlgebra.Filter.quotientMkHom_apply,
      (polyFilter P).quotientMk_eq_one_iff]
    exact polyFilter_anti hPQ hf

@[simp, grind =] theorem polyQuotientMapOfSubset_quotientMk {n : ℕ}
    {P Q : Set (Fin n → unitInterval)} (hPQ : P ⊆ Q) (f : FreeMVAlgebra (Fin n)) :
    polyQuotientMapOfSubset hPQ ((polyFilter Q).quotientMk f) = (polyFilter P).quotientMk f := rfl

/-- The canonical quotient MV-homomorphism `polyQuotientMapOfSubset hPQ` is surjective. -/
theorem polyQuotientMapOfSubset_surjective {n : ℕ} {P Q : Set (Fin n → unitInterval)}
    (hPQ : P ⊆ Q) : Function.Surjective (polyQuotientMapOfSubset hPQ) := fun q ↦ by
  induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
  exact ⟨(polyFilter Q).quotientMk f, rfl⟩

/-- For `P ⊆ Q`, the canonical quotient homomorphism
`(polyFilter Q).Quotient → (polyFilter P).Quotient` is well-defined and surjective. -/
theorem polyQuotient_surjective_of_subset {n : ℕ} {P Q : Set (Fin n → unitInterval)}
    (hPQ : P ⊆ Q) :
    ∃ φ : MVHom (polyFilter Q).Quotient (polyFilter P).Quotient, Function.Surjective φ ∧
      ∀ f : FreeMVAlgebra (Fin n), φ ((polyFilter Q).quotientMk f) = (polyFilter P).quotientMk f :=
  ⟨polyQuotientMapOfSubset hPQ, polyQuotientMapOfSubset_surjective hPQ,
    polyQuotientMapOfSubset_quotientMk hPQ⟩
end MVAlgebra.FreeMVAlgebra

namespace MVAlgebra
/-- **Cabrer–Mundici Theorem 1.2**: a finitely generated MV-algebra `A` is projective if and
only if `A` is MV-isomorphic to `(FreeMVAlgebra.polyFilter P).Quotient` for some `ℤ`-retract
`P ⊆ [0, 1]^n`. -/
theorem isProjectiveMV_iff_mvEquiv_polyQuotient_isZRetract {A : Type*} [MVAlgebra A]
    (hfg : ∃ (n : ℕ) (π : MVHom (FreeMVAlgebra (Fin n)) A), Function.Surjective π) :
    IsProjectiveMV A ↔ ∃ (n : ℕ) (P : Set (Fin n → unitInterval)),
      McNaughton.IsZRetract P ∧ Nonempty (MVEquiv A (FreeMVAlgebra.polyFilter P).Quotient) := by
  constructor
  · intro hA
    obtain ⟨n, π, hπ⟩ := hfg; obtain ⟨σ, hπσ⟩ := hA.lift_univ (MVHom.id A) π hπ
    let ψ : MVHom (FreeMVAlgebra (Fin n)) (FreeMVAlgebra (Fin n)) := σ.comp π
    let η : McNaughton.ZMap n n :=
      ⟨fun j ↦ FreeMVAlgebra.toMcNaughtonFun n (ψ (FreeMVAlgebra.var j))⟩
    have hψ_eval (f : FreeMVAlgebra (Fin n)) (x : Fin n → unitInterval) :
        FreeMVAlgebra.evalCube (ψ f) x = FreeMVAlgebra.evalCube f (η x) := by
      have hcomp : (FreeMVAlgebra.lift x).comp ψ = FreeMVAlgebra.lift (η x) := by
        refine FreeMVAlgebra.ext_hom fun j ↦ ?_
        rw [MVHom.comp_apply, FreeMVAlgebra.lift_var]
        change FreeMVAlgebra.evalCube (ψ (FreeMVAlgebra.var j)) x = η x j
        rw [← FreeMVAlgebra.toMcNaughtonFun_apply]; rfl
      simpa only [FreeMVAlgebra.evalCube_def, FreeMVAlgebra.eval_def, MVHom.comp_apply] using
        DFunLike.congr_fun hcomp f
    have hψ_idem (f : FreeMVAlgebra (Fin n)) : ψ (ψ f) = ψ f := by
      have hid : ψ (ψ f) = σ ((π.comp σ) (π f)) := rfl
      rw [hid, hπσ, MVHom.id_apply]; rfl
    have hη_idem (x : Fin n → unitInterval) : η (η x) = η x := funext fun j ↦ by
      have h2 := hψ_eval (ψ (FreeMVAlgebra.var j)) x
      have hlhs : η (η x) j = FreeMVAlgebra.evalCube (ψ (FreeMVAlgebra.var j)) (η x) := by
        change FreeMVAlgebra.toMcNaughtonFun n (ψ (FreeMVAlgebra.var j)) (η x) = _
        rw [FreeMVAlgebra.toMcNaughtonFun_apply]
      have hrhs : η x j = FreeMVAlgebra.evalCube (ψ (FreeMVAlgebra.var j)) x := by
        change FreeMVAlgebra.toMcNaughtonFun n (ψ (FreeMVAlgebra.var j)) x = _
        rw [FreeMVAlgebra.toMcNaughtonFun_apply]
      rw [hlhs, hrhs, ← h2, hψ_idem]
    refine ⟨n, Set.range η, ⟨η, hη_idem, rfl⟩,
      ⟨(FreeMVAlgebra.quotientEquivOfSurjective π hπ ?_).symm⟩⟩
    ext f; rw [MVAlgebra.Filter.mem_coker, FreeMVAlgebra.mem_polyFilter_iff]
    have hπψ : π f = mvOne ↔ ψ f = mvOne := ⟨fun hf ↦ by change σ (π f) = mvOne; rw [hf,
      σ.map_mvOne], fun hf ↦ by
        have hpi : π (ψ f) = π f := by change (π.comp σ) (π f) = π f; rw [hπσ, MVHom.id_apply]
        rw [← hpi, hf, π.map_mvOne]⟩
    rw [hπψ, FreeMVAlgebra.eq_iff_evalCube_eq]
    simp only [FreeMVAlgebra.evalCube_mvOne, Set.range_subset_iff, FreeMVAlgebra.mem_oneset_iff]
    exact forall_congr' fun x ↦ by rw [hψ_eval]
  · rintro ⟨n, P, hP, ⟨e⟩⟩
    exact (isProjectiveMV_congr e).mpr (FreeMVAlgebra.isProjectiveMV_polyQuotient_of_isZRetract hP)
end MVAlgebra
end CabrerMundiciTheorem

/-! ### Section 5: Positive and Negative Witnesses -/
section DualityWitnesses
/-- Positive witness: `[0, 1/2]` in `[0, 1]^1` is the oneset of `¬(x₀ ⊙ x₀)`. -/
theorem McNaughton.oneset_neg_mul_var_self_eq_half :
    (MVAlgebra.mvNeg (MVAlgebra.mvMul (MVAlgebra.FreeMVAlgebra.var (0 : Fin 1))
      (MVAlgebra.FreeMVAlgebra.var (0 : Fin 1)))).oneset =
      {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2} := by
  ext x; simp only [Set.mem_ofPred_eq]
  rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, MVAlgebra.FreeMVAlgebra.evalCube_mvNeg,
    MVAlgebra.FreeMVAlgebra.evalCube_mvMul, MVAlgebra.FreeMVAlgebra.evalCube_var,
    ← Subtype.coe_inj, coe_mvNeg_icc, coe_mvMul_icc, coe_mvOne_icc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : max ((x 0 : ℝ) + (x 0 : ℝ) - 1) 0 = 0 := by linarith
    have hle : (x 0 : ℝ) + (x 0 : ℝ) - 1 ≤ 0 := hm ▸ le_max_left _ _; linarith
  · rw [max_eq_right (by linarith : (x 0 : ℝ) + (x 0 : ℝ) - 1 ≤ 0), sub_zero]

namespace MVAlgebra.FreeMVAlgebra
/-- Positive witness: reflection induces
`(polyFilter [0, 1/2]).Quotient ≃_MV (polyFilter [1/2, 1]).Quotient`. -/
theorem polyQuotient_half_mvEquiv_upper_half :
    Nonempty (MVEquiv (polyFilter {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}).Quotient
      (polyFilter {x : Fin 1 → unitInterval | 1 / 2 ≤ (x 0 : ℝ)}).Quotient) :=
  ⟨polyQuotientMVEquivOfZHomeomorph McNaughton.zHomeomorphHalfUnitInterval⟩

/-- Positive witness: the quotient MV-algebra `(polyFilter [0, 1/2]).Quotient` is projective. -/
theorem isProjectiveMV_polyQuotient_half_unitInterval :
    MVAlgebra.IsProjectiveMV (polyFilter {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}).Quotient :=
  isProjectiveMV_polyQuotient_of_isZRetract McNaughton.isZRetract_half_unitInterval

/-- Negative witness: the quotient algebras for `[0, 1/2]` and `{0, 1}` are NOT MV-isomorphic. -/
theorem not_nonempty_mvEquiv_polyQuotient_half_two_points :
    ¬ Nonempty (MVEquiv (polyFilter {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}).Quotient
      (polyFilter ({0, 1} : Set (Fin 1 → unitInterval))).Quotient) := by
  rintro ⟨e⟩
  let eHom := homUnitIntervalEquivPolyhedron
    McNaughton.isRationalPolytopeCube_half_unitInterval.isRationalPolyhedronCube
  let eHomQ := homUnitIntervalEquivPolyhedron McNaughton.isRationalPolyhedronCube_two_points
  let mapPt (x : {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}) :
      ({0, 1} : Set (Fin 1 → unitInterval)) := eHomQ ((eHom.symm x).comp e.symm.toMVHom)
  have hinj : Function.Injective mapPt := fun x₁ x₂ h ↦ eHom.symm.injective <| by
    have hcomp := eHomQ.injective h; refine MVHom.ext fun q ↦ ?_
    simpa only [MVHom.comp_apply, MVEquiv.toMVHom_apply, MVEquiv.symm_apply_apply] using
      DFunLike.congr_fun hcomp (e q)
  let pts : Fin 3 → {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}
    | 0 => ⟨0, by norm_num⟩ | 1 => ⟨fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩, by norm_num⟩
    | 2 => ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩, by norm_num⟩
  have hpts_inj : Function.Injective pts := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl |
      (exfalso; have := congrArg (fun p ↦ ((p.val 0 : unitInterval) : ℝ)) hab
       norm_num [pts] at this)
  let toFin2 (k : Fin 3) : Fin 2 := by
    classical exact if (mapPt (pts k)).val = 0 then 0 else 1
  have htoFin2_inj : Function.Injective toFin2 := fun a b hab ↦
    hpts_inj <| hinj <| Subtype.ext <| by
      rcases (mapPt (pts a)).property with ha | ha <;>
        rcases (mapPt (pts b)).property with hb | hb
      · exact ha.trans hb.symm
      · rw [Set.mem_singleton_iff] at hb; exfalso; simp [toFin2, ha, hb] at hab
      · rw [Set.mem_singleton_iff] at ha; exfalso; simp [toFin2, ha, hb] at hab
      · exact ha.trans hb.symm
  have hle := Fintype.card_le_of_injective toFin2 htoFin2_inj; simp at hle

/-- Negative witness: `(polyFilter ({0, 1} : Set (Fin 1 → unitInterval))).Quotient` is finitely
presented on a rational polyhedron, yet NOT projective. -/
theorem not_isProjectiveMV_polyQuotient_two_points :
    ¬ MVAlgebra.IsProjectiveMV (polyFilter ({0, 1} : Set (Fin 1 → unitInterval))).Quotient := by
  intro hproj
  have hfg : ∃ (n : ℕ) (π : MVHom (FreeMVAlgebra (Fin n))
      (polyFilter ({0, 1} : Set (Fin 1 → unitInterval))).Quotient), Function.Surjective π :=
    ⟨1, (polyFilter _).quotientMkHom, (polyFilter _).quotientMkHom_surjective⟩
  obtain ⟨n, Q, hQ_ret, ⟨e⟩⟩ :=
    (MVAlgebra.isProjectiveMV_iff_mvEquiv_polyQuotient_isZRetract hfg).mp hproj
  have hQ_poly := McNaughton.isRationalPolyhedronCube_of_isZRetract hQ_ret
  obtain ⟨z⟩ := (polyQuotient_mvEquiv_iff_nonempty_zHomeomorph
    McNaughton.isRationalPolyhedronCube_two_points hQ_poly).mp ⟨e⟩
  exact McNaughton.not_isZRetract_two_points (hQ_ret.of_zHomeomorph z.symm)
end MVAlgebra.FreeMVAlgebra
end DualityWitnesses
