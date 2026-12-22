module

public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import PaperLib.RingTheory.GradedResolution.BettiSplitting
import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Linear Resolutions, Linear Quotients, and Quasi-Linearity

Over a field `k` and finite variable type `V`, this module develops the homological and
combinatorial theory of linear graded resolutions, ideals with linear quotients, and quasi-linear
monomial ideals:

1. **Linear resolutions and total Betti numbers**: `TauCeti.IsLinearResolution`, equivalence with
   a `d`-linear graded projective resolution (`isLinearResolution_iff_exists_isShiftLinear`),
   total Betti numbers `TauCeti.totalBetti`, and projective-dimension / regularity laws.
2. **Single-degree generation, linear quotients, and quasi-linearity**:
   `MvPolynomial.IsGeneratedInSingleDegree`, `MvPolynomial.HasLinearQuotientsSeq`,
   `MvPolynomial.HasLinearQuotients`, `MvPolynomial.hasLinearQuotients_of_monomialList`, and
   `MvPolynomial.IsQuasiLinear`.
3. **Herzog–Hibi theorem**: equigenerated monomial ideals with linear quotients have a `d`-linear
   resolution with explicit binomial Betti numbers `∑ j, (S j).card.choose i`
   (`TauCeti.herzog_hibi_linearQuotients`, `TauCeti.isLinearResolution_of_hasLinearQuotients`).
4. **Lu's theorem**: equigenerated monomial ideals with a `d`-linear resolution are quasi-linear
   (`TauCeti.isQuasiLinear_of_isLinearResolution`, `TauCeti.isQuasiLinear_of_hasLinearQuotients`).
5. **Positive and negative/sharpness witnesses over `ℚ`**: `(X 0 * X 1, X 1 * X 2)` in `Fin 3`
   and `(X 0 * X 1, X 2 * X 3)` in `Fin 4`.

## Main declarations

* `TauCeti.IsLinearResolution`, `TauCeti.isLinearResolution_def`,
  `TauCeti.isLinearResolution_iff`, `TauCeti.isLinearResolution_of_iso`,
  `TauCeti.isLinearResolution_shiftObj_iff`, `TauCeti.isLinearResolution_iff_exists_isShiftLinear`,
  `TauCeti.totalBetti`, `TauCeti.totalBetti_def`, `TauCeti.totalBetti_eq_sum`,
  `TauCeti.polyBetti_eq_zero_of_totalBetti_eq_zero`,
  `TauCeti.totalBetti_eq_polyBetti_of_isLinearResolution`, `TauCeti.polyPd_eq_iff_totalBetti`,
  `TauCeti.polyReg_eq_of_isLinearResolution`.
* `MvPolynomial.IsGeneratedInSingleDegree`, `MvPolynomial.isGeneratedInSingleDegree_def`,
  `MvPolynomial.isGeneratedInSingleDegree_iff`,
  `MvPolynomial.minimalMonomialExponents_eq_of_span_same_degree`,
  `MvPolynomial.HasLinearQuotientsSeq`, `MvPolynomial.hasLinearQuotientsSeq_def`,
  `MvPolynomial.hasLinearQuotientsSeq_iff`, `MvPolynomial.HasLinearQuotients`,
  `MvPolynomial.hasLinearQuotients_def`, `MvPolynomial.hasLinearQuotients_iff`,
  `MvPolynomial.hasLinearQuotientsSeq_of_monomialList`,
  `MvPolynomial.hasLinearQuotients_of_monomialList`, `MvPolynomial.IsQuasiLinear`,
  `MvPolynomial.isQuasiLinear_def`, `MvPolynomial.isQuasiLinear_iff`.
* `TauCeti.herzog_hibi_linearQuotients`, `TauCeti.isLinearResolution_of_hasLinearQuotients`,
  `TauCeti.isQuasiLinear_of_isLinearResolution`, `TauCeti.isQuasiLinear_of_hasLinearQuotients`.
* `TauCeti.witness_linearQuotients_finThree_rat`, `TauCeti.witness_not_quasiLinear_finFour_rat`.

## References

* Jiawen Shan, Dancheng Lu, *Regularity of powers of path ideals of line graphs*,
  arXiv:2305.00670 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

/-! ### 1. Linear resolutions and total Betti numbers -/

namespace TauCeti

section LinearResolutionAndTotalBetti

open CategoryTheory CategoryTheory.Abelian

universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- A graded `MvPolynomial V k`-module `M` has a **`d`-linear resolution** (`d : ℤ`) when all its
graded Betti numbers `polyBetti M i j` vanish off the `d`-strand `j = d + i`. -/
@[expose] def IsLinearResolution (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (d : ℤ) : Prop :=
  ∀ (i : ℕ) (j : ℤ), j ≠ d + i → polyBetti M i j = 0

/-- Definitional formula for `TauCeti.IsLinearResolution`. -/
theorem isLinearResolution_def (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (d : ℤ) :
    IsLinearResolution M d = ∀ (i : ℕ) (j : ℤ), j ≠ d + i → polyBetti M i j = 0 := rfl

/-- Characterization of `TauCeti.IsLinearResolution` via off-strand Betti vanishing. -/
@[grind =]
theorem isLinearResolution_iff (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (d : ℤ) :
    IsLinearResolution M d ↔ ∀ (i : ℕ) (j : ℤ), j ≠ d + i → polyBetti M i j = 0 := Iff.rfl

/-- Having a `d`-linear resolution is invariant under isomorphism in `GradedModuleCat`. -/
theorem isLinearResolution_of_iso {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (e : M ≅ N) {d : ℤ} (h : IsLinearResolution M d) : IsLinearResolution N d := fun i j hij ↦ by
  rw [← polyBetti_of_iso e i j]; exact h i j hij

/-- Shifting `M` by `c` translates linearity from `d - c` to `d`. -/
@[simp]
theorem isLinearResolution_shiftObj_iff
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (c d : ℤ) :
    IsLinearResolution (M.shiftObj c) d ↔ IsLinearResolution M (d - c) := by
  simp only [isLinearResolution_iff, polyBetti_shiftObj]
  exact ⟨fun h i j hij ↦ by simpa [add_sub_cancel] using h i (j + c) (by omega),
    fun h i j hij ↦ h i (j - c) (by omega)⟩

/-- A finitely generated graded `MvPolynomial V k`-module has a `d`-linear resolution if and only
if it admits a `d`-linear graded projective resolution. -/
theorem isLinearResolution_iff_exists_isShiftLinear [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (d : ℤ) :
    IsLinearResolution M d ↔
      ∃ r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading,
        r.IsShiftLinear d := by
  classical
  constructor
  · intro hlin
    obtain ⟨I, _, deg, r, hr, hiso⟩ := exists_minimal_free_resolution M
    refine ⟨r, (GradedProjectiveResolution.isShiftLinear_iff (d₀ := d)).mpr fun n ↦ ?_⟩
    have hdeg : ∀ idx : I n, deg n idx = d + n := fun idx ↦ by
      by_contra hne
      have hcard := polyBetti_eq_card_of_minimal_free hr (hiso n).some (deg n idx)
      rw [hlin n (deg n idx) hne] at hcard
      have hmem : idx ∈ Finset.univ.filter (fun i : I n ↦ deg n i = deg n idx) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ idx, rfl⟩
      exact (Finset.card_pos.mpr ⟨idx, hmem⟩).ne' hcard.symm
    rw [InternalGrading.isGeneratedInDegree_iff]; intro x
    let e := (hiso n).some
    have hspan : ∀ y : GradedModuleCat.free (mvPolynomialGrade V k) (deg n),
        e.inv.hom y ∈ Submodule.span (MvPolynomial V k) ((r.grading n).piece (d + n) : Set _) := by
      intro y; induction y using DirectSum.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
      | of idx a =>
          rw [show DirectSum.of (fun _ : I n ↦ MvPolynomial V k) idx a =
              a • GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := deg n) idx by
            rw [GradedModuleCat.freeGenerator_eq_lof, ← map_smul]; simp [DirectSum.lof_eq_of],
            map_smul]
          exact Submodule.smul_mem _ a (Submodule.subset_span (hdeg idx ▸ GradedModuleCat.map_mem
            e.inv (GradedModuleCat.freeGenerator_mem_free_piece idx)))
    have hx := hspan (e.hom.hom x)
    have heqx : e.inv.hom (e.hom.hom x) = x :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom e.hom_inv_id) x
    rwa [heqx] at hx
  · rintro ⟨r, hr⟩ i j hij
    have hsub : Subsingleton (Ext.{u} M ((mvPolynomialResidueObj V k).shiftObj j) i) :=
      hr.subsingleton_ext_shiftObj_of_ne (fun _ hq ↦ mvPolynomialResidueObj_piece_eq_bot V k hq)
        i j hij
    let eqv := extLinearEquivOfIso k (Iso.refl M)
      ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).app (mvPolynomialResidueObj V k)) i
    have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
        (mvPolynomialResidueObj V k) i j) := ⟨fun a b ↦ eqv.injective (hsub.elim _ _)⟩
    exact Module.finrank_zero_of_subsingleton

/-- The `i`-th total Betti number `β_i(M) = ∑_j β_{i, j}(M)` of a finitely generated graded
`MvPolynomial V k`-module `M`. -/
@[expose] noncomputable def totalBetti [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.image Prod.snd (polyBettiSeries M).coeff.support, polyBetti M i j

/-- Definitional formula for `TauCeti.totalBetti`. -/
theorem totalBetti_def [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) :
    totalBetti M i =
      ∑ j ∈ Finset.image Prod.snd (polyBettiSeries M).coeff.support, polyBetti M i j := rfl

private lemma polyBetti_eq_zero_of_notMem_snd_support [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (i : ℕ) {j : ℤ} (hj : j ∉ Finset.image Prod.snd (polyBettiSeries M).coeff.support) :
    polyBetti M i j = 0 := by
  by_contra hne
  have hmem : ((i : ℤ), j) ∈ (polyBettiSeries M).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff]; simpa using hne
  exact hj (Finset.mem_image.mpr ⟨((i : ℤ), j), hmem, rfl⟩)

/-- `totalBetti M i` equals `∑ j ∈ s, polyBetti M i j` for any `s : Finset ℤ` containing all
degrees `j` with `polyBetti M i j ≠ 0`. -/
theorem totalBetti_eq_sum [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) {s : Finset ℤ}
    (hs : ∀ j : ℤ, polyBetti M i j ≠ 0 → j ∈ s) :
    totalBetti M i = ∑ j ∈ s, polyBetti M i j := by
  classical
  let supp := Finset.image Prod.snd (polyBettiSeries M).coeff.support
  rw [totalBetti_def]
  exact (Finset.sum_subset (Finset.subset_union_left (s₁ := supp) (s₂ := s))
      fun j _ hj ↦ polyBetti_eq_zero_of_notMem_snd_support M i hj).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := supp) (s₂ := s))
      fun j _ hj ↦ by_contra fun hne ↦ hj (hs j hne)).symm

/-- Vanishing of `totalBetti M i` implies vanishing of `polyBetti M i j` for every `j : ℤ`. -/
theorem polyBetti_eq_zero_of_totalBetti_eq_zero [Finite V]
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    {i : ℕ} (h : totalBetti M i = 0) (j : ℤ) : polyBetti M i j = 0 := by
  by_cases hj : j ∈ Finset.image Prod.snd (polyBettiSeries M).coeff.support
  · exact Finset.sum_eq_zero_iff.mp h j hj
  · exact polyBetti_eq_zero_of_notMem_snd_support M i hj

/-- For a module with a `d`-linear resolution, `totalBetti M i = polyBetti M i (d + i)`. -/
theorem totalBetti_eq_polyBetti_of_isLinearResolution [Finite V]
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    {d : ℤ} (h : IsLinearResolution M d) (i : ℕ) :
    totalBetti M i = polyBetti M i (d + i) := by
  rw [totalBetti_eq_sum M i (s := {d + i})
      fun j hj ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦ hj (h i j hne)),
    Finset.sum_singleton]

/-- Characterization of `polyPd M = p` in terms of `totalBetti`: `totalBetti M p ≠ 0` and
`totalBetti M i = 0` for all `i > p`. -/
theorem polyPd_eq_iff_totalBetti [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (p : ℕ) :
    polyPd M = (p : WithBot ℕ) ↔ totalBetti M p ≠ 0 ∧ ∀ i > p, totalBetti M i = 0 := by
  refine ⟨fun hp ↦ ⟨fun h0 ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hpne, hgt⟩ ↦ ?_⟩
  · have hpj : ∀ j : ℤ, polyBetti M p j = 0 := polyBetti_eq_zero_of_totalBetti_eq_zero h0
    cases p with
    | zero =>
        have hreg : polyReg M = ⊥ := by
          rw [← le_bot_iff, polyReg_le_withBot_iff]
          rintro (_ | m) j _
          · exact hpj j
          · exact (polyPd_le_iff M 0).mp hp.le (m + 1) (Nat.succ_pos m) j
        exact WithBot.coe_ne_bot
          (hp.symm.trans ((polyPd_eq_bot_iff M).mpr ((polyReg_eq_bot_iff M).mp hreg)))
    | succ m =>
        have hle : polyPd M ≤ (m : WithBot ℕ) := (polyPd_le_iff M m).mpr fun i hi j ↦ by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
          · exact hpj j
          · exact (polyPd_le_iff M (m + 1)).mp hp.le i hgt j
        rw [hp] at hle; exact Nat.not_succ_le_self m (WithBot.coe_le_coe.mp hle)
  · rw [totalBetti_def]
    exact Finset.sum_eq_zero fun j _ ↦ (polyPd_le_iff M p).mp hp.le i hi j
  · have hex : ∃ j : ℤ, polyBetti M p j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hpne (by rw [totalBetti_def]; exact Finset.sum_eq_zero fun j _ ↦ hall j)
    obtain ⟨j, hj⟩ := hex
    exact le_antisymm
      ((polyPd_le_iff M p).mpr fun i hi j' ↦ polyBetti_eq_zero_of_totalBetti_eq_zero (hgt i hi) j')
      (le_polyPd_of_polyBetti_ne_zero hj)

/-- A nontrivial finitely generated graded module with a `d`-linear resolution has regularity
`polyReg M = d`. -/
theorem polyReg_eq_of_isLinearResolution [Finite V]
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    [Nontrivial M] {d : ℤ} (h : IsLinearResolution M d) :
    polyReg M = (d : WithBot ℤ) := by
  refine le_antisymm ((polyReg_le_iff M d).mpr fun i j hij ↦ h i j (by omega)) ?_
  have hneBot : polyReg M ≠ ⊥ := fun hbot ↦ not_subsingleton M ((polyReg_eq_bot_iff M).mp hbot)
  have hex : ∃ (i : ℕ) (j : ℤ), polyBetti M i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hneBot (le_bot_iff.mp ((polyReg_le_withBot_iff M ⊥).mpr fun i j _ ↦ hall i j))
  obtain ⟨i, j, hij⟩ := hex
  have hji : j = d + i := by_contra fun hne ↦ hij (h i j hne)
  simpa [hji] using le_polyReg_of_polyBetti_ne_zero hij

end LinearResolutionAndTotalBetti

end TauCeti

/-! ### 2. Single-degree generation, linear quotients, and quasi-linearity -/

namespace MvPolynomial

section MonomialIdealPredicates

variable {V R : Type*} [CommSemiring R]

/-- A monomial ideal `I` of `MvPolynomial V R` is **generated in single degree `d`** if every
minimal monomial exponent of `I` has total degree `d`. -/
@[expose] def IsGeneratedInSingleDegree (I : Ideal (MvPolynomial V R)) (d : ℕ) : Prop :=
  IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.degree = d

/-- Definitional formula for `MvPolynomial.IsGeneratedInSingleDegree`. -/
theorem isGeneratedInSingleDegree_def (I : Ideal (MvPolynomial V R)) (d : ℕ) :
    IsGeneratedInSingleDegree I d =
      (IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.degree = d) := rfl

/-- Characterization of `MvPolynomial.IsGeneratedInSingleDegree`. -/
@[simp, grind =]
theorem isGeneratedInSingleDegree_iff (I : Ideal (MvPolynomial V R)) (d : ℕ) :
    IsGeneratedInSingleDegree I d ↔
      IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.degree = d := Iff.rfl

/-- Over `[Nontrivial R]`, if `I` is spanned by monic monomials with exponents in `B` all having
the same degree `d`, then `minimalMonomialExponents I = B`. -/
theorem minimalMonomialExponents_eq_of_span_same_degree [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} {B : Set (V →₀ ℕ)} {d : ℕ}
    (hI : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' B))
    (hdeg : ∀ α ∈ B, α.degree = d) : minimalMonomialExponents I = B := by
  have hmon : IsMonomialIdeal I := hI ▸ isMonomialIdeal_span_monomial_image B
  symm; refine (hmon.eq_minimalMonomialExponents_iff).mpr ⟨fun α hα β hβ hne hle ↦ ?_, hI⟩
  obtain ⟨δ, hδ⟩ := exists_add_of_le hle
  have hdegδ : δ.degree = 0 := by
    have hsum := congrArg Finsupp.degree hδ
    rw [map_add, hdeg α hα, hdeg β hβ] at hsum; omega
  have hδ0 : δ = 0 := (Finsupp.degree_eq_zero_iff δ).mp hdegδ
  rw [hδ0, add_zero] at hδ; exact hne hδ.symm

/-- A monomial ideal `I` of `MvPolynomial V R` **has linear quotients along `(f, S)`** if `f`
injectively enumerates `minimalMonomialExponents I` and each prefix colon
`(monomial (f i) 1 | i < j) : (monomial (f j) 1)` equals `coordVarIdeal R (S j : Set V)`. -/
@[expose] def HasLinearQuotientsSeq {q : ℕ} (I : Ideal (MvPolynomial V R))
    (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V) : Prop :=
  IsMonomialIdeal I ∧ Function.Injective f ∧ Set.range f = minimalMonomialExponents I ∧
    ∀ j : Fin q,
      (Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
          ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) =
        coordVarIdeal R (S j : Set V)

/-- Definitional formula for `MvPolynomial.HasLinearQuotientsSeq`. -/
theorem hasLinearQuotientsSeq_def {q : ℕ} (I : Ideal (MvPolynomial V R))
    (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V) :
    HasLinearQuotientsSeq I f S =
      (IsMonomialIdeal I ∧ Function.Injective f ∧ Set.range f = minimalMonomialExponents I ∧
        ∀ j : Fin q,
          (Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
              ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) =
            coordVarIdeal R (S j : Set V)) := rfl

/-- Characterization of `MvPolynomial.HasLinearQuotientsSeq`. -/
@[simp, grind =]
theorem hasLinearQuotientsSeq_iff {q : ℕ} (I : Ideal (MvPolynomial V R))
    (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V) :
    HasLinearQuotientsSeq I f S ↔
      IsMonomialIdeal I ∧ Function.Injective f ∧ Set.range f = minimalMonomialExponents I ∧
        ∀ j : Fin q,
          (Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
              ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) =
            coordVarIdeal R (S j : Set V) := Iff.rfl

/-- A monomial ideal `I` of `MvPolynomial V R` **has linear quotients** if it admits some
linear-quotients ordering `(f, S)`. -/
@[expose] def HasLinearQuotients (I : Ideal (MvPolynomial V R)) : Prop :=
  ∃ (q : ℕ) (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V), HasLinearQuotientsSeq I f S

/-- Definitional formula for `MvPolynomial.HasLinearQuotients`. -/
theorem hasLinearQuotients_def (I : Ideal (MvPolynomial V R)) :
    HasLinearQuotients I =
      ∃ (q : ℕ) (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V),
        HasLinearQuotientsSeq I f S := rfl

/-- Characterization of `MvPolynomial.HasLinearQuotients`. -/
@[simp, grind =]
theorem hasLinearQuotients_iff (I : Ideal (MvPolynomial V R)) :
    HasLinearQuotients I ↔
      ∃ (q : ℕ) (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V),
        HasLinearQuotientsSeq I f S := Iff.rfl

/-- Any linear-quotients sequence witness gives `HasLinearQuotients I`. -/
theorem HasLinearQuotientsSeq.hasLinearQuotients {q : ℕ} {I : Ideal (MvPolynomial V R)}
    {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V} (h : HasLinearQuotientsSeq I f S) :
    HasLinearQuotients I := ⟨q, f, S, h⟩

/-- Over `[Nontrivial R]`, any list `f : Fin q → V →₀ ℕ` of constant degree `d` spanning `I` whose
prefix colons equal `coordVarIdeal R (S j : Set V)` satisfies `HasLinearQuotientsSeq I f S`. -/
theorem hasLinearQuotientsSeq_of_monomialList [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V) {d : ℕ}
    (hI : I = Ideal.span (Set.range fun j : Fin q ↦ monomial (f j) (1 : R)))
    (hdeg : ∀ j : Fin q, (f j).degree = d)
    (hcol : ∀ j : Fin q,
      (Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
          ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) =
        coordVarIdeal R (S j : Set V)) : HasLinearQuotientsSeq I f S := by
  have hI' : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' Set.range f) := by
    rw [hI, ← Set.range_comp]; rfl
  have hmon : IsMonomialIdeal I := hI' ▸ isMonomialIdeal_span_monomial_image (Set.range f)
  have hrange : Set.range f = minimalMonomialExponents I :=
    (minimalMonomialExponents_eq_of_span_same_degree hI'
      (by rintro _ ⟨j, rfl⟩; exact hdeg j)).symm
  have hlt_ne : ∀ {a b : Fin q}, a < b → f a ≠ f b := fun {a b} hab heq ↦ by
    have h1 : (1 : MvPolynomial V R) ∈ coordVarIdeal R (S b : Set V) := by
      rw [← hcol b, Submodule.mem_colon_singleton, smul_eq_mul, one_mul, ← heq]
      exact Ideal.subset_span ⟨a, hab, rfl⟩
    rw [mem_coordVarIdeal_iff] at h1
    have h0 : (0 : V →₀ ℕ) ∈ (1 : MvPolynomial V R).support := by
      classical rw [one_def, support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self 0
    obtain ⟨_, _, hv⟩ := h1 0 h0; exact hv rfl
  have hinj : Function.Injective f := fun i j hij ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_ne h hij
    · exact hlt_ne h hij.symm
  exact ⟨hmon, hinj, hrange, hcol⟩

/-- Over `[Nontrivial R]`, any list `f : Fin q → V →₀ ℕ` of constant degree `d` spanning `I` with
prefix colons `coordVarIdeal R (S j : Set V)` witnesses `HasLinearQuotients I`. -/
theorem hasLinearQuotients_of_monomialList [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} (f : Fin q → V →₀ ℕ) (S : Fin q → Finset V) {d : ℕ}
    (hI : I = Ideal.span (Set.range fun j : Fin q ↦ monomial (f j) (1 : R)))
    (hdeg : ∀ j : Fin q, (f j).degree = d)
    (hcol : ∀ j : Fin q,
      (Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
          ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) =
        coordVarIdeal R (S j : Set V)) : HasLinearQuotients I :=
  ⟨q, f, S, hasLinearQuotientsSeq_of_monomialList f S hI hdeg hcol⟩

/-- A monomial ideal `I` of `MvPolynomial V R` is **quasi-linear** if it is generated in a single
degree `d` and deleting any minimal generator `monomial α 1` yields a colon ideal generated by
variables: `(monomial β 1 | β ∈ minimalMonomialExponents I \ {α}) : (monomial α 1) = (S)`. -/
@[expose] def IsQuasiLinear (I : Ideal (MvPolynomial V R)) : Prop :=
  IsMonomialIdeal I ∧ (∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
    ∀ α ∈ minimalMonomialExponents I, ∃ S : Set V,
      (Ideal.span {monomial β (1 : R) | β ∈ minimalMonomialExponents I \ {α}}).colon
          ({monomial α (1 : R)} : Set (MvPolynomial V R)) =
        coordVarIdeal R S

/-- Definitional formula for `MvPolynomial.IsQuasiLinear`. -/
theorem isQuasiLinear_def (I : Ideal (MvPolynomial V R)) :
    IsQuasiLinear I =
      (IsMonomialIdeal I ∧ (∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
        ∀ α ∈ minimalMonomialExponents I, ∃ S : Set V,
          (Ideal.span {monomial β (1 : R) | β ∈ minimalMonomialExponents I \ {α}}).colon
              ({monomial α (1 : R)} : Set (MvPolynomial V R)) =
            coordVarIdeal R S) := rfl

/-- Characterization of `MvPolynomial.IsQuasiLinear`. -/
@[simp, grind =]
theorem isQuasiLinear_iff (I : Ideal (MvPolynomial V R)) :
    IsQuasiLinear I ↔
      IsMonomialIdeal I ∧ (∃ d : ℕ, IsGeneratedInSingleDegree I d) ∧
        ∀ α ∈ minimalMonomialExponents I, ∃ S : Set V,
          (Ideal.span {monomial β (1 : R) | β ∈ minimalMonomialExponents I \ {α}}).colon
              ({monomial α (1 : R)} : Set (MvPolynomial V R)) =
            coordVarIdeal R S := Iff.rfl

end MonomialIdealPredicates

end MvPolynomial

/-! ### 3. Herzog–Hibi theorem for equigenerated ideals with linear quotients -/

namespace TauCeti

section HerzogHibi

open CategoryTheory CategoryTheory.Abelian

universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

private lemma span_monomial_le_idealOfVars_of_pos {W : Type*} {B : Set (W →₀ ℕ)}
    (hpos : ∀ α ∈ B, 1 ≤ α.degree) :
    Ideal.span ((fun α : W →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' B) ≤ idealOfVars W k := by
  classical
  rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
  change MvPolynomial.monomial α (1 : k) ∈ MvPolynomial.idealOfVars W k
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_eq,
    MvPolynomial.coeff_monomial, ite_eq_right_iff]
  intro h0; have := hpos α hα; rw [← h0, map_zero] at this; omega

private noncomputable def quotientIdealObjIsoOfEq {W : Type u} {I J : Ideal (MvPolynomial W k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade W k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade W k)) (h : I = J) :
    quotientIdealObj W k I hI ≅ quotientIdealObj W k J hJ :=
  eqToIso (by subst h; rfl)

private noncomputable def quotientBotIsoRegular' {W : Type u}
    {K : Ideal (MvPolynomial W k)} (hK : K.IsHomogeneous (mvPolynomialGrade W k))
    (hKbot : K = ⊥) :
    quotientIdealObj W k K hK ≅ GradedModuleCat.regular (𝒜 := mvPolynomialGrade W k) :=
  let e := RingEquiv.quotientBot (MvPolynomial W k)
  let eqv := Ideal.quotientEquivAlgOfEq k hKbot
  GradedModuleCat.isoMk
    { toFun := fun x ↦ e (eqv x)
      invFun := fun a ↦ eqv.symm (e.symm a)
      left_inv := fun x ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
        change e (eqv (Ideal.Quotient.mk K (r * a))) = r * e (eqv (Ideal.Quotient.mk K a))
        rw [map_mul, map_mul]; rfl } fun _ x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
    change Ideal.Quotient.mk K a ∈ (quotientIdealObj W k K hK).grading.piece _ ↔
      e (eqv (Ideal.Quotient.mk K a)) ∈ _
    have hev : e (eqv (Ideal.Quotient.mk K a)) = a := by
      change e (Ideal.Quotient.mk ⊥ a) = a; rfl
    rw [hev, mem_quotientIdealGrading_piece_iff, InternalGrading.ofDecomposition_piece]
    refine ⟨fun ⟨b, hb, hmk⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hsub : b - a = 0 := (Submodule.mem_bot (R := MvPolynomial W k)).mp
      (hKbot ▸ Ideal.Quotient.eq.mp hmk)
    simpa [← sub_eq_zero.mp hsub] using hb

private lemma polyBetti_quotientIdealObj_coordVarIdeal (S : Finset V) (i : ℕ) (a : ℤ) :
    polyBetti (quotientIdealObj V k (MvPolynomial.coordVarIdeal k (S : Set V))
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_coordVarIdeal k (S : Set V)))) i a =
      if a = (i : ℤ) then S.card.choose i else 0 := by
  classical
  let l : List V := S.toList
  let d : Fin l.length → ℕ := fun _ ↦ 1
  let u : Fin l.length → MvPolynomial V k := fun m ↦ MvPolynomial.X (l.get m)
  have hu : ∀ m, u m ∈ mvPolynomialGrade V k (d m : ℕ) :=
    fun m ↦ X_mem_mvPolynomialGrade_one V k (l.get m)
  have hofFn : List.ofFn u = l.map (MvPolynomial.X (R := k)) :=
    List.ext_getElem (by simp) fun idx _ _ ↦ by simp [u]
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial V k) (List.ofFn u) :=
    hofFn ▸ MvPolynomial.isWeaklyRegular_map_X l (Finset.nodup_toList S)
  have hspan : Ideal.span (Set.range u) = MvPolynomial.coordVarIdeal k (S : Set V) := by
    rw [MvPolynomial.coordVarIdeal_def]; congr 1; ext f
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, u]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨l.get m, (Finset.mem_toList).mp (List.get_mem l m), hm⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_toList).mpr hv)
    exact ⟨⟨m, hm⟩, congrArg MvPolynomial.X hget⟩
  have hIhom := isHomogeneous_span_range_of_mem_mvPolynomialGrade hu
  rw [← polyBetti_of_iso (quotientIdealObjIsoOfEq hIhom _ hspan) i a,
    polyBetti_quotientIdealObj_of_isWeaklyRegular (fun _ ↦ le_rfl) hu hreg hIhom i a]
  have hsum : ∀ s : Set.powersetCard (Fin l.length) i,
      (∑ m ∈ s.val, (d m : ℤ)) = (i : ℤ) := fun s ↦ by
    simp [d, Finset.sum_const, Set.powersetCard.card_eq]
  by_cases hai : a = (i : ℤ)
  · split_ifs
    rw [show (Finset.univ.filter fun s : Set.powersetCard (Fin l.length) i ↦
          (∑ m ∈ s.val, (d m : ℤ)) = a) = Finset.univ from
        Finset.filter_true_of_mem fun s _ ↦ (hsum s).trans hai.symm,
      Finset.card_univ, fintype_card_powersetCard_fin, Finset.length_toList]
  · split_ifs
    rw [show (Finset.univ.filter fun s : Set.powersetCard (Fin l.length) i ↦
          (∑ m ∈ s.val, (d m : ℤ)) = a) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun s _ hs ↦ hai (hs.symm.trans (hsum s)),
      Finset.card_empty]

private noncomputable def prefixIdeal {q : ℕ} (f : Fin q → V →₀ ℕ) (m : ℕ) :
    Ideal (MvPolynomial V k) :=
  Ideal.span ((fun i : Fin q ↦ MvPolynomial.monomial (f i) (1 : k)) '' {i : Fin q | (i : ℕ) < m})

private lemma prefixIdeal_isMonomialIdeal {q : ℕ} (f : Fin q → V →₀ ℕ) (m : ℕ) :
    MvPolynomial.IsMonomialIdeal (prefixIdeal (k := k) f m) := by
  have h : prefixIdeal (k := k) f m = Ideal.span ((fun α : V →₀ ℕ ↦
      MvPolynomial.monomial α (1 : k)) '' (f '' {i : Fin q | (i : ℕ) < m})) := by
    rw [prefixIdeal, Set.image_image]
  exact h ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma prefixIdeal_succ {q : ℕ} (f : Fin q → V →₀ ℕ) {m : ℕ} (hm : m < q) :
    prefixIdeal (k := k) f (m + 1) =
      prefixIdeal (k := k) f m ⊔ Ideal.span {MvPolynomial.monomial (f ⟨m, hm⟩) (1 : k)} := by
  have hset : ((fun i : Fin q ↦ MvPolynomial.monomial (f i) (1 : k)) ''
        {i : Fin q | (i : ℕ) < m + 1}) =
      ((fun i : Fin q ↦ MvPolynomial.monomial (f i) (1 : k)) '' {i : Fin q | (i : ℕ) < m}) ∪
        {MvPolynomial.monomial (f ⟨m, hm⟩) (1 : k)} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨i, hi, h⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, h⟩)
      (fun h ↦ ⟨⟨m, hm⟩, Nat.lt_succ_self m, h.symm⟩)⟩
    rintro ⟨i, hi, rfl⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr (congrArg (fun idx : Fin q ↦ MvPolynomial.monomial (f idx) (1 : k)) (Fin.ext h))
  rw [prefixIdeal, hset, Ideal.span_union, prefixIdeal]

private lemma prefixIdeal_eq_top_of_hasLinearQuotientsSeq {q : ℕ}
    {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : MvPolynomial.HasLinearQuotientsSeq I f S) : prefixIdeal (k := k) f q = I := by
  have hset : (fun i : Fin q ↦ MvPolynomial.monomial (f i) (1 : k)) ''
      {i : Fin q | (i : ℕ) < q} =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        MvPolynomial.minimalMonomialExponents I := by
    rw [show {i : Fin q | (i : ℕ) < q} = Set.univ from Set.eq_univ_of_forall fun i ↦ i.isLt,
      Set.image_univ, ← hlq.2.2.1]; ext p; simp
  rw [prefixIdeal, hset, ← hlq.1.eq_span_minimalMonomialExponents]

private lemma polyBetti_quotientIdealObj_prefixIdeal_ind [Finite V] {q : ℕ}
    {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : MvPolynomial.HasLinearQuotientsSeq I f S) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ j, (f j).degree = d) :
    ∀ m (hm : m ≤ q),
      (∀ b : ℤ, polyBetti (quotientIdealObj V k (prefixIdeal (k := k) f m)
          (isHomogeneous_ideal_of_isMonomialIdeal V k (prefixIdeal_isMonomialIdeal f m)))
          0 b = if b = 0 then 1 else 0) ∧
      (∀ (n : ℕ) (b : ℤ), polyBetti (quotientIdealObj V k (prefixIdeal (k := k) f m)
          (isHomogeneous_ideal_of_isMonomialIdeal V k (prefixIdeal_isMonomialIdeal f m)))
          (n + 1) b =
          if b = (d : ℤ) + n then
            ∑ j : Fin m, (S ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).card.choose n
          else 0) := by
  intro m; induction m with
  | zero =>
      intro _
      have hiso := quotientBotIsoRegular' (k := k)
        (isHomogeneous_ideal_of_isMonomialIdeal V k (prefixIdeal_isMonomialIdeal f 0))
        (by simp [prefixIdeal])
      exact ⟨fun b ↦ by rw [polyBetti_of_iso hiso, polyBetti_regular]; simp,
        fun n b ↦ by rw [polyBetti_of_iso hiso, polyBetti_regular]; simp⟩
  | succ m ih =>
      intro hmq; obtain ⟨ih0, ihS⟩ := ih (Nat.le_of_succ_le hmq)
      let j : Fin q := ⟨m, hmq⟩; let u : MvPolynomial V k := MvPolynomial.monomial (f j) (1 : k)
      have hu : u ∈ mvPolynomialGrade V k (d : ℤ) := by
        simpa [hdeg j] using monomial_mem_mvPolynomialGrade V k (f j) (1 : k)
      let Im := prefixIdeal (k := k) f m
      let hIm := isHomogeneous_ideal_of_isMonomialIdeal V k (prefixIdeal_isMonomialIdeal f m)
      let Im1 := prefixIdeal (k := k) f (m + 1)
      let hIm1 := isHomogeneous_ideal_of_isMonomialIdeal V k (prefixIdeal_isMonomialIdeal f (m + 1))
      let SC := colonShortComplex hu hIm
      have hSC : SC.ShortExact := colonShortComplex_shortExact hu hIm
      have hcol : Im.colon ({u} : Set (MvPolynomial V k)) =
          MvPolynomial.coordVarIdeal k (S j : Set V) := by
        rw [show Im = prefixIdeal (k := k) f j.val from rfl, prefixIdeal,
          show ((fun i : Fin q ↦ MvPolynomial.monomial (f i) (1 : k)) ''
            {i : Fin q | (i : ℕ) < j.val}) =
            {MvPolynomial.monomial (f i) (1 : k) | (i : Fin q) (_ : i < j)} from by
              ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.lt_def, exists_prop]]
        exact hlq.2.2.2 j
      have hShom := isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_coordVarIdeal k (S j : Set V))
      have hX₁ : ∀ (p : ℕ) (b : ℤ),
          polyBetti SC.X₁ p b = if b = (d : ℤ) + p then (S j).card.choose p else 0 := fun p b ↦ by
        change polyBetti ((quotientIdealObj V k (Im.colon {u}) _).shiftObj (d : ℤ)) p b = _
        rw [polyBetti_shiftObj,
          polyBetti_of_iso (quotientIdealObjIsoOfEq (hIm.colon_singleton ⟨(d : ℤ), hu⟩) hShom hcol),
          polyBetti_quotientIdealObj_coordVarIdeal]
        simp only [show b - (d : ℤ) = (p : ℤ) ↔ b = (d : ℤ) + p by omega]
      have hX₃ : ∀ (p : ℕ) (b : ℤ),
          polyBetti (quotientIdealObj V k Im1 hIm1) p b = polyBetti SC.X₃ p b := fun p b ↦
        polyBetti_of_iso (quotientIdealObjIsoOfEq hIm1 _ (prefixIdeal_succ f hmq)) p b
      have : Module.Finite (MvPolynomial V k) SC.X₁ :=
        inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ Im.colon {u}))
      have : Module.Finite (MvPolynomial V k) SC.X₂ :=
        inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ Im))
      have : Module.Finite (MvPolynomial V k) SC.X₃ := inferInstanceAs
        (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ (Im ⊔ Ideal.span {u})))
      have hf0 : ∀ (p : ℕ) (b : ℤ)
          (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) SC.X₂
            (mvPolynomialResidueObj V k) p b),
          (Ext.mk₀ SC.f).comp α (zero_add p) = 0 := fun p b α ↦ by
        cases p with
        | zero =>
            by_cases hb : b = 0
            · subst hb
              have h0 : polyBetti SC.X₁ 0 0 = 0 := by rw [hX₁]; split_ifs <;> omega
              have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
                  SC.X₁ (mvPolynomialResidueObj V k) 0 0) := (polyBetti_eq_zero_iff _ _ _).mp h0
              exact Subsingleton.elim _ 0
            · have h0 : polyBetti SC.X₂ 0 b = 0 := by rw [ih0]; split_ifs; rfl
              have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
                  SC.X₂ (mvPolynomialResidueObj V k) 0 b) := (polyBetti_eq_zero_iff _ _ _).mp h0
              rw [Subsingleton.elim α 0, Ext.comp_zero]
        | succ n =>
            by_cases hb : b = (d : ℤ) + n
            · subst hb
              have h0 : polyBetti SC.X₁ (n + 1) ((d : ℤ) + n) = 0 := by
                rw [hX₁]; split_ifs <;> omega
              have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
                  SC.X₁ (mvPolynomialResidueObj V k) (n + 1) ((d : ℤ) + n)) :=
                (polyBetti_eq_zero_iff _ _ _).mp h0
              exact Subsingleton.elim _ 0
            · have h0 : polyBetti SC.X₂ (n + 1) b = 0 := by rw [ihS]; split_ifs; rfl
              have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
                  SC.X₂ (mvPolynomialResidueObj V k) (n + 1) b) :=
                (polyBetti_eq_zero_iff _ _ _).mp h0
              rw [Subsingleton.elim α 0, Ext.comp_zero]
      refine ⟨fun b ↦ ?_, fun n b ↦ ?_⟩
      · rw [hX₃, polyBetti_eq_of_shortExact_precomp_eq_zero hSC hf0 0 b]; simpa [SC] using ih0 b
      · rw [hX₃, polyBetti_eq_of_shortExact_precomp_eq_zero hSC hf0 (n + 1) b]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          hX₁]
        change polyBetti (quotientIdealObj V k Im hIm) (n + 1) b + _ = _
        rw [ihS n b]; split_ifs with hb
        · rw [Fin.sum_univ_castSucc]; rfl
        · simp

/-- **Herzog–Hibi theorem**: over `[Field k]` and `[Finite V]`, any monomial ideal `I` generated in
a single degree `d` admitting a linear-quotients sequence `(f, S)` has a `d`-linear resolution with
graded Betti numbers `polyBetti I i (d + i) = ∑ j, (S j).card.choose i` and total Betti numbers
`totalBetti I i = ∑ j, (S j).card.choose i`. -/
theorem herzog_hibi_linearQuotients [Finite V] {q : ℕ}
    {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : MvPolynomial.HasLinearQuotientsSeq I f S) {d : ℕ} (hdeg : ∀ j, (f j).degree = d)
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    IsLinearResolution (ofIdealObj V k I hI) d ∧
      (∀ i : ℕ, polyBetti (ofIdealObj V k I hI) i ((d : ℤ) + i) =
        ∑ j : Fin q, (S j).card.choose i) ∧
      (∀ i : ℕ, totalBetti (ofIdealObj V k I hI) i = ∑ j : Fin q, (S j).card.choose i) := by
  have hbetti : ∀ (i : ℕ) (b : ℤ), polyBetti (ofIdealObj V k I hI) i b =
      if b = (d : ℤ) + i then ∑ j : Fin q, (S j).card.choose i else 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · have hIbot : I = ⊥ := by
          rw [← prefixIdeal_eq_top_of_hasLinearQuotientsSeq (k := k) hlq]; simp [prefixIdeal]
        have : Subsingleton (ofIdealObj V k I hI) := ⟨fun x y ↦ Subtype.ext <| by
          have hx : x.val = 0 := (Submodule.mem_bot (R := MvPolynomial V k)).mp (hIbot ▸ x.property)
          have hy : y.val = 0 := (Submodule.mem_bot (R := MvPolynomial V k)).mp (hIbot ▸ y.property)
          exact hx.trans hy.symm⟩
        have hreg : polyReg (ofIdealObj V k I hI) = ⊥ := (polyReg_eq_bot_iff _).mpr inferInstance
        intro i b; rw [(polyReg_le_withBot_iff _ ⊥).mp hreg.le i b (WithBot.bot_lt_coe _)]; simp
      · have hf0 : ∀ j : Fin q, f j = 0 := fun j ↦ (Finsupp.degree_eq_zero_iff (f j)).mp (hdeg j)
        have hq1 : q = 1 := by
          by_contra hne
          have heq := hlq.2.1 ((hf0 ⟨0, hq⟩).trans (hf0 ⟨1, by omega⟩).symm)
          have : (0 : ℕ) = 1 := congrArg Fin.val heq
          omega
        subst hq1
        have hIeq : I = ⊤ := by
          rw [← prefixIdeal_eq_top_of_hasLinearQuotientsSeq (k := k) hlq, prefixIdeal, eq_top_iff]
          intro x _
          have h1 : (1 : MvPolynomial V k) ∈ Ideal.span ((fun i : Fin 1 ↦
              MvPolynomial.monomial (f i) (1 : k)) '' {i : Fin 1 | (i : ℕ) < 1}) :=
            Ideal.subset_span ⟨0, by simp, by simp [hf0 0]⟩
          simpa using Ideal.mul_mem_left _ x h1
        have hS0 : S 0 = ∅ := by
          have hcol := hlq.2.2.2 0
          have hbot : (⊥ : Ideal (MvPolynomial V k)).colon
              ({MvPolynomial.monomial (f 0) (1 : k)} : Set (MvPolynomial V k)) = ⊥ :=
            le_antisymm (fun x hx ↦ by
              rw [Submodule.mem_colon_singleton, smul_eq_mul, hf0 0, ← MvPolynomial.one_def,
                mul_one] at hx
              exact hx) bot_le
          rw [show {MvPolynomial.monomial (f i) (1 : k) | (i : Fin 1) (_ : i < 0)} = ∅ by
            ext x; simp, Ideal.span_empty, hbot] at hcol
          ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
          have hxv : MvPolynomial.X v ∈ (⊥ : Ideal (MvPolynomial V k)) := by
            rw [hcol, MvPolynomial.coordVarIdeal_def]
            exact Ideal.subset_span (Set.mem_image_of_mem _ hv)
          exact MvPolynomial.X_ne_zero v ((Submodule.mem_bot _).mp hxv)
        have hiso : ofIdealObj V k I hI ≅ GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k) :=
          GradedModuleCat.isoMk
            { toFun := Subtype.val, invFun := fun a ↦ ⟨a, hIeq.symm ▸ Submodule.mem_top⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } fun _ _ ↦ by
            rw [GradedModuleCat.mem_ofIdeal_piece_iff, InternalGrading.ofDecomposition_piece]; rfl
        intro i b; rw [polyBetti_of_iso hiso, polyBetti_regular]
        cases i <;> simp [hS0]
    · have hItop : I ≠ ⊤ := fun htop ↦ by
        have hle : I ≤ idealOfVars V k := by
          rw [← prefixIdeal_eq_top_of_hasLinearQuotientsSeq (k := k) hlq, prefixIdeal,
            ← Set.image_image (g := fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) (f := f)]
          exact span_monomial_le_idealOfVars_of_pos (by
            rintro _ ⟨j, _, rfl⟩; rw [hdeg j]; exact hd)
        exact (idealOfVars_isMaximal V k).ne_top (top_unique (htop ▸ hle))
      have hiso := quotientIdealObjIsoOfEq hI
        (isHomogeneous_ideal_of_isMonomialIdeal V k (prefixIdeal_isMonomialIdeal f q))
        (prefixIdeal_eq_top_of_hasLinearQuotientsSeq hlq).symm
      intro i b
      rw [polyBetti_ofIdealObj_eq_succ_quotient hI hItop i b, polyBetti_of_iso hiso,
        (polyBetti_quotientIdealObj_prefixIdeal_ind hlq hd hdeg q le_rfl).2 i b]
  have hlin : IsLinearResolution (ofIdealObj V k I hI) d := fun i b hb ↦ by
    rw [hbetti i b]; split_ifs with h <;> [exact absurd h hb; rfl]
  refine ⟨hlin, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hbetti i ((d : ℤ) + i)]; simp
  · rw [totalBetti_eq_polyBetti_of_isLinearResolution hlin i, hbetti i ((d : ℤ) + i)]; simp

/-- Every monomial ideal generated in single degree `d` that has linear quotients has a `d`-linear
resolution. -/
theorem isLinearResolution_of_hasLinearQuotients [Finite V]
    {I : Ideal (MvPolynomial V k)} {d : ℕ}
    (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hlq : MvPolynomial.HasLinearQuotients I)
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    IsLinearResolution (ofIdealObj V k I hI) d := by
  obtain ⟨q, f, S, hseq⟩ := hlq
  exact (herzog_hibi_linearQuotients hseq
    (fun j : Fin q ↦ hdeg.2 (f j) (hseq.2.2.1 ▸ Set.mem_range_self j)) hI).1

end HerzogHibi

end TauCeti

/-! ### 4. Lu's theorem: linear resolution implies quasi-linearity -/

namespace TauCeti

section LuQuasiLinear

open CategoryTheory CategoryTheory.Abelian

universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

private lemma coeff_mul_eq_constantCoeff_mul_of_minimal {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents I)
    (r : MvPolynomial V k) {f : MvPolynomial V k} (hf : f ∈ I) :
    (r * f).coeff α = MvPolynomial.constantCoeff r * f.coeff α := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, α)]
  · simp [MvPolynomial.constantCoeff_eq]
  · intro x hx hxne; rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne (f.coeff x.2) 0 with hf0 | hfne
    · simp [hf0]
    · have hle : x.2 ≤ α := by rw [← hx]; exact le_add_left le_rfl
      have hx2_eq : x.2 = α :=
        hα.eq_of_le (hI.mem_iff.mp hf x.2 (MvPolynomial.mem_support_iff.mpr hfne)) hle
      exact absurd (Prod.ext (add_right_cancel (b := α)
        (by rw [← hx2_eq, hx, zero_add]; exact hx2_eq.symm)) hx2_eq) hxne
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add α)) hnot

private lemma polyBetti_ofIdealObj_zero_ne_zero_of_mem_minimal [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hIhom : I.IsHomogeneous (mvPolynomialGrade V k))
    {α : V →₀ ℕ} (hα : α ∈ MvPolynomial.minimalMonomialExponents I) :
    polyBetti (ofIdealObj V k I hIhom) 0 (α.degree : ℤ) ≠ 0 := by
  classical
  let M := ofIdealObj V k I hIhom; let K := mvPolynomialResidueObj V k
  let mk := Ideal.Quotient.mk (idealOfVars V k)
  let φlin : ↥M →ₗ[MvPolynomial V k] ↥(K.shiftObj (α.degree : ℤ)) :=
    { toFun := fun x ↦ mk (MvPolynomial.C (x.val.coeff α))
      map_add' := fun x y ↦ by
        change mk (MvPolynomial.C ((x.val + y.val).coeff α)) = _
        rw [show (x.val + y.val).coeff α = x.val.coeff α + y.val.coeff α from
          congrArg (fun g : (V →₀ ℕ) →₀ k ↦ g α) (AddMonoidAlgebra.coeff_add x.val y.val),
          map_add, map_add]
      map_smul' := fun r x ↦ by
        change mk (MvPolynomial.C ((r * x.val).coeff α)) =
            mk r * mk (MvPolynomial.C (x.val.coeff α))
        rw [coeff_mul_eq_constantCoeff_mul_of_minimal hI hα r x.property, map_mul, map_mul]
        congr 1; exact (mvPolynomialResidueAlgEquiv V k).injective (by simp [mk]) }
  let φ : M ⟶ K.shiftObj (α.degree : ℤ) :=
    GradedModuleCat.ofHom φlin <| LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff]
      have hxm : x.val ∈ mvPolynomialGrade V k p :=
        (GradedModuleCat.mem_ofIdeal_piece_iff hIhom).mp hx
      by_cases hp : p = (α.degree : ℤ)
      · subst hp; rw [sub_self]
        refine (mem_quotientIdealGrading_piece_iff V k (isHomogeneous_idealOfVars V k)).mpr
          ⟨MvPolynomial.C (x.val.coeff α), ?_, rfl⟩
        rw [← Nat.cast_zero, mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_C V (x.val.coeff α)
      · have hcoeff0 : x.val.coeff α = 0 := by
          rcases lt_or_ge p 0 with hneg | hnn
          · rw [mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hxm; simp [hxm]
          · lift p to ℕ using hnn
            rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxm
            exact hxm.coeff_eq_zero fun heq ↦ hp (congrArg Nat.cast heq.symm)
        change mk (MvPolynomial.C (x.val.coeff α)) ∈ _; rw [hcoeff0, map_zero, map_zero]
        exact Submodule.zero_mem _
  have hφne : φ ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom h0)
      ⟨MvPolynomial.monomial α (1 : k), hα.prop⟩
    change mk (MvPolynomial.C ((MvPolynomial.monomial α (1 : k)).coeff α)) = 0 at hev
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, map_one, map_one] at hev
    have h1 := congrArg (mvPolynomialResidueAlgEquiv V k) hev
    rw [map_one, map_zero] at h1; exact one_ne_zero h1
  intro hbetti0
  have hsub : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M K 0
      (α.degree : ℤ)) := (polyBetti_eq_zero_iff M 0 (α.degree : ℤ)).mp hbetti0
  let eqv := (Ext.linearEquiv₀ (R := k) (X := M)
    (Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ (α.degree : ℤ)).functor.obj K)).trans
    (GradedModuleCat.homShiftPowEquiv (mvPolynomialGrade V k) M K (α.degree : ℤ))
  have hsubHom : Subsingleton (M ⟶ K.shiftObj (α.degree : ℤ)) :=
    ⟨fun a b ↦ eqv.symm.injective (hsub.elim _ _)⟩
  exact hφne (hsubHom.elim φ 0)

private lemma polyBetti_ofIdealObj_zero_eq_zero_of_span_degree
    {B : Set (V →₀ ℕ)} {d : ℕ} (hdeg : ∀ β ∈ B, β.degree = d)
    {J : Ideal (MvPolynomial V k)}
    (hJeq : J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' B))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k)) {p : ℤ} (hp : p ≠ d) :
    polyBetti (ofIdealObj V k J hJ) 0 p = 0 := by
  let M := ofIdealObj V k J hJ; let K := mvPolynomialResidueObj V k
  have hsubHom : Subsingleton (M ⟶ K.shiftObj p) :=
    subsingleton_of_forall_eq 0 fun φ ↦ GradedModuleCat.hom_ext <| LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rw [GradedModuleCat.hom_zero, LinearMap.zero_apply]
      have hx' : x ∈ Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' B) :=
        hJeq ▸ hx
      refine Submodule.span_induction (p := fun y hy ↦ φ.hom ⟨y, hJeq.symm ▸ hy⟩ = 0)
        (fun _ ⟨β, hβ, hβeq⟩ ↦ ?_) (by change φ.hom 0 = 0; exact map_zero _)
        (fun a b ha hb hfa hfb ↦ by
          change φ.hom (⟨a, hJeq.symm ▸ ha⟩ + ⟨b, hJeq.symm ▸ hb⟩) = 0
          rw [map_add, hfa, hfb, add_zero])
        (fun r a ha hfa ↦ by
          change φ.hom (r • (⟨a, hJeq.symm ▸ ha⟩ : M)) = 0
          rw [map_smul, hfa, smul_zero]) hx'
      subst hβeq
      have hmem : (⟨MvPolynomial.monomial β (1 : k),
          hJeq ▸ Ideal.subset_span ⟨β, hβ, rfl⟩⟩ : M) ∈ M.grading.piece (d : ℤ) := by
        rw [GradedModuleCat.mem_ofIdeal_piece_iff, ← hdeg β hβ]
        exact monomial_mem_mvPolynomialGrade V k β 1
      have him := GradedModuleCat.map_mem φ hmem
      rw [GradedModuleCat.mem_shiftObj_piece_iff] at him
      exact (Submodule.eq_bot_iff _).mp
        (mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hp.symm)) _ him
  let eqv := (Ext.linearEquiv₀ (R := k) (X := M) (Y := ((GradedModuleCat.shift
    (mvPolynomialGrade V k)) ^ p).functor.obj K)).trans
    (GradedModuleCat.homShiftPowEquiv (mvPolynomialGrade V k) M K p)
  have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M K 0 p) :=
    ⟨fun a b ↦ eqv.injective (hsubHom.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

private lemma exists_var_eq_single_of_degree_eq_one {γ : V →₀ ℕ} (hγ : γ.degree = 1) :
    ∃ v : V, γ = Finsupp.single v 1 := by
  classical
  have hne0 : γ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hγ; omega
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hvpos : 1 ≤ γ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  obtain ⟨δ, hδ⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hvpos)
  have hδdeg : δ.degree = 0 := by
    have h := congrArg Finsupp.degree hδ; rw [map_add, Finsupp.degree_single] at h; omega
  rw [(Finsupp.degree_eq_zero_iff δ).mp hδdeg, add_zero] at hδ; exact ⟨v, hδ⟩

/-- **Lu's theorem**: over `[Field k]` and `[Finite V]`, every monomial ideal generated in single
degree `d` whose graded ideal module has a `d`-linear resolution is quasi-linear. -/
theorem isQuasiLinear_of_isLinearResolution [Finite V]
    {I : Ideal (MvPolynomial V k)} {d : ℕ} (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    {hI : I.IsHomogeneous (mvPolynomialGrade V k)}
    (hlin : IsLinearResolution (ofIdealObj V k I hI) d) : MvPolynomial.IsQuasiLinear I := by
  refine ⟨hdeg.1, ⟨d, hdeg⟩, fun α hα ↦ ?_⟩
  let B := MvPolynomial.minimalMonomialExponents I \ {α}
  let J : Ideal (MvPolynomial V k) :=
    Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' B)
  have hJmon : MvPolynomial.IsMonomialIdeal J := MvPolynomial.isMonomialIdeal_span_monomial_image B
  let u : MvPolynomial V k := MvPolynomial.monomial α (1 : k)
  let C : Ideal (MvPolynomial V k) := J.colon ({u} : Set (MvPolynomial V k))
  have hCmon : MvPolynomial.IsMonomialIdeal C := hJmon.isMonomialIdeal_colon_singleton_monomial α
  have hJeq_span : Ideal.span {MvPolynomial.monomial β (1 : k) |
      β ∈ MvPolynomial.minimalMonomialExponents I \ {α}} = J := rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hBemp : B = ∅ := by
      ext β; simp only [B, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro hβ
      exact ((Finsupp.degree_eq_zero_iff β).mp (hdeg.2 β hβ)).trans
        ((Finsupp.degree_eq_zero_iff α).mp (hdeg.2 α hα)).symm
    refine ⟨∅, ?_⟩
    rw [hJeq_span, show J = ⊥ by simp [J, hBemp], MvPolynomial.coordVarIdeal_empty]
    exact le_antisymm (fun x hx ↦ by
      rw [Submodule.mem_colon_singleton, smul_eq_mul,
        (Finsupp.degree_eq_zero_iff α).mp (hdeg.2 α hα), ← MvPolynomial.one_def, mul_one,
        Submodule.mem_bot] at hx
      exact hx) bot_le
  · have hu_deg : u ∈ mvPolynomialGrade V k (d : ℤ) := by
      simpa [hdeg.2 α hα] using monomial_mem_mvPolynomialGrade V k α (1 : k)
    have hJhom := isHomogeneous_ideal_of_isMonomialIdeal V k hJmon
    have hChom := isHomogeneous_ideal_of_isMonomialIdeal V k hCmon
    have hIJ_sup : J ⊔ Ideal.span {u} = I := by
      have hunion : B ∪ {α} = MvPolynomial.minimalMonomialExponents I := by
        ext β; simp only [B, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim And.left fun heq ↦ heq ▸ hα,
          fun h ↦ by by_cases hba : β = α <;> [exact Or.inr hba; exact Or.inl ⟨h, hba⟩]⟩
      dsimp only [J]
      rw [show Ideal.span {u} =
          Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' {α}) by simp [u],
        ← Ideal.span_union, ← Set.image_union, hunion, ← hdeg.1.eq_span_minimalMonomialExponents]
    have hItop : I ≠ ⊤ := fun htop ↦ (idealOfVars_isMaximal V k).ne_top (top_unique (htop ▸
      hdeg.1.eq_span_minimalMonomialExponents ▸
        span_monomial_le_idealOfVars_of_pos fun β hβ ↦ by rw [hdeg.2 β hβ]; exact hd))
    have hJtop : J ≠ ⊤ := fun htop ↦ hItop (top_unique (htop ▸ hIJ_sup ▸ le_sup_left))
    have hCtop : C ≠ ⊤ := fun htop ↦ by
      have huJ : u ∈ J := by
        have h1 : (1 : MvPolynomial V k) ∈ C := htop ▸ Submodule.mem_top
        simpa [C, Submodule.mem_colon_singleton] using h1
      rw [show J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' B) from rfl,
        MvPolynomial.mem_ideal_span_monomial_image] at huJ
      have hsupp : α ∈ u.support := by
        classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
        exact Finset.mem_singleton_self α
      obtain ⟨β, hβB, hβα⟩ := huJ α hsupp
      exact hβB.2 (hα.eq_of_le hβB.1.prop hβα)
    have hCdeg1 : ∀ γ ∈ MvPolynomial.minimalMonomialExponents C, γ.degree = 1 := fun γ hγ ↦ by
      by_contra hne1
      rcases Nat.eq_zero_or_pos γ.degree with h0 | _
      · have hγ0 : γ = 0 := (Finsupp.degree_eq_zero_iff γ).mp h0
        have h1C : (1 : MvPolynomial V k) ∈ C := by
          rw [MvPolynomial.one_def, ← hγ0]; exact hγ.prop
        exact hCtop (Ideal.eq_top_of_isUnit_mem C h1C isUnit_one)
      · have he2 : 2 ≤ γ.degree := by omega
        let j : ℤ := (d : ℤ) + γ.degree
        let SC := colonShortComplex hu_deg hJhom
        have hSC : SC.ShortExact := colonShortComplex_shortExact hu_deg hJhom
        let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
          (mvPolynomialResidueObj V k)
        have h20 : polyBetti SC.X₂ 1 j = 0 := by
          change polyBetti (quotientIdealObj V k J hJhom) 1 j = 0
          rw [← polyBetti_ofIdealObj_eq_succ_quotient hJhom hJtop 0 j]
          exact polyBetti_ofIdealObj_zero_eq_zero_of_span_degree
            (fun β (hβ : β ∈ MvPolynomial.minimalMonomialExponents I \ {α}) ↦ hdeg.2 β hβ.1)
            rfl hJhom (by omega)
        have h30 : polyBetti SC.X₃ 2 j = 0 := by
          rw [polyBetti_of_iso (quotientIdealObjIsoOfEq _ hI hIJ_sup),
            ← polyBetti_ofIdealObj_eq_succ_quotient hI hItop 1 j]
          exact hlin 1 j (by omega)
        have : Subsingleton (Ext.{u} SC.X₂ Y 1) := (polyBetti_eq_zero_iff SC.X₂ 1 j).mp h20
        have : Subsingleton (Ext.{u} SC.X₃ Y 2) := (polyBetti_eq_zero_iff SC.X₃ 2 j).mp h30
        have : Subsingleton (Ext.{u} SC.X₁ Y 1) :=
          subsingleton_of_exact (exact_precomp₁ hSC Y 1 2 (Nat.one_add 1))
        have h10 : polyBetti SC.X₁ 1 j = 0 := (polyBetti_eq_zero_iff SC.X₁ 1 j).mpr this
        have hC0 : polyBetti (ofIdealObj V k C hChom) 0 (γ.degree : ℤ) = 0 := by
          rw [polyBetti_ofIdealObj_eq_succ_quotient hChom hCtop 0 (γ.degree : ℤ)]
          have hshift : polyBetti SC.X₁ 1 j =
              polyBetti (quotientIdealObj V k C hChom) 1 (γ.degree : ℤ) := by
            change polyBetti ((quotientIdealObj V k C hChom).shiftObj (d : ℤ)) 1 j = _
            rw [polyBetti_shiftObj]; dsimp only [j]; rw [add_sub_cancel_left]
          exact hshift.symm.trans h10
        exact polyBetti_ofIdealObj_zero_ne_zero_of_mem_minimal hCmon hChom hγ hC0
    let S : Set V := {v : V | Finsupp.single v 1 ∈ MvPolynomial.minimalMonomialExponents C}
    refine ⟨S, ?_⟩
    have hmin_eq : MvPolynomial.minimalMonomialExponents C =
        (fun v : V ↦ Finsupp.single v 1) '' S := by
      ext γ; simp only [Set.mem_image, Set.mem_ofPred_eq, S]
      refine ⟨fun hγ ↦ ?_, by rintro ⟨v, hv, rfl⟩; exact hv⟩
      obtain ⟨v, rfl⟩ := exists_var_eq_single_of_degree_eq_one (hCdeg1 γ hγ)
      exact ⟨v, hγ, rfl⟩
    rw [hJeq_span]; change C = MvPolynomial.coordVarIdeal k S
    rw [hCmon.eq_span_minimalMonomialExponents, hmin_eq, Set.image_image,
      MvPolynomial.coordVarIdeal_def]
    congr 1

/-- Every equigenerated monomial ideal with linear quotients is quasi-linear. -/
theorem isQuasiLinear_of_hasLinearQuotients [Finite V]
    {I : Ideal (MvPolynomial V k)} {d : ℕ}
    (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hlq : MvPolynomial.HasLinearQuotients I) : MvPolynomial.IsQuasiLinear I :=
  isQuasiLinear_of_isLinearResolution hdeg
    (isLinearResolution_of_hasLinearQuotients hdeg hlq
      (isHomogeneous_ideal_of_isMonomialIdeal V k hdeg.1))

end LuQuasiLinear

end TauCeti

/-! ### 5. Domain-authentic positive and negative/sharpness witnesses -/

namespace TauCeti

section Witnesses

attribute [local instance] mvPolynomialGradedAlgebra

private lemma monomial_mul_monomial_one {V : Type*} (α β : V →₀ ℕ) :
    (MvPolynomial.monomial α (1 : ℚ)) * MvPolynomial.monomial β (1 : ℚ) =
      MvPolynomial.monomial (α + β) (1 : ℚ) := by
  rw [MvPolynomial.monomial_mul_monomial, mul_one]

private lemma X_mul_X_eq_monomial {V : Type*} (u v : V) :
    (MvPolynomial.X u : MvPolynomial V ℚ) * MvPolynomial.X v =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : ℚ) := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

/-- Positive witness on `MvPolynomial (Fin 3) ℚ`: `I = (X 0 * X 1, X 1 * X 2)` has linear
quotients (`r₀ = 0, r₁ = 1`), a `2`-linear resolution, is quasi-linear, has total Betti numbers
`totalBetti I 0 = 2`, `totalBetti I 1 = 1`, and quotient regularity `polyReg (R / I) = 1`. -/
theorem witness_linearQuotients_finThree_rat :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 2}
    let f : Fin 2 → Fin 3 →₀ ℕ :=
      ![Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1 + Finsupp.single 2 1]
    let S : Fin 2 → Finset (Fin 3) := ![∅, {0}]
    have hI : I.IsHomogeneous (mvPolynomialGrade (Fin 3) ℚ) :=
      Ideal.homogeneous_span _ _ (by
        rintro _ (rfl | rfl)
        · refine ⟨2, ?_⟩
          simpa using SetLike.mul_mem_graded
            (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 0) (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1)
        · refine ⟨2, ?_⟩
          simpa using SetLike.mul_mem_graded
            (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1) (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 2))
    MvPolynomial.HasLinearQuotientsSeq I f S ∧ MvPolynomial.HasLinearQuotients I ∧
      IsLinearResolution (ofIdealObj (Fin 3) ℚ I hI) 2 ∧ MvPolynomial.IsQuasiLinear I ∧
      totalBetti (ofIdealObj (Fin 3) ℚ I hI) 0 = 2 ∧
      totalBetti (ofIdealObj (Fin 3) ℚ I hI) 1 = 1 ∧
      polyReg (quotientIdealObj (Fin 3) ℚ I hI) = 1 := by
  intro I f S hI
  have hIspan : I = Ideal.span (Set.range fun j : Fin 2 ↦ MvPolynomial.monomial (f j) (1 : ℚ)) := by
    dsimp only [I]; congr 1; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, X_mul_X_eq_monomial, f]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
      fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  have hdeg : ∀ j : Fin 2, (f j).degree = 2 := fun j ↦ by
    fin_cases j <;> simp [f, map_add, Finsupp.degree_single]
  have hcol : ∀ j : Fin 2,
      (Ideal.span {MvPolynomial.monomial (f i) (1 : ℚ) | (i : Fin 2) (_ : i < j)}).colon
          ({MvPolynomial.monomial (f j) (1 : ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) =
        MvPolynomial.coordVarIdeal ℚ (S j : Set (Fin 3)) := fun j ↦ by
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [show {MvPolynomial.monomial (f i) (1 : ℚ) | (i : Fin 2) (_ : i < 0)} = ∅ by
        ext x; simp, Ideal.span_empty]
      have hbot : (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)).colon
          ({MvPolynomial.monomial (f 0) (1 : ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) = ⊥ :=
        le_antisymm (fun x hx ↦ by
          rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hx
          exact (mul_eq_zero.mp hx).resolve_right
            (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero)) bot_le
      rw [hbot]; simp [S]
    · rw [show {MvPolynomial.monomial (f i) (1 : ℚ) | (i : Fin 2) (_ : i < 1)} =
          {MvPolynomial.monomial (f 0) (1 : ℚ)} by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi, hxi⟩ ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
          exact (hi0 ▸ hxi).symm, fun hx ↦ ⟨0, by decide, hx.symm⟩⟩]
      have h0 : MvPolynomial.IsMonomialIdeal
          (Ideal.span {MvPolynomial.monomial (f 0) (1 : ℚ)}) := by
        rw [← Set.image_singleton (f := fun α ↦ MvPolynomial.monomial α (1 : ℚ))]
        exact MvPolynomial.isMonomialIdeal_span_monomial_image {f 0}
      have hLmon := h0.isMonomialIdeal_colon_singleton_monomial (f 1)
      refine (hLmon.ext_iff (MvPolynomial.isMonomialIdeal_coordVarIdeal ℚ _)).mpr fun β ↦ ?_
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial_one,
        ← Set.image_singleton (f := fun α ↦ MvPolynomial.monomial α (1 : ℚ)),
        MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.mem_coordVarIdeal_iff]
      have hs1 : (MvPolynomial.monomial (β + f 1) (1 : ℚ)).support = {β + f 1} := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      have hsβ : (MvPolynomial.monomial β (1 : ℚ)).support = {β} := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      simp only [hs1, hsβ, Finset.mem_singleton, forall_eq, Set.mem_singleton_iff, exists_eq_left,
        S, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.coe_singleton]
      exact ⟨fun hle ↦ by have h0' := hle (0 : Fin 3); simp [f] at h0'; omega,
        fun hβ0 (x : Fin 3) ↦ by fin_cases x <;> simp [f]; omega⟩
  have hseq := MvPolynomial.hasLinearQuotientsSeq_of_monomialList f S hIspan hdeg hcol
  have ⟨hlin, _, htot⟩ := herzog_hibi_linearQuotients hseq hdeg hI
  have hI' : I = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : ℚ)) '' Set.range f) := by
    rw [hIspan, ← Set.range_comp]; rfl
  have hdegI : MvPolynomial.IsGeneratedInSingleDegree I 2 := ⟨hseq.1, fun α hα ↦ by
    rw [MvPolynomial.minimalMonomialExponents_eq_of_span_same_degree hI'
      (by rintro _ ⟨j, rfl⟩; exact hdeg j)] at hα
    obtain ⟨j, rfl⟩ := hα; exact hdeg j⟩
  have hIbot : I ≠ ⊥ := fun hbot ↦ (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero)
    ((Submodule.mem_bot _).mp (hbot ▸ hIspan ▸ Ideal.subset_span (Set.mem_range_self 0)))
  have hItop : I ≠ ⊤ := fun htop ↦ (idealOfVars_isMaximal (Fin 3) ℚ).ne_top (top_unique (htop ▸
    hI' ▸ span_monomial_le_idealOfVars_of_pos (by rintro _ ⟨j, rfl⟩; rw [hdeg j]; omega)))
  have : Nontrivial (ofIdealObj (Fin 3) ℚ I hI) := nontrivial_iff.mpr
    ⟨⟨MvPolynomial.monomial (f 0) (1 : ℚ), hIspan ▸ Ideal.subset_span (Set.mem_range_self 0)⟩,
      0, fun heq ↦ (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) (congrArg Subtype.val heq)⟩
  have hregQ : polyReg (quotientIdealObj (Fin 3) ℚ I hI) = 1 := by
    have hadd := polyReg_quotientIdealObj_add_one hI hIbot hItop
    rw [polyReg_eq_of_isLinearResolution hlin] at hadd
    cases hq : polyReg (quotientIdealObj (Fin 3) ℚ I hI) with
    | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
    | coe c =>
        rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
        exact WithBot.coe_eq_coe.mpr (by omega)
  exact ⟨hseq, hseq.hasLinearQuotients, hlin, isQuasiLinear_of_isLinearResolution hdegI hlin,
    by rw [htot 0]; simp [S], by rw [htot 1]; simp [S], hregQ⟩

/-- Negative sharpness witness on `MvPolynomial (Fin 4) ℚ`: `J = (X 0 * X 1, X 2 * X 3)` is
generated in single degree `2`, yet is NOT quasi-linear, hence does NOT have a `2`-linear
resolution and does NOT have linear quotients. -/
theorem witness_not_quasiLinear_finFour_rat :
    let J : Ideal (MvPolynomial (Fin 4) ℚ) :=
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 2 * MvPolynomial.X 3}
    have hJ : J.IsHomogeneous (mvPolynomialGrade (Fin 4) ℚ) :=
      Ideal.homogeneous_span _ _ (by
        rintro _ (rfl | rfl)
        · refine ⟨2, ?_⟩
          simpa using SetLike.mul_mem_graded
            (X_mem_mvPolynomialGrade_one (Fin 4) ℚ 0) (X_mem_mvPolynomialGrade_one (Fin 4) ℚ 1)
        · refine ⟨2, ?_⟩
          simpa using SetLike.mul_mem_graded
            (X_mem_mvPolynomialGrade_one (Fin 4) ℚ 2) (X_mem_mvPolynomialGrade_one (Fin 4) ℚ 3))
    MvPolynomial.IsGeneratedInSingleDegree J 2 ∧ ¬ MvPolynomial.IsQuasiLinear J ∧
      ¬ IsLinearResolution (ofIdealObj (Fin 4) ℚ J hJ) 2 ∧ ¬ MvPolynomial.HasLinearQuotients J := by
  intro J hJ
  let β₀ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let β₁ : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
  have hJspan : J = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : ℚ)) '' {β₀, β₁}) := by
    dsimp only [J]; congr 1; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, X_mul_X_eq_monomial,
      β₀, β₁]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨β₀, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨β₁, Or.inr rfl, h.symm⟩),
      fun ⟨_, h, hp⟩ ↦ h.elim (fun h' ↦ hp ▸ h' ▸ Or.inl rfl) (fun h' ↦ hp ▸ h' ▸ Or.inr rfl)⟩
  have hdegB : ∀ α ∈ ({β₀, β₁} : Set (Fin 4 →₀ ℕ)), α.degree = 2 := by
    rintro α (rfl | rfl) <;> simp [β₀, β₁, map_add, Finsupp.degree_single]
  have hmin : MvPolynomial.minimalMonomialExponents J = {β₀, β₁} :=
    MvPolynomial.minimalMonomialExponents_eq_of_span_same_degree hJspan hdegB
  have hgen : MvPolynomial.IsGeneratedInSingleDegree J 2 :=
    ⟨hJspan ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _, fun α hα ↦ hdegB α (hmin ▸ hα)⟩
  have hneβ : β₀ ≠ β₁ := fun heq ↦ by
    have h0 := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) heq; simp [β₀, β₁] at h0
  have hnql : ¬ MvPolynomial.IsQuasiLinear J := fun hql ↦ by
    obtain ⟨S, hS⟩ := hql.2.2 β₁ (hmin ▸ Set.mem_insert_of_mem β₀ (Set.mem_singleton β₁))
    have hdiff : MvPolynomial.minimalMonomialExponents J \ {β₁} = {β₀} := by
      rw [hmin]; ext α; simp [hneβ]
    rw [show {MvPolynomial.monomial β (1 : ℚ) |
        β ∈ MvPolynomial.minimalMonomialExponents J \ {β₁}} =
        {MvPolynomial.monomial β₀ (1 : ℚ)} by rw [hdiff]; simp] at hS
    have hmem : MvPolynomial.monomial β₀ (1 : ℚ) ∈ MvPolynomial.coordVarIdeal ℚ S := by
      rw [← hS, Submodule.mem_colon_singleton, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    rw [MvPolynomial.mem_coordVarIdeal_iff] at hmem
    have hsupp0 : β₀ ∈ (MvPolynomial.monomial β₀ (1 : ℚ)).support := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨v, hvS, hv0⟩ := hmem β₀ hsupp0
    have hXv : MvPolynomial.X v ∈ (Ideal.span {MvPolynomial.monomial β₀ (1 : ℚ)}).colon
        ({MvPolynomial.monomial β₁ (1 : ℚ)} : Set (MvPolynomial (Fin 4) ℚ)) := by
      rw [hS, MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span (Set.mem_image_of_mem _ hvS)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X, monomial_mul_monomial_one,
      ← Set.image_singleton (f := fun α ↦ MvPolynomial.monomial α (1 : ℚ)),
      MvPolynomial.mem_ideal_span_monomial_image] at hXv
    have hsupp1 : Finsupp.single v 1 + β₁ ∈
        (MvPolynomial.monomial (Finsupp.single v 1 + β₁) (1 : ℚ)).support := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨α, hα, hle⟩ := hXv _ hsupp1
    rw [Set.mem_singleton_iff] at hα; subst hα
    have hv_cases : v = 0 ∨ v = 1 := by fin_cases v <;> simp [β₀] at hv0 ⊢
    rcases hv_cases with rfl | rfl
    · have h1 := hle 1; simp [β₀, β₁] at h1
    · have h0 := hle 0; simp [β₀, β₁] at h0
  exact ⟨hgen, hnql, fun hlin ↦ hnql (isQuasiLinear_of_isLinearResolution hgen hlin),
    fun hlq ↦ hnql (isQuasiLinear_of_hasLinearQuotients hgen hlq)⟩

end Witnesses

end TauCeti
