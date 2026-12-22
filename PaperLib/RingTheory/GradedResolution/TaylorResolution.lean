module

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Taylor
public import PaperLib.RingTheory.GradedResolution.TotalBetti
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The Taylor Resolution and Cover-Free Monomial Ideals

This module packages the ungraded Taylor complex and Taylor projective resolution of any finitely
generated monomial ideal `I = Ideal.span (Set.range fun i : ι ↦ monomial (m i) 1)` over
`MvPolynomial V R` (factored onto the canonical Taylor complex infrastructure in
`PaperLib.MonomialResolution`), develops cover-free monomial ideals
`MvPolynomial.IsCoverFreeMonomialIdeal` together with their bridge to `Finset.IsCoverFree`, proves
the total Betti characterization of cover-free monomial ideals (universal binomial upper bound,
all-degrees equivalence, and single-degree equivalence), and gives a concrete non-vacuity and
sharpness witness on `MvPolynomial (Fin 6) ℚ`.

## Main declarations

* `MvPolynomial.taylorTerm`, `MvPolynomial.taylorSign`, `MvPolynomial.taylorDifferential`,
  `MvPolynomial.taylorAugmentation`, `MvPolynomial.taylorDifferential_comp_taylorDifferential`,
  `MvPolynomial.taylorDifferential_zero_comp_taylorAugmentation`,
  `MvPolynomial.taylorAugmentation_surjective`, `MvPolynomial.exact_taylorDifferential_zero`,
  `MvPolynomial.exact_taylorDifferential_succ`, `MvPolynomial.taylorProjectiveResolution`: the
  Taylor complex and explicit projective resolution of any finitely generated monomial ideal in
  `ModuleCat (MvPolynomial V R)`.
* `MvPolynomial.IsCoverFreeMonomialIdeal`, `MvPolynomial.isCoverFreeMonomialIdeal_def`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff`, `MvPolynomial.IsCoverFreeMonomialIdeal.mono_left`,
  `MvPolynomial.IsCoverFreeMonomialIdeal.ne_zero_of_mem`,
  `MvPolynomial.isCoverFreeMonomialIdeal_bot`, `MvPolynomial.not_isCoverFreeMonomialIdeal_top`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_exact`: cover-free monomial ideals and their core API.
* `MvPolynomial.minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain`,
  `MvPolynomial.card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain`,
  `MvPolynomial.isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff`,
  `MvPolynomial.isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.isCoverFreeMonomialIdeal_iff`: bridge between
  `MvPolynomial.IsCoverFreeMonomialIdeal` and `Finset.IsCoverFree`.
* `MvPolynomial.mvPolyTotalBetti_quotient_le_choose`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_polyTotalBetti_eq`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_polyTotalBetti_eq_of_le`: total Betti
  characterizations of `r`-cover-free monomial ideals.
* `MvPolynomial.witness_coverFreeMonomialIdeal_finSix_rat`: concrete non-vacuity and sharpness
  witness on `MvPolynomial (Fin 6) ℚ`.

## References

* Guillermo Alesandroni, Christopher Chin, Noah Ripke, *Characterizing Steiner systems via Betti
  numbers of monomial ideals*, arXiv:2609.31783 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum

namespace MvPolynomial

open CategoryTheory

universe uV uR

/-! ### 1. Taylor Complex and Projective Resolution -/

section TaylorComplex

section Definitions

variable (V : Type uV) (R : Type uR) [CommRing R]

/-- The `s`-th term of the Taylor complex on an index set `ι`, equal to the free
`MvPolynomial V R`-module on `{A : Finset ι // A.card = s}`. -/
noncomputable abbrev taylorTerm (ι : Type 0) (s : ℕ) :
    ModuleCat.{max uV uR} (MvPolynomial V R) :=
  TauCeti.mvPolyFreeModule V R {A : Finset ι // A.card = s}

/-- Definitional formula for `MvPolynomial.taylorTerm`. -/
theorem taylorTerm_def (ι : Type 0) (s : ℕ) :
    taylorTerm V R ι s = TauCeti.mvPolyFreeModule V R {A : Finset ι // A.card = s} := rfl

end Definitions

section Sign

/-- The Taylor sign exponent `|{x ∈ A | x < a}|` counting elements of `A` strictly preceding
`a`. -/
@[expose] def taylorSign {ι : Type 0} [LinearOrder ι] (A : Finset ι) (a : ι) : ℕ :=
  PaperLib.MonomialResolution.taylorSignCount A a

/-- Definitional formula for `MvPolynomial.taylorSign`. -/
theorem taylorSign_def {ι : Type 0} [LinearOrder ι] (A : Finset ι) (a : ι) :
    taylorSign A a = (A.filter (· < a)).card := rfl

end Sign

section Differentials

variable (V : Type uV) (R : Type uR) [CommRing R] {ι : Type 0}

/-- The `s`-th Taylor differential `taylorTerm V R ι (s + 1) ⟶ taylorTerm V R ι s` associated to
exponent tuple `m : ι → (V →₀ ℕ)`. -/
@[expose] noncomputable def taylorDifferential [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    taylorTerm V R ι (s + 1) ⟶ taylorTerm V R ι s :=
  ModuleCat.ofHom (PaperLib.MonomialResolution.mvPolyTaylorDiff V R m s)

/-- Evaluating `taylorDifferential V R m s` on a generator `TauCeti.mvPolyFreeGenerator V R A`. -/
theorem taylorDifferential_apply_generator [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ)
    (A : {A : Finset ι // A.card = s + 1}) :
    (taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A) =
      ∑ a ∈ A.val.attach,
        MvPolynomial.monomial (A.val.sup m - (A.val.erase a.val).sup m)
            ((-1 : R) ^ taylorSign A.val a.val) •
          TauCeti.mvPolyFreeGenerator V R
            ⟨A.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, A.property,
                Nat.add_sub_cancel]⟩ := by
  rw [taylorDifferential, ModuleCat.hom_ofHom, TauCeti.mvPolyFreeGenerator_eq_lof,
    PaperLib.MonomialResolution.mvPolyTaylorDiff_lof_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TauCeti.mvPolyFreeGenerator_eq_lof]; rfl

/-- The Taylor augmentation `taylorTerm V R ι 0 ⟶ R ⧸ (monomial (m i) 1)` sending the unique
degree-`0` generator `⟨∅, rfl⟩` to `1 + I`. -/
@[expose] noncomputable def taylorAugmentation (m : ι → (V →₀ ℕ)) :
    taylorTerm V R ι 0 ⟶
      TauCeti.mvPolyQuotientModule (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R))) :=
  ModuleCat.ofHom (PaperLib.MonomialResolution.mvPolyTaylorAugmentation V R m)

/-- Evaluation of `taylorAugmentation V R m` on any element of `taylorTerm V R ι 0`. -/
theorem taylorAugmentation_apply (m : ι → (V →₀ ℕ)) (x : taylorTerm V R ι 0) :
    (taylorAugmentation V R m).hom x =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R)))
        (x ⟨∅, Finset.card_empty⟩) := rfl

/-- Evaluating `taylorAugmentation V R m` on the unique basis generator `⟨∅, rfl⟩` gives `1 + I`.
-/
@[simp]
theorem taylorAugmentation_apply_generator (m : ι → (V →₀ ℕ))
    (A : {A : Finset ι // A.card = 0}) :
    (taylorAugmentation V R m).hom (TauCeti.mvPolyFreeGenerator V R A) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R))) 1 := by
  classical
  have hA : A = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp A.property)
  subst hA
  rw [taylorAugmentation_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_apply]

/-- Adjacent differentials in the Taylor complex compose to zero: `d (s + 1) ≫ d s = 0`. -/
theorem taylorDifferential_comp_taylorDifferential [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    taylorDifferential V R m (s + 1) ≫ taylorDifferential V R m s = 0 :=
  ModuleCat.hom_ext (PaperLib.MonomialResolution.mvPolyTaylorDiff_comp_mvPolyTaylorDiff V R m s)

/-- Composition of `taylorDifferential V R m 0` with `taylorAugmentation V R m` is zero. -/
theorem taylorDifferential_zero_comp_taylorAugmentation [LinearOrder ι] (m : ι → (V →₀ ℕ)) :
    taylorDifferential V R m 0 ≫ taylorAugmentation V R m = 0 :=
  ModuleCat.hom_ext
    (PaperLib.MonomialResolution.mvPolyTaylorAugmentation_comp_mvPolyTaylorDiff_zero V R m)

/-- `taylorAugmentation V R m` is surjective. -/
theorem taylorAugmentation_surjective (m : ι → (V →₀ ℕ)) :
    Function.Surjective (taylorAugmentation V R m) :=
  PaperLib.MonomialResolution.mvPolyTaylorAugmentation_surjective V R m

/-- Exactness of the Taylor complex at homological degree `0`. -/
theorem exact_taylorDifferential_zero [LinearOrder ι] (m : ι → (V →₀ ℕ)) :
    Function.Exact (taylorDifferential V R m 0).hom (taylorAugmentation V R m).hom :=
  PaperLib.MonomialResolution.exact_mvPolyTaylorDiff_zero V R m

/-- Exactness of the Taylor complex at positive homological degree `s + 1`. -/
theorem exact_taylorDifferential_succ [Finite ι] [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    Function.Exact (taylorDifferential V R m (s + 1)).hom (taylorDifferential V R m s).hom :=
  PaperLib.MonomialResolution.exact_mvPolyTaylorDiff_succ V R m s

end Differentials

section ProjectiveResolution

variable (V : Type uV) (R : Type uR) [CommRing R] {ι : Type 0} [Finite ι] [LinearOrder ι]
  (m : ι → (V →₀ ℕ))

/-- The explicit Taylor projective resolution of `R[V] ⧸ (monomial (m i) 1 | i ∈ ι)` in
`ModuleCat (MvPolynomial V R)`. -/
@[expose] noncomputable def taylorProjectiveResolution :
    CategoryTheory.ProjectiveResolution
      (TauCeti.mvPolyQuotientModule (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R)))) :=
  let K := ChainComplex.of (fun s ↦ taylorTerm V R ι s) (fun s ↦ taylorDifferential V R m s)
    (taylorDifferential_comp_taylorDifferential V R m)
  have hd0 : K.d 1 0 = taylorDifferential V R m 0 := ChainComplex.of_d _ _ 0
  { complex := K
    projective := fun s ↦ by
      dsimp only [K, ChainComplex.of_X]
      rw [taylorTerm_def, TauCeti.mvPolyFreeModule_def]
      exact ModuleCat.projective_of_categoryTheory_projective _
    π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨taylorAugmentation V R m,
      by rw [hd0]; exact taylorDifferential_zero_comp_taylorAugmentation V R m⟩
    quasiIso := by
      refine ⟨?_⟩; rintro (_ | s)
      · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · have hpi0 : (((ChainComplex.toSingle₀Equiv K _).symm ⟨taylorAugmentation V R m,
              by rw [hd0]; exact taylorDifferential_zero_comp_taylorAugmentation V R m⟩).f 0) =
              taylorAugmentation V R m := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
          refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr ?_⟩
          · rw [ShortComplex.moduleCat_exact_iff]; intro x hx
            dsimp at hx; rw [hpi0] at hx
            obtain ⟨y, hy⟩ := (exact_taylorDifferential_zero V R m x).mp hx
            exact ⟨y, (congrArg (fun (φ : K.X 1 ⟶ K.X 0) ↦ φ.hom y) hd0).trans hy⟩
          · dsimp; rw [hpi0]; exact taylorAugmentation_surjective V R m
        all_goals rfl
      · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
          HomologicalComplex.exactAt_iff' _ (s + 2) (s + 1) s (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hds : K.d (s + 1) s = taylorDifferential V R m s := ChainComplex.of_d _ _ s
        have hds1 : K.d (s + 2) (s + 1) = taylorDifferential V R m (s + 1) :=
          ChainComplex.of_d _ _ (s + 1)
        dsimp at hx; rw [hds] at hx
        obtain ⟨y, hy⟩ := (exact_taylorDifferential_succ V R m s x).mp hx
        exact ⟨y, (congrArg (fun (φ : K.X (s + 2) ⟶ K.X (s + 1)) ↦ φ.hom y) hds1).trans hy⟩ }

/-- The `s`-th term of `(taylorProjectiveResolution V R m).complex` is `taylorTerm V R ι s`. -/
@[simp]
theorem taylorProjectiveResolution_complex_X (s : ℕ) :
    (taylorProjectiveResolution V R m).complex.X s = taylorTerm V R ι s := rfl

/-- The `(s + 1, s)`-differential of `(taylorProjectiveResolution V R m).complex` is
`taylorDifferential V R m s`. -/
@[simp]
theorem taylorProjectiveResolution_complex_d (s : ℕ) :
    (taylorProjectiveResolution V R m).complex.d (s + 1) s = taylorDifferential V R m s :=
  ChainComplex.of_d _ _ s

/-- The degree-`0` augmentation of `taylorProjectiveResolution V R m` is
`taylorAugmentation V R m`. -/
@[simp]
theorem taylorProjectiveResolution_π_f_zero :
    (taylorProjectiveResolution V R m).π.f 0 = taylorAugmentation V R m :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end ProjectiveResolution

end TaylorComplex

/-! ### 2. Cover-Free Monomial Ideals and Set-Family Bridge -/

section CoverFreeIdeals

section Core

variable {V R : Type*} [Finite V] [CommSemiring R]

/-- A monomial ideal `I : Ideal (MvPolynomial V R)` is `r`-cover-free if no minimal monomial
exponent `α ∈ minimalMonomialFinset I` is dominated by the coordinatewise maximum `ℬ.sup id` of
at most `r` other minimal monomial exponents `ℬ`. -/
@[expose] def IsCoverFreeMonomialIdeal (r : ℕ) (I : Ideal (MvPolynomial V R)) : Prop :=
  IsMonomialIdeal I ∧
    ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
      (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card ≤ r → ¬ α ≤ ℬ.sup id

/-- Definitional unfolding of `MvPolynomial.IsCoverFreeMonomialIdeal`. -/
theorem isCoverFreeMonomialIdeal_def (r : ℕ) (I : Ideal (MvPolynomial V R)) :
    IsCoverFreeMonomialIdeal r I =
      (IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
          (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card ≤ r → ¬ α ≤ ℬ.sup id) := rfl

/-- Characterization of `MvPolynomial.IsCoverFreeMonomialIdeal`. -/
@[grind =]
theorem isCoverFreeMonomialIdeal_iff {r : ℕ} {I : Ideal (MvPolynomial V R)} :
    IsCoverFreeMonomialIdeal r I ↔
      IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
          (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card ≤ r → ¬ α ≤ ℬ.sup id :=
  Iff.rfl

/-- Characterization of `MvPolynomial.IsCoverFreeMonomialIdeal` using `Finset.erase`. -/
theorem isCoverFreeMonomialIdeal_iff_erase [DecidableEq V] {r : ℕ}
    {I : Ideal (MvPolynomial V R)} :
    IsCoverFreeMonomialIdeal r I ↔
      IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ ⊆ (minimalMonomialFinset I).erase α,
          ℬ.card ≤ r → ¬ α ≤ ℬ.sup id := by
  rw [isCoverFreeMonomialIdeal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun α _ ↦ forall_congr' fun ℬ ↦ ?_
  have hsub : (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) ↔
      ℬ ⊆ (minimalMonomialFinset I).erase α := by
    simp [Finset.subset_iff, Finset.mem_erase, and_comm]
  rw [hsub]

/-- If `I` is `r₂`-cover-free and `r₁ ≤ r₂`, then `I` is `r₁`-cover-free. -/
theorem IsCoverFreeMonomialIdeal.mono_left {r₁ r₂ : ℕ} {I : Ideal (MvPolynomial V R)}
    (hI : IsCoverFreeMonomialIdeal r₂ I) (hr : r₁ ≤ r₂) :
    IsCoverFreeMonomialIdeal r₁ I :=
  ⟨hI.1, fun α hα ℬ hℬ hcard ↦ hI.2 α hα ℬ hℬ (hcard.trans hr)⟩

/-- Every minimal monomial exponent of a cover-free monomial ideal is nonzero. -/
theorem IsCoverFreeMonomialIdeal.ne_zero_of_mem {r : ℕ} {I : Ideal (MvPolynomial V R)}
    (hI : IsCoverFreeMonomialIdeal r I) {α : V →₀ ℕ} (hα : α ∈ minimalMonomialFinset I) :
    α ≠ 0 := by
  intro h0; subst h0
  refine hI.2 0 hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) (Nat.zero_le r) ?_
  rw [Finset.sup_empty]; exact le_rfl

/-- Over `[Nontrivial R]`, the zero ideal `⊥` is `r`-cover-free for every `r`. -/
theorem isCoverFreeMonomialIdeal_bot [Nontrivial R] (r : ℕ) :
    IsCoverFreeMonomialIdeal r (⊥ : Ideal (MvPolynomial V R)) := by
  refine ⟨isMonomialIdeal_bot, fun α hα ↦ ?_⟩
  rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff] at hα
  have hmem := hα.prop
  rw [monomialUpperSet_bot] at hmem
  exact False.elim (UpperSet.notMem_top hmem)

/-- The unit ideal `⊤` is never `r`-cover-free. -/
theorem not_isCoverFreeMonomialIdeal_top (r : ℕ) :
    ¬ IsCoverFreeMonomialIdeal r (⊤ : Ideal (MvPolynomial V R)) := by
  intro htop
  have h0 : (0 : V →₀ ℕ) ∈ minimalMonomialFinset (⊤ : Ideal (MvPolynomial V R)) := by
    rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff]
    exact ⟨mem_monomialUpperSet_iff.mpr Submodule.mem_top,
      fun β _ hle ↦ nonpos_iff_eq_zero.mp hle ▸ le_rfl⟩
  exact htop.ne_zero_of_mem h0 rfl

private lemma finset_exists_superset_card_eq {α : Type*} {ℬ U : Finset α}
    {r : ℕ} (hsub : ℬ ⊆ U) (hcard : ℬ.card ≤ r) (hr : r ≤ U.card) :
    ∃ ℬ' ⊆ U, ℬ ⊆ ℬ' ∧ ℬ'.card = r := by
  classical
  have hsdiff : r - ℬ.card ≤ (U \ ℬ).card := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint ℬ T := Disjoint.mono_right hTU _root_.disjoint_sdiff_self_right
  refine ⟨ℬ ∪ T, Finset.union_subset hsub (hTU.trans Finset.sdiff_subset),
    Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega⟩

/-- Exact-cardinality characterization: when `r + 1 ≤ (minimalMonomialFinset I).card`,
`IsCoverFreeMonomialIdeal r I` is equivalent to restricting `ℬ.card = r`. -/
theorem isCoverFreeMonomialIdeal_iff_exact {r : ℕ} {I : Ideal (MvPolynomial V R)}
    (hr : r + 1 ≤ (minimalMonomialFinset I).card) :
    IsCoverFreeMonomialIdeal r I ↔
      IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
          (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = r → ¬ α ≤ ℬ.sup id := by
  classical
  refine ⟨fun h ↦ ⟨h.1, fun α hα ℬ hℬ hcard ↦ h.2 α hα ℬ hℬ hcard.le⟩,
    fun ⟨hmon, hex⟩ ↦ ⟨hmon, fun α hα ℬ hℬ hcard hle ↦ ?_⟩⟩
  have hsub : ℬ ⊆ (minimalMonomialFinset I).erase α := fun β hβ ↦
    Finset.mem_erase.mpr ⟨(hℬ β hβ).2, (hℬ β hβ).1⟩
  have hUcard : r ≤ ((minimalMonomialFinset I).erase α).card := by
    rw [Finset.card_erase_of_mem hα]; omega
  obtain ⟨ℬ', hℬ'U, hℬℬ', hℬ'card⟩ := finset_exists_superset_card_eq hsub hcard hUcard
  exact hex α hα ℬ' (fun β hβ ↦ let h := Finset.mem_erase.mp (hℬ'U hβ); ⟨h.2, h.1⟩)
    hℬ'card (hle.trans (Finset.sup_mono hℬℬ'))

end Core

section SetFamilyBridge

private noncomputable def indicatorExp {V : Type*} (b : Finset V) : V →₀ ℕ := by
  classical exact b.sum fun v ↦ Finsupp.single v 1

private lemma indicatorExp_support {V : Type*} (b : Finset V) : (indicatorExp b).support = b := by
  classical exact support_finset_sum_single_one b

private lemma indicatorExp_injective {V : Type*} : Function.Injective (indicatorExp (V := V)) := by
  intro b₁ b₂ h; have hs := congrArg Finsupp.support h
  rwa [indicatorExp_support, indicatorExp_support] at hs

private lemma indicatorExp_le_iff {V : Type*} {b₁ b₂ : Finset V} :
    indicatorExp b₁ ≤ indicatorExp b₂ ↔ b₁ ⊆ b₂ := by
  classical rw [indicatorExp, finset_sum_single_one_le_iff, indicatorExp_support, Finset.coe_subset]

private lemma indicatorExp_biUnion_eq_sup {V : Type*} [DecidableEq V] (ℬ : Finset (Finset V)) :
    indicatorExp (ℬ.biUnion id) = ℬ.sup indicatorExp := by
  classical
  induction ℬ using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, Finset.sup_empty]; ext v; simp [indicatorExp]; rfl
  | insert b ℬ' hb ih =>
      rw [Finset.biUnion_insert, Finset.sup_insert, id_eq, ← ih]
      ext v; simp only [indicatorExp, Finsupp.sup_apply]
      have happly (s : Finset V) :
          (s.sum fun w ↦ Finsupp.single w 1) v = if v ∈ s then 1 else 0 := by
        rw [sum_apply]; by_cases hv : v ∈ s
        · rw [ite_eq_left hv, Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · exact fun hnot ↦ False.elim (hnot hv)
        · rw [ite_eq_right hv, Finset.sum_eq_zero]
          exact fun w hw ↦ by simp [show w ≠ v from fun h ↦ hv (h ▸ hw)]
      rw [happly, happly, happly]
      by_cases h1 : v ∈ b <;> by_cases h2 : v ∈ ℬ'.biUnion id <;> simp [h1, h2]

variable {V R : Type*} [Finite V] [CommSemiring R] [Nontrivial R]

/-- For a `⊆`-antichain `B : Finset (Finset V)` over `[Nontrivial R]`, the minimal monomial
finset of `Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))` is the image of `B` under
indicator exponent vectors `b ↦ ∑ v ∈ b, Finsupp.single v 1`. -/
theorem minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain [DecidableEq V]
    (B : Finset (Finset V)) (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    minimalMonomialFinset (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))) =
      B.image (fun b ↦ b.sum fun v ↦ Finsupp.single v 1) := by
  classical
  let I : Ideal (MvPolynomial V R) := Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
  have hspan : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
      (indicatorExp '' (B : Set (Finset V)))) := by
    dsimp only [I]; congr 1; ext p; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨b, hb, hbp⟩ ↦ ⟨indicatorExp b, ⟨b, hb, rfl⟩,
        hbp ▸ (squarefreeMonomial_eq_monomial R b).symm⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hbp⟩ ↦ ⟨b, hb, hbp ▸ squarefreeMonomial_eq_monomial R b⟩⟩
  have hanti : IsAntichain (· ≤ ·) (indicatorExp '' (B : Set (Finset V))) := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne hle
    exact hne (congrArg indicatorExp (by
      by_contra hne_b; exact hB hb₁ hb₂ hne_b (indicatorExp_le_iff.mp hle)))
  have heq := (hI_mon.eq_minimalMonomialExponents_iff).mpr ⟨hanti, hspan⟩
  ext α
  rw [mem_minimalMonomialFinset_iff, ← heq, Set.mem_image, Finset.mem_image]
  exact exists_congr fun b ↦ and_congr_left fun _ ↦ Iff.rfl

/-- Over `[Nontrivial R]`, the minimal monomial finset of the squarefree monomial ideal generated by
a `⊆`-antichain `B` has cardinality `B.card`. -/
theorem card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain (B : Finset (Finset V))
    (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    (minimalMonomialFinset (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V))))).card =
      B.card := by
  classical
  rw [minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hB]
  exact Finset.card_image_of_injective B indicatorExp_injective

/-- Set-family bridge for `⊆`-antichains: over `[Nontrivial R]`, the squarefree monomial ideal
generated by a `⊆`-antichain `B` is `r`-cover-free iff `B` is an `r`-cover-free set family. -/
theorem isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff (r : ℕ) (B : Finset (Finset V))
    (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    IsCoverFreeMonomialIdeal r (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))) ↔
      B.IsCoverFree r := by
  classical
  let I : Ideal (MvPolynomial V R) := Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
  have hmin : minimalMonomialFinset I = B.image indicatorExp :=
    minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hB
  rw [isCoverFreeMonomialIdeal_iff, Finset.isCoverFree_iff]
  refine ⟨fun ⟨_, hcf⟩ ↦ ⟨fun a ha ↦ ?_, fun a ha ℬ hℬsub hcard hcov ↦ ?_⟩,
    fun ⟨_, hcf⟩ ↦ ⟨hI_mon, fun α hα ℬ hℬmem hcard hle ↦ ?_⟩⟩
  · have hIcf : IsCoverFreeMonomialIdeal r I := isCoverFreeMonomialIdeal_iff.mpr ⟨hI_mon, hcf⟩
    have ha_ne := hIcf.ne_zero_of_mem (hmin ▸ Finset.mem_image_of_mem _ ha)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact ha_ne (by ext v; simp [indicatorExp])
  · have hℬ_mem : ∀ β ∈ ℬ.image indicatorExp,
        β ∈ minimalMonomialFinset I ∧ β ≠ indicatorExp a := fun β hβ ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hβ; have hb' := Finset.mem_erase.mp (hℬsub hb)
      exact ⟨hmin ▸ Finset.mem_image_of_mem _ hb'.2, fun heq ↦ hb'.1 (indicatorExp_injective heq)⟩
    have hle : indicatorExp a ≤ (ℬ.image indicatorExp).sup id := by
      rw [Finset.sup_image, Function.comp_def]
      simpa only [id_eq, ← indicatorExp_biUnion_eq_sup] using indicatorExp_le_iff.mpr hcov
    exact hcf (indicatorExp a) (hmin ▸ Finset.mem_image_of_mem _ ha) (ℬ.image indicatorExp)
      hℬ_mem (Finset.card_image_le.trans hcard) hle
  · rw [hmin, Finset.mem_image] at hα; obtain ⟨a, ha, rfl⟩ := hα
    let ℬ₀ : Finset (Finset V) := ℬ.image Finsupp.support
    have hℬ_eq : ℬ = ℬ₀.image indicatorExp := by
      ext β; simp only [ℬ₀, Finset.mem_image]; refine ⟨fun hβ ↦ ?_, ?_⟩
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hmin ▸ (hℬmem β hβ).1)
        exact ⟨b, ⟨indicatorExp b, hβ, indicatorExp_support b⟩, rfl⟩
      · rintro ⟨b, ⟨γ, hγ, hb⟩, rfl⟩
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hmin ▸ (hℬmem γ hγ).1)
        rw [indicatorExp_support] at hb; rwa [← hb]
    have hℬ₀_sub : ℬ₀ ⊆ B.erase a := fun b hb ↦ by
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hmin ▸ (hℬmem γ hγ).1)
      rw [indicatorExp_support]
      exact Finset.mem_erase.mpr ⟨fun heq ↦ (hℬmem _ hγ).2 (congrArg indicatorExp heq), hc⟩
    have hcov : a ⊆ ℬ₀.biUnion id := by
      rw [← indicatorExp_le_iff, indicatorExp_biUnion_eq_sup]
      simpa only [hℬ_eq, Finset.sup_image, Function.comp_def, id_eq] using hle
    exact hcf a ha ℬ₀ hℬ₀_sub (Finset.card_image_le.trans hcard) hcov

/-- Set-family bridge for `k`-uniform families: over `[Nontrivial R]`, any `k`-uniform family
`B : Finset (Finset V)` gives an `r`-cover-free monomial ideal iff `B` is `r`-cover-free. -/
theorem isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq (r k : ℕ)
    (B : Finset (Finset V)) (hk : ∀ b ∈ B, b.card = k) :
    IsCoverFreeMonomialIdeal r (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))) ↔
      B.IsCoverFree r :=
  isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff r B fun b₁ hb₁ b₂ hb₂ hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hk b₁ hb₁, hk b₂ hb₂]))

/-- General squarefree monomial ideal equivalence: over `[Nontrivial R]`, any squarefree monomial
ideal `I` is `r`-cover-free iff `(minimalMonomialFinset I).image Finsupp.support` is
`r`-cover-free. -/
theorem IsSquarefreeMonomialIdeal.isCoverFreeMonomialIdeal_iff [DecidableEq V]
    {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) (r : ℕ) :
    IsCoverFreeMonomialIdeal r I ↔
      ((minimalMonomialFinset I).image Finsupp.support).IsCoverFree r := by
  classical
  obtain ⟨s, hs⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  have hI_mon : IsMonomialIdeal I := hI.isMonomialIdeal
  have hspan_mon : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
      (indicatorExp '' s)) := by
    rw [hs]; congr 1; ext p; simp only [Set.mem_image]
    exact ⟨fun ⟨b, hb, hbp⟩ ↦ ⟨indicatorExp b, ⟨b, hb, rfl⟩,
        hbp ▸ (squarefreeMonomial_eq_monomial R b).symm⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hbp⟩ ↦ ⟨b, hb, hbp ▸ squarefreeMonomial_eq_monomial R b⟩⟩
  have hsub_ind : ∀ α ∈ minimalMonomialFinset I, α = indicatorExp α.support := fun α hα ↦ by
    obtain ⟨b, _, rfl⟩ := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan_mon
      (mem_minimalMonomialFinset_iff.mp hα)
    rw [indicatorExp_support]
  let B : Finset (Finset V) := (minimalMonomialFinset I).image Finsupp.support
  have hB_anti : IsAntichain (· ⊆ ·) (B : Set (Finset V)) := by
    rintro b₁ hb₁ b₂ hb₂ hne hsub
    obtain ⟨α₁, hα₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨α₂, hα₂, rfl⟩ := Finset.mem_image.mp hb₂
    have hle : α₁ ≤ α₂ := by
      rw [hsub_ind α₁ hα₁, hsub_ind α₂ hα₂]; exact indicatorExp_le_iff.mpr hsub
    exact isAntichain_minimalMonomialExponents I (mem_minimalMonomialFinset_iff.mp hα₁)
      (mem_minimalMonomialFinset_iff.mp hα₂) (fun h ↦ hne (congrArg Finsupp.support h)) hle
  have hI_eq : I = Ideal.span (squarefreeMonomial R '' (B : Set (Finset V))) := by
    conv_lhs => rw [hI_mon.eq_span_minimalMonomialFinset]
    congr 1; ext p; simp only [Set.mem_image, Finset.mem_coe, B, Finset.mem_image]
    refine ⟨fun ⟨α, hα, hp⟩ ↦ ⟨α.support, ⟨α, hα, rfl⟩, ?_⟩,
      fun ⟨b, ⟨α, hα, hb⟩, hp⟩ ↦ ⟨α, hα, ?_⟩⟩
    · rw [squarefreeMonomial_eq_monomial]; change monomial (indicatorExp α.support) 1 = p
      rwa [← hsub_ind α hα]
    · subst hb; rw [squarefreeMonomial_eq_monomial] at hp
      change monomial (indicatorExp α.support) 1 = p at hp; rwa [← hsub_ind α hα] at hp
  conv_lhs => rw [hI_eq]
  exact isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff r B hB_anti

end SetFamilyBridge

end CoverFreeIdeals

/-! ### 3. Betti Characterization of Cover-Free Monomial Ideals -/

section BettiCharacterization

section Ungraded

private noncomputable def minimalEnum {V k : Type*} [Finite V] [Field k]
    (I : Ideal (MvPolynomial V k)) :
    Fin (minimalMonomialFinset I).card ≃ minimalMonomialFinset I :=
  (minimalMonomialFinset I).equivFin.symm

private noncomputable def minimalExps {V k : Type*} [Finite V] [Field k]
    (I : Ideal (MvPolynomial V k)) (i : Fin (minimalMonomialFinset I).card) : V →₀ ℕ :=
  (minimalEnum I i).val

private lemma ideal_eq_span_minimalExps {V k : Type*} [Finite V] [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    I = Ideal.span (Set.range fun i : Fin (minimalMonomialFinset I).card ↦
      monomial (minimalExps I i) (1 : k)) := by
  conv_lhs => rw [hI.eq_span_minimalMonomialFinset]
  congr 1; ext q; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
  exact ⟨fun ⟨α, hα, hq⟩ ↦ ⟨(minimalEnum I).symm ⟨α, hα⟩, by simpa [minimalExps] using hq⟩,
    fun ⟨i, hi⟩ ↦ ⟨minimalExps I i, (minimalEnum I i).property, hi⟩⟩

private lemma card_subset_eq_choose (p s : ℕ) :
    Fintype.card {A : Finset (Fin p) // A.card = s} = p.choose s := by
  classical
  have heq : {A : Finset (Fin p) // A.card = s} ≃
      Finset.powersetCard s (Finset.univ : Finset (Fin p)) :=
    { toFun := fun A ↦ ⟨A.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A.val, A.property⟩⟩
      invFun := fun A ↦ ⟨A.val, (Finset.mem_powersetCard.mp A.property).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma taylorDifferential_comp_eq_zero_iff {V : Type uV} {k : Type uR}
    [Finite V] [Field k] (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    (∀ f : taylorTerm V k (Fin (minimalMonomialFinset I).card) s ⟶
        TauCeti.mvPolyResidueModule V k,
        taylorDifferential V k (minimalExps I) s ≫ f = 0) ↔
      ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
        (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = s → ¬ α ≤ ℬ.sup id := by
  classical
  let e := minimalEnum I
  let m := minimalExps I
  have hm_inj : Function.Injective m := fun i j h ↦ e.injective (Subtype.ext h)
  rw [← TauCeti.forall_comp_freeHomResidue_eq_zero_iff (taylorDifferential V k m s)]
  have hentry : ∀ (A : {A : Finset (Fin (minimalMonomialFinset I).card) // A.card = s + 1})
    (B : {B : Finset (Fin (minimalMonomialFinset I).card) // B.card = s}),
      (MvPolynomial.constantCoeff
          (((taylorDifferential V k m s).hom (DirectSum.lof (MvPolynomial V k) _ _ A 1)) B) ≠ 0) ↔
        ∃ a ∈ A.val, A.val.erase a = B.val ∧ m a ≤ (A.val.erase a).sup m := by
    intro A B; rw [taylorDifferential, ModuleCat.hom_ofHom]
    by_cases her : ∃ a ∈ A.val, A.val.erase a = B.val
    · obtain ⟨a, ha, hAB⟩ := her
      rw [PaperLib.MonomialResolution.mvPolyTaylorDiff_lof_one_apply_of_erase V k m A B ha hAB,
        MvPolynomial.constantCoeff_monomial]
      have hne_sign : ((-1 : k) ^ PaperLib.MonomialResolution.taylorSignCount A.val a) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsup_eq : A.val.sup m = m a ⊔ (A.val.erase a).sup m := by
        conv_lhs => rw [← Finset.insert_erase ha, Finset.sup_insert]
      have hdiff0 : PaperLib.MonomialResolution.subsetQuotExp m A.val B.val = 0 ↔
          m a ≤ (A.val.erase a).sup m := by
        rw [PaperLib.MonomialResolution.subsetQuotExp_def,
          PaperLib.MonomialResolution.subsetLcmExp_def,
          PaperLib.MonomialResolution.subsetLcmExp_def,
          tsub_eq_zero_iff_le, ← hAB, hsup_eq, sup_le_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl⟩⟩
      constructor
      · intro hcc; split_ifs at hcc with h0
        · exact ⟨a, ha, hAB, hdiff0.mp h0⟩
        · exact False.elim (hcc rfl)
      · rintro ⟨a', ha', hAB', hle'⟩
        have ha_eq : a' = a := by
          by_contra hne
          have hmem : a ∈ A.val.erase a' := Finset.mem_erase.mpr ⟨Ne.symm hne, ha⟩
          rw [hAB', ← hAB] at hmem; exact Finset.notMem_erase a A.val hmem
        subst ha_eq; rw [ite_eq_left (hdiff0.mpr hle')]; exact hne_sign
    · push Not at her
      rw [PaperLib.MonomialResolution.mvPolyTaylorDiff_lof_one_apply_of_not_erase V k m A B her,
        map_zero]
      exact ⟨fun h ↦ False.elim (h rfl), fun ⟨a, ha, hAB, _⟩ ↦ False.elim (her a ha hAB)⟩
  refine ⟨fun hzero α hα ℬ hℬmem hℬcard hle ↦ ?_, fun hcf A B ↦ ?_⟩
  · let a : Fin (minimalMonomialFinset I).card := e.symm ⟨α, hα⟩
    have ha_val : m a = α := by dsimp [m, minimalExps, a, e]; simp
    let A₀ := ℬ.attach.image fun β ↦ e.symm ⟨β.val, (hℬmem β.val β.property).1⟩
    have ha_not_A₀ : a ∉ A₀ := fun ha_mem ↦ by
      obtain ⟨β, _, heq⟩ := Finset.mem_image.mp ha_mem
      exact (hℬmem β.val β.property).2 (by simpa [a, e] using congrArg (fun i ↦ (e i).val) heq)
    have hA₀_card : A₀.card = s := by
      rw [← hℬcard, ← Finset.card_attach (s := ℬ)]
      exact Finset.card_image_of_injective _ fun β₁ β₂ h ↦ Subtype.ext
        (by simpa [e] using congrArg (fun i ↦ (e i).val) h)
    let A : {A : Finset (Fin (minimalMonomialFinset I).card) // A.card = s + 1} :=
      ⟨insert a A₀, by rw [Finset.card_insert_of_notMem ha_not_A₀, hA₀_card]⟩
    have hsup_eq : A₀.sup m = ℬ.sup id := by
      rw [Finset.sup_image]
      have hcongr : ∀ x ∈ ℬ.attach,
          (m ∘ fun β : ℬ ↦ e.symm ⟨β.val, (hℬmem β.val β.property).1⟩) x = id x.val := fun x _ ↦ by
        simp [m, minimalExps, e]
      rw [Finset.sup_congr rfl hcongr, Finset.sup_attach]
    exact ((hentry A ⟨A₀, hA₀_card⟩).mpr ⟨a, Finset.mem_insert_self a A₀,
      Finset.erase_insert ha_not_A₀,
      by rw [Finset.erase_insert ha_not_A₀, ha_val, hsup_eq]; exact hle⟩)
      (hzero A ⟨A₀, hA₀_card⟩)
  · by_contra hcc; obtain ⟨a, ha, _, hle⟩ := (hentry A B).mp hcc
    let ℬ : Finset (V →₀ ℕ) := (A.val.erase a).image m
    have hℬmem : ∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ m a := fun β hβ ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hβ
      exact ⟨(e b).property, fun h ↦ (Finset.mem_erase.mp hb).1 (hm_inj h)⟩
    have hℬcard : ℬ.card = s := by
      rw [Finset.card_image_of_injective _ hm_inj, Finset.card_erase_of_mem ha, A.property,
        Nat.add_sub_cancel]
    have hsup_eq : ℬ.sup id = (A.val.erase a).sup m := by rw [Finset.sup_image]; rfl
    exact hcf (m a) (e a).property ℬ hℬmem hℬcard (hsup_eq ▸ hle)

private lemma exists_taylorDifferential_comp_ne_zero_iff {V : Type uV} {k : Type uR}
    [Finite V] [Field k] (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    (∃ f : taylorTerm V k (Fin (minimalMonomialFinset I).card) s ⟶ TauCeti.mvPolyResidueModule V k,
        taylorDifferential V k (minimalExps I) s ≫ f ≠ 0) ↔
      ¬ (∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
        (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = s → ¬ α ≤ ℬ.sup id) := by
  simpa only [not_forall] using not_iff_not.mpr (taylorDifferential_comp_eq_zero_iff I s)

variable {V : Type uV} {k : Type uR} [Finite V] [Field k]

private lemma finite_taylor_hom (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    FiniteDimensional k
      ((taylorProjectiveResolution V k (minimalExps I)).complex.X s ⟶
        TauCeti.mvPolyResidueModule V k) := by
  rw [taylorProjectiveResolution_complex_X, taylorTerm_def]; infer_instance

private lemma finrank_taylor_hom (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    Module.finrank k
        ((taylorProjectiveResolution V k (minimalExps I)).complex.X s ⟶
          TauCeti.mvPolyResidueModule V k) =
      (minimalMonomialFinset I).card.choose s := by
  rw [taylorProjectiveResolution_complex_X, taylorTerm_def,
    TauCeti.finrank_freeHomResidue_eq_card, card_subset_eq_choose]

private lemma mvPolyTotalBetti_quotient_eq_minimalExps {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (s : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule
        (Ideal.span (Set.range fun i : Fin (minimalMonomialFinset I).card ↦
          monomial (minimalExps I i) (1 : k)))) s :=
  congrArg (fun J ↦ TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J) s)
    (ideal_eq_span_minimalExps hI)

/-- Universal binomial Betti upper bound: for any monomial ideal `I` with `p` minimal generators,
`mvPolyTotalBetti (mvPolyQuotientModule I) s ≤ p.choose s` for all `s : ℕ`. -/
theorem mvPolyTotalBetti_quotient_le_choose {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (s : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s ≤
      (minimalMonomialFinset I).card.choose s := by
  let R := taylorProjectiveResolution V k (minimalExps I)
  have hle : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule
      (Ideal.span (Set.range fun i : Fin (minimalMonomialFinset I).card ↦
        monomial (minimalExps I i) (1 : k)))) s ≤
      Module.finrank k (R.complex.X s ⟶ TauCeti.mvPolyResidueModule V k) := by
    rw [TauCeti.mvPolyTotalBetti_def]
    exact @TauCeti.finrank_ext_le_finrank_hom _ _ _ k _ _ _ _ _ R s (finite_taylor_hom I s)
  rw [mvPolyTotalBetti_quotient_eq_minimalExps hI s]
  exact hle.trans_eq (finrank_taylor_hom I s)

/-- Total Betti characterization of cover-free monomial ideals across all degrees `s ≤ r`. -/
theorem isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (r : ℕ) :
    IsCoverFreeMonomialIdeal r I ↔
      ∀ s ≤ r, TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s =
        (minimalMonomialFinset I).card.choose s := by
  let R := taylorProjectiveResolution V k (minimalExps I)
  constructor
  · intro hcf s hs
    have hC : ∀ t ≤ r, ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
        (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = t → ¬ α ≤ ℬ.sup id :=
      fun t ht α hα ℬ hℬ hcard ↦ hcf.2 α hα ℬ hℬ (hcard ▸ ht)
    rw [mvPolyTotalBetti_quotient_eq_minimalExps hI s, TauCeti.mvPolyTotalBetti_def]
    cases s with
    | zero =>
        have h0 := (taylorDifferential_comp_eq_zero_iff I 0).mpr (hC 0 (Nat.zero_le r))
        rw [TauCeti.finrank_ext_eq_finrank_hom_zero_of_differential_comp_eq_zero k R
          (fun f ↦ by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact h0 f),
          finrank_taylor_hom I 0]
    | succ n =>
        have hn1 := (taylorDifferential_comp_eq_zero_iff I (n + 1)).mpr (hC (n + 1) hs)
        have hn := (taylorDifferential_comp_eq_zero_iff I n).mpr (hC n (Nat.le_of_succ_le hs))
        rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero k R n
          (fun f ↦ by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hn1 f)
          (fun g ↦ by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hn g),
          finrank_taylor_hom I (n + 1)]
  · intro hbetti_eq
    refine ⟨hI, fun α hα ℬ hℬ hcard ↦ ?_⟩
    set s := ℬ.card; by_contra hle
    obtain ⟨f, hf⟩ := (exists_taylorDifferential_comp_ne_zero_iff I s).mpr
      fun hall ↦ hall α hα ℬ hℬ rfl hle
    have hlt : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s <
        (minimalMonomialFinset I).card.choose s := by
      rw [mvPolyTotalBetti_quotient_eq_minimalExps hI s, TauCeti.mvPolyTotalBetti_def,
        ← finrank_taylor_hom I s]
      exact @TauCeti.finrank_ext_lt_finrank_hom_of_differential_comp_ne_zero _ _ _ k _ _ _ _ _ R s
        (finite_taylor_hom I s)
        ⟨f, by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hf⟩
    exact hlt.ne (hbetti_eq s hcard)

/-- Single-degree total Betti characterization: when `r + 1 ≤ (minimalMonomialFinset I).card`,
`IsCoverFreeMonomialIdeal r I` is equivalent to
`mvPolyTotalBetti (mvPolyQuotientModule I) r = p.choose r`. -/
theorem isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) {r : ℕ} (hr : r + 1 ≤ (minimalMonomialFinset I).card) :
    IsCoverFreeMonomialIdeal r I ↔
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) r =
        (minimalMonomialFinset I).card.choose r := by
  let R := taylorProjectiveResolution V k (minimalExps I)
  constructor
  · intro hcf; exact (isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI r).mp hcf r le_rfl
  · intro hbetti
    rw [isCoverFreeMonomialIdeal_iff_exact hr]; refine ⟨hI, ?_⟩
    by_contra hnot
    obtain ⟨f, hf⟩ := (exists_taylorDifferential_comp_ne_zero_iff I r).mpr hnot
    have hlt : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) r <
        (minimalMonomialFinset I).card.choose r := by
      rw [mvPolyTotalBetti_quotient_eq_minimalExps hI r, TauCeti.mvPolyTotalBetti_def,
        ← finrank_taylor_hom I r]
      exact @TauCeti.finrank_ext_lt_finrank_hom_of_differential_comp_ne_zero _ _ _ k _ _ _ _ _ R r
        (finite_taylor_hom I r)
        ⟨f, by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hf⟩
    exact hlt.ne hbetti

end Ungraded

section Graded

universe u

variable {V k : Type u} [Finite V] [Field k]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Graded total Betti characterization across all degrees `s ≤ r`. -/
theorem isCoverFreeMonomialIdeal_iff_forall_polyTotalBetti_eq {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (r : ℕ) :
    IsCoverFreeMonomialIdeal r I ↔
      ∀ s ≤ r, TauCeti.polyTotalBetti
          (TauCeti.quotientIdealObj V k I
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) s =
        (minimalMonomialFinset I).card.choose s := by
  simp_rw [TauCeti.polyTotalBetti_eq_mvPolyTotalBetti]
  exact isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI r

/-- Single-degree graded total Betti characterization when
`r + 1 ≤ (minimalMonomialFinset I).card`. -/
theorem isCoverFreeMonomialIdeal_iff_polyTotalBetti_eq_of_le {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) {r : ℕ} (hr : r + 1 ≤ (minimalMonomialFinset I).card) :
    IsCoverFreeMonomialIdeal r I ↔
      TauCeti.polyTotalBetti
          (TauCeti.quotientIdealObj V k I
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) r =
        (minimalMonomialFinset I).card.choose r := by
  rw [TauCeti.polyTotalBetti_eq_mvPolyTotalBetti]
  exact isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le hI hr

end Graded

end BettiCharacterization

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness on `MvPolynomial (Fin 6) ℚ` -/

section ConcreteWitness

/-- Concrete non-vacuity and sharpness witness on `MvPolynomial (Fin 6) ℚ`:
for `B = {{0, 1, 4}, {0, 2, 5}, {1, 2, 3}, {3, 4, 5}}` and
`I = Ideal.span (squarefreeMonomial ℚ '' (B : Set _))`, `I` is `2`-cover-free with total Betti
numbers `1, 4, 6` in degrees `0, 1, 2`, whereas `I` is not `3`-cover-free and exhibits the strict
Betti drop `mvPolyTotalBetti (mvPolyQuotientModule I) 3 < 4`. -/
theorem witness_coverFreeMonomialIdeal_finSix_rat :
    let B : Finset (Finset (Fin 6)) := {{0, 1, 4}, {0, 2, 5}, {1, 2, 3}, {3, 4, 5}}
    let I : Ideal (MvPolynomial (Fin 6) ℚ) :=
      Ideal.span (squarefreeMonomial ℚ '' (B : Set (Finset (Fin 6))))
    IsCoverFreeMonomialIdeal 2 I ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 0 = 1 ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 1 = 4 ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 2 = 6 ∧
      ¬ IsCoverFreeMonomialIdeal 3 I ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 < 4 := by
  let b₁ : Finset (Fin 6) := {0, 1, 4}
  let b₂ : Finset (Fin 6) := {0, 2, 5}
  let b₃ : Finset (Fin 6) := {1, 2, 3}
  let b₄ : Finset (Fin 6) := {3, 4, 5}
  let B : Finset (Finset (Fin 6)) := {b₁, b₂, b₃, b₄}
  let I : Ideal (MvPolynomial (Fin 6) ℚ) :=
    Ideal.span (squarefreeMonomial ℚ '' (B : Set (Finset (Fin 6))))
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
  have hunif : ∀ b ∈ B, b.card = 3 := by
    intro b hb; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hanti : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin 6))) := fun a ha b hb hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hunif a ha, hunif b hb]))
  have hcardB : B.card = 4 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  have hp : (minimalMonomialFinset I).card = 4 := by
    rw [card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hanti, hcardB]
  have hinter : ∀ a ∈ B, ∀ b ∈ B, b ≠ a → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne; simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (hne rfl) | decide
  have hB2 : B.IsCoverFree 2 := by
    rw [Finset.isCoverFree_iff]
    refine ⟨fun a ha ↦ Finset.card_pos.mp (by rw [hunif a ha]; omega),
      fun a ha ℬ hℬ hcard hcov ↦ ?_⟩
    have ha_sub : a ⊆ ℬ.biUnion (fun b ↦ a ∩ b) := fun v hv ↦ by
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp (hcov hv)
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_inter.mpr ⟨hv, hvb⟩⟩
    have hle1 : a.card ≤ ∑ b ∈ ℬ, (a ∩ b).card :=
      (Finset.card_le_card ha_sub).trans Finset.card_biUnion_le
    have hle2 : ∑ b ∈ ℬ, (a ∩ b).card ≤ ℬ.card :=
      (Finset.sum_le_sum fun b hb ↦
        let hb' := Finset.mem_erase.mp (hℬ hb); hinter a ha b hb'.2 hb'.1).trans (by simp)
    have hac : a.card = 3 := hunif a ha
    omega
  have hI2 : IsCoverFreeMonomialIdeal 2 I :=
    (isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq 2 3 B hunif).mpr hB2
  have hbetti_eq : ∀ s ≤ 2,
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s = Nat.choose 4 s := fun s hs ↦ by
    have h := (isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI_mon 2).mp hI2 s hs
    simpa [hp] using h
  have hnotB3 : ¬ B.IsCoverFree 3 := by
    intro hB3; rw [Finset.isCoverFree_iff] at hB3
    have hb₁B : b₁ ∈ B := by simp [B]
    let ℬ : Finset (Finset (Fin 6)) := {b₂, b₃, b₄}
    have hℬsub : ℬ ⊆ B.erase b₁ := fun x hx ↦ by
      simp only [ℬ, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by decide, by simp [B]⟩
    have hℬcard : ℬ.card ≤ 3 := (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le b₃ ({b₄} : Finset (Finset (Fin 6))); simp at this ⊢; omega)
    have hcov : b₁ ⊆ ℬ.biUnion id := fun v hv ↦ by
      fin_cases v <;> simp_all [b₁, b₂, b₃, b₄, ℬ]
    exact hB3.2 b₁ hb₁B ℬ hℬsub hℬcard hcov
  have hnotI3 : ¬ IsCoverFreeMonomialIdeal 3 I := by
    rw [isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq 3 3 B hunif]; exact hnotB3
  have hb3_le : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 ≤ 4 := by
    have hle := mvPolyTotalBetti_quotient_le_choose hI_mon 3; rw [hp] at hle
    exact hle.trans_eq (by decide)
  have hb3_ne : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 ≠ 4 := fun heq ↦ by
    apply hnotI3
    rw [isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le hI_mon (by omega), hp]
    exact heq.trans (by decide)
  exact ⟨hI2, (hbetti_eq 0 (by omega)).trans (by decide),
    (hbetti_eq 1 (by omega)).trans (by decide), (hbetti_eq 2 (by omega)).trans (by decide),
    hnotI3, lt_of_le_of_ne hb3_le hb3_ne⟩

end ConcreteWitness

end MvPolynomial
end
