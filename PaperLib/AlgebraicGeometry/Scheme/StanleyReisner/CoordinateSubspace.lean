module

public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Coordinate Subspace Schemes and Affine Stanley–Reisner Schemes

This module develops the affine algebraic geometry of coordinate subspaces and Stanley–Reisner
face rings over arbitrary commutative semirings (and commutative rings for quotients and schemes)
`R` and vertex types `ι`, bridging `PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner`
and `PaperLib.RingTheory.StanleyReisner.Defs` to `AlgebraicGeometry.Scheme`.

It establishes: (1) coordinate projections `coordProj R S`, kernel `ker_coordProj`, choice-free
quotient equivalences `quotientCoordVarIdealComplAlgEquiv R S`, and surjective face homomorphisms
`stanleyReisnerToFace R hS`; (2) coordinate subspace schemes `coordSubspaceScheme R S`, affine
Stanley–Reisner schemes `stanleyReisnerScheme R F` (and simplicial complex specializations), ambient
and functorial/face closed immersions, `[Finite ι]` face and facet zero-locus decompositions,
reducedness, nonemptiness iff `F ≠ ⊥`, emptiness at `⊥`, and `stanleyReisnerTopIso R`; (3) fiber
product decompositions of simplicial joins over `Spec (.of R)` via `pullbackSpecIso`; and (4)
`Fin 3` witnesses separating `IsIntegral` (`⊤`) from `IsReduced` + `Nonempty` + `¬ IsIntegral`
(`⊥`).

## Main definitions

- `PaperLib.MvPolynomial.coordProj`, `PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv`,
  `PaperLib.MvPolynomial.stanleyReisnerToFace`, `PaperLib.MvPolynomial.stanleyReisnerTopAlgEquiv`:
  coordinate projections, quotient equivalences, face homomorphisms, and top equivalence.
- `PaperLib.AlgebraicGeometry.specIsoOfAlgEquiv`,
  `PaperLib.AlgebraicGeometry.coordSubspaceScheme`, `PaperLib.AlgebraicGeometry.coordSubspaceι`,
  `PaperLib.AlgebraicGeometry.coordSubspaceIsoSpec`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerScheme`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerToSpec`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerι`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerSchemeMap`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerFaceι`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerTopIso`: coordinate subspace schemes, affine
  Stanley–Reisner schemes, closed immersions, and transition morphisms.
- `PaperLib.AlgebraicGeometry.stanleyReisnerSumJoinFst`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerSumJoinSnd`,
  `PaperLib.AlgebraicGeometry.stanleyReisnerSumJoinIsoPullback`,
  `PaperLib.PreAbstractSimplicialComplex.stanleyReisnerScheme`,
  `PaperLib.PreAbstractSimplicialComplex.stanleyReisnerJoinIsoPullback`,
  `PaperLib.AbstractSimplicialComplex.stanleyReisnerScheme`,
  `PaperLib.AbstractSimplicialComplex.stanleyReisnerJoinIsoPullback`: join projections, fiber
  product isomorphisms, and simplicial complex specializations.

## Main results

- `PaperLib.MvPolynomial.ker_coordProj`,
  `PaperLib.MvPolynomial.stanleyReisnerIdeal_le_coordVarIdeal_compl`,
  `PaperLib.MvPolynomial.ker_stanleyReisnerToFace`: kernel and ideal-containment characterizations.
- `PaperLib.AlgebraicGeometry.range_coordSubspaceι`,
  `PaperLib.AlgebraicGeometry.range_stanleyReisnerι`,
  `PaperLib.AlgebraicGeometry.zeroLocus_stanleyReisnerIdeal_eq_biUnion`,
  `PaperLib.AlgebraicGeometry.zeroLocus_stanleyReisnerIdeal_eq_biUnion_isFacet`,
  `PaperLib.AlgebraicGeometry.range_stanleyReisnerι_eq_biUnion`,
  `PaperLib.AlgebraicGeometry.range_stanleyReisnerι_eq_biUnion_isFacet`,
  `PaperLib.AlgebraicGeometry.range_stanleyReisnerFaceι`,
  `PaperLib.AlgebraicGeometry.image_stanleyReisnerι_range_stanleyReisnerFaceι`: Zariski
  zero-locus and `[Finite ι]` face/facet decompositions.
- `PaperLib.AlgebraicGeometry.isReduced_coordSubspaceScheme`,
  `PaperLib.AlgebraicGeometry.isReduced_stanleyReisnerScheme`,
  `PaperLib.AlgebraicGeometry.nonempty_stanleyReisnerScheme_iff`,
  `PaperLib.AlgebraicGeometry.isEmpty_stanleyReisnerScheme_bot`,
  `PaperLib.AlgebraicGeometry.isPullback_stanleyReisnerSumJoin`: reducedness, nonemptiness,
  emptiness at `⊥`, and join pullback square.
- `PaperLib.AbstractSimplicialComplex.isIntegral_stanleyReisnerScheme_top`,
  `PaperLib.AbstractSimplicialComplex.isIntegral_stanleyReisnerScheme_top_fin_three`,
  `PaperLib.AbstractSimplicialComplex.isReduced_stanleyReisnerScheme_bot_fin_three`,
  `PaperLib.AbstractSimplicialComplex.nonempty_stanleyReisnerScheme_bot_fin_three`,
  `PaperLib.AbstractSimplicialComplex.not_isIntegral_stanleyReisnerScheme_bot_fin_three`,
  `PaperLib.AbstractSimplicialComplex.exists_isIntegral_stanleyReisnerScheme_fin_three`,
  `PaperLib.AbstractSimplicialComplex.exists_not_isIntegral_stanleyReisnerScheme_fin_three`:
  `Fin 3` witnesses separating `IsIntegral` from `IsReduced` and `Nonempty`.

## References

- R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics,
  Vol. 41, Birkhäuser, Boston, 1996, `doi:10.1007/b139094`.
- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, rev. ed., Cambridge Studies in Advanced
  Mathematics, Vol. 39, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`.
- E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics,
  Vol. 227, Springer, New York, 2005, `doi:10.1007/b138602`.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics, Vol. 260, Springer,
  London, 2011, `doi:10.1007/978-0-85729-106-6`.
- R. Fröberg, *On Stanley–Reisner rings*, Banach Center Publications 26 (1990), no. 2, 57–70,
  `MR1171260`, `Zbl 0724.13012` (`https://eudml.org/doc/262598`; DOI suffix `-26-2-57-70` under
  prefix `10.4064`).

## Tags

Stanley-Reisner ring, Stanley-Reisner scheme, coordinate subspace, affine scheme, simplicial join,
fiber product, reduced scheme, integral scheme
-/

public section

open CategoryTheory Limits

namespace PaperLib

/-! ### 1. Coordinate Subspace Projection, Quotient Equivalence, and Face Homomorphisms -/

namespace MvPolynomial

open _root_.MvPolynomial

section CommSemiring
variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- Coordinate `R`-algebra projection `MvPolynomial ι R →ₐ[R] MvPolynomial ↥S R` sending `X i` to
`X ⟨i, hi⟩` for `i ∈ S` and to `0` for `i ∉ S`. -/
noncomputable def coordProj (S : Set ι) :
    _root_.MvPolynomial ι R →ₐ[R] _root_.MvPolynomial ↥S R :=
  killCompl Subtype.val_injective

/-- Unfolding identity for `coordProj R S` in terms of `killCompl`. -/
lemma coordProj_def (S : Set ι) :
    coordProj R S = killCompl (R := R) (f := (Subtype.val : ↥S → ι)) Subtype.val_injective := (rfl)

/-- `coordProj R S` fixes constant polynomials `C r`. -/
@[grind =] lemma coordProj_C (S : Set ι) (r : R) : coordProj R S (C r) = C r :=
  killCompl_C Subtype.val_injective r

/-- `coordProj R S` is left-inverse to `rename Subtype.val`. -/
@[simp, grind =] lemma coordProj_rename_subtypeVal (S : Set ι) (p : _root_.MvPolynomial ↥S R) :
    coordProj R S (rename Subtype.val p) = p := killCompl_rename_app Subtype.val_injective p

/-- Pointfree left-inverse identity `(coordProj R S).comp (rename Subtype.val) = AlgHom.id`. -/
@[simp] lemma coordProj_comp_rename_subtypeVal (S : Set ι) :
    (coordProj R S).comp (rename Subtype.val) = AlgHom.id R (_root_.MvPolynomial ↥S R) :=
  killCompl_comp_rename Subtype.val_injective

/-- For `i ∈ S`, `coordProj R S` sends the indeterminate `X i` to `X ⟨i, hi⟩`. -/
@[simp, grind =] lemma coordProj_X_mem {S : Set ι} {i : ι} (hi : i ∈ S) :
    coordProj R S (X i) = X ⟨i, hi⟩ := by
  rw [← rename_X (R := R) Subtype.val (⟨i, hi⟩ : ↥S), coordProj_rename_subtypeVal]

/-- For `i ∉ S`, `coordProj R S` sends the indeterminate `X i` to `0`. -/
@[simp, grind =] lemma coordProj_X_notMem {S : Set ι} {i : ι} (hi : i ∉ S) :
    coordProj R S (X i) = 0 := by
  have hnot : i ∉ Set.range (Subtype.val : ↥S → ι) := by rwa [Subtype.range_coe]
  rw [coordProj_def, killCompl, aeval_X, dite_eq_right hnot]

/-- The `d`-th coefficient of `coordProj R S p` is the `d.mapDomain Subtype.val`-th coefficient of
`p`. -/
lemma coeff_coordProj (S : Set ι) (p : _root_.MvPolynomial ι R) (d : ↥S →₀ ℕ) :
    (coordProj R S p).coeff d = p.coeff (d.mapDomain Subtype.val) :=
  coeff_killCompl Subtype.val_injective

/-- `coordProj R S` is surjective, with right inverse `rename Subtype.val`. -/
theorem coordProj_surjective (S : Set ι) : Function.Surjective (coordProj R S) :=
  fun p ↦ ⟨rename Subtype.val p, coordProj_rename_subtypeVal R S p⟩

/-- For every face `S ∈ F`, `stanleyReisnerIdeal R F ≤ coordVarIdeal R Sᶜ`. -/
theorem stanleyReisnerIdeal_le_coordVarIdeal_compl {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) : stanleyReisnerIdeal R F ≤ coordVarIdeal R Sᶜ := by
  rw [stanleyReisnerIdeal_eq_iInf_coordVarIdeal_compl]; exact iInf₂_le S hS

end CommSemiring

section CommRing
variable (R : Type*) [CommRing R] {ι : Type*}

/-- The kernel of `coordProj R S` is `coordVarIdeal R Sᶜ`. -/
@[simp, grind =] theorem ker_coordProj (S : Set ι) :
    RingHom.ker (coordProj R S : _root_.MvPolynomial ι R →+* _root_.MvPolynomial ↥S R) =
      coordVarIdeal R Sᶜ := by
  ext f; rw [RingHom.mem_ker, AlgHom.coe_toRingHom, mem_coordVarIdeal_iff]
  refine ⟨fun hf m hm ↦ ?_, fun hf ↦ ?_⟩
  · by_contra! hzero
    have hsub : (m.support : Set ι) ⊆ Set.range (Subtype.val : ↥S → ι) := by
      rw [Subtype.range_coe]; intro i hi; by_contra hiS
      exact Finsupp.mem_support_iff.mp hi (hzero i hiS)
    let d : ↥S →₀ ℕ := m.comapDomain Subtype.val Subtype.val_injective.injOn
    have hd := Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective m hsub
    exact mem_support_iff.mp hm (by rw [← hd, ← coeff_coordProj R S f d, hf]; rfl)
  · ext d; change (coordProj R S f).coeff d = 0; rw [coeff_coordProj]
    by_contra hne
    obtain ⟨i, hiS, hmi⟩ := hf (d.mapDomain Subtype.val) (mem_support_iff.mpr hne)
    exact hmi (Finsupp.mapDomain_of_notMem_range d i (by rwa [Subtype.range_coe]))

private lemma liftₐ_mk_eq {A B : Type*} [CommRing A] [Semiring B] [Algebra R A] [Algebra R B]
    (I : Ideal A) (φ : A →ₐ[R] B) (hφ : ∀ a ∈ I, φ a = 0) (a : A) :
    Ideal.Quotient.liftₐ I φ hφ (Ideal.Quotient.mk I a) = φ a := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- `coordProj R S` vanishes on `coordVarIdeal R Sᶜ`. -/
lemma coordProj_eq_zero_of_mem_coordVarIdeal_compl {S : Set ι} {p : _root_.MvPolynomial ι R}
    (hp : p ∈ coordVarIdeal R Sᶜ) : coordProj R S p = 0 :=
  RingHom.mem_ker.mp ((ker_coordProj R S).symm ▸ hp)

/-- Explicit `R`-algebra isomorphism `(MvPolynomial ι R ⧸ coordVarIdeal R Sᶜ) ≃ₐ[R]
MvPolynomial ↥S R` induced by `coordProj R S` and `rename Subtype.val`. -/
noncomputable def quotientCoordVarIdealComplAlgEquiv (S : Set ι) :
    (_root_.MvPolynomial ι R ⧸ coordVarIdeal R Sᶜ) ≃ₐ[R] _root_.MvPolynomial ↥S R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (coordVarIdeal R Sᶜ) (coordProj R S)
      fun _ hp ↦ coordProj_eq_zero_of_mem_coordVarIdeal_compl R hp)
    ((Ideal.Quotient.mkₐ R (coordVarIdeal R Sᶜ)).comp (rename Subtype.val))
    (algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [liftₐ_mk_eq R, coordProj_X_mem R i.property])
    (Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]; rw [liftₐ_mk_eq R]
      by_cases hi : i ∈ S
      · rw [coordProj_X_mem R hi, rename_X]
      · rw [coordProj_X_notMem R hi, map_zero, map_zero]; symm
        rw [Ideal.Quotient.eq_zero_iff_mem, coordVarIdeal_def]
        exact Ideal.subset_span ⟨i, hi, rfl⟩)

/-- Unfolding identity for `(quotientCoordVarIdealComplAlgEquiv R S).toAlgHom` via
`Ideal.Quotient.liftₐ`. -/
lemma quotientCoordVarIdealComplAlgEquiv_def (S : Set ι) :
    (quotientCoordVarIdealComplAlgEquiv R S).toAlgHom =
      Ideal.Quotient.liftₐ (coordVarIdeal R Sᶜ) (coordProj R S)
        fun _ hp ↦ coordProj_eq_zero_of_mem_coordVarIdeal_compl R hp := (rfl)

/-- `quotientCoordVarIdealComplAlgEquiv R S` sends the quotient class of `p` to
`coordProj R S p`. -/
@[simp, grind =] lemma quotientCoordVarIdealComplAlgEquiv_mk (S : Set ι)
    (p : _root_.MvPolynomial ι R) :
    quotientCoordVarIdealComplAlgEquiv R S (Ideal.Quotient.mk (coordVarIdeal R Sᶜ) p) =
      coordProj R S p :=
  liftₐ_mk_eq R (coordVarIdeal R Sᶜ) (coordProj R S)
    (fun _ hp ↦ coordProj_eq_zero_of_mem_coordVarIdeal_compl R hp) p

/-- The inverse of `quotientCoordVarIdealComplAlgEquiv R S` sends `p` to the quotient class of
`rename Subtype.val p`. -/
@[simp, grind =] lemma quotientCoordVarIdealComplAlgEquiv_symm_apply (S : Set ι)
    (p : _root_.MvPolynomial ↥S R) :
    (quotientCoordVarIdealComplAlgEquiv R S).symm p =
      Ideal.Quotient.mk (coordVarIdeal R Sᶜ) (rename Subtype.val p) := (rfl)

/-- The inverse of `quotientCoordVarIdealComplAlgEquiv R S` sends `X i` to the quotient class of
`X i.1`. -/
@[grind =] lemma quotientCoordVarIdealComplAlgEquiv_symm_X (S : Set ι) (i : ↥S) :
    (quotientCoordVarIdealComplAlgEquiv R S).symm (X i) =
      Ideal.Quotient.mk (coordVarIdeal R Sᶜ) (X i.val) := by simp

/-- For `S ∈ F`, `coordProj R S` vanishes on `stanleyReisnerIdeal R F`. -/
lemma coordProj_eq_zero_of_mem_stanleyReisnerIdeal {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {p : _root_.MvPolynomial ι R} (hp : p ∈ stanleyReisnerIdeal R F) :
    coordProj R S p = 0 :=
  coordProj_eq_zero_of_mem_coordVarIdeal_compl R
    (stanleyReisnerIdeal_le_coordVarIdeal_compl R hS hp)

/-- Surjective `R`-algebra homomorphism `StanleyReisnerRing R F →ₐ[R] MvPolynomial ↥S R` factoring
`coordProj R S` through `StanleyReisnerRing R F` for any face `S ∈ F`. -/
noncomputable def stanleyReisnerToFace {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    StanleyReisnerRing R F →ₐ[R] _root_.MvPolynomial ↥S R :=
  Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F) (coordProj R S)
    fun _ hp ↦ coordProj_eq_zero_of_mem_stanleyReisnerIdeal R hS hp

/-- Unfolding identity for `stanleyReisnerToFace R hS` in terms of `Ideal.Quotient.liftₐ`. -/
lemma stanleyReisnerToFace_def {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    stanleyReisnerToFace R hS =
      Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F) (coordProj R S)
        fun _ hp ↦ coordProj_eq_zero_of_mem_stanleyReisnerIdeal R hS hp := (rfl)

/-- Evaluating `stanleyReisnerToFace R hS` on `stanleyReisnerMk R F p` gives `coordProj R S p`. -/
@[simp, grind =] lemma stanleyReisnerToFace_mk {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F)
    (p : _root_.MvPolynomial ι R) :
    stanleyReisnerToFace R hS (stanleyReisnerMk R F p) = coordProj R S p := by
  rw [stanleyReisnerMk_def, stanleyReisnerToFace_def, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp]

/-- Composing `stanleyReisnerToFace R hS` with `stanleyReisnerMk R F` recovers `coordProj R S`. -/
@[simp] lemma stanleyReisnerToFace_comp_stanleyReisnerMk {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) :
    (stanleyReisnerToFace R hS).comp (stanleyReisnerMk R F) = coordProj R S :=
  AlgHom.ext (stanleyReisnerToFace_mk R hS)

/-- For `i ∈ S`, `stanleyReisnerToFace R hS` sends `stanleyReisnerVar R F i` to `X ⟨i, hi⟩`. -/
@[simp, grind =] lemma stanleyReisnerToFace_var_mem {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {i : ι} (hi : i ∈ S) :
    stanleyReisnerToFace R hS (stanleyReisnerVar R F i) = X ⟨i, hi⟩ := by
  rw [stanleyReisnerVar_def, stanleyReisnerToFace_mk, coordProj_X_mem R hi]

/-- For `i ∉ S`, `stanleyReisnerToFace R hS` sends `stanleyReisnerVar R F i` to `0`. -/
@[simp, grind =] lemma stanleyReisnerToFace_var_notMem {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {i : ι} (hi : i ∉ S) :
    stanleyReisnerToFace R hS (stanleyReisnerVar R F i) = 0 := by
  rw [stanleyReisnerVar_def, stanleyReisnerToFace_mk, coordProj_X_notMem R hi]

/-- `stanleyReisnerToFace R hS` is surjective for every face `S ∈ F`. -/
theorem stanleyReisnerToFace_surjective {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    Function.Surjective (stanleyReisnerToFace R hS) :=
  fun p ↦ ⟨stanleyReisnerMk R F (rename Subtype.val p), by simp⟩

/-- The kernel of `stanleyReisnerToFace R hS` is the image of `coordVarIdeal R Sᶜ` in
`StanleyReisnerRing R F`. -/
theorem ker_stanleyReisnerToFace {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    RingHom.ker (stanleyReisnerToFace R hS : StanleyReisnerRing R F →+* _root_.MvPolynomial ↥S R) =
      Ideal.map (stanleyReisnerMk R F : _root_.MvPolynomial ι R →+* StanleyReisnerRing R F)
        (coordVarIdeal R Sᶜ) := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
  · obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R F x
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom, stanleyReisnerToFace_mk,
      ← AlgHom.coe_toRingHom (coordProj R S), ← RingHom.mem_ker, ker_coordProj] at hx
    exact Ideal.mem_map_of_mem _ hx
  · simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.coe_toRingHom, stanleyReisnerToFace_mk]
    rwa [← AlgHom.coe_toRingHom (coordProj R S), ← RingHom.mem_ker, ker_coordProj]

/-- For `hFG : F ≤ G` and `S ∈ F`, composing `stanleyReisnerToFace R hS` with
`stanleyReisnerFactor R hFG` gives `stanleyReisnerToFace R (hFG hS)`. -/
@[simp] theorem stanleyReisnerToFace_comp_stanleyReisnerFactor {F G : LowerSet (Set ι)}
    {S : Set ι} (hFG : F ≤ G) (hS : S ∈ F) :
    (stanleyReisnerToFace R hS).comp (stanleyReisnerFactor R hFG) =
      stanleyReisnerToFace R (hFG hS) :=
  Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← stanleyReisnerMk_def,
      stanleyReisnerFactor_mk, stanleyReisnerToFace_mk, stanleyReisnerToFace_mk]

/-- Explicit `R`-algebra isomorphism `StanleyReisnerRing R ⊤ ≃ₐ[R] MvPolynomial ι R` with inverse
`stanleyReisnerMk R ⊤`. -/
noncomputable def stanleyReisnerTopAlgEquiv :
    StanleyReisnerRing R (⊤ : LowerSet (Set ι)) ≃ₐ[R] _root_.MvPolynomial ι R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (stanleyReisnerIdeal R (⊤ : LowerSet (Set ι)))
      (AlgHom.id R (_root_.MvPolynomial ι R))
      fun _ hp ↦ Ideal.mem_bot.mp ((stanleyReisnerIdeal_top R (ι := ι)) ▸ hp))
    (stanleyReisnerMk R (⊤ : LowerSet (Set ι)))
    (algHom_ext fun _ ↦ by simp [stanleyReisnerMk_def])
    (Ideal.Quotient.algHom_ext R <| algHom_ext fun _ ↦ by simp [stanleyReisnerMk_def])

/-- Unfolding identity for `(stanleyReisnerTopAlgEquiv R).toAlgHom` via `Ideal.Quotient.liftₐ`. -/
lemma stanleyReisnerTopAlgEquiv_def :
    (stanleyReisnerTopAlgEquiv R (ι := ι)).toAlgHom =
      Ideal.Quotient.liftₐ (stanleyReisnerIdeal R (⊤ : LowerSet (Set ι)))
        (AlgHom.id R (_root_.MvPolynomial ι R))
        fun _ hp ↦ Ideal.mem_bot.mp ((stanleyReisnerIdeal_top R (ι := ι)) ▸ hp) := (rfl)

/-- `stanleyReisnerTopAlgEquiv R` sends `stanleyReisnerMk R ⊤ p` back to `p`. -/
@[simp, grind =] lemma stanleyReisnerTopAlgEquiv_mk (p : _root_.MvPolynomial ι R) :
    stanleyReisnerTopAlgEquiv R (stanleyReisnerMk R (⊤ : LowerSet (Set ι)) p) = p := by
  change (stanleyReisnerTopAlgEquiv R (ι := ι)).toAlgHom
    (stanleyReisnerMk R (⊤ : LowerSet (Set ι)) p) = p
  rw [stanleyReisnerTopAlgEquiv_def, stanleyReisnerMk_def, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp, AlgHom.id_apply]

/-- `stanleyReisnerTopAlgEquiv R` sends `stanleyReisnerVar R ⊤ i` to `X i`. -/
@[simp, grind =] lemma stanleyReisnerTopAlgEquiv_var (i : ι) :
    stanleyReisnerTopAlgEquiv R (stanleyReisnerVar R (⊤ : LowerSet (Set ι)) i) = X i := by
  rw [stanleyReisnerVar_def, stanleyReisnerTopAlgEquiv_mk]

/-- The inverse of `stanleyReisnerTopAlgEquiv R` acts as `stanleyReisnerMk R ⊤`. -/
@[simp, grind =] lemma stanleyReisnerTopAlgEquiv_symm_apply (p : _root_.MvPolynomial ι R) :
    (stanleyReisnerTopAlgEquiv R (ι := ι)).symm p =
      stanleyReisnerMk R (⊤ : LowerSet (Set ι)) p := (rfl)

end CommRing

end MvPolynomial

/-! ### 2. Affine Coordinate Subspace Schemes and Stanley–Reisner Schemes -/

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

private lemma specMap_ofHom_id (A : Type u) [CommRing A] :
    Spec.map (CommRingCat.ofHom (RingHom.id A)) = 𝟙 (Spec (.of A)) := by
  rw [CommRingCat.ofHom_id, Spec.map_id]

private lemma range_specMap_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) :
    Set.range (Spec.map (CommRingCat.ofHom φ)) = PrimeSpectrum.zeroLocus (RingHom.ker φ) :=
  range_comap_of_surjective B φ hφ

/-- Explicit scheme isomorphism `Spec (.of A) ≅ Spec (.of B)` induced by `e : A ≃ₐ[R₀] B`. -/
@[expose] noncomputable def specIsoOfAlgEquiv {R₀ : Type*} [CommSemiring R₀] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra R₀ A] [Algebra R₀ B] (e : A ≃ₐ[R₀] B) :
    Spec (.of A) ≅ Spec (.of B) where
  hom := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; convert specMap_ofHom_id A
    exact RingHom.ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; convert specMap_ofHom_id B
    exact RingHom.ext fun y ↦ e.apply_symm_apply y

/-- The forward morphism of `specIsoOfAlgEquiv e` is `Spec.map` of `e.symm.toRingHom`. -/
lemma specIsoOfAlgEquiv_hom {R₀ : Type*} [CommSemiring R₀] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R₀ A] [Algebra R₀ B] (e : A ≃ₐ[R₀] B) :
    (specIsoOfAlgEquiv e).hom = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := (rfl)

/-- The inverse morphism of `specIsoOfAlgEquiv e` is `Spec.map` of `e.toRingHom`. -/
lemma specIsoOfAlgEquiv_inv {R₀ : Type*} [CommSemiring R₀] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R₀ A] [Algebra R₀ B] (e : A ≃ₐ[R₀] B) :
    (specIsoOfAlgEquiv e).inv = Spec.map (CommRingCat.ofHom e.toRingHom) := (rfl)

private lemma zeroLocus_finsetInf {A : Type*} [CommSemiring A] {α : Type*} (s : Finset α)
    (I : α → Ideal A) :
    PrimeSpectrum.zeroLocus ((s.inf I : Ideal A) : Set A) =
      ⋃ a ∈ s, PrimeSpectrum.zeroLocus (I a : Set A) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b t _ ih =>
    rw [Finset.inf_insert, PrimeSpectrum.zeroLocus_inf, ih, Finset.set_biUnion_insert]

private lemma zeroLocus_biInf_of_finite {A : Type*} [CommSemiring A] {α : Type*} [Finite α]
    (P : α → Prop) (I : α → Ideal A) :
    PrimeSpectrum.zeroLocus ((⨅ (a : α) (_ : P a), I a : Ideal A) : Set A) =
      ⋃ (a : α) (_ : P a), PrimeSpectrum.zeroLocus (I a : Set A) := by
  classical
  let s : Finset α := (Set.toFinite {a : α | P a}).toFinset
  have hs : ∀ a : α, a ∈ s ↔ P a := fun a ↦ Set.Finite.mem_toFinset _
  have hinf : (⨅ (a : α) (_ : P a), I a) = s.inf I := by
    rw [Finset.inf_eq_iInf]
    exact le_antisymm (le_iInf₂ fun a ha ↦ iInf₂_le a ((hs a).mp ha))
      (le_iInf₂ fun a ha ↦ iInf₂_le a ((hs a).mpr ha))
  rw [hinf, zeroLocus_finsetInf]; ext x; simp [hs]

section CoordinateSubspace
variable (R : Type (max u v)) [CommRing R] {ι : Type v}

/-- The affine coordinate subspace scheme `Spec (R[X_i : i ∈ ι] ⧸ ⟨X_i : i ∉ S⟩)` cut out in
ambient affine space `Spec (MvPolynomial ι R)` by the vanishing of coordinates outside `S`. -/
noncomputable abbrev coordSubspaceScheme (S : Set ι) : Scheme.{max u v} :=
  Spec (.of (_root_.MvPolynomial ι R ⧸ _root_.MvPolynomial.coordVarIdeal R Sᶜ))

/-- Unfolding identity for `coordSubspaceScheme R S` as `Spec` of the coordinate quotient ring. -/
lemma coordSubspaceScheme_def (S : Set ι) :
    coordSubspaceScheme R S =
      Spec (.of (_root_.MvPolynomial ι R ⧸ _root_.MvPolynomial.coordVarIdeal R Sᶜ)) := (rfl)

/-- Canonical closed immersion `coordSubspaceScheme R S ⟶ Spec (.of (MvPolynomial ι R))` induced
by the quotient map modulo `MvPolynomial.coordVarIdeal R Sᶜ`. -/
noncomputable def coordSubspaceι (S : Set ι) :
    coordSubspaceScheme R S ⟶ Spec (.of (_root_.MvPolynomial ι R)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (_root_.MvPolynomial.coordVarIdeal R Sᶜ)))

/-- Unfolding identity for `coordSubspaceι R S` as `Spec.map` of `Ideal.Quotient.mk`. -/
lemma coordSubspaceι_def (S : Set ι) :
    coordSubspaceι R S =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (_root_.MvPolynomial.coordVarIdeal R Sᶜ))) :=
  (rfl)

/-- `coordSubspaceι R S` is a closed immersion into `Spec (.of (MvPolynomial ι R))`. -/
instance instIsClosedImmersionCoordSubspaceι (S : Set ι) :
    IsClosedImmersion (coordSubspaceι R S) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The set-theoretic image of `coordSubspaceι R S` in `PrimeSpectrum (MvPolynomial ι R)` is the
Zariski zero locus of `MvPolynomial.coordVarIdeal R Sᶜ`. -/
theorem range_coordSubspaceι (S : Set ι) :
    Set.range (coordSubspaceι R S) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R)) := by
  rw [coordSubspaceι_def, range_specMap_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

/-- Explicit scheme isomorphism `coordSubspaceScheme R S ≅ Spec (.of (MvPolynomial ↥S R))` induced
by `MvPolynomial.quotientCoordVarIdealComplAlgEquiv R S`. -/
noncomputable def coordSubspaceIsoSpec (S : Set ι) :
    coordSubspaceScheme R S ≅ Spec (.of (_root_.MvPolynomial ↥S R)) :=
  specIsoOfAlgEquiv (MvPolynomial.quotientCoordVarIdealComplAlgEquiv R S)

/-- Unfolding identity for `coordSubspaceIsoSpec R S` via `specIsoOfAlgEquiv`. -/
lemma coordSubspaceIsoSpec_def (S : Set ι) :
    coordSubspaceIsoSpec R S =
      specIsoOfAlgEquiv (MvPolynomial.quotientCoordVarIdealComplAlgEquiv R S) := (rfl)

/-- `(coordSubspaceIsoSpec R S).inv` intertwines `coordSubspaceι R S` with `Spec.map` of
`MvPolynomial.coordProj R S`. -/
@[reassoc (attr := simp)] theorem coordSubspaceIsoSpec_inv_coordSubspaceι (S : Set ι) :
    (coordSubspaceIsoSpec R S).inv ≫ coordSubspaceι R S =
      Spec.map (CommRingCat.ofHom (MvPolynomial.coordProj R S : _root_.MvPolynomial ι R →+* _)) :=
      by
  rw [coordSubspaceIsoSpec_def, specIsoOfAlgEquiv_inv, coordSubspaceι_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2

/-- `(coordSubspaceIsoSpec R S).hom` intertwines `Spec.map` of `MvPolynomial.coordProj R S` with
`coordSubspaceι R S`. -/
@[reassoc (attr := simp)] theorem coordSubspaceIsoSpec_hom_specMap_coordProj (S : Set ι) :
    (coordSubspaceIsoSpec R S).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.coordProj R S : _root_.MvPolynomial ι R →+* _)) =
      coordSubspaceι R S := by
  rw [← coordSubspaceIsoSpec_inv_coordSubspaceι, Iso.hom_inv_id_assoc]

/-- Over `[IsReduced R]`, every coordinate subspace scheme `coordSubspaceScheme R S` is reduced. -/
theorem isReduced_coordSubspaceScheme [_root_.IsReduced R] (S : Set ι) :
    _root_.AlgebraicGeometry.IsReduced (coordSubspaceScheme R S) := by
  rw [coordSubspaceScheme_def, affine_isReduced_iff]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    (_root_.MvPolynomial.isSquarefreeMonomialIdeal_coordVarIdeal R Sᶜ).isRadical

end CoordinateSubspace

section StanleyReisnerScheme
variable (R : Type (max u v)) [CommRing R] {ι : Type v}

/-- The affine Stanley–Reisner scheme `Spec (StanleyReisnerRing R F)` of a downward-closed family
`F : LowerSet (Set ι)` over `R`. -/
noncomputable abbrev stanleyReisnerScheme (F : LowerSet (Set ι)) : Scheme.{max u v} :=
  Spec (.of (_root_.MvPolynomial.StanleyReisnerRing R F))

/-- Unfolding identity for `stanleyReisnerScheme R F` as `Spec` of `StanleyReisnerRing R F`. -/
lemma stanleyReisnerScheme_def (F : LowerSet (Set ι)) :
    stanleyReisnerScheme R F = Spec (.of (_root_.MvPolynomial.StanleyReisnerRing R F)) := (rfl)

/-- Structural morphism `stanleyReisnerScheme R F ⟶ Spec (.of R)` induced by `algebraMap`. -/
@[expose] noncomputable def stanleyReisnerToSpec (F : LowerSet (Set ι)) :
    stanleyReisnerScheme R F ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (_root_.MvPolynomial.StanleyReisnerRing R F)))

/-- Unfolding identity for `stanleyReisnerToSpec R F` as `Spec.map` of `algebraMap`. -/
lemma stanleyReisnerToSpec_def (F : LowerSet (Set ι)) :
    stanleyReisnerToSpec R F =
      Spec.map (CommRingCat.ofHom (algebraMap R (_root_.MvPolynomial.StanleyReisnerRing R F))) :=
  (rfl)

/-- Ambient closed immersion `stanleyReisnerScheme R F ⟶ Spec (.of (MvPolynomial ι R))` induced by
`MvPolynomial.stanleyReisnerMk R F`. -/
noncomputable def stanleyReisnerι (F : LowerSet (Set ι)) :
    stanleyReisnerScheme R F ⟶ Spec (.of (_root_.MvPolynomial ι R)) :=
  Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerMk R F).toRingHom)

/-- Unfolding identity for `stanleyReisnerι R F` as `Spec.map` of `stanleyReisnerMk R F`. -/
lemma stanleyReisnerι_def (F : LowerSet (Set ι)) :
    stanleyReisnerι R F =
      Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerMk R F).toRingHom) := (rfl)

/-- `stanleyReisnerι R F` is a closed immersion into `Spec (.of (MvPolynomial ι R))`. -/
instance instIsClosedImmersionStanleyReisnerι (F : LowerSet (Set ι)) :
    IsClosedImmersion (stanleyReisnerι R F) :=
  IsClosedImmersion.spec_of_surjective _ (_root_.MvPolynomial.stanleyReisnerMk_surjective R F)

/-- `stanleyReisnerι R F` commutes with the structural morphisms to `Spec (.of R)`. -/
@[reassoc] theorem stanleyReisnerι_algebraMap (F : LowerSet (Set ι)) :
    stanleyReisnerι R F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (_root_.MvPolynomial ι R))) =
      stanleyReisnerToSpec R F := by
  rw [stanleyReisnerι_def, stanleyReisnerToSpec_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap_of_tower]

/-- `stanleyReisnerι R F` composed with `Spec.map` of `MvPolynomial.C` equals
`stanleyReisnerToSpec R F`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerι_specMap_C (F : LowerSet (Set ι)) :
    stanleyReisnerι R F ≫
        Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.C : R →+* _root_.MvPolynomial ι R)) =
      stanleyReisnerToSpec R F := by
  rw [← _root_.MvPolynomial.algebraMap_eq, stanleyReisnerι_algebraMap]

/-- The set-theoretic image of `stanleyReisnerι R F` in `PrimeSpectrum (MvPolynomial ι R)` is the
Zariski zero locus of `MvPolynomial.stanleyReisnerIdeal R F`. -/
theorem range_stanleyReisnerι (F : LowerSet (Set ι)) :
    Set.range (stanleyReisnerι R F) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)) := by
  rw [stanleyReisnerι_def, range_specMap_of_surjective _
    (_root_.MvPolynomial.stanleyReisnerMk_surjective R F)]
  congr 2; ext p; exact _root_.MvPolynomial.stanleyReisnerMk_eq_zero_iff R

end StanleyReisnerScheme

section ZeroLocusDecomposition

/-- Over `[Finite ι]` and any commutative semiring `R`, the Zariski zero locus of
`MvPolynomial.stanleyReisnerIdeal R F` is the union over all faces `S ∈ F` of
`PrimeSpectrum.zeroLocus (MvPolynomial.coordVarIdeal R Sᶜ)`. -/
theorem zeroLocus_stanleyReisnerIdeal_eq_biUnion (R : Type*) [CommSemiring R] {ι : Type*}
    [Finite ι] (F : LowerSet (Set ι)) :
    PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)) =
      ⋃ S ∈ F, PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R)) := by
  rw [_root_.MvPolynomial.stanleyReisnerIdeal_eq_iInf_coordVarIdeal_compl,
    zeroLocus_biInf_of_finite]

/-- Over `[Finite ι]` and any commutative semiring `R`, the Zariski zero locus of
`MvPolynomial.stanleyReisnerIdeal R F` decomposes over facets `F.IsFacet S` as the union of
`PrimeSpectrum.zeroLocus (MvPolynomial.coordVarIdeal R Sᶜ)`. -/
theorem zeroLocus_stanleyReisnerIdeal_eq_biUnion_isFacet (R : Type*) [CommSemiring R] {ι : Type*}
    [Finite ι] (F : LowerSet (Set ι)) :
    PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.stanleyReisnerIdeal R F : Set (_root_.MvPolynomial ι R)) =
      ⋃ (S : Set ι) (_ : F.IsFacet S), PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R)) := by
  rw [_root_.MvPolynomial.stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl,
    zeroLocus_biInf_of_finite]

/-- Over `[Finite ι]`, `Set.range (stanleyReisnerι R F)` equals the union over all faces `S ∈ F` of
`Set.range (coordSubspaceι R S)`. -/
theorem range_stanleyReisnerι_eq_biUnion (R : Type (max u v)) [CommRing R] {ι : Type v} [Finite ι]
    (F : LowerSet (Set ι)) :
    Set.range (stanleyReisnerι R F) = ⋃ S ∈ F, Set.range (coordSubspaceι R S) := by
  rw [range_stanleyReisnerι, zeroLocus_stanleyReisnerIdeal_eq_biUnion]
  exact Set.iUnion₂_congr fun S _ ↦ (range_coordSubspaceι R S).symm

/-- Over `[Finite ι]`, `Set.range (stanleyReisnerι R F)` equals the union over all facets
`F.IsFacet S` of `Set.range (coordSubspaceι R S)`. -/
theorem range_stanleyReisnerι_eq_biUnion_isFacet (R : Type (max u v)) [CommRing R] {ι : Type v}
    [Finite ι] (F : LowerSet (Set ι)) :
    Set.range (stanleyReisnerι R F) =
      ⋃ (S : Set ι) (_ : F.IsFacet S), Set.range (coordSubspaceι R S) := by
  rw [range_stanleyReisnerι, zeroLocus_stanleyReisnerIdeal_eq_biUnion_isFacet]
  exact Set.iUnion₂_congr fun S _ ↦ (range_coordSubspaceι R S).symm

end ZeroLocusDecomposition

section FunctorialAndProperties
variable (R : Type (max u v)) [CommRing R] {ι : Type v}

/-- Covariant closed immersion `stanleyReisnerScheme R F ⟶ stanleyReisnerScheme R G` attached to
an inclusion `hFG : F ≤ G` of subset lower sets. -/
noncomputable def stanleyReisnerSchemeMap {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    stanleyReisnerScheme R F ⟶ stanleyReisnerScheme R G :=
  Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerFactor R hFG).toRingHom)

/-- Unfolding identity for `stanleyReisnerSchemeMap R hFG` as `Spec.map` of
`stanleyReisnerFactor R hFG`. -/
lemma stanleyReisnerSchemeMap_def {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    stanleyReisnerSchemeMap R hFG =
      Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerFactor R hFG).toRingHom) :=
  (rfl)

/-- For every inclusion `hFG : F ≤ G`, `stanleyReisnerSchemeMap R hFG` is a closed immersion. -/
instance instIsClosedImmersionStanleyReisnerSchemeMap {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    IsClosedImmersion (stanleyReisnerSchemeMap R hFG) :=
  IsClosedImmersion.spec_of_surjective _ (_root_.MvPolynomial.stanleyReisnerFactor_surjective R hFG)

/-- Functoriality on identities: `stanleyReisnerSchemeMap R (le_refl F)` is the identity. -/
@[simp] theorem stanleyReisnerSchemeMap_refl (F : LowerSet (Set ι)) :
    stanleyReisnerSchemeMap R (le_refl F) = 𝟙 (stanleyReisnerScheme R F) := by
  rw [stanleyReisnerSchemeMap_def, _root_.MvPolynomial.stanleyReisnerFactor_refl,
    ← specMap_ofHom_id (_root_.MvPolynomial.StanleyReisnerRing R F)]; rfl

/-- Functoriality on composition: transition morphisms compose along `hFG.trans hGH`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSchemeMap_comp {F G H : LowerSet (Set ι)}
    (hFG : F ≤ G) (hGH : G ≤ H) :
    stanleyReisnerSchemeMap R hFG ≫ stanleyReisnerSchemeMap R hGH =
      stanleyReisnerSchemeMap R (hFG.trans hGH) := by
  rw [stanleyReisnerSchemeMap_def, stanleyReisnerSchemeMap_def, stanleyReisnerSchemeMap_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun x ↦
    AlgHom.congr_fun (_root_.MvPolynomial.stanleyReisnerFactor_comp R hFG hGH) x

/-- `stanleyReisnerSchemeMap R hFG` commutes with the ambient closed immersions
`stanleyReisnerι`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSchemeMap_ι {F G : LowerSet (Set ι)}
    (hFG : F ≤ G) :
    stanleyReisnerSchemeMap R hFG ≫ stanleyReisnerι R G = stanleyReisnerι R F := by
  rw [stanleyReisnerSchemeMap_def, stanleyReisnerι_def, stanleyReisnerι_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun p ↦ _root_.MvPolynomial.stanleyReisnerFactor_mk R hFG p

/-- `stanleyReisnerSchemeMap R hFG` is a morphism over `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSchemeMap_toSpec {F G : LowerSet (Set ι)}
    (hFG : F ≤ G) :
    stanleyReisnerSchemeMap R hFG ≫ stanleyReisnerToSpec R G = stanleyReisnerToSpec R F := by
  rw [← stanleyReisnerι_algebraMap, stanleyReisnerSchemeMap_ι_assoc, stanleyReisnerι_algebraMap]

/-- Closed immersion `Spec (.of (MvPolynomial ↥S R)) ⟶ stanleyReisnerScheme R F` of the affine
coordinate subspace of a face `S ∈ F` into the Stanley–Reisner scheme. -/
noncomputable def stanleyReisnerFaceι {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    Spec (.of (_root_.MvPolynomial ↥S R)) ⟶ stanleyReisnerScheme R F :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.stanleyReisnerToFace R hS).toRingHom)

/-- Unfolding identity for `stanleyReisnerFaceι R hS` as `Spec.map` of
`stanleyReisnerToFace R hS`. -/
lemma stanleyReisnerFaceι_def {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    stanleyReisnerFaceι R hS =
      Spec.map (CommRingCat.ofHom (MvPolynomial.stanleyReisnerToFace R hS).toRingHom) := (rfl)

/-- For every face `S ∈ F`, `stanleyReisnerFaceι R hS` is a closed immersion. -/
instance instIsClosedImmersionStanleyReisnerFaceι {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) : IsClosedImmersion (stanleyReisnerFaceι R hS) :=
  IsClosedImmersion.spec_of_surjective _ (MvPolynomial.stanleyReisnerToFace_surjective R hS)

/-- Composing `stanleyReisnerFaceι R hS` with `stanleyReisnerι R F` yields `Spec.map` of
`MvPolynomial.coordProj R S`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerFaceι_stanleyReisnerι {F : LowerSet (Set ι)}
    {S : Set ι} (hS : S ∈ F) :
    stanleyReisnerFaceι R hS ≫ stanleyReisnerι R F =
      Spec.map (CommRingCat.ofHom (MvPolynomial.coordProj R S : _root_.MvPolynomial ι R →+* _)) :=
      by
  rw [stanleyReisnerFaceι_def, stanleyReisnerι_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun p ↦ MvPolynomial.stanleyReisnerToFace_mk R hS p

/-- Compatibility of `stanleyReisnerFaceι R hS`, `coordSubspaceIsoSpec R S`, and
`coordSubspaceι R S`. -/
@[reassoc] theorem coordSubspaceIsoSpec_hom_stanleyReisnerFaceι_stanleyReisnerι
    {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    (coordSubspaceIsoSpec R S).hom ≫ stanleyReisnerFaceι R hS ≫ stanleyReisnerι R F =
      coordSubspaceι R S := by
  rw [stanleyReisnerFaceι_stanleyReisnerι, coordSubspaceIsoSpec_hom_specMap_coordProj]

/-- For `hFG : F ≤ G` and `S ∈ F`, composing `stanleyReisnerFaceι R hS` with
`stanleyReisnerSchemeMap R hFG` gives `stanleyReisnerFaceι R (hFG hS)`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerFaceι_stanleyReisnerSchemeMap
    {F G : LowerSet (Set ι)} {S : Set ι} (hFG : F ≤ G) (hS : S ∈ F) :
    stanleyReisnerFaceι R hS ≫ stanleyReisnerSchemeMap R hFG =
      stanleyReisnerFaceι R (hFG hS) := by
  rw [stanleyReisnerFaceι_def, stanleyReisnerSchemeMap_def, stanleyReisnerFaceι_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun x ↦
    AlgHom.congr_fun (MvPolynomial.stanleyReisnerToFace_comp_stanleyReisnerFactor R hFG hS) x

/-- `stanleyReisnerFaceι R hS` commutes with the structural morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerFaceι_toSpec {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) :
    stanleyReisnerFaceι R hS ≫ stanleyReisnerToSpec R F =
      Spec.map (CommRingCat.ofHom (algebraMap R (_root_.MvPolynomial ↥S R))) := by
  rw [stanleyReisnerFaceι_def, stanleyReisnerToSpec_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap_of_tower]

/-- Set-theoretic image of `stanleyReisnerFaceι R hS` in `stanleyReisnerScheme R F`. -/
theorem range_stanleyReisnerFaceι {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    Set.range (stanleyReisnerFaceι R hS) =
      PrimeSpectrum.zeroLocus
        ((Ideal.map (_root_.MvPolynomial.stanleyReisnerMk R F)
          (_root_.MvPolynomial.coordVarIdeal R Sᶜ) :
            Ideal (_root_.MvPolynomial.StanleyReisnerRing R F)) :
          Set (_root_.MvPolynomial.StanleyReisnerRing R F)) := by
  rw [stanleyReisnerFaceι_def, range_specMap_of_surjective _
    (MvPolynomial.stanleyReisnerToFace_surjective R hS)]
  congr 2; exact MvPolynomial.ker_stanleyReisnerToFace R hS

/-- Ambient image of `Set.range (stanleyReisnerFaceι R hS)` under `stanleyReisnerι R F` in
`PrimeSpectrum (MvPolynomial ι R)`. -/
@[simp] theorem image_stanleyReisnerι_range_stanleyReisnerFaceι {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) :
    stanleyReisnerι R F '' Set.range (stanleyReisnerFaceι R hS) =
      PrimeSpectrum.zeroLocus
        (_root_.MvPolynomial.coordVarIdeal R Sᶜ : Set (_root_.MvPolynomial ι R)) := by
  have hcomp : ((stanleyReisnerι R F).base : _ → _) ∘ ((stanleyReisnerFaceι R hS).base : _ → _) =
      ((stanleyReisnerFaceι R hS ≫ stanleyReisnerι R F).base : _ → _) := rfl
  have hsurj : Function.Surjective ((coordSubspaceIsoSpec R S).hom.base : _ → _) :=
    (coordSubspaceIsoSpec R S).schemeIsoToHomeo.surjective
  have hcomp2 : (((stanleyReisnerFaceι R hS ≫ stanleyReisnerι R F).base : _ → _) ∘
      ((coordSubspaceIsoSpec R S).hom.base : _ → _)) = ((coordSubspaceι R S).base : _ → _) :=
    congrArg (fun φ : coordSubspaceScheme R S ⟶ Spec (.of (_root_.MvPolynomial ι R)) ↦
        (φ.base : _ → _))
      (coordSubspaceIsoSpec_hom_stanleyReisnerFaceι_stanleyReisnerι R hS)
  rw [← Set.range_comp, hcomp, ← hsurj.range_comp, hcomp2]
  exact range_coordSubspaceι R S

/-- Over `[IsReduced R]`, every Stanley–Reisner scheme `stanleyReisnerScheme R F` is reduced. -/
theorem isReduced_stanleyReisnerScheme [_root_.IsReduced R] (F : LowerSet (Set ι)) :
    _root_.AlgebraicGeometry.IsReduced (stanleyReisnerScheme R F) := inferInstance

/-- Over `[Nontrivial R]`, `stanleyReisnerScheme R F` is nonempty if and only if `F ≠ ⊥`. -/
theorem nonempty_stanleyReisnerScheme_iff [Nontrivial R] {F : LowerSet (Set ι)} :
    Nonempty (stanleyReisnerScheme R F) ↔ F ≠ ⊥ := by
  change Nonempty (PrimeSpectrum (_root_.MvPolynomial.StanleyReisnerRing R F)) ↔ F ≠ ⊥
  rw [PrimeSpectrum.nonempty_iff_nontrivial, _root_.MvPolynomial.nontrivial_stanleyReisnerRing_iff]

/-- Over every commutative ring `R`, `stanleyReisnerScheme R (⊥ : LowerSet (Set ι))` is empty. -/
theorem isEmpty_stanleyReisnerScheme_bot :
    IsEmpty (stanleyReisnerScheme R (⊥ : LowerSet (Set ι))) := by
  change IsEmpty (PrimeSpectrum (_root_.MvPolynomial.StanleyReisnerRing R (⊥ : LowerSet (Set ι))))
  have : Subsingleton (_root_.MvPolynomial.StanleyReisnerRing R (⊥ : LowerSet (Set ι))) :=
    Ideal.Quotient.subsingleton_iff.mpr (_root_.MvPolynomial.stanleyReisnerIdeal_bot R)
  infer_instance

/-- Canonical isomorphism `stanleyReisnerScheme R ⊤ ≅ Spec (.of (MvPolynomial ι R))` whose forward
morphism is `stanleyReisnerι R ⊤`. -/
noncomputable def stanleyReisnerTopIso :
    stanleyReisnerScheme R (⊤ : LowerSet (Set ι)) ≅ Spec (.of (_root_.MvPolynomial ι R)) :=
  specIsoOfAlgEquiv (MvPolynomial.stanleyReisnerTopAlgEquiv R (ι := ι))

/-- Unfolding identity for `stanleyReisnerTopIso R` via `specIsoOfAlgEquiv`. -/
lemma stanleyReisnerTopIso_def :
    stanleyReisnerTopIso R (ι := ι) =
      specIsoOfAlgEquiv (MvPolynomial.stanleyReisnerTopAlgEquiv R (ι := ι)) := (rfl)

/-- The forward morphism of `stanleyReisnerTopIso R` is `stanleyReisnerι R ⊤`. -/
@[simp] lemma stanleyReisnerTopIso_hom :
    (stanleyReisnerTopIso R (ι := ι)).hom = stanleyReisnerι R (⊤ : LowerSet (Set ι)) := (rfl)

/-- Composing `(stanleyReisnerTopIso R).inv` with `stanleyReisnerι R ⊤` is the identity on
`Spec (.of (MvPolynomial ι R))`. -/
@[reassoc (attr := simp)] lemma stanleyReisnerTopIso_inv_ι :
    (stanleyReisnerTopIso R (ι := ι)).inv ≫ stanleyReisnerι R (⊤ : LowerSet (Set ι)) =
      𝟙 (Spec (.of (_root_.MvPolynomial ι R))) := (stanleyReisnerTopIso R (ι := ι)).inv_hom_id

end FunctorialAndProperties

/-! ### 3. Simplicial Join as Fiber Product over `Spec (.of R)` -/

section SumJoinPullback
variable (R : Type (max u v)) [CommRing R] {α β : Type v}

/-- First projection `stanleyReisnerScheme R (F.sumJoin G) ⟶ stanleyReisnerScheme R F` induced by
`MvPolynomial.stanleyReisnerInl R F G`. -/
noncomputable def stanleyReisnerSumJoinFst (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerScheme R (F.sumJoin G) ⟶ stanleyReisnerScheme R F :=
  Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerInl R F G).toRingHom)

/-- Unfolding identity for `stanleyReisnerSumJoinFst R F G` as `Spec.map` of
`stanleyReisnerInl R F G`. -/
lemma stanleyReisnerSumJoinFst_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerSumJoinFst R F G =
      Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerInl R F G).toRingHom) := (rfl)

/-- Second projection `stanleyReisnerScheme R (F.sumJoin G) ⟶ stanleyReisnerScheme R G` induced by
`MvPolynomial.stanleyReisnerInr R F G`. -/
noncomputable def stanleyReisnerSumJoinSnd (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerScheme R (F.sumJoin G) ⟶ stanleyReisnerScheme R G :=
  Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerInr R F G).toRingHom)

/-- Unfolding identity for `stanleyReisnerSumJoinSnd R F G` as `Spec.map` of
`stanleyReisnerInr R F G`. -/
lemma stanleyReisnerSumJoinSnd_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerSumJoinSnd R F G =
      Spec.map (CommRingCat.ofHom (_root_.MvPolynomial.stanleyReisnerInr R F G).toRingHom) := (rfl)

/-- `stanleyReisnerSumJoinFst R F G` is a morphism over `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSumJoinFst_toSpec (F : LowerSet (Set α))
    (G : LowerSet (Set β)) :
    stanleyReisnerSumJoinFst R F G ≫ stanleyReisnerToSpec R F =
      stanleyReisnerToSpec R (F.sumJoin G) := by
  rw [stanleyReisnerSumJoinFst_def, stanleyReisnerToSpec_def, stanleyReisnerToSpec_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap_of_tower]

/-- `stanleyReisnerSumJoinSnd R F G` is a morphism over `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSumJoinSnd_toSpec (F : LowerSet (Set α))
    (G : LowerSet (Set β)) :
    stanleyReisnerSumJoinSnd R F G ≫ stanleyReisnerToSpec R G =
      stanleyReisnerToSpec R (F.sumJoin G) := by
  rw [stanleyReisnerSumJoinSnd_def, stanleyReisnerToSpec_def, stanleyReisnerToSpec_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap_of_tower]

/-- Canonical scheme isomorphism identifying `stanleyReisnerScheme R (F.sumJoin G)` with the fiber
product of `stanleyReisnerScheme R F` and `stanleyReisnerScheme R G` over `Spec (.of R)`. -/
noncomputable def stanleyReisnerSumJoinIsoPullback (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerScheme R (F.sumJoin G) ≅
      Limits.pullback (stanleyReisnerToSpec R F) (stanleyReisnerToSpec R G) :=
  specIsoOfAlgEquiv.{max u v} (_root_.MvPolynomial.stanleyReisnerSumJoinAlgEquiv R F G) ≪≫
    (pullbackSpecIso.{max u v} R (_root_.MvPolynomial.StanleyReisnerRing R F)
      (_root_.MvPolynomial.StanleyReisnerRing R G)).symm

/-- Unfolding identity for `stanleyReisnerSumJoinIsoPullback R F G` in terms of `specIsoOfAlgEquiv`
and `pullbackSpecIso`. -/
lemma stanleyReisnerSumJoinIsoPullback_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerSumJoinIsoPullback R F G =
      (specIsoOfAlgEquiv.{max u v} (_root_.MvPolynomial.stanleyReisnerSumJoinAlgEquiv R F G) ≪≫
        (pullbackSpecIso.{max u v} R (_root_.MvPolynomial.StanleyReisnerRing R F)
          (_root_.MvPolynomial.StanleyReisnerRing R G)).symm) := (rfl)

/-- `(stanleyReisnerSumJoinIsoPullback R F G).hom` commutes with the first pullback projection. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSumJoinIsoPullback_hom_fst
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (stanleyReisnerSumJoinIsoPullback R F G).hom ≫
        Limits.pullback.fst (stanleyReisnerToSpec R F) (stanleyReisnerToSpec R G) =
      stanleyReisnerSumJoinFst R F G := by
  dsimp [stanleyReisnerSumJoinIsoPullback, stanleyReisnerToSpec]
  rw [Category.assoc, pullbackSpecIso_inv_fst, specIsoOfAlgEquiv_hom, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, stanleyReisnerSumJoinFst_def]
  congr 2
  exact RingHom.ext fun x ↦
    _root_.MvPolynomial.stanleyReisnerSumJoinAlgEquiv_symm_includeLeft R F G x

/-- `(stanleyReisnerSumJoinIsoPullback R F G).hom` commutes with the second pullback projection. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSumJoinIsoPullback_hom_snd
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (stanleyReisnerSumJoinIsoPullback R F G).hom ≫
        Limits.pullback.snd (stanleyReisnerToSpec R F) (stanleyReisnerToSpec R G) =
      stanleyReisnerSumJoinSnd R F G := by
  dsimp [stanleyReisnerSumJoinIsoPullback, stanleyReisnerToSpec]
  rw [Category.assoc, pullbackSpecIso_inv_snd, specIsoOfAlgEquiv_hom, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, stanleyReisnerSumJoinSnd_def]
  congr 2
  exact RingHom.ext fun y ↦
    _root_.MvPolynomial.stanleyReisnerSumJoinAlgEquiv_symm_includeRight R F G y

/-- `(stanleyReisnerSumJoinIsoPullback R F G).inv` intertwines `stanleyReisnerSumJoinFst R F G`
with `Limits.pullback.fst`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSumJoinIsoPullback_inv_fst
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (stanleyReisnerSumJoinIsoPullback R F G).inv ≫ stanleyReisnerSumJoinFst R F G =
      Limits.pullback.fst (stanleyReisnerToSpec R F) (stanleyReisnerToSpec R G) := by
  rw [← stanleyReisnerSumJoinIsoPullback_hom_fst, Iso.inv_hom_id_assoc]

/-- `(stanleyReisnerSumJoinIsoPullback R F G).inv` intertwines `stanleyReisnerSumJoinSnd R F G`
with `Limits.pullback.snd`. -/
@[reassoc (attr := simp)] theorem stanleyReisnerSumJoinIsoPullback_inv_snd
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (stanleyReisnerSumJoinIsoPullback R F G).inv ≫ stanleyReisnerSumJoinSnd R F G =
      Limits.pullback.snd (stanleyReisnerToSpec R F) (stanleyReisnerToSpec R G) := by
  rw [← stanleyReisnerSumJoinIsoPullback_hom_snd, Iso.inv_hom_id_assoc]

/-- `stanleyReisnerScheme R (F.sumJoin G)` together with `stanleyReisnerSumJoinFst` and
`stanleyReisnerSumJoinSnd` forms a pullback square over `Spec (.of R)`. -/
theorem isPullback_stanleyReisnerSumJoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    IsPullback (stanleyReisnerSumJoinFst R F G) (stanleyReisnerSumJoinSnd R F G)
      (stanleyReisnerToSpec R F) (stanleyReisnerToSpec R G) :=
  IsPullback.of_iso_pullback
    ⟨(stanleyReisnerSumJoinFst_toSpec R F G).trans (stanleyReisnerSumJoinSnd_toSpec R F G).symm⟩
    (stanleyReisnerSumJoinIsoPullback R F G)
    (stanleyReisnerSumJoinIsoPullback_hom_fst R F G)
    (stanleyReisnerSumJoinIsoPullback_hom_snd R F G)

end SumJoinPullback

end AlgebraicGeometry

/-! ### 4. Simplicial Complex Specializations and `Fin 3` Separation Witnesses -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

universe u v

/-- Affine Stanley–Reisner scheme `AlgebraicGeometry.stanleyReisnerScheme R K.faceIdeal` of a
pre-abstract simplicial complex `K`. -/
noncomputable abbrev stanleyReisnerScheme {ι : Type v} (K : _root_.PreAbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] : _root_.AlgebraicGeometry.Scheme.{max u v} :=
  AlgebraicGeometry.stanleyReisnerScheme R K.faceIdeal

/-- Unfolding identity for `K.stanleyReisnerScheme R` in terms of `K.faceIdeal`. -/
lemma stanleyReisnerScheme_def {ι : Type v} (K : _root_.PreAbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] :
    stanleyReisnerScheme K R = AlgebraicGeometry.stanleyReisnerScheme R K.faceIdeal := (rfl)

/-- Over `[Nontrivial R]`, `K.stanleyReisnerScheme R` is nonempty. -/
instance instNonemptyStanleyReisnerScheme {ι : Type v} (K : _root_.PreAbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] [Nontrivial R] :
    Nonempty (stanleyReisnerScheme K R) :=
  (AlgebraicGeometry.nonempty_stanleyReisnerScheme_iff R).mpr K.faceIdeal_ne_bot

/-- Canonical isomorphism identifying `(K.join L).stanleyReisnerScheme R` with the fiber product of
`K.stanleyReisnerScheme R` and `L.stanleyReisnerScheme R` over `Spec (.of R)`. -/
noncomputable def stanleyReisnerJoinIsoPullback {α β : Type v}
    (K : _root_.PreAbstractSimplicialComplex α) (L : _root_.PreAbstractSimplicialComplex β)
    (R : Type (max u v)) [CommRing R] :
    stanleyReisnerScheme (K.join L) R ≅
      Limits.pullback (AlgebraicGeometry.stanleyReisnerToSpec R K.faceIdeal)
        (AlgebraicGeometry.stanleyReisnerToSpec R L.faceIdeal) :=
  AlgebraicGeometry.specIsoOfAlgEquiv.{max u v} (K.stanleyReisnerJoinAlgEquiv L R) ≪≫
    (_root_.AlgebraicGeometry.pullbackSpecIso.{max u v} R (K.StanleyReisnerRing R)
      (L.StanleyReisnerRing R)).symm

/-- Unfolding identity for `K.stanleyReisnerJoinIsoPullback L R` via `specIsoOfAlgEquiv` and
`pullbackSpecIso`. -/
lemma stanleyReisnerJoinIsoPullback_def {α β : Type v}
    (K : _root_.PreAbstractSimplicialComplex α) (L : _root_.PreAbstractSimplicialComplex β)
    (R : Type (max u v)) [CommRing R] :
    stanleyReisnerJoinIsoPullback K L R =
      (AlgebraicGeometry.specIsoOfAlgEquiv.{max u v} (K.stanleyReisnerJoinAlgEquiv L R) ≪≫
        (_root_.AlgebraicGeometry.pullbackSpecIso.{max u v} R (K.StanleyReisnerRing R)
          (L.StanleyReisnerRing R)).symm) := (rfl)

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

universe u v

/-- Affine Stanley–Reisner scheme `AlgebraicGeometry.stanleyReisnerScheme R K.faceIdeal` of an
abstract simplicial complex `K`. -/
noncomputable abbrev stanleyReisnerScheme {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] : _root_.AlgebraicGeometry.Scheme.{max u v} :=
  AlgebraicGeometry.stanleyReisnerScheme R K.faceIdeal

/-- Unfolding identity for `K.stanleyReisnerScheme R` in terms of `K.faceIdeal`. -/
lemma stanleyReisnerScheme_def {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] :
    stanleyReisnerScheme K R = AlgebraicGeometry.stanleyReisnerScheme R K.faceIdeal := (rfl)

/-- `K.toPreAbstractSimplicialComplex.stanleyReisnerScheme R` agrees definitionally with
`K.stanleyReisnerScheme R`. -/
lemma toPreAbstractSimplicialComplex_stanleyReisnerScheme {ι : Type v}
    (K : _root_.AbstractSimplicialComplex ι) (R : Type (max u v)) [CommRing R] :
    PreAbstractSimplicialComplex.stanleyReisnerScheme K.toPreAbstractSimplicialComplex R =
      stanleyReisnerScheme K R := (rfl)

/-- Over `[Nontrivial R]`, `K.stanleyReisnerScheme R` is nonempty. -/
instance instNonemptyStanleyReisnerScheme {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] [Nontrivial R] :
    Nonempty (stanleyReisnerScheme K R) :=
  PreAbstractSimplicialComplex.instNonemptyStanleyReisnerScheme K.toPreAbstractSimplicialComplex R

/-- Canonical isomorphism identifying `(K.join L).stanleyReisnerScheme R` with the fiber product of
`K.stanleyReisnerScheme R` and `L.stanleyReisnerScheme R` over `Spec (.of R)`. -/
noncomputable def stanleyReisnerJoinIsoPullback {α β : Type v}
    (K : _root_.AbstractSimplicialComplex α) (L : _root_.AbstractSimplicialComplex β)
    (R : Type (max u v)) [CommRing R] :
    stanleyReisnerScheme (K.join L) R ≅
      Limits.pullback (AlgebraicGeometry.stanleyReisnerToSpec R K.faceIdeal)
        (AlgebraicGeometry.stanleyReisnerToSpec R L.faceIdeal) :=
  AlgebraicGeometry.specIsoOfAlgEquiv.{max u v} (K.stanleyReisnerJoinAlgEquiv L R) ≪≫
    (_root_.AlgebraicGeometry.pullbackSpecIso.{max u v} R (K.StanleyReisnerRing R)
      (L.StanleyReisnerRing R)).symm

/-- Unfolding identity for `K.stanleyReisnerJoinIsoPullback L R` via `specIsoOfAlgEquiv` and
`pullbackSpecIso`. -/
lemma stanleyReisnerJoinIsoPullback_def {α β : Type v}
    (K : _root_.AbstractSimplicialComplex α) (L : _root_.AbstractSimplicialComplex β)
    (R : Type (max u v)) [CommRing R] :
    stanleyReisnerJoinIsoPullback K L R =
      (AlgebraicGeometry.specIsoOfAlgEquiv.{max u v} (K.stanleyReisnerJoinAlgEquiv L R) ≪≫
        (_root_.AlgebraicGeometry.pullbackSpecIso.{max u v} R (K.StanleyReisnerRing R)
          (L.StanleyReisnerRing R)).symm) := (rfl)

section FinThreeWitnesses
private lemma faceIdeal_top_eq {ι : Type*} :
    (⊤ : _root_.AbstractSimplicialComplex ι).faceIdeal = ⊤ := by
  rw [faceIdeal_def, top_toPreAbstractSimplicialComplex,
    _root_.PreAbstractSimplicialComplex.faceIdeal_top]

/-- Over `[IsDomain R]`, the Stanley–Reisner scheme of the full simplex
`⊤ : AbstractSimplicialComplex ι` is an integral scheme. -/
theorem isIntegral_stanleyReisnerScheme_top {ι : Type v} (R : Type (max u v)) [CommRing R]
    [IsDomain R] :
    _root_.AlgebraicGeometry.IsIntegral
      (stanleyReisnerScheme (⊤ : _root_.AbstractSimplicialComplex ι) R) := by
  rw [stanleyReisnerScheme_def, faceIdeal_top_eq, AlgebraicGeometry.stanleyReisnerScheme_def,
    _root_.AlgebraicGeometry.affine_isIntegral_iff]
  exact (MvPolynomial.stanleyReisnerTopAlgEquiv R (ι := ι)).toRingEquiv.toMulEquiv.isDomain
    (_root_.MvPolynomial ι R)

/-- Over `[IsDomain R]`, `(⊤ : AbstractSimplicialComplex (Fin 3)).stanleyReisnerScheme R` is an
integral scheme (`Spec R[X₀, X₁, X₂]`). -/
theorem isIntegral_stanleyReisnerScheme_top_fin_three (R : Type u) [CommRing R] [IsDomain R] :
    _root_.AlgebraicGeometry.IsIntegral
      (stanleyReisnerScheme (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) R) :=
  isIntegral_stanleyReisnerScheme_top R

/-- Over `[IsReduced R]`, `(⊥ : AbstractSimplicialComplex (Fin 3)).stanleyReisnerScheme R` (union
of the three coordinate axes in `𝔸³_R`) is a reduced scheme. -/
theorem isReduced_stanleyReisnerScheme_bot_fin_three (R : Type u) [CommRing R]
    [_root_.IsReduced R] :
    _root_.AlgebraicGeometry.IsReduced
      (stanleyReisnerScheme (⊥ : _root_.AbstractSimplicialComplex (Fin 3)) R) := inferInstance

/-- Over `[Nontrivial R]`, `(⊥ : AbstractSimplicialComplex (Fin 3)).stanleyReisnerScheme R` is
nonempty. -/
theorem nonempty_stanleyReisnerScheme_bot_fin_three (R : Type u) [CommRing R] [Nontrivial R] :
    Nonempty (stanleyReisnerScheme (⊥ : _root_.AbstractSimplicialComplex (Fin 3)) R) :=
  inferInstance

/-- Over any commutative ring `R`, `(⊥ : AbstractSimplicialComplex (Fin 3)).stanleyReisnerScheme R`
is not an integral scheme. -/
theorem not_isIntegral_stanleyReisnerScheme_bot_fin_three (R : Type u) [CommRing R] :
    ¬ _root_.AlgebraicGeometry.IsIntegral
      (stanleyReisnerScheme (⊥ : _root_.AbstractSimplicialComplex (Fin 3)) R) := by
  rw [stanleyReisnerScheme_def, AlgebraicGeometry.stanleyReisnerScheme_def,
    _root_.AlgebraicGeometry.affine_isIntegral_iff]
  intro hDom
  let F := (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal
  have hNontrivR : Nontrivial R := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact not_subsingleton (_root_.MvPolynomial.StanleyReisnerRing R F) inferInstance
  have hvar_ne : ∀ i : Fin 3, _root_.MvPolynomial.stanleyReisnerVar R F i ≠ 0 := by
    intro i hzero
    rw [_root_.MvPolynomial.stanleyReisnerVar_def,
      ← _root_.MvPolynomial.squarefreeMonomial_singleton R i,
      _root_.MvPolynomial.stanleyReisnerMk_eq_zero_iff,
      _root_.MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff] at hzero
    exact hzero (coe_mem_faceIdeal_iff.mpr
      (Or.inr ((⊥ : _root_.AbstractSimplicialComplex (Fin 3)).singleton_mem i)))
  have hmul : _root_.MvPolynomial.stanleyReisnerVar R F 0 *
      _root_.MvPolynomial.stanleyReisnerVar R F 1 = 0 := by
    rw [_root_.MvPolynomial.stanleyReisnerVar_def, _root_.MvPolynomial.stanleyReisnerVar_def,
      ← map_mul, ← Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      ← _root_.MvPolynomial.squarefreeMonomial_def]
    refine _root_.MvPolynomial.stanleyReisnerMk_squarefreeMonomial_eq_zero R ?_
    rw [coe_mem_faceIdeal_iff, _root_.TauCeti.AbstractSimplicialComplex.mem_bot, not_or, not_exists]
    refine ⟨by decide, fun v hv ↦ ?_⟩; have hc := congrArg Finset.card hv; simp at hc
  exact (mul_eq_zero.mp hmul).elim (hvar_ne 0) (hvar_ne 1)

/-- Positive witness on `Fin 3`: over `[IsDomain R]`, there exists an abstract simplicial complex
whose Stanley–Reisner scheme is integral. -/
theorem exists_isIntegral_stanleyReisnerScheme_fin_three (R : Type u) [CommRing R] [IsDomain R] :
    ∃ K : _root_.AbstractSimplicialComplex (Fin 3),
      _root_.AlgebraicGeometry.IsIntegral (stanleyReisnerScheme K R) :=
  ⟨⊤, isIntegral_stanleyReisnerScheme_top_fin_three R⟩

/-- Negative separation witness on `Fin 3`: over `[Nontrivial R] [IsReduced R]`, there exists an
abstract simplicial complex whose Stanley–Reisner scheme is reduced and nonempty, yet not
integral. -/
theorem exists_not_isIntegral_stanleyReisnerScheme_fin_three (R : Type u) [CommRing R]
    [Nontrivial R] [_root_.IsReduced R] :
    ∃ K : _root_.AbstractSimplicialComplex (Fin 3),
      _root_.AlgebraicGeometry.IsReduced (stanleyReisnerScheme K R) ∧
        Nonempty (stanleyReisnerScheme K R) ∧
          ¬ _root_.AlgebraicGeometry.IsIntegral (stanleyReisnerScheme K R) :=
  ⟨⊥, isReduced_stanleyReisnerScheme_bot_fin_three R,
    nonempty_stanleyReisnerScheme_bot_fin_three R,
    not_isIntegral_stanleyReisnerScheme_bot_fin_three R⟩

end FinThreeWitnesses

end AbstractSimplicialComplex

end PaperLib

end
