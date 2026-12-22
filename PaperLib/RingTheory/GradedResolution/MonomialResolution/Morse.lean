module

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Basic
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Taylor

/-!
# Algebraic Discrete Morse Complexes for Monomial Ideals

For a polynomial ring `MvPolynomial V k` (`[Finite V]`, `[CommRing k] [Nontrivial k]`), a
monomial ideal `I : Ideal (MvPolynomial V k)`, a linear order
`ord : LinearOrder (minimalMonomialGenFinset I)` on `𝒢(I)`, and a homogeneous acyclic Taylor
matching `A : Set (TaylorCell I × TaylorCell I)`, this module constructs the algebraic discrete
Morse chain complex (Batzies–Welker) on the `A`-critical cells of `I`:

1. **Critical basis and graded free modules**: `MvPolynomial.MorseBasisIdx`,
   `MvPolynomial.morseEmptyIdx`, `MvPolynomial.card_morseBasisIdx`, `MvPolynomial.morseCellDeg`,
   `MvPolynomial.morseTermObj`, `MvPolynomial.morseBasisGen`, and
   `MvPolynomial.subsingleton_morseTermObj_of_gt`.
2. **Gradient path sums and Morse differentials**: `MvPolynomial.morseWalkSum`
   (`morseWalkSum_of_mem_left`, `morseWalkSum_of_isCriticalCell`, `morseWalkSum_zigzag`,
   `cellLcmExp_le_of_morseWalkSum_ne_zero`), `MvPolynomial.morseGradCoeff`,
   `MvPolynomial.morseDiffHom`, `MvPolynomial.morseDiff`, and
   `MvPolynomial.isHomogeneous_morseDiff`.

## Main declarations

- `MvPolynomial.MorseBasisIdx`, `MvPolynomial.morseEmptyIdx`,
  `MvPolynomial.morseBasisIdx_zero_eq`, `MvPolynomial.card_morseBasisIdx`,
  `MvPolynomial.isEmpty_morseBasisIdx_of_gt`
- `MvPolynomial.morseCellDeg`, `MvPolynomial.morseTermObj`, `MvPolynomial.morseBasisGen`,
  `MvPolynomial.sum_smul_morseBasisGen`, `MvPolynomial.morseTermObj_hom_ext`,
  `MvPolynomial.subsingleton_morseTermObj_of_gt`
- `MvPolynomial.morseWalkSum`, `MvPolynomial.morseWalkSum_of_mem_left`,
  `MvPolynomial.morseWalkSum_of_isCriticalCell`, `MvPolynomial.morseWalkSum_zigzag`
- `MvPolynomial.morseGradCoeff`, `MvPolynomial.morseGradCoeff_eq_sum_univ`,
  `MvPolynomial.cellLcmExp_le_of_morseWalkSum_ne_zero`,
  `MvPolynomial.cellLcmExp_le_of_morseGradCoeff_ne_zero`,
  `MvPolynomial.cellLcmQuot_eq_one_of_mem`, `MvPolynomial.mul_cellLcmQuot_mul_cellLcmQuot`
- `MvPolynomial.morseDiffHom`, `MvPolynomial.morseDiffHom_hom`, `MvPolynomial.morseDiff`,
  `MvPolynomial.morseDiff_basisGen`, `MvPolynomial.morseDiff_apply`,
  `MvPolynomial.isHomogeneous_morseDiff`

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open CategoryTheory
open scoped BigOperators _root_.DirectSum

universe u

/-! ### 1. Critical Basis Indexing, Degree Shifts, and Graded Morse Free Modules -/

section BasisIndexing
variable {V : Type u} {k : Type u} [CommRing k] [Finite V]

/-- Index type `𝒞_r^A = {σ : TaylorCell I // σ.card = r ∧ IsCriticalCell A σ}` of
`A`-critical Taylor cells of cardinality `r` in homological degree `r : ℕ`. -/
abbrev MorseBasisIdx (I : Ideal (MvPolynomial V k)) (A : Set (TaylorCell I × TaylorCell I))
    (r : ℕ) : Type u :=
  {σ : TaylorCell I // σ.card = r ∧ IsCriticalCell A σ}

/-- Finite type instance on `MorseBasisIdx I A r` via `TaylorCell I`. -/
noncomputable instance instFintypeMorseBasisIdx (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) : Fintype (MorseBasisIdx I A r) :=
  Fintype.ofFinite _

/-- The unique empty critical cell `⟨∅, Finset.card_empty, ...⟩` in `MorseBasisIdx I A 0` for a
proper ideal `I ≠ ⊤` and homogeneous Taylor matching `A`. -/
@[expose] def morseEmptyIdx [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) : MorseBasisIdx I A 0 :=
  ⟨∅, Finset.card_empty, isCriticalCell_empty_of_ne_top hItop hA⟩

/-- Definitional unfolding of `MvPolynomial.morseEmptyIdx`. -/
lemma morseEmptyIdx_def [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) :
    morseEmptyIdx hItop hA =
      ⟨∅, Finset.card_empty, isCriticalCell_empty_of_ne_top hItop hA⟩ := rfl

/-- The underlying cell of `morseEmptyIdx hItop hA` is `∅`. -/
@[simp, grind =] theorem coe_morseEmptyIdx [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) :
    (morseEmptyIdx hItop hA).val = ∅ := rfl

/-- Every `0`-cell index in `MorseBasisIdx I A 0` equals `morseEmptyIdx hItop hA`. -/
theorem morseBasisIdx_zero_eq [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) (σ : MorseBasisIdx I A 0) :
    σ = morseEmptyIdx hItop hA :=
  Subtype.ext (Finset.card_eq_zero.mp σ.property.1)

private def morseBasisIdxEquivCriticalCells (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) :
    MorseBasisIdx I A r ≃ criticalCellsOfCard I A r where
  toFun σ := ⟨σ.val, mem_criticalCellsOfCard_iff.mpr σ.property⟩
  invFun τ := ⟨τ.val, mem_criticalCellsOfCard_iff.mp τ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In homological degree `r`, `MorseBasisIdx I A r` has cardinality `morseRank I A r`. -/
theorem card_morseBasisIdx (I : Ideal (MvPolynomial V k)) (A : Set (TaylorCell I × TaylorCell I))
    (r : ℕ) : Fintype.card (MorseBasisIdx I A r) = morseRank I A r := by
  rw [Fintype.card_congr (morseBasisIdxEquivCriticalCells I A r), Fintype.card_coe,
    morseRank_def]

/-- Above `n = (minimalMonomialGenFinset I).card`, `MorseBasisIdx I A r` is empty. -/
theorem isEmpty_morseBasisIdx_of_gt {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) : IsEmpty (MorseBasisIdx I A r) := by
  refine ⟨fun σ ↦ ?_⟩
  have hle : σ.val.card ≤ Fintype.card (minimalMonomialGenFinset I) := Finset.card_le_univ σ.val
  rw [σ.property.1, Fintype.card_coe] at hle
  omega

end BasisIndexing

section MorseModules
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Internal `ℤ`-degree shift `((cellLcmExp σ.1).degree : ℤ)` assigned to a critical basis cell
`σ : MorseBasisIdx I A r`. -/
noncomputable def morseCellDeg (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) (σ : MorseBasisIdx I A r) : ℤ :=
  ((cellLcmExp σ.val).degree : ℤ)

/-- Definitional unfolding of `MvPolynomial.morseCellDeg`. -/
@[grind =] lemma morseCellDeg_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) (σ : MorseBasisIdx I A r) :
    morseCellDeg I A r σ = ((cellLcmExp σ.val).degree : ℤ) := by rfl

/-- Every `0`-cell in `MorseBasisIdx I A 0` has internal degree `0`. -/
@[simp, grind =] theorem morseCellDeg_zero (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (σ : MorseBasisIdx I A 0) :
    morseCellDeg I A 0 σ = 0 := by
  rw [morseCellDeg_def, Finset.card_eq_zero.mp σ.property.1, cellLcmExp_empty, map_zero,
      Nat.cast_zero]

/-- The `r`-th graded free Morse module `⨁_{σ ∈ 𝒞_r^A} R(-deg(lcm(σ)))` as an object of
`TauCeti.GradedModuleCat (TauCeti.mvPolynomialGrade V k)`. -/
noncomputable abbrev morseTermObj (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) :
    TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (morseCellDeg I A r)

/-- Standard homogeneous basis vector `e^A_σ` (`σ : MorseBasisIdx I A r`) of `morseTermObj I A r`.
-/
noncomputable def morseBasisGen (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) (σ : MorseBasisIdx I A r) :
    morseTermObj I A r :=
  TauCeti.GradedModuleCat.freeGenerator
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := morseCellDeg I A r) σ

/-- Definitional unfolding of `MvPolynomial.morseBasisGen`. -/
lemma morseBasisGen_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) (σ : MorseBasisIdx I A r) :
    morseBasisGen I A r σ =
      TauCeti.GradedModuleCat.freeGenerator
        (𝒜 := TauCeti.mvPolynomialGrade V k) (d := morseCellDeg I A r) σ := by rfl

/-- Representation of `morseBasisGen I A r σ` as the direct-sum generator
`DirectSum.lof _ _ _ σ 1`. -/
theorem morseBasisGen_eq_lof (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ)
    [DecidableEq (MorseBasisIdx I A r)] (σ : MorseBasisIdx I A r) :
    morseBasisGen I A r σ =
      DirectSum.lof (MvPolynomial V k) (MorseBasisIdx I A r)
        (fun _ ↦ MvPolynomial V k) σ 1 := by
  rw [morseBasisGen_def, TauCeti.GradedModuleCat.freeGenerator_eq_lof]

/-- Coordinate evaluation of `morseBasisGen I A r σ` at `τ`. -/
@[simp, grind =] theorem morseBasisGen_apply (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ)
    [DecidableEq (MorseBasisIdx I A r)] (σ τ : MorseBasisIdx I A r) :
    morseBasisGen I A r σ τ = if σ = τ then 1 else 0 := by
  rw [morseBasisGen_def, TauCeti.GradedModuleCat.freeGenerator_apply]

/-- Each basis vector `morseBasisGen I A r σ` is homogeneous of internal degree
`morseCellDeg I A r σ`. -/
theorem morseBasisGen_mem_piece (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) (σ : MorseBasisIdx I A r) :
    morseBasisGen I A r σ ∈ (morseTermObj I A r).grading.piece (morseCellDeg I A r σ) := by
  rw [morseBasisGen_def]
  exact TauCeti.GradedModuleCat.freeGenerator_mem_free_piece σ

/-- Characterization of the internal degree-`p` piece of `morseTermObj I A r` via basis
coordinates. -/
theorem mem_morseTermObj_piece_iff (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (r : ℕ) (p : ℤ) (x : morseTermObj I A r) :
    x ∈ (morseTermObj I A r).grading.piece p ↔
      ∀ σ : MorseBasisIdx I A r,
        x σ ∈ TauCeti.mvPolynomialGrade V k (p - morseCellDeg I A r σ) :=
  TauCeti.GradedModuleCat.mem_free_piece_iff (TauCeti.mvPolynomialGrade V k)
    (morseCellDeg I A r) p x

/-- Coordinatewise extensionality on `morseTermObj I A r`. -/
theorem morseTermObj_ext {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ}
    {x y : morseTermObj I A r} (h : ∀ σ : MorseBasisIdx I A r, x σ = y σ) : x = y :=
  DFinsupp.ext h

/-- Coordinate evaluation of a finite sum in `morseTermObj I A r`. -/
theorem morseTermObj_sum_apply {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → morseTermObj I A r) (τ : MorseBasisIdx I A r) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ :=
  map_sum (DirectSum.component (MvPolynomial V k) (MorseBasisIdx I A r)
    (fun _ ↦ MvPolynomial V k) τ) f s

/-- Coordinate evaluation of scalar multiplication in `morseTermObj I A r`. -/
theorem morseTermObj_smul_apply {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ}
    (a : MvPolynomial V k) (y : morseTermObj I A r) (τ : MorseBasisIdx I A r) :
    (a • y) τ = a * y τ :=
  map_smul (DirectSum.component (MvPolynomial V k) (MorseBasisIdx I A r)
    (fun _ ↦ MvPolynomial V k) τ) a y

/-- Coordinate extraction for a linear combination of `morseBasisGen I A r`. -/
theorem morseTermObj_sum_smul_basisGen_apply {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ}
    (f : MorseBasisIdx I A r → MvPolynomial V k) (τ : MorseBasisIdx I A r) :
    (∑ σ : MorseBasisIdx I A r, f σ • morseBasisGen I A r σ) τ = f τ := by
  classical
  rw [morseTermObj_sum_apply, Finset.sum_eq_single τ]
  · rw [morseTermObj_smul_apply, morseBasisGen_apply, ite_eq_left rfl, mul_one]
  · intro σ _ hστ
    rw [morseTermObj_smul_apply, morseBasisGen_apply, ite_eq_right hστ, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ τ))

/-- Finite basis expansion `x = ∑ σ, x σ • morseBasisGen I A r σ` in `morseTermObj I A r`. -/
theorem sum_smul_morseBasisGen {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ} (x : morseTermObj I A r) :
    ∑ σ : MorseBasisIdx I A r, x σ • morseBasisGen I A r σ = x :=
  morseTermObj_ext (morseTermObj_sum_smul_basisGen_apply x)

/-- Two `MvPolynomial V k`-linear maps out of `morseTermObj I A r` agree iff they agree on every
basis generator `morseBasisGen I A r σ`. -/
theorem morseTermObj_hom_ext {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ} {M : Type*}
    [AddCommMonoid M] [Module (MvPolynomial V k) M]
    {f g : morseTermObj I A r →ₗ[MvPolynomial V k] M}
    (h : ∀ σ : MorseBasisIdx I A r, f (morseBasisGen I A r σ) = g (morseBasisGen I A r σ)) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [← sum_smul_morseBasisGen x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_smul, map_smul, h σ]

/-- Above `n = (minimalMonomialGenFinset I).card`, `morseTermObj I A r` is a zero module
(`Subsingleton`). -/
theorem subsingleton_morseTermObj_of_gt {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) :
    Subsingleton (morseTermObj I A r) := by
  have hempty : IsEmpty (MorseBasisIdx I A r) := isEmpty_morseBasisIdx_of_gt hr
  exact ⟨fun _ _ ↦ morseTermObj_ext fun σ ↦ hempty.elim σ⟩

end MorseModules

/-! ### 2. Gradient Path Sums and the Morse Differential `∂^A` -/

section GradientPathSums
variable {V : Type u} {k : Type u} [CommRing k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- Sum of signed multiplicities `gradientPathMul ord A P` over all directed walks
`P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ''` when `morseDigraph I A` is acyclic. -/
noncomputable def morseWalkSum (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hAc : (morseDigraph I A).IsAcyclic)
    (σ' σ'' : TaylorCell I) : ℤ :=
  let _ : Finite _ := finite_arrowWalk_of_isAcyclic hAc σ' σ''
  let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'')
  ∑ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'', gradientPathMul ord A P

/-- Definitional unfolding of `MvPolynomial.morseWalkSum`. -/
lemma morseWalkSum_def (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hAc : (morseDigraph I A).IsAcyclic)
    (σ' σ'' : TaylorCell I) :
    morseWalkSum ord hAc σ' σ'' =
      (let _ : Finite _ := finite_arrowWalk_of_isAcyclic hAc σ' σ''
      let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'')
      ∑ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'', gradientPathMul ord A P) := by rfl

/-- If `σ'` is down-matched (`∃ η, (σ', η) ∈ A`) and `σ''` is `A`-critical of cardinality
`σ'.card = σ''.card`, then `morseWalkSum ord hAc σ' σ'' = 0`. -/
theorem morseWalkSum_of_mem_left (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsTaylorMatching I A)
    (hAc : (morseDigraph I A).IsAcyclic) {σ' σ'' : TaylorCell I}
    (hcrit : IsCriticalCell A σ'') (hcard : σ'.card = σ''.card)
    (hmatch : ∃ η, (σ', η) ∈ A) :
    morseWalkSum ord hAc σ' σ'' = 0 := by
  rw [morseWalkSum_def]
  dsimp only
  let _ : Finite _ := finite_arrowWalk_of_isAcyclic hAc σ' σ''
  let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'')
  have _ : IsEmpty (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'') :=
    isEmpty_arrowWalk_of_mem_matching_left hA hcrit hcard hmatch
  rw [Finset.univ_eq_empty, Finset.sum_empty]

/-- If both `σ'` and `σ''` are `A`-critical of cardinality `σ'.card = σ''.card`, then
`morseWalkSum ord hAc σ' σ'' = if σ' = σ'' then 1 else 0`. -/
theorem morseWalkSum_of_isCriticalCell (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsTaylorMatching I A)
    (hAc : (morseDigraph I A).IsAcyclic) {σ' σ'' : TaylorCell I}
    (hcrit' : IsCriticalCell A σ') (hcrit'' : IsCriticalCell A σ'')
    (hcard : σ'.card = σ''.card) :
    morseWalkSum ord hAc σ' σ'' = if σ' = σ'' then 1 else 0 := by
  classical
  rw [morseWalkSum_def]
  dsimp only
  let _ : Finite _ := finite_arrowWalk_of_isAcyclic hAc σ' σ''
  let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'')
  split_ifs with heq
  · subst heq
    rw [Finset.sum_eq_single (TauCeti.ArrowWalk.nil σ')]
    · exact gradientPathMul_nil ord A σ'
    · intro P _ hP
      exact False.elim (hP (arrowWalk_eq_nil_of_isCriticalCell hA hcrit' P))
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  · have _ : IsEmpty (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'') :=
      ⟨fun P ↦ heq (eq_and_length_eq_zero_of_isCriticalCell hA hcrit' hcrit'' hcard P).1⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]

/-- **Zig-zag recursion for gradient walk sums**: if `(τ, σ') ∈ A` and `σ''` is `A`-critical
with `σ'.card = σ''.card`, then `morseWalkSum ord hAc σ' σ''` expands over the unmatched faces
`η ∈ (τ.powersetCard σ'.card).erase σ'` of `τ`. -/
theorem morseWalkSum_zigzag (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsTaylorMatching I A)
    (hAc : (morseDigraph I A).IsAcyclic) {τ σ' σ'' : TaylorCell I}
    [DecidableEq (TaylorCell I)] (hτ : (τ, σ') ∈ A)
    (hcrit : IsCriticalCell A σ'') (hcard : σ'.card = σ''.card) :
    morseWalkSum ord hAc σ' σ'' =
      ∑ η ∈ (τ.powersetCard σ'.card).erase σ',
        (-cellIncidence ord τ σ') * cellIncidence ord τ η * morseWalkSum ord hAc η σ'' := by
  classical
  rw [morseWalkSum_def]
  dsimp only
  let _ : Finite _ := finite_arrowWalk_of_isAcyclic hAc σ' σ''
  let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'')
  let S := {η : TaylorCell I // (taylorDigraph I).Adj τ η ∧ (τ, η) ∉ A ∧ η.card = σ'.card}
  let _ : Fintype S := Subtype.fintype _
  let _ (η : S) : Finite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ'') :=
    finite_arrowWalk_of_isAcyclic hAc η.val σ''
  let _ (η : S) : Fintype (TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ'') :=
    Fintype.ofFinite _
  let eqv := zigzagArrowWalkEquiv hA hτ hcrit hcard
  have hsum_sigma :
      (∑ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'', gradientPathMul ord A P) =
        ∑ p : (Σ η : S, TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ''),
          (-cellIncidence ord τ σ') * cellIncidence ord τ p.1.val *
            gradientPathMul ord A p.2 := by
    refine Fintype.sum_equiv eqv _ _ fun P ↦ ?_
    have hP : P = eqv.symm (eqv P) := (eqv.left_inv P).symm
    conv_lhs => rw [hP]
    obtain ⟨⟨η, hη⟩, Q⟩ := eqv P
    rw [zigzagArrowWalkEquiv_symm_apply, gradientPathMul_comp, gradientPathMul_comp,
      gradientPathMul_cons, gradientPathMul_nil, one_mul, gradientPathMul_cons,
      gradientPathMul_nil, one_mul, gradientArcWeight_of_mem ord hτ]
    have hnot_rev : (η, τ) ∉ A := fun hmem ↦ by
      have hc1 := (hA.adj_of_mem hmem).2
      have hc2 := hη.1.2
      omega
    rw [gradientArcWeight_of_notMem ord hnot_rev, mul_assoc]
  rw [hsum_sigma, Fintype.sum_sigma]
  have hfactor :
      (∑ η : S, ∑ Q : TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ'',
        (-cellIncidence ord τ σ') * cellIncidence ord τ η.val * gradientPathMul ord A Q) =
      ∑ η : S,
        (-cellIncidence ord τ σ') * cellIncidence ord τ η.val * morseWalkSum ord hAc η.val σ'' := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← Finset.mul_sum, morseWalkSum_def]
  rw [hfactor]
  let eqvS : S ≃ ↥((τ.powersetCard σ'.card).erase σ') :=
    { toFun η := ⟨η.val, Finset.mem_erase.mpr
        ⟨fun heq ↦ η.property.2.1 (by rw [heq]; exact hτ),
          Finset.mem_powersetCard.mpr ⟨η.property.1.1, η.property.2.2⟩⟩⟩
      invFun η := ⟨η.val, by
        obtain ⟨hne, hpc⟩ := Finset.mem_erase.mp η.property
        obtain ⟨hsub, hcardη⟩ := Finset.mem_powersetCard.mp hpc
        have hτcard := (hA.adj_of_mem hτ).2
        refine ⟨⟨hsub, by omega⟩, fun hmem ↦ hne (hA.snd_eq_of_mem hmem hτ), hcardη⟩⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl }
  refine (Fintype.sum_equiv eqvS _
    (fun η : ↥((τ.powersetCard σ'.card).erase σ') ↦
      (-cellIncidence ord τ σ') * cellIncidence ord τ η.val * morseWalkSum ord hAc η.val σ'')
    fun _ ↦ rfl).trans ?_
  exact Finset.sum_coe_sort ((τ.powersetCard σ'.card).erase σ')
    (fun η ↦ (-cellIncidence ord τ σ') * cellIncidence ord τ η * morseWalkSum ord hAc η σ'')

/-- Gradient coefficient `morseGradCoeff ord hAc σ σ''` of `e^A_{σ''}` in `∂^A(e^A_σ)`. -/
noncomputable def morseGradCoeff (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hAc : (morseDigraph I A).IsAcyclic)
    (σ σ'' : TaylorCell I) : ℤ :=
  ∑ σ' ∈ σ.powersetCard (σ.card - 1), cellIncidence ord σ σ' * morseWalkSum ord hAc σ' σ''

/-- Definitional unfolding of `MvPolynomial.morseGradCoeff`. -/
lemma morseGradCoeff_def (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hAc : (morseDigraph I A).IsAcyclic)
    (σ σ'' : TaylorCell I) :
    morseGradCoeff ord hAc σ σ'' =
      ∑ σ' ∈ σ.powersetCard (σ.card - 1),
        cellIncidence ord σ σ' * morseWalkSum ord hAc σ' σ'' := by rfl

/-- Equivalence between `morseGradCoeff ord hAc σ σ''` and summing over all `σ' : TaylorCell I`.
-/
theorem morseGradCoeff_eq_sum_univ (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hAc : (morseDigraph I A).IsAcyclic)
    (σ σ'' : TaylorCell I) :
    morseGradCoeff ord hAc σ σ'' =
      ∑ σ' : TaylorCell I, cellIncidence ord σ σ' * morseWalkSum ord hAc σ' σ'' := by
  rw [morseGradCoeff_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun σ' _ hnot ↦ ?_
  rw [Finset.mem_powersetCard] at hnot
  rw [cellIncidence_of_not_adj ord (fun ⟨hs, hc⟩ ↦ hnot ⟨hs, by omega⟩), zero_mul]

end GradientPathSums

section MorseDifferential
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Under a homogeneous Taylor matching, a nonzero walk sum `morseWalkSum ord hAc σ' σ'' ≠ 0`
forces `cellLcmExp σ'' ≤ cellLcmExp σ'`. -/
theorem cellLcmExp_le_of_morseWalkSum_ne_zero {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hHom : IsHomogeneousTaylorMatching I A) (hAc : (morseDigraph I A).IsAcyclic)
    {σ' σ'' : TaylorCell I} (hne : morseWalkSum ord hAc σ' σ'' ≠ 0) :
    cellLcmExp σ'' ≤ cellLcmExp σ' := by
  let _ : Finite _ := finite_arrowWalk_of_isAcyclic hAc σ' σ''
  let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'')
  rw [morseWalkSum_def] at hne
  obtain ⟨P, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact cellLcmExp_le_of_arrowWalk hHom P

/-- Under a homogeneous Taylor matching, a nonzero Morse differential coefficient
`morseGradCoeff ord hAc σ σ'' ≠ 0` forces `cellLcmExp σ'' ≤ cellLcmExp σ`. -/
theorem cellLcmExp_le_of_morseGradCoeff_ne_zero {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hHom : IsHomogeneousTaylorMatching I A) (hAc : (morseDigraph I A).IsAcyclic)
    {σ σ'' : TaylorCell I} (hne : morseGradCoeff ord hAc σ σ'' ≠ 0) :
    cellLcmExp σ'' ≤ cellLcmExp σ := by
  rw [morseGradCoeff_def] at hne
  obtain ⟨σ', hσ', hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsub := (Finset.mem_powersetCard.mp hσ').1
  have hws : morseWalkSum ord hAc σ' σ'' ≠ 0 := fun h0 ↦ hterm (by rw [h0, mul_zero])
  exact (cellLcmExp_le_of_morseWalkSum_ne_zero ord hHom hAc hws).trans (cellLcmExp_mono hsub)

/-- For a homogeneous Taylor matching `A`, every matched pair `(a, b) ∈ A` has
`cellLcmQuot a b = 1`. -/
theorem cellLcmQuot_eq_one_of_mem {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} (hHom : IsHomogeneousTaylorMatching I A)
    {a b : TaylorCell I} (h : (a, b) ∈ A) : cellLcmQuot a b = 1 := by
  rw [cellLcmQuot_def, cellLcm_eq_cellLcm_iff.mp (hHom.2 (a, b) h), tsub_self, one_def]

/-- Multiplicative cocycle law for integer-weighted LCM quotients `x * cellLcmQuot a b` and
`y * cellLcmQuot b c` when vanishing or exponent monotonicity holds. -/
theorem mul_cellLcmQuot_mul_cellLcmQuot {I : Ideal (MvPolynomial V k)}
    {a b c : TaylorCell I} {x y : ℤ}
    (h1 : x = 0 ∨ cellLcmExp b ≤ cellLcmExp a) (h2 : y = 0 ∨ cellLcmExp c ≤ cellLcmExp b) :
    ((x : MvPolynomial V k) * cellLcmQuot a b) * ((y : MvPolynomial V k) * cellLcmQuot b c) =
      ((x * y : ℤ) : MvPolynomial V k) * cellLcmQuot a c := by
  rcases h1 with rfl | h1
  · simp
  rcases h2 with rfl | h2
  · simp
  rw [Int.cast_mul, mul_mul_mul_comm, cellLcmQuot_mul_cellLcmQuot h2 h1]

private lemma cellLcmQuot_smul_morseBasisGen_mem_piece {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ}
    {σ : TaylorCell I} {σ'' : MorseBasisIdx I A r} (hle : cellLcmExp σ''.val ≤ cellLcmExp σ)
    (c : ℤ) :
    ((c : MvPolynomial V k) * cellLcmQuot σ σ''.val) • morseBasisGen I A r σ'' ∈
      (morseTermObj I A r).grading.piece ((cellLcmExp σ).degree : ℤ) := by
  let _ := (morseTermObj I A r).gradedSMul
  have hq_mem : cellLcmQuot σ σ''.val ∈
      TauCeti.mvPolynomialGrade V k (((cellLcmExp σ - cellLcmExp σ''.val).degree : ℕ) : ℤ) := by
    rw [cellLcmQuot_def]
    exact TauCeti.monomial_mem_mvPolynomialGrade V k (cellLcmExp σ - cellLcmExp σ''.val) 1
  have hcoef_mem : (c : MvPolynomial V k) * cellLcmQuot σ σ''.val ∈
      TauCeti.mvPolynomialGrade V k (((cellLcmExp σ - cellLcmExp σ''.val).degree : ℕ) : ℤ) := by
    rw [← zsmul_eq_mul]
    exact zsmul_mem hq_mem c
  have hsmul := SetLike.GradedSMul.smul_mem
    (B := (morseTermObj I A r).grading.piece) hcoef_mem (morseBasisGen_mem_piece I A r σ'')
  have hdeg : (((cellLcmExp σ - cellLcmExp σ''.val).degree : ℕ) : ℤ) + morseCellDeg I A r σ'' =
      ((cellLcmExp σ).degree : ℤ) := by
    rw [morseCellDeg_def, ← Nat.cast_add, ← map_add Finsupp.degree,
      tsub_add_cancel_of_le hle]
  rwa [vadd_eq_add, hdeg] at hsmul

/-- Homogeneity of the image of a critical basis generator `morseBasisGen I A (r + 1) σ` under the
Morse differential formula. -/
theorem morseDiff_basisGen_mem_piece {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (σ : MorseBasisIdx I A (r + 1)) :
    (∑ σ'' : MorseBasisIdx I A r,
      ((morseGradCoeff ord hA.2.1 σ.val σ''.val : MvPolynomial V k) * cellLcmQuot σ.val σ''.val) •
        morseBasisGen I A r σ'') ∈
      (morseTermObj I A r).grading.piece (morseCellDeg I A (r + 1) σ) := by
  refine Submodule.sum_mem _ fun σ'' _ ↦ ?_
  by_cases hc : morseGradCoeff ord hA.2.1 σ.val σ''.val = 0
  · rw [hc, Int.cast_zero, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  · rw [morseCellDeg_def]
    exact cellLcmQuot_smul_morseBasisGen_mem_piece
      (cellLcmExp_le_of_morseGradCoeff_ne_zero ord hA.isHomogeneousTaylorMatching hA.2.1 hc) _

/-- Bundled morphism of graded modules `morseTermObj I A (r + 1) ⟶ morseTermObj I A r`
underlying `MvPolynomial.morseDiff`. -/
noncomputable def morseDiffHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseTermObj I A (r + 1) ⟶ morseTermObj I A r :=
  TauCeti.GradedModuleCat.freeLift
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := morseCellDeg I A (r + 1))
    (M := morseTermObj I A r)
    fun σ ↦ ⟨∑ σ'' : MorseBasisIdx I A r,
      ((morseGradCoeff ord hA.2.1 σ.val σ''.val : MvPolynomial V k) * cellLcmQuot σ.val σ''.val) •
        morseBasisGen I A r σ'',
      morseDiff_basisGen_mem_piece ord hA r σ⟩

/-- Definitional unfolding of `MvPolynomial.morseDiffHom`. -/
lemma morseDiffHom_def {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseDiffHom ord hA r =
      TauCeti.GradedModuleCat.freeLift
        (𝒜 := TauCeti.mvPolynomialGrade V k) (d := morseCellDeg I A (r + 1))
        (M := morseTermObj I A r)
        fun σ ↦ ⟨∑ σ'' : MorseBasisIdx I A r,
          ((morseGradCoeff ord hA.2.1 σ.val σ''.val : MvPolynomial V k) * cellLcmQuot σ.val
              σ''.val) •
            morseBasisGen I A r σ'',
          morseDiff_basisGen_mem_piece ord hA r σ⟩ := by rfl

/-- The `r`-th discrete Morse differential `∂_{r + 1}^A : morseTermObj I A (r + 1) →ₗ[R]
morseTermObj I A r` sending `e^A_σ` to
`∑_{σ''} morseGradCoeff ord hAc σ.1 σ''.1 * (lcm(σ) / lcm(σ'')) • e^A_{σ''}`. -/
noncomputable def morseDiff {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseTermObj I A (r + 1) →ₗ[MvPolynomial V k] morseTermObj I A r :=
  (morseDiffHom ord hA r).hom

/-- Definitional unfolding of `MvPolynomial.morseDiff` via `MvPolynomial.morseDiffHom`. -/
lemma morseDiff_def {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseDiff ord hA r = (morseDiffHom ord hA r).hom := by rfl

/-- Rewriting `(morseDiffHom ord hA r).hom` to `morseDiff ord hA r`. -/
@[simp] theorem morseDiffHom_hom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    (morseDiffHom ord hA r).hom = morseDiff ord hA r := by rfl

/-- Evaluation of `morseDiff ord hA r` on the homogeneous basis generator `morseBasisGen`. -/
@[simp, grind =] theorem morseDiff_basisGen {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (σ : MorseBasisIdx I A (r + 1)) :
    morseDiff ord hA r (morseBasisGen I A (r + 1) σ) =
      ∑ σ'' : MorseBasisIdx I A r,
        ((morseGradCoeff ord hA.2.1 σ.val σ''.val : MvPolynomial V k) * cellLcmQuot σ.val σ''.val) •
          morseBasisGen I A r σ'' := by
  rw [morseDiff_def, morseDiffHom_def, morseBasisGen_def]
  exact TauCeti.GradedModuleCat.freeLift_generator
    (𝒜 := TauCeti.mvPolynomialGrade V k) _ σ

/-- Coordinate extraction for `morseDiff ord hA r x` at `σ'' : MorseBasisIdx I A r`. -/
@[grind =] theorem morseDiff_apply {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (x : morseTermObj I A (r + 1))
    (σ'' : MorseBasisIdx I A r) :
    morseDiff ord hA r x σ'' =
      ∑ σ : MorseBasisIdx I A (r + 1),
        x σ * ((morseGradCoeff ord hA.2.1 σ.val σ''.val : MvPolynomial V k) *
          cellLcmQuot σ.val σ''.val) := by
  classical
  conv_lhs => rw [← sum_smul_morseBasisGen x]
  rw [map_sum, morseTermObj_sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, morseDiff_basisGen, morseTermObj_smul_apply,
    morseTermObj_sum_smul_basisGen_apply]

/-- Every discrete Morse differential `morseDiff ord hA r` is homogeneous of internal degree `0`.
-/
theorem isHomogeneous_morseDiff {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    LinearMap.IsHomogeneous (morseDiff ord hA r)
      (morseTermObj I A (r + 1)).grading.piece (morseTermObj I A r).grading.piece 0 :=
  (morseDiffHom ord hA r).isHomogeneous

end MorseDifferential

end MvPolynomial
