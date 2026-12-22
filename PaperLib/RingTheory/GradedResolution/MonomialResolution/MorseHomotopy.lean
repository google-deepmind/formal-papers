module

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Morse

/-!
# Discrete Morse Homotopy Equivalence with the Taylor Complex

For a polynomial ring `MvPolynomial V k` (`[Finite V]`, `[CommRing k] [Nontrivial k]`), a
monomial ideal `I : Ideal (MvPolynomial V k)`, a linear order
`ord : LinearOrder (minimalMonomialGenFinset I)` on `𝒢(I)`, and a homogeneous acyclic Taylor
matching `A : Set (TaylorCell I × TaylorCell I)`, this module proves the Batzies–Welker
chain-homotopy equivalence between the discrete Morse complex `(morseTermObj I A, morseDiff)` and
the Taylor complex `(taylorTermObj I, taylorDiff)`:

1. **Maps**: degree-zero projection `MvPolynomial.morseProjHom`, matching homotopy
   `MvPolynomial.morseMatchHom`, flow endomorphism `MvPolynomial.morseFlowHom`, and stabilized
   inclusion `MvPolynomial.morseInclHom`.
2. **Homotopy retraction & chain-map laws**: flow invariance (`morseProjHom_comp_morseFlowHom`),
   naturality (`morseFlowHom_natural`), retraction (`morseInclHom_comp_morseProjHom`),
   homotopy inverse (`morseProjHom_comp_morseInclHom`), flow stabilization
   (`morseFlowHom_pow_succ_eq`), and chain-map compatibility (`morseProjHom_comp_morseDiffHom`,
   `morseDiffHom_comp_morseInclHom`).

## Main declarations

- `MvPolynomial.taylorDiffHom_comp_taylorDiffHom`
- `MvPolynomial.morseProjHom`, `MvPolynomial.morseProjHom_basisGen`,
  `MvPolynomial.morseProjHom_basisGen_of_isCriticalCell`,
  `MvPolynomial.morseProjHom_basisGen_of_mem_left`
- `MvPolynomial.morseMatchHom`, `MvPolynomial.morseMatchHom_basisGen_of_mem`,
  `MvPolynomial.morseMatchHom_basisGen_of_not_exists`
- `MvPolynomial.morseFlowHom`, `MvPolynomial.morseFlowHom_zero`, `MvPolynomial.morseFlowHom_succ`,
  `MvPolynomial.morseInclHom`, `MvPolynomial.morseInclHom_basisGen`
- `MvPolynomial.morseProjHom_comp_morseFlowHom`,
  `MvPolynomial.morseProjHom_comp_morseFlowHom_pow`,
  `MvPolynomial.morseFlowHom_natural`, `MvPolynomial.morseFlowHom_pow_natural`,
  `MvPolynomial.morseInclHom_comp_morseProjHom`, `MvPolynomial.morseProjHom_comp_morseInclHom`,
  `MvPolynomial.morseFlowHom_pow_succ_eq`, `MvPolynomial.morseGradCoeff_eq_sum_morseWalkSum_mul`,
  `MvPolynomial.morseProjHom_comp_morseDiffHom`, `MvPolynomial.morseDiffHom_comp_morseInclHom`

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open CategoryTheory
open scoped BigOperators _root_.DirectSum

universe u

section HomotopyEquivalence
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma taylorTermObj_sum_apply {I : Ideal (MvPolynomial V k)} {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → taylorTermObj I r) (τ : TaylorBasisIdx I r) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ :=
  map_sum (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
    (fun _ ↦ MvPolynomial V k) τ) f s

private lemma taylorTermObj_smul_apply {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (a : MvPolynomial V k) (y : taylorTermObj I r) (τ : TaylorBasisIdx I r) :
    (a • y) τ = a * y τ := DFinsupp.smul_apply a y τ

/-- Bundled square-zero identity `taylorDiffHom I ord (s + 1) ≫ taylorDiffHom I ord s = 0` in
`TauCeti.GradedModuleCat`. -/
theorem taylorDiffHom_comp_taylorDiffHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) (s : ℕ) :
    taylorDiffHom I ord (s + 1) ≫ taylorDiffHom I ord s = 0 :=
  TauCeti.GradedModuleCat.hom_ext <| by
    rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_zero,
      ← taylorDiff_def, ← taylorDiff_def, taylorDiff_comp_taylorDiff]

omit [Nontrivial k] [Finite V] in
private lemma hom_end_pow {M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    (f : M ⟶ M) (n : ℕ) : ((End.of f ^ n).asHom).hom = f.hom ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, TauCeti.GradedModuleCat.hom_comp, ih]; rfl

private lemma cellLcmQuot_smul_morseBasisGen_mem_piece {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {r : ℕ} {σ : TaylorCell I}
    {σ'' : MorseBasisIdx I A r} (hle : cellLcmExp σ''.val ≤ cellLcmExp σ) (c : ℤ) :
    ((c : MvPolynomial V k) * cellLcmQuot σ σ''.val) • morseBasisGen I A r σ'' ∈
      (morseTermObj I A r).grading.piece ((cellLcmExp σ).degree : ℤ) := by
  let _ := (morseTermObj I A r).gradedSMul
  have hq : cellLcmQuot σ σ''.val ∈ TauCeti.mvPolynomialGrade V k
      (((cellLcmExp σ - cellLcmExp σ''.val).degree : ℕ) : ℤ) :=
    cellLcmQuot_def σ σ''.val ▸
      TauCeti.monomial_mem_mvPolynomialGrade V k (cellLcmExp σ - cellLcmExp σ''.val) 1
  have hcoef : (c : MvPolynomial V k) * cellLcmQuot σ σ''.val ∈ TauCeti.mvPolynomialGrade V k
      (((cellLcmExp σ - cellLcmExp σ''.val).degree : ℕ) : ℤ) := by
    rw [← zsmul_eq_mul]; exact zsmul_mem hq c
  have hsmul := SetLike.GradedSMul.smul_mem (B := (morseTermObj I A r).grading.piece) hcoef
    (morseBasisGen_mem_piece I A r σ'')
  have hdeg : (((cellLcmExp σ - cellLcmExp σ''.val).degree : ℕ) : ℤ) + morseCellDeg I A r σ'' =
      ((cellLcmExp σ).degree : ℤ) := by
    rw [morseCellDeg_def, ← Nat.cast_add, ← map_add Finsupp.degree, tsub_add_cancel_of_le hle]
  rwa [vadd_eq_add, hdeg] at hsmul

/-- Homogeneity of the discrete Morse projection image of `taylorBasisGen I r u`. -/
theorem morseProjHom_basisGen_mem_piece {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (u : TaylorBasisIdx I r) :
    (∑ σ'' : MorseBasisIdx I A r,
      ((morseWalkSum ord hA.2.1 u.val σ''.val : MvPolynomial V k) * cellLcmQuot u.val σ''.val) •
        morseBasisGen I A r σ'') ∈
      (morseTermObj I A r).grading.piece (taylorCellDeg I r u) := by
  refine Submodule.sum_mem _ fun σ'' _ ↦ ?_
  by_cases hw : morseWalkSum ord hA.2.1 u.val σ''.val = 0
  · rw [hw, Int.cast_zero, zero_mul, zero_smul]; exact Submodule.zero_mem _
  · rw [taylorCellDeg_def]
    exact cellLcmQuot_smul_morseBasisGen_mem_piece
      (cellLcmExp_le_of_morseWalkSum_ne_zero ord hA.isHomogeneousTaylorMatching hA.2.1 hw) _

/-- Degree-zero projection morphism `f_r : taylorTermObj I r ⟶ morseTermObj I A r` sending
`e_u` to `∑ σ'', morseWalkSum ord hAc u.1 σ''.1 * (lcm(u) / lcm(σ'')) • e^A_{σ''}`. -/
noncomputable def morseProjHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    taylorTermObj I r ⟶ morseTermObj I A r :=
  TauCeti.GradedModuleCat.freeLift
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) (M := morseTermObj I A r)
    fun u ↦ ⟨∑ σ'' : MorseBasisIdx I A r,
      ((morseWalkSum ord hA.2.1 u.val σ''.val : MvPolynomial V k) * cellLcmQuot u.val σ''.val) •
        morseBasisGen I A r σ'', morseProjHom_basisGen_mem_piece ord hA r u⟩

/-- Definitional unfolding of `MvPolynomial.morseProjHom`. -/
lemma morseProjHom_def {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseProjHom ord hA r = TauCeti.GradedModuleCat.freeLift
      (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) (M := morseTermObj I A r)
      fun u ↦ ⟨∑ σ'' : MorseBasisIdx I A r,
        ((morseWalkSum ord hA.2.1 u.val σ''.val : MvPolynomial V k) * cellLcmQuot u.val σ''.val) •
          morseBasisGen I A r σ'', morseProjHom_basisGen_mem_piece ord hA r u⟩ := by rfl

/-- Evaluation of `(morseProjHom ord hA r).hom` on a Taylor basis generator `taylorBasisGen`. -/
@[simp, grind =] theorem morseProjHom_basisGen {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (u : TaylorBasisIdx I r) :
    (morseProjHom ord hA r).hom (taylorBasisGen I r u) =
      ∑ σ'' : MorseBasisIdx I A r,
        ((morseWalkSum ord hA.2.1 u.val σ''.val : MvPolynomial V k) * cellLcmQuot u.val σ''.val) •
          morseBasisGen I A r σ'' := by
  rw [morseProjHom_def, taylorBasisGen_def]
  exact TauCeti.GradedModuleCat.freeLift_generator (𝒜 := TauCeti.mvPolynomialGrade V k) _ u

/-- `morseProjHom` sends a critical Taylor basis generator `e_σ` to `e^A_σ`. -/
theorem morseProjHom_basisGen_of_isCriticalCell {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (σ : MorseBasisIdx I A r) :
    (morseProjHom ord hA r).hom (taylorBasisGen I r ⟨σ.val, σ.property.1⟩) =
      morseBasisGen I A r σ := by
  rw [morseProjHom_basisGen, Finset.sum_eq_single σ]
  · rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 σ.property.2 σ.property.2 rfl,
      ite_eq_left rfl, Int.cast_one, one_mul, cellLcmQuot_self, one_smul]
  · intro σ'' _ hne
    have hne1 : σ.val ≠ σ''.val := fun h ↦ hne (Subtype.ext h.symm)
    rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 σ.property.2 σ''.property.2
        (by rw [σ.property.1, σ''.property.1]),
      ite_eq_right hne1, Int.cast_zero, zero_mul, zero_smul]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ σ))

/-- `morseProjHom` annihilates every down-matched Taylor basis generator. -/
theorem morseProjHom_basisGen_of_mem_left {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (u : TaylorBasisIdx I r)
    (hmatch : ∃ η, (u.val, η) ∈ A) :
    (morseProjHom ord hA r).hom (taylorBasisGen I r u) = 0 := by
  rw [morseProjHom_basisGen]
  refine Finset.sum_eq_zero fun σ'' _ ↦ ?_
  rw [morseWalkSum_of_mem_left ord hA.1 hA.2.1 σ''.property.2
      (by rw [u.property, σ''.property.1]) hmatch,
    Int.cast_zero, zero_mul, zero_smul]

/-- Homogeneity of the discrete matching homotopy image of `taylorBasisGen I r u`. -/
theorem morseMatchHom_basisGen_mem_piece {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (u : TaylorBasisIdx I r) :
    (let _ := Classical.propDecidable (∃ τ, (τ, u.val) ∈ A)
      if h : ∃ τ, (τ, u.val) ∈ A then (-(cellIncidence ord h.choose u.val : ℤ)) •
        taylorBasisGen I (r + 1) ⟨h.choose, (u.property ▸ (hA.1.adj_of_mem h.choose_spec).2).symm⟩
      else 0) ∈ (taylorTermObj I (r + 1)).grading.piece (taylorCellDeg I r u) := by
  let _ := Classical.propDecidable (∃ τ, (τ, u.val) ∈ A)
  dsimp only; split_ifs with h
  · have hτ := h.choose_spec
    have hc : h.choose.card = r + 1 := (u.property ▸ (hA.1.adj_of_mem hτ).2).symm
    have hlcm : taylorCellDeg I (r + 1) ⟨h.choose, hc⟩ = taylorCellDeg I r u := by
      rw [taylorCellDeg_def, taylorCellDeg_def,
        cellLcm_eq_cellLcm_iff.mp (hA.2.2 (h.choose, u.val) hτ)]
    exact zsmul_mem (hlcm ▸ taylorBasisGen_mem_piece I (r + 1) ⟨h.choose, hc⟩) _
  · exact Submodule.zero_mem _

/-- Degree-zero discrete matching homotopy `V_r : taylorTermObj I r ⟶ taylorTermObj I (r + 1)`
sending `e_u` to `-[τ : u] • e_τ` when `(τ, u.1) ∈ A` and `0` otherwise. -/
noncomputable def morseMatchHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    taylorTermObj I r ⟶ taylorTermObj I (r + 1) :=
  TauCeti.GradedModuleCat.freeLift
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) (M := taylorTermObj I (r + 1))
    fun u ↦ ⟨let _ := Classical.propDecidable (∃ τ, (τ, u.val) ∈ A)
      if h : ∃ τ, (τ, u.val) ∈ A then (-(cellIncidence ord h.choose u.val : ℤ)) •
        taylorBasisGen I (r + 1) ⟨h.choose, (u.property ▸ (hA.1.adj_of_mem h.choose_spec).2).symm⟩
      else 0, morseMatchHom_basisGen_mem_piece ord hA r u⟩

/-- Definitional unfolding of `MvPolynomial.morseMatchHom`. -/
lemma morseMatchHom_def {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseMatchHom ord hA r = TauCeti.GradedModuleCat.freeLift
      (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) (M := taylorTermObj I (r + 1))
      fun u ↦ ⟨let _ := Classical.propDecidable (∃ τ, (τ, u.val) ∈ A)
        if h : ∃ τ, (τ, u.val) ∈ A then (-(cellIncidence ord h.choose u.val : ℤ)) •
          taylorBasisGen I (r + 1) ⟨h.choose, (u.property ▸ (hA.1.adj_of_mem h.choose_spec).2).symm⟩
        else 0, morseMatchHom_basisGen_mem_piece ord hA r u⟩ := by rfl

/-- Evaluation of `(morseMatchHom ord hA r).hom` on an up-matched basis cell `u` with
`(τ, u.1) ∈ A`. -/
theorem morseMatchHom_basisGen_of_mem {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} {u : TaylorBasisIdx I r}
    {τ : TaylorCell I} (hτ : (τ, u.val) ∈ A) (hc : τ.card = r + 1) :
    (morseMatchHom ord hA r).hom (taylorBasisGen I r u) =
      (-(cellIncidence ord τ u.val : ℤ)) • taylorBasisGen I (r + 1) ⟨τ, hc⟩ := by
  let _ := Classical.propDecidable (∃ τ', (τ', u.val) ∈ A)
  rw [morseMatchHom_def, taylorBasisGen_def, TauCeti.GradedModuleCat.freeLift_generator]
  dsimp only; split_ifs with h'
  · have heq : h'.choose = τ := hA.1.fst_eq_of_mem h'.choose_spec hτ
    congr 2; exacts [congrArg (fun x ↦ cellIncidence ord x u.val) heq, Subtype.ext heq]
  · exact False.elim (h' ⟨τ, hτ⟩)

/-- Evaluation of `(morseMatchHom ord hA r).hom` on a basis cell `u` that is not up-matched. -/
theorem morseMatchHom_basisGen_of_not_exists {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} {u : TaylorBasisIdx I r}
    (hnot : ¬ ∃ τ, (τ, u.val) ∈ A) :
    (morseMatchHom ord hA r).hom (taylorBasisGen I r u) = 0 := by
  let _ := Classical.propDecidable (∃ τ, (τ, u.val) ∈ A)
  rw [morseMatchHom_def, taylorBasisGen_def, TauCeti.GradedModuleCat.freeLift_generator]
  dsimp only; exact dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)

/-- Discrete Morse flow endomorphism `Φ_r = id + ∂_{r+1} ∘ V_r + V_{r-1} ∘ ∂_r` on
`taylorTermObj I r` (omitting `V_{-1} ∘ ∂_0` at `r = 0`). -/
noncomputable def morseFlowHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) :
    (r : ℕ) → (taylorTermObj I r ⟶ taylorTermObj I r)
  | 0 => 𝟙 _ + morseMatchHom ord hA 0 ≫ taylorDiffHom I ord 0
  | r + 1 => 𝟙 _ + morseMatchHom ord hA (r + 1) ≫ taylorDiffHom I ord (r + 1) +
      taylorDiffHom I ord r ≫ morseMatchHom ord hA r

/-- Definitional formula for `morseFlowHom` in homological degree `0`. -/
lemma morseFlowHom_zero {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) :
    morseFlowHom ord hA 0 = 𝟙 _ + morseMatchHom ord hA 0 ≫ taylorDiffHom I ord 0 := by rfl

/-- Definitional formula for `morseFlowHom` in positive homological degree `r + 1`. -/
lemma morseFlowHom_succ {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseFlowHom ord hA (r + 1) =
      𝟙 _ + morseMatchHom ord hA (r + 1) ≫ taylorDiffHom I ord (r + 1) +
        taylorDiffHom I ord r ≫ morseMatchHom ord hA r := by rfl

private lemma morseMatchHom_comp_morseProjHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseMatchHom ord hA r ≫ morseProjHom ord hA (r + 1) = 0 := by
  refine TauCeti.GradedModuleCat.hom_ext (taylorTermObj_hom_ext fun v ↦ ?_)
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases hup : ∃ τ, (τ, v.val) ∈ A
  · obtain ⟨τ, hτ⟩ := hup
    have hc : τ.card = r + 1 := by
        have h := (hA.1.adj_of_mem hτ).2; rw [v.property] at h; exact h.symm
    rw [morseMatchHom_basisGen_of_mem ord hA hτ hc, map_zsmul,
      morseProjHom_basisGen_of_mem_left ord hA (r + 1) ⟨τ, hc⟩ ⟨v.val, hτ⟩, smul_zero]
  · rw [morseMatchHom_basisGen_of_not_exists ord hA hup, map_zero]

omit [Nontrivial k] in
/-- Summing a function supported on `r`-element Taylor cells over `TaylorBasisIdx I r` equals the
full sum over `TaylorCell I`. -/
theorem sum_taylorBasisIdx_eq_sum_univ {I : Ideal (MvPolynomial V k)}
    (r : ℕ) (g : TaylorCell I → ℤ) (hg : ∀ η : TaylorCell I, η.card ≠ r → g η = 0) :
    (∑ η : TaylorBasisIdx I r, g η.val) = ∑ η : TaylorCell I, g η := by
  classical
  let emb : TaylorBasisIdx I r ↪ TaylorCell I := ⟨Subtype.val, Subtype.val_injective⟩
  rw [show (∑ η : TaylorBasisIdx I r, g η.val) = ∑ η ∈ Finset.univ.map emb, g η from
    (Finset.sum_map Finset.univ emb g).symm]
  refine Finset.sum_subset (Finset.subset_univ _) fun η _ hnot ↦ ?_
  by_cases hc : η.card = r
  · exact False.elim (hnot (Finset.mem_map.mpr ⟨⟨η, hc⟩, Finset.mem_univ _, rfl⟩))
  · exact hg η hc

private lemma cellIncidence_eq_zero_or_lcm {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) (a b : TaylorCell I) :
    cellIncidence ord a b = 0 ∨ cellLcmExp b ≤ cellLcmExp a :=
  if h : b ⊆ a then Or.inr (cellLcmExp_mono h)
  else Or.inl (cellIncidence_of_not_adj ord fun hadj ↦ h hadj.1)

private lemma morseWalkSum_eq_zero_or_lcm {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hHom : IsHomogeneousTaylorMatching I A) (hAc : (morseDigraph I A).IsAcyclic)
    (a b : TaylorCell I) : morseWalkSum ord hAc a b = 0 ∨ cellLcmExp b ≤ cellLcmExp a :=
  if h : morseWalkSum ord hAc a b = 0 then Or.inl h
  else Or.inr (cellLcmExp_le_of_morseWalkSum_ne_zero ord hHom hAc h)

private lemma morseMatchHom_comp_taylorDiffHom_comp_morseProjHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseMatchHom ord hA r ≫ taylorDiffHom I ord r ≫ morseProjHom ord hA r = 0 := by
  classical
  have hAc := hA.2.1; have hHom := hA.isHomogeneousTaylorMatching
  refine TauCeti.GradedModuleCat.hom_ext (taylorTermObj_hom_ext fun u ↦ ?_)
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_comp,
    TauCeti.GradedModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.zero_apply]
  by_cases hup : ∃ τ, (τ, u.val) ∈ A
  · obtain ⟨τ, hτ⟩ := hup
    have hc : τ.card = r + 1 := (u.property ▸ (hA.1.adj_of_mem hτ).2).symm
    rw [morseMatchHom_basisGen_of_mem ord hA hτ hc, map_zsmul, map_zsmul, ← taylorDiff_def,
      taylorDiff_basisGen, map_sum]
    rw [Finset.sum_congr rfl fun η _ ↦ by rw [map_smul, morseProjHom_basisGen, Finset.smul_sum]]
    dsimp only
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_eq_zero fun σ'' _ ↦ ?_
    rw [Finset.smul_sum]
    have hlcm_eq : cellLcmExp τ = cellLcmExp u.val :=
        cellLcm_eq_cellLcm_iff.mp (hA.2.2 (τ, u.val) hτ)
    have hterm : ∀ η : TaylorBasisIdx I r,
        (-(cellIncidence ord τ u.val)) •
          (((cellIncidence ord τ η.val : MvPolynomial V k) * cellLcmQuot τ η.val) •
            (((morseWalkSum ord hAc η.val σ''.val : MvPolynomial V k) * cellLcmQuot η.val σ''.val) •
              morseBasisGen I A r σ'')) =
          ((-cellIncidence ord τ u.val * cellIncidence ord τ η.val *
              morseWalkSum ord hAc η.val σ''.val : ℤ) : MvPolynomial V k) •
            (cellLcmQuot u.val σ''.val • morseBasisGen I A r σ'') := fun η ↦ by
      have hm := mul_cellLcmQuot_mul_cellLcmQuot (I := I)
        (cellIncidence_eq_zero_or_lcm ord τ η.val)
        (morseWalkSum_eq_zero_or_lcm ord hHom hAc η.val σ''.val)
      rw [smul_smul, hm, cellLcmQuot_def, hlcm_eq, ← cellLcmQuot_def,
        ← Int.cast_smul_eq_zsmul (MvPolynomial V k), smul_smul, ← mul_assoc, ← Int.cast_mul,
        ← mul_assoc (-cellIncidence ord τ u.val)]
      exact (smul_smul _ _ _).symm
    simp_rw [hterm, ← Finset.sum_smul, ← Int.cast_sum]
    suffices hsum_zero : (∑ η : TaylorBasisIdx I r, (-cellIncidence ord τ u.val) *
        cellIncidence ord τ η.val * morseWalkSum ord hAc η.val σ''.val) = 0 by
      rw [hsum_zero, Int.cast_zero, zero_smul]
    rw [sum_taylorBasisIdx_eq_sum_univ r (fun η ↦
        (-cellIncidence ord τ u.val) * cellIncidence ord τ η * morseWalkSum ord hAc η σ''.val)
      fun η hη ↦ by
        rw [cellIncidence_of_not_adj ord (σ := τ) (σ' := η) fun h ↦ hη (by have := h.2; omega),
          mul_zero, zero_mul]]
    rw [show (∑ η : TaylorCell I,
          (-cellIncidence ord τ u.val) * cellIncidence ord τ η * morseWalkSum ord hAc η σ''.val) =
        ∑ η ∈ τ.powersetCard u.val.card,
          (-cellIncidence ord τ u.val) * cellIncidence ord τ η * morseWalkSum ord hAc η σ''.val from
      (Finset.sum_subset (Finset.subset_univ _) fun η _ hnot ↦ by
        rw [Finset.mem_powersetCard] at hnot
        rw [cellIncidence_of_not_adj ord (σ := τ) (σ' := η) fun ⟨hs, hc'⟩ ↦ hnot ⟨hs, by omega⟩,
          mul_zero, zero_mul]).symm]
    have hhadj := hA.1.adj_of_mem hτ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powersetCard.mpr ⟨hhadj.1, rfl⟩), neg_mul,
      cellIncidence_mul_self ord hhadj.1 hhadj.2, neg_one_mul,
      ← morseWalkSum_zigzag ord hA.1 hAc hτ σ''.property.2
          (by rw [u.property, σ''.property.1]), neg_add_cancel]
  · rw [morseMatchHom_basisGen_of_not_exists ord hA hup, map_zero, map_zero]

/-- **Projection invariance under the Morse flow**: `f_r ∘ Φ_r = f_r`. -/
theorem morseProjHom_comp_morseFlowHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseFlowHom ord hA r ≫ morseProjHom ord hA r = morseProjHom ord hA r := by
  cases r with
  | zero =>
    rw [morseFlowHom_zero, Preadditive.add_comp, Category.id_comp, Category.assoc,
      morseMatchHom_comp_taylorDiffHom_comp_morseProjHom, add_zero]
  | succ r =>
    rw [morseFlowHom_succ, Preadditive.add_comp, Preadditive.add_comp, Category.id_comp,
      Category.assoc, morseMatchHom_comp_taylorDiffHom_comp_morseProjHom, add_zero,
      Category.assoc, morseMatchHom_comp_morseProjHom, Limits.comp_zero, add_zero]

/-- Iterated projection invariance under the Morse flow: `f_r ∘ Φ_r^n = f_r`. -/
theorem morseProjHom_comp_morseFlowHom_pow {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r n : ℕ) :
    (End.of (morseFlowHom ord hA r) ^ n).asHom ≫ morseProjHom ord hA r =
      morseProjHom ord hA r := by
  induction n with
  | zero => rw [pow_zero]; exact Category.id_comp _
  | succ n ih => rw [pow_succ, End.mul_asHom, Category.assoc, ih, morseProjHom_comp_morseFlowHom]

/-- **Naturality of the Morse flow**: `∂_{r+1} ∘ Φ_{r+1} = Φ_r ∘ ∂_{r+1}`. -/
theorem morseFlowHom_natural {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    taylorDiffHom I ord r ≫ morseFlowHom ord hA r =
      morseFlowHom ord hA (r + 1) ≫ taylorDiffHom I ord r := by
  have hdd := taylorDiffHom_comp_taylorDiffHom ord
  cases r with
  | zero =>
    simp only [morseFlowHom_zero, morseFlowHom_succ, Preadditive.comp_add, Preadditive.add_comp,
      Category.comp_id, Category.id_comp, Category.assoc, hdd 0, Limits.comp_zero, add_zero]
  | succ r =>
    simp only [morseFlowHom_succ, Preadditive.comp_add, Preadditive.add_comp, Category.comp_id,
      Category.id_comp, Category.assoc]
    rw [hdd (r + 1), Limits.comp_zero, add_zero,
      ← Category.assoc (taylorDiffHom I ord (r + 1)) (taylorDiffHom I ord r),
      hdd r, Limits.zero_comp, add_zero]

/-- Iterated naturality of the Morse flow: `∂_{r+1} ∘ Φ_{r+1}^n = Φ_r^n ∘ ∂_{r+1}`. -/
theorem morseFlowHom_pow_natural {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r n : ℕ) :
    taylorDiffHom I ord r ≫ (End.of (morseFlowHom ord hA r) ^ n).asHom =
      (End.of (morseFlowHom ord hA (r + 1)) ^ n).asHom ≫ taylorDiffHom I ord r := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', End.mul_asHom, End.mul_asHom, ← Category.assoc, ih,
      Category.assoc, morseFlowHom_natural, ← Category.assoc]

private lemma morseMatchHom_apply_mem_downMatched {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (x : taylorTermObj I r)
    {y : TaylorBasisIdx I (r + 1)} (hy : (morseMatchHom ord hA r).hom x y ≠ 0) :
    ∃ η, (y.val, η) ∈ A := by
  classical
  rw [← sum_smul_taylorBasisGen x, map_sum, taylorTermObj_sum_apply] at hy
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [map_smul, taylorTermObj_smul_apply] at hv
  by_cases hup : ∃ τ, (τ, v.val) ∈ A
  · obtain ⟨τ, hτ⟩ := hup
    have hc : τ.card = r + 1 := (v.property ▸ (hA.1.adj_of_mem hτ).2).symm
    rw [morseMatchHom_basisGen_of_mem ord hA hτ hc, DFinsupp.smul_apply, taylorBasisGen_apply]
      at hv
    split_ifs at hv with hvy
    · exact ⟨v.val, hvy ▸ hτ⟩
    · simp at hv
  · rw [morseMatchHom_basisGen_of_not_exists ord hA hup] at hv; simp at hv

private lemma morseFlowHom_basisGen_critical_sub {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} (u : TaylorBasisIdx I r)
    (hcrit : IsCriticalCell A u.val) {y : TaylorBasisIdx I r}
    (hy : ((morseFlowHom ord hA r).hom (taylorBasisGen I r u) - taylorBasisGen I r u) y ≠ 0) :
    ∃ η, (y.val, η) ∈ A := by
  have hnot_up : ¬ ∃ τ, (τ, u.val) ∈ A := fun ⟨τ, hτ⟩ ↦ (hcrit (τ, u.val) hτ).2 rfl
  cases r with
  | zero =>
    simp only [morseFlowHom_zero, TauCeti.GradedModuleCat.hom_add, TauCeti.GradedModuleCat.hom_id,
      TauCeti.GradedModuleCat.hom_comp, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, morseMatchHom_basisGen_of_not_exists ord hA hnot_up, map_zero,
      add_zero, sub_self, DFinsupp.zero_apply, ne_eq, not_true_eq_false] at hy
  | succ r =>
    simp only [morseFlowHom_succ, TauCeti.GradedModuleCat.hom_add, TauCeti.GradedModuleCat.hom_id,
      TauCeti.GradedModuleCat.hom_comp, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, morseMatchHom_basisGen_of_not_exists ord hA hnot_up, map_zero,
      add_zero, add_sub_cancel_left] at hy
    exact morseMatchHom_apply_mem_downMatched ord hA r _ hy

private lemma basisGen_add_incidence_smul_eq_zero {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {r : ℕ} (u : TaylorBasisIdx I r)
    {a b : TaylorCell I} (hs : b ⊆ a) (hc : b.card + 1 = a.card) (hq : cellLcmQuot a b = 1) :
    taylorBasisGen I r u + ((cellIncidence ord a b : MvPolynomial V k) * cellLcmQuot a b) •
      (-(cellIncidence ord a b) • taylorBasisGen I r u) = 0 := by
  rw [hq, mul_one, ← Int.cast_smul_eq_zsmul (MvPolynomial V k), Int.cast_neg, smul_smul, mul_neg,
    ← Int.cast_mul, cellIncidence_mul_self ord hs hc, Int.cast_one, neg_smul, one_smul,
    add_neg_cancel]

private lemma morseFlowHom_basisGen_downMatched_walk {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} {u y : TaylorBasisIdx I r}
    (hdown : ∃ η, (u.val, η) ∈ A) (hy : (morseFlowHom ord hA r).hom (taylorBasisGen I r u) y ≠ 0) :
    (∃ η', (y.val, η') ∈ A) ∧
      ∃ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u.val y.val, P.length = 2 := by
  classical
  obtain ⟨η, hη⟩ := hdown
  have hnot_up : ¬ ∃ τ, (τ, u.val) ∈ A := fun ⟨τ, hτ⟩ ↦ hA.1.not_mem_of_mem_right hτ η hη
  cases r with
  | zero => have hc := (hA.1.adj_of_mem hη).2; have h0 := u.property; omega
  | succ r =>
    simp only [morseFlowHom_succ, TauCeti.GradedModuleCat.hom_add, TauCeti.GradedModuleCat.hom_id,
      TauCeti.GradedModuleCat.hom_comp, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, morseMatchHom_basisGen_of_not_exists ord hA hnot_up, map_zero,
      add_zero, ← taylorDiff_def] at hy
    have hη_card : η.card = r := by have hc := (hA.1.adj_of_mem hη).2; have := u.property; omega
    let η' : TaylorBasisIdx I r := ⟨η, hη_card⟩
    rw [taylorDiff_basisGen, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ η'),
      map_smul, morseMatchHom_basisGen_of_mem ord hA hη u.property] at hy
    have hhadj := hA.1.adj_of_mem hη
    rw [← add_assoc, basisGen_add_incidence_smul_eq_zero ord u hhadj.1 hhadj.2
      (cellLcmQuot_eq_one_of_mem hA.isHomogeneousTaylorMatching hη), zero_add,
      taylorTermObj_sum_apply] at hy
    obtain ⟨v, hv_mem, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [map_smul, taylorTermObj_smul_apply] at hv
    have hadj_uv : (taylorDigraph I).Adj u.val v.val := by_contra fun hnot ↦ by
      rw [cellIncidence_of_not_adj ord hnot, Int.cast_zero, zero_mul, zero_mul] at hv
      exact hv rfl
    have hadj1 : (morseDigraph I A).Adj u.val v.val := (morseDigraph_adj I A u.val v.val).mpr
      (Or.inl ⟨hadj_uv, fun hmem ↦
        (Finset.mem_erase.mp hv_mem).1 (Subtype.ext (hA.1.snd_eq_of_mem hmem hη))⟩)
    have hv_match : (morseMatchHom ord hA r).hom (taylorBasisGen I r v) y ≠ 0 :=
      fun h0 ↦ hv (by rw [h0, mul_zero])
    obtain ⟨τ, hτ⟩ : ∃ τ, (τ, v.val) ∈ A := by_contra fun hnot ↦ hv_match (by
      rw [morseMatchHom_basisGen_of_not_exists ord hA hnot, DFinsupp.zero_apply])
    rw [morseMatchHom_basisGen_of_mem ord hA hτ (v.property ▸ (hA.1.adj_of_mem hτ).2).symm,
      DFinsupp.smul_apply, taylorBasisGen_apply] at hv_match
    split_ifs at hv_match with hτy
    · subst hτy
      exact ⟨⟨v.val, hτ⟩, ((TauCeti.ArrowWalk.nil u.val).cons ⟨hadj1⟩).cons
        ⟨(morseDigraph_adj I A v.val τ).mpr (Or.inr hτ)⟩, rfl⟩
    · rw [smul_zero] at hv_match; exact False.elim (hv_match rfl)

private lemma morseFlowHom_basisGen_upMatched_walk {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} {u y : TaylorBasisIdx I r}
    (hy_up : ∃ τ, (τ, y.val) ∈ A) (hy : (morseFlowHom ord hA r).hom (taylorBasisGen I r u) y ≠ 0) :
    (∃ τ', (τ', u.val) ∈ A) ∧
      ∃ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u.val y.val, P.length = 2 := by
  classical
  obtain ⟨τy, hτy⟩ := hy_up
  have hy_not_down : ¬ ∃ η, (y.val, η) ∈ A := fun ⟨η, hη⟩ ↦ hA.1.not_mem_of_mem_right hτy η hη
  have hup_u : ∃ τ, (τ, u.val) ∈ A := by
    by_cases hcrit : IsCriticalCell A u.val
    · exfalso
      have hne_uy : u ≠ y := fun heq ↦ (hcrit (τy, y.val) hτy).2 (by rw [← heq])
      have hdiff_zero :
          ((morseFlowHom ord hA r).hom (taylorBasisGen I r u) - taylorBasisGen I r u) y = 0 :=
        by_contra fun hne ↦ hy_not_down (morseFlowHom_basisGen_critical_sub ord hA u hcrit hne)
      rw [DFinsupp.sub_apply, sub_eq_zero, taylorBasisGen_apply,
        ite_eq_right hne_uy] at hdiff_zero
      exact hy hdiff_zero
    · by_cases hdown : ∃ η, (u.val, η) ∈ A
      · exact False.elim (hy_not_down (morseFlowHom_basisGen_downMatched_walk ord hA hdown hy).1)
      · exact by_contra fun hnot ↦ hcrit fun e he ↦
          ⟨fun h ↦ hdown ⟨e.2, h ▸ he⟩, fun h ↦ hnot ⟨e.1, h ▸ he⟩⟩
  obtain ⟨τ, hτ⟩ := hup_u
  have hτ_card : τ.card = r + 1 := (u.property ▸ (hA.1.adj_of_mem hτ).2).symm
  have hmain : (taylorBasisGen I r u +
      taylorDiff I ord r ((morseMatchHom ord hA r).hom (taylorBasisGen I r u))) y ≠ 0 := by
    cases r with
    | zero =>
      simpa only [morseFlowHom_zero, TauCeti.GradedModuleCat.hom_add,
        TauCeti.GradedModuleCat.hom_id, TauCeti.GradedModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.id_apply, LinearMap.comp_apply, ← taylorDiff_def] using hy
    | succ r' =>
      have ht : ((morseMatchHom ord hA r').hom
          (taylorDiff I ord r' (taylorBasisGen I (r' + 1) u))) y = 0 :=
        by_contra fun hne ↦ hy_not_down (morseMatchHom_apply_mem_downMatched ord hA r' _ hne)
      simp only [morseFlowHom_succ, TauCeti.GradedModuleCat.hom_add,
        TauCeti.GradedModuleCat.hom_id, TauCeti.GradedModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.id_apply, LinearMap.comp_apply, ← taylorDiff_def] at hy
      rwa [DFinsupp.add_apply, ht, add_zero] at hy
  rw [morseMatchHom_basisGen_of_mem ord hA hτ hτ_card, map_zsmul, taylorDiff_basisGen,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), smul_add] at hmain
  dsimp only at hmain
  rw [smul_comm (-cellIncidence ord τ u.val)
    ((cellIncidence ord τ u.val : MvPolynomial V k) * cellLcmQuot τ u.val)] at hmain
  have hhadj := hA.1.adj_of_mem hτ
  rw [← add_assoc, basisGen_add_incidence_smul_eq_zero ord u hhadj.1 hhadj.2
    (cellLcmQuot_eq_one_of_mem hA.isHomogeneousTaylorMatching hτ), zero_add, Finset.smul_sum,
    taylorTermObj_sum_apply] at hmain
  obtain ⟨w, hw_mem, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmain
  rw [← Int.cast_smul_eq_zsmul (MvPolynomial V k), smul_smul, taylorTermObj_smul_apply,
    taylorBasisGen_apply] at hw
  split_ifs at hw with hwy
  · subst hwy
    have hadj_τw : (taylorDigraph I).Adj τ w.val := by_contra fun hnot ↦ by
      rw [cellIncidence_of_not_adj ord hnot, Int.cast_zero, zero_mul, mul_zero, zero_mul] at hw
      exact hw rfl
    have hnot_A : (τ, w.val) ∉ A := fun hmem ↦
      (Finset.mem_erase.mp hw_mem).1 (Subtype.ext (hA.1.snd_eq_of_mem hmem hτ))
    exact ⟨⟨τ, hτ⟩, ((TauCeti.ArrowWalk.nil u.val).cons
      ⟨(morseDigraph_adj I A u.val τ).mpr (Or.inr hτ)⟩).cons
      ⟨(morseDigraph_adj I A τ w.val).mpr (Or.inl ⟨hadj_τw, hnot_A⟩)⟩, rfl⟩
  · exact False.elim (hw (mul_zero _))

private lemma morseFlowHom_pow_downMatched_walk {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} (k : ℕ) {u y : TaylorBasisIdx I r}
    (hdown : ∃ η, (u.val, η) ∈ A)
    (hy : ((morseFlowHom ord hA r).hom ^ k) (taylorBasisGen I r u) y ≠ 0) :
    (∃ η', (y.val, η') ∈ A) ∧
      ∃ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u.val y.val, P.length = 2 * k := by
  classical
  induction k generalizing u with
  | zero =>
    rw [pow_zero, one_apply_eq_self, taylorBasisGen_apply] at hy
    split_ifs at hy with huy
    · subst huy; exact ⟨hdown, TauCeti.ArrowWalk.nil u.val, rfl⟩
    · exact False.elim (hy rfl)
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp,
      ← sum_smul_taylorBasisGen ((morseFlowHom ord hA r).hom (taylorBasisGen I r u)), map_sum,
      taylorTermObj_sum_apply] at hy
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [map_smul, taylorTermObj_smul_apply] at hw
    obtain ⟨hw_down, P1, hP1⟩ := morseFlowHom_basisGen_downMatched_walk ord hA hdown
      (fun h0 ↦ hw (by rw [h0, zero_mul]))
    obtain ⟨hy_down, P2, hP2⟩ := ih hw_down (fun h0 ↦ hw (by rw [h0, mul_zero]))
    refine ⟨hy_down, @Quiver.Path.comp _ ⟨(morseDigraph I A).AdjHom⟩ _ _ _ P1 P2, ?_⟩
    have hlen := @Quiver.Path.length_comp _ ⟨(morseDigraph I A).AdjHom⟩ _ _ P1 _ P2
    simp only [TauCeti.ArrowWalk.length] at hlen hP1 hP2 ⊢; omega

private lemma morseFlowHom_pow_upMatched_walk {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} (k : ℕ) {u y : TaylorBasisIdx I r}
    (hy_up : ∃ τ, (τ, y.val) ∈ A)
    (hy : ((morseFlowHom ord hA r).hom ^ k) (taylorBasisGen I r u) y ≠ 0) :
    ∃ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u.val y.val, P.length = 2 * k := by
  classical
  induction k generalizing y with
  | zero =>
    rw [pow_zero, one_apply_eq_self, taylorBasisGen_apply] at hy
    split_ifs at hy with huy
    · subst huy; exact ⟨TauCeti.ArrowWalk.nil u.val, rfl⟩
    · exact False.elim (hy rfl)
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      ← sum_smul_taylorBasisGen (((morseFlowHom ord hA r).hom ^ k) (taylorBasisGen I r u)),
      map_sum, taylorTermObj_sum_apply] at hy
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [map_smul, taylorTermObj_smul_apply] at hw
    obtain ⟨hw_up, P2, hP2⟩ := morseFlowHom_basisGen_upMatched_walk ord hA hy_up
      (fun h0 ↦ hw (by rw [h0, mul_zero]))
    obtain ⟨P1, hP1⟩ := ih hw_up (fun h0 ↦ hw (by rw [h0, zero_mul]))
    refine ⟨@Quiver.Path.comp _ ⟨(morseDigraph I A).AdjHom⟩ _ _ _ P1 P2, ?_⟩
    have hlen := @Quiver.Path.length_comp _ ⟨(morseDigraph I A).AdjHom⟩ _ _ P1 _ P2
    simp only [TauCeti.ArrowWalk.length] at hlen hP1 hP2 ⊢; omega

omit [Nontrivial k] in
private lemma arrowWalk_length_lt_card {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} (hAc : (morseDigraph I A).IsAcyclic)
    {a b : TaylorCell I} (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom a b) :
    P.length < Fintype.card (TaylorCell I) := by
  classical
  let _ : Quiver (TaylorCell I) := ⟨(morseDigraph I A).AdjHom⟩
  have hle : P.vertices.length ≤ Fintype.card (TaylorCell I) :=
    ((TauCeti.ArrowWalk.isPath_def P).mp (hAc.isPath_arrowWalk P)).length_le_card
  have hv : P.vertices.length = P.length + 1 := Quiver.Path.vertices_length P
  omega

private lemma morseFlowHom_pow_card_of_downMatched {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} {u : TaylorBasisIdx I r}
    (hdown : ∃ η, (u.val, η) ∈ A) :
    ((morseFlowHom ord hA r).hom ^ Fintype.card (TaylorCell I)) (taylorBasisGen I r u) = 0 := by
  refine taylorTermObj_ext fun y ↦ by_contra fun hne ↦ ?_
  obtain ⟨_, P, hP⟩ := morseFlowHom_pow_downMatched_walk ord hA _ hdown hne
  have hlt := arrowWalk_length_lt_card hA.2.1 P; omega

private lemma morseFlowHom_pow_card_apply_of_upMatched {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ} (x : taylorTermObj I r)
    {y : TaylorBasisIdx I r} (hy_up : ∃ τ, (τ, y.val) ∈ A) :
    (((morseFlowHom ord hA r).hom ^ Fintype.card (TaylorCell I)) x) y = 0 := by
  rw [← sum_smul_taylorBasisGen x, map_sum, taylorTermObj_sum_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [map_smul, taylorTermObj_smul_apply]; by_contra hne
  have hne2 : ((morseFlowHom ord hA r).hom ^ Fintype.card (TaylorCell I))
      (taylorBasisGen I r u) y ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
  obtain ⟨P, hP⟩ := morseFlowHom_pow_upMatched_walk ord hA _ hy_up hne2
  have hlt := arrowWalk_length_lt_card hA.2.1 P; omega

/-- Homogeneity of the stabilized Morse flow image of a critical Taylor basis generator. -/
theorem morseFlowHom_pow_card_mem_piece {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (σ : MorseBasisIdx I A r) :
    ((End.of (morseFlowHom ord hA r) ^ Fintype.card (TaylorCell I)).asHom).hom
        (taylorBasisGen I r ⟨σ.val, σ.property.1⟩) ∈
      (taylorTermObj I r).grading.piece (morseCellDeg I A r σ) := by
  have hdeg : taylorCellDeg I r ⟨σ.val, σ.property.1⟩ = morseCellDeg I A r σ := by
    rw [taylorCellDeg_def, morseCellDeg_def]
  exact TauCeti.GradedModuleCat.map_mem _
      (hdeg ▸ taylorBasisGen_mem_piece I r ⟨σ.val, σ.property.1⟩)

/-- Degree-zero inclusion morphism `g_r : morseTermObj I A r ⟶ taylorTermObj I r` sending
`e^A_σ` to `Φ_r^M(e_σ)` where `M = Fintype.card (TaylorCell I)`. -/
noncomputable def morseInclHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseTermObj I A r ⟶ taylorTermObj I r :=
  TauCeti.GradedModuleCat.freeLift
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := morseCellDeg I A r) (M := taylorTermObj I r)
    fun σ ↦ ⟨((End.of (morseFlowHom ord hA r) ^ Fintype.card (TaylorCell I)).asHom).hom
        (taylorBasisGen I r ⟨σ.val, σ.property.1⟩), morseFlowHom_pow_card_mem_piece ord hA r σ⟩

/-- Definitional unfolding of `MvPolynomial.morseInclHom`. -/
lemma morseInclHom_def {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseInclHom ord hA r = TauCeti.GradedModuleCat.freeLift
      (𝒜 := TauCeti.mvPolynomialGrade V k) (d := morseCellDeg I A r) (M := taylorTermObj I r)
      fun σ ↦ ⟨((End.of (morseFlowHom ord hA r) ^ Fintype.card (TaylorCell I)).asHom).hom
          (taylorBasisGen I r ⟨σ.val, σ.property.1⟩),
        morseFlowHom_pow_card_mem_piece ord hA r σ⟩ := by rfl

/-- Evaluation of `(morseInclHom ord hA r).hom` on a Morse basis generator `morseBasisGen`. -/
@[simp, grind =] theorem morseInclHom_basisGen {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (σ : MorseBasisIdx I A r) :
    (morseInclHom ord hA r).hom (morseBasisGen I A r σ) =
      ((morseFlowHom ord hA r).hom ^ Fintype.card (TaylorCell I))
        (taylorBasisGen I r ⟨σ.val, σ.property.1⟩) := by
  rw [morseInclHom_def, morseBasisGen_def, TauCeti.GradedModuleCat.freeLift_generator]
  dsimp only; rw [hom_end_pow]

/-- **One-sided inverse identity**: `f_r ∘ g_r = id` (`morseInclHom r ≫ morseProjHom r = 𝟙 _`).
-/
theorem morseInclHom_comp_morseProjHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseInclHom ord hA r ≫ morseProjHom ord hA r = 𝟙 (morseTermObj I A r) := by
  refine TauCeti.GradedModuleCat.hom_ext (morseTermObj_hom_ext fun σ ↦ ?_)
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply, morseInclHom_basisGen, ← hom_end_pow]
  have hcomp := congrArg (fun f : taylorTermObj I r ⟶ morseTermObj I A r ↦
      f.hom (taylorBasisGen I r ⟨σ.val, σ.property.1⟩))
    (morseProjHom_comp_morseFlowHom_pow ord hA r (Fintype.card (TaylorCell I)))
  rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
  exact hcomp.trans (morseProjHom_basisGen_of_isCriticalCell ord hA r σ)

/-- **Flow-projection homotopy inverse identity**:
`g_r ∘ f_r = Φ_r^{2M}`
(`morseProjHom r ≫ morseInclHom r = (End.of (morseFlowHom r) ^ (2 * M)).asHom`). -/
theorem morseProjHom_comp_morseInclHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseProjHom ord hA r ≫ morseInclHom ord hA r =
      (End.of (morseFlowHom ord hA r) ^ (2 * Fintype.card (TaylorCell I))).asHom := by
  classical
  refine TauCeti.GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let M := Fintype.card (TaylorCell I); let z := ((morseFlowHom ord hA r).hom ^ M) x
  have hL : (morseProjHom ord hA r ≫ morseInclHom ord hA r).hom x =
      (morseInclHom ord hA r).hom ((morseProjHom ord hA r).hom z) := by
    have hcomp := congrArg (fun f : taylorTermObj I r ⟶ morseTermObj I A r ↦ f.hom x)
      (morseProjHom_comp_morseFlowHom_pow ord hA r M)
    rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_end_pow] at hcomp
    rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply, hcomp]
  have hR : ((End.of (morseFlowHom ord hA r) ^ (2 * M)).asHom).hom x =
      ((morseFlowHom ord hA r).hom ^ M) z := by
    rw [hom_end_pow, two_mul, pow_add, mul_apply_eq_comp]
  rw [hL, hR]; conv_lhs => rw [← sum_smul_taylorBasisGen z]
  conv_rhs => rw [← sum_smul_taylorBasisGen z]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, map_smul]
  by_cases hup : ∃ τ, (τ, y.val) ∈ A
  · rw [morseFlowHom_pow_card_apply_of_upMatched ord hA x hup, zero_smul, zero_smul]
  · by_cases hdown : ∃ η, (y.val, η) ∈ A
    · rw [morseProjHom_basisGen_of_mem_left ord hA r y hdown, map_zero, smul_zero,
        morseFlowHom_pow_card_of_downMatched ord hA hdown, smul_zero]
    · have hcrit : IsCriticalCell A y.val := fun e he ↦
        ⟨fun h ↦ hdown ⟨e.2, h ▸ he⟩, fun h ↦ hup ⟨e.1, h ▸ he⟩⟩
      let σ : MorseBasisIdx I A r := ⟨y.val, y.property, hcrit⟩
      have hy_eq : y = ⟨σ.val, σ.property.1⟩ := Subtype.ext rfl
      rw [hy_eq, morseProjHom_basisGen_of_isCriticalCell ord hA r σ, morseInclHom_basisGen]

/-- Stabilization of the discrete Morse flow at `2 * Fintype.card (TaylorCell I)`. -/
theorem morseFlowHom_pow_succ_eq {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    (End.of (morseFlowHom ord hA r) ^ (2 * Fintype.card (TaylorCell I))).asHom ≫
        morseFlowHom ord hA r =
      (End.of (morseFlowHom ord hA r) ^ (2 * Fintype.card (TaylorCell I))).asHom := by
  have hcomm :
      (End.of (morseFlowHom ord hA r) ^ (2 * Fintype.card (TaylorCell I))).asHom ≫
          morseFlowHom ord hA r =
        morseFlowHom ord hA r ≫
          (End.of (morseFlowHom ord hA r) ^ (2 * Fintype.card (TaylorCell I))).asHom := by
    have hpow := congrArg End.asHom (pow_mul_comm' (End.of (morseFlowHom ord hA r))
      (2 * Fintype.card (TaylorCell I)))
    simpa [End.mul_asHom] using hpow.symm
  rw [hcomm, ← morseProjHom_comp_morseInclHom, ← Category.assoc, morseProjHom_comp_morseFlowHom]

/-- Recursive factorization of Morse differential coefficients via gradient walk sums over
critical cells. -/
theorem morseGradCoeff_eq_sum_morseWalkSum_mul {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ)
    (σ σ'' : TaylorCell I) (hσ : σ.card = r + 1) (hcrit'' : IsCriticalCell A σ'')
    (hσ'' : σ''.card = r) :
    morseGradCoeff ord hA.2.1 σ σ'' =
      ∑ τ : MorseBasisIdx I A (r + 1),
        morseWalkSum ord hA.2.1 σ τ.val * morseGradCoeff ord hA.2.1 τ.val σ'' := by
  classical
  have hso := hA.2.1.isStrictOrder_transGen
  let _ : Std.Irrefl (flip (Relation.TransGen (morseDigraph I A).Adj)) := ⟨hso.irrefl⟩
  let _ : IsTrans (TaylorCell I) (flip (Relation.TransGen (morseDigraph I A).Adj)) :=
    ⟨fun _ _ _ h₁ h₂ ↦ hso.trans _ _ _ h₂ h₁⟩
  refine (Finite.wellFounded_of_trans_of_irrefl
    (flip (Relation.TransGen (morseDigraph I A).Adj))).induction
    (C := fun σ₀ : TaylorCell I ↦ σ₀.card = r + 1 →
      morseGradCoeff ord hA.2.1 σ₀ σ'' =
        ∑ τ : MorseBasisIdx I A (r + 1),
          morseWalkSum ord hA.2.1 σ₀ τ.val * morseGradCoeff ord hA.2.1 τ.val σ'') σ ?_ hσ
  intro σ₀ ih hcard₀
  by_cases hcrit₀ : IsCriticalCell A σ₀
  · let σ₀' : MorseBasisIdx I A (r + 1) := ⟨σ₀, hcard₀, hcrit₀⟩
    rw [Finset.sum_eq_single σ₀']
    · rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 hcrit₀ hcrit₀ rfl,
        ite_eq_left rfl, one_mul]
    · intro τ _ hne
      rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 hcrit₀ τ.property.2
          (by rw [hcard₀, τ.property.1]),
        ite_eq_right (fun h ↦ hne (Subtype.ext h.symm)), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ σ₀'))
  · by_cases hdown : ∃ η, (σ₀, η) ∈ A
    · obtain ⟨η, hη⟩ := hdown
      have hR : (∑ τ : MorseBasisIdx I A (r + 1),
          morseWalkSum ord hA.2.1 σ₀ τ.val * morseGradCoeff ord hA.2.1 τ.val σ'') = 0 :=
        Finset.sum_eq_zero fun τ _ ↦ by
          rw [morseWalkSum_of_mem_left ord hA.1 hA.2.1 τ.property.2
              (by rw [hcard₀, τ.property.1]) ⟨η, hη⟩,
            zero_mul]
      have hhadj := hA.1.adj_of_mem hη
      have hpc : η.card = σ₀.card - 1 := by have := hhadj.2; omega
      rw [hR, morseGradCoeff_def, ← Finset.add_sum_erase _ _
        (Finset.mem_powersetCard.mpr ⟨hhadj.1, hpc⟩),
        morseWalkSum_zigzag ord hA.1 hA.2.1 hη hcrit'' (by rw [hpc, hcard₀, hσ'']; omega),
        hpc, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun ξ _ ↦ by
        rw [← mul_assoc, ← mul_assoc, mul_neg, cellIncidence_mul_self ord hhadj.1 hhadj.2,
          neg_one_mul, neg_mul], Finset.sum_neg_distrib, neg_add_cancel]
    · obtain ⟨ρ, hρ⟩ : ∃ ρ, (ρ, σ₀) ∈ A := by_contra fun hnot ↦ hcrit₀ fun e he ↦
        ⟨fun h ↦ hdown ⟨e.2, h ▸ he⟩, fun h ↦ hnot ⟨e.1, h ▸ he⟩⟩
      have hcard_ρ : ρ.card = r + 2 := by have := (hA.1.adj_of_mem hρ).2; omega
      have hR_zz :
          (∑ τ : MorseBasisIdx I A (r + 1),
            morseWalkSum ord hA.2.1 σ₀ τ.val * morseGradCoeff ord hA.2.1 τ.val σ'') =
          ∑ ξ ∈ (ρ.powersetCard (r + 1)).erase σ₀,
            (-cellIncidence ord ρ σ₀) * cellIncidence ord ρ ξ *
              morseGradCoeff ord hA.2.1 ξ σ'' := by
        simp_rw [fun τ : MorseBasisIdx I A (r + 1) ↦ show
            morseWalkSum ord hA.2.1 σ₀ τ.val * morseGradCoeff ord hA.2.1 τ.val σ'' =
              ∑ ξ ∈ (ρ.powersetCard (r + 1)).erase σ₀,
                (-cellIncidence ord ρ σ₀) * cellIncidence ord ρ ξ *
                  (morseWalkSum ord hA.2.1 ξ τ.val * morseGradCoeff ord hA.2.1 τ.val σ'') from by
          have hzz := morseWalkSum_zigzag ord hA.1 hA.2.1 hρ τ.property.2
              (by rw [hcard₀, τ.property.1])
          rw [hcard₀] at hzz; rw [hzz, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ξ _ ↦ by ring]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        obtain ⟨hne_ξ, hpc_ξ⟩ := Finset.mem_erase.mp hξ
        obtain ⟨hsub_ξ, hcard_ξ⟩ := Finset.mem_powersetCard.mp hpc_ξ
        have htr : flip (Relation.TransGen (morseDigraph I A).Adj) ξ σ₀ :=
          (Relation.TransGen.single ((morseDigraph_adj I A σ₀ ρ).mpr (Or.inr hρ))).tail
            ((morseDigraph_adj I A ρ ξ).mpr
              (Or.inl ⟨⟨hsub_ξ, by omega⟩, fun hm ↦ hne_ξ (hA.1.snd_eq_of_mem hm hρ)⟩))
        exact (ih ξ htr hcard_ξ).symm
      rw [hR_zz]
      have hdiamond : ∑ ξ ∈ ρ.powersetCard (r + 1),
          cellIncidence ord ρ ξ * morseGradCoeff ord hA.2.1 ξ σ'' = 0 := by
        simp_rw [morseGradCoeff_eq_sum_univ ord hA.2.1, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun σ' _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        have hmid : ∑ ξ ∈ ρ.powersetCard (r + 1),
            cellIncidence ord ρ ξ * cellIncidence ord ξ σ' = 0 := by
          by_cases hcase : σ' ⊆ ρ ∧ σ'.card = r
          · rw [show r + 1 = ρ.card - 1 from by omega]
            exact sum_powersetCard_cellIncidence_mul_cellIncidence_eq_zero ord hcase.1 (by omega)
          · refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
            have hpc := Finset.mem_powersetCard.mp hξ
            rw [cellIncidence_of_not_adj ord
              (fun ⟨hs, hc⟩ ↦ hcase ⟨hs.trans hpc.1, by omega⟩), mul_zero]
        rw [hmid, zero_mul]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_powersetCard.mpr ⟨(hA.1.adj_of_mem hρ).1, hcard₀⟩)] at hdiamond
      have hmul_zero := congrArg ((-cellIncidence ord ρ σ₀) * ·) hdiamond
      have hhadj := hA.1.adj_of_mem hρ
      rw [mul_zero, mul_add, ← mul_assoc, neg_mul, cellIncidence_mul_self ord hhadj.1 hhadj.2,
        neg_one_mul, Finset.mul_sum] at hmul_zero
      simp_rw [← mul_assoc] at hmul_zero; linarith

/-- **Chain-map property for `morseProjHom`**: `f_r ∘ ∂_{r+1} = ∂_r^A ∘ f_{r+1}`. -/
theorem morseProjHom_comp_morseDiffHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    taylorDiffHom I ord r ≫ morseProjHom ord hA r =
      morseProjHom ord hA (r + 1) ≫ morseDiffHom ord hA r := by
  classical
  have hAc := hA.2.1; have hHom := hA.isHomogeneousTaylorMatching
  refine TauCeti.GradedModuleCat.hom_ext
    (taylorTermObj_hom_ext fun σ ↦ morseTermObj_ext fun σ'' ↦ ?_)
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ← taylorDiff_def, morseDiffHom_hom, taylorDiff_basisGen, map_sum,
    morseTermObj_sum_apply]
  have hL : (∑ σ' : TaylorBasisIdx I r, (morseProjHom ord hA r).hom
        (((cellIncidence ord σ.val σ'.val : MvPolynomial V k) * cellLcmQuot σ.val σ'.val) •
          taylorBasisGen I r σ') σ'') =
      (morseGradCoeff ord hAc σ.val σ''.val : MvPolynomial V k) * cellLcmQuot σ.val σ''.val := by
    have hterm : ∀ σ' : TaylorBasisIdx I r, (morseProjHom ord hA r).hom
        (((cellIncidence ord σ.val σ'.val : MvPolynomial V k) * cellLcmQuot σ.val σ'.val) •
          taylorBasisGen I r σ') σ'' =
        ((cellIncidence ord σ.val σ'.val * morseWalkSum ord hAc σ'.val σ''.val : ℤ) :
          MvPolynomial V k) * cellLcmQuot σ.val σ''.val := fun σ' ↦ by
      rw [map_smul, morseProjHom_basisGen, morseTermObj_smul_apply, morseTermObj_sum_apply,
        Finset.sum_eq_single σ'', morseTermObj_smul_apply, morseBasisGen_apply, ite_eq_left rfl,
        mul_one]
      · exact mul_cellLcmQuot_mul_cellLcmQuot
          (cellIncidence_eq_zero_or_lcm ord σ.val σ'.val)
          (morseWalkSum_eq_zero_or_lcm ord hHom hAc σ'.val σ''.val)
      · intro τ _ hne
        rw [morseTermObj_smul_apply, morseBasisGen_apply, ite_eq_right hne, mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ σ''))
    simp_rw [hterm, ← Finset.sum_mul, ← Int.cast_sum]; congr 2
    rw [morseGradCoeff_eq_sum_univ ord hAc, ← sum_taylorBasisIdx_eq_sum_univ r
      (fun σ' ↦ cellIncidence ord σ.val σ' * morseWalkSum ord hAc σ' σ''.val)
      fun σ' hσ' ↦ by
        rw [cellIncidence_of_not_adj ord (fun h ↦ hσ' (by have := h.2; have := σ.property; omega)),
          zero_mul]]
  have hR : morseDiff ord hA r
        ((morseProjHom ord hA (r + 1)).hom (taylorBasisGen I (r + 1) σ)) σ'' =
      ((∑ τ : MorseBasisIdx I A (r + 1),
        morseWalkSum ord hAc σ.val τ.val * morseGradCoeff ord hAc τ.val σ''.val : ℤ) :
        MvPolynomial V k) * cellLcmQuot σ.val σ''.val := by
    rw [morseProjHom_basisGen, map_sum, morseTermObj_sum_apply]
    have hterm : ∀ τ : MorseBasisIdx I A (r + 1),
        morseDiff ord hA r (((morseWalkSum ord hAc σ.val τ.val : MvPolynomial V k) *
            cellLcmQuot σ.val τ.val) • morseBasisGen I A (r + 1) τ) σ'' =
          ((morseWalkSum ord hAc σ.val τ.val * morseGradCoeff ord hAc τ.val σ''.val : ℤ) :
            MvPolynomial V k) * cellLcmQuot σ.val σ''.val := fun τ ↦ by
      rw [map_smul, morseDiff_basisGen, morseTermObj_smul_apply, morseTermObj_sum_apply,
        Finset.sum_eq_single σ'', morseTermObj_smul_apply, morseBasisGen_apply, ite_eq_left rfl,
        mul_one]
      · exact mul_cellLcmQuot_mul_cellLcmQuot (morseWalkSum_eq_zero_or_lcm ord hHom hAc σ.val τ.val)
          (if h2 : morseGradCoeff ord hAc τ.val σ''.val = 0 then Or.inl h2
            else Or.inr (cellLcmExp_le_of_morseGradCoeff_ne_zero ord hHom hAc h2))
      · intro η _ hne
        rw [morseTermObj_smul_apply, morseBasisGen_apply, ite_eq_right hne, mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ σ''))
    simp_rw [hterm, ← Finset.sum_mul, ← Int.cast_sum]
  rw [hL, hR, morseGradCoeff_eq_sum_morseWalkSum_mul ord hA r σ.val σ''.val σ.property
      σ''.property.2 σ''.property.1]

/-- **Chain-map property for `morseInclHom`**: `∂_{r+1} ∘ g_{r+1} = g_r ∘ ∂_r^A`. -/
theorem morseDiffHom_comp_morseInclHom {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    morseInclHom ord hA (r + 1) ≫ taylorDiffHom I ord r =
      morseDiffHom ord hA r ≫ morseInclHom ord hA r := by
  let M := Fintype.card (TaylorCell I)
  refine TauCeti.GradedModuleCat.hom_ext (morseTermObj_hom_ext fun σ ↦ ?_)
  let e := taylorBasisGen I (r + 1) ⟨σ.val, σ.property.1⟩
  have hstep1 : ((morseFlowHom ord hA (r + 1)).hom ^ (M + 1)) e =
      ((morseFlowHom ord hA (r + 1)).hom ^ M) e := by
    let w := (morseFlowHom ord hA (r + 1)).hom e - e
    have hdiff_kill : ((morseFlowHom ord hA (r + 1)).hom ^ M) w = 0 := by
      rw [← sum_smul_taylorBasisGen w, map_sum]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : w y = 0
      · rw [hy, zero_smul, map_zero]
      · rw [map_smul, morseFlowHom_pow_card_of_downMatched ord hA
          (morseFlowHom_basisGen_critical_sub ord hA ⟨σ.val, σ.property.1⟩ σ.property.2 hy),
              smul_zero]
    rw [map_sub, sub_eq_zero, ← mul_apply_eq_comp, ← pow_succ] at hdiff_kill; exact hdiff_kill
  have hadd : ∀ j : ℕ, ((morseFlowHom ord hA (r + 1)).hom ^ (M + j)) e =
      ((morseFlowHom ord hA (r + 1)).hom ^ M) e := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ', mul_apply_eq_comp, ih, ← mul_apply_eq_comp, ← pow_succ',
        hstep1]
  have hstab : ((morseFlowHom ord hA (r + 1)).hom ^ M) e =
      ((morseFlowHom ord hA (r + 1)).hom ^ (2 * M)) e := by
    rw [two_mul]; exact (hadd M).symm
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, morseInclHom_basisGen, hstab, ← hom_end_pow]
  have hnat := congrArg (fun f : taylorTermObj I (r + 1) ⟶ taylorTermObj I r ↦ f.hom e)
    (morseFlowHom_pow_natural ord hA r (2 * M))
  have hchain := congrArg (fun f : taylorTermObj I (r + 1) ⟶ morseTermObj I A r ↦ f.hom e)
    (morseProjHom_comp_morseDiffHom ord hA r)
  simp only [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply] at hnat hchain
  have hcrit_e : (morseProjHom ord hA (r + 1)).hom e = morseBasisGen I A (r + 1) σ :=
    morseProjHom_basisGen_of_isCriticalCell ord hA (r + 1) σ
  rw [hcrit_e] at hchain
  rw [← hnat, ← morseProjHom_comp_morseInclHom ord hA r, TauCeti.GradedModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact congrArg (morseInclHom ord hA r).hom hchain

end HomotopyEquivalence

end MvPolynomial
