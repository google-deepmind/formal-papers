module

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.InformationTheory.Coding.Reindex

import PaperLib.InformationTheory.Coding.SingletonBound
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Canonical Cyclic Generator Polynomials, Circulant Algebra, and Asymptotic Cyclic Conjectures

Canonical algebraic, circulant-matrix, and asymptotic theory of cyclic linear codes built on
`TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicCodeOfGenPoly`,
`TauCeti.cyclicQuotLinearEquiv`, `TauCeti.reindex`, and `Matrix.circulant`:

1. **Canonical monic generator and check polynomials (`Coding.cyclicGenPoly`,
   `Coding.cyclicCheckPoly`)**: ideal correspondence in `F[X] ⧸ Ideal.span {X ^ n - 1}`,
   existence and uniqueness of the monic divisor `g ∣ X ^ n - 1` generating any cyclic code,
   explicit generators for `⊥`, `⊤`, and `singleParityCheckCode`, check-polynomial factorization
   `cyclicGenPoly hC * cyclicCheckPoly hC = X ^ n - 1`, Euclidean dual generator formulas, and
   degree-bounded polynomial parameterization `v = polyToCodeword n (g * f)` with
2. **Word reversal and reciprocal generator polynomials (`Coding.reverseWord`)**: involutive
   Hamming-isometric reversal on `Fin n → R`, cyclicity preservation under `Fin.revPerm`,
   polynomial reflection bridges (`codewordToPoly_reverseWord`,
   `reflect_mul_of_natDegree_le_of_degree_lt`), and the reciprocal generator identities
   `reindex (cyclicCodeOfGenPoly n g) Fin.revPerm = cyclicCodeOfGenPoly n g.reverse` and
   `reindex C.euclideanDual Fin.revPerm = cyclicCodeOfGenPoly n (cyclicCheckPoly hC)`.
3. **Circulant matrix–polynomial multiplication bridge (`Matrix.circulant`)**: exact identity
   `Matrix.circulant a *ᵥ m =
   polyToCodeword k ((codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1))`
   over any commutative ring, together with row and column Hamming-weight invariance.
4. **Code rate, relative distance, and the open conjecture on asymptotically good cyclic codes**:
   `Coding.linearCodeRate`, `Coding.relHammingMinDist`, the canonical `Prop` hypotheses
   `Coding.HasAsymptoticallyGoodCyclicCodes`,
   `Coding.NoAsymptoticallyGoodCyclicCodesConjectureFor`, and
   `Coding.NoAsymptoticallyGoodCyclicCodesConjecture`, infinite-subset and `RingEquiv`
   invariance equivalences, conditional dual-distance `=o[Filter.atTop]` theorems under standard
   Lean axioms, and concrete `[Nontrivial]` witnesses over `ZMod 2` at `n = 7` and length `n = 3`.

## Main declarations

* `Coding.cyclicCodeOfGenPoly_le_iff_dvd`,
  `Coding.existsUnique_monic_dvd_cyclicCodeOfGenPoly`,
  `Coding.cyclicGenPoly`, `Coding.genPoly_def`, `Coding.genPoly_monic`,
  `Coding.genPoly_dvd_X_pow_sub_one`, `Coding.genPoly_ne_zero`,
  `Coding.cyclicCodeOfGenPoly_genPoly`, `Coding.natDegree_genPoly`, `Coding.genPoly_eq_iff`,
  `Coding.genPoly_cyclicCodeOfGenPoly`, `Coding.genPoly_bot`, `Coding.genPoly_top`,
  `Coding.genPoly_singleParityCheckCode`.
* `Coding.cyclicCheckPoly`, `Coding.checkPoly_def`, `Coding.genPoly_mul_checkPoly`,
  `Coding.checkPoly_mul_genPoly`, `Coding.checkPoly_monic`,
  `Coding.checkPoly_dvd_X_pow_sub_one`, `Coding.checkPoly_ne_zero`,
  `Coding.natDegree_checkPoly`, `Coding.euclideanDual_eq_cyclicCodeOfGenPoly_checkPoly_reverse`,
  `Coding.genPoly_euclideanDual`, `Coding.mem_cyclicCodeOfGenPoly_iff_exists_degree_lt`,
  `Coding.mem_cyclicCode_iff_exists_degree_lt`.
* `Coding.reverseWord`, `Coding.reverseWord_def`, `Coding.reverseWord_apply`,
  `Coding.reverseWord_symm`, `Coding.reverseWord_reverseWord`,
  `Coding.hammingNorm_reverseWord`, `Coding.hammingDist_reverseWord`,
  `Coding.map_reverseWord_eq_reindex`, `Coding.cyclicShift_reverseWord`,
  `Coding.isCyclicCode_map_reverseWord`, `Coding.isCyclicCode_reindex_revPerm`,
  `Coding.codewordToPoly_reverseWord`, `Coding.reflect_mul_of_natDegree_le_of_degree_lt`,
  `Coding.reindex_cyclicCodeOfGenPoly_revPerm`,
  `Coding.reindex_euclideanDual_revPerm_eq_cyclicCodeOfGenPoly_checkPoly`,
  `Coding.genPoly_reindex_euclideanDual_revPerm`.
* `Matrix.circulant_mulVec_eq_polyToCodeword_modByMonic`,
  `Matrix.codewordToPoly_circulant_mulVec`, `Matrix.hammingNorm_circulant_col`,
  `Matrix.hammingNorm_circulant_row`.
* `Coding.linearCodeRate`, `Coding.linearCodeRate_def`,
  `Coding.linearCodeRate_eq_log_natCard_div`, `Coding.linearCodeRate_add_euclideanDual`,
  `Coding.relHammingMinDist`, `Coding.relHammingMinDist_def`.
* `Coding.HasAsymptoticallyGoodCyclicCodes`, `Coding.hasAsymptoticallyGoodCyclicCodes_def`,
  `Coding.hasAsymptoticallyGoodCyclicCodes_iff`,
  `Coding.NoAsymptoticallyGoodCyclicCodesConjectureFor`,
  `Coding.noAsymptoticallyGoodCyclicCodesConjectureFor_def`,
  `Coding.NoAsymptoticallyGoodCyclicCodesConjecture`,
  `Coding.noAsymptoticallyGoodCyclicCodesConjecture_def`,
  `Coding.hasAsymptoticallyGoodCyclicCodes_iff_exists_infinite_set`,
  `Coding.hasAsymptoticallyGoodCyclicCodes_iff_of_ringEquiv`,
  `Coding.not_exists_tendsto_isCyclicCode_pos_relHammingMinDist_and_dual`,
  `Coding.not_exists_infinite_isCyclicCode_pos_relHammingMinDist_and_dual`,
  `Coding.min_hammingMinDist_euclideanDual_isLittleO_of_noAsymptoticallyGoodCyclicCodes`,
  `Coding.min_hammingMinDist_euclideanDual_isLittleO_id_of_noAsymptoticallyGoodCyclicCodes`,
  `Coding.cyclicHammingSeven_witness_zmod_two`,
  `Coding.exists_bounded_length_isCyclicCode_pos_rate_dist_dual_zmod_two`.

## References

* Oren Dubin, Noam Oz, Noga Ron-Zewi, *Efficient Decoding of Double-Circulant and Wozencraft
  Codes From Square-Root Errors*, arXiv:2507.13548 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter Polynomial TauCeti
open scoped Matrix

namespace Coding

/-! ### Part 1: Canonical Monic Generator and Check Polynomials of a Cyclic Code -/

noncomputable section CanonicalGenerator

private lemma monic_X_pow_sub_one' {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

/-- Over any commutative ring (`n ≠ 0`), inclusion between generator-polynomial cyclic codes of
divisors `g₁, g₂ ∣ X ^ n - 1` reverses polynomial divisibility:
`cyclicCodeOfGenPoly n g₁ ≤ cyclicCodeOfGenPoly n g₂ ↔ g₂ ∣ g₁`. -/
theorem cyclicCodeOfGenPoly_le_iff_dvd {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {g₁ g₂ : R[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    cyclicCodeOfGenPoly n g₁ ≤ cyclicCodeOfGenPoly n g₂ ↔ g₂ ∣ g₁ := by
  refine ⟨fun hle ↦ ?_, cyclicCodeOfGenPoly_antitone⟩
  let J₀ : Ideal R[X] := Ideal.span ({X ^ n - 1} : Set R[X])
  have hmap := Submodule.map_mono (f := (cyclicQuotLinearEquiv R n).toLinearMap) hle
  rw [map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hg₁,
    map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hg₂] at hmap
  have hmem : Ideal.Quotient.mk J₀ g₁ ∈ Ideal.span {Ideal.Quotient.mk J₀ g₂} :=
    Submodule.restrictScalars_mem R _ _ |>.mp <|
      hmap (Submodule.restrictScalars_mem R _ _ |>.mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
  obtain ⟨s, hs⟩ := hr
  have heq : g₁ = g₂ * q + (X ^ n - 1) * s := by linear_combination hs
  rw [heq]
  exact dvd_add (dvd_mul_right g₂ q) (dvd_mul_of_dvd_left hg₂ s)

private lemma degree_mul_lt_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} [NeZero n] {g f : R[X]} (hg : g ∣ X ^ n - 1)
    (hf : f.degree < ((n - g.natDegree : ℕ) : WithBot ℕ)) :
    (g * f).degree < (n : WithBot ℕ) := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hgn : g.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hg
  by_cases hf0 : f = 0
  · rw [hf0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · have hfnat : f.natDegree < n - g.natDegree := by
      rwa [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hf
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hf0), Polynomial.natDegree_mul hg0 hf0,
      Nat.cast_lt]; omega

/-- **Degree-bounded polynomial parameterization**: over an integral domain `R` (`n ≠ 0`), for any
divisor `g ∣ X ^ n - 1`, a word `v : Fin n → R` belongs to `cyclicCodeOfGenPoly n g` if and only if
`v = polyToCodeword n (g * f)` for some `f : R[X]` with `f.degree < n - g.natDegree`. -/
theorem mem_cyclicCodeOfGenPoly_iff_exists_degree_lt {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} [NeZero n] {g : R[X]} (hg : g ∣ X ^ n - 1) {v : Fin n → R} :
    v ∈ cyclicCodeOfGenPoly n g ↔
      ∃ f : R[X], f.degree < ((n - g.natDegree : ℕ) : WithBot ℕ) ∧
        v = polyToCodeword n (g * f) := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  constructor
  · intro hv
    obtain ⟨f, hf⟩ := mem_cyclicCodeOfGenPoly.mp hv
    refine ⟨f, ?_, by rw [← hf, polyToCodeword_codewordToPoly]⟩
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hvdeg := degree_codewordToPoly_lt v
      rw [hf, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hf0),
        Polynomial.natDegree_mul hg0 hf0, Nat.cast_lt] at hvdeg
      rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt]; omega
  · rintro ⟨f, hfdeg, rfl⟩
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
      (degree_mul_lt_of_dvd_X_pow_sub_one hg hfdeg) (dvd_mul_right g f)

section FieldGenerator

variable {F : Type*} [Field F] {n : ℕ} [NeZero n]

private lemma cyclicQuot_ideal_preimage {C : LinearCode F (Fin n)} (hC : IsCyclicCode C)
    (p : F[X]) {y : F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])}
    (hy : y ∈ C.map (cyclicQuotLinearEquiv F n).toLinearMap) :
    Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) p * y ∈
      C.map (cyclicQuotLinearEquiv F n).toLinearMap := by
  let J₀ : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let M : Submodule F (F[X] ⧸ J₀) := C.map (cyclicQuotLinearEquiv F n).toLinearMap
  change Ideal.Quotient.mk J₀ p * y ∈ M
  refine Polynomial.induction_on p (fun a ↦ ?_) (fun p q hp hq ↦ ?_) (fun m a ih ↦ ?_)
  · have hsmul : Ideal.Quotient.mk J₀ (Polynomial.C a) * y = a • y := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk J₀ (Polynomial.C a) * Ideal.Quotient.mk J₀ r =
        Ideal.Quotient.mkₐ F J₀ (a • r)
      rw [smul_eq_C_mul, Ideal.Quotient.mkₐ_eq_mk, map_mul]
    rw [hsmul]
    exact M.smul_mem a hy
  · rw [map_add, add_mul]
    exact M.add_mem hp hq
  · have hX : ∀ {z : F[X] ⧸ J₀}, z ∈ M → Ideal.Quotient.mk J₀ X * z ∈ M := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨cyclicShift F n v, hC v hv, cyclicQuotLinearEquiv_cyclicShift v⟩
    rw [pow_succ, ← mul_assoc, mul_comm (Polynomial.C a * X ^ m) X, map_mul, mul_assoc]
    exact hX ih

/-- **Canonical monic generator theorem**: over a field `F` (`n ≠ 0`), every cyclic code
`C : LinearCode F (Fin n)` has a unique monic generator polynomial `g : F[X]` dividing `X ^ n - 1`
such that `C = cyclicCodeOfGenPoly n g`. -/
theorem existsUnique_monic_dvd_cyclicCodeOfGenPoly {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = cyclicCodeOfGenPoly n g := by
  let J₀ : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let M : Submodule F (F[X] ⧸ J₀) := C.map (cyclicQuotLinearEquiv F n).toLinearMap
  let I : Ideal F[X] :=
    { carrier := {f : F[X] | Ideal.Quotient.mk J₀ f ∈ M}
      zero_mem' := by simp [M]
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add]; exact M.add_mem ha hb
      smul_mem' := fun p {f} hf ↦ by
        rw [Set.mem_ofPred_eq] at hf ⊢; rw [smul_eq_mul, map_mul]
        exact cyclicQuot_ideal_preimage hC p hf }
  have hXn_mem : (X ^ n - 1 : F[X]) ∈ I := by
    change Ideal.Quotient.mk J₀ (X ^ n - 1) ∈ M
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact M.zero_mem
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := (monic_X_pow_sub_one' n).ne_zero
  let g₀ : F[X] := Submodule.IsPrincipal.generator I
  have hspan₀ : Ideal.span ({g₀} : Set F[X]) = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Ideal.span_singleton_zero] at hspan₀
    exact hXn0 ((Submodule.mem_bot _).mp (hspan₀ ▸ hXn_mem))
  have hlc_ne : g₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne
  let u : Fˣ := Units.mk0 g₀.leadingCoeff⁻¹ (inv_ne_zero hlc_ne)
  let g : F[X] := Polynomial.C (u : F) * g₀
  have hspan : Ideal.span ({g} : Set F[X]) = I := by
    rw [← hspan₀]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨(u.map (Polynomial.C : F →+* F[X]).toMonoidHom)⁻¹, by
        change (Polynomial.C (u : F) * g₀) * Polynomial.C ((u⁻¹ : Fˣ) : F) = g₀
        rw [mul_right_comm, ← Polynomial.C.map_mul, Units.mul_inv, map_one, one_mul]⟩
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_ne
  have hg_dvd : g ∣ X ^ n - 1 := Ideal.mem_span_singleton.mp (hspan.symm ▸ hXn_mem)
  have hC_eq : C = cyclicCodeOfGenPoly n g := by
    ext v
    have hmemM : v ∈ C ↔ cyclicQuotLinearEquiv F n v ∈ M :=
      ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ (cyclicQuotLinearEquiv F n).injective heq ▸ hw⟩
    rw [hmemM, cyclicQuotLinearEquiv_apply,
      show (Ideal.Quotient.mk J₀ (codewordToPoly v) ∈ M) ↔ codewordToPoly v ∈ I from Iff.rfl,
      ← hspan, Ideal.mem_span_singleton, mem_cyclicCodeOfGenPoly]
  refine ⟨g, ⟨hg_monic, hg_dvd, hC_eq⟩, fun g' ⟨hg'_monic, hg'_dvd, hC_eq'⟩ ↦ ?_⟩
  have heq_code : cyclicCodeOfGenPoly n g' = cyclicCodeOfGenPoly n g := hC_eq'.symm.trans hC_eq
  have hdvd₁ : g ∣ g' := (cyclicCodeOfGenPoly_le_iff_dvd hg'_dvd hg_dvd).mp heq_code.le
  have hdvd₂ : g' ∣ g := (cyclicCodeOfGenPoly_le_iff_dvd hg_dvd hg'_dvd).mp heq_code.ge
  exact Polynomial.eq_of_monic_of_associated hg'_monic hg_monic (associated_of_dvd_dvd hdvd₂ hdvd₁)

/-- The canonical monic generator polynomial `g ∈ F[X]` dividing `X ^ n - 1` of a cyclic code
`C : LinearCode F (Fin n)` (`n ≠ 0`). -/
def cyclicGenPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) : F[X] :=
  (existsUnique_monic_dvd_cyclicCodeOfGenPoly hC).choose

/-- Defining equation for `cyclicGenPoly`. -/
theorem genPoly_def {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC) = (existsUnique_monic_dvd_cyclicCodeOfGenPoly hC).choose := (rfl)

/-- The canonical generator polynomial `(cyclicGenPoly hC)` is monic. -/
theorem genPoly_monic {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC).Monic :=
  (existsUnique_monic_dvd_cyclicCodeOfGenPoly hC).choose_spec.1.1

/-- The canonical generator polynomial `(cyclicGenPoly hC)` divides `X ^ n - 1`. -/
theorem genPoly_dvd_X_pow_sub_one {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC) ∣ X ^ n - 1 :=
  (existsUnique_monic_dvd_cyclicCodeOfGenPoly hC).choose_spec.1.2.1

/-- The canonical generator polynomial `(cyclicGenPoly hC)` is nonzero. -/
theorem genPoly_ne_zero {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC) ≠ 0 :=
  (genPoly_monic hC).ne_zero

/-- Generating a cyclic code from `(cyclicGenPoly hC)` recovers `C`. -/
@[simp]
theorem cyclicCodeOfGenPoly_genPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    cyclicCodeOfGenPoly n (cyclicGenPoly hC) = C :=
  (existsUnique_monic_dvd_cyclicCodeOfGenPoly hC).choose_spec.1.2.2.symm

/-- The degree of `(cyclicGenPoly hC)` equals `n - Module.finrank F C`. -/
theorem natDegree_genPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC).natDegree = n - Module.finrank F C := by
  have hle : (cyclicGenPoly hC).natDegree ≤ n :=
    natDegree_le_of_dvd_X_pow_sub_one (genPoly_dvd_X_pow_sub_one hC)
  have hdim := finrank_cyclicCodeOfGenPoly (genPoly_dvd_X_pow_sub_one hC)
  rw [cyclicCodeOfGenPoly_genPoly hC] at hdim
  omega

/-- Uniqueness characterization of `(cyclicGenPoly hC)`: `(cyclicGenPoly hC) = g` iff `g` is monic,
`g ∣ X ^ n - 1`, and `C = cyclicCodeOfGenPoly n g`. -/
theorem genPoly_eq_iff {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) {g : F[X]} :
    (cyclicGenPoly hC) = g ↔ g.Monic ∧ g ∣ X ^ n - 1 ∧ C = cyclicCodeOfGenPoly n g := by
  refine ⟨fun h ↦ h ▸ ⟨genPoly_monic hC, genPoly_dvd_X_pow_sub_one hC,
    (cyclicCodeOfGenPoly_genPoly hC).symm⟩, fun hg ↦ ?_⟩
  exact ((existsUnique_monic_dvd_cyclicCodeOfGenPoly hC).choose_spec.2 g hg).symm

/-- For any monic divisor `g ∣ X ^ n - 1`, the canonical generator polynomial of
`cyclicCodeOfGenPoly n g` is `g`. -/
theorem genPoly_cyclicCodeOfGenPoly {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - 1)
    (hC : IsCyclicCode (cyclicCodeOfGenPoly n g) := isCyclicCode_cyclicCodeOfGenPoly hg_dvd) :
    (cyclicGenPoly hC) = g :=
  (genPoly_eq_iff hC).mpr ⟨hg_monic, hg_dvd, rfl⟩

/-- The canonical generator polynomial of the zero cyclic code `⊥` is `X ^ n - 1`. -/
@[simp]
theorem genPoly_bot (h : IsCyclicCode (⊥ : LinearCode F (Fin n))) :
    (cyclicGenPoly h) = X ^ n - 1 :=
  (genPoly_eq_iff h).mpr ⟨monic_X_pow_sub_one' n, dvd_rfl, cyclicCodeOfGenPoly_X_pow_sub_one.symm⟩

/-- The canonical generator polynomial of the full cyclic code `⊤` is `1`. -/
@[simp]
theorem genPoly_top (h : IsCyclicCode (⊤ : LinearCode F (Fin n))) :
    (cyclicGenPoly h) = 1 :=
  (genPoly_eq_iff h).mpr ⟨monic_one, one_dvd _, (cyclicCodeOfGenPoly_one n).symm⟩

/-- The canonical generator polynomial of `singleParityCheckCode F (Fin n)` is `X - 1`. -/
@[simp]
theorem genPoly_singleParityCheckCode (h : IsCyclicCode (singleParityCheckCode F (Fin n))) :
    (cyclicGenPoly h) = X - 1 := by
  refine (genPoly_eq_iff h).mpr ⟨by simpa only [C_1] using monic_X_sub_C (1 : F), ?_,
    (cyclicCodeOfGenPoly_X_sub_one n).symm⟩
  rw [← C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp

/-- Degree-bounded parameterization of any cyclic code `C` over `F` (`n ≠ 0`) via
`cyclicGenPoly hC` and `Module.finrank F C`. -/
theorem mem_cyclicCode_iff_exists_degree_lt {C : LinearCode F (Fin n)} (hC : IsCyclicCode C)
    {v : Fin n → F} :
    v ∈ C ↔ ∃ f : F[X], f.degree < (Module.finrank F C : WithBot ℕ) ∧
      v = polyToCodeword n ((cyclicGenPoly hC) * f) := by
  conv_lhs => rw [← cyclicCodeOfGenPoly_genPoly hC]
  rw [mem_cyclicCodeOfGenPoly_iff_exists_degree_lt (genPoly_dvd_X_pow_sub_one hC),
    natDegree_genPoly hC]
  have hle : Module.finrank F C ≤ n := by
    have h := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin] at h; omega
  rw [Nat.sub_sub_self hle]

/-- The canonical **check polynomial** `(X ^ n - 1) / (cyclicGenPoly hC)` of a cyclic code `C`. -/
def cyclicCheckPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) : F[X] :=
  (X ^ n - 1) / (cyclicGenPoly hC)

/-- Defining equation for `cyclicCheckPoly`. -/
theorem checkPoly_def {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicCheckPoly hC) = (X ^ n - 1) / (cyclicGenPoly hC) := (rfl)

/-- Fundamental factorization `(cyclicGenPoly hC) * (cyclicCheckPoly hC) = X ^ n - 1`. -/
theorem genPoly_mul_checkPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC) * (cyclicCheckPoly hC) = X ^ n - 1 :=
  EuclideanDomain.mul_div_cancel' (genPoly_ne_zero hC) (genPoly_dvd_X_pow_sub_one hC)

/-- Commuted factorization `(cyclicCheckPoly hC) * (cyclicGenPoly hC) = X ^ n - 1`. -/
theorem checkPoly_mul_genPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicCheckPoly hC) * (cyclicGenPoly hC) = X ^ n - 1 := by
  rw [mul_comm, genPoly_mul_checkPoly]

/-- The check polynomial `(cyclicCheckPoly hC)` divides `X ^ n - 1`. -/
theorem checkPoly_dvd_X_pow_sub_one {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicCheckPoly hC) ∣ X ^ n - 1 :=
  ⟨(cyclicGenPoly hC), (checkPoly_mul_genPoly hC).symm⟩

/-- The check polynomial `(cyclicCheckPoly hC)` is nonzero. -/
theorem checkPoly_ne_zero {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicCheckPoly hC) ≠ 0 :=
  ne_zero_of_dvd_X_pow_sub_one (checkPoly_dvd_X_pow_sub_one hC)

/-- The check polynomial `(cyclicCheckPoly hC)` is monic. -/
theorem checkPoly_monic {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicCheckPoly hC).Monic := by
  have hlc := congrArg Polynomial.leadingCoeff (checkPoly_mul_genPoly hC)
  rw [Polynomial.leadingCoeff_mul, (genPoly_monic hC).leadingCoeff, mul_one,
    (monic_X_pow_sub_one' n).leadingCoeff] at hlc
  exact hlc

/-- The degree of `(cyclicCheckPoly hC)` equals `Module.finrank F C`. -/
theorem natDegree_checkPoly {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicCheckPoly hC).natDegree = Module.finrank F C := by
  have hsum : (cyclicGenPoly hC).natDegree + (cyclicCheckPoly hC).natDegree = n := by
    rw [← Polynomial.natDegree_mul (genPoly_ne_zero hC) (checkPoly_ne_zero hC),
      genPoly_mul_checkPoly hC, ← C_1, natDegree_X_pow_sub_C]
  have hle : Module.finrank F C ≤ n := by
    have h := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin] at h; omega
  rw [natDegree_genPoly hC] at hsum; omega

/-- The Euclidean dual of a cyclic code `C` is generated by `(cyclicCheckPoly hC).reverse`. -/
theorem euclideanDual_eq_cyclicCodeOfGenPoly_checkPoly_reverse {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    C.euclideanDual = cyclicCodeOfGenPoly n (cyclicCheckPoly hC).reverse := by
  conv_lhs => rw [← cyclicCodeOfGenPoly_genPoly hC]
  exact euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (checkPoly_mul_genPoly hC)

/-- The canonical monic generator polynomial of `C.euclideanDual` equals
`C ((cyclicCheckPoly hC).eval 0)⁻¹ * (cyclicCheckPoly hC).reverse`. -/
theorem genPoly_euclideanDual {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly hC.euclideanDual) =
      Polynomial.C ((cyclicCheckPoly hC).eval 0)⁻¹ * (cyclicCheckPoly hC).reverse := by
  set h := (cyclicCheckPoly hC)
  have hh_dvd : h ∣ X ^ n - 1 := checkPoly_dvd_X_pow_sub_one hC
  have hev0 : h.eval 0 ≠ 0 := eval_zero_ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hrev_lc : h.reverse.leadingCoeff = h.eval 0 := by
    rw [Polynomial.leadingCoeff, natDegree_reverse_of_dvd_X_pow_sub_one hh_dvd,
      Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  have hmonic : (Polynomial.C (h.eval 0)⁻¹ * h.reverse).Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hrev_lc,
      inv_mul_cancel₀ hev0]
  let u : Fˣ := Units.mk0 (h.eval 0)⁻¹ (inv_ne_zero hev0)
  have hrev_dvd : h.reverse ∣ X ^ n - 1 := reverse_dvd_X_pow_sub_one (checkPoly_mul_genPoly hC)
  have hdvd : Polynomial.C (h.eval 0)⁻¹ * h.reverse ∣ X ^ n - 1 :=
    ((u.map (Polynomial.C : F →+* F[X]).toMonoidHom).isUnit.mul_left_dvd).mpr hrev_dvd
  have hcode : C.euclideanDual =
      cyclicCodeOfGenPoly n (Polynomial.C (h.eval 0)⁻¹ * h.reverse) := by
    rw [euclideanDual_eq_cyclicCodeOfGenPoly_checkPoly_reverse hC]
    exact (cyclicCodeOfGenPoly_C_mul_unit n u h.reverse).symm
  exact (genPoly_eq_iff hC.euclideanDual).mpr ⟨hmonic, hdvd, hcode⟩

end FieldGenerator

end CanonicalGenerator

/-! ### Part 2: Word Reversal and Reciprocal Generator Polynomials -/

section WordReversal

/-- The coordinate-reversal `R`-linear automorphism on `Fin n → R`, sending `v` to
`fun i ↦ v i.rev`. -/
def reverseWord (R : Type*) [Semiring R] (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.funCongrLeft R R Fin.revPerm

/-- Defining equation for `reverseWord`. -/
theorem reverseWord_def (R : Type*) [Semiring R] (n : ℕ) :
    reverseWord R n = LinearEquiv.funCongrLeft R R Fin.revPerm := (rfl)

@[simp, grind =]
theorem reverseWord_apply {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) (i : Fin n) :
    reverseWord R n v i = v i.rev := (rfl)

@[simp]
theorem reverseWord_symm (R : Type*) [Semiring R] (n : ℕ) :
    (reverseWord R n).symm = reverseWord R n := by
  ext v i
  change v (Fin.revPerm.symm i) = v i.rev
  rw [Fin.revPerm_symm]; rfl

@[simp]
theorem reverseWord_reverseWord {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    reverseWord R n (reverseWord R n v) = v := by
  ext i; simp

@[simp]
theorem hammingDist_reverseWord {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (u v : Fin n → R) :
    hammingDist (reverseWord R n u) (reverseWord R n v) = hammingDist u v :=
  Equiv.hammingDist_comp Fin.revPerm u v

@[simp]
theorem hammingNorm_reverseWord {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (v : Fin n → R) :
    hammingNorm (reverseWord R n v) = hammingNorm v := by
  simpa only [hammingDist_zero_right, map_zero] using hammingDist_reverseWord v 0

/-- Mapping a linear code over a field by `reverseWord F n` coincides with `reindex C Fin.revPerm`.
-/
theorem map_reverseWord_eq_reindex {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n)) :
    C.map (reverseWord F n).toLinearMap = reindex C Fin.revPerm := by
  rw [reindex_def, reverseWord_def]

/-- Right cyclic shifting `reverseWord R n v` equals reversing `(cyclicShiftEquiv R n).symm v`. -/
theorem cyclicShift_reverseWord {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    cyclicShift R n (reverseWord R n v) = reverseWord R n ((cyclicShiftEquiv R n).symm v) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    ext i
    cases i using Fin.cases with
    | zero =>
      rw [cyclicShift_apply_zero, reverseWord_apply, Fin.rev_last, reverseWord_apply,
        Fin.rev_zero, cyclicShiftEquiv_symm_apply]
      exact congrArg v (Fin.ext (by
        rw [cyclicShiftPerm_apply_val, Fin.val_last, Nat.mod_self, Fin.val_zero]))
    | succ j =>
      rw [cyclicShift_apply_succ, reverseWord_apply, reverseWord_apply,
        cyclicShiftEquiv_symm_apply]
      refine congrArg v (Fin.ext ?_)
      rw [cyclicShiftPerm_apply_val, Fin.val_rev, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      have h1 : m + 1 - (j.val + 1 + 1) + 1 = m - j.val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Over any semiring `R`, mapping a cyclic code by `reverseWord R n` preserves cyclicity. -/
theorem isCyclicCode_map_reverseWord {R : Type*} [Semiring R] {n : ℕ} {C : LinearCode R (Fin n)}
    (hC : IsCyclicCode C) :
    IsCyclicCode (C.map (reverseWord R n).toLinearMap) := by
  have hmap : C.map (cyclicShift R n) = C := isCyclicCode_iff_map_eq.mp hC
  rw [isCyclicCode_iff]
  rintro _ ⟨v, hv, rfl⟩
  change cyclicShift R n (reverseWord R n v) ∈ C.map (reverseWord R n).toLinearMap
  rw [cyclicShift_reverseWord]
  have hv' : v ∈ C.map (cyclicShift R n) := hmap.symm ▸ hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv'
  refine ⟨u, hu, ?_⟩
  change reverseWord R n u = reverseWord R n ((cyclicShiftEquiv R n).symm (cyclicShiftEquiv R n u))
  rw [LinearEquiv.symm_apply_apply]

/-- Reindexing a cyclic code over a field along `Fin.revPerm` yields a cyclic code. -/
theorem isCyclicCode_reindex_revPerm {F : Type*} [Field F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    IsCyclicCode (reindex C Fin.revPerm) := by
  rw [← map_reverseWord_eq_reindex]
  exact (isCyclicCode_map_reverseWord hC)

/-- **Codeword–polynomial reversal bridge**: for `n ≠ 0` and `v : Fin n → R`,
`codewordToPoly (reverseWord R n v) = Polynomial.reflect (n - 1) (codewordToPoly v)`. -/
theorem codewordToPoly_reverseWord {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (v : Fin n → R) :
    codewordToPoly (reverseWord R n v) = Polynomial.reflect (n - 1) (codewordToPoly v) := by
  have hpos : 0 < n := NeZero.pos n
  ext m
  rw [Polynomial.coeff_reflect]
  by_cases hm : m < n
  · have hm_le : m ≤ n - 1 := by omega
    have hrev_lt : n - 1 - m < n := by omega
    rw [show m = (⟨m, hm⟩ : Fin n).val from rfl, coeff_codewordToPoly, reverseWord_apply,
      revAt_le hm_le, show n - 1 - (⟨m, hm⟩ : Fin n).val =
          (⟨n - 1 - m, hrev_lt⟩ : Fin n).val from rfl,
      coeff_codewordToPoly]
    exact congrArg v (Fin.ext (by rw [Fin.val_rev]; dsimp; omega))
  · have hm_gt : n - 1 < m := by omega
    rw [coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hm), revAt_eq_self_of_lt hm_gt,
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hm)]

/-- **Product reflection identity**: for `1 ≤ k`, `k ≤ n`, `g.natDegree ≤ n - k`, and
`f.degree < k`, `Polynomial.reflect (n - 1) (g * f) = Polynomial.reflect (n - k) g *
Polynomial.reflect (k - 1) f`. -/
theorem reflect_mul_of_natDegree_le_of_degree_lt {R : Type*} [Semiring R] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {g f : R[X]} (hg : g.natDegree ≤ n - k)
    (hf : f.degree < (k : WithBot ℕ)) :
    Polynomial.reflect (n - 1) (g * f) =
      Polynomial.reflect (n - k) g * Polynomial.reflect (k - 1) f := by
  have hf_nat : f.natDegree ≤ k - 1 := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hlt : f.natDegree < k := by
        rwa [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hf
      omega
  have hsum : (n - k) + (k - 1) = n - 1 := by omega
  rw [← hsum]
  exact Polynomial.reflect_mul g f hg hf_nat

private lemma reverse_reverse_of_dvd_X_pow_sub_one' {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {f : R[X]} (hf : f ∣ X ^ n - 1) : f.reverse.reverse = f := by
  ext m
  rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
    natDegree_reverse_of_dvd_X_pow_sub_one hf, revAt_invol]

/-- **Reciprocal generator theorem**: over a field `F` (`n ≠ 0`), for every divisor
`g ∣ X ^ n - 1`, reversing coordinates maps `cyclicCodeOfGenPoly n g` onto
`cyclicCodeOfGenPoly n g.reverse`. -/
theorem reindex_cyclicCodeOfGenPoly_revPerm {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    reindex (cyclicCodeOfGenPoly n g) Fin.revPerm = cyclicCodeOfGenPoly n g.reverse := by
  have hg_rev_dvd : g.reverse ∣ X ^ n - 1 := by
    obtain ⟨q, hq⟩ := hg
    exact reverse_dvd_X_pow_sub_one hq.symm
  have hg_le : g.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hg
  have hdim_eq : Module.finrank F (reindex (cyclicCodeOfGenPoly n g) Fin.revPerm) =
      Module.finrank F (cyclicCodeOfGenPoly n g.reverse) := by
    rw [finrank_reindex, finrank_cyclicCodeOfGenPoly hg, finrank_cyclicCodeOfGenPoly hg_rev_dvd,
      natDegree_reverse_of_dvd_X_pow_sub_one hg]
  by_cases hk0 : n - g.natDegree = 0
  · have hbot₁ : cyclicCodeOfGenPoly n g = ⊥ :=
      Submodule.finrank_eq_zero.mp ((finrank_cyclicCodeOfGenPoly hg).trans hk0)
    have hbot₂ : cyclicCodeOfGenPoly n g.reverse = ⊥ :=
      Submodule.finrank_eq_zero.mp
        ((finrank_cyclicCodeOfGenPoly hg_rev_dvd).trans
          (by rw [natDegree_reverse_of_dvd_X_pow_sub_one hg]; exact hk0))
    rw [hbot₁, hbot₂, reindex_bot]
  · refine Submodule.eq_of_le_of_finrank_eq ?_ hdim_eq
    rw [← map_reverseWord_eq_reindex]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨f, hfdeg, rfl⟩ := (mem_cyclicCodeOfGenPoly_iff_exists_degree_lt hg).mp hv
    change reverseWord F n (polyToCodeword n (g * f)) ∈ cyclicCodeOfGenPoly n g.reverse
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_reverseWord,
      codewordToPoly_polyToCodeword_of_degree_lt (degree_mul_lt_of_dvd_X_pow_sub_one hg hfdeg),
      reflect_mul_of_natDegree_le_of_degree_lt (k := n - g.natDegree) (by omega) (Nat.sub_le _ _)
        (by omega) hfdeg,
      Nat.sub_sub_self hg_le]
    exact dvd_mul_right g.reverse _

/-- Reindexing the Euclidean dual `C.euclideanDual` of a cyclic code `C` along `Fin.revPerm` yields
`cyclicCodeOfGenPoly n (cyclicCheckPoly hC)`. -/
theorem reindex_euclideanDual_revPerm_eq_cyclicCodeOfGenPoly_checkPoly {F : Type*} [Field F]
    {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    reindex C.euclideanDual Fin.revPerm = cyclicCodeOfGenPoly n (cyclicCheckPoly hC) := by
  have hrev_dvd : (cyclicCheckPoly hC).reverse ∣ X ^ n - 1 :=
    reverse_dvd_X_pow_sub_one (checkPoly_mul_genPoly hC)
  rw [euclideanDual_eq_cyclicCodeOfGenPoly_checkPoly_reverse hC,
    reindex_cyclicCodeOfGenPoly_revPerm hrev_dvd,
    reverse_reverse_of_dvd_X_pow_sub_one' (checkPoly_dvd_X_pow_sub_one hC)]

/-- The canonical monic generator polynomial of `reindex C.euclideanDual Fin.revPerm` is
`(cyclicCheckPoly hC)`. -/
theorem genPoly_reindex_euclideanDual_revPerm {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (cyclicGenPoly (isCyclicCode_reindex_revPerm hC.euclideanDual)) = (cyclicCheckPoly hC) :=
  (genPoly_eq_iff (isCyclicCode_reindex_revPerm hC.euclideanDual)).mpr
    ⟨checkPoly_monic hC, checkPoly_dvd_X_pow_sub_one hC,
      reindex_euclideanDual_revPerm_eq_cyclicCodeOfGenPoly_checkPoly hC⟩

end WordReversal

end Coding

/-! ### Part 3: Circulant Matrix–Polynomial Multiplication Bridge -/

namespace Matrix

open Polynomial TauCeti

section CirculantPolyBridge

private lemma mk_monomial_fin_add_eq {R : Type*} [CommRing R] {k : ℕ}
    (i j : Fin k) (c : R) :
    Ideal.Quotient.mk (Ideal.span ({X ^ k - 1} : Set R[X]))
        (Polynomial.monomial ((i + j : Fin k) : ℕ) c) =
      Ideal.Quotient.mk (Ideal.span ({X ^ k - 1} : Set R[X]))
        (Polynomial.monomial ((i : ℕ) + (j : ℕ)) c) := by
  rw [Fin.val_add]
  by_cases hlt : (i : ℕ) + (j : ℕ) < k
  · rw [Nat.mod_eq_of_lt hlt]
  · have hsub_lt : (i : ℕ) + (j : ℕ) - k < k := by omega
    have hmod : ((i : ℕ) + (j : ℕ)) % k = (i : ℕ) + (j : ℕ) - k := by
      rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt), Nat.mod_eq_of_lt hsub_lt]
    rw [hmod, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-Polynomial.monomial ((i : ℕ) + (j : ℕ) - k) c, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      show Polynomial.C c * X ^ ((i : ℕ) + (j : ℕ) - k) -
          Polynomial.C c * X ^ ((i : ℕ) + (j : ℕ)) =
        Polynomial.C c * X ^ ((i : ℕ) + (j : ℕ) - k) -
          Polynomial.C c * (X ^ ((i : ℕ) + (j : ℕ) - k) * X ^ k) by
        rw [← pow_add, Nat.sub_add_cancel (Nat.not_lt.mp hlt)]]
    ring

/-- **Circulant matrix–vector multiplication as modular polynomial multiplication**: over any
commutative ring `R` (`k ≠ 0`), for `a, m : Fin k → R`, `Matrix.circulant a *ᵥ m` equals
`polyToCodeword k ((codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1))`. -/
theorem circulant_mulVec_eq_polyToCodeword_modByMonic {R : Type*} [CommRing R] {k : ℕ}
    [NeZero k] (a m : Fin k → R) :
    Matrix.circulant a *ᵥ m =
      polyToCodeword k ((codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1)) := by
  let J₀ : Ideal R[X] := Ideal.span ({X ^ k - 1} : Set R[X])
  apply (cyclicQuotLinearEquiv R k).injective
  rw [← cyclicQuotLinearEquiv_symm_apply_mk (codewordToPoly a * codewordToPoly m),
    LinearEquiv.apply_symm_apply, cyclicQuotLinearEquiv_apply]
  have hlhs : Ideal.Quotient.mk J₀ (codewordToPoly (Matrix.circulant a *ᵥ m)) =
      ∑ j : Fin k, ∑ i : Fin k,
        Ideal.Quotient.mk J₀ (Polynomial.monomial ((i + j : Fin k) : ℕ) (a i * m j)) := by
    rw [codewordToPoly_def]
    change Ideal.Quotient.mk J₀ (∑ r : Fin k, Polynomial.monomial (r : ℕ)
      (∑ j : Fin k, a (r - j) * m j)) = _
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun r ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel]
  have hrhs : Ideal.Quotient.mk J₀ (codewordToPoly a * codewordToPoly m) =
      ∑ j : Fin k, ∑ i : Fin k,
        Ideal.Quotient.mk J₀ (Polynomial.monomial ((i : ℕ) + (j : ℕ)) (a i * m j)) := by
    rw [codewordToPoly_def]
    change Ideal.Quotient.mk J₀
      ((∑ i : Fin k, Polynomial.monomial (i : ℕ) (a i)) *
        (∑ j : Fin k, Polynomial.monomial (j : ℕ) (m j))) = _
    rw [Finset.sum_mul_sum, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.monomial_mul_monomial]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ mk_monomial_fin_add_eq i j (a i * m j)

/-- **Polynomial form of circulant multiplication**: over any commutative ring `R` (`k ≠ 0`),
`codewordToPoly (Matrix.circulant a *ᵥ m) = (codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1)`.
-/
theorem codewordToPoly_circulant_mulVec {R : Type*} [CommRing R] {k : ℕ} [NeZero k]
    (a m : Fin k → R) :
    codewordToPoly (Matrix.circulant a *ᵥ m) =
      (codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1) := by
  rw [circulant_mulVec_eq_polyToCodeword_modByMonic]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmonic : (X ^ k - 1 : R[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne k)
    have hdeg : (X ^ k - 1 : R[X]).degree = (k : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos k) (1 : R)
    exact codewordToPoly_polyToCodeword_of_degree_lt
      (by simpa only [hdeg] using degree_modByMonic_lt _ hmonic)

/-- Every column of `Matrix.circulant a` has Hamming weight equal to `hammingNorm a`. -/
theorem hammingNorm_circulant_col {R : Type*} [Zero R] [DecidableEq R] {k : ℕ}
    (a : Fin k → R) (i : Fin k) :
    hammingNorm (fun r ↦ Matrix.circulant a r i) = hammingNorm a := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [← hammingDist_zero_right, ← hammingDist_zero_right]
    exact Equiv.hammingDist_comp (Equiv.subRight i) a 0

/-- Every row of `Matrix.circulant a` has Hamming weight equal to `hammingNorm a`. -/
theorem hammingNorm_circulant_row {R : Type*} [Zero R] [DecidableEq R] {k : ℕ}
    (a : Fin k → R) (i : Fin k) :
    hammingNorm (Matrix.circulant a i) = hammingNorm a := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [← hammingDist_zero_right, ← hammingDist_zero_right]
    exact Equiv.hammingDist_comp (Equiv.subLeft i) a 0

end CirculantPolyBridge

end Matrix

/-! ### Part 4: Code Rate, Relative Distance, and the Asymptotically Good Cyclic Codes Conjecture -/

namespace Coding

noncomputable section CodeRateAndRelativeDistance

/-- The **rate** `dim_F C / |ι|` of a linear code `C : LinearCode F ι` on a finite coordinate type
`ι` (equal to `0` when `ι` is empty). -/
def linearCodeRate {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) : ℝ :=
  (Module.finrank F C : ℝ) / Fintype.card ι

/-- Defining equation for `linearCodeRate`. -/
theorem linearCodeRate_def {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    linearCodeRate C = (Module.finrank F C : ℝ) / Fintype.card ι := (rfl)

/-- `linearCodeRate C` is nonnegative. -/
theorem linearCodeRate_nonneg {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    0 ≤ linearCodeRate C := by
  rw [linearCodeRate_def]; positivity

/-- `linearCodeRate C` is at most `1`. -/
theorem linearCodeRate_le_one {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    linearCodeRate C ≤ 1 := by
  rw [linearCodeRate_def]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    have hle : Module.finrank F C ≤ Fintype.card ι := by
      have h := Submodule.finrank_add_finrank_euclideanDual C; omega
    exact_mod_cast hle

@[simp]
theorem linearCodeRate_reindex {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (C : LinearCode F ι) (e : κ ≃ ι) :
    linearCodeRate (reindex C e) = linearCodeRate C := by
  rw [linearCodeRate_def, linearCodeRate_def, finrank_reindex, Fintype.card_congr e]

/-- Over a finite field `F` on a finite coordinate type `ι`, `linearCodeRate C` equals
`Real.log (Nat.card C) / (Fintype.card ι * Real.log (Fintype.card F))`. -/
theorem linearCodeRate_eq_log_natCard_div {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) :
    linearCodeRate C =
      Real.log (Nat.card C) / (Fintype.card ι * Real.log (Fintype.card F)) := by
  have hcardF : 1 < Fintype.card F := Fintype.one_lt_card
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) :=
    Real.log_pos (by exact_mod_cast hcardF)
  have hnatCard : (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ Module.finrank F C := by
    have h := Module.natCard_eq_pow_finrank (K := F) (V := C)
    rw [Nat.card_eq_fintype_card (α := F)] at h
    exact_mod_cast h
  rw [hnatCard, Real.log_pow, mul_div_mul_right _ _ hlogF_pos.ne', linearCodeRate_def]

/-- On any nonempty finite coordinate type `ι`, the rates of `C` and `C.euclideanDual` sum to `1`.
-/
theorem linearCodeRate_add_euclideanDual {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) :
    linearCodeRate C + linearCodeRate C.euclideanDual = 1 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [linearCodeRate_def, linearCodeRate_def, ← add_div, ← Nat.cast_add,
    Submodule.finrank_add_finrank_euclideanDual, div_self hpos.ne']

/-- The **relative minimum Hamming distance** `C.hammingMinDist / |ι|` of a code `C ⊆ ι → α` on a
finite coordinate type `ι` (equal to `0` when `|C| ≤ 1` or `ι` is empty). -/
def relHammingMinDist {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) : ℝ :=
  (C.hammingMinDist : ℝ) / Fintype.card ι

/-- Defining equation for `relHammingMinDist`. -/
theorem relHammingMinDist_def {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    relHammingMinDist C = (C.hammingMinDist : ℝ) / Fintype.card ι := (rfl)

private lemma relHammingMinDist_congr_decidableEq {ι α : Type*} [Fintype ι]
    (d₁ d₂ : DecidableEq α) (C : Set (ι → α)) :
    @relHammingMinDist ι α _ d₁ C = @relHammingMinDist ι α _ d₂ C := by
  have hdist : ∀ x y : ι → α,
      @hammingDist ι (fun _ ↦ α) _ (fun _ ↦ d₁) x y =
        @hammingDist ι (fun _ ↦ α) _ (fun _ ↦ d₂) x y := fun x y ↦ by
    simp only [hammingDist]
  simp only [relHammingMinDist, Set.hammingMinDist_def, hdist]

/-- `relHammingMinDist C` is nonnegative. -/
theorem relHammingMinDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    0 ≤ relHammingMinDist C := by
  rw [relHammingMinDist_def]; positivity

/-- `relHammingMinDist C` is at most `1`. -/
theorem relHammingMinDist_le_one {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    relHammingMinDist C ≤ 1 := by
  rw [relHammingMinDist_def]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast Set.hammingMinDist_le_card

@[simp]
theorem relHammingMinDist_reindex {F ι κ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    relHammingMinDist (reindex C e : Set (κ → F)) = relHammingMinDist (C : Set (ι → F)) := by
  rw [relHammingMinDist_def, relHammingMinDist_def, hammingMinDist_reindex, Fintype.card_congr e]

end CodeRateAndRelativeDistance

/-! ### Canonical Open Conjecture on Asymptotically Good Cyclic Codes -/

section AsymptoticallyGoodCyclicConjecture

/-- Predicate asserting that the field `F` admits an asymptotically good sequence of cyclic linear
codes: block lengths `n i → ∞` and cyclic codes `C i ≤ Fin (n i) → F` with rate `≥ R₀ > 0` and
relative minimum Hamming distance `≥ δ₀ > 0`. -/
def HasAsymptoticallyGoodCyclicCodes (F : Type*) [Field F] : Prop :=
  let _ : DecidableEq F := Classical.decEq F
  ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ i, IsCyclicCode (C i)) ∧
      (∃ R₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ i, R₀ ≤ linearCodeRate (C i) ∧ δ₀ ≤ relHammingMinDist (C i : Set (Fin (n i) → F)))

/-- Defining equation for `HasAsymptoticallyGoodCyclicCodes`. -/
theorem hasAsymptoticallyGoodCyclicCodes_def (F : Type*) [Field F] :
    HasAsymptoticallyGoodCyclicCodes F =
      (let _ : DecidableEq F := Classical.decEq F
      ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
          (∀ i, IsCyclicCode (C i)) ∧
          (∃ R₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
            ∀ i, R₀ ≤ linearCodeRate (C i) ∧
              δ₀ ≤ relHammingMinDist (C i : Set (Fin (n i) → F)))) := (rfl)

/-- Unfolding `HasAsymptoticallyGoodCyclicCodes` under any `[DecidableEq F]` instance. -/
theorem hasAsymptoticallyGoodCyclicCodes_iff {F : Type*} [Field F] [DecidableEq F] :
    HasAsymptoticallyGoodCyclicCodes F ↔
      ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
          (∀ i, IsCyclicCode (C i)) ∧
          (∃ R₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
            ∀ i, R₀ ≤ linearCodeRate (C i) ∧
              δ₀ ≤ relHammingMinDist (C i : Set (Fin (n i) → F))) := by
  rw [hasAsymptoticallyGoodCyclicCodes_def]
  simp_rw [relHammingMinDist_congr_decidableEq (Classical.decEq F) ‹DecidableEq F›]

/-- **Open conjecture (per-field form)**: over the field `F`, there does not exist an
asymptotically good sequence of cyclic linear codes. -/
def NoAsymptoticallyGoodCyclicCodesConjectureFor (F : Type*) [Field F] : Prop :=
  ¬ HasAsymptoticallyGoodCyclicCodes F

/-- Defining equation for `NoAsymptoticallyGoodCyclicCodesConjectureFor`. -/
theorem noAsymptoticallyGoodCyclicCodesConjectureFor_def (F : Type*) [Field F] :
    NoAsymptoticallyGoodCyclicCodesConjectureFor F = ¬ HasAsymptoticallyGoodCyclicCodes F := (rfl)

@[simp, grind =]
theorem noAsymptoticallyGoodCyclicCodesConjectureFor_iff {F : Type*} [Field F] :
    NoAsymptoticallyGoodCyclicCodesConjectureFor F ↔ ¬ HasAsymptoticallyGoodCyclicCodes F :=
  Iff.rfl

/-- **Canonical open conjecture (global finite-field form, Berman 1967; Martinez-Pérez–Willems
2006)**: over every finite field `F`, there does not exist an asymptotically good sequence of
cyclic linear codes. -/
def NoAsymptoticallyGoodCyclicCodesConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], NoAsymptoticallyGoodCyclicCodesConjectureFor F

/-- Defining equation for `NoAsymptoticallyGoodCyclicCodesConjecture`. -/
theorem noAsymptoticallyGoodCyclicCodesConjecture_def :
    NoAsymptoticallyGoodCyclicCodesConjecture =
      ∀ (F : Type) [Field F] [Fintype F], NoAsymptoticallyGoodCyclicCodesConjectureFor F := (rfl)

private noncomputable def strictMonoSeqOfInfinite {I : Set ℕ} (hI : I.Infinite) : ℕ → ℕ
  | 0 => hI.nonempty.some
  | k + 1 => (hI.exists_gt (strictMonoSeqOfInfinite hI k)).choose

private lemma strictMonoSeqOfInfinite_mem {I : Set ℕ} (hI : I.Infinite) :
    ∀ k, strictMonoSeqOfInfinite hI k ∈ I
  | 0 => hI.nonempty.some_mem
  | k + 1 => (hI.exists_gt (strictMonoSeqOfInfinite hI k)).choose_spec.1

private lemma strictMono_strictMonoSeqOfInfinite {I : Set ℕ} (hI : I.Infinite) :
    StrictMono (strictMonoSeqOfInfinite hI) :=
  strictMono_nat_of_lt_succ fun k ↦ (hI.exists_gt (strictMonoSeqOfInfinite hI k)).choose_spec.2

private lemma isCyclicCode_reindex_finCongr {F : Type*} [Field F] {k m : ℕ} (h : m = k)
    {D : LinearCode F (Fin k)} (hD : IsCyclicCode D) :
    IsCyclicCode (reindex D (finCongr h)) := by
  subst h
  simpa only [finCongr_refl, reindex_refl] using hD

/-- **Infinite-subset characterization**: `HasAsymptoticallyGoodCyclicCodes F` is equivalent to the
existence of an infinite set `I ⊆ ℕ` of block lengths and a family `C : ∀ n, LinearCode F (Fin n)`
whose restrictions to `I` are cyclic with uniformly positive rate and relative minimum distance. -/
theorem hasAsymptoticallyGoodCyclicCodes_iff_exists_infinite_set {F : Type*} [Field F]
    [DecidableEq F] :
    HasAsymptoticallyGoodCyclicCodes F ↔
      ∃ (I : Set ℕ), I.Infinite ∧
        ∃ (C : ∀ n, LinearCode F (Fin n)) (R₀ δ₀ : ℝ),
          0 < R₀ ∧ 0 < δ₀ ∧
            ∀ n ∈ I, IsCyclicCode (C n) ∧ R₀ ≤ linearCodeRate (C n) ∧
              δ₀ ≤ relHammingMinDist (C n : Set (Fin n → F)) := by
  rw [hasAsymptoticallyGoodCyclicCodes_iff]
  constructor
  · rintro ⟨n, C, hn, hcyc, R₀, hR₀, δ₀, hδ₀, hbds⟩
    have hInf : (Set.range n).Infinite := fun hfin ↦ by
      obtain ⟨M, hM⟩ := hfin.bddAbove
      obtain ⟨i, hi⟩ := (Filter.tendsto_atTop.mp hn (M + 1)).exists
      have hle : n i ≤ M := hM ⟨i, rfl⟩
      omega
    classical
    let C' : ∀ m : ℕ, LinearCode F (Fin m) := fun m ↦
      if hm : m ∈ Set.range n then reindex (C hm.choose) (finCongr hm.choose_spec.symm) else ⊥
    refine ⟨Set.range n, hInf, C', R₀, δ₀, hR₀, hδ₀, fun m hm ↦ ?_⟩
    simp only [C', hm, ↓reduceDIte, linearCodeRate_reindex, relHammingMinDist_reindex]
    exact ⟨isCyclicCode_reindex_finCongr hm.choose_spec.symm (hcyc hm.choose),
      (hbds hm.choose).1, (hbds hm.choose).2⟩
  · rintro ⟨I, hI, C, R₀, δ₀, hR₀, hδ₀, hbds⟩
    let s := strictMonoSeqOfInfinite hI
    refine ⟨s, fun i ↦ C (s i), (strictMono_strictMonoSeqOfInfinite hI).tendsto_atTop,
      fun i ↦ (hbds (s i) (strictMonoSeqOfInfinite_mem hI i)).1, R₀, hR₀, δ₀, hδ₀, fun i ↦ ?_⟩
    exact ⟨(hbds (s i) (strictMonoSeqOfInfinite_mem hI i)).2.1,
      (hbds (s i) (strictMonoSeqOfInfinite_mem hI i)).2.2⟩

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private def wordRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) (ι : Type*) :
    (ι → F₁) ≃ₛₗ[(e : F₁ →+* F₂)] (ι → F₂) where
  toFun v j := e (v j)
  invFun w j := e.symm (w j)
  left_inv v := funext fun j ↦ e.symm_apply_apply (v j)
  right_inv w := funext fun j ↦ e.apply_symm_apply (w j)
  map_add' u v := funext fun j ↦ map_add e (u j) (v j)
  map_smul' a v := funext fun j ↦ map_mul e a (v j)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private lemma transport_code_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [DecidableEq F₁] [DecidableEq F₂] (e : F₁ ≃+* F₂) {n : ℕ} (C : LinearCode F₁ (Fin n)) :
    let C₂ : LinearCode F₂ (Fin n) := C.map (wordRingEquiv e (Fin n)).toLinearMap
    (IsCyclicCode C → IsCyclicCode C₂) ∧
      linearCodeRate C₂ = linearCodeRate C ∧
      relHammingMinDist (C₂ : Set (Fin n → F₂)) = relHammingMinDist (C : Set (Fin n → F₁)) := by
  intro C₂
  refine ⟨fun hC ↦ ?_, ?_, ?_⟩
  · rw [isCyclicCode_iff]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨cyclicShift F₁ n v, hC v hv, rfl⟩
  · rw [linearCodeRate_def, linearCodeRate_def]
    congr 2
    let eqv : C ≃ₛₗ[(e : F₁ →+* F₂)] C₂ := (wordRingEquiv e (Fin n)).ofSubmodules C C₂ rfl
    let b := Module.finBasis F₁ C
    let ψ : C₂ ≃ₗ[F₂] (Fin (Module.finrank F₁ C) → F₂) :=
      { toFun := fun y j ↦ e (b.equivFun (eqv.symm y) j)
        invFun := fun g ↦ eqv (b.equivFun.symm (fun j ↦ e.symm (g j)))
        left_inv := fun y ↦ by simp
        right_inv := fun g ↦ by
          simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply]
        map_add' := fun x y ↦ funext fun j ↦ by simp [map_add]
        map_smul' := fun c y ↦ funext fun j ↦ by
          simp [eqv.symm.map_smulₛₗ, map_mul] }
    rw [ψ.finrank_eq, Module.finrank_fin_fun]
  · rw [relHammingMinDist_def, relHammingMinDist_def]
    congr 2
    change (wordRingEquiv e (Fin n) '' (C : Set (Fin n → F₁))).hammingMinDist = _
    exact Set.hammingMinDist_image _ fun x _ y _ _ ↦
      hammingDist_comp (fun _ ↦ e) (fun _ ↦ e.injective)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private lemma hasAsymptoticallyGoodCyclicCodes_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (h : HasAsymptoticallyGoodCyclicCodes F₁) :
    HasAsymptoticallyGoodCyclicCodes F₂ := by
  classical
  rw [hasAsymptoticallyGoodCyclicCodes_iff] at h ⊢
  obtain ⟨n, C, hn, hcyc, R₀, hR₀, δ₀, hδ₀, hbds⟩ := h
  refine ⟨n, fun i ↦ (C i).map (wordRingEquiv e (Fin (n i))).toLinearMap, hn,
    fun i ↦ (transport_code_ringEquiv e (C i)).1 (hcyc i), R₀, hR₀, δ₀, hδ₀, fun i ↦ ?_⟩
  rw [(transport_code_ringEquiv e (C i)).2.1, (transport_code_ringEquiv e (C i)).2.2]
  exact hbds i

/-- **Ring-isomorphism invariance**: if `F₁ ≃+* F₂`, then `HasAsymptoticallyGoodCyclicCodes F₁`
holds if and only if `HasAsymptoticallyGoodCyclicCodes F₂` holds. -/
theorem hasAsymptoticallyGoodCyclicCodes_iff_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) :
    HasAsymptoticallyGoodCyclicCodes F₁ ↔ HasAsymptoticallyGoodCyclicCodes F₂ :=
  ⟨hasAsymptoticallyGoodCyclicCodes_of_ringEquiv e,
    hasAsymptoticallyGoodCyclicCodes_of_ringEquiv e.symm⟩

/-- Ring-isomorphism invariance of `NoAsymptoticallyGoodCyclicCodesConjectureFor`. -/
theorem noAsymptoticallyGoodCyclicCodesConjectureFor_iff_of_ringEquiv {F₁ F₂ : Type*}
    [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) :
    NoAsymptoticallyGoodCyclicCodesConjectureFor F₁ ↔
      NoAsymptoticallyGoodCyclicCodesConjectureFor F₂ :=
  not_congr (hasAsymptoticallyGoodCyclicCodes_iff_of_ringEquiv e)

/-! ### Conditional Dual-Distance Consequences -/

/-- **Conditional nonexistence of cyclic families with positive primal and dual relative distances
(sequence form)**: assuming `NoAsymptoticallyGoodCyclicCodesConjectureFor F`, there is no sequence
`n : ℕ → ℕ` with `Tendsto n atTop atTop` and cyclic codes `C i ≤ Fin (n i) → F` having both
`δ₁ ≤ relHammingMinDist (C i)` and `δ₂ ≤ relHammingMinDist (C i).euclideanDual` for `δ₁, δ₂ > 0`.
-/
theorem not_exists_tendsto_isCyclicCode_pos_relHammingMinDist_and_dual {F : Type*} [Field F]
    [DecidableEq F] (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F) :
    ¬ ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (n i))),
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
        (∀ i, IsCyclicCode (C i)) ∧
        (∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
          ∀ i, δ₁ ≤ relHammingMinDist (C i : Set (Fin (n i) → F)) ∧
            δ₂ ≤ relHammingMinDist ((C i).euclideanDual : Set (Fin (n i) → F))) := by
  rintro ⟨n, C, hn, hcyc, δ₁, hδ₁, δ₂, hδ₂, hbds⟩
  apply hConj
  rw [hasAsymptoticallyGoodCyclicCodes_iff]
  classical
  let D : ∀ i, LinearCode F (Fin (n i)) := fun i ↦
    if (1 / 2 : ℝ) ≤ linearCodeRate (C i) then C i else (C i).euclideanDual
  refine ⟨n, D, hn, fun i ↦ ?_, 1 / 2, by norm_num, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i ↦ ?_⟩
  · dsimp only [D]
    split_ifs
    · exact hcyc i
    · exact (hcyc i).euclideanDual
  · have hni_pos : 0 < n i := by
      by_contra h0
      have hni0 : (n i : ℝ) = 0 := by exact_mod_cast (by omega : n i = 0)
      have hrel0 : relHammingMinDist (C i : Set (Fin (n i) → F)) = 0 := by
        rw [relHammingMinDist_def, Fintype.card_fin, hni0, div_zero]
      linarith [(hbds i).1]
    have _ : Nonempty (Fin (n i)) := ⟨⟨0, hni_pos⟩⟩
    have hsum := linearCodeRate_add_euclideanDual (C i)
    dsimp only [D]
    split_ifs with hrate
    · exact ⟨hrate, (min_le_left δ₁ δ₂).trans (hbds i).1⟩
    · exact ⟨by linarith, (min_le_right δ₁ δ₂).trans (hbds i).2⟩

/-- **Conditional nonexistence of cyclic families with positive primal and dual relative distances
(infinite-set form)**: assuming `NoAsymptoticallyGoodCyclicCodesConjectureFor F`, there is no
infinite set `I ⊆ ℕ` of block lengths supporting cyclic codes `C n ≤ Fin n → F` with uniformly
positive primal and dual relative distances. -/
theorem not_exists_infinite_isCyclicCode_pos_relHammingMinDist_and_dual {F : Type*} [Field F]
    [DecidableEq F] (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F) :
    ¬ ∃ (I : Set ℕ), I.Infinite ∧
      ∃ (C : ∀ n, LinearCode F (Fin n)) (δ₁ δ₂ : ℝ),
        0 < δ₁ ∧ 0 < δ₂ ∧
          ∀ n ∈ I, IsCyclicCode (C n) ∧
            δ₁ ≤ relHammingMinDist (C n : Set (Fin n → F)) ∧
            δ₂ ≤ relHammingMinDist ((C n).euclideanDual : Set (Fin n → F)) := by
  rintro ⟨I, hI, C, δ₁, δ₂, hδ₁, hδ₂, hbds⟩
  let s := strictMonoSeqOfInfinite hI
  exact not_exists_tendsto_isCyclicCode_pos_relHammingMinDist_and_dual hConj
    ⟨s, fun i ↦ C (s i), (strictMono_strictMonoSeqOfInfinite hI).tendsto_atTop,
      fun i ↦ (hbds (s i) (strictMonoSeqOfInfinite_mem hI i)).1, δ₁, hδ₁, δ₂, hδ₂,
      fun i ↦ ⟨(hbds (s i) (strictMonoSeqOfInfinite_mem hI i)).2.1,
        (hbds (s i) (strictMonoSeqOfInfinite_mem hI i)).2.2⟩⟩

/-- **Conditional dual-distance sublinearity (`=o[Filter.atTop]`)**: assuming
`NoAsymptoticallyGoodCyclicCodesConjectureFor F`, for every sequence `n : ℕ → ℕ` with
`Tendsto n atTop atTop` and any cyclic codes `C i : LinearCode F (Fin (n i))`,
`min (C i).hammingMinDist (C i).euclideanDual.hammingMinDist = o(n i)` as `i → ∞`. -/
theorem min_hammingMinDist_euclideanDual_isLittleO_of_noAsymptoticallyGoodCyclicCodes
    {F : Type*} [Field F] [DecidableEq F]
    (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F)
    {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {C : ∀ i, LinearCode F (Fin (n i))} (hC : ∀ i, IsCyclicCode (C i)) :
    (fun i ↦ (min (C i : Set (Fin (n i) → F)).hammingMinDist
        ((C i).euclideanDual : Set (Fin (n i) → F)).hammingMinDist : ℝ))
      =o[Filter.atTop] (fun i ↦ (n i : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_contra hnot
  let S : Set ℕ := {i | ε * (n i : ℝ) <
    min ((C i : Set (Fin (n i) → F)).hammingMinDist : ℝ)
      (((C i).euclideanDual : Set (Fin (n i) → F)).hammingMinDist : ℝ)}
  have hS : S.Infinite := Set.infinite_iff_exists_gt.mpr fun N ↦ by
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    obtain ⟨i, hiN, hgt⟩ := hnot (N + 1)
    have hnn : (0 : ℝ) ≤
        min ((C i : Set (Fin (n i) → F)).hammingMinDist : ℝ)
          (((C i).euclideanDual : Set (Fin (n i) → F)).hammingMinDist : ℝ) :=
      le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hgt
    exact ⟨i, hgt, by omega⟩
  let φ := strictMonoSeqOfInfinite hS
  refine not_exists_tendsto_isCyclicCode_pos_relHammingMinDist_and_dual hConj
    ⟨n ∘ φ, fun k ↦ C (φ k), hn.comp (strictMono_strictMonoSeqOfInfinite hS).tendsto_atTop,
      fun k ↦ hC (φ k), ε, hε, ε, hε, fun k ↦ ?_⟩
  have hk : φ k ∈ S := strictMonoSeqOfInfinite_mem hS k
  change ε * (n (φ k) : ℝ) < _ at hk
  have hpos_min : (0 : ℝ) <
      min ((C (φ k) : Set (Fin (n (φ k)) → F)).hammingMinDist : ℝ)
        (((C (φ k)).euclideanDual : Set (Fin (n (φ k)) → F)).hammingMinDist : ℝ) :=
    lt_of_le_of_lt (by positivity) hk
  have hn_pos : (0 : ℝ) < (n (φ k) : ℝ) := by
    by_contra hle
    have hn0 : n (φ k) = 0 := by
      have h0 : (n (φ k) : ℝ) ≤ 0 := not_lt.mp hle
      exact_mod_cast le_antisymm (by exact_mod_cast h0) (Nat.zero_le _)
    have hd0 : (C (φ k) : Set (Fin (n (φ k)) → F)).hammingMinDist = 0 :=
      Nat.eq_zero_of_le_zero (Set.hammingMinDist_le_card.trans_eq (by rw [Fintype.card_fin, hn0]))
    simp [hd0] at hpos_min
  rw [lt_min_iff] at hk
  rw [relHammingMinDist_def, relHammingMinDist_def, Fintype.card_fin]
  exact ⟨(le_div_iff₀ hn_pos).mpr hk.1.le, (le_div_iff₀ hn_pos).mpr hk.2.le⟩

/-- **Conditional dual-distance sublinearity along `n = id`**: assuming
`NoAsymptoticallyGoodCyclicCodesConjectureFor F`, for any cyclic codes `C n : LinearCode F (Fin n)`,
`min (C n).hammingMinDist (C n).euclideanDual.hammingMinDist = o(n)` as `n → ∞`. -/
theorem min_hammingMinDist_euclideanDual_isLittleO_id_of_noAsymptoticallyGoodCyclicCodes
    {F : Type*} [Field F] [DecidableEq F]
    (hConj : NoAsymptoticallyGoodCyclicCodesConjectureFor F)
    {C : ∀ n, LinearCode F (Fin n)} (hC : ∀ n, IsCyclicCode (C n)) :
    (fun n ↦ (min (C n : Set (Fin n → F)).hammingMinDist
        ((C n).euclideanDual : Set (Fin n → F)).hammingMinDist : ℝ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  min_hammingMinDist_euclideanDual_isLittleO_of_noAsymptoticallyGoodCyclicCodes hConj
    Filter.tendsto_id hC

end AsymptoticallyGoodCyclicConjecture

/-! ### Concrete `[Nontrivial]` Witnesses over `ZMod 2` -/

section ConcreteWitnesses

local instance instFactPrimeTwoCyclicGen : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod_two_hamming7_factor :
    (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 2 + X + 1) = X ^ 7 - 1 := by
  have hchar : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hneg1 : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← map_one Polynomial.C, ← map_neg, show (-1 : ZMod 2) = 1 by decide]
  calc
    (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 2 + X + 1)
        = X ^ 7 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1 := by ring
    _ = X ^ 7 + 1 := by rw [hchar]; ring
    _ = X ^ 7 - 1 := by rw [sub_eq_add_neg, hneg1]

private lemma monic_X_cubed_add_X_add_one : (X ^ 3 + X + 1 : (ZMod 2)[X]).Monic := by
  have hdeg1 : (X + 1 : (ZMod 2)[X]).degree < (X ^ 3 : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le X 1).trans_lt (by simp)
  rw [add_assoc]
  exact (monic_X_pow 3).add_of_left hdeg1

/-- **Concrete `[7, 4, 3]` binary cyclic Hamming witness**: for `g = X ^ 3 + X + 1 ∈ (ZMod 2)[X]`
at block length `n = 7`, `C = cyclicCodeOfGenPoly 7 g` is a cyclic code with canonical generator
`g`, check polynomial `X ^ 4 + X ^ 2 + X + 1`, rate `4 / 7`, and relative minimum distance `3 / 7`.
-/
theorem cyclicHammingSeven_witness_zmod_two :
    let g : (ZMod 2)[X] := X ^ 3 + X + 1
    let C : LinearCode (ZMod 2) (Fin 7) := cyclicCodeOfGenPoly 7 g
    ∃ hC : IsCyclicCode C,
      (cyclicGenPoly hC) = g ∧
        (cyclicCheckPoly hC) = X ^ 4 + X ^ 2 + X + 1 ∧
        linearCodeRate C = 4 / 7 ∧
        relHammingMinDist (C : Set (Fin 7 → ZMod 2)) = 3 / 7 := by
  intro g C
  have hg_dvd : g ∣ (X ^ 7 - 1 : (ZMod 2)[X]) :=
    ⟨X ^ 4 + X ^ 2 + X + 1, zmod_two_hamming7_factor.symm⟩
  have hC : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hgen : cyclicGenPoly hC = g :=
    genPoly_cyclicCodeOfGenPoly monic_X_cubed_add_X_add_one hg_dvd hC
  have hcheck : (cyclicCheckPoly hC) = X ^ 4 + X ^ 2 + X + 1 := by
    have hmul := genPoly_mul_checkPoly hC
    rw [hgen, ← zmod_two_hamming7_factor] at hmul
    exact mul_left_cancel₀ monic_X_cubed_add_X_add_one.ne_zero hmul
  have hg_deg : g.natDegree = 3 := by
    have hdeg1 : (X + 1 : (ZMod 2)[X]).degree < (X ^ 3 : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_add_le X 1).trans_lt (by simp)
    rw [show g = X ^ 3 + (X + 1) by dsimp [g]; ring,
      Polynomial.natDegree_add_eq_left_of_degree_lt hdeg1, Polynomial.natDegree_X_pow]
  have hdim : Module.finrank (ZMod 2) C = 4 := by
    rw [finrank_cyclicCodeOfGenPoly hg_dvd, hg_deg]
  have hrate : linearCodeRate C = 4 / 7 := by
    rw [linearCodeRate_def, hdim, Fintype.card_fin]; norm_num
  have hdist : (C : Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
    have hv₀_deg : (g : (ZMod 2)[X]).degree < (7 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree monic_X_cubed_add_X_add_one.ne_zero, hg_deg]
      exact Nat.cast_lt.mpr (by decide)
    have hv₀_mem : polyToCodeword 7 g ∈ C :=
      polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hv₀_deg dvd_rfl
    have hv₀_eq : polyToCodeword 7 g = (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) := by
      ext i
      fin_cases i <;> simp [g, polyToCodeword_apply, Polynomial.coeff_one, Polynomial.coeff_X]
    have hv₀_ne : (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) ≠ 0 := by decide
    have hC_ne_bot : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hv₀_ne ((AddSubgroup.mem_bot.mp (hbot ▸ (hv₀_eq ▸ hv₀_mem))))
    refine le_antisymm ?_ ?_
    · exact (Set.hammingMinDist_le_hammingNorm C.zero_mem (hv₀_eq ▸ hv₀_mem) hv₀_ne).trans_eq
        (by decide)
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
      intro v hv hv0
      obtain ⟨f, hfdeg, rfl⟩ :=
        (mem_cyclicCodeOfGenPoly_iff_exists_degree_lt hg_dvd).mp (show v ∈ C from hv)
      rw [hg_deg] at hfdeg
      have hf_eq : f = codewordToPoly (polyToCodeword 4 f) :=
        (codewordToPoly_polyToCodeword_of_degree_lt (by simpa using hfdeg)).symm
      set a : Fin 4 → ZMod 2 := polyToCodeword 4 f
      have ha0 : a ≠ 0 := fun h0 ↦ hv0 (by rw [hf_eq, h0, map_zero, mul_zero, map_zero])
      have hexp : polyToCodeword 7 (g * f) =
          fun i : Fin 7 ↦
            a 0 * (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) i +
            a 1 * (![0, 1, 1, 0, 1, 0, 0] : Fin 7 → ZMod 2) i +
            a 2 * (![0, 0, 1, 1, 0, 1, 0] : Fin 7 → ZMod 2) i +
            a 3 * (![0, 0, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) i := by
        rw [hf_eq]
        have hg_mon : g = Polynomial.monomial 3 1 + Polynomial.monomial 1 1 +
            Polynomial.monomial 0 1 := by
          simp [g, ← C_mul_X_pow_eq_monomial]
        have hf_sum : codewordToPoly a =
            Polynomial.monomial 0 (a 0) + Polynomial.monomial 1 (a 1) +
              Polynomial.monomial 2 (a 2) + Polynomial.monomial 3 (a 3) := by
          rw [codewordToPoly_def]
          change (∑ j : Fin 4, Polynomial.monomial (j : ℕ) (a j)) = _
          rw [Fin.sum_univ_four]
          rfl
        ext i
        rw [polyToCodeword_apply, hg_mon, hf_sum]
        fin_cases i <;>
          simp [add_mul, mul_add, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]
      have hwt : ∀ b : Fin 4 → ZMod 2, b ≠ 0 →
          3 ≤ hammingNorm (fun i : Fin 7 ↦
            b 0 * (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) i +
            b 1 * (![0, 1, 1, 0, 1, 0, 0] : Fin 7 → ZMod 2) i +
            b 2 * (![0, 0, 1, 1, 0, 1, 0] : Fin 7 → ZMod 2) i +
            b 3 * (![0, 0, 0, 1, 1, 0, 1] : Fin 7 → ZMod 2) i) := by decide
      rw [hexp]
      exact hwt a ha0
  refine ⟨hC, hgen, hcheck, hrate, ?_⟩
  rw [relHammingMinDist_def, hdist, Fintype.card_fin]; norm_num

/-- **Bounded-length hypothesis sharpness**: at constant block length `n i = 3` (dropping
`Tendsto n atTop atTop`), `C i = singleParityCheckCode (ZMod 2) (Fin 3)` is cyclic for every `i`
with constant positive rate `2 / 3`, constant positive relative distance `2 / 3`, and constant
positive dual relative distance `1`. -/
theorem exists_bounded_length_isCyclicCode_pos_rate_dist_dual_zmod_two :
    ∃ (n : ℕ → ℕ) (C : ∀ i, LinearCode (ZMod 2) (Fin (n i))),
      ¬ Filter.Tendsto n Filter.atTop Filter.atTop ∧
        (∀ i, IsCyclicCode (C i)) ∧
        (∀ i, linearCodeRate (F := ZMod 2) (C i) = 2 / 3 ∧
          relHammingMinDist (C i : Set (Fin (n i) → ZMod 2)) = 2 / 3 ∧
          relHammingMinDist
            ((C i).euclideanDual : Set (Fin (n i) → ZMod 2)) = 1) := by
  refine ⟨fun _ ↦ 3, fun _ ↦ singleParityCheckCode (ZMod 2) (Fin 3), ?_,
    fun _ ↦ isCyclicCode_singleParityCheckCode 3, fun _ ↦ ?_⟩
  · intro htend
    obtain ⟨i, hi⟩ := (Filter.tendsto_atTop.mp htend 4).exists
    omega
  · have hdim : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
      rw [← cyclicCodeOfGenPoly_X_sub_one 3]
      have hdvd : (X - 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := by
        rw [← C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
      rw [finrank_cyclicCodeOfGenPoly hdvd, ← C_1, Polynomial.natDegree_X_sub_C]
    have hdist :
        (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
      hammingMinDist_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by decide)
    have hdual :
        ((singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual :
          Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
      rw [euclideanDual_singleParityCheckCode, hammingMinDist_repetitionCode, Fintype.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rw [linearCodeRate_def, hdim, Fintype.card_fin]; norm_num
    · rw [relHammingMinDist_def, hdist, Fintype.card_fin]; norm_num
    · rw [relHammingMinDist_def, hdual, Fintype.card_fin]; norm_num

end ConcreteWitnesses

end Coding

