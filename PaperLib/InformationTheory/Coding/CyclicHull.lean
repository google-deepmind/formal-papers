module

public import PaperLib.FieldTheory.Finite.CyclotomicCoset
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.Coding.GaloisCyclic
public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.SmallHull
public import PaperLib.InformationTheory.Coding.TwistedReedSolomon.Basic

import Mathlib.FieldTheory.Finite.Trace

/-!
# Euclidean Hull, Basic Dual Zeros, LCP, and Trace Representations of Cyclic Codes

Algebraic and finite-field theory of the Euclidean hull (`Submodule.euclideanHull`,
`Submodule.hullDim`), one-dimensional hull (`Submodule.IsOneDimHull`), linear complementary pairs
(`PaperLib.Submodule.IsLCP`), basic dual zero sets, and separable trace representations of cyclic
linear codes over finite fields, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.monicLcm`: normalized monic least common multiple in `F[X]`.
* `PaperLib.InformationTheory.genPoly`, `PaperLib.InformationTheory.parityCheckPoly`: canonical
  monic generator and parity-check polynomials of a cyclic code.
* `PaperLib.InformationTheory.basicDualZeroLeaders`, `PaperLib.InformationTheory.basicDualZero`:
  basic dual zero cyclotomic leaders and basic dual zero set of a cyclic code.

## Main results

* `PaperLib.Submodule.hull_eq_euclideanHull`, `PaperLib.Submodule.isOneDimHull_iff_hullDim_eq_one`,
  `PaperLib.Polynomial.reciprocal_eq_galoisReciprocal`,
  `PaperLib.Polynomial.isNormSelfReciprocal_iff_isGaloisSelfReciprocal`,
  `PaperLib.Polynomial.monicLcm_eq_lcm`, `PaperLib.Polynomial.monicLcm_monic`,
  `PaperLib.Polynomial.monicLcm_dvd_iff`, `PaperLib.Polynomial.irreducible_dvd_monicLcm_iff`.
* `PaperLib.InformationTheory.cyclicCodeOfGenPoly_genPoly`,
  `PaperLib.InformationTheory.genPoly_mul_parityCheckPoly`,
  `PaperLib.InformationTheory.genPoly_euclideanDual`, `PaperLib.InformationTheory.isCyclicCode_inf`,
  `PaperLib.InformationTheory.cyclicCodeOfGenPoly_inf_monic`,
  `PaperLib.InformationTheory.genPoly_inf`, `PaperLib.InformationTheory.genPoly_euclideanHull`,
  `PaperLib.InformationTheory.genPoly_mul_of_isLCP`.
* `PaperLib.InformationTheory.reciprocal_parityCheckPoly_eq_prod_minpoly`,
  `PaperLib.InformationTheory.finrank_eq_sum_card_basicDualZeroLeaders`,
  `PaperLib.InformationTheory.basicDualZeroLeaders_inf`,
  `PaperLib.InformationTheory.basicDualZero_inf`,
  `PaperLib.InformationTheory.finrank_inf_eq_sum_card`,
  `PaperLib.InformationTheory.basicDualZeroLeaders_euclideanHull`,
  `PaperLib.InformationTheory.hullDim_eq_sum_card`,
  `PaperLib.InformationTheory.isLCD_iff_forall_oppositeLeader_mem`,
  `PaperLib.InformationTheory.isLCD_of_forall_cyclotomicCoset_neg_eq`,
  `PaperLib.InformationTheory.hullDim_eq_one_iff`,
  `PaperLib.InformationTheory.isOneDimHull_iff_of_isCyclicCode`,
  `PaperLib.InformationTheory.not_hullDim_eq_one_of_card_eq_two`,
  `PaperLib.InformationTheory.not_hullDim_eq_one_of_card_eq_three`,
  `PaperLib.InformationTheory.not_isOneDimHull_of_card_eq_two`,
  `PaperLib.InformationTheory.not_isOneDimHull_of_card_eq_three`,
  `PaperLib.InformationTheory.isLCP_iff_basicDualZeroLeaders`,
  `PaperLib.InformationTheory.isLCP_iff_basicDualZero_eq_sdiff`.
* `PaperLib.InformationTheory.cyclicCode_eq_iSup_cyclicEvalCode_trace`,
  `PaperLib.InformationTheory.mem_cyclicCode_iff_exists_trace_sum`,
  `PaperLib.InformationTheory.linearIndependent_trace_normal_pair`,
  `PaperLib.InformationTheory.isLCP_cyclicCodeOfGenPoly_zmod_two_fin_three`,
  `PaperLib.InformationTheory.exists_isOneDimHull_cyclicCode_galoisField_two_two`,
  `PaperLib.InformationTheory.not_exists_isOneDimHull_cyclicCode_zmod_two_fin_three`.

## References

* M. Borello, J. de la Cruz, and W. M. Willems, "A note on linear complementary pairs of group
  codes", *Discrete Math.* 343 (2020), no. 8, 111905, doi:10.1016/j.disc.2020.111905.
* C. Carlet and S. Guilley, "Complementary dual codes for counter-measures to side-channel
  attacks", *Adv. Math. Commun.* 10 (2016), no. 1, 131–150, doi:10.3934/amc.2016.10.131.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3, doi:10.1016/s0924-6509(08)x7030-8.
* N. Sendrier, "On the Dimension of the Hull", *SIAM J. Discrete Math.* 10 (1997), no. 2,
  282–293, doi:10.1137/s0895480195294027.
* L. Sok, "On Linear Codes With One-Dimensional Euclidean Hull and Their Applications to EAQECCs",
  *IEEE Trans. Inform. Theory* (2022), doi:10.1109/tit.2022.3152580.
* Zohreh Aliabadi, Tekgül Kalaycı, *A note on the hull and linear complementary pair of cyclic
  codes*, arXiv:2304.12229 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial TauCeti

/-! ### 1. Hull Bridges and Monic Least Common Multiples -/

namespace PaperLib.Submodule

section HullBridges

/-- Over any commutative semiring `R` and finite index set `ι`, `Submodule.hull C` coincides
with `Submodule.euclideanHull C`. -/
theorem hull_eq_euclideanHull {R ι : Type*} [CommSemiring R] [Fintype ι]
    (C : _root_.Submodule R (ι → R)) :
    C.hull = C.euclideanHull := by
  rw [_root_.Submodule.hull_def, _root_.Submodule.euclideanHull_def]

/-- Over a field `K` and finite index set `ι`, `Submodule.IsOneDimHull C` holds if and only if
`C.hullDim = 1`. -/
theorem isOneDimHull_iff_hullDim_eq_one {K ι : Type*} [Field K] [Fintype ι]
    {C : _root_.Submodule K (ι → K)} :
    C.IsOneDimHull ↔ C.hullDim = 1 := by
  rw [_root_.Submodule.isOneDimHull_def, _root_.Submodule.hullDim_def, hull_eq_euclideanHull]

end HullBridges

end PaperLib.Submodule

namespace PaperLib.Polynomial

section MonicLcm

variable {F : Type*} [Field F]

/-- Over a field `F`, `Polynomial.reciprocal` coincides with
`Polynomial.galoisReciprocal (RingEquiv.refl F)`. -/
theorem reciprocal_eq_galoisReciprocal (f : F[X]) :
    f.reciprocal = f.galoisReciprocal (RingEquiv.refl F) := by
  simp [_root_.Polynomial.reciprocal_def, _root_.Polynomial.galoisReciprocal_def]

/-- Over a field `F`, `Polynomial.IsNormSelfReciprocal` coincides with
`Polynomial.IsGaloisSelfReciprocal (RingEquiv.refl F)`. -/
theorem isNormSelfReciprocal_iff_isGaloisSelfReciprocal (f : F[X]) :
    f.IsNormSelfReciprocal ↔ f.IsGaloisSelfReciprocal (RingEquiv.refl F) := by
  rw [_root_.Polynomial.isNormSelfReciprocal_iff, _root_.Polynomial.isGaloisSelfReciprocal_iff,
    reciprocal_eq_galoisReciprocal]
  refine ⟨fun ⟨hc0, heq⟩ ↦ ⟨?_, hc0, heq⟩, fun ⟨_, hc0, heq⟩ ↦ ⟨hc0, heq⟩⟩
  rw [← heq]
  exact _root_.Polynomial.monic_galoisReciprocal (RingEquiv.refl F) hc0

/-- Monic least common multiple `NormalizedGCDMonoid.lcm f g` of two polynomials over a field
`F`. -/
noncomputable def monicLcm (f g : F[X]) : F[X] :=
  let _ := Classical.decEq F
  lcm f g

/-- Defining equation for `PaperLib.Polynomial.monicLcm`. -/
theorem monicLcm_def (f g : F[X]) :
    monicLcm f g =
      let _ := Classical.decEq F
      lcm f g := by rfl

/-- Divisibility by `PaperLib.Polynomial.monicLcm f g` is equivalent to divisibility by both `f` and
`g`. -/
theorem monicLcm_dvd_iff {f g h : F[X]} : monicLcm f g ∣ h ↔ f ∣ h ∧ g ∣ h := by
  let _ := Classical.decEq F
  exact lcm_dvd_iff

private lemma monic_lcm_of_ne_zero [instDec : DecidableEq F] {f g : F[X]} (hf : f ≠ 0)
    (hg : g ≠ 0) : (lcm f g).Monic := by
  rw [← _root_.normalize_lcm]
  refine _root_.Polynomial.monic_normalize fun h0 ↦ mul_ne_zero hf hg (zero_dvd_iff.mp ?_)
  exact h0 ▸ lcm_dvd (dvd_mul_right f g) (dvd_mul_left g f)

/-- The monic least common multiple of two nonzero polynomials over a field is monic. -/
theorem monicLcm_monic {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) : (monicLcm f g).Monic :=
  monic_lcm_of_ne_zero (instDec := Classical.decEq F) hf hg

/-- Over a field with decidable equality, `PaperLib.Polynomial.monicLcm` coincides with
`NormalizedGCDMonoid.lcm`. -/
@[simp]
theorem monicLcm_eq_lcm [DecidableEq F] (f g : F[X]) : monicLcm f g = lcm f g := by
  by_cases hf : f = 0
  · subst hf
    have hz : monicLcm (0 : F[X]) g = 0 :=
      zero_dvd_iff.mp ((monicLcm_dvd_iff (h := monicLcm (0 : F[X]) g)).mp dvd_rfl).1
    rw [hz, lcm_zero_left]
  by_cases hg : g = 0
  · subst hg
    have hz : monicLcm f (0 : F[X]) = 0 :=
      zero_dvd_iff.mp ((monicLcm_dvd_iff (h := monicLcm f (0 : F[X]))).mp dvd_rfl).2
    rw [hz, lcm_zero_right]
  exact _root_.Polynomial.eq_of_monic_of_associated (monicLcm_monic hf hg)
    (monic_lcm_of_ne_zero hf hg)
    (associated_of_dvd_dvd (monicLcm_dvd_iff.mpr ⟨dvd_lcm_left f g, dvd_lcm_right f g⟩)
      (lcm_dvd (monicLcm_dvd_iff.mp dvd_rfl).1 (monicLcm_dvd_iff.mp dvd_rfl).2))

/-- An irreducible polynomial divides `PaperLib.Polynomial.monicLcm g₁ g₂` iff it divides `g₁` or
`g₂`. -/
theorem irreducible_dvd_monicLcm_iff {p g₁ g₂ : F[X]} (hp : Irreducible p) :
    p ∣ monicLcm g₁ g₂ ↔ p ∣ g₁ ∨ p ∣ g₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact hp.prime.dvd_mul.mp
      (h.trans (monicLcm_dvd_iff.mpr ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩))
  · rintro (h1 | h2)
    · exact h1.trans (monicLcm_dvd_iff.mp dvd_rfl).1
    · exact h2.trans (monicLcm_dvd_iff.mp dvd_rfl).2

end MonicLcm

end PaperLib.Polynomial

/-! ### 2. Canonical Generator & Parity-Check Polynomials and Intersections -/

namespace PaperLib.InformationTheory

open _root_.InformationTheory

section GeneratorPolynomialTheory

variable {F : Type*} [Field F]

/-- Over a field `F`, the intersection of two generator-polynomial cyclic codes is generated by
`PaperLib.Polynomial.monicLcm g₁ g₂`. -/
theorem cyclicCodeOfGenPoly_inf_monic (n : ℕ) (g₁ g₂ : F[X]) :
    cyclicCodeOfGenPoly n g₁ ⊓ cyclicCodeOfGenPoly n g₂ =
      cyclicCodeOfGenPoly n (PaperLib.Polynomial.monicLcm g₁ g₂) := by
  let _ := Classical.decEq F
  rw [cyclicCodeOfGenPoly_inf n g₁ g₂, PaperLib.Polynomial.monicLcm_eq_lcm]
  ext v
  simp only [mem_cyclicCodeOfGenPoly]
  exact (associated_of_dvd_dvd
    (lcm_dvd (EuclideanDomain.dvd_lcm_left _ _) (EuclideanDomain.dvd_lcm_right _ _))
    (EuclideanDomain.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))).dvd_iff_dvd_left.symm

/-- The intersection of two cyclic codes over a field `F` is cyclic. -/
theorem isCyclicCode_inf {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁)
    (hC₂ : IsCyclicCode C₂) : IsCyclicCode (C₁ ⊓ C₂) := by
  rintro v ⟨hv₁, hv₂⟩
  exact ⟨hC₁ v hv₁, hC₂ v hv₂⟩

/-- The canonical monic generator polynomial of a cyclic code `C ≤ Fin n → F` (`n ≠ 0`) over a
field `F` (totalized to `1` when `n = 0` or `C` is not cyclic). -/
noncomputable def genPoly (n : ℕ) (C : LinearCode F (Fin n)) : F[X] :=
  let _ := Classical.decPred (fun C : LinearCode F (Fin n) ↦ IsCyclicCode C)
  if h : n ≠ 0 ∧ IsCyclicCode C then
    let _ : NeZero n := ⟨h.1⟩
    ((cyclicCodeGenPolyEquiv F n).symm ⟨C, h.2⟩).val
  else 1

/-- Defining equation for `PaperLib.InformationTheory.genPoly`. -/
theorem genPoly_def (n : ℕ) (C : LinearCode F (Fin n)) :
    genPoly n C =
      let _ := Classical.decPred (fun C : LinearCode F (Fin n) ↦ IsCyclicCode C)
      if h : n ≠ 0 ∧ IsCyclicCode C then
        let _ : NeZero n := ⟨h.1⟩
        ((cyclicCodeGenPolyEquiv F n).symm ⟨C, h.2⟩).val
      else 1 := by rfl

private lemma genPoly_spec {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (genPoly n C).Monic ∧ genPoly n C ∣ X ^ n - 1 ∧ cyclicCodeOfGenPoly n (genPoly n C) = C := by
  let _ := Classical.decPred (fun C : LinearCode F (Fin n) ↦ IsCyclicCode C)
  have hcond : n ≠ 0 ∧ IsCyclicCode C := ⟨NeZero.ne n, hC⟩
  have hdef : genPoly n C = ((cyclicCodeGenPolyEquiv F n).symm ⟨C, hC⟩).val := by
    rw [genPoly_def, dite_eq_left hcond]
  rw [hdef]
  have hmem := ((cyclicCodeGenPolyEquiv F n).symm ⟨C, hC⟩).property
  exact ⟨hmem.1, hmem.2, cyclicCodeOfGenPoly_coe_cyclicCodeGenPolyEquiv_symm ⟨C, hC⟩⟩

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `genPoly n C` is monic. -/
theorem genPoly_monic {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (genPoly n C).Monic := (genPoly_spec hC).1

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `genPoly n C ≠ 0`. -/
theorem genPoly_ne_zero {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    genPoly n C ≠ 0 := (genPoly_monic hC).ne_zero

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `genPoly n C ∣ X ^ n - 1`. -/
theorem genPoly_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : genPoly n C ∣ X ^ n - 1 := (genPoly_spec hC).2.1

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `cyclicCodeOfGenPoly n (genPoly n C) = C`. -/
theorem cyclicCodeOfGenPoly_genPoly {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : cyclicCodeOfGenPoly n (genPoly n C) = C := (genPoly_spec hC).2.2

/-- If `g : F[X]` is a monic divisor of `X ^ n - 1` (`n ≠ 0`), then
`genPoly n (cyclicCodeOfGenPoly n g) = g`. -/
theorem genPoly_eq_of_monic_of_dvd {n : ℕ} [NeZero n] {g : F[X]} (hg_mon : g.Monic)
    (hg_dvd : g ∣ X ^ n - 1) : genPoly n (cyclicCodeOfGenPoly n g) = g := by
  have hC : IsCyclicCode (cyclicCodeOfGenPoly n g) := isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  exact (cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd (genPoly_monic hC)
    (genPoly_dvd_X_pow_sub_one hC) hg_mon hg_dvd).mp (cyclicCodeOfGenPoly_genPoly hC)

/-- The **parity-check polynomial** `parityCheckPoly n C = (X ^ n - 1) / genPoly n C` of a cyclic
code `C ≤ Fin n → F`. -/
noncomputable def parityCheckPoly (n : ℕ) (C : LinearCode F (Fin n)) : F[X] :=
  (X ^ n - 1) / genPoly n C

/-- Defining equation for `PaperLib.InformationTheory.parityCheckPoly`. -/
theorem parityCheckPoly_def (n : ℕ) (C : LinearCode F (Fin n)) :
    parityCheckPoly n C = (X ^ n - 1) / genPoly n C := by rfl

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`),
`genPoly n C * parityCheckPoly n C = X ^ n - 1`. -/
theorem genPoly_mul_parityCheckPoly {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : genPoly n C * parityCheckPoly n C = X ^ n - 1 := by
  rw [parityCheckPoly_def]
  exact EuclideanDomain.mul_div_cancel' (genPoly_ne_zero hC) (genPoly_dvd_X_pow_sub_one hC)

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `parityCheckPoly n C ∣ X ^ n - 1`. -/
theorem parityCheckPoly_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : parityCheckPoly n C ∣ X ^ n - 1 :=
  ⟨genPoly n C, by rw [mul_comm, genPoly_mul_parityCheckPoly hC]⟩

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `parityCheckPoly n C` is monic. -/
theorem parityCheckPoly_monic {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : (parityCheckPoly n C).Monic := by
  have hmul : (genPoly n C * parityCheckPoly n C).Monic := by
    rw [genPoly_mul_parityCheckPoly hC]
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
  exact (genPoly_monic hC).of_mul_monic_left hmul

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `parityCheckPoly n C ≠ 0`. -/
theorem parityCheckPoly_ne_zero {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : parityCheckPoly n C ≠ 0 := (parityCheckPoly_monic hC).ne_zero

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `(parityCheckPoly n C).coeff 0 ≠ 0`. -/
theorem coeff_zero_parityCheckPoly_ne_zero {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : (parityCheckPoly n C).coeff 0 ≠ 0 :=
  Polynomial.coeff_zero_ne_zero_of_dvd_X_pow_sub_one (parityCheckPoly_dvd_X_pow_sub_one hC)

/-- Over a field `F` (`n ≠ 0`), the Euclidean dual of a cyclic code `C` is generated by
`(parityCheckPoly n C).reciprocal`. -/
theorem euclideanDual_eq_cyclicCodeOfGenPoly_reciprocal {n : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    Submodule.euclideanDual C = cyclicCodeOfGenPoly n (parityCheckPoly n C).reciprocal := by
  have hdual : (RingEquiv.refl F).galoisDual C = Submodule.euclideanDual C := by
    ext v
    rw [RingEquiv.mem_galoisDual, Submodule.mem_euclideanDual]
    rfl
  have hmul : parityCheckPoly n C * genPoly n C = X ^ n - 1 := by
    rw [mul_comm, genPoly_mul_parityCheckPoly hC]
  rw [← hdual]
  conv_lhs => rw [← cyclicCodeOfGenPoly_genPoly hC]
  rw [Polynomial.reciprocal_eq_galoisReciprocal]
  exact galoisDual_cyclicCodeOfGenPoly_of_mul_eq (RingEquiv.refl F) hmul

/-- Over a field `F` (`n ≠ 0`),
`genPoly n (Submodule.euclideanDual C) = (parityCheckPoly n C).reciprocal`. -/
theorem genPoly_euclideanDual {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    genPoly n (Submodule.euclideanDual C) = (parityCheckPoly n C).reciprocal := by
  rw [euclideanDual_eq_cyclicCodeOfGenPoly_reciprocal hC]
  exact genPoly_eq_of_monic_of_dvd
    (Polynomial.monic_reciprocal (coeff_zero_parityCheckPoly_ne_zero hC))
    (Polynomial.reciprocal_dvd_X_pow_sub_one (parityCheckPoly_dvd_X_pow_sub_one hC))

/-- Over a field `F` (`n ≠ 0`),
`parityCheckPoly n (Submodule.euclideanDual C) = (genPoly n C).reciprocal`. -/
theorem parityCheckPoly_euclideanDual {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    parityCheckPoly n (Submodule.euclideanDual C) = (genPoly n C).reciprocal := by
  have hmul : (parityCheckPoly n C).reciprocal * (genPoly n C).reciprocal = X ^ n - 1 :=
    Polynomial.reciprocal_mul_reciprocal_of_mul_eq
      (by rw [mul_comm, genPoly_mul_parityCheckPoly hC])
  rw [parityCheckPoly_def, genPoly_euclideanDual hC, ← hmul,
    mul_div_cancel_left₀ _ (Polynomial.reciprocal_ne_zero (coeff_zero_parityCheckPoly_ne_zero hC))]

/-- Over a field `F` (`n ≠ 0`), `Module.finrank F C = n - (genPoly n C).natDegree`. -/
theorem finrank_eq_sub_natDegree_genPoly {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : Module.finrank F C = n - (genPoly n C).natDegree := by
  conv_lhs => rw [← cyclicCodeOfGenPoly_genPoly hC]
  exact finrank_cyclicCodeOfGenPoly (genPoly_dvd_X_pow_sub_one hC)

/-- Over a field `F` (`n ≠ 0`), `Module.finrank F C = (parityCheckPoly n C).natDegree`. -/
theorem finrank_eq_natDegree_parityCheckPoly {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) : Module.finrank F C = (parityCheckPoly n C).natDegree := by
  have hsum : (genPoly n C).natDegree + (parityCheckPoly n C).natDegree = n := by
    rw [← natDegree_mul (genPoly_ne_zero hC) (parityCheckPoly_ne_zero hC),
      genPoly_mul_parityCheckPoly hC, ← C_1, natDegree_X_pow_sub_C]
  rw [finrank_eq_sub_natDegree_genPoly hC]
  omega

/-- Over a field `F` (`n ≠ 0`),
`Module.finrank F C = (parityCheckPoly n C).reciprocal.natDegree`. -/
theorem finrank_eq_natDegree_reciprocal_parityCheckPoly {n : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    Module.finrank F C = (parityCheckPoly n C).reciprocal.natDegree := by
  rw [finrank_eq_natDegree_parityCheckPoly hC,
    Polynomial.natDegree_reciprocal (coeff_zero_parityCheckPoly_ne_zero hC)]

/-- Over a field `F` (`n ≠ 0`), `genPoly n (C₁ ⊓ C₂)` equals
`PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂)`. -/
theorem genPoly_inf {n : ℕ} [NeZero n] {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁)
    (hC₂ : IsCyclicCode C₂) :
    genPoly n (C₁ ⊓ C₂) = PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂) := by
  have hcode :
      cyclicCodeOfGenPoly n (PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂)) =
        C₁ ⊓ C₂ := by
    rw [← cyclicCodeOfGenPoly_inf_monic, cyclicCodeOfGenPoly_genPoly hC₁,
      cyclicCodeOfGenPoly_genPoly hC₂]
  have hlcm_dvd : PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂) ∣ X ^ n - 1 :=
    PaperLib.Polynomial.monicLcm_dvd_iff.mpr
      ⟨genPoly_dvd_X_pow_sub_one hC₁, genPoly_dvd_X_pow_sub_one hC₂⟩
  have hlcm_mon : (PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂)).Monic :=
    PaperLib.Polynomial.monicLcm_monic (genPoly_ne_zero hC₁) (genPoly_ne_zero hC₂)
  rw [← hcode]
  exact genPoly_eq_of_monic_of_dvd hlcm_mon hlcm_dvd

/-- Over a field `F` (`n ≠ 0`), `genPoly n C.euclideanHull` equals
`PaperLib.Polynomial.monicLcm (genPoly n C) (parityCheckPoly n C).reciprocal`. -/
theorem genPoly_euclideanHull {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    genPoly n C.euclideanHull =
      PaperLib.Polynomial.monicLcm (genPoly n C) (parityCheckPoly n C).reciprocal := by
  rw [Submodule.euclideanHull_def, genPoly_inf hC hC.euclideanDual, genPoly_euclideanDual hC]

/-- If `(C₁, C₂)` is an LCP of cyclic codes of length `n ≠ 0` over `F`, then
`genPoly n C₁ * genPoly n C₂ = X ^ n - 1` and `IsCoprime (genPoly n C₁) (genPoly n C₂)`. -/
theorem genPoly_mul_of_isLCP {n : ℕ} [NeZero n] {C₁ C₂ : LinearCode F (Fin n)}
    (hC₁ : IsCyclicCode C₁) (hC₂ : IsCyclicCode C₂) (hlcp : PaperLib.Submodule.IsLCP C₁ C₂) :
    genPoly n C₁ * genPoly n C₂ = X ^ n - 1 ∧ IsCoprime (genPoly n C₁) (genPoly n C₂) := by
  classical
  have hmon_Xn : (X ^ n - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
  have hinf_g : PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂) = X ^ n - 1 := by
    rw [← genPoly_inf hC₁ hC₂, hlcp.inf_eq_bot,
      ← cyclicCodeOfGenPoly_X_pow_sub_one (R := F) (n := n)]
    exact genPoly_eq_of_monic_of_dvd hmon_Xn dvd_rfl
  have hdeg_sum : (genPoly n C₁).natDegree + (genPoly n C₂).natDegree = n := by
    have hfin := hlcp.finrank_add_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      finrank_eq_sub_natDegree_genPoly hC₁, finrank_eq_sub_natDegree_genPoly hC₂] at hfin
    have hle1 := natDegree_le_of_dvd_X_pow_sub_one (genPoly_dvd_X_pow_sub_one hC₁)
    have hle2 := natDegree_le_of_dvd_X_pow_sub_one (genPoly_dvd_X_pow_sub_one hC₂)
    omega
  have hprod_eq : genPoly n C₁ * genPoly n C₂ = X ^ n - 1 := by
    have hdvd : X ^ n - 1 ∣ genPoly n C₁ * genPoly n C₂ := by
      rw [← hinf_g]
      exact PaperLib.Polynomial.monicLcm_dvd_iff.mpr ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
    have hdeg_le : (genPoly n C₁ * genPoly n C₂).natDegree ≤ (X ^ n - 1 : F[X]).natDegree := by
      rw [natDegree_mul (genPoly_ne_zero hC₁) (genPoly_ne_zero hC₂), hdeg_sum, ← C_1,
        natDegree_X_pow_sub_C]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_Xn
      ((genPoly_monic hC₁).mul (genPoly_monic hC₂)) hdvd hdeg_le
  set l := EuclideanDomain.lcm (genPoly n C₁) (genPoly n C₂)
  set d := EuclideanDomain.gcd (genPoly n C₁) (genPoly n C₂)
  have hmul_lcm : d * l = genPoly n C₁ * genPoly n C₂ := EuclideanDomain.gcd_mul_lcm _ _
  have hl_ne : l ≠ 0 := right_ne_zero_of_mul (hmul_lcm ▸ hprod_eq ▸ hmon_Xn.ne_zero)
  have hd_ne : d ≠ 0 := left_ne_zero_of_mul (hmul_lcm ▸ hprod_eq ▸ hmon_Xn.ne_zero)
  have hl_deg : l.natDegree = n := by
    have hdvd1 : PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂) ∣ l :=
      PaperLib.Polynomial.monicLcm_dvd_iff.mpr
        ⟨EuclideanDomain.dvd_lcm_left _ _, EuclideanDomain.dvd_lcm_right _ _⟩
    have hdvd2 : l ∣ PaperLib.Polynomial.monicLcm (genPoly n C₁) (genPoly n C₂) :=
      EuclideanDomain.lcm_dvd
        (PaperLib.Polynomial.monicLcm_dvd_iff.mp dvd_rfl).1
        (PaperLib.Polynomial.monicLcm_dvd_iff.mp dvd_rfl).2
    rw [hinf_g] at hdvd1 hdvd2
    have hle1 : n ≤ l.natDegree := by
      simpa only [← C_1, natDegree_X_pow_sub_C] using Polynomial.natDegree_le_of_dvd hdvd1 hl_ne
    have hle2 : l.natDegree ≤ n := by
      simpa only [← C_1, natDegree_X_pow_sub_C] using
        Polynomial.natDegree_le_of_dvd hdvd2 hmon_Xn.ne_zero
    omega
  have hd_deg : d.natDegree = 0 := by
    have hdeg := congrArg natDegree hmul_lcm
    rw [natDegree_mul hd_ne hl_ne, natDegree_mul (genPoly_ne_zero hC₁) (genPoly_ne_zero hC₂),
      hl_deg, hdeg_sum] at hdeg
    omega
  have hd_unit : IsUnit d := by
    have hlc_ne : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd_ne
    rw [Polynomial.leadingCoeff, hd_deg] at hlc_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg]
    exact isUnit_C.mpr (Ne.isUnit hlc_ne)
  exact ⟨hprod_eq, EuclideanDomain.gcd_isUnit_iff.mp hd_unit⟩

end GeneratorPolynomialTheory

/-! ### 3. Basic Dual Zeros, Hull Dimension, LCD, and LCP Formulas -/

section BasicDualZeroDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Given a primitive `n`-th root of unity `α : E` and a transversal `L : Finset (ZMod n)`,
`basicDualZeroLeaders n α L C` is the subset of leaders `l ∈ L` whose minimal polynomial
`minpoly F (α ^ l.val)` divides `(parityCheckPoly n C).reciprocal`. -/
noncomputable def basicDualZeroLeaders (n : ℕ) (α : E) (L : Finset (ZMod n))
    (C : LinearCode F (Fin n)) : Finset (ZMod n) :=
  let _ := Classical.decPred (fun l : ZMod n ↦
    minpoly F (α ^ l.val) ∣ (parityCheckPoly n C).reciprocal)
  L.filter fun l ↦ minpoly F (α ^ l.val) ∣ (parityCheckPoly n C).reciprocal

/-- Defining equation for `PaperLib.InformationTheory.basicDualZeroLeaders`. -/
theorem basicDualZeroLeaders_def (n : ℕ) (α : E) (L : Finset (ZMod n))
    (C : LinearCode F (Fin n)) :
    basicDualZeroLeaders n α L C =
      let _ := Classical.decPred (fun l : ZMod n ↦
        minpoly F (α ^ l.val) ∣ (parityCheckPoly n C).reciprocal)
      L.filter fun l ↦ minpoly F (α ^ l.val) ∣ (parityCheckPoly n C).reciprocal := by rfl

/-- Membership in `PaperLib.InformationTheory.basicDualZeroLeaders`. -/
@[simp, grind =]
theorem mem_basicDualZeroLeaders_iff {n : ℕ} {α : E} {L : Finset (ZMod n)}
    {C : LinearCode F (Fin n)} {l : ZMod n} :
    l ∈ basicDualZeroLeaders n α L C ↔
      l ∈ L ∧ minpoly F (α ^ l.val) ∣ (parityCheckPoly n C).reciprocal := by
  classical
  simp [basicDualZeroLeaders_def]

/-- `basicDualZeroLeaders n α L C` is a subset of `L`. -/
theorem basicDualZeroLeaders_subset (n : ℕ) (α : E) (L : Finset (ZMod n))
    (C : LinearCode F (Fin n)) : basicDualZeroLeaders n α L C ⊆ L := fun _ hl ↦
  (mem_basicDualZeroLeaders_iff.mp hl).1

/-- The **basic dual zero set**
`BZ(C^\perp) = {α ^ l.val | l ∈ L, minpoly F (α ^ l.val) ∣ (parityCheckPoly n C).reciprocal}`
of a cyclic code `C`. -/
noncomputable def basicDualZero (n : ℕ) (α : E) (L : Finset (ZMod n))
    (C : LinearCode F (Fin n)) : Finset E :=
  let _ := Classical.decEq E
  (basicDualZeroLeaders n α L C).image (fun l : ZMod n ↦ α ^ l.val)

/-- Defining equation for `PaperLib.InformationTheory.basicDualZero`. -/
theorem basicDualZero_def (n : ℕ) (α : E) (L : Finset (ZMod n)) (C : LinearCode F (Fin n)) :
    basicDualZero n α L C =
      let _ := Classical.decEq E
      (basicDualZeroLeaders n α L C).image (fun l : ZMod n ↦ α ^ l.val) := by rfl

/-- Membership in `PaperLib.InformationTheory.basicDualZero`. -/
theorem mem_basicDualZero_iff {n : ℕ} {α : E} {L : Finset (ZMod n)}
    {C : LinearCode F (Fin n)} {z : E} :
    z ∈ basicDualZero n α L C ↔ ∃ l ∈ basicDualZeroLeaders n α L C, α ^ l.val = z := by
  classical
  simp [basicDualZero_def]

end BasicDualZeroDefs

section BasicDualZeroTheory

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

private lemma coprime_card_of_isPrimitiveRoot {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) :
    (Fintype.card F).Coprime n := by
  obtain ⟨p, _, ⟨s, hspos⟩, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hcharE : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  have hndvd : ¬ p ∣ n := by
    rintro ⟨k, rfl⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ NeZero.ne (p * k) (by simp [hk0])
    have hpow : (α ^ k - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm k p, hα.pow_eq_one, sub_self]
    have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
    have hsub0 : α ^ k - 1 = 0 := by_contra fun hne ↦ pow_ne_zero p hne hpow
    exact hα.pow_ne_one_of_pos_of_lt hk_pos.ne' hk_lt (sub_eq_zero.mp hsub0)
  rw [hcard]
  exact (Nat.coprime_pow_left_iff hspos p n).mpr (hp.coprime_iff_not_dvd.mpr hndvd)

omit [Fintype F] in
private lemma isIntegral_pow_of_isPrimitiveRoot {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (a : ZMod n) : IsIntegral F (α ^ a.val) :=
  ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
      one_pow, sub_self]⟩

omit [Fintype F] in
private lemma minpoly_pow_irreducible {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (a : ZMod n) : Irreducible (minpoly F (α ^ a.val)) :=
  minpoly.irreducible (isIntegral_pow_of_isPrimitiveRoot hα a)

omit [Fintype F] in
private lemma minpoly_pow_monic {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (a : ZMod n) : (minpoly F (α ^ a.val)).Monic :=
  minpoly.monic (isIntegral_pow_of_isPrimitiveRoot hα a)

private lemma pairwise_isCoprime_minpoly_on_transversal {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L) :
    (L : Set (ZMod n)).Pairwise fun l₁ l₂ ↦
      IsCoprime (minpoly F (α ^ l₁.val)) (minpoly F (α ^ l₂.val)) := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  intro l₁ hl₁ l₂ hl₂ hne
  refine (minpoly_pow_irreducible hα l₁).coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
  have heq : minpoly F (α ^ l₁.val) = minpoly F (α ^ l₂.val) :=
    eq_of_monic_of_associated (minpoly_pow_monic hα l₁) (minpoly_pow_monic hα l₂)
      ((minpoly_pow_irreducible hα l₁).associated_of_dvd (minpoly_pow_irreducible hα l₂) hdvd)
  have hcoset := (FiniteField.minpoly_pow_val_eq_iff hα).mp heq
  exact (ZMod.IsCyclotomicTransversal.pairwiseDisjoint hcop hL).eq hl₁ hl₂
    (Finset.not_disjoint_iff.mpr ⟨l₁, ZMod.self_mem_cyclotomicCoset n (Fintype.card F) l₁,
      hcoset⟩)

private lemma eq_prod_minpoly_filter_of_monic_of_dvd {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L) {f : F[X]}
    (hf_mon : f.Monic) (hf_dvd : f ∣ X ^ n - 1) :
    let _ := Classical.decPred (fun l : ZMod n ↦ minpoly F (α ^ l.val) ∣ f)
    f = ∏ l ∈ L.filter (fun l ↦ minpoly F (α ^ l.val) ∣ f), minpoly F (α ^ l.val) := by
  intro d_inst
  set S := L.filter (fun l ↦ minpoly F (α ^ l.val) ∣ f)
  have hpair := pairwise_isCoprime_minpoly_on_transversal hα hL
  have hdvd_f : (∏ l ∈ S, minpoly F (α ^ l.val)) ∣ f :=
    Finset.prod_dvd_of_coprime (fun l₁ hl₁ l₂ hl₂ hne ↦
      hpair (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 hne) fun l hl ↦
      (Finset.mem_filter.mp hl).2
  obtain ⟨g, hg⟩ := hf_dvd
  have hdvd_g : (∏ l ∈ L \ S, minpoly F (α ^ l.val)) ∣ g := by
    refine Finset.prod_dvd_of_coprime (fun l₁ hl₁ l₂ hl₂ hne ↦
      hpair (Finset.mem_sdiff.mp hl₁).1 (Finset.mem_sdiff.mp hl₂).1 hne) fun l hl ↦ ?_
    obtain ⟨hlL, hlnS⟩ := Finset.mem_sdiff.mp hl
    have hnot_f : ¬ minpoly F (α ^ l.val) ∣ f := fun h ↦ hlnS (Finset.mem_filter.mpr ⟨hlL, h⟩)
    have hdvd_fg : minpoly F (α ^ l.val) ∣ f * g := by
      rw [← hg, FiniteField.X_pow_sub_one_eq_prod_minpoly hα hL]
      exact Finset.dvd_prod_of_mem _ hlL
    exact ((minpoly_pow_irreducible hα l).prime.dvd_mul.mp hdvd_fg).resolve_left hnot_f
  have hprod_S_mon : (∏ l ∈ S, minpoly F (α ^ l.val)).Monic :=
    monic_prod_of_monic _ _ fun l _ ↦ minpoly_pow_monic hα l
  have hprod_compl_mon : (∏ l ∈ L \ S, minpoly F (α ^ l.val)).Monic :=
    monic_prod_of_monic _ _ fun l _ ↦ minpoly_pow_monic hα l
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
    exact hXn0 (by rw [hg, hg0, mul_zero])
  have hdeg_compl : (∏ l ∈ L \ S, minpoly F (α ^ l.val)).natDegree ≤ g.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_g hg_ne
  have hdeg_sum1 : (∏ l ∈ S, minpoly F (α ^ l.val)).natDegree +
      (∏ l ∈ L \ S, minpoly F (α ^ l.val)).natDegree = n := by
    rw [← natDegree_mul hprod_S_mon.ne_zero hprod_compl_mon.ne_zero, mul_comm,
      Finset.prod_sdiff (Finset.filter_subset _ L),
      ← FiniteField.X_pow_sub_one_eq_prod_minpoly hα hL, ← C_1, natDegree_X_pow_sub_C]
  have hdeg_sum2 : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hf_mon.ne_zero hg_ne, ← hg, ← C_1, natDegree_X_pow_sub_C]
  have hdeg_eq : f.natDegree ≤ (∏ l ∈ S, minpoly F (α ^ l.val)).natDegree := by omega
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_S_mon hf_mon hdvd_f hdeg_eq

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`), `(parityCheckPoly n C).reciprocal` factors as
`∏ l ∈ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val)`. -/
theorem reciprocal_parityCheckPoly_eq_prod_minpoly {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (parityCheckPoly n C).reciprocal =
      ∏ l ∈ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val) := by
  have hprod := eq_prod_minpoly_filter_of_monic_of_dvd hα hL
    (Polynomial.monic_reciprocal (coeff_zero_parityCheckPoly_ne_zero hC))
    (Polynomial.reciprocal_dvd_X_pow_sub_one (parityCheckPoly_dvd_X_pow_sub_one hC))
  refine hprod.trans (Finset.prod_congr (by ext l; simp) (fun _ _ ↦ rfl))

/-- The dimension of a cyclic code `C ≤ Fin n → F` (`n ≠ 0`) equals the sum of the cardinalities
of the $q$-cyclotomic cosets in `basicDualZeroLeaders n α L C`. -/
theorem finrank_eq_sum_card_basicDualZeroLeaders {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    Module.finrank F C =
      ∑ l ∈ basicDualZeroLeaders n α L C,
        (ZMod.cyclotomicCoset n (Fintype.card F) l).card := by
  rw [finrank_eq_natDegree_reciprocal_parityCheckPoly hC,
    reciprocal_parityCheckPoly_eq_prod_minpoly hα hL hC,
    natDegree_prod_of_monic _ _ fun l _ ↦ minpoly_pow_monic hα l]
  refine Finset.sum_congr rfl fun l _ ↦ FiniteField.natDegree_minpoly_pow_val hα l

private lemma reciprocal_genPoly_eq_prod_sdiff {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (genPoly n C).reciprocal =
      ∏ l ∈ L \ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val) := by
  have hmul : (genPoly n C).reciprocal * (parityCheckPoly n C).reciprocal = X ^ n - 1 :=
    Polynomial.reciprocal_mul_reciprocal_of_mul_eq (genPoly_mul_parityCheckPoly hC)
  have hprod : (∏ l ∈ L \ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val)) *
      (parityCheckPoly n C).reciprocal = X ^ n - 1 := by
    rw [reciprocal_parityCheckPoly_eq_prod_minpoly hα hL hC,
      Finset.prod_sdiff (basicDualZeroLeaders_subset n α L C),
      ← FiniteField.X_pow_sub_one_eq_prod_minpoly hα hL]
  exact mul_right_cancel₀ (Polynomial.reciprocal_ne_zero (coeff_zero_parityCheckPoly_ne_zero hC))
    (hmul.trans hprod.symm)

private lemma genPoly_eq_prod_oppositeLeader_not_mem {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    let _ := Classical.decPred (fun l : ZMod n ↦
      ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C)
    genPoly n C =
      ∏ l ∈ L.filter (fun l ↦
        ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C),
        minpoly F (α ^ l.val) := by
  intro d_inst
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hg0 : (genPoly n C).coeff 0 ≠ 0 :=
    Polynomial.coeff_zero_ne_zero_of_dvd_X_pow_sub_one (genPoly_dvd_X_pow_sub_one hC)
  have hrec : genPoly n C = ((genPoly n C).reciprocal).reciprocal :=
    (Polynomial.reciprocal_reciprocal (genPoly_monic hC) hg0).symm
  rw [hrec, reciprocal_genPoly_eq_prod_sdiff hα hL hC, Polynomial.reciprocal_prod]
  simp_rw [FiniteField.reciprocal_minpoly_pow hα]
  have hmin_opp : ∀ l : ZMod n,
      minpoly F (α ^ (-l).val) =
        minpoly F (α ^ (ZMod.oppositeLeader n (Fintype.card F) L l).val) :=
    fun l ↦ (FiniteField.minpoly_pow_val_eq_iff hα).mpr
      (by
        rw [ZMod.cyclotomicCoset_oppositeLeader hcop hL l]
        exact ZMod.self_mem_cyclotomicCoset n (Fintype.card F) (-l))
  simp_rw [hmin_opp]
  refine Finset.prod_bij (fun l _ ↦ ZMod.oppositeLeader n (Fintype.card F) L l)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl
    obtain ⟨hlL, hl_not⟩ := Finset.mem_sdiff.mp hl
    rw [Finset.mem_filter]
    refine ⟨ZMod.oppositeLeader_mem hL l, ?_⟩
    rwa [ZMod.oppositeLeader_oppositeLeader hcop hL hlL]
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 := ZMod.oppositeLeader_oppositeLeader hcop hL (Finset.mem_sdiff.mp hl₁).1
    have h2 := ZMod.oppositeLeader_oppositeLeader hcop hL (Finset.mem_sdiff.mp hl₂).1
    rw [← h1, heq, h2]
  · intro k hk
    rw [Finset.mem_filter] at hk
    refine ⟨ZMod.oppositeLeader n (Fintype.card F) L k,
      Finset.mem_sdiff.mpr ⟨ZMod.oppositeLeader_mem hL k, hk.2⟩,
      ZMod.oppositeLeader_oppositeLeader hcop hL hk.1⟩

private lemma minpoly_dvd_genPoly_iff {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) {l : ZMod n} (hl : l ∈ L) :
    minpoly F (α ^ l.val) ∣ genPoly n C ↔
      ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C := by
  let _ := Classical.decPred (fun k : ZMod n ↦
    ZMod.oppositeLeader n (Fintype.card F) L k ∉ basicDualZeroLeaders n α L C)
  have hpair := pairwise_isCoprime_minpoly_on_transversal hα hL
  rw [genPoly_eq_prod_oppositeLeader_not_mem hα hL hC]
  constructor
  · intro hdvd
    by_contra hmem
    have hcop_prod : IsCoprime (minpoly F (α ^ l.val))
        (∏ k ∈ L.filter (fun k ↦
          ZMod.oppositeLeader n (Fintype.card F) L k ∉ basicDualZeroLeaders n α L C),
          minpoly F (α ^ k.val)) :=
      IsCoprime.prod_right fun k hk ↦
        hpair hl (Finset.mem_filter.mp hk).1 (fun heq ↦ (Finset.mem_filter.mp hk).2 (heq ▸ hmem))
    exact (minpoly_pow_irreducible hα l).not_isUnit (hcop_prod.isUnit_of_dvd' dvd_rfl hdvd)
  · intro hnot
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hl, hnot⟩)

private lemma minpoly_opposite_dvd_genPoly_iff {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) {l : ZMod n} (hl : l ∈ L) :
    minpoly F (α ^ (ZMod.oppositeLeader n (Fintype.card F) L l).val) ∣ genPoly n C ↔
      l ∉ basicDualZeroLeaders n α L C := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  rw [minpoly_dvd_genPoly_iff hα hL hC (ZMod.oppositeLeader_mem hL l),
    ZMod.oppositeLeader_oppositeLeader hcop hL hl]

/-- For two cyclic codes `C₁, C₂ ≤ Fin n → F` (`n ≠ 0`),
`basicDualZeroLeaders n α L (C₁ ⊓ C₂) =
  basicDualZeroLeaders n α L C₁ ∩ basicDualZeroLeaders n α L C₂`. -/
theorem basicDualZeroLeaders_inf {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁) (hC₂ : IsCyclicCode C₂) :
    basicDualZeroLeaders n α L (C₁ ⊓ C₂) =
      basicDualZeroLeaders n α L C₁ ∩ basicDualZeroLeaders n α L C₂ := by
  have hinf := isCyclicCode_inf hC₁ hC₂
  ext l
  by_cases hl : l ∈ L
  · rw [← not_iff_not, ← minpoly_opposite_dvd_genPoly_iff hα hL hinf hl, Finset.mem_inter,
      not_and_or, ← minpoly_opposite_dvd_genPoly_iff hα hL hC₁ hl,
      ← minpoly_opposite_dvd_genPoly_iff hα hL hC₂ hl, genPoly_inf hC₁ hC₂,
      PaperLib.Polynomial.irreducible_dvd_monicLcm_iff (minpoly_pow_irreducible hα _)]
  · simp [hl]

/-- For two cyclic codes `C₁, C₂ ≤ Fin n → F` (`n ≠ 0`),
`basicDualZero n α L (C₁ ⊓ C₂) = basicDualZero n α L C₁ ∩ basicDualZero n α L C₂`. -/
theorem basicDualZero_inf [DecidableEq E] {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁) (hC₂ : IsCyclicCode C₂) :
    basicDualZero n α L (C₁ ⊓ C₂) =
      basicDualZero n α L C₁ ∩ basicDualZero n α L C₂ := by
  ext z
  simp only [Finset.mem_inter, mem_basicDualZero_iff, basicDualZeroLeaders_inf hα hL hC₁ hC₂]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l, hl.1, rfl⟩, ⟨l, hl.2, rfl⟩⟩
  · rintro ⟨⟨l₁, hl₁, rfl⟩, ⟨l₂, hl₂, heq⟩⟩
    have h12 : l₁ = l₂ := ZMod.val_injective n (hα.pow_inj l₁.val_lt l₂.val_lt heq.symm)
    exact ⟨l₁, ⟨hl₁, h12 ▸ hl₂⟩, rfl⟩

/-- The dimension of `C₁ ⊓ C₂` for cyclic codes `C₁, C₂ ≤ Fin n → F` (`n ≠ 0`) equals
`∑ l ∈ basicDualZeroLeaders n α L C₁ ∩ basicDualZeroLeaders n α L C₂,
  (ZMod.cyclotomicCoset n (Fintype.card F) l).card`. -/
theorem finrank_inf_eq_sum_card {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁) (hC₂ : IsCyclicCode C₂) :
    Module.finrank F ↥(C₁ ⊓ C₂) =
      ∑ l ∈ basicDualZeroLeaders n α L C₁ ∩ basicDualZeroLeaders n α L C₂,
        (ZMod.cyclotomicCoset n (Fintype.card F) l).card := by
  rw [finrank_eq_sum_card_basicDualZeroLeaders hα hL (isCyclicCode_inf hC₁ hC₂),
    basicDualZeroLeaders_inf hα hL hC₁ hC₂]

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`) and `l ∈ L`,
`l ∈ basicDualZeroLeaders n α L (Submodule.euclideanDual C)` iff
`ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C`. -/
theorem mem_basicDualZeroLeaders_euclideanDual_iff {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) {l : ZMod n} (hl : l ∈ L) :
    l ∈ basicDualZeroLeaders n α L (Submodule.euclideanDual C) ↔
      ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C := by
  rw [mem_basicDualZeroLeaders_iff, and_iff_right hl, parityCheckPoly_euclideanDual hC,
    Polynomial.reciprocal_reciprocal (genPoly_monic hC)
      (Polynomial.coeff_zero_ne_zero_of_dvd_X_pow_sub_one (genPoly_dvd_X_pow_sub_one hC)),
    minpoly_dvd_genPoly_iff hα hL hC hl]

/-- For a cyclic code `C ≤ Fin n → F` (`n ≠ 0`),
`basicDualZeroLeaders n α L C.euclideanHull` is the filter of `basicDualZeroLeaders n α L C` where
`ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C`. -/
theorem basicDualZeroLeaders_euclideanHull {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    basicDualZeroLeaders n α L C.euclideanHull =
      (basicDualZeroLeaders n α L C).filter (fun l ↦
        ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C) := by
  rw [Submodule.euclideanHull_def, basicDualZeroLeaders_inf hα hL hC hC.euclideanDual]
  ext l
  rw [Finset.mem_inter, Finset.mem_filter]
  refine ⟨fun ⟨hlC, hlD⟩ ↦ ⟨hlC, (mem_basicDualZeroLeaders_euclideanDual_iff hα hL hC
      (mem_basicDualZeroLeaders_iff.mp hlC).1).mp hlD⟩,
    fun ⟨hlC, hlopp⟩ ↦ ⟨hlC, (mem_basicDualZeroLeaders_euclideanDual_iff hα hL hC
      (mem_basicDualZeroLeaders_iff.mp hlC).1).mpr hlopp⟩⟩

/-- **Hull dimension formula for cyclic codes**: for any cyclic code `C ≤ Fin n → F` (`n ≠ 0`),
`C.hullDim` equals the sum of `(ZMod.cyclotomicCoset n (Fintype.card F) l).card` over
`l ∈ basicDualZeroLeaders n α L C` whose opposite leader `ZMod.oppositeLeader` does not belong to
`basicDualZeroLeaders n α L C`. -/
theorem hullDim_eq_sum_card {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.hullDim =
      ∑ l ∈ (basicDualZeroLeaders n α L C).filter (fun l ↦
        ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C),
        (ZMod.cyclotomicCoset n (Fintype.card F) l).card := by
  have hhull : IsCyclicCode C.euclideanHull :=
    Submodule.euclideanHull_def C ▸ isCyclicCode_inf hC hC.euclideanDual
  rw [Submodule.hullDim_def, finrank_eq_sum_card_basicDualZeroLeaders hα hL hhull,
    basicDualZeroLeaders_euclideanHull hα hL hC]

/-- **LCD characterization for cyclic codes**: a cyclic code `C ≤ Fin n → F` (`n ≠ 0`) is LCD if
and only if `basicDualZeroLeaders n α L C` is closed under `ZMod.oppositeLeader`. -/
theorem isLCD_iff_forall_oppositeLeader_mem {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD ↔ ∀ l ∈ basicDualZeroLeaders n α L C,
      ZMod.oppositeLeader n (Fintype.card F) L l ∈ basicDualZeroLeaders n α L C := by
  rw [Submodule.isLCD_iff_hullDim_eq_zero, hullDim_eq_sum_card hα hL hC,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  refine ⟨fun h l hl ↦ by_contra fun hnot ↦ ?_, fun h l hl ↦ ?_⟩
  · have hpos := ZMod.card_cyclotomicCoset_pos n (Fintype.card F) l
    exact hpos.ne' (h l (Finset.mem_filter.mpr ⟨hl, hnot⟩))
  · have hl' := Finset.mem_filter.mp hl
    exact absurd (h l hl'.1) hl'.2

/-- If every $q$-cyclotomic coset modulo `n` satisfies `B_l = B_{-l}`, then every cyclic code
`C ≤ Fin n → F` (`n ≠ 0`) is LCD. -/
theorem isLCD_of_forall_cyclotomicCoset_neg_eq {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    (hself : ∀ l ∈ L,
      ZMod.cyclotomicCoset n (Fintype.card F) l =
        ZMod.cyclotomicCoset n (Fintype.card F) (-l))
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  rw [isLCD_iff_forall_oppositeLeader_mem hα hL hC]
  intro l hl
  have hlL : l ∈ L := (mem_basicDualZeroLeaders_iff.mp hl).1
  have hopp : ZMod.oppositeLeader n (Fintype.card F) L l = l :=
    (ZMod.oppositeLeader_eq_self_iff hcop hL hlL).mpr (hself l hlL)
  rwa [hopp]

/-- **One-dimensional hull characterization for cyclic codes (`hullDim = 1`)**: a cyclic code
`C ≤ Fin n → F` (`n ≠ 0`) satisfies `C.hullDim = 1` if and only if there exists a unique
`l ∈ basicDualZeroLeaders n α L C` such that
`ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C`, and for this `l`,
`(ZMod.cyclotomicCoset n (Fintype.card F) l).card = 1`. -/
theorem hullDim_eq_one_iff {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.hullDim = 1 ↔
      ∃ l ∈ basicDualZeroLeaders n α L C,
        ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C ∧
          (ZMod.cyclotomicCoset n (Fintype.card F) l).card = 1 ∧
          ∀ l' ∈ basicDualZeroLeaders n α L C,
            ZMod.oppositeLeader n (Fintype.card F) L l' ∉ basicDualZeroLeaders n α L C →
              l' = l := by
  rw [hullDim_eq_sum_card hα hL hC]
  set p : ZMod n → Prop := fun l ↦
    ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C
  set S := (basicDualZeroLeaders n α L C).filter p
  have hmemS : ∀ l, l ∈ S ↔ l ∈ basicDualZeroLeaders n α L C ∧ p l := fun l ↦
    Finset.mem_filter
  have hge : ∀ l ∈ S, 1 ≤ (ZMod.cyclotomicCoset n (Fintype.card F) l).card := fun l _ ↦
    ZMod.card_cyclotomicCoset_pos n (Fintype.card F) l
  have hcard_le : S.card ≤
      ∑ l ∈ S, (ZMod.cyclotomicCoset n (Fintype.card F) l).card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hge
  constructor
  · intro hsum
    change ∑ l ∈ S, (ZMod.cyclotomicCoset n (Fintype.card F) l).card = 1 at hsum
    have hcard1 : S.card = 1 := by
      by_cases h0 : S.card = 0
      · simp [Finset.card_eq_zero.mp h0] at hsum
      · omega
    obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨hl₀B, hl₀opp⟩ := (hmemS l₀).mp (hl₀ ▸ Finset.mem_singleton_self l₀)
    refine ⟨l₀, hl₀B, hl₀opp, by rwa [hl₀, Finset.sum_singleton] at hsum, fun l' hl'B hl'opp ↦
      Finset.mem_singleton.mp (hl₀ ▸ (hmemS l').mpr ⟨hl'B, hl'opp⟩)⟩
  · rintro ⟨l₀, hl₀B, hl₀opp, hcard1, huniq⟩
    have hS : S = {l₀} := Finset.ext fun l ↦ by
      rw [hmemS l, Finset.mem_singleton]
      exact ⟨fun ⟨hlB, hlopp⟩ ↦ huniq l hlB hlopp, fun h ↦ h ▸ ⟨hl₀B, hl₀opp⟩⟩
    change ∑ l ∈ S, (ZMod.cyclotomicCoset n (Fintype.card F) l).card = 1
    rw [hS, Finset.sum_singleton, hcard1]

/-- **One-dimensional hull characterization for cyclic codes (`Submodule.IsOneDimHull`)**. -/
theorem isOneDimHull_iff_of_isCyclicCode {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsOneDimHull ↔
      ∃ l ∈ basicDualZeroLeaders n α L C,
        ZMod.oppositeLeader n (Fintype.card F) L l ∉ basicDualZeroLeaders n α L C ∧
          (ZMod.cyclotomicCoset n (Fintype.card F) l).card = 1 ∧
          ∀ l' ∈ basicDualZeroLeaders n α L C,
            ZMod.oppositeLeader n (Fintype.card F) L l' ∉ basicDualZeroLeaders n α L C →
              l' = l := by
  rw [PaperLib.Submodule.isOneDimHull_iff_hullDim_eq_one, hullDim_eq_one_iff hα hL hC]

/-- Over `F = 𝔽₂` (`Fintype.card F = 2`), no cyclic code of length `n` (`gcd(n, 2) = 1`) has
`hullDim = 1`. -/
theorem not_hullDim_eq_one_of_card_eq_two (hq : Fintype.card F = 2) {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.hullDim ≠ 1 := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  intro h1
  obtain ⟨l, hlB, hlopp, hcard1, _⟩ := (hullDim_eq_one_iff hα hL hC).mp h1
  have hfix : l * 2 = l := by
    have hpow := ZMod.pow_card_cyclotomicCoset hcop l
    rw [hcard1, pow_one, hq] at hpow
    simpa using hpow
  have hl0 : l = 0 := by
    calc l = l * 2 - l := by ring
      _ = l - l := by rw [hfix]
      _ = 0 := sub_self l
  have hself : ZMod.cyclotomicCoset n (Fintype.card F) l =
      ZMod.cyclotomicCoset n (Fintype.card F) (-l) := by rw [hl0, neg_zero]
  rw [← (ZMod.oppositeLeader_eq_self_iff hcop hL (mem_basicDualZeroLeaders_iff.mp hlB).1).mpr
    hself] at hlB
  exact hlopp hlB

/-- Over `F = 𝔽₃` (`Fintype.card F = 3`), no cyclic code of length `n` (`gcd(n, 3) = 1`) has
`hullDim = 1`. -/
theorem not_hullDim_eq_one_of_card_eq_three (hq : Fintype.card F = 3) {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.hullDim ≠ 1 := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  intro h1
  obtain ⟨l, hlB, hlopp, hcard1, _⟩ := (hullDim_eq_one_iff hα hL hC).mp h1
  have hfix : l * 3 = l := by
    have hpow := ZMod.pow_card_cyclotomicCoset hcop l
    rw [hcard1, pow_one, hq] at hpow
    simpa using hpow
  have hl_neg : l = -l := by
    calc l = (l * 3 - l) - l := by ring
      _ = (l - l) - l := by rw [hfix]
      _ = -l := by ring
  have hself : ZMod.cyclotomicCoset n (Fintype.card F) l =
      ZMod.cyclotomicCoset n (Fintype.card F) (-l) := by rw [← hl_neg]
  rw [← (ZMod.oppositeLeader_eq_self_iff hcop hL (mem_basicDualZeroLeaders_iff.mp hlB).1).mpr
    hself] at hlB
  exact hlopp hlB

/-- Over `F = 𝔽₂`, no cyclic code of length `n` (`gcd(n, 2) = 1`) satisfies `IsOneDimHull`. -/
theorem not_isOneDimHull_of_card_eq_two (hq : Fintype.card F = 2) {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    ¬ C.IsOneDimHull := by
  rw [PaperLib.Submodule.isOneDimHull_iff_hullDim_eq_one]
  exact not_hullDim_eq_one_of_card_eq_two hq hα hL hC

/-- Over `F = 𝔽₃`, no cyclic code of length `n` (`gcd(n, 3) = 1`) satisfies `IsOneDimHull`. -/
theorem not_isOneDimHull_of_card_eq_three (hq : Fintype.card F = 3) {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    ¬ C.IsOneDimHull := by
  rw [PaperLib.Submodule.isOneDimHull_iff_hullDim_eq_one]
  exact not_hullDim_eq_one_of_card_eq_three hq hα hL hC

/-- **LCP characterization for cyclic codes (leader form)**: two cyclic codes
`C₁, C₂ ≤ Fin n → F` (`n ≠ 0`) form a linear complementary pair if and only if
`basicDualZeroLeaders n α L C₁` and `basicDualZeroLeaders n α L C₂` partition `L`. -/
theorem isLCP_iff_basicDualZeroLeaders {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁) (hC₂ : IsCyclicCode C₂) :
    PaperLib.Submodule.IsLCP C₁ C₂ ↔
      Disjoint (basicDualZeroLeaders n α L C₁) (basicDualZeroLeaders n α L C₂) ∧
        basicDualZeroLeaders n α L C₁ ∪ basicDualZeroLeaders n α L C₂ = L := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  have hlcp_iff : PaperLib.Submodule.IsLCP C₁ C₂ ↔
      Module.finrank F ↥(C₁ ⊓ C₂) = 0 ∧
        Module.finrank F C₁ + Module.finrank F C₂ = n := by
    refine ⟨fun h ↦ ⟨by rw [h.inf_eq_bot, finrank_bot], ?_⟩, fun ⟨hinf0, hsum⟩ ↦ ?_⟩
    · have hfd := h.finrank_add_finrank_eq
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfd
    · refine (PaperLib.Submodule.isLCP_iff_inf_eq_bot_of_finrank_add_eq ?_).mpr
        (Submodule.finrank_eq_zero.mp hinf0)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hlcp_iff, finrank_inf_eq_sum_card hα hL hC₁ hC₂,
    finrank_eq_sum_card_basicDualZeroLeaders hα hL hC₁,
    finrank_eq_sum_card_basicDualZeroLeaders hα hL hC₂]
  set S₁ := basicDualZeroLeaders n α L C₁
  set S₂ := basicDualZeroLeaders n α L C₂
  have hdisj_iff :
      (∑ l ∈ S₁ ∩ S₂, (ZMod.cyclotomicCoset n (Fintype.card F) l).card = 0) ↔
        Disjoint S₁ S₂ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _),
      Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
    refine ⟨fun h l hl ↦ (ZMod.card_cyclotomicCoset_pos n (Fintype.card F) l).ne' (h l hl),
      fun h l hl ↦ absurd hl (h l)⟩
  rw [hdisj_iff]
  refine and_congr_right fun hdisj ↦ ?_
  have hsumL := ZMod.IsCyclotomicTransversal.sum_card_eq hcop hL
  rw [← Finset.sum_union hdisj]
  have hsub : S₁ ∪ S₂ ⊆ L := Finset.union_subset
    (basicDualZeroLeaders_subset n α L C₁) (basicDualZeroLeaders_subset n α L C₂)
  refine ⟨fun hsum ↦ ?_, fun heq ↦ by rw [heq, hsumL]⟩
  have hsdiff :=
    Finset.sum_sdiff hsub (f := fun l ↦ (ZMod.cyclotomicCoset n (Fintype.card F) l).card)
  rw [hsum, hsumL, Nat.add_eq_right] at hsdiff
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hsdiff
  refine Finset.Subset.antisymm hsub fun l hl ↦ by_contra fun hnot ↦
    (ZMod.card_cyclotomicCoset_pos n (Fintype.card F) l).ne'
      (hsdiff l (Finset.mem_sdiff.mpr ⟨hl, hnot⟩))

/-- **LCP characterization for cyclic codes (basic dual zero form)**: two cyclic codes
`C₁, C₂ ≤ Fin n → F` (`n ≠ 0`) form a linear complementary pair if and only if
`basicDualZero n α L C₁ = L.image (fun l ↦ α ^ l.val) \ basicDualZero n α L C₂`. -/
theorem isLCP_iff_basicDualZero_eq_sdiff [DecidableEq E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁) (hC₂ : IsCyclicCode C₂) :
    PaperLib.Submodule.IsLCP C₁ C₂ ↔
      basicDualZero n α L C₁ = L.image (fun l ↦ α ^ l.val) \ basicDualZero n α L C₂ := by
  rw [isLCP_iff_basicDualZeroLeaders hα hL hC₁ hC₂]
  set S₁ := basicDualZeroLeaders n α L C₁
  set S₂ := basicDualZeroLeaders n α L C₂
  have hinj : Function.Injective (fun l : ZMod n ↦ α ^ l.val) :=
    fun a b hab ↦ ZMod.val_injective n (hα.pow_inj a.val_lt b.val_lt hab)
  have himg (C : LinearCode F (Fin n)) :
      basicDualZero n α L C = (basicDualZeroLeaders n α L C).image (fun l ↦ α ^ l.val) := by
    ext z; simp [mem_basicDualZero_iff]
  have hsdiff : L.image (fun l ↦ α ^ l.val) \ S₂.image (fun l ↦ α ^ l.val) =
      (L \ S₂).image (fun l ↦ α ^ l.val) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, hn⟩
      exact ⟨l, ⟨hl, fun h2 ↦ hn ⟨l, h2, rfl⟩⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hn⟩, rfl⟩
      exact ⟨⟨l, hl, rfl⟩, fun ⟨l', hl', he⟩ ↦ hn (hinj he.symm ▸ hl')⟩
  rw [himg C₁, himg C₂, hsdiff, (Finset.image_injective hinj).eq_iff]
  constructor
  · rintro ⟨hdisj, hunion⟩
    ext l
    rw [Finset.mem_sdiff]
    refine ⟨fun hl ↦ ⟨basicDualZeroLeaders_subset n α L C₁ hl, Finset.disjoint_left.mp hdisj hl⟩,
      fun ⟨hlL, hn2⟩ ↦ ?_⟩
    rw [← hunion] at hlL
    exact (Finset.mem_union.mp hlL).resolve_right hn2
  · intro heq
    change S₁ = L \ S₂ at heq
    refine ⟨Finset.disjoint_left.mpr fun l hl1 ↦ (Finset.mem_sdiff.mp (heq ▸ hl1)).2, ?_⟩
    ext l
    rw [Finset.mem_union, heq, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left (basicDualZeroLeaders_subset n α L C₂ ·),
      fun hlL ↦ by by_cases hl2 : l ∈ S₂ <;> [exact Or.inr hl2; exact Or.inl ⟨hlL, hl2⟩]⟩

end BasicDualZeroTheory

/-! ### 4. Separable Trace Representation and Normal-Element Linear Independence -/

section TraceRepresentation

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

private lemma euclideanDual_biSup {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    (s : Finset κ) (D : κ → Submodule R (ι → R)) :
    Submodule.euclideanDual (⨆ i ∈ s, D i) = ⨅ i ∈ s, Submodule.euclideanDual (D i) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun i hi y hy ↦ ?_
    rw [Submodule.mem_euclideanDual] at hy ⊢
    intro z hz
    exact hy z (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hz))
  · intro x hx
    rw [Submodule.mem_euclideanDual]
    intro y hy
    have hiSup : (⨆ i ∈ s, D i) = ⨆ i : s, D i := (iSup_subtype'' (s : Set κ) D).symm
    have hy' : y ∈ ⨆ i : s, D i := by rwa [← hiSup]
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hy'
    obtain ⟨f, hf_mem, rfl⟩ := hy'
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact Submodule.mem_euclideanDual.mp
      ((iInf₂_le i.val i.property :
        (⨅ j ∈ s, Submodule.euclideanDual (D j)) ≤ Submodule.euclideanDual (D i.val)) hx)
      (f i) (hf_mem i)

omit [Fintype F] [Finite E] in
private lemma iInf_cyclicCodeOfGenPoly {n : ℕ} {κ : Type*} (s : Finset κ) (p : κ → F[X])
    (hcop : (s : Set κ).Pairwise fun i j ↦ IsCoprime (p i) (p j)) :
    (⨅ i ∈ s, cyclicCodeOfGenPoly n (p i)) = cyclicCodeOfGenPoly n (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.prod_insert ha,
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))),
      cyclicCodeOfGenPoly_inf]
    have hcop_prod : IsCoprime (p a) (∏ i ∈ s, p i) :=
      IsCoprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun heq ↦ ha (heq ▸ hi))
    have hassoc : Associated (EuclideanDomain.lcm (p a) (∏ i ∈ s, p i)) (p a * ∏ i ∈ s, p i) :=
      associated_of_dvd_dvd (EuclideanDomain.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        (hcop_prod.mul_dvd (EuclideanDomain.dvd_lcm_left _ _) (EuclideanDomain.dvd_lcm_right _ _))
    ext v
    rw [mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly]
    exact hassoc.dvd_iff_dvd_left

private lemma cyclicCode_eq_iSup_cyclicEvalCode_trace_aux {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C = ⨆ l ∈ basicDualZeroLeaders n α L C,
      cyclicEvalCode n (α ^ l.val) (Algebra.trace F E) := by
  have htr_ne : Algebra.trace F E ≠ 0 := by
    obtain ⟨β, hβ⟩ := FiniteField.exists_isNormalElement F E
    exact fun h0 ↦ hβ.trace_ne_zero F (by rw [h0, LinearMap.zero_apply])
  have hdual :
      Submodule.euclideanDual
        (⨆ l ∈ basicDualZeroLeaders n α L C,
          cyclicEvalCode n (α ^ l.val) (Algebra.trace F E)) =
        Submodule.euclideanDual C := by
    rw [euclideanDual_biSup]
    have hterm : ∀ l ∈ basicDualZeroLeaders n α L C,
        Submodule.euclideanDual (cyclicEvalCode n (α ^ l.val) (Algebra.trace F E)) =
          cyclicCodeOfGenPoly n (minpoly F (α ^ l.val)) := fun l _ ↦
      euclideanDual_cyclicEvalCode_of_irreducible htr_ne
        (minpoly_pow_monic hα l) (minpoly_pow_irreducible hα l) (minpoly.aeval F _)
    rw [iInf_congr fun l ↦ iInf_congr fun hl ↦ hterm l hl]
    have hpair : ((basicDualZeroLeaders n α L C : Set (ZMod n))).Pairwise fun l₁ l₂ ↦
        IsCoprime (minpoly F (α ^ l₁.val)) (minpoly F (α ^ l₂.val)) :=
      (pairwise_isCoprime_minpoly_on_transversal hα hL).mono
        (Finset.coe_subset.mpr (basicDualZeroLeaders_subset n α L C))
    rw [iInf_cyclicCodeOfGenPoly (basicDualZeroLeaders n α L C)
        (fun l ↦ minpoly F (α ^ l.val)) hpair,
      ← reciprocal_parityCheckPoly_eq_prod_minpoly hα hL hC,
      ← euclideanDual_eq_cyclicCodeOfGenPoly_reciprocal hC]
  have h1 := congrArg Submodule.euclideanDual hdual
  rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_euclideanDual] at h1
  exact h1.symm

/-- **Separable trace representation of cyclic codes**: for `n = q ^ m - 1` (`q = Fintype.card F`,
`m = Module.finrank F E`), primitive `n`-th root of unity `α : E`, transversal `L`, and cyclic
code `C ≤ Fin n → F`, `C` equals
`⨆ l ∈ basicDualZeroLeaders n α L C, cyclicEvalCode n (α ^ l.val) (Algebra.trace F E)`. -/
theorem cyclicCode_eq_iSup_cyclicEvalCode_trace
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal
      (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) L)
    {C : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))}
    (hC : IsCyclicCode C) :
    C = ⨆ l ∈ basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C,
      cyclicEvalCode (Fintype.card F ^ Module.finrank F E - 1) (α ^ l.val) (Algebra.trace F E) := by
  have hn_pos : 0 < Fintype.card F ^ Module.finrank F E - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card Module.finrank_pos.ne')
  have hn_ne : NeZero (Fintype.card F ^ Module.finrank F E - 1) := ⟨hn_pos.ne'⟩
  exact cyclicCode_eq_iSup_cyclicEvalCode_trace_aux hα hL hC

private lemma mem_cyclicCode_iff_exists_trace_sum_aux {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) (v : Fin n → F) :
    v ∈ C ↔
      ∃ lam : basicDualZeroLeaders n α L C → E,
        v = fun i : Fin n ↦
          Algebra.trace F E (∑ l : basicDualZeroLeaders n α L C,
            lam l * (α ^ (i : ℕ)) ^ (l : ZMod n).val) := by
  classical
  set S := basicDualZeroLeaders n α L C
  have hiSup :
      (⨆ l ∈ S, cyclicEvalCode n (α ^ l.val) (Algebra.trace F E)) =
        ⨆ l : S, cyclicEvalCode n (α ^ (l : ZMod n).val) (Algebra.trace F E) :=
    (iSup_subtype'' (S : Set (ZMod n))
      (fun l ↦ cyclicEvalCode n (α ^ l.val) (Algebra.trace F E))).symm
  conv_lhs => rw [cyclicCode_eq_iSup_cyclicEvalCode_trace_aux hα hL hC, hiSup]
  constructor
  · intro hv
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hv
    obtain ⟨f, hf_mem, hf_sum⟩ := hv
    have hcoeff : ∀ l : S, ∃ c : E,
        cyclicEvalMap n (α ^ (l : ZMod n).val) (Algebra.trace F E) c = f l :=
      fun l ↦ (mem_cyclicEvalCode_iff).mp (hf_mem l)
    choose lam hlam using hcoeff
    refine ⟨lam, ?_⟩
    ext i
    rw [← hf_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hlam l, cyclicEvalMap_apply, pow_right_comm]
  · rintro ⟨lam, rfl⟩
    have heq :
        (fun i : Fin n ↦
          Algebra.trace F E (∑ l : S, lam l * (α ^ (i : ℕ)) ^ (l : ZMod n).val)) =
          ∑ l : S, cyclicEvalMap n (α ^ (l : ZMod n).val) (Algebra.trace F E) (lam l) := by
      ext i
      rw [Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [cyclicEvalMap_apply, pow_right_comm]
    rw [heq]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.mem_iSup_of_mem l (cyclicEvalMap_mem_cyclicEvalCode n _ _ (lam l))

/-- Elementwise trace representation of a cyclic code `C` of length `n = q ^ m - 1` over `F`. -/
theorem mem_cyclicCode_iff_exists_trace_sum
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal
      (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) L)
    {C : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))}
    (hC : IsCyclicCode C) (v : Fin (Fintype.card F ^ Module.finrank F E - 1) → F) :
    v ∈ C ↔
      ∃ lam : basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C → E,
        v = fun i : Fin (Fintype.card F ^ Module.finrank F E - 1) ↦
          Algebra.trace F E
            (∑ l : basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C,
              lam l *
                (α ^ (i : ℕ)) ^ (l : ZMod (Fintype.card F ^ Module.finrank F E - 1)).val) := by
  have hn_pos : 0 < Fintype.card F ^ Module.finrank F E - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card Module.finrank_pos.ne')
  have hn_ne : NeZero (Fintype.card F ^ Module.finrank F E - 1) := ⟨hn_pos.ne'⟩
  exact mem_cyclicCode_iff_exists_trace_sum_aux hα hL hC v

/-- **Linear independence of normal trace codewords**: for a normal element `β : E` over `F`
(`q = Fintype.card F`, `m = Module.finrank F E`, `n = q ^ m - 1`) and positive integers `k, l`
in disjoint $q$-cyclotomic cosets modulo `n`, the vectors
`fun x : Eˣ ↦ Algebra.trace F E (β * (x : E) ^ k)` and
`fun x : Eˣ ↦ Algebra.trace F E (β * (x : E) ^ l)` are `F`-linearly independent. -/
theorem linearIndependent_trace_normal_pair {β : E} (hβ : FiniteField.IsNormalElement F β)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hdisj : Disjoint
      (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) k)
      (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) l)) :
    LinearIndependent F
      (![fun x : Eˣ ↦ Algebra.trace F E (β * (x : E) ^ k),
         fun x : Eˣ ↦ Algebra.trace F E (β * (x : E) ^ l)] : Fin 2 → Eˣ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set q := Fintype.card F
  set m := Module.finrank F E
  set n := q ^ m - 1
  let exp : Fin 2 → ℕ := ![k, l]
  let lam : Fin 2 → E := ![c 0 • β, c 1 • β]
  have hexp_pos : ∀ j : Fin 2, 0 < exp j := fun j ↦ by fin_cases j <;> assumption
  have hdisj_pair : Pairwise fun j₁ j₂ : Fin 2 ↦
      Disjoint (ZMod.cyclotomicCoset n q (exp j₁)) (ZMod.cyclotomicCoset n q (exp j₂)) := by
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [exp, hdisj.symm]
  have hall_zero : ∀ x : E, Algebra.trace F E (∑ j : Fin 2, lam j * x ^ exp j) = 0 := by
    intro x
    rw [Fin.sum_univ_two]
    dsimp only [exp, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_pow hk.ne', zero_pow hl.ne', mul_zero, mul_zero, add_zero, map_zero]
    · set u : Eˣ := Units.mk0 x hx0
      have hcu := congrFun hc u
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply] at hcu
      change c 0 • Algebra.trace F E (β * x ^ k) + c 1 • Algebra.trace F E (β * x ^ l) = 0 at hcu
      rw [map_add, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, map_smul, map_smul, hcu]
  have hzero_tr :=
    (FiniteField.forall_trace_mul_pow_eq_zero_iff exp hexp_pos hdisj_pair lam).mp hall_zero
  intro j
  have htr_j := hzero_tr j
  have htr_full : Algebra.trace F E (lam j) = 0 := by
    rw [← Algebra.trace_trace (R := F)
      (S := IntermediateField.frobeniusPow F E (ZMod.cyclotomicCoset n q (exp j)).card)
      (T := E) (lam j), htr_j, map_zero]
  have hsmul : Algebra.trace F E (lam j) = c j * Algebra.trace F E β := by
    fin_cases j <;> dsimp [lam] <;> rw [map_smul, smul_eq_mul]
  rw [hsmul, mul_eq_zero] at htr_full
  exact htr_full.resolve_right (hβ.trace_ne_zero F)

end TraceRepresentation

/-! ### 5. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- Positive LCP witness over `ZMod 2` at length `3`: the cyclic codes generated by `X - 1`
and `X ^ 2 + X + 1` form a non-trivial linear complementary pair. -/
theorem isLCP_cyclicCodeOfGenPoly_zmod_two_fin_three :
    let C₁ : LinearCode (ZMod 2) (Fin 3) := cyclicCodeOfGenPoly 3 (X - 1)
    let C₂ : LinearCode (ZMod 2) (Fin 3) := cyclicCodeOfGenPoly 3 (X ^ 2 + X + 1)
    PaperLib.Submodule.IsLCP C₁ C₂ ∧ C₁ ≠ ⊥ ∧ C₂ ≠ ⊥ := by
  intro C₁ C₂
  have h2F : (2 : ZMod 2) = 0 := rfl
  have h2 : (2 : (ZMod 2)[X]) = 0 := by rw [← map_ofNat C 2, h2F, map_zero]
  have hmul : (X - 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 - 1 := by ring
  have hdvd1 : (X - 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := ⟨X ^ 2 + X + 1, hmul.symm⟩
  have hdvd2 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 :=
    ⟨X - 1, hmul.symm.trans (mul_comm _ _)⟩
  have hcop : IsCoprime (X - 1 : (ZMod 2)[X]) (X ^ 2 + X + 1) := ⟨X, 1, by
    calc (X : (ZMod 2)[X]) * (X - 1) + 1 * (X ^ 2 + X + 1)
      _ = (2 : (ZMod 2)[X]) * X ^ 2 + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]⟩
  have hinf : C₁ ⊓ C₂ = ⊥ := by
    rw [eq_bot_iff, ← cyclicCodeOfGenPoly_X_pow_sub_one (R := ZMod 2) (n := 3)]
    intro v ⟨hv1, hv2⟩
    dsimp only [C₁, C₂] at hv1 hv2
    rw [SetLike.mem_coe, mem_cyclicCodeOfGenPoly] at hv1 hv2
    rw [mem_cyclicCodeOfGenPoly, ← hmul]
    exact hcop.mul_dvd hv1 hv2
  have hdeg1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 2)
  have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_add_C (1 : ZMod 2)
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_X_pow]; decide),
      natDegree_X_pow]
  have hfin1 : Module.finrank (ZMod 2) C₁ = 2 := by rw [finrank_cyclicCodeOfGenPoly hdvd1, hdeg1]
  have hfin2 : Module.finrank (ZMod 2) C₂ = 1 := by rw [finrank_cyclicCodeOfGenPoly hdvd2, hdeg2]
  have hsum : Module.finrank (ZMod 2) C₁ + Module.finrank (ZMod 2) C₂ =
      Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [hfin1, hfin2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨(PaperLib.Submodule.isLCP_iff_inf_eq_bot_of_finrank_add_eq hsum).mpr hinf,
    fun h ↦ by rw [h, finrank_bot] at hfin1; exact absurd hfin1 (by decide),
    fun h ↦ by rw [h, finrank_bot] at hfin2; exact absurd hfin2 (by decide)⟩

private lemma exists_omega_galoisField_two_two :
    ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard]; exact lt_of_le_of_lt Finset.card_le_two (by decide)
  obtain ⟨ω, -, hω_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω_not
  have hω3 : ω ^ 3 = 1 := by simpa [hcard] using FiniteField.pow_card_sub_one_eq_one ω hω_not.1
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
  exact ⟨ω, hω_not.1, hω_not.2, hω3, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_not.2)⟩

private lemma reciprocal_X_sub_C {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (X - C a : F[X]).reciprocal = X - C a⁻¹ := by
  have hc0 : (X - C a : F[X]).coeff 0 ≠ 0 := by simp [ha]
  have hmon : (X - C a : F[X]).reciprocal.Monic := Polynomial.monic_reciprocal hc0
  have hdeg : (X - C a : F[X]).reciprocal.natDegree = 1 :=
    (Polynomial.natDegree_reciprocal hc0).trans (natDegree_X_sub_C a)
  have hroot : ((X - C a : F[X]).reciprocal).IsRoot a⁻¹ := by
    simpa [IsRoot.def] using (Polynomial.aeval_reciprocal_eq_zero_iff hc0 (inv_ne_zero ha)).mpr
      (by simp)
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C a⁻¹) hmon
    (dvd_iff_isRoot.mpr hroot) (by rw [hdeg, natDegree_X_sub_C])

/-- Positive 1-dimensional hull witness over `GaloisField 2 2` at length `3`: there exists a
cyclic code `C : LinearCode (GaloisField 2 2) (Fin 3)` satisfying `C.IsOneDimHull`. -/
theorem exists_isOneDimHull_cyclicCode_galoisField_two_two :
    ∃ C : LinearCode (GaloisField 2 2) (Fin 3), IsCyclicCode C ∧ C.IsOneDimHull := by
  obtain ⟨ω, hω0, _, hω3, hω⟩ := exists_omega_galoisField_two_two
  have hω2_inv : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hω3])
  set g : (GaloisField 2 2)[X] := X - C ω
  set h : (GaloisField 2 2)[X] := (X - 1 : (GaloisField 2 2)[X]) * (X - C (ω ^ 2))
  have hgh : g * h = X ^ 3 - 1 := by
    have hsum3 : ω ^ 3 + ω ^ 2 + ω = 0 := by linear_combination ω * hω
    calc g * h
      _ = X ^ 3 - C (ω ^ 2 + ω + 1) * X ^ 2 + C (ω ^ 3 + ω ^ 2 + ω) * X - C (ω ^ 3) := by
        dsimp only [g, h]; simp only [map_add, map_pow, map_one]; ring
      _ = X ^ 3 - 1 := by rw [hω, hsum3, hω3, map_zero, map_one]; ring
  have hdvd : g ∣ X ^ 3 - 1 := ⟨h, hgh.symm⟩
  set C : LinearCode (GaloisField 2 2) (Fin 3) := cyclicCodeOfGenPoly 3 g
  have hC : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hdvd
  have hpar : parityCheckPoly 3 C = h := by
    rw [parityCheckPoly_def, genPoly_eq_of_monic_of_dvd (monic_X_sub_C ω) hdvd, ← hgh,
      mul_div_cancel_left₀ _ (monic_X_sub_C ω).ne_zero]
  have hrec : h.reciprocal = (X - 1) * g := by
    have h1 : (X - 1 : (GaloisField 2 2)[X]).reciprocal = X - 1 := by
      simpa only [C_1, inv_one] using reciprocal_X_sub_C (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)
    dsimp only [h, g]
    rw [Polynomial.reciprocal_mul, h1, reciprocal_X_sub_C (pow_ne_zero 2 hω0), hω2_inv]
  have hdual : Submodule.euclideanDual C = cyclicCodeOfGenPoly 3 ((X - 1) * g) := by
    rw [euclideanDual_eq_cyclicCodeOfGenPoly_reciprocal hC, hpar, hrec]
  have hhull : C.hull = Submodule.euclideanDual C := by
    rw [Submodule.hull_def, inf_eq_right.mpr
      (hdual ▸ cyclicCodeOfGenPoly_antitone (dvd_mul_left g (X - 1)))]
  have hdeg_dual : ((X - 1 : (GaloisField 2 2)[X]) * g).natDegree = 2 := by
    rw [natDegree_mul (by simpa only [C_1] using (monic_X_sub_C (1 : GaloisField 2 2)).ne_zero)
      (monic_X_sub_C ω).ne_zero,
      show (X - 1 : (GaloisField 2 2)[X]).natDegree = 1 by
        simpa only [C_1] using natDegree_X_sub_C (1 : GaloisField 2 2), natDegree_X_sub_C]
  have hdvd_dual : (X - 1 : (GaloisField 2 2)[X]) * g ∣ X ^ 3 - 1 :=
    hrec ▸ Polynomial.reciprocal_dvd_X_pow_sub_one ⟨g, hgh.symm.trans (mul_comm g h)⟩
  exact ⟨C, hC, Submodule.isOneDimHull_def.mpr (by
    rw [hhull, hdual, finrank_cyclicCodeOfGenPoly hdvd_dual, hdeg_dual])⟩

/-- Negative 1-dimensional hull witness over `ZMod 2` at length `3`: no cyclic code of length
`3` over `ZMod 2` has a 1-dimensional hull. -/
theorem not_exists_isOneDimHull_cyclicCode_zmod_two_fin_three :
    ¬ ∃ C : LinearCode (ZMod 2) (Fin 3), IsCyclicCode C ∧ C.IsOneDimHull := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  obtain ⟨ω, _, hω1, hω3, _⟩ := exists_omega_galoisField_two_two
  have hω_prim : IsPrimitiveRoot ω 3 :=
    { pow_eq_one := hω3
      dvd_of_pow_eq_one := fun l hl ↦ by
        have hl_mod : ω ^ (l % 3) = 1 := by
          calc ω ^ (l % 3)
            _ = (ω ^ 3) ^ (l / 3) * ω ^ (l % 3) := by rw [hω3, one_pow, one_mul]
            _ = ω ^ l := by rw [← pow_mul, ← pow_add, Nat.div_add_mod l 3]
            _ = 1 := hl
        match hm : l % 3 with
        | 0 => exact Nat.dvd_of_mod_eq_zero hm
        | 1 => exact absurd (by simpa [hm] using hl_mod) hω1
        | 2 =>
          rw [hm] at hl_mod
          exact absurd (calc ω = ω * 1 := (mul_one ω).symm
            _ = ω * ω ^ 2 := by rw [hl_mod]
            _ = ω ^ 3 := by ring
            _ = 1 := hω3) hω1
        | k + 3 => exact absurd (Nat.mod_lt l (by decide : 0 < 3)) (by omega) }
  have hL : ZMod.IsCyclotomicTransversal 3 (Fintype.card (ZMod 2))
      (ZMod.cyclotomicCosetLeaders 3 2) := by
    rw [ZMod.card 2]
    exact ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders 3 2 (by decide)
  rintro ⟨C, hC, h1⟩
  exact not_isOneDimHull_of_card_eq_two (F := ZMod 2) (E := GaloisField 2 2) (ZMod.card 2)
    hω_prim hL hC h1

end ConcreteWitnesses

end PaperLib.InformationTheory
