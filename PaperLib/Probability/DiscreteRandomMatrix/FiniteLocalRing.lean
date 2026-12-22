module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.TotalVariation
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Positivity
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Random Matrix Ensembles and Fourier Estimates over Finite Local Rings

This module provides paper-independent infrastructure for discrete random matrix ensembles over
finite rings and finite local rings, building on `PMF.uniformFintype`,
`ProbabilityTheory.pmfL2Norm`, and `TauCeti.elementarySubgroup`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Matrix.specialLinearSubgroup`, `Matrix.elementarySubgroup_le_specialLinearSubgroup`: image of
  `SL_n(R)` inside `GL_n(R)` and the inclusion `E_n(R) ≤ SL_n(R)`.
* `ProbabilityTheory.iidMatrixPMF`, `ProbabilityTheory.uniformMatrixPMF`,
  `ProbabilityTheory.haarSubgroupPMF`, `ProbabilityTheory.haarElementaryPMF`,
  `ProbabilityTheory.haarSLPMF`: i.i.d., uniform, and subgroup Haar matrix ensembles with left/right
  invariance and Haar absorption laws.
* `ZMod.ringChar_residueField_primePow`, `ZMod.subring_eq_top`, `ZMod.card_addSubgroup_primePow`:
  residue field characteristic, subring triviality, and additive subgroup count `a + 1` of
  `ZMod (p ^ a)`.
* `ProbabilityTheory.NotConcentratedModMaximalIdeal`, `ProbabilityTheory.NotAffineProperSubring`:
  entry-distribution non-degeneracy conditions modulo the maximal ideal and off affine translates of
  proper subrings, together with the `ℓ^2`-norm and unit-difference characterizations.
* `ProbabilityTheory.pmfAddCharExpect`, `ProbabilityTheory.maxNonUnitFourierNorm`,
  `ProbabilityTheory.polyOverExpSet`, `ProbabilityTheory.polyOverExpSup`,
  `ProbabilityTheory.kConstantUpperBound`: additive-character Fourier expectations on finite rings
  and polynomial-over-exponential constant bounds.

## References

* J. Bourgain, V. H. Vu, and P. M. Wood, "On the singularity probability of discrete random
  matrices", *J. Funct. Anal.* **258** (2010), 559–603, doi:10.1016/j.jfa.2009.04.016.
* P. Diaconis and M. Shahshahani, "Generating a random permutation with random transpositions",
  *Z. Wahrsch. Verw. Gebiete* **57** (1981), 159–179, doi:10.1007/bf00535487.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American
  Mathematical Society, 2008, doi:10.1090/mbk/058.
* T. Tao, *Topics in Random Matrix Theory*, American Mathematical Society, 2012,
  doi:10.1090/gsm/132.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.
* Nikita Lvov, *Quantitative universality for products of i.i.d. random matrices*,
  arXiv:2609.10899 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped BigOperators ENNReal MatrixGroups

namespace PMF

/-- Pushing `PMF.uniformFintype α` forward along any bijection `e : α ≃ β` yields
`PMF.uniformFintype β`. -/
theorem uniformFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm y)
      (fun x _ hx => by
        have hne : y ≠ e x := fun h => hx (e.symm_apply_eq.mpr h).symm
        simp [hne])
      (fun h => False.elim (h (Finset.mem_univ _)))]
  simp [PMF.uniformFintype_apply, Fintype.card_congr e]

end PMF

namespace Matrix

/-- The image of `SL_n(R)` inside `GL_n(R)` as a subgroup. -/
def specialLinearSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) :=
  (Matrix.SpecialLinearGroup.toGL :
    Matrix.SpecialLinearGroup (Fin n) R →* GL (Fin n) R).range

/-- Definitional unfolding of `Matrix.specialLinearSubgroup`. -/
lemma specialLinearSubgroup_def (n : ℕ) (R : Type*) [CommRing R] :
    specialLinearSubgroup n R =
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin n) R →* GL (Fin n) R).range := by
  unfold specialLinearSubgroup
  rfl

/-- Membership in `Matrix.specialLinearSubgroup n R` characterizes invertible matrices of
determinant `1`. -/
@[simp]
theorem mem_specialLinearSubgroup_iff {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    g ∈ specialLinearSubgroup n R ↔ g.det = 1 := by
  rw [specialLinearSubgroup_def]
  constructor
  · rintro ⟨s, rfl⟩
    exact Units.ext (by simp)
  · intro hdet
    have hker : g ∈ (Matrix.GeneralLinearGroup.det : GL (Fin n) R →* Rˣ).ker := hdet
    obtain ⟨s, hs⟩ := Matrix.SpecialLinearGroup.toGLKerEquiv.surjective ⟨g, hker⟩
    exact ⟨s, congrArg Subtype.val hs⟩

/-- Over a commutative ring `R`, the elementary transvection subgroup `E_n(R)` is contained in
`SL_n(R)` inside `GL_n(R)`. -/
theorem elementarySubgroup_le_specialLinearSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    TauCeti.elementarySubgroup (Fin n) R ≤ specialLinearSubgroup n R := by
  rw [TauCeti.elementarySubgroup_le_iff, specialLinearSubgroup_def]
  intro i j hij a
  refine ⟨Matrix.SpecialLinearGroup.transvection hij a, ?_⟩
  ext r c
  simp [Matrix.SpecialLinearGroup.toGL, Matrix.SpecialLinearGroup.transvection_coe,
    TauCeti.coe_transvectionUnit_eq_one_add_single]

end Matrix

namespace ZMod

section LocalStructure

/-- The residue field of `ZMod (p ^ a)` has ring characteristic `p`. -/
theorem ringChar_residueField_primePow (p a : ℕ) [Fact p.Prime] [NeZero a] :
    ringChar (IsLocalRing.ResidueField (ZMod (p ^ a))) = p := by
  have hchar : CharP (IsLocalRing.ResidueField (ZMod (p ^ a))) p :=
    RingHom.charP (ZMod.residueFieldRingEquiv p a).toRingHom (RingHom.injective _) p
  exact ringChar.eq_iff.mpr hchar

/-- Every subring of `ZMod n` is the whole ring `⊤`. -/
theorem subring_eq_top (n : ℕ) (S : Subring (ZMod n)) : S = ⊤ := by
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact intCast_mem S k

/-- The number of additive subgroups of `ZMod (p ^ a)` is `a + 1` for every prime `p` and
`a : ℕ`. -/
theorem card_addSubgroup_primePow (p a : ℕ) [Fact p.Prime] :
    Nat.card (AddSubgroup (ZMod (p ^ a))) = a + 1 := by
  have hp : p.Prime := Fact.out
  have hpow_pos : 0 < p ^ a := pow_pos hp.pos a
  have _ : NeZero (p ^ a) := ⟨hpow_pos.ne'⟩
  let G := Multiplicative (ZMod (p ^ a))
  have _ : IsCyclic G := by
    rw [isCyclic_multiplicative_iff]
    exact ⟨⟨(1 : ZMod (p ^ a)), fun x => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨k, by simp⟩⟩⟩
  let φ : Fin (a + 1) → Subgroup G := fun m =>
    Subgroup.zpowers (Multiplicative.ofAdd (((p ^ (a - m.val) : ℕ) : ZMod (p ^ a))))
  have hcard_φ : ∀ m : Fin (a + 1), Nat.card (φ m) = p ^ m.val := by
    intro m
    dsimp [φ]
    rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hpow_pos.ne']
    have hm : m.val ≤ a := Nat.le_of_lt_succ m.isLt
    have hdvd : p ^ (a - m.val) ∣ p ^ a := Nat.pow_dvd_pow p (Nat.sub_le a m.val)
    rw [Nat.gcd_eq_right hdvd]
    have hmul : p ^ a = p ^ m.val * p ^ (a - m.val) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    rw [hmul, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  have hbij : Function.Bijective φ := by
    constructor
    · intro m₁ m₂ hm
      have hcard : p ^ m₁.val = p ^ m₂.val := by
        rw [← hcard_φ m₁, ← hcard_φ m₂, hm]
      exact Fin.ext (Nat.pow_right_injective hp.two_le hcard)
    · intro H
      have hdvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
      have hcardG : Nat.card G = p ^ a := Nat.card_zmod (p ^ a)
      rw [hcardG, Nat.dvd_prime_pow hp] at hdvd
      rcases hdvd with ⟨m, hm_le, hm_eq⟩
      refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
      exact IsCyclic.subgroup_eq_iff_card_eq.mpr
        ((hcard_φ ⟨m, Nat.lt_succ_of_le hm_le⟩).trans hm_eq.symm)
  have heq_fin : Nat.card (Subgroup G) = a + 1 := by
    rw [← Fintype.card_fin (a + 1), ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  rw [Nat.card_congr (AddSubgroup.toSubgroup (A := ZMod (p ^ a))).toEquiv]
  exact heq_fin

end LocalStructure

end ZMod

namespace ProbabilityTheory

section MatrixEnsembles

/-- The sum of entry-product weights over all `m × n` matrices with entries in a finite type `R`
equals `1` for any `ξ : PMF R`. -/
lemma sum_matrix_prod_pmf_eq_one {R : Type*} [Fintype R] (m n : ℕ) (ξ : PMF R) :
    ∑ M : Matrix (Fin m) (Fin n) R, ∏ i : Fin m, ∏ j : Fin n, ξ (M i j) = 1 := by
  have hrow : ∀ _ : Fin m, ∑ r : Fin n → R, ∏ j : Fin n, ξ (r j) = 1 := by
    intro _
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : R) => ξ x)]
    refine Finset.prod_eq_one fun _ _ => ?_
    simpa [tsum_fintype] using ξ.tsum_coe
  have hpi :
      ∑ M : Matrix (Fin m) (Fin n) R, ∏ i : Fin m, ∏ j : Fin n, ξ (M i j) =
        ∑ M : Fin m → Fin n → R, ∏ i : Fin m, ∏ j : Fin n, ξ (M i j) :=
    Fintype.sum_bijective (fun M : Matrix (Fin m) (Fin n) R => (M : Fin m → Fin n → R))
      ⟨fun _ _ h => Matrix.ext fun i j => congrFun (congrFun h i) j,
        fun f => ⟨Matrix.of f, rfl⟩⟩
      _ _ fun _ => rfl
  rw [hpi, ← Fintype.prod_sum (fun (_ : Fin m) (r : Fin n → R) => ∏ j : Fin n, ξ (r j))]
  exact Finset.prod_eq_one fun i _ => hrow i

/-- The `PMF` of an `m × n` random matrix over a finite type `R` with i.i.d. entries distributed
according to `ξ : PMF R`. -/
noncomputable def iidMatrixPMF {R : Type*} [Fintype R] (m n : ℕ) (ξ : PMF R) :
    PMF (Matrix (Fin m) (Fin n) R) :=
  PMF.ofFintype (fun M => ∏ i : Fin m, ∏ j : Fin n, ξ (M i j))
    (sum_matrix_prod_pmf_eq_one m n ξ)

/-- Point probability of a matrix under `ProbabilityTheory.iidMatrixPMF`. -/
@[simp, grind =]
theorem iidMatrixPMF_apply {R : Type*} [Fintype R] (m n : ℕ) (ξ : PMF R)
    (M : Matrix (Fin m) (Fin n) R) :
    iidMatrixPMF m n ξ M = ∏ i : Fin m, ∏ j : Fin n, ξ (M i j) := by
  unfold iidMatrixPMF
  exact PMF.ofFintype_apply _ _

/-- The `PMF` of an `m × n` random matrix whose entries are independent and uniformly distributed
on a nonempty finite type `R`. -/
noncomputable def uniformMatrixPMF (m n : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    PMF (Matrix (Fin m) (Fin n) R) :=
  let _ : Nonempty (Matrix (Fin m) (Fin n) R) := inferInstanceAs (Nonempty (Fin m → Fin n → R))
  PMF.uniformFintype (Matrix (Fin m) (Fin n) R)

/-- Definitional unfolding of `ProbabilityTheory.uniformMatrixPMF`. -/
lemma uniformMatrixPMF_def (m n : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    uniformMatrixPMF m n R =
      @PMF.uniformFintype (Matrix (Fin m) (Fin n) R) _
        (inferInstanceAs (Nonempty (Fin m → Fin n → R))) := by
  unfold uniformMatrixPMF
  rfl

/-- Point probability under `ProbabilityTheory.uniformMatrixPMF`. -/
@[simp, grind =]
theorem uniformMatrixPMF_apply (m n : ℕ) (R : Type*) [Fintype R] [Nonempty R]
    (M : Matrix (Fin m) (Fin n) R) :
    uniformMatrixPMF m n R M = (Fintype.card (Matrix (Fin m) (Fin n) R) : ℝ≥0∞)⁻¹ := by
  let _ : Nonempty (Matrix (Fin m) (Fin n) R) := inferInstanceAs (Nonempty (Fin m → Fin n → R))
  rw [uniformMatrixPMF_def, PMF.uniformFintype_apply]

/-- An i.i.d. matrix with uniform entry distribution `PMF.uniformFintype R` equals
`ProbabilityTheory.uniformMatrixPMF m n R`. -/
theorem iidMatrixPMF_uniformFintype (m n : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    iidMatrixPMF m n (PMF.uniformFintype R) = uniformMatrixPMF m n R := by
  ext M
  have hcard : Fintype.card (Matrix (Fin m) (Fin n) R) = Fintype.card R ^ (m * n) := by
    change Fintype.card (Fin m → Fin n → R) = Fintype.card R ^ (m * n)
    simp [pow_mul']
  simp [hcard, ENNReal.inv_pow, ← pow_mul, mul_comm]

/-- The Haar (uniform) probability measure on a subgroup `H ≤ GL_n(R)` over a finite ring `R`,
pushed forward to `GL_n(R)`. -/
noncomputable def haarSubgroupPMF {n : ℕ} {R : Type*} [Ring R] [Finite R]
    (H : Subgroup (GL (Fin n) R)) : PMF (GL (Fin n) R) :=
  let _ : Fintype R := Fintype.ofFinite R
  let _ : DecidableEq R := Classical.decEq R
  let _ : Fintype H := Fintype.ofFinite H
  (PMF.uniformFintype H).map Subtype.val

/-- Pointwise mass of `ProbabilityTheory.haarSubgroupPMF`. -/
@[simp]
theorem haarSubgroupPMF_apply {n : ℕ} {R : Type*} [Ring R] [Finite R]
    (H : Subgroup (GL (Fin n) R)) [DecidablePred (· ∈ H)] (g : GL (Fin n) R) :
    haarSubgroupPMF H g = if g ∈ H then (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold haarSubgroupPMF
  let _ : Fintype H := Fintype.ofFinite H
  rw [PMF.map_apply, tsum_fintype]
  by_cases hg : g ∈ H
  · simp only [hg, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp only [↓reduceIte]
      rw [PMF.uniformFintype_apply, ← Nat.card_eq_fintype_card]
    · intro x _ hx
      have hne : g ≠ x.val := fun h => hx (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · simp only [hg, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : g ≠ x.val := fun h => hg (h ▸ x.property)
    simp [hne]

/-- The support of `ProbabilityTheory.haarSubgroupPMF H` is the underlying subgroup
`(H : Set _)`. -/
@[simp]
theorem support_haarSubgroupPMF {n : ℕ} {R : Type*} [Ring R] [Finite R]
    (H : Subgroup (GL (Fin n) R)) :
    (haarSubgroupPMF H).support = (H : Set (GL (Fin n) R)) := by
  classical
  ext g
  simp only [PMF.mem_support_iff, haarSubgroupPMF_apply, SetLike.mem_coe]
  by_cases hg : g ∈ H
  · simp [hg, ENNReal.natCast_ne_top]
  · simp [hg]

/-- The Haar (uniform) probability measure on the elementary subgroup `E_n(R) ≤ GL_n(R)`. -/
noncomputable def haarElementaryPMF (n : ℕ) (R : Type*) [Ring R] [Finite R] :
    PMF (GL (Fin n) R) :=
  haarSubgroupPMF (TauCeti.elementarySubgroup (Fin n) R)

/-- Definitional unfolding of `ProbabilityTheory.haarElementaryPMF`. -/
lemma haarElementaryPMF_def (n : ℕ) (R : Type*) [Ring R] [Finite R] :
    haarElementaryPMF n R = haarSubgroupPMF (TauCeti.elementarySubgroup (Fin n) R) := by
  unfold haarElementaryPMF
  rfl

/-- The Haar (uniform) probability measure on `SL_n(R)` over a finite commutative ring `R`. -/
noncomputable def haarSLPMF (n : ℕ) (R : Type*) [CommRing R] [Finite R] :
    PMF (Matrix.SpecialLinearGroup (Fin n) R) :=
  let _ : Fintype R := Fintype.ofFinite R
  let _ : DecidableEq R := Classical.decEq R
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) R) := Fintype.ofFinite _
  PMF.uniformFintype (Matrix.SpecialLinearGroup (Fin n) R)

/-- Pointwise mass of `ProbabilityTheory.haarSLPMF`. -/
@[simp]
theorem haarSLPMF_apply (n : ℕ) (R : Type*) [CommRing R] [Finite R]
    (g : Matrix.SpecialLinearGroup (Fin n) R) :
    haarSLPMF n R g = (Nat.card (Matrix.SpecialLinearGroup (Fin n) R) : ℝ≥0∞)⁻¹ := by
  unfold haarSLPMF
  let _ : Fintype R := Fintype.ofFinite R
  let _ : DecidableEq R := Classical.decEq R
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) R) := Fintype.ofFinite _
  rw [PMF.uniformFintype_apply, ← Nat.card_eq_fintype_card]

/-- Pushing `ProbabilityTheory.haarSLPMF n R` into `GL_n(R)` yields
`ProbabilityTheory.haarSubgroupPMF (Matrix.specialLinearSubgroup n R)`. -/
theorem haarSLPMF_map_toGL (n : ℕ) (R : Type*) [CommRing R] [Finite R] :
    (haarSLPMF n R).map Matrix.SpecialLinearGroup.toGL =
      haarSubgroupPMF (Matrix.specialLinearSubgroup n R) := by
  classical
  let e : Matrix.SpecialLinearGroup (Fin n) R ≃ Matrix.specialLinearSubgroup n R :=
    Equiv.ofInjective Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
  ext g
  rw [PMF.map_apply, haarSubgroupPMF_apply]
  have hecard : Nat.card (Matrix.SpecialLinearGroup (Fin n) R) =
      Nat.card (Matrix.specialLinearSubgroup n R) :=
    Nat.card_congr e
  by_cases hg : g ∈ Matrix.specialLinearSubgroup n R
  · simp only [hg, ↓reduceIte]
    obtain ⟨s, hs⟩ := hg
    let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) R) := Fintype.ofFinite _
    rw [tsum_fintype, Finset.sum_eq_single s]
    · simp only [hs, ↓reduceIte]
      rw [haarSLPMF_apply, hecard]
    · intro x _ hx
      have hne : g ≠ (x : GL (Fin n) R) := fun h =>
        hx (Matrix.SpecialLinearGroup.toGL_injective (hs.trans h).symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · simp only [hg, ↓reduceIte]
    let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) R) := Fintype.ofFinite _
    rw [tsum_fintype]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : g ≠ (x : GL (Fin n) R) := fun h =>
      hg (h ▸ ⟨x, rfl⟩)
    simp [hne]

/-- Left multiplication by an element `h ∈ H` leaves `ProbabilityTheory.haarSubgroupPMF H`
invariant. -/
theorem haarSubgroupPMF_map_mul_left {n : ℕ} {R : Type*} [Ring R] [Finite R]
    (H : Subgroup (GL (Fin n) R)) {h : GL (Fin n) R} (hh : h ∈ H) :
    (haarSubgroupPMF H).map (fun g => h * g) = haarSubgroupPMF H := by
  classical
  ext g
  rw [PMF.map_apply, haarSubgroupPMF_apply]
  let _ : Fintype (GL (Fin n) R) := Fintype.ofFinite _
  rw [tsum_fintype]
  by_cases hg : g ∈ H
  · simp only [hg, ↓reduceIte]
    rw [Finset.sum_eq_single (h⁻¹ * g)]
    · simp [H.mul_mem (H.inv_mem hh) hg]
    · intro x _ hx
      have hne : g ≠ h * x := fun heq => hx (by rw [heq, inv_mul_cancel_left])
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hg, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ H
    · have hne : g ≠ h * x := fun heq => hg (heq ▸ H.mul_mem hh hx)
      simp [hne]
    · simp [hx]

/-- Right multiplication by an element `h ∈ H` leaves `ProbabilityTheory.haarSubgroupPMF H`
invariant. -/
theorem haarSubgroupPMF_map_mul_right {n : ℕ} {R : Type*} [Ring R] [Finite R]
    (H : Subgroup (GL (Fin n) R)) {h : GL (Fin n) R} (hh : h ∈ H) :
    (haarSubgroupPMF H).map (fun g => g * h) = haarSubgroupPMF H := by
  classical
  ext g
  rw [PMF.map_apply, haarSubgroupPMF_apply]
  let _ : Fintype (GL (Fin n) R) := Fintype.ofFinite _
  rw [tsum_fintype]
  by_cases hg : g ∈ H
  · simp only [hg, ↓reduceIte]
    rw [Finset.sum_eq_single (g * h⁻¹)]
    · simp [H.mul_mem hg (H.inv_mem hh)]
    · intro x _ hx
      have hne : g ≠ x * h := fun heq => hx (by rw [heq, mul_inv_cancel_right])
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hg, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ H
    · have hne : g ≠ x * h := fun heq => hg (heq ▸ H.mul_mem hx hh)
      simp [hne]
    · simp [hx]

/-- Absorption of a subgroup Haar measure under left multiplication into a larger subgroup
`H₁ ≤ H₂`. -/
theorem haarSubgroupPMF_bind_mul_left {n : ℕ} {R : Type*} [Ring R] [Finite R]
    {H₁ H₂ : Subgroup (GL (Fin n) R)} (hH : H₁ ≤ H₂) :
    (haarSubgroupPMF H₁).bind (fun e => (haarSubgroupPMF H₂).map (fun h => e * h)) =
      haarSubgroupPMF H₂ := by
  ext g
  rw [PMF.bind_apply]
  have hcongr : (fun e : GL (Fin n) R =>
      haarSubgroupPMF H₁ e * ((haarSubgroupPMF H₂).map (fun h => e * h)) g) =
      fun e : GL (Fin n) R => haarSubgroupPMF H₁ e * haarSubgroupPMF H₂ g := by
    ext e
    by_cases he : e ∈ (haarSubgroupPMF H₁).support
    · have heH₁ : e ∈ H₁ := by simpa [support_haarSubgroupPMF] using he
      rw [haarSubgroupPMF_map_mul_left H₂ (hH heH₁)]
    · rw [PMF.mem_support_iff, not_not] at he
      simp [he]
  rw [hcongr, ENNReal.tsum_mul_right, (haarSubgroupPMF H₁).tsum_coe, one_mul]

/-- Left multiplication by an element `h ∈ SL_n(R)` leaves `ProbabilityTheory.haarSLPMF n R`
invariant. -/
theorem haarSLPMF_map_mul_left {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (h : Matrix.SpecialLinearGroup (Fin n) R) :
    (haarSLPMF n R).map (fun g => h * g) = haarSLPMF n R := by
  classical
  ext g
  rw [PMF.map_apply]
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) R) := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_eq_single (h⁻¹ * g)]
  · simp
  · intro x _ hx
    have hne : g ≠ h * x := fun heq => hx (by rw [heq, inv_mul_cancel_left])
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Right multiplication by an element `h ∈ SL_n(R)` leaves `ProbabilityTheory.haarSLPMF n R`
invariant. -/
theorem haarSLPMF_map_mul_right {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (h : Matrix.SpecialLinearGroup (Fin n) R) :
    (haarSLPMF n R).map (fun g => g * h) = haarSLPMF n R := by
  classical
  ext g
  rw [PMF.map_apply]
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) R) := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_eq_single (g * h⁻¹)]
  · simp
  · intro x _ hx
    have hne : g ≠ x * h := fun heq => hx (by rw [heq, mul_inv_cancel_right])
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Bijection on `m × n` matrices induced by right multiplication by `g : GL_n(R)`. -/
@[expose]
def mulMatrixGLRightEquiv {R : Type*} [Ring R] (m n : ℕ) (g : GL (Fin n) R) :
    Matrix (Fin m) (Fin n) R ≃ Matrix (Fin m) (Fin n) R where
  toFun M := M * (g : Matrix (Fin n) (Fin n) R)
  invFun M := M * (g⁻¹ : GL (Fin n) R).val
  left_inv M := by
    dsimp only
    rw [Matrix.mul_assoc]
    simp
  right_inv M := by
    dsimp only
    rw [Matrix.mul_assoc]
    simp

/-- Bijection on `m × n` matrices induced by left multiplication by `g : GL_m(R)`. -/
@[expose]
def mulMatrixGLLeftEquiv {R : Type*} [Ring R] (m n : ℕ) (g : GL (Fin m) R) :
    Matrix (Fin m) (Fin n) R ≃ Matrix (Fin m) (Fin n) R where
  toFun M := (g : Matrix (Fin m) (Fin m) R) * M
  invFun M := (g⁻¹ : GL (Fin m) R).val * M
  left_inv M := by
    dsimp only
    rw [← Matrix.mul_assoc]
    simp
  right_inv M := by
    dsimp only
    rw [← Matrix.mul_assoc]
    simp

/-- Right multiplication by any invertible matrix `g : GL_n(R)` preserves
`ProbabilityTheory.uniformMatrixPMF m n R`. -/
theorem uniformMatrixPMF_map_mul_gl_right {R : Type*} [Ring R] [Fintype R] [Nontrivial R]
    (m n : ℕ) (g : GL (Fin n) R) :
    (uniformMatrixPMF m n R).map (fun M => M * (g : Matrix (Fin n) (Fin n) R)) =
      uniformMatrixPMF m n R := by
  let _ : Nonempty (Matrix (Fin m) (Fin n) R) := inferInstanceAs (Nonempty (Fin m → Fin n → R))
  rw [uniformMatrixPMF_def]
  exact PMF.uniformFintype_map_equiv (mulMatrixGLRightEquiv m n g)

/-- Left multiplication by any invertible matrix `g : GL_m(R)` preserves
`ProbabilityTheory.uniformMatrixPMF m n R`. -/
theorem uniformMatrixPMF_map_mul_gl_left {R : Type*} [Ring R] [Fintype R] [Nontrivial R]
    (m n : ℕ) (g : GL (Fin m) R) :
    (uniformMatrixPMF m n R).map (fun M => (g : Matrix (Fin m) (Fin m) R) * M) =
      uniformMatrixPMF m n R := by
  let _ : Nonempty (Matrix (Fin m) (Fin n) R) := inferInstanceAs (Nonempty (Fin m → Fin n → R))
  rw [uniformMatrixPMF_def]
  exact PMF.uniformFintype_map_equiv (mulMatrixGLLeftEquiv m n g)

/-- Right multiplication by any `g : SL_n(R)` preserves
`ProbabilityTheory.uniformMatrixPMF m n R`. -/
theorem uniformMatrixPMF_map_mul_sl_right {R : Type*} [CommRing R] [Fintype R] [Nontrivial R]
    (m n : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) R) :
    (uniformMatrixPMF m n R).map (fun M => M * (g : Matrix (Fin n) (Fin n) R)) =
      uniformMatrixPMF m n R :=
  uniformMatrixPMF_map_mul_gl_right m n g.toGL

/-- Left multiplication by any `g : SL_m(R)` preserves
`ProbabilityTheory.uniformMatrixPMF m n R`. -/
theorem uniformMatrixPMF_map_mul_sl_left {R : Type*} [CommRing R] [Fintype R] [Nontrivial R]
    (m n : ℕ) (g : Matrix.SpecialLinearGroup (Fin m) R) :
    (uniformMatrixPMF m n R).map (fun M => (g : Matrix (Fin m) (Fin m) R) * M) =
      uniformMatrixPMF m n R :=
  uniformMatrixPMF_map_mul_gl_left m n g.toGL

end MatrixEnsembles

section NonDegeneracyAndFourier

/-- Condition asserting that an entry distribution `ξ` on a local ring `R` is not concentrated
on a single residue class modulo the maximal ideal `𝔪`. -/
def NotConcentratedModMaximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] (ξ : PMF R) : Prop :=
  ∀ y : IsLocalRing.ResidueField R, ξ.map (IsLocalRing.residue R) ≠ PMF.pure y

/-- Definitional unfolding of `ProbabilityTheory.NotConcentratedModMaximalIdeal`. -/
lemma notConcentratedModMaximalIdeal_def (R : Type*) [CommRing R] [IsLocalRing R] (ξ : PMF R) :
    NotConcentratedModMaximalIdeal R ξ =
      (∀ y : IsLocalRing.ResidueField R, ξ.map (IsLocalRing.residue R) ≠ PMF.pure y) := by
  unfold NotConcentratedModMaximalIdeal
  rfl

/-- Unfolding `NotConcentratedModMaximalIdeal` as an equivalence. -/
@[grind =]
lemma notConcentratedModMaximalIdeal_iff (R : Type*) [CommRing R] [IsLocalRing R] (ξ : PMF R) :
    NotConcentratedModMaximalIdeal R ξ ↔
      ∀ y : IsLocalRing.ResidueField R, ξ.map (IsLocalRing.residue R) ≠ PMF.pure y := by
  rw [notConcentratedModMaximalIdeal_def]

/-- Condition asserting that the support of `ξ` is not contained in any affine translate
`c + S` of a proper subring `S < ⊤` of `R`. -/
def NotAffineProperSubring (R : Type*) [Ring R] (ξ : PMF R) : Prop :=
  ∀ (S : Subring R) (c : R), S ≠ ⊤ → ¬ (ξ.support ⊆ {x : R | x - c ∈ S})

/-- Definitional unfolding of `ProbabilityTheory.NotAffineProperSubring`. -/
lemma notAffineProperSubring_def (R : Type*) [Ring R] (ξ : PMF R) :
    NotAffineProperSubring R ξ =
      (∀ (S : Subring R) (c : R), S ≠ ⊤ → ¬ (ξ.support ⊆ {x : R | x - c ∈ S})) := by
  unfold NotAffineProperSubring
  rfl

/-- Unfolding `NotAffineProperSubring` as an equivalence. -/
@[grind =]
lemma notAffineProperSubring_iff (R : Type*) [Ring R] (ξ : PMF R) :
    NotAffineProperSubring R ξ ↔
      ∀ (S : Subring R) (c : R), S ≠ ⊤ → ¬ (ξ.support ⊆ {x : R | x - c ∈ S}) := by
  rw [notAffineProperSubring_def]

/-- Over `ZMod n`, every distribution `ξ` automatically satisfies
`ProbabilityTheory.NotAffineProperSubring`. -/
theorem notAffineProperSubring_zmod (n : ℕ) (ξ : PMF (ZMod n)) :
    NotAffineProperSubring (ZMod n) ξ := by
  intro S _ hne
  exact False.elim (hne (ZMod.subring_eq_top n S))

/-- Over a local ring `R` with finite residue field, `NotConcentratedModMaximalIdeal R ξ` holds
if and only if `pmfL2Norm (ξ.map (IsLocalRing.residue R)) < 1`. -/
theorem notConcentratedModMaximalIdeal_iff_pmfL2Norm_lt_one
    (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] (ξ : PMF R) :
    NotConcentratedModMaximalIdeal R ξ ↔ pmfL2Norm (ξ.map (IsLocalRing.residue R)) < 1 :=
  (pmfL2Norm_lt_one_iff (ξ.map (IsLocalRing.residue R))).symm

/-- Over a local ring `R`, `NotConcentratedModMaximalIdeal R ξ` holds if and only if the support
of `ξ` contains two elements whose difference is a unit in `R`. -/
theorem notConcentratedModMaximalIdeal_iff_exists_unit_diff
    (R : Type*) [CommRing R] [IsLocalRing R] (ξ : PMF R) :
    NotConcentratedModMaximalIdeal R ξ ↔
      ∃ x₁ ∈ ξ.support, ∃ x₂ ∈ ξ.support, IsUnit (x₁ - x₂) := by
  classical
  have hunit : ∀ x₁ x₂ : R,
      IsUnit (x₁ - x₂) ↔ IsLocalRing.residue R x₁ ≠ IsLocalRing.residue R x₂ := by
    intro x₁ x₂
    rw [← IsLocalRing.notMem_maximalIdeal, not_iff_not]
    change x₁ - x₂ ∈ IsLocalRing.maximalIdeal R ↔
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) x₁ =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) x₂
    rw [Ideal.Quotient.eq]
  simp only [notConcentratedModMaximalIdeal_iff, hunit]
  constructor
  · intro h
    by_contra! hall
    obtain ⟨x₀, hx₀⟩ := ξ.support_nonempty
    let y₀ := IsLocalRing.residue R x₀
    have hzero : ∀ y ≠ y₀, (ξ.map (IsLocalRing.residue R)) y = 0 := by
      intro y hy
      rw [PMF.apply_eq_zero_iff, PMF.support_map]
      rintro ⟨x, hx, rfl⟩
      exact hy (hall x hx x₀ hx₀)
    have hone : (ξ.map (IsLocalRing.residue R)) y₀ = 1 := by
      have hsum : ∑' y, (ξ.map (IsLocalRing.residue R)) y = 1 :=
        (ξ.map (IsLocalRing.residue R)).tsum_coe
      rwa [tsum_eq_single y₀ (fun y hy => hzero y hy)] at hsum
    apply h y₀
    ext y
    by_cases hy : y = y₀
    · subst hy
      simp [hone]
    · simp [hy, hzero y hy]
  · rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩ y hpure
    have hsupp : (ξ.map (IsLocalRing.residue R)).support = {y} := by
      rw [hpure, PMF.support_pure]
    have h1 : IsLocalRing.residue R x₁ = y := by
      have : IsLocalRing.residue R x₁ ∈ (ξ.map (IsLocalRing.residue R)).support := by
        rw [PMF.support_map]
        exact ⟨x₁, hx₁, rfl⟩
      simpa [hsupp] using this
    have h2 : IsLocalRing.residue R x₂ = y := by
      have : IsLocalRing.residue R x₂ ∈ (ξ.map (IsLocalRing.residue R)).support := by
        rw [PMF.support_map]
        exact ⟨x₂, hx₂, rfl⟩
      simpa [hsupp] using this
    exact hne (h1.trans h2.symm)

/-- Equivalence between `NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ` and non-concentration
under `ZMod.castHom ... (ZMod p)`. -/
theorem notConcentratedModMaximalIdeal_zmod_iff
    (p a : ℕ) [Fact p.Prime] [NeZero a] (ξ : PMF (ZMod (p ^ a))) :
    NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ ↔
      ∀ y : ZMod p,
        ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)) ≠ PMF.pure y := by
  let e := ZMod.residueFieldRingEquiv p a
  have hcomp : (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p) : ZMod (p ^ a) → ZMod p) =
      e ∘ IsLocalRing.residue (ZMod (p ^ a)) := by
    ext x
    simp [e]
  constructor
  · intro h y hy
    apply h (e.symm y)
    have hmap : ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)) =
        (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))).map e := by
      rw [hcomp, PMF.map_comp]
    rw [hmap] at hy
    have heq := congrArg (fun ν => ν.map e.symm) hy
    simp only [PMF.map_comp, PMF.pure_map] at heq
    simpa [Function.comp_def] using heq
  · intro h y hy
    apply h (e y)
    have hmap : ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)) =
        (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))).map e := by
      rw [hcomp, PMF.map_comp]
    rw [hmap, hy, PMF.pure_map]

/-- The complex additive-character Fourier expectation `𝔼[χ(ξ)]` of a `PMF` on a finite
additive group `R`. -/
noncomputable def pmfAddCharExpect {R : Type*} [AddCommGroup R] [Finite R]
    (ξ : PMF R) (χ : AddChar R ℂ) : ℂ :=
  let _ : Fintype R := Fintype.ofFinite R
  ∑ x : R, ((ξ x).toReal : ℂ) * χ x

/-- Definitional unfolding of `ProbabilityTheory.pmfAddCharExpect`. -/
lemma pmfAddCharExpect_def {R : Type*} [AddCommGroup R] [Fintype R]
    (ξ : PMF R) (χ : AddChar R ℂ) :
    pmfAddCharExpect ξ χ = ∑ x : R, ((ξ x).toReal : ℂ) * χ x := by
  unfold pmfAddCharExpect
  have heq : Fintype.ofFinite R = ‹Fintype R› := Subsingleton.elim _ _
  rw [heq]

/-- Every complex additive character on a finite additive group takes values of norm `1`. -/
lemma norm_addChar_eq_one {R : Type*} [AddCommGroup R] [Finite R] (χ : AddChar R ℂ) (x : R) :
    ‖χ x‖ = 1 := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => k • x)
  wlog hlt : m < n with H
  · exact H χ x n m hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hkpos : 0 < n - m := Nat.sub_pos_of_lt hlt
  have hzero : (n - m) • x = 0 := by
    have hadd : (n - m) • x + m • x = n • x := by
      rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
    rw [heq] at hadd
    exact add_right_cancel (hadd.trans (zero_add (n • x)).symm)
  have hpow : (χ x) ^ (n - m) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hzero, AddChar.map_zero_eq_one]
  have hnorm_pow : ‖χ x‖ ^ (n - m) = 1 ^ (n - m) := by
    rw [← norm_pow, hpow, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hkpos.ne').mp hnorm_pow

/-- The Fourier expectation `‖𝔼[χ(ξ)]‖` is always bounded above by `1`. -/
theorem norm_pmfAddCharExpect_le_one {R : Type*} [AddCommGroup R] [Finite R]
    (ξ : PMF R) (χ : AddChar R ℂ) :
    ‖pmfAddCharExpect ξ χ‖ ≤ 1 := by
  let _ : Fintype R := Fintype.ofFinite R
  rw [pmfAddCharExpect_def]
  calc
    ‖∑ x : R, ((ξ x).toReal : ℂ) * χ x‖
      ≤ ∑ x : R, ‖((ξ x).toReal : ℂ) * χ x‖ := norm_sum_le _ _
    _ = ∑ x : R, (ξ x).toReal := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Complex.norm_real, norm_addChar_eq_one, mul_one,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ = 1 := PMF.sum_toReal_eq_one ξ

/-- If `χ x₁ ≠ χ x₂` at two support points `x₁, x₂ ∈ ξ.support`, then
`‖𝔼[χ(ξ)]‖ < 1`. -/
theorem norm_pmfAddCharExpect_lt_one_of_ne {R : Type*} [AddCommGroup R] [Finite R]
    (ξ : PMF R) (χ : AddChar R ℂ) {x₁ x₂ : R}
    (hx₁ : x₁ ∈ ξ.support) (hx₂ : x₂ ∈ ξ.support) (hne : χ x₁ ≠ χ x₂) :
    ‖pmfAddCharExpect ξ χ‖ < 1 := by
  let _ : Fintype R := Fintype.ofFinite R
  refine lt_of_le_of_ne (norm_pmfAddCharExpect_le_one ξ χ) ?_
  intro heq
  let S : ℂ := pmfAddCharExpect ξ χ
  have hS : ‖S‖ = 1 := heq
  let u : ℂ := star S
  have hu : ‖u‖ = 1 := by simp [u, hS]
  have huS : (u * S).re = 1 := by
    have hmul : u * S = (1 : ℂ) := by
      dsimp [u]
      rw [mul_comm, Complex.mul_conj', hS]
      norm_num
    simp [hmul]
  have hsum_re : ∑ x : R, (ξ x).toReal * (1 - (u * χ x).re) = 0 := by
    have hre1 : ∑ x : R, (ξ x).toReal * (u * χ x).re = (u * S).re := by
      have hS_def : S = ∑ x : R, ((ξ x).toReal : ℂ) * χ x := pmfAddCharExpect_def ξ χ
      rw [hS_def, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, mul_comm u ((ξ x).toReal : ℂ), mul_assoc, Complex.re_ofReal_mul]
    have hsplit : ∑ x : R, ((ξ x).toReal - (ξ x).toReal * (u * χ x).re) =
        ∑ x : R, (ξ x).toReal - ∑ x : R, (ξ x).toReal * (u * χ x).re :=
      Finset.sum_sub_distrib _ _
    calc
      ∑ x : R, (ξ x).toReal * (1 - (u * χ x).re)
        = ∑ x : R, ((ξ x).toReal - (ξ x).toReal * (u * χ x).re) := by
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : R, (ξ x).toReal - ∑ x : R, (ξ x).toReal * (u * χ x).re := hsplit
      _ = 1 - (u * S).re := by rw [PMF.sum_toReal_eq_one ξ, hre1]
      _ = 0 := by linarith
  have hterm_nn : ∀ x ∈ Finset.univ, 0 ≤ (ξ x).toReal * (1 - (u * χ x).re) := by
    intro x _
    have hle : (u * χ x).re ≤ 1 := by
      calc
        (u * χ x).re ≤ ‖u * χ x‖ := Complex.re_le_norm _
        _ = ‖u‖ * ‖χ x‖ := norm_mul _ _
        _ = 1 := by rw [hu, norm_addChar_eq_one, mul_one]
    exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hle)
  have hterm_zero : ∀ x : R, (ξ x).toReal * (1 - (u * χ x).re) = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_re x (Finset.mem_univ x)
  have hval_eq : ∀ x ∈ ξ.support, u * χ x = 1 := by
    intro x hx
    have hpos : 0 < (ξ x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff ξ x).mp hx) (PMF.apply_ne_top ξ x)
    have hre_eq : (u * χ x).re = 1 := by
      have hz := (mul_eq_zero.mp (hterm_zero x)).resolve_left hpos.ne'
      linarith
    have hnorm_sq : ‖u * χ x‖ ^ 2 = 1 := by
      rw [norm_mul, hu, norm_addChar_eq_one, mul_one, one_pow]
    have him_sq : (u * χ x).im ^ 2 = 0 := by
      have hns : (u * χ x).re ^ 2 + (u * χ x).im ^ 2 = ‖u * χ x‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [hre_eq, hnorm_sq, one_pow] at hns
      linarith
    have him_eq : (u * χ x).im = 0 := sq_eq_zero_iff.mp him_sq
    exact Complex.ext hre_eq him_eq
  have h1 : u * χ x₁ = 1 := hval_eq x₁ hx₁
  have h2 : u * χ x₂ = 1 := hval_eq x₂ hx₂
  have hu_ne : u ≠ 0 := by
    intro hz
    simp [hz] at hu
  exact hne (mul_left_cancel₀ hu_ne (h1.trans h2.symm))

/-- Over `ZMod (p ^ a)`, if `ξ` has two support points differing by a unit, then every nontrivial
additive character has Fourier expectation of norm strictly less than `1`. -/
theorem norm_pmfAddCharExpect_lt_one_of_isUnit_diff
    {p a : ℕ} [Fact p.Prime]
    {ξ : PMF (ZMod (p ^ a))}
    (hdiff : ∃ x₁ ∈ ξ.support, ∃ x₂ ∈ ξ.support, IsUnit (x₁ - x₂))
    {χ : AddChar (ZMod (p ^ a)) ℂ} (hχ : χ ≠ 0) :
    ‖pmfAddCharExpect ξ χ‖ < 1 := by
  rcases hdiff with ⟨x₁, hx₁, x₂, hx₂, hu⟩
  refine norm_pmfAddCharExpect_lt_one_of_ne ξ χ hx₁ hx₂ ?_
  intro heq
  apply hχ
  ext z
  obtain ⟨u, hu_eq⟩ := hu
  have hsub : χ (x₁ - x₂) = 1 := by
    rw [AddChar.map_sub_eq_div, heq, div_self]
    intro hz
    have hnorm := norm_addChar_eq_one χ x₂
    rw [hz, norm_zero] at hnorm
    linarith
  have h1 : χ 1 = 1 := by
    have hmul : (u⁻¹ : (ZMod (p ^ a))ˣ).val * (x₁ - x₂) = 1 := by
      rw [← hu_eq]
      exact Units.inv_mul u
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (u⁻¹ : (ZMod (p ^ a))ˣ).val
    calc
      χ 1 = χ ((k : ZMod (p ^ a)) * (x₁ - x₂)) := by rw [hk, hmul]
      _ = χ (k • (x₁ - x₂)) := by simp [zsmul_eq_mul]
      _ = χ (x₁ - x₂) ^ k := AddChar.map_zsmul_eq_zpow χ k (x₁ - x₂)
      _ = 1 := by rw [hsub, one_zpow]
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  calc
    χ (k : ZMod (p ^ a)) = χ (k • (1 : ZMod (p ^ a))) := by simp
    _ = χ 1 ^ k := AddChar.map_zsmul_eq_zpow χ k 1
    _ = 1 := by rw [h1, one_zpow]
    _ = (0 : AddChar (ZMod (p ^ a)) ℂ) (k : ZMod (p ^ a)) := rfl

/-- The largest modulus among Fourier coefficients of `ξ` strictly smaller than `1` (or `0` if
every Fourier coefficient has modulus `1`, i.e., `ξ` is a point mass). -/
noncomputable def maxNonUnitFourierNorm {R : Type*} [AddCommGroup R] [Finite R]
    (ξ : PMF R) : ℝ :=
  sSup { r : ℝ | ∃ χ : AddChar R ℂ,
    ‖pmfAddCharExpect ξ χ‖ < 1 ∧ r = ‖pmfAddCharExpect ξ χ‖ }

/-- Definitional unfolding of `ProbabilityTheory.maxNonUnitFourierNorm`. -/
lemma maxNonUnitFourierNorm_def {R : Type*} [AddCommGroup R] [Finite R] (ξ : PMF R) :
    maxNonUnitFourierNorm ξ =
      sSup { r : ℝ | ∃ χ : AddChar R ℂ,
        ‖pmfAddCharExpect ξ χ‖ < 1 ∧ r = ‖pmfAddCharExpect ξ χ‖ } := by
  unfold maxNonUnitFourierNorm
  rfl

private lemma finite_nonUnitFourierNormSet {R : Type*} [AddCommGroup R] [Finite R] (ξ : PMF R) :
    { r : ℝ | ∃ χ : AddChar R ℂ,
      ‖pmfAddCharExpect ξ χ‖ < 1 ∧ r = ‖pmfAddCharExpect ξ χ‖ }.Finite := by
  let _ : Fintype R := Fintype.ofFinite R
  have _ : Finite (AddChar R ℂ) := Fintype.finite inferInstance
  exact (Set.finite_range fun ψ : AddChar R ℂ => ‖pmfAddCharExpect ξ ψ‖).subset
    (by rintro _ ⟨ψ, _, rfl⟩; exact ⟨ψ, rfl⟩)

/-- Every Fourier coefficient of modulus strictly less than `1` is bounded above by
`ProbabilityTheory.maxNonUnitFourierNorm ξ`. -/
theorem norm_pmfAddCharExpect_le_maxNonUnitFourierNorm {R : Type*} [AddCommGroup R] [Finite R]
    (ξ : PMF R) {χ : AddChar R ℂ} (hχ : ‖pmfAddCharExpect ξ χ‖ < 1) :
    ‖pmfAddCharExpect ξ χ‖ ≤ maxNonUnitFourierNorm ξ :=
  le_csSup (finite_nonUnitFourierNormSet ξ).bddAbove ⟨χ, hχ, rfl⟩

/-- If `0 ≤ B` and every Fourier coefficient of modulus strictly less than `1` has norm at most
`B`, then `ProbabilityTheory.maxNonUnitFourierNorm ξ ≤ B`. -/
theorem maxNonUnitFourierNorm_le {R : Type*} [AddCommGroup R] [Finite R] (ξ : PMF R)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ χ : AddChar R ℂ,
      ‖pmfAddCharExpect ξ χ‖ < 1 → ‖pmfAddCharExpect ξ χ‖ ≤ B) :
    maxNonUnitFourierNorm ξ ≤ B := by
  rw [maxNonUnitFourierNorm_def]
  let S : Set ℝ :=
    { r : ℝ | ∃ χ : AddChar R ℂ,
      ‖pmfAddCharExpect ξ χ‖ < 1 ∧ r = ‖pmfAddCharExpect ξ χ‖ }
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · rw [show { r : ℝ | ∃ χ : AddChar R ℂ, ‖pmfAddCharExpect ξ χ‖ < 1 ∧
      r = ‖pmfAddCharExpect ξ χ‖ } = S from rfl, hEmp, Real.sSup_empty]
    exact hB0
  · refine csSup_le hNe ?_
    rintro r ⟨χ, hlt, rfl⟩
    exact hB χ hlt

/-- `0 ≤ maxNonUnitFourierNorm ξ < 1` whenever `ξ` is a `PMF` on a finite additive abelian
group `R`. -/
theorem maxNonUnitFourierNorm_mem_Ico {R : Type*} [AddCommGroup R] [Finite R] (ξ : PMF R) :
    0 ≤ maxNonUnitFourierNorm ξ ∧ maxNonUnitFourierNorm ξ < 1 := by
  let S : Set ℝ :=
    { r : ℝ | ∃ ψ : AddChar R ℂ,
      ‖pmfAddCharExpect ξ ψ‖ < 1 ∧ r = ‖pmfAddCharExpect ξ ψ‖ }
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · unfold maxNonUnitFourierNorm
    rw [show { r : ℝ | ∃ ψ : AddChar R ℂ, ‖pmfAddCharExpect ξ ψ‖ < 1 ∧
      r = ‖pmfAddCharExpect ξ ψ‖ } = S from rfl, hEmp, Real.sSup_empty]
    exact ⟨le_rfl, zero_lt_one⟩
  · have hfin : S.Finite := finite_nonUnitFourierNormSet ξ
    have ⟨r₀, hr₀⟩ := hNe
    have hr₀_nn : 0 ≤ r₀ := by
      rcases hr₀ with ⟨_, _, rfl⟩
      exact norm_nonneg _
    have hlow : 0 ≤ sSup S := hr₀_nn.trans (le_csSup hfin.bddAbove hr₀)
    have ⟨_, hlt, heq⟩ := Set.Nonempty.csSup_mem hNe hfin
    unfold maxNonUnitFourierNorm
    change 0 ≤ sSup S ∧ sSup S < 1
    exact ⟨hlow, heq ▸ hlt⟩

end NonDegeneracyAndFourier

section PolyOverExpBounds

/-- The set of values `(j ^ s + 1) / (1 + ε) ^ j` for integers `j ≥ 1`. -/
def polyOverExpSet (s ε : ℝ) : Set ℝ :=
  { r : ℝ | ∃ j : ℕ, 0 < j ∧ r = ((j : ℝ) ^ s + 1) / (1 + ε) ^ j }

/-- Definitional unfolding of `ProbabilityTheory.polyOverExpSet`. -/
lemma polyOverExpSet_def (s ε : ℝ) :
    polyOverExpSet s ε =
      { r : ℝ | ∃ j : ℕ, 0 < j ∧ r = ((j : ℝ) ^ s + 1) / (1 + ε) ^ j } := by
  unfold polyOverExpSet
  rfl

/-- The supremum `sup_{j > 0} (j ^ s + 1) / (1 + ε) ^ j`. -/
noncomputable def polyOverExpSup (s ε : ℝ) : ℝ :=
  sSup (polyOverExpSet s ε)

/-- Definitional unfolding of `ProbabilityTheory.polyOverExpSup`. -/
lemma polyOverExpSup_def (s ε : ℝ) :
    polyOverExpSup s ε = sSup (polyOverExpSet s ε) := by
  unfold polyOverExpSup
  rfl

/-- `polyOverExpSet s ε` is nonempty (witnessed by `j = 1`). -/
lemma polyOverExpSet_nonempty (s ε : ℝ) : (polyOverExpSet s ε).Nonempty :=
  ⟨((1 : ℕ) ^ s + 1) / (1 + ε) ^ 1, 1, Nat.one_pos, rfl⟩

/-- For `0 < ε`, the set `polyOverExpSet s ε` is bounded above. -/
theorem polyOverExpSet_bddAbove {s ε : ℝ} (hε : 0 < ε) :
    BddAbove (polyOverExpSet s ε) := by
  let M : ℕ := Nat.ceil s
  have hM : s ≤ (M : ℝ) := Nat.le_ceil s
  have h1ε : (1 : ℝ) < 1 + ε := by linarith
  have htend : Filter.Tendsto (fun j : ℕ => (j : ℝ) ^ M / (1 + ε) ^ j)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt M h1ε
  have hev : ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) ^ M / (1 + ε) ^ j ≤ 1 :=
    htend.eventually (Iic_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  let S_init : Finset ℝ := (Finset.Icc 1 (max J 1)).image
    (fun j : ℕ => ((j : ℝ) ^ s + 1) / (1 + ε) ^ j)
  refine ⟨max 2 (if hS : S_init.Nonempty then S_init.max' hS else 2), ?_⟩
  rintro r ⟨j, hj, rfl⟩
  by_cases hjJ : j ≤ max J 1
  · have hmem : ((j : ℝ) ^ s + 1) / (1 + ε) ^ j ∈ S_init :=
      Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjJ⟩, rfl⟩
    have hne : S_init.Nonempty := ⟨_, hmem⟩
    calc
      ((j : ℝ) ^ s + 1) / (1 + ε) ^ j ≤ S_init.max' hne := Finset.le_max' S_init _ hmem
      _ ≤ max 2 (if hS : S_init.Nonempty then S_init.max' hS else 2) := by simp [hne]
  · push Not at hjJ
    have hj_ge_J : J ≤ j := le_trans (le_max_left J 1) (le_of_lt hjJ)
    have hj_ge_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpow_le : (j : ℝ) ^ s ≤ (j : ℝ) ^ M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hj_ge_one hM
    have hden_pos : (0 : ℝ) < (1 + ε) ^ j := pow_pos (by linarith) j
    have hden_ge_one : (1 : ℝ) ≤ (1 + ε) ^ j := one_le_pow₀ (by linarith)
    have hfrac1 : (j : ℝ) ^ M / (1 + ε) ^ j ≤ 1 := hJ j hj_ge_J
    have hfrac2 : (1 : ℝ) / (1 + ε) ^ j ≤ 1 :=
      div_le_one_of_le₀ hden_ge_one (le_of_lt hden_pos)
    have hbound : ((j : ℝ) ^ s + 1) / (1 + ε) ^ j ≤ 2 := by
      calc
        ((j : ℝ) ^ s + 1) / (1 + ε) ^ j ≤ ((j : ℝ) ^ M + 1) / (1 + ε) ^ j := by gcongr
        _ = (j : ℝ) ^ M / (1 + ε) ^ j + 1 / (1 + ε) ^ j := add_div _ _ _
        _ ≤ 1 + 1 := add_le_add hfrac1 hfrac2
        _ = 2 := by norm_num
    exact hbound.trans (le_max_left 2 _)

/-- Lower bound `2 / (1 + ε) ≤ polyOverExpSup s ε` coming from `j = 1`. -/
lemma two_div_le_polyOverExpSup {s ε : ℝ} (hε : 0 < ε) :
    2 / (1 + ε) ≤ polyOverExpSup s ε := by
  have hmem : ((1 : ℕ) ^ s + 1) / (1 + ε) ^ 1 ∈ polyOverExpSet s ε :=
    ⟨1, Nat.one_pos, rfl⟩
  have hval : ((1 : ℕ) ^ s + 1) / (1 + ε) ^ 1 = 2 / (1 + ε) := by
    norm_num
  rw [polyOverExpSup_def, ← hval]
  exact le_csSup (polyOverExpSet_bddAbove hε) hmem

/-- `polyOverExpSup s ε` is nonnegative whenever `0 < ε`. -/
lemma polyOverExpSup_nonneg {s ε : ℝ} (hε : 0 < ε) :
    0 ≤ polyOverExpSup s ε := by
  have hpos : (0 : ℝ) ≤ 2 / (1 + ε) := by positivity
  exact hpos.trans (two_div_le_polyOverExpSup hε)

/-- Monotonicity of `polyOverExpSup s ε` in the polynomial exponent `s`. -/
theorem polyOverExpSup_mono_exp {s₁ s₂ ε : ℝ} (hs : s₁ ≤ s₂) (hε : 0 < ε) :
    polyOverExpSup s₁ ε ≤ polyOverExpSup s₂ ε := by
  rw [polyOverExpSup_def, polyOverExpSup_def]
  refine csSup_le (polyOverExpSet_nonempty _ _) ?_
  rintro _ ⟨j, hj, rfl⟩
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hpow : (j : ℝ) ^ s₁ ≤ (j : ℝ) ^ s₂ := Real.rpow_le_rpow_of_exponent_le hj1 hs
  have hden : 0 < (1 + ε) ^ j := pow_pos (by linarith) j
  have hstep : ((j : ℝ) ^ s₁ + 1) / (1 + ε) ^ j ≤ ((j : ℝ) ^ s₂ + 1) / (1 + ε) ^ j := by
    gcongr
  exact hstep.trans (le_csSup (polyOverExpSet_bddAbove hε) ⟨j, hj, rfl⟩)

/-- The explicit upper bound `(#AddSubgroup R)^2 * (#R)^T * sup_{j>0} (j^T + 1)/(1+ε)^j` for a
finite additive group `R` and parameters `T, ε`. -/
noncomputable def kConstantUpperBound (R : Type*) [AddGroup R] [Finite R] (T ε : ℝ) : ℝ :=
  let _ : Fintype R := Fintype.ofFinite R
  (Nat.card (AddSubgroup R) : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ T * polyOverExpSup T ε

/-- Definitional unfolding of `ProbabilityTheory.kConstantUpperBound`. -/
lemma kConstantUpperBound_def (R : Type*) [AddGroup R] [Finite R] (T ε : ℝ) :
    kConstantUpperBound R T ε =
      (Nat.card (AddSubgroup R) : ℝ) ^ 2 * (Nat.card R : ℝ) ^ T * polyOverExpSup T ε := by
  unfold kConstantUpperBound
  dsimp only
  rw [← @Nat.card_eq_fintype_card R (Fintype.ofFinite R)]

/-- Monotonicity of `ProbabilityTheory.kConstantUpperBound R T ε` in `T`. -/
theorem kConstantUpperBound_mono_T (R : Type*) [AddGroup R] [Finite R]
    {T₁ T₂ ε : ℝ} (hT : T₁ ≤ T₂) (hε : 0 < ε) :
    kConstantUpperBound R T₁ ε ≤ kConstantUpperBound R T₂ ε := by
  have hcard_pos : 1 ≤ Nat.card R := by
    let _ : Nonempty R := ⟨0⟩
    exact Nat.card_pos
  have hcard1 : (1 : ℝ) ≤ (Nat.card R : ℝ) := by exact_mod_cast hcard_pos
  have hpow : (Nat.card R : ℝ) ^ T₁ ≤ (Nat.card R : ℝ) ^ T₂ :=
    Real.rpow_le_rpow_of_exponent_le hcard1 hT
  have hsup := polyOverExpSup_mono_exp hT hε
  have hsup_nn := polyOverExpSup_nonneg (s := T₁) hε
  rw [kConstantUpperBound_def, kConstantUpperBound_def]
  gcongr

end PolyOverExpBounds

end ProbabilityTheory
