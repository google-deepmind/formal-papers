module

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.NumberTheory.MulChar.Duality
public import TauCeti.NumberTheory.MulChar.Real

import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Hayes Congruence Relations and Generalized Polynomial Characters

Over a polynomial ring `R[X]`, classical Dirichlet characters modulo `M` depend on residue classes
in `R[X] ⧸ (M)`, while short-interval conditions fix the first `ℓ` next-to-leading coefficients of
a monic polynomial. Combining both conditions on the multiplicative submonoid
`Polynomial.monics R` of monic polynomials produces the Hayes congruence monoid
`Polynomial.MonicModHayes R ℓ M` and its multiplicative characters
`Polynomial.HayesCharacter F R ℓ M`, formalized unconditionally under standard Lean axioms
following D. R. Hayes, *Trans. Amer. Math. Soc.* 117 (1965), 101–127;
G. W. Effinger and D. R. Hayes, *Additive Number Theory of Polynomials over a Finite Field*,
Oxford Univ. Press, 1991; and M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer,
2002.

## Main declarations

* `Polynomial.nextToLeadingCoeff`, `Polynomial.nextToLeadingCoeff_mul_of_monic`,
  `Polynomial.nextToLeadingCoeff_mul_congr`.
* `Polynomial.monics`, `Polynomial.hayesRel`, `Polynomial.hayesCongr`, `Polynomial.MonicModHayes`,
  `Polynomial.hayesQuotMk`.
* `Polynomial.monicModHayesEquivProd`, `Polynomial.monicDegreeSliceHayesEquiv`,
  `Polynomial.monicModHayesZeroMulEquiv`, `Polynomial.monicModHayesMulEquiv`,
  `Polynomial.monicModHayesDecompMulEquiv`, `Polynomial.isUnit_hayesQuotMk_iff`,
  `Polynomial.monicModHayesUnitsZeroMulEquiv`, `Polynomial.monicModHayesUnitsMulEquiv`,
  `Polynomial.natCard_monicModHayes`, `Polynomial.natCard_monicModHayes_units`,
  `Polynomial.card_filter_monicPolysOfNatDegree_hayesQuotMk`.
* `Polynomial.HayesCharacter`, `Polynomial.HayesCharacter.evalPoly`,
  `Polynomial.HayesCharacter.decompMulEquiv`, `Polynomial.hayesCharactersFinset`,
  `Polynomial.HayesCharacter.sum_univ_mul_conj`,
  `Polynomial.HayesCharacter.sum_monicPolysOfNatDegree_evalPoly`,
  `Polynomial.HayesCharacter.sum_hayesCharactersFinset_evalPoly_mul_conj`.

## References

* Ofir Gorodetsky, *Mean values of arithmetic functions in short intervals and in arithmetic
  progressions in the large-degree limit*, arXiv:1810.00483 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Polynomial

/-! ### 1. Next-to-Leading Coefficients and Multiplicative Convolution -/

section NextToLeadingCoeff

variable {R : Type*} [Semiring R]

/-- The `j`-th next-to-leading coefficient of `f : R[X]`, equal to `f.coeff (f.natDegree - j)` for
`j ≤ f.natDegree` and `0` for `j > f.natDegree`. -/
def nextToLeadingCoeff (f : R[X]) (j : ℕ) : R :=
  if j ≤ f.natDegree then f.coeff (f.natDegree - j) else 0

/-- Definitional unfolding of `Polynomial.nextToLeadingCoeff`. -/
theorem nextToLeadingCoeff_def (f : R[X]) (j : ℕ) :
    nextToLeadingCoeff f j = if j ≤ f.natDegree then f.coeff (f.natDegree - j) else 0 := by
  rfl

/-- For `j ≤ f.natDegree`, `nextToLeadingCoeff f j = f.coeff (f.natDegree - j)`. -/
theorem nextToLeadingCoeff_of_le_natDegree {f : R[X]} {j : ℕ} (hj : j ≤ f.natDegree) :
    nextToLeadingCoeff f j = f.coeff (f.natDegree - j) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- For `f.natDegree < j`, `nextToLeadingCoeff f j = 0`. -/
theorem nextToLeadingCoeff_of_natDegree_lt {f : R[X]} {j : ℕ} (hj : f.natDegree < j) :
    nextToLeadingCoeff f j = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)

/-- All next-to-leading coefficients of the zero polynomial vanish. -/
@[simp, grind =]
theorem nextToLeadingCoeff_zero_left (j : ℕ) : nextToLeadingCoeff (0 : R[X]) j = 0 := by
  rw [nextToLeadingCoeff_def]; split_ifs <;> simp

/-- The `0`-th next-to-leading coefficient of a monic polynomial is `1`. -/
@[simp, grind =]
theorem nextToLeadingCoeff_zero_right {f : R[X]} (hf : f.Monic) : nextToLeadingCoeff f 0 = 1 := by
  rw [nextToLeadingCoeff_of_le_natDegree (Nat.zero_le _), Nat.sub_zero, ← leadingCoeff,
    hf.leadingCoeff]

/-- Cauchy convolution identity for `nextToLeadingCoeff` on a product of monic polynomials. -/
theorem nextToLeadingCoeff_mul_of_monic {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (k : ℕ) :
    nextToLeadingCoeff (f * g) k =
      ∑ p ∈ Finset.antidiagonal k, nextToLeadingCoeff f p.1 * nextToLeadingCoeff g p.2 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree :=
    natDegree_mul' (by rw [hf.leadingCoeff, hg.leadingCoeff, mul_one]; exact one_ne_zero)
  by_cases hk : k ≤ f.natDegree + g.natDegree
  · rw [nextToLeadingCoeff_of_le_natDegree (hdeg ▸ hk), hdeg, coeff_mul]
    set s₁ := (Finset.antidiagonal (f.natDegree + g.natDegree - k)).filter
      fun q ↦ q.1 ≤ f.natDegree ∧ q.2 ≤ g.natDegree
    set s₂ := (Finset.antidiagonal k).filter fun p ↦ p.1 ≤ f.natDegree ∧ p.2 ≤ g.natDegree
    have hs₁ : ∑ q ∈ Finset.antidiagonal (f.natDegree + g.natDegree - k),
        f.coeff q.1 * g.coeff q.2 = ∑ q ∈ s₁, f.coeff q.1 * g.coeff q.2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_).symm
      rw [Finset.mem_filter] at hnot; push Not at hnot
      by_cases hq1 : q.1 ≤ f.natDegree
      · rw [coeff_eq_zero_of_natDegree_lt (hnot hq hq1), mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hq1), zero_mul]
    have hs₂ : ∑ p ∈ Finset.antidiagonal k, nextToLeadingCoeff f p.1 * nextToLeadingCoeff g p.2 =
        ∑ p ∈ s₂, nextToLeadingCoeff f p.1 * nextToLeadingCoeff g p.2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_).symm
      rw [Finset.mem_filter] at hnot; push Not at hnot
      by_cases hp1 : p.1 ≤ f.natDegree
      · rw [nextToLeadingCoeff_of_natDegree_lt (hnot hp hp1), mul_zero]
      · rw [nextToLeadingCoeff_of_natDegree_lt (lt_of_not_ge hp1), zero_mul]
    rw [hs₁, hs₂]
    refine Finset.sum_bij' (fun q _ ↦ (f.natDegree - q.1, g.natDegree - q.2))
      (fun p _ ↦ (f.natDegree - p.1, g.natDegree - p.2))
      (fun q hq ↦ by
        simp only [s₁, s₂, Finset.mem_filter, Finset.mem_antidiagonal] at hq ⊢; omega)
      (fun p hp ↦ by
        simp only [s₁, s₂, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢; omega)
      (fun q hq ↦ by simp only [s₁, Finset.mem_filter] at hq; ext <;> dsimp <;> omega)
      (fun p hp ↦ by simp only [s₂, Finset.mem_filter] at hp; ext <;> dsimp <;> omega)
      fun q hq ↦ ?_
    simp only [s₁, Finset.mem_filter] at hq
    rw [nextToLeadingCoeff_of_le_natDegree (Nat.sub_le _ _),
      nextToLeadingCoeff_of_le_natDegree (Nat.sub_le _ _),
      Nat.sub_sub_self hq.2.1, Nat.sub_sub_self hq.2.2]
  · rw [nextToLeadingCoeff_of_natDegree_lt (hdeg ▸ lt_of_not_ge hk)]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 ≤ f.natDegree
    · rw [nextToLeadingCoeff_of_natDegree_lt (by omega : g.natDegree < p.2), mul_zero]
    · rw [nextToLeadingCoeff_of_natDegree_lt (lt_of_not_ge hp1), zero_mul]

/-- Agreement on the first `ℓ` next-to-leading coefficients of monic polynomials is preserved
under multiplication. -/
theorem nextToLeadingCoeff_mul_congr {ℓ : ℕ} {f₁ f₂ g₁ g₂ : R[X]}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hf : ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff f₁ j = nextToLeadingCoeff f₂ j)
    (hg : ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff g₁ j = nextToLeadingCoeff g₂ j)
    {k : ℕ} (hk : k ≤ ℓ) :
    nextToLeadingCoeff (f₁ * g₁) k = nextToLeadingCoeff (f₂ * g₂) k := by
  rw [nextToLeadingCoeff_mul_of_monic hf₁ hg₁, nextToLeadingCoeff_mul_of_monic hf₂ hg₂]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have h1 : nextToLeadingCoeff f₁ p.1 = nextToLeadingCoeff f₂ p.1 := by
    rcases Nat.eq_zero_or_pos p.1 with hp0 | hp0
    · rw [hp0, nextToLeadingCoeff_zero_right hf₁, nextToLeadingCoeff_zero_right hf₂]
    · exact hf p.1 hp0 (by omega)
  have h2 : nextToLeadingCoeff g₁ p.2 = nextToLeadingCoeff g₂ p.2 := by
    rcases Nat.eq_zero_or_pos p.2 with hp0 | hp0
    · rw [hp0, nextToLeadingCoeff_zero_right hg₁, nextToLeadingCoeff_zero_right hg₂]
    · exact hg p.2 hp0 (by omega)
  rw [h1, h2]

end NextToLeadingCoeff

/-! ### 2. Monic Submonoid and the Hayes Congruence Quotient -/

section HayesCongr

/-- The multiplicative submonoid of monic polynomials in `R[X]`. -/
@[expose]
noncomputable def monics (R : Type*) [Semiring R] : Submonoid R[X] where
  carrier := {f : R[X] | f.Monic}
  one_mem' := by rcases subsingleton_or_nontrivial R; exacts [Subsingleton.elim _ _, monic_one]
  mul_mem' hf hg := hf.mul hg

/-- Definitional carrier of `Polynomial.monics`. -/
theorem monics_def (R : Type*) [Semiring R] : (monics R : Set R[X]) = {f : R[X] | f.Monic} := by
  rfl

/-- Membership in `Polynomial.monics R` is monicity. -/
@[simp, grind =]
theorem mem_monics {R : Type*} [Semiring R] {f : R[X]} : f ∈ monics R ↔ f.Monic := Iff.rfl

variable {R : Type*} [CommRing R]

/-- The Hayes congruence relation modulo `(ℜ_ℓ, M)` on `monics R`: congruence modulo `M` together
with equality of the first `ℓ` next-to-leading coefficients. -/
def hayesRel (ℓ : ℕ) (M : R[X]) (f g : monics R) : Prop :=
  M ∣ (f.val - g.val) ∧ ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff f.val j = nextToLeadingCoeff g.val j

/-- Definitional unfolding of `Polynomial.hayesRel`. -/
theorem hayesRel_def (ℓ : ℕ) (M : R[X]) :
    hayesRel ℓ M = fun f g : monics R ↦ M ∣ (f.val - g.val) ∧
      ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff f.val j = nextToLeadingCoeff g.val j := by
  rfl

/-- Characterization of `Polynomial.hayesRel`. -/
@[simp, grind =]
theorem hayesRel_iff {ℓ : ℕ} {M : R[X]} {f g : monics R} :
    hayesRel ℓ M f g ↔ M ∣ (f.val - g.val) ∧
      ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff f.val j = nextToLeadingCoeff g.val j :=
  Iff.rfl

/-- Reflexivity of `Polynomial.hayesRel`. -/
theorem hayesRel_refl (ℓ : ℕ) (M : R[X]) (f : monics R) : hayesRel ℓ M f f :=
  ⟨by simp, fun _ _ _ ↦ rfl⟩

/-- Symmetry of `Polynomial.hayesRel`. -/
theorem hayesRel.symm {ℓ : ℕ} {M : R[X]} {f g : monics R} (h : hayesRel ℓ M f g) :
    hayesRel ℓ M g f :=
  ⟨by simpa [neg_sub] using h.1.neg_right, fun j hj₁ hj₂ ↦ (h.2 j hj₁ hj₂).symm⟩

/-- Transitivity of `Polynomial.hayesRel`. -/
theorem hayesRel.trans {ℓ : ℕ} {M : R[X]} {f g k : monics R}
    (h₁ : hayesRel ℓ M f g) (h₂ : hayesRel ℓ M g k) : hayesRel ℓ M f k :=
  ⟨by simpa [sub_add_sub_cancel] using dvd_add h₁.1 h₂.1,
    fun j hj₁ hj₂ ↦ (h₁.2 j hj₁ hj₂).trans (h₂.2 j hj₁ hj₂)⟩

/-- Multiplicative compatibility of `Polynomial.hayesRel`. -/
theorem hayesRel.mul {ℓ : ℕ} {M : R[X]} {f₁ f₂ g₁ g₂ : monics R}
    (hf : hayesRel ℓ M f₁ f₂) (hg : hayesRel ℓ M g₁ g₂) :
    hayesRel ℓ M (f₁ * g₁) (f₂ * g₂) := by
  refine ⟨?_, fun k _ hk₂ ↦ nextToLeadingCoeff_mul_congr f₁.property f₂.property g₁.property
      g₂.property hf.2 hg.2 hk₂⟩
  have heq : f₁.val * g₁.val - f₂.val * g₂.val =
      (f₁.val - f₂.val) * g₁.val + f₂.val * (g₁.val - g₂.val) := by ring
  exact heq ▸ dvd_add (dvd_mul_of_dvd_left hf.1 _) (dvd_mul_of_dvd_right hg.1 _)

end HayesCongr

/-- The multiplicative congruence `Con (monics R)` defined by `hayesRel ℓ M`. -/
def hayesCongr (R : Type*) [CommRing R] (ℓ : ℕ) (M : R[X]) : Con (monics R) where
  r := hayesRel ℓ M
  iseqv := ⟨hayesRel_refl ℓ M, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' h₁ h₂ := h₁.mul h₂

/-- The quotient commutative monoid of monic polynomials modulo the Hayes relation `(ℜ_ℓ, M)`. -/
abbrev MonicModHayes (R : Type*) [CommRing R] (ℓ : ℕ) (M : R[X]) : Type _ :=
  (hayesCongr R ℓ M).Quotient

section HayesQuotMk

variable {R : Type*} [CommRing R]

/-- Canonical monoid homomorphism from `monics R` onto `MonicModHayes R ℓ M`. -/
noncomputable def hayesQuotMk (ℓ : ℕ) (M : R[X]) : monics R →* MonicModHayes R ℓ M :=
  (hayesCongr R ℓ M).mk'

/-- Definitional unfolding of `Polynomial.hayesQuotMk`. -/
theorem hayesQuotMk_def (ℓ : ℕ) (M : R[X]) :
    hayesQuotMk (R := R) ℓ M = (hayesCongr R ℓ M).mk' := by
  rfl

/-- Evaluating `hayesQuotMk ℓ M` at `⟨1, h⟩` yields `1`. -/
@[simp, grind =]
theorem hayesQuotMk_mk_one (ℓ : ℕ) (M : R[X]) (h : (1 : R[X]).Monic) :
    hayesQuotMk ℓ M ⟨1, h⟩ = 1 :=
  map_one (hayesQuotMk ℓ M)

/-- Two monic polynomials have equal Hayes classes if and only if they satisfy `hayesRel ℓ M`. -/
@[simp]
theorem hayesQuotMk_eq_iff {ℓ : ℕ} {M : R[X]} {f g : monics R} :
    hayesQuotMk ℓ M f = hayesQuotMk ℓ M g ↔ hayesRel ℓ M f g :=
  Con.eq (c := hayesCongr R ℓ M)

/-- The canonical projection `hayesQuotMk ℓ M` is surjective. -/
theorem hayesQuotMk_surjective (ℓ : ℕ) (M : R[X]) :
    Function.Surjective (hayesQuotMk (R := R) ℓ M) :=
  Con.mk'_surjective

end HayesQuotMk

/-! ### 3. Degree-Slice Decomposition and Unit Group Structure over a Field -/

section FieldStructure

variable {F : Type*} [Field F]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → F[X]) (m : ℕ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical induction s using Finset.induction_on <;> simp [*]

private noncomputable def hayesTopPoly {ℓ : ℕ} (n : ℕ) (v : Fin ℓ → F) : F[X] :=
  X ^ n + ∑ j : Fin ℓ, C (v j) * X ^ (n - (j.val + 1))

private theorem coeff_hayesTopPoly_of_gt {ℓ n m : ℕ} (v : Fin ℓ → F) (hm : n < m) :
    (hayesTopPoly n v).coeff m = 0 := by
  rw [hayesTopPoly, coeff_add, coeff_X_pow, ite_eq_right (ne_of_gt hm), zero_add,
    coeff_finset_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem coeff_hayesTopPoly_self {ℓ n : ℕ} (hℓ : ℓ ≤ n) (v : Fin ℓ → F) :
    (hayesTopPoly n v).coeff n = 1 := by
  rw [hayesTopPoly, coeff_add, coeff_X_pow, ite_eq_left rfl, coeff_finset_sum]
  suffices ∑ x : Fin ℓ, (C (v x) * X ^ (n - (x.val + 1))).coeff n = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := j.isLt
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem coeff_hayesTopPoly_sub {ℓ n : ℕ} (hℓ : ℓ ≤ n) (v : Fin ℓ → F) (j : Fin ℓ) :
    (hayesTopPoly n v).coeff (n - (j.val + 1)) = v j := by
  have hj := j.isLt
  rw [hayesTopPoly, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, coeff_finset_sum]
  have hsum : ∀ i : Fin ℓ, (C (v i) * X ^ (n - (i.val + 1))).coeff (n - (j.val + 1)) =
      if i = j then v j else 0 := fun i ↦ by
    have hi := i.isLt
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right (by omega), mul_zero, ite_eq_right hij]
  simp [hsum]

private theorem monic_and_natDegree_hayesTopPoly_add {ℓ n : ℕ} (hℓ : ℓ ≤ n) (v : Fin ℓ → F)
    {r : F[X]} (hr : r.degree < ((n - ℓ : ℕ) : WithBot ℕ)) :
    (hayesTopPoly n v + r).Monic ∧ (hayesTopPoly n v + r).natDegree = n ∧
      ∀ j : Fin ℓ, nextToLeadingCoeff (hayesTopPoly n v + r) (j.val + 1) = v j := by
  have hr_gt : ∀ m : ℕ, n - ℓ ≤ m → r.coeff m = 0 := fun m hm ↦
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (Nat.cast_le.mpr hm))
  have hdeg : (hayesTopPoly n v + r).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) ?_
    · rw [coeff_add, coeff_hayesTopPoly_of_gt v hm, hr_gt m (by omega), add_zero]
    · rw [coeff_add, coeff_hayesTopPoly_self hℓ v, hr_gt n (by omega), add_zero]
      exact one_ne_zero
  have hmonic : (hayesTopPoly n v + r).Monic := by
    rw [Monic, leadingCoeff, hdeg, coeff_add, coeff_hayesTopPoly_self hℓ v, hr_gt n (by omega),
      add_zero]
  refine ⟨hmonic, hdeg, fun j ↦ ?_⟩
  have hj := j.isLt
  rw [nextToLeadingCoeff_of_le_natDegree (by omega), hdeg, coeff_add,
    coeff_hayesTopPoly_sub hℓ v j, hr_gt (n - (j.val + 1)) (by omega), add_zero]

private theorem degree_sub_hayesTopPoly_lt {ℓ n : ℕ} (hℓ : ℓ ≤ n) {f : F[X]} (hf : f.Monic)
    (hfn : f.natDegree = n) :
    (f - hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff f (j.val + 1))).degree <
      ((n - ℓ : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, sub_eq_zero]
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · let j : Fin ℓ := ⟨n - 1 - m, by omega⟩
    have hmj : n - (j.val + 1) = m := by dsimp [j]; omega
    rw [← hmj, coeff_hayesTopPoly_sub hℓ _ j,
      nextToLeadingCoeff_of_le_natDegree (by dsimp [j]; omega), hfn]
  · rw [← hfn, coeff_natDegree, hf.leadingCoeff, hfn, coeff_hayesTopPoly_self hℓ]
  · rw [coeff_eq_zero_of_natDegree_lt (hfn ▸ hmn), coeff_hayesTopPoly_of_gt _ hmn]

private noncomputable def monicAssoc (M : F[X]) : F[X] := C M.leadingCoeff⁻¹ * M

private theorem monicAssoc_spec {M : F[X]} (hM : M ≠ 0) :
    (monicAssoc M).Monic ∧ (monicAssoc M).natDegree = M.natDegree ∧
      Associated M (monicAssoc M) := by
  have hlc : M.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hM
  have hinv : M.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
  refine ⟨?_, natDegree_C_mul hinv,
    (associated_unit_mul_left M _ ((IsUnit.mk0 _ hinv).map C)).symm⟩
  rw [Monic, monicAssoc, leadingCoeff_C_mul_of_isUnit (IsUnit.mk0 _ hinv), inv_mul_cancel₀ hlc]

private theorem monicModHayesToProd_bijective (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Function.Bijective (Con.liftOn · (fun f : monics F ↦
      (fun j : Fin ℓ ↦ nextToLeadingCoeff f.val (j.val + 1),
        Ideal.Quotient.mk (Ideal.span {M}) f.val)) fun f g h ↦ by
      ext j
      · exact h.2 (j.val + 1) (by omega) (by omega)
      · exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h.1) :
      MonicModHayes F ℓ M → (Fin ℓ → F) × (F[X] ⧸ Ideal.span {M})) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f⟩ ⟨g⟩ h
    change hayesQuotMk ℓ M f = hayesQuotMk ℓ M g
    rw [hayesQuotMk_eq_iff, hayesRel_iff]
    refine ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congr_arg Prod.snd h)),
      fun j hj₁ hj₂ ↦ ?_⟩
    simpa [Nat.sub_add_cancel hj₁] using congr_fun (congr_arg Prod.fst h) ⟨j - 1, by omega⟩
  · rintro ⟨v, x⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨hM₀, hd₀, hassoc⟩ := monicAssoc_spec hM
    let n₀ := ℓ + M.natDegree
    let P₀ := hayesTopPoly n₀ v
    let rem := (y - P₀) %ₘ monicAssoc M
    have hrem_deg : rem.degree < ((n₀ - ℓ : ℕ) : WithBot ℕ) := by
      have hlt := degree_modByMonic_lt (y - P₀) hM₀
      rwa [degree_eq_natDegree hM₀.ne_zero, hd₀, show M.natDegree = n₀ - ℓ by omega] at hlt
    obtain ⟨hf, _, hfv⟩ := monic_and_natDegree_hayesTopPoly_add (by omega) v hrem_deg
    refine ⟨hayesQuotMk ℓ M ⟨P₀ + rem, hf⟩, ?_⟩
    change ((fun j ↦ nextToLeadingCoeff (P₀ + rem) (j.val + 1)),
      Ideal.Quotient.mk (Ideal.span {M}) (P₀ + rem)) = (v, Ideal.Quotient.mk (Ideal.span {M}) y)
    refine congrArg₂ Prod.mk (_root_.funext hfv) ?_
    symm
    rw [Ideal.Quotient.eq, Ideal.span_singleton_eq_span_singleton.mpr hassoc,
      Ideal.mem_span_singleton]
    exact ⟨(y - P₀) /ₘ monicAssoc M, (by ring : y - (P₀ + rem) = (y - P₀) - rem).trans
      (eq_sub_of_add_eq' (modByMonic_add_div (y - P₀) (monicAssoc M))).symm⟩

/-- Explicit bijection from `MonicModHayes F ℓ M` (`M ≠ 0`) onto `(Fin ℓ → F) × (F[X] ⧸ (M))`,
recording the first `ℓ` next-to-leading coefficients and the residue class modulo `M`. -/
noncomputable def monicModHayesEquivProd (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    MonicModHayes F ℓ M ≃ (Fin ℓ → F) × (F[X] ⧸ Ideal.span {M}) :=
  Equiv.ofBijective _ (monicModHayesToProd_bijective ℓ hM)

/-- Evaluation of `monicModHayesEquivProd` on `hayesQuotMk ℓ M f`. -/
@[simp, grind =]
theorem monicModHayesEquivProd_apply_mk (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) (f : monics F) :
    monicModHayesEquivProd ℓ hM (hayesQuotMk ℓ M f) =
      (fun j : Fin ℓ ↦ nextToLeadingCoeff f.val (j.val + 1),
        Ideal.Quotient.mk (Ideal.span {M}) f.val) := by
  rfl

private theorem divByMonic_mem_degreeLT {ℓ n : ℕ} {M : F[X]} (hM : M ≠ 0)
    (hn : ℓ + M.natDegree ≤ n) {r : F[X]} (hr : r.degree < ((n - ℓ : ℕ) : WithBot ℕ)) :
    r /ₘ monicAssoc M ∈ degreeLT F (n - (ℓ + M.natDegree)) := by
  obtain ⟨hM₀, hd₀, _⟩ := monicAssoc_spec hM
  rw [mem_degreeLT]
  set q := r /ₘ monicAssoc M
  by_cases hq : q = 0
  · rw [hq, degree_zero]; exact WithBot.bot_lt_coe _
  · have hrem : (r %ₘ monicAssoc M).degree < ((n - ℓ : ℕ) : WithBot ℕ) := by
      refine lt_of_lt_of_le (degree_modByMonic_lt _ hM₀) ?_
      rw [degree_eq_natDegree hM₀.ne_zero, hd₀]; exact Nat.cast_le.mpr (by omega)
    have hmul : (monicAssoc M * q).degree < ((n - ℓ : ℕ) : WithBot ℕ) := by
      rw [eq_sub_of_add_eq' (modByMonic_add_div r (monicAssoc M))]
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hr hrem)
    rw [degree_mul, degree_eq_natDegree hM₀.ne_zero, degree_eq_natDegree hq, hd₀, ← Nat.cast_add,
      Nat.cast_lt] at hmul
    rw [degree_eq_natDegree hq, Nat.cast_lt]; omega

/-- Explicit degree-slice bijection for `n ≥ ℓ + M.natDegree` (`M ≠ 0`), decomposing monic
polynomials of natural degree `n` into their Hayes congruence class in `MonicModHayes F ℓ M` and a
free polynomial parameter in `degreeLT F (n - (ℓ + M.natDegree))`. -/
noncomputable def monicDegreeSliceHayesEquiv (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) {n : ℕ}
    (hn : ℓ + M.natDegree ≤ n) :
    {f : monics F // f.val.natDegree = n} ≃
      MonicModHayes F ℓ M × degreeLT F (n - (ℓ + M.natDegree)) := by
  refine Equiv.ofBijective (fun f ↦
    (hayesQuotMk ℓ M f.val,
      ⟨(f.val.val - hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff f.val.val (j.val + 1))) /ₘ
        monicAssoc M,
      divByMonic_mem_degreeLT hM hn (degree_sub_hayesTopPoly_lt
          (by omega) f.val.property f.property)⟩)) ⟨?_, ?_⟩
  · rintro ⟨f, hfn⟩ ⟨g, hgn⟩ h
    obtain ⟨hrel_mk, hq_eq⟩ := Prod.mk.inj h
    have hrel : hayesRel ℓ M f g := hayesQuotMk_eq_iff.mp hrel_mk
    obtain ⟨hM₀, _, hassoc⟩ := monicAssoc_spec hM
    have htop : hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff f.val (j.val + 1)) =
        hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff g.val (j.val + 1)) := by
      congr 1; ext j; exact hrel.2 (j.val + 1) (by omega) (by omega)
    set rf := f.val - hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff f.val (j.val + 1))
    set rg := g.val - hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff g.val (j.val + 1))
    have hdiv_eq : rf /ₘ monicAssoc M = rg /ₘ monicAssoc M := by
      simpa [rf, rg] using congr_arg Subtype.val hq_eq
    have hdvd_M₀ : monicAssoc M ∣ rf - rg := by
      rw [show rf - rg = f.val - g.val by simp [rf, rg, htop]]; exact hassoc.symm.dvd.trans hrel.1
    have hmod_eq : rf %ₘ monicAssoc M = rg %ₘ monicAssoc M := by
      have h0 := (modByMonic_eq_zero_iff_dvd hM₀).mpr hdvd_M₀
      exact sub_eq_zero.mp ((sub_modByMonic rf rg (monicAssoc M)).symm.trans h0)
    have hrf_rg : rf = rg := by
      rw [← modByMonic_add_div rf (monicAssoc M), ← modByMonic_add_div rg (monicAssoc M),
        hmod_eq, hdiv_eq]
    ext1; ext1
    calc f.val = rf + hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff f.val (j.val + 1)) :=
          (sub_add_cancel _ _).symm
      _ = g.val := by rw [hrf_rg, htop, sub_add_cancel]
  · rintro ⟨c, Q⟩
    obtain ⟨hM₀, hd₀, hassoc⟩ := monicAssoc_spec hM
    let vx := monicModHayesEquivProd ℓ hM c
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective vx.2
    let P₀ := hayesTopPoly n vx.1
    let rem := (y - P₀) %ₘ monicAssoc M
    let r := rem + monicAssoc M * Q.val
    have hr_deg : r.degree < ((n - ℓ : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_lt_of_le (degree_modByMonic_lt _ hM₀) ?_
        rw [degree_eq_natDegree hM₀.ne_zero, hd₀]; exact Nat.cast_le.mpr (by omega)
      · by_cases hQ : Q.val = 0
        · rw [hQ, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · have hQlt : Q.val.natDegree < n - (ℓ + M.natDegree) := by
            have hmem := mem_degreeLT.mp Q.property
            rwa [degree_eq_natDegree hQ, Nat.cast_lt] at hmem
          rw [degree_mul, degree_eq_natDegree hM₀.ne_zero, degree_eq_natDegree hQ, hd₀,
            ← Nat.cast_add, Nat.cast_lt]; omega
    obtain ⟨hf, hfn, hfv⟩ := monic_and_natDegree_hayesTopPoly_add (by omega) vx.1 hr_deg
    refine ⟨⟨⟨P₀ + r, hf⟩, hfn⟩, congrArg₂ Prod.mk ?_ ?_⟩
    · apply (monicModHayesEquivProd ℓ hM).injective
      rw [monicModHayesEquivProd_apply_mk]
      refine Prod.ext (_root_.funext hfv) ?_
      change Ideal.Quotient.mk (Ideal.span {M}) (P₀ + r) = vx.2
      rw [← hy, Ideal.Quotient.eq, Ideal.span_singleton_eq_span_singleton.mpr hassoc,
        Ideal.mem_span_singleton]
      have hsub : y - P₀ - rem = monicAssoc M * ((y - P₀) /ₘ monicAssoc M) :=
        (eq_sub_of_add_eq' (modByMonic_add_div (y - P₀) (monicAssoc M))).symm
      refine ⟨Q.val - (y - P₀) /ₘ monicAssoc M, ?_⟩
      calc (P₀ + (rem + monicAssoc M * Q.val)) - y
          = monicAssoc M * Q.val - ((y - P₀) - rem) := by ring
        _ = monicAssoc M * (Q.val - (y - P₀) /ₘ monicAssoc M) := by rw [hsub, mul_sub]
    · ext1; dsimp
      have htop_eq :
          hayesTopPoly n (fun j : Fin ℓ ↦ nextToLeadingCoeff (P₀ + r) (j.val + 1)) = P₀ :=
        congr_arg (hayesTopPoly n) (_root_.funext hfv)
      rw [htop_eq, add_sub_cancel_left]
      exact (div_modByMonic_unique Q.val rem hM₀ ⟨rfl, degree_modByMonic_lt _ hM₀⟩).1

/-- First coordinate of `monicDegreeSliceHayesEquiv` is `hayesQuotMk ℓ M`. -/
@[simp, grind =]
theorem monicDegreeSliceHayesEquiv_fst (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) {n : ℕ}
    (hn : ℓ + M.natDegree ≤ n) (f : {f : monics F // f.val.natDegree = n}) :
    (monicDegreeSliceHayesEquiv ℓ hM hn f).1 = hayesQuotMk ℓ M f.val := by
  rfl

private noncomputable def hayesModSpanHom {R : Type*} [CommRing R] (ℓ : ℕ) (M : R[X]) :
    MonicModHayes R ℓ M →* (R[X] ⧸ Ideal.span {M}) :=
  (hayesCongr R ℓ M).lift
    { toFun := fun f ↦ Ideal.Quotient.mk (Ideal.span {M}) f.val
      map_one' := map_one (Ideal.Quotient.mk (Ideal.span {M}))
      map_mul' := fun f g ↦ map_mul (Ideal.Quotient.mk (Ideal.span {M})) f.val g.val }
    fun _ _ h ↦ Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h.1)

private noncomputable def hayesForgetModHom {R : Type*} [CommRing R] (ℓ : ℕ) (M : R[X]) :
    MonicModHayes R ℓ M →* MonicModHayes R ℓ 1 :=
  (hayesCongr R ℓ M).map (hayesCongr R ℓ 1) fun _ _ h ↦ ⟨one_dvd _, h.2⟩

/-- When `ℓ = 0` and `M ≠ 0`, `MonicModHayes F 0 M` is multiplicatively isomorphic to
`F[X] ⧸ Ideal.span {M}`. -/
noncomputable def monicModHayesZeroMulEquiv {M : F[X]} (hM : M ≠ 0) :
    MonicModHayes F 0 M ≃* (F[X] ⧸ Ideal.span {M}) :=
  MulEquiv.ofBijective (hayesModSpanHom 0 M) ⟨by
    rintro ⟨f⟩ ⟨g⟩ h
    change hayesQuotMk 0 M f = hayesQuotMk 0 M g
    exact hayesQuotMk_eq_iff.mpr
      ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h), fun _ hj₁ hj₂ ↦ by omega⟩,
    fun x ↦ by
      obtain ⟨c, hc⟩ := (monicModHayesEquivProd 0 hM).surjective (Fin.elim0, x)
      obtain ⟨f, rfl⟩ := hayesQuotMk_surjective 0 M c
      exact ⟨hayesQuotMk 0 M f, congr_arg Prod.snd hc⟩⟩

/-- Multiplicative isomorphism splitting `MonicModHayes F ℓ M` (`M ≠ 0`) into its short-interval
factor `MonicModHayes F ℓ 1` and residue ring `F[X] ⧸ Ideal.span {M}`. -/
noncomputable def monicModHayesMulEquiv (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    MonicModHayes F ℓ M ≃* MonicModHayes F ℓ 1 × (F[X] ⧸ Ideal.span {M}) :=
  MulEquiv.ofBijective ((hayesForgetModHom ℓ M).prod (hayesModSpanHom ℓ M)) ⟨by
    rintro ⟨f⟩ ⟨g⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hrel1 : hayesRel ℓ 1 f g := hayesQuotMk_eq_iff.mp h1
    exact hayesQuotMk_eq_iff.mpr
      ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h2), hrel1.2⟩,
    fun ⟨c₁, x⟩ ↦ by
      obtain ⟨f₁, rfl⟩ := hayesQuotMk_surjective ℓ 1 c₁
      obtain ⟨c, hc⟩ := (monicModHayesEquivProd ℓ hM).surjective
        (fun j ↦ nextToLeadingCoeff f₁.val (j.val + 1), x)
      obtain ⟨f, rfl⟩ := hayesQuotMk_surjective ℓ M c
      rw [monicModHayesEquivProd_apply_mk] at hc
      refine ⟨hayesQuotMk ℓ M f, ?_⟩
      change (hayesQuotMk ℓ 1 f, Ideal.Quotient.mk (Ideal.span {M}) f.val) = (hayesQuotMk ℓ 1 f₁, x)
      refine congrArg₂ Prod.mk ?_ (Prod.mk.inj hc).2
      refine hayesQuotMk_eq_iff.mpr ⟨one_dvd _, fun j hj₁ hj₂ ↦ ?_⟩
      simpa [Nat.sub_add_cancel hj₁] using congr_fun (congr_arg Prod.fst hc) ⟨j - 1, by omega⟩⟩

/-- Multiplicative decomposition of `MonicModHayes F ℓ M` (`M ≠ 0`) into `MonicModHayes F ℓ 1 ×
MonicModHayes F 0 M`. -/
noncomputable def monicModHayesDecompMulEquiv (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    MonicModHayes F ℓ M ≃* MonicModHayes F ℓ 1 × MonicModHayes F 0 M :=
  (monicModHayesMulEquiv ℓ hM).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) (monicModHayesZeroMulEquiv hM).symm)

private noncomputable def truncRecipPoly (ℓ : ℕ) (f : F[X]) : F[X] :=
  ∑ j ∈ Finset.range (ℓ + 1), C (nextToLeadingCoeff f j) * X ^ j

private theorem coeff_truncRecipPoly {ℓ k : ℕ} (hk : k ≤ ℓ) (f : F[X]) :
    (truncRecipPoly ℓ f).coeff k = nextToLeadingCoeff f k := by
  rw [truncRecipPoly, coeff_finset_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [coeff_C_mul, coeff_X_pow, ite_eq_right hjk.symm, mul_zero]
  · exact fun hk' ↦ absurd (Finset.mem_range.mpr (by omega)) hk'

private noncomputable def truncRecipHom (ℓ : ℕ) :
    MonicModHayes F ℓ 1 →* (F[X] ⧸ Ideal.span {(X : F[X]) ^ (ℓ + 1)}) :=
  (hayesCongr F ℓ 1).lift
    { toFun := fun f ↦ Ideal.Quotient.mk (Ideal.span {X ^ (ℓ + 1)}) (truncRecipPoly ℓ f.val)
      map_one' := by
        change Ideal.Quotient.mk _ (truncRecipPoly ℓ 1) = Ideal.Quotient.mk _ 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro d hd
        rw [coeff_sub, coeff_truncRecipPoly (by omega), coeff_one]
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · rw [nextToLeadingCoeff_zero_right monic_one, ite_eq_left rfl, sub_self]
        · rw [nextToLeadingCoeff_of_natDegree_lt (by simpa using hd0),
            ite_eq_right (by omega), sub_self]
      map_mul' := fun f g ↦ by
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro k hk
        change (truncRecipPoly ℓ (f.val * g.val) -
          truncRecipPoly ℓ f.val * truncRecipPoly ℓ g.val).coeff k = 0
        rw [coeff_sub, coeff_truncRecipPoly (by omega), coeff_mul,
          nextToLeadingCoeff_mul_of_monic f.property g.property k]
        refine sub_eq_zero.mpr (Finset.sum_congr rfl fun p hp ↦ ?_).symm
        rw [Finset.mem_antidiagonal] at hp
        rw [coeff_truncRecipPoly (by omega), coeff_truncRecipPoly (by omega)] }
    fun f g h ↦ by
      refine congr_arg (Ideal.Quotient.mk (Ideal.span {(X : F[X]) ^ (ℓ + 1)}))
        (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [nextToLeadingCoeff_zero_right f.property, nextToLeadingCoeff_zero_right g.property]
      · rw [h.2 j hj0 (by omega)]

/-- Every element of the pure short-interval Hayes monoid `MonicModHayes F ℓ 1` is a unit. -/
theorem isUnit_monicModHayes_one (ℓ : ℕ) (c : MonicModHayes F ℓ 1) : IsUnit c := by
  obtain ⟨f, rfl⟩ := hayesQuotMk_surjective ℓ 1 c
  let p := truncRecipPoly ℓ f.val
  have hp0 : (1 - p).coeff 0 = 0 := by
    rw [coeff_sub, coeff_truncRecipPoly (Nat.zero_le _),
      nextToLeadingCoeff_zero_right f.property]
    simp
  let t : F[X] ⧸ Ideal.span {(X : F[X]) ^ (ℓ + 1)} := Ideal.Quotient.mk _ (1 - p)
  have ht_nil : t ^ (ℓ + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr hp0) (ℓ + 1)
  let q_poly : F[X] := ∑ k ∈ Finset.range (ℓ + 1), (1 - p) ^ k
  have hq0 : q_poly.coeff 0 = 1 := by
    rw [coeff_finset_sum, Finset.sum_eq_single 0 (fun k _ hk0 ↦ ?_) (by simp)]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [pow_succ]
      exact X_dvd_iff.mp (dvd_mul_of_dvd_right (X_dvd_iff.mpr hp0) _)
  obtain ⟨c', hc'⟩ := (monicModHayesEquivProd ℓ (one_ne_zero : (1 : F[X]) ≠ 0)).surjective
    (fun j : Fin ℓ ↦ q_poly.coeff (j.val + 1), 0)
  obtain ⟨g, rfl⟩ := hayesQuotMk_surjective ℓ 1 c'
  rw [monicModHayesEquivProd_apply_mk] at hc'
  have htr_g : truncRecipHom ℓ (hayesQuotMk ℓ 1 g) = Ideal.Quotient.mk _ q_poly := by
    change Ideal.Quotient.mk _ (truncRecipPoly ℓ g.val) = Ideal.Quotient.mk _ q_poly
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub, coeff_truncRecipPoly (by omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [nextToLeadingCoeff_zero_right g.property, hq0, sub_self]
    · have hj := congr_fun (congr_arg Prod.fst hc') ⟨k - 1, by omega⟩
      dsimp at hj; rw [Nat.sub_add_cancel hk0] at hj; rw [hj, sub_self]
  have hprod : truncRecipHom ℓ (hayesQuotMk ℓ 1 f * hayesQuotMk ℓ 1 g) = 1 := by
    rw [map_mul, htr_g]
    change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ q_poly = 1
    have hp_eq : Ideal.Quotient.mk (Ideal.span {(X : F[X]) ^ (ℓ + 1)}) p = 1 - t := by simp [t]
    have hq_eq : Ideal.Quotient.mk (Ideal.span {(X : F[X]) ^ (ℓ + 1)}) q_poly =
        ∑ k ∈ Finset.range (ℓ + 1), t ^ k := by simp [q_poly, t]
    rw [hp_eq, hq_eq, mul_comm, geom_sum_mul_neg, ht_nil, sub_zero]
  have hinj : Function.Injective (truncRecipHom (F := F) ℓ) := by
    rintro ⟨a⟩ ⟨b⟩ hab
    refine hayesQuotMk_eq_iff.mpr ⟨one_dvd _, fun j _ hj₂ ↦ ?_⟩
    have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab)
    have hc0 := (X_pow_dvd_iff.mp hdvd) j (by omega)
    rwa [coeff_sub, coeff_truncRecipPoly hj₂, coeff_truncRecipPoly hj₂, sub_eq_zero] at hc0
  exact IsUnit.of_mul_eq_one (hayesQuotMk ℓ 1 g) (hinj (hprod.trans (map_one _).symm))

private theorem isUnit_quotient_span_mk_iff {M g : F[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M}) g) ↔ IsCoprime g M := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (F[X] ⧸ Ideal.span {M})ˣ).val
    have hmem : g * v - 1 ∈ Ideal.span {M} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hv, Units.mul_inv,
        sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨v, -a, by calc v * g + -a * M = (g * v - 1) - M * a + 1 := by ring
      _ = 1 := by rw [ha]; ring⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {M}) a, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {M}) (b * M) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩)
    rw [← map_mul, mul_comm g a, ← add_zero (Ideal.Quotient.mk _ (a * g)), ← hz, ← map_add, hab,
      map_one]

/-- Over a field `F` with `M ≠ 0`, the Hayes class of `f : monics F` is a unit in
`MonicModHayes F ℓ M` if and only if `f.1` and `M` are coprime. -/
theorem isUnit_hayesQuotMk_iff (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) (f : monics F) :
    IsUnit (hayesQuotMk ℓ M f) ↔ IsCoprime f.val M := by
  rw [← MulEquiv.isUnit_map (monicModHayesMulEquiv ℓ hM)]
  change IsUnit (hayesQuotMk ℓ 1 f, Ideal.Quotient.mk (Ideal.span {M}) f.val) ↔ _
  rw [Prod.isUnit_iff, and_iff_right (isUnit_monicModHayes_one ℓ _), isUnit_quotient_span_mk_iff]

/-- Unit-group isomorphism `(MonicModHayes F 0 M)ˣ ≃* (F[X] ⧸ Ideal.span {M})ˣ` for `M ≠ 0`. -/
noncomputable def monicModHayesUnitsZeroMulEquiv {M : F[X]} (hM : M ≠ 0) :
    (MonicModHayes F 0 M)ˣ ≃* (F[X] ⧸ Ideal.span {M})ˣ :=
  Units.mapEquiv (monicModHayesZeroMulEquiv hM)

/-- Unit-group product isomorphism splitting `(MonicModHayes F ℓ M)ˣ` (`M ≠ 0`) into
`(MonicModHayes F ℓ 1)ˣ × (F[X] ⧸ Ideal.span {M})ˣ`. -/
noncomputable def monicModHayesUnitsMulEquiv (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    (MonicModHayes F ℓ M)ˣ ≃* (MonicModHayes F ℓ 1)ˣ × (F[X] ⧸ Ideal.span {M})ˣ :=
  (Units.mapEquiv (monicModHayesMulEquiv ℓ hM)).trans MulEquiv.prodUnits

/-- Over a finite field `F` with `M ≠ 0`, `MonicModHayes F ℓ M` is finite. -/
theorem finite_monicModHayes [Finite F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Finite (MonicModHayes F ℓ M) := by
  have hcard : 0 < Nat.card (F[X] ⧸ Ideal.span {M}) :=
    (natCard_quotient_span_eq_polyNorm hM).symm ▸ polyNorm_pos_iff.mpr hM
  have _ : Finite (F[X] ⧸ Ideal.span {M}) := Nat.finite_of_card_ne_zero hcard.ne'
  exact Finite.of_equiv _ (monicModHayesEquivProd ℓ hM).symm

/-- Over a field `F` with `M ≠ 0`, `|MonicModHayes F ℓ M| = |F| ^ ℓ * polyNorm M`. -/
theorem natCard_monicModHayes (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Nat.card (MonicModHayes F ℓ M) = Nat.card F ^ ℓ * polyNorm M := by
  rw [Nat.card_congr (monicModHayesEquivProd ℓ hM), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    natCard_quotient_span_eq_polyNorm hM]

/-- Over a finite field `F` with `M ≠ 0`, `(MonicModHayes F ℓ M)ˣ` is finite. -/
theorem finite_monicModHayes_units [Finite F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Finite (MonicModHayes F ℓ M)ˣ := by
  have _ := finite_monicModHayes ℓ hM
  exact Finite.of_injective Units.val Units.val_injective

/-- Over a field `F` with `M ≠ 0`, `|(MonicModHayes F ℓ M)ˣ| = |F| ^ ℓ * polyTotient M`. -/
theorem natCard_monicModHayes_units (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Nat.card (MonicModHayes F ℓ M)ˣ = Nat.card F ^ ℓ * polyTotient M := by
  have hb : Function.Bijective (Units.val : (MonicModHayes F ℓ 1)ˣ → MonicModHayes F ℓ 1) :=
    ⟨Units.val_injective, fun c ↦ ⟨(isUnit_monicModHayes_one ℓ c).unit, IsUnit.unit_spec _⟩⟩
  rw [Nat.card_congr (monicModHayesUnitsMulEquiv ℓ hM).toEquiv, Nat.card_prod,
    Nat.card_congr (Equiv.ofBijective _ hb), natCard_monicModHayes ℓ one_ne_zero, polyNorm_one,
    mul_one, polyTotient_of_ne_zero hM]

/-- Every Hayes class `c : MonicModHayes F ℓ M` (`M ≠ 0`) has exact fiber cardinality
`|F| ^ (n - (ℓ + M.natDegree))` inside `monicPolysOfNatDegree F n` whenever
`ℓ + M.natDegree ≤ n`. -/
theorem card_filter_monicPolysOfNatDegree_hayesQuotMk [Finite F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0)
    {n : ℕ} (hn : ℓ + M.natDegree ≤ n) (c : MonicModHayes F ℓ M)
    [DecidablePred fun f : F[X] ↦ ∃ hf : f.Monic, hayesQuotMk ℓ M ⟨f, hf⟩ = c] :
    ((monicPolysOfNatDegree F n).filter fun f ↦
      ∃ hf : f.Monic, hayesQuotMk ℓ M ⟨f, hf⟩ = c).card =
      Nat.card F ^ (n - (ℓ + M.natDegree)) := by
  set S := (monicPolysOfNatDegree F n).filter fun f ↦ ∃ hf : f.Monic, hayesQuotMk ℓ M ⟨f, hf⟩ = c
  have hbij : S ≃ degreeLT F (n - (ℓ + M.natDegree)) :=
    { toFun := fun f ↦
        (monicDegreeSliceHayesEquiv ℓ hM hn
          ⟨⟨f.val, ((mem_monicPolysOfNatDegree n).mp (Finset.mem_filter.mp f.property).1).1⟩,
            ((mem_monicPolysOfNatDegree n).mp (Finset.mem_filter.mp f.property).1).2⟩).2
      invFun := fun Q ↦
        let x := (monicDegreeSliceHayesEquiv ℓ hM hn).symm (c, Q)
        ⟨x.val.val, Finset.mem_filter.mpr ⟨(mem_monicPolysOfNatDegree n).mpr ⟨x.val.property,
            x.property⟩, x.val.property,
          congr_arg Prod.fst ((monicDegreeSliceHayesEquiv ℓ hM hn).apply_symm_apply (c, Q))⟩⟩
      left_inv := fun f ↦ by
        ext1
        obtain ⟨hmem, _, hfc⟩ := Finset.mem_filter.mp f.property
        obtain ⟨hf, hfn⟩ := (mem_monicPolysOfNatDegree n).mp hmem
        set x : {g : monics F // g.val.natDegree = n} := ⟨⟨f.val, hf⟩, hfn⟩
        have hpair : (c, (monicDegreeSliceHayesEquiv ℓ hM hn x).2) =
            monicDegreeSliceHayesEquiv ℓ hM hn x := Prod.ext hfc.symm rfl
        dsimp; rw [hpair, Equiv.symm_apply_apply]
      right_inv := fun Q ↦
        congr_arg Prod.snd ((monicDegreeSliceHayesEquiv ℓ hM hn).apply_symm_apply (c, Q)) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr hbij,
    Nat.card_congr (degreeLTEquiv F (n - (ℓ + M.natDegree))).toEquiv, Nat.card_fun, Nat.card_fin]

end FieldStructure

/-! ### 4. Hayes Characters and Orthogonality -/

/-- An `R`-valued Hayes character modulo `(ℜ_ℓ, M)` over `F` is a multiplicative character on the
congruence quotient monoid `MonicModHayes F ℓ M`. -/
abbrev HayesCharacter (F : Type*) [CommRing F] (R : Type*) [CommMonoidWithZero R]
    (ℓ : ℕ) (M : F[X]) : Type _ :=
  MulChar (MonicModHayes F ℓ M) R

namespace HayesCharacter

section RingEval

variable {F : Type*} [CommRing F] {R : Type*} [CommMonoidWithZero R] {ℓ : ℕ} {M : F[X]}

/-- Extension of a Hayes character `χ : HayesCharacter F R ℓ M` to all polynomials `f : F[X]`,
equal to `χ (hayesQuotMk ℓ M ⟨f, hf⟩)` when `f` is monic and `0` otherwise. -/
noncomputable def evalPoly (χ : HayesCharacter F R ℓ M) (f : F[X]) : R := by
  classical exact if hf : f.Monic then χ (hayesQuotMk ℓ M ⟨f, hf⟩) else 0

/-- Definitional unfolding of `HayesCharacter.evalPoly`. -/
theorem evalPoly_def (χ : HayesCharacter F R ℓ M) (f : F[X]) [Decidable f.Monic] :
    χ.evalPoly f = if hf : f.Monic then χ (hayesQuotMk ℓ M ⟨f, hf⟩) else 0 := by
  unfold evalPoly; split_ifs <;> rfl

/-- Evaluation of `HayesCharacter.evalPoly` on a monic polynomial. -/
@[simp, grind =]
theorem evalPoly_of_monic (χ : HayesCharacter F R ℓ M) {f : F[X]} (hf : f.Monic) :
    χ.evalPoly f = χ (hayesQuotMk ℓ M ⟨f, hf⟩) := by
  classical rw [evalPoly_def, dite_eq_left hf]

/-- Evaluation of `HayesCharacter.evalPoly` on a non-monic polynomial vanishes. -/
theorem evalPoly_of_not_monic (χ : HayesCharacter F R ℓ M) {f : F[X]} (hf : ¬ f.Monic) :
    χ.evalPoly f = 0 := by
  classical rw [evalPoly_def, dite_eq_right hf]

/-- Every Hayes character evaluates to `1` at the polynomial `1`. -/
@[grind =]
theorem evalPoly_one (χ : HayesCharacter F R ℓ M) : χ.evalPoly 1 = 1 := by
  rw [evalPoly_of_monic χ monic_one, hayesQuotMk_mk_one, MulChar.map_one]

/-- Multiplicativity of `HayesCharacter.evalPoly` on monic polynomials. -/
theorem evalPoly_mul_of_monic (χ : HayesCharacter F R ℓ M) {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) :
    χ.evalPoly (f * g) = χ.evalPoly f * χ.evalPoly g := by
  rw [evalPoly_of_monic χ (hf.mul hg), evalPoly_of_monic χ hf, evalPoly_of_monic χ hg]
  change χ (hayesQuotMk ℓ M (⟨f, hf⟩ * ⟨g, hg⟩)) = _
  rw [map_mul, map_mul]

/-- Power preservation of `HayesCharacter.evalPoly` on a monic polynomial. -/
theorem evalPoly_pow_of_monic (χ : HayesCharacter F R ℓ M) {f : F[X]} (hf : f.Monic) (k : ℕ) :
    χ.evalPoly (f ^ k) = χ.evalPoly f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalPoly_one]
  | succ k ih => rw [pow_succ, pow_succ, evalPoly_mul_of_monic χ (hf.pow k) hf, ih]

/-- Finite-product preservation of `HayesCharacter.evalPoly` on monic polynomials. -/
theorem evalPoly_prod_of_monic {ι : Type*} (χ : HayesCharacter F R ℓ M) (s : Finset ι)
    {f : ι → F[X]} (hf : ∀ i ∈ s, (f i).Monic) :
    χ.evalPoly (∏ i ∈ s, f i) = ∏ i ∈ s, χ.evalPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, evalPoly_one]
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, (f i).Monic := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.prod_insert has,
      evalPoly_mul_of_monic χ ha (monic_prod_of_monic s f hs), ih hs]

/-- Hayes-congruent monic polynomials take identical values under `evalPoly`. -/
theorem congr_evalPoly (χ : HayesCharacter F R ℓ M) {f g : F[X]} {hf : f.Monic} {hg : g.Monic}
    (h : hayesRel ℓ M ⟨f, hf⟩ ⟨g, hg⟩) :
    χ.evalPoly f = χ.evalPoly g := by
  rw [evalPoly_of_monic χ hf, evalPoly_of_monic χ hg, hayesQuotMk_eq_iff.mpr h]

/-- Pointwise product of Hayes characters evaluated on a monic polynomial. -/
theorem mul_evalPoly_of_monic (χ₁ χ₂ : HayesCharacter F R ℓ M) {f : F[X]} (hf : f.Monic) :
    (χ₁ * χ₂).evalPoly f = χ₁.evalPoly f * χ₂.evalPoly f := by
  rw [evalPoly_of_monic _ hf, evalPoly_of_monic _ hf, evalPoly_of_monic _ hf, MulChar.mul_apply]

/-- Positive character power `(χ ^ d)` (`d ≠ 0`) evaluated on a monic polynomial. -/
theorem pow_evalPoly_of_monic (χ : HayesCharacter F R ℓ M) {d : ℕ} (hd : d ≠ 0) {f : F[X]}
    (hf : f.Monic) :
    (χ ^ d).evalPoly f = χ.evalPoly f ^ d := by
  rw [evalPoly_of_monic _ hf, evalPoly_of_monic _ hf, MulChar.pow_apply' χ hd]

end RingEval

section FieldEval

variable {F : Type*} [Field F] {R : Type*} [CommMonoidWithZero R] {ℓ : ℕ} {M : F[X]}

/-- If `f` is not coprime to `M` (`M ≠ 0`), then `χ.evalPoly f = 0`. -/
theorem evalPoly_of_not_isCoprime (χ : HayesCharacter F R ℓ M) (hM : M ≠ 0) {f : F[X]}
    (hc : ¬ IsCoprime f M) : χ.evalPoly f = 0 := by
  by_cases hf : f.Monic
  · rw [evalPoly_of_monic χ hf]
    exact χ.map_nonunit (mt (isUnit_hayesQuotMk_iff ℓ hM ⟨f, hf⟩).mp hc)
  · exact evalPoly_of_not_monic χ hf

/-- Evaluation of the trivial Hayes character `1` on a monic polynomial (`M ≠ 0`). -/
theorem one_evalPoly_of_monic (hM : M ≠ 0) {f : F[X]} (hf : f.Monic) [Decidable (IsCoprime f M)] :
    (1 : HayesCharacter F R ℓ M).evalPoly f = if IsCoprime f M then 1 else 0 := by
  split_ifs with hc
  · obtain ⟨u, hu⟩ := (isUnit_hayesQuotMk_iff ℓ hM ⟨f, hf⟩).mpr hc
    rw [evalPoly_of_monic _ hf, ← hu, MulChar.one_apply_coe]
  · exact evalPoly_of_not_isCoprime 1 hM hc

/-- Over a nontrivial target `R` (`M ≠ 0`), `χ.evalPoly f = 0` on monic `f` if and only if `f` is
not coprime to `M`. -/
theorem evalPoly_eq_zero_iff [Nontrivial R] (χ : HayesCharacter F R ℓ M) (hM : M ≠ 0) {f : F[X]}
    (hf : f.Monic) : χ.evalPoly f = 0 ↔ ¬ IsCoprime f M := by
  refine ⟨fun h0 hc ↦ ?_, evalPoly_of_not_isCoprime χ hM⟩
  rw [evalPoly_of_monic χ hf] at h0
  exact (((isUnit_hayesQuotMk_iff ℓ hM ⟨f, hf⟩).mpr hc).map χ).ne_zero h0

end FieldEval

private def mulEquivCongrMonoidHom {G₁ G₂ H : Type*} [Monoid G₁] [Monoid G₂] [CommMonoid H]
    (e : G₁ ≃* G₂) : (G₁ →* H) ≃* (G₂ →* H) where
  toFun φ := φ.comp e.symm.toMonoidHom
  invFun ψ := ψ.comp e.toMonoidHom
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_mul' _ _ := by ext; rfl

private def mulEquivProdMonoidHom {G₁ G₂ H : Type*} [CommMonoid G₁] [CommMonoid G₂]
    [CommMonoid H] : (G₁ × G₂ →* H) ≃* (G₁ →* H) × (G₂ →* H) where
  toFun φ := (φ.comp (MonoidHom.inl G₁ G₂), φ.comp (MonoidHom.inr G₁ G₂))
  invFun p := (p.1.comp (MonoidHom.fst G₁ G₂)) * (p.2.comp (MonoidHom.snd G₁ G₂))
  left_inv φ := by ext ⟨g₁, g₂⟩; simp [← map_mul, Prod.mk_mul_mk]
  right_inv p := by ext x <;> simp
  map_mul' _ _ := by ext x <;> rfl

/-- Multiplicative decomposition of Hayes characters modulo `(ℜ_ℓ, M)` (`M ≠ 0`) into
short-interval characters modulo `(ℜ_ℓ, 1)` and Dirichlet characters modulo `(ℜ_0, M)`. -/
noncomputable def decompMulEquiv {F : Type*} [Field F] (R : Type*) [CommMonoidWithZero R]
    (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    HayesCharacter F R ℓ M ≃* HayesCharacter F R ℓ 1 × HayesCharacter F R 0 M :=
  MulChar.mulEquivToUnitHom.trans <|
    (mulEquivCongrMonoidHom
      ((Units.mapEquiv (monicModHayesDecompMulEquiv ℓ hM)).trans MulEquiv.prodUnits)).trans <|
    mulEquivProdMonoidHom.trans
      (MulChar.mulEquivToUnitHom.symm.prodCongr MulChar.mulEquivToUnitHom.symm)

section FieldComplexEval

variable {F : Type*} [Field F] {R : Type*} [CommMonoidWithZero R] {ℓ : ℕ} {M : F[X]}

/-- Every nontrivial Hayes character `χ ≠ 1` (`M ≠ 0`) has positive total conductor degree
`1 ≤ ℓ + M.natDegree`. -/
theorem one_le_add_natDegree_of_ne_one {χ : HayesCharacter F R ℓ M} (hM : M ≠ 0) (hχ : χ ≠ 1) :
    1 ≤ ℓ + M.natDegree := by
  by_contra hlt
  have hℓ0 : ℓ = 0 := by omega
  have hd0 : M.natDegree = 0 := by omega
  subst hℓ0
  have huM : IsUnit M := isUnit_iff_degree_eq_zero.mpr
    ((degree_eq_natDegree hM).trans (by simp [hd0]))
  have _ : Subsingleton (F[X] ⧸ Ideal.span {M}) :=
    Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr huM)
  have _ : Subsingleton (MonicModHayes F 0 M)ˣ :=
    (monicModHayesUnitsZeroMulEquiv hM).toEquiv.subsingleton
  exact hχ (MulChar.equivToUnitHom.injective (Subsingleton.elim _ _))

private theorem star_mulChar_complex {M₀ : Type*} [CommMonoid M₀] [Finite M₀ˣ]
    (χ : MulChar M₀ ℂ) (a : M₀) : star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (MulChar.norm_apply_unit χ u),
      RCLike.star_def]
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, star_zero]

/-- On a monic polynomial `f` coprime to `M` (`M ≠ 0`, `[Finite F]`), a complex Hayes character
has unit modulus `‖χ.evalPoly f‖ = 1`. -/
theorem norm_evalPoly_of_isCoprime [Finite F] (χ : HayesCharacter F ℂ ℓ M) (hM : M ≠ 0)
    {f : F[X]} (hf : f.Monic) (hcop : IsCoprime f M) : ‖χ.evalPoly f‖ = 1 := by
  have _ : Finite (MonicModHayes F ℓ M)ˣ := finite_monicModHayes_units ℓ hM
  obtain ⟨u, hu⟩ := (isUnit_hayesQuotMk_iff ℓ hM ⟨f, hf⟩).mpr hcop
  rw [evalPoly_of_monic χ hf, ← hu]; exact MulChar.norm_apply_unit χ u

/-- Complex conjugation of `χ.evalPoly f` equals `(χ⁻¹).evalPoly f` for every `f : F[X]` (`M ≠ 0`,
`[Finite F]`). -/
theorem star_evalPoly [Finite F] (χ : HayesCharacter F ℂ ℓ M) (hM : M ≠ 0) (f : F[X]) :
    starRingEnd ℂ (χ.evalPoly f) = evalPoly χ⁻¹ f := by
  have _ : Finite (MonicModHayes F ℓ M)ˣ := finite_monicModHayes_units ℓ hM
  by_cases hf : f.Monic
  · rw [evalPoly_of_monic χ hf, evalPoly_of_monic χ⁻¹ hf, ← RCLike.star_def, star_mulChar_complex]
  · rw [evalPoly_of_not_monic χ hf, evalPoly_of_not_monic χ⁻¹ hf, map_zero]

end FieldComplexEval

end HayesCharacter

section DualCard

variable {F : Type*} [Field F] [Finite F]

private theorem hasEnoughRootsOfUnity_complex_local (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨_, Complex.isPrimitiveRoot_exp n NeZero.out⟩, rootsOfUnity.isCyclic ℂ n⟩

/-- Over a finite field `F` with `M ≠ 0`, `|HayesCharacter F ℂ ℓ M| = |F| ^ ℓ * polyTotient M`. -/
theorem natCard_hayesCharacter (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Nat.card (HayesCharacter F ℂ ℓ M) = Nat.card F ^ ℓ * polyTotient M := by
  have _ : Finite (MonicModHayes F ℓ M)ˣ := finite_monicModHayes_units ℓ hM
  have _ : NeZero (Monoid.exponent (MonicModHayes F ℓ M)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (MonicModHayes F ℓ M)ˣ) :=
    hasEnoughRootsOfUnity_complex_local _
  rw [Nat.card_congr MulChar.equivToUnitHom,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_monicModHayes_units ℓ hM]

/-- Over a finite field `F` with `M ≠ 0`, the group `HayesCharacter F ℂ ℓ M` is finite. -/
theorem finite_hayesCharacter (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    Finite (HayesCharacter F ℂ ℓ M) := by
  have hpos : 0 < Nat.card (HayesCharacter F ℂ ℓ M) := by
    rw [natCard_hayesCharacter ℓ hM]
    refine Nat.mul_pos (pow_pos Nat.card_pos _) ?_
    rw [polyTotient_of_ne_zero hM]
    have hc : 0 < Nat.card (F[X] ⧸ Ideal.span {M}) :=
      (natCard_quotient_span_eq_polyNorm hM).symm ▸ polyNorm_pos_iff.mpr hM
    have _ : Finite (F[X] ⧸ Ideal.span {M}) := Nat.finite_of_card_ne_zero hc.ne'
    have _ : Finite (F[X] ⧸ Ideal.span {M})ˣ := Finite.of_injective Units.val Units.val_injective
    exact Nat.card_pos
  exact Nat.finite_of_card_ne_zero hpos.ne'

/-- Every nontrivial complex Hayes character `χ ≠ 1` (`M ≠ 0`, `[Finite F]`) has finite
multiplicative order `2 ≤ orderOf χ`. -/
theorem HayesCharacter.two_le_orderOf_of_ne_one {ℓ : ℕ} {M : F[X]}
    {χ : HayesCharacter F ℂ ℓ M} (hM : M ≠ 0) (hχ : χ ≠ 1) : 2 ≤ orderOf χ := by
  have _ : Finite (HayesCharacter F ℂ ℓ M) := finite_hayesCharacter ℓ hM
  have hpos : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
  have hne1 : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hχ
  omega

end DualCard

/-- Finite set of all complex Hayes characters modulo `(ℜ_ℓ, M)` when `M ≠ 0` (and `∅` at
`M = 0`). -/
noncomputable def hayesCharactersFinset (F : Type*) [Field F] [Finite F] (ℓ : ℕ) (M : F[X]) :
    Finset (HayesCharacter F ℂ ℓ M) := by
  classical
  exact if hM : M = 0 then ∅
    else @Finset.univ _ (@Fintype.ofFinite _ (finite_hayesCharacter ℓ hM))

section Orthogonality

variable {F : Type*} [Field F]

/-- **Unit-group row orthogonality** for complex Hayes characters (`M ≠ 0`). -/
theorem HayesCharacter.sum_univ_mul_conj {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    [Fintype (MonicModHayes F ℓ M)ˣ] (χ₁ χ₂ : HayesCharacter F ℂ ℓ M)
    [Decidable (χ₁ = χ₂)] :
    ∑ u : (MonicModHayes F ℓ M)ˣ,
        χ₁ (u : MonicModHayes F ℓ M) * starRingEnd ℂ (χ₂ (u : MonicModHayes F ℓ M)) =
      if χ₁ = χ₂ then (Nat.card F ^ ℓ * polyTotient M : ℂ) else 0 := by
  have hterm : ∀ u : (MonicModHayes F ℓ M)ˣ,
      χ₁ (u : MonicModHayes F ℓ M) * starRingEnd ℂ (χ₂ (u : MonicModHayes F ℓ M)) =
        (χ₁ * χ₂⁻¹) (u : MonicModHayes F ℓ M) := fun u ↦ by
    rw [← RCLike.star_def, HayesCharacter.star_mulChar_complex, MulChar.mul_apply]
  simp_rw [hterm]
  split_ifs with hχ
  · subst hχ
    simp_rw [mul_inv_cancel, MulChar.one_apply_coe]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_monicModHayes_units ℓ hM, nsmul_one, Nat.cast_mul, Nat.cast_pow]
  · set ψ : HayesCharacter F ℂ ℓ M := χ₁ * χ₂⁻¹
    have hψ : ψ ≠ 1 := mul_inv_eq_one.not.mpr hχ
    have hφ : MulChar.mulEquivToUnitHom ψ ≠ 1 := fun h ↦
      hψ (MulChar.mulEquivToUnitHom.injective (h.trans (map_one _).symm))
    obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.mp hφ
    have hu₀' : ψ (u₀ : MonicModHayes F ℓ M) ≠ 1 := fun h ↦ hu₀ (Units.ext h)
    set S : ℂ := ∑ u : (MonicModHayes F ℓ M)ˣ, ψ (u : MonicModHayes F ℓ M)
    have hmul : ψ (u₀ : MonicModHayes F ℓ M) * S = S := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ fun u ↦ ?_
      change _ = ψ ((u₀ * u : (MonicModHayes F ℓ M)ˣ) : MonicModHayes F ℓ M)
      rw [Units.val_mul, map_mul]
    have hzero : (ψ (u₀ : MonicModHayes F ℓ M) - 1) * S = 0 := by
      rw [sub_mul, hmul, one_mul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu₀')

variable [Finite F]

/-- For `M ≠ 0`, every `χ : HayesCharacter F ℂ ℓ M` belongs to `hayesCharactersFinset F ℓ M`. -/
@[simp]
theorem mem_hayesCharactersFinset {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    (χ : HayesCharacter F ℂ ℓ M) : χ ∈ hayesCharactersFinset F ℓ M := by
  unfold hayesCharactersFinset
  rw [dite_eq_right hM]
  exact @Finset.mem_univ _ (@Fintype.ofFinite _ (finite_hayesCharacter ℓ hM)) χ

/-- Cardinality of `hayesCharactersFinset F ℓ M` for `M ≠ 0` is `|F| ^ ℓ * polyTotient M`. -/
theorem card_hayesCharactersFinset (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    (hayesCharactersFinset F ℓ M).card = Nat.card F ^ ℓ * polyTotient M := by
  unfold hayesCharactersFinset
  rw [dite_eq_right hM]
  let _ : Fintype (HayesCharacter F ℂ ℓ M) := @Fintype.ofFinite _ (finite_hayesCharacter ℓ hM)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_hayesCharacter ℓ hM]

namespace HayesCharacter

/-- **Degree-slice orthogonality** for complex Hayes characters: for `M ≠ 0` and
`ℓ + M.natDegree ≤ n`, summing `χ.evalPoly` over `monicPolysOfNatDegree F n` yields
`|F| ^ (n - M.natDegree) * polyTotient M` when `χ = 1` and `0` when `χ ≠ 1`. -/
theorem sum_monicPolysOfNatDegree_evalPoly {ℓ n : ℕ} {M : F[X]} (hM : M ≠ 0)
    (hn : ℓ + M.natDegree ≤ n) (χ : HayesCharacter F ℂ ℓ M) [Decidable (χ = 1)] :
    ∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f =
      if χ = 1 then (Nat.card F ^ (n - M.natDegree) * polyTotient M : ℂ) else 0 := by
  classical
  have _ : Finite (MonicModHayes F ℓ M) := finite_monicModHayes ℓ hM
  let _ : Fintype (MonicModHayes F ℓ M) := Fintype.ofFinite _
  let m := n - (ℓ + M.natDegree)
  have _ : Finite (degreeLT F m) := Finite.of_equiv _ (degreeLTEquiv F m).symm.toEquiv
  let _ : Fintype (degreeLT F m) := Fintype.ofFinite _
  let _ : Fintype {f : monics F // f.val.natDegree = n} :=
    Fintype.ofEquiv _ (monicDegreeSliceHayesEquiv ℓ hM hn).symm
  have hsum1 : ∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f =
      ∑ x : {f : monics F // f.val.natDegree = n}, χ (hayesQuotMk ℓ M x.val) := by
    rw [← Finset.sum_coe_sort (monicPolysOfNatDegree F n)]
    refine Fintype.sum_equiv
      { toFun := fun f ↦ ⟨⟨f.val, ((mem_monicPolysOfNatDegree n).mp f.property).1⟩,
          ((mem_monicPolysOfNatDegree n).mp f.property).2⟩
        invFun := fun x ↦ ⟨x.val.val,
            (mem_monicPolysOfNatDegree n).mpr ⟨x.val.property, x.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun f ↦
      evalPoly_of_monic χ ((mem_monicPolysOfNatDegree n).mp f.property).1
  have hsum2 : ∑ x : {f : monics F // f.val.natDegree = n}, χ (hayesQuotMk ℓ M x.val) =
      (Fintype.card (degreeLT F m) : ℂ) * ∑ c : MonicModHayes F ℓ M, χ c := by
    have heq := Fintype.sum_equiv (monicDegreeSliceHayesEquiv ℓ hM hn)
      (fun x ↦ χ (hayesQuotMk ℓ M x.val)) (fun p ↦ χ p.1) fun _ ↦ rfl
    rw [heq, Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hcard_m : Fintype.card (degreeLT F m) = Nat.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (degreeLTEquiv F m).toEquiv, Nat.card_fun,
      Nat.card_fin]
  rw [hsum1, hsum2, hcard_m]
  split_ifs with hχ
  · subst hχ
    rw [MulChar.sum_one_eq_card_units, ← Nat.card_eq_fintype_card,
      natCard_monicModHayes_units ℓ hM]
    push_cast
    rw [← mul_assoc, ← pow_add, show m + ℓ = n - M.natDegree by omega]
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- **Congruence-class column orthogonality** for complex Hayes characters: for `M ≠ 0` and monic
polynomials `f, g` with `g` coprime to `M`, summing `χ.evalPoly f * conj(χ.evalPoly g)` over all
complex Hayes characters yields `|F| ^ ℓ * polyTotient M` if `hayesRel ℓ M ⟨f, hf⟩ ⟨g, hg⟩` and
`0` otherwise. -/
theorem sum_hayesCharactersFinset_evalPoly_mul_conj {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    {f g : F[X]} (hf : f.Monic) (hg : g.Monic) (hgc : IsCoprime g M)
    [Decidable (hayesRel ℓ M ⟨f, hf⟩ ⟨g, hg⟩)] :
    ∑ χ ∈ hayesCharactersFinset F ℓ M, χ.evalPoly f * starRingEnd ℂ (χ.evalPoly g) =
      if hayesRel ℓ M ⟨f, hf⟩ ⟨g, hg⟩ then (Nat.card F ^ ℓ * polyTotient M : ℂ) else 0 := by
  classical
  have _ : Finite (MonicModHayes F ℓ M)ˣ := finite_monicModHayes_units ℓ hM
  let _ : Fintype (MonicModHayes F ℓ M)ˣ := Fintype.ofFinite _
  have _ : NeZero (Monoid.exponent (MonicModHayes F ℓ M)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (MonicModHayes F ℓ M)ˣ) :=
    hasEnoughRootsOfUnity_complex_local _
  let ftype : Fintype (HayesCharacter F ℂ ℓ M) := @Fintype.ofFinite _ (finite_hayesCharacter ℓ hM)
  have hfin : hayesCharactersFinset F ℓ M = @Finset.univ _ ftype := by
    unfold hayesCharactersFinset; rw [dite_eq_right hM]
  rw [hfin]
  obtain ⟨ug, hug⟩ := (isUnit_hayesQuotMk_iff ℓ hM ⟨g, hg⟩).mpr hgc
  by_cases hfc : IsCoprime f M
  · obtain ⟨uf, huf⟩ := (isUnit_hayesQuotMk_iff ℓ hM ⟨f, hf⟩).mpr hfc
    have hsum : ∑ χ : HayesCharacter F ℂ ℓ M, χ.evalPoly f * starRingEnd ℂ (χ.evalPoly g) =
        ∑ φ : (MonicModHayes F ℓ M)ˣ →* ℂˣ, ((φ (uf * ug⁻¹) : ℂˣ) : ℂ) := by
      refine Fintype.sum_equiv MulChar.equivToUnitHom _ _ fun χ ↦ ?_
      rw [star_evalPoly χ hM g, evalPoly_of_monic χ hf, evalPoly_of_monic χ⁻¹ hg, ← huf, ← hug,
        MulChar.inv_apply_eq_inv']
      have h1 : χ (uf : MonicModHayes F ℓ M) = ((MulChar.equivToUnitHom χ uf : ℂˣ) : ℂ) := rfl
      have h2 : (χ (ug : MonicModHayes F ℓ M))⁻¹ =
          (((MulChar.equivToUnitHom χ ug)⁻¹ : ℂˣ) : ℂ) := by
        rw [Units.val_inv_eq_inv_val]; rfl
      rw [h1, h2, ← Units.val_mul, ← map_inv, ← map_mul]
    rw [hsum, CommGroup.sum_monoidHom_apply_eq_ite (G := (MonicModHayes F ℓ M)ˣ) (M := ℂ),
      natCard_monicModHayes_units ℓ hM]
    have heq : uf * ug⁻¹ = 1 ↔ hayesRel ℓ M ⟨f, hf⟩ ⟨g, hg⟩ := by
      rw [mul_inv_eq_one, Units.ext_iff, huf, hug, hayesQuotMk_eq_iff]
    split_ifs with h₁ h₂ h₂
    · push_cast; rfl
    · exact absurd (heq.mp h₁) h₂
    · exact absurd (heq.mpr h₂) h₁
    · rfl
  · have hnot : ¬ hayesRel ℓ M ⟨f, hf⟩ ⟨g, hg⟩ := fun hrel ↦
      hfc ((isUnit_hayesQuotMk_iff ℓ hM ⟨f, hf⟩).mp
        ((hayesQuotMk_eq_iff.mpr hrel).symm ▸ hug ▸ ug.isUnit))
    rw [ite_eq_right hnot]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    rw [evalPoly_of_not_isCoprime χ hM hfc, zero_mul]

end HayesCharacter

end Orthogonality

/-! ### 5. Concrete Finite-Field Witnesses -/

section Witnesses

private theorem irreducible_X_sq_add_one_zmod_three :
    Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  set P : (ZMod 3)[X] := X ^ 2 + 1
  have hmonic : P.Monic := by
    change (X ^ 2 + C (1 : ZMod 3)).Monic; exact monic_X_pow_add_C 1 (by decide)
  have hdeg : P.natDegree = 2 := by
    change (X ^ 2 + C (1 : ZMod 3)).natDegree = 2; exact natDegree_X_pow_add_C
  have hnoroot : ∀ x : ZMod 3, P.eval x ≠ 0 := by
    intro x; dsimp only [P]; rw [eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hmonic.ne_zero (by rwa [h, zero_mul] at hab)
  have hb0 : b ≠ 0 := fun h ↦ hmonic.ne_zero (by rwa [h, mul_zero] at hab)
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  rcases Nat.eq_zero_or_pos a.natDegree with ha | ha
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr ((degree_eq_natDegree ha0).trans (by simp [ha])))
  · rcases Nat.eq_zero_or_pos b.natDegree with hb | hb
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr
        ((degree_eq_natDegree hb0).trans (by simp [hb])))
    · have ha1 : a.natDegree = 1 := by omega
      set x₀ : ZMod 3 := -a.coeff 0 * (a.coeff 1)⁻¹
      have hroot : a.eval x₀ = 0 := by
        have hc1 : a.coeff 1 ≠ 0 := by rwa [← ha1, ← leadingCoeff, leadingCoeff_ne_zero]
        have ha_eq := eq_X_add_C_of_natDegree_le_one ha1.le
        rw [ha_eq]
        simp only [eval_add, eval_mul, eval_C, eval_X, x₀]
        calc a.coeff 1 * (-a.coeff 0 * (a.coeff 1)⁻¹) + a.coeff 0
            = -a.coeff 0 * (a.coeff 1 * (a.coeff 1)⁻¹) + a.coeff 0 := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hc1, mul_one, neg_add_cancel]
      have hProot : P.eval x₀ = 0 := by rw [hab, eval_mul, hroot, zero_mul]
      exact absurd hProot (hnoroot _)

/-- Over `ZMod 3` with `ℓ = 1` and `M = X ^ 2 + 1`, the Hayes unit group has cardinality `24`. -/
theorem natCard_monicModHayes_units_zmod_three_X_sq_add_one :
    Nat.card (MonicModHayes (ZMod 3) 1 (X ^ 2 + 1))ˣ = 24 := by
  have hirr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := irreducible_X_sq_add_one_zmod_three
  have hmonic : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    change (X ^ 2 + C (1 : ZMod 3)).Monic; exact monic_X_pow_add_C 1 (by decide)
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
    change (X ^ 2 + C (1 : ZMod 3)).natDegree = 2; exact natDegree_X_pow_add_C
  rw [natCard_monicModHayes_units 1 hirr.ne_zero, polyTotient_irreducible hirr, hmonic.polyNorm,
    hdeg, Nat.card_zmod]
  norm_num

/-- Over `ZMod 2` with `ℓ = 1` and `M = 1`, the complex Hayes character group is nontrivial. -/
theorem nontrivial_hayesCharacter_zmod_two_one_one :
    Nontrivial (HayesCharacter (ZMod 2) ℂ 1 1) := by
  have _ : Finite (HayesCharacter (ZMod 2) ℂ 1 1) :=
    finite_hayesCharacter 1 (one_ne_zero : (1 : (ZMod 2)[X]) ≠ 0)
  have hcard : Nat.card (HayesCharacter (ZMod 2) ℂ 1 1) = 2 := by
    rw [natCard_hayesCharacter 1 (one_ne_zero : (1 : (ZMod 2)[X]) ≠ 0), polyTotient_one,
      Nat.card_zmod]
    norm_num
  exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

/-- Over `ZMod 2` with `ℓ = 1` and `M = 1`, there exists a nontrivial complex Hayes character
`χ ≠ 1`. -/
theorem exists_hayesCharacter_ne_one_zmod_two :
    ∃ χ : HayesCharacter (ZMod 2) ℂ 1 1, χ ≠ 1 := by
  have _ := nontrivial_hayesCharacter_zmod_two_one_one
  exact exists_ne 1

end Witnesses

end Polynomial
