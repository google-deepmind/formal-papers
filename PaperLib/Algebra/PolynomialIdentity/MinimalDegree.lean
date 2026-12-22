module

public import PaperLib.Algebra.PolynomialIdentity.Multilinearization

/-!
# Monic Noncommutative Polynomials, Minimal PI Degrees, and Central Generation

This module develops monic noncommutative polynomials over commutative semirings and rings,
defines the minimal polynomial-identity degree `Algebra.minPIDegree` and PI degree
`Algebra.piDegree` over `ℤ`, computes their exact values on commutative rings (`2` and `1`),
matrix rings (`2 * n` and `n`), and free algebras (`0`), establishes functorial monotonicity
under injective/surjective ring homomorphisms and invariance under ring isomorphisms and opposite
rings (`Aᵐᵒᵖ`), and deduces standard polynomial identities from finite generation over a central
subring:

1. **Monic noncommutative polynomials (`FreeAlgebra.IsMonic`)**: existence of a maximal-length
   word of length `f.totalDegree` with word coefficient `1`, specialization to
   `FreeAlgebra.multilinearPoly`, `FreeAlgebra.standardPoly`, and `FreeAlgebra.commutatorPoly`,
   and preservation under word reversal `FreeAlgebra.reverseOpEquiv`.
2. **Minimal PI degree and PI degree (`Algebra.minPIDegree`, `Algebra.piDegree`)**: degree-`1`
   obstruction over nontrivial rings, exact values on nontrivial commutative rings and
   `Matrix (Fin n) (Fin n) R`, vanishing on `FreeAlgebra ℚ ℕ`, homomorphism monotonicity,
   `RingEquiv` invariance, and `MulOpposite` invariance `minPIDegree Aᵐᵒᵖ = minPIDegree A` and
   `piDegree Aᵐᵒᵖ = piDegree A`.
3. **Finite central module criterion**: rings finitely spanned over a central subring satisfy
   standard alternating identities and are `PI`-algebras.

## Main declarations

- `FreeAlgebra.IsMonic`, `FreeAlgebra.isMonic_def`, `FreeAlgebra.isMonic_iff`,
  `FreeAlgebra.IsMonic.hasUnitWordCoeff`, `FreeAlgebra.IsMonic.ne_zero`,
  `FreeAlgebra.totalDegree_multilinearPoly_of_one`, `FreeAlgebra.isMonic_multilinearPoly`,
  `FreeAlgebra.standardPoly_eq_multilinearPoly`, `FreeAlgebra.standardPoly_two`,
  `FreeAlgebra.isMonic_standardPoly`, `FreeAlgebra.isMonic_commutatorPoly`,
  `FreeAlgebra.totalDegree_unop_reverseOpEquiv`, `FreeAlgebra.isMonic_unop_reverseOpEquiv_iff`.
- `Algebra.monicPIDegreeSet`, `Algebra.minPIDegree`, `Algebra.piDegree`,
  `Algebra.minPIDegree_le_of_satisfiesPoly`,
  `Algebra.not_satisfiesPoly_of_isMonic_of_totalDegree_eq_one`,
  `Algebra.minPIDegree_of_commRing`, `Algebra.piDegree_of_commRing`,
  `Algebra.minPIDegree_and_piDegree_int`, `Algebra.minPIDegree_and_piDegree_freeAlgebra_nat`,
  `Algebra.minPIDegree_and_piDegree_le_of_injective`,
  `Algebra.minPIDegree_and_piDegree_le_of_surjective`, `RingEquiv.minPIDegree_eq`,
  `RingEquiv.piDegree_eq`, `Algebra.minPIDegree_mulOpposite`, `Algebra.piDegree_mulOpposite`.
- `Algebra.satisfiesPoly_standardPoly_of_span_subring_le_center`,
  `Algebra.isPI_of_finite_subring_le_center`, `Algebra.isPI_of_finite_center`,
  `Matrix.minPIDegree_eq_two_mul`, `Matrix.piDegree_eq`,
  `Matrix.minPIDegree_and_piDegree_fin_two_int`.

## References

* Sanu Bera, Sugata Mandal, Soumendu Nandy, *Quantum Heisenberg Enveloping Algebra*,
  arXiv:2402.03793 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Monic Noncommutative Polynomials -/

namespace FreeAlgebra

section IsMonic

variable {R X : Type*} [CommSemiring R]

/-- A noncommutative polynomial `f : FreeAlgebra R X` is **monic** if some word `w` of maximal
length `f.totalDegree` appears in `f` with scalar coefficient `1`. -/
def IsMonic (f : FreeAlgebra R X) : Prop :=
  ∃ w : FreeMonoid X, w.toList.length = f.totalDegree ∧ wordCoeff f w = 1

/-- Definitional expansion of `FreeAlgebra.IsMonic`. -/
theorem isMonic_def (f : FreeAlgebra R X) :
    f.IsMonic = ∃ w : FreeMonoid X, w.toList.length = f.totalDegree ∧ wordCoeff f w = 1 := by
  rfl

/-- Characterization of `FreeAlgebra.IsMonic`. -/
@[grind =]
theorem isMonic_iff {f : FreeAlgebra R X} :
    f.IsMonic ↔ ∃ w : FreeMonoid X, w.toList.length = f.totalDegree ∧ wordCoeff f w = 1 := by
  exact Iff.rfl

/-- Every monic noncommutative polynomial has a unit word coefficient. -/
theorem IsMonic.hasUnitWordCoeff {f : FreeAlgebra R X} (hf : f.IsMonic) : f.HasUnitWordCoeff :=
  let ⟨w, _, hw⟩ := hf; ⟨w, hw ▸ isUnit_one⟩

/-- Every monic noncommutative polynomial over a nontrivial base semiring is nonzero. -/
theorem IsMonic.ne_zero [Nontrivial R] {f : FreeAlgebra R X} (hf : f.IsMonic) : f ≠ 0 :=
  hf.hasUnitWordCoeff.ne_zero

@[simp]
theorem not_isMonic_zero [Nontrivial R] : ¬ (0 : FreeAlgebra R X).IsMonic :=
  fun h ↦ h.ne_zero rfl

@[simp]
theorem totalDegree_one : (1 : FreeAlgebra R X).totalDegree = 0 := by
  refine Nat.eq_zero_of_le_zero (totalDegree_le_iff.mpr fun w hw ↦ ?_)
  rw [wordCoeff_one] at hw; by_cases h : w.toList = [] <;> simp [h] at hw ⊢

@[simp]
theorem isMonic_one : (1 : FreeAlgebra R X).IsMonic := ⟨1, by simp, wordCoeff_one_one⟩

/-- Over a nontrivial base semiring, `FreeAlgebra.multilinearPoly R c` with `c 1 = 1` has total
degree `d`. -/
theorem totalDegree_multilinearPoly_of_one [Nontrivial R] {d : ℕ} {c : Equiv.Perm (Fin d) → R}
    (hc : c 1 = 1) : (multilinearPoly R c).totalDegree = d := by
  refine le_antisymm (totalDegree_le_iff.mpr fun w hw ↦ ?_) ?_
  · by_contra hgt
    exact hw (wordCoeff_multilinearPoly_eq_zero_of_forall_ne R c
      fun σ h ↦ by subst h; simp at hgt)
  · have hw_ne : wordCoeff (multilinearPoly R c)
        (FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin d)))) ≠ 0 := by
      rw [wordCoeff_multilinearPoly_ofFn, hc]; exact one_ne_zero
    simpa using length_le_totalDegree hw_ne

/-- Any multilinear polynomial `FreeAlgebra.multilinearPoly R c` with `c 1 = 1` is monic. -/
theorem isMonic_multilinearPoly {d : ℕ} {c : Equiv.Perm (Fin d) → R} (hc : c 1 = 1) :
    (multilinearPoly R c).IsMonic := by
  by_cases hR : Nontrivial R
  · exact ⟨FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin d))),
      by simp [totalDegree_multilinearPoly_of_one hc],
      by rw [wordCoeff_multilinearPoly_ofFn, hc]⟩
  · rw [not_nontrivial_iff_subsingleton] at hR
    have hdeg : (multilinearPoly R c).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (totalDegree_le_iff.mpr fun _ hw ↦ absurd (Subsingleton.elim _ _) hw)
    exact ⟨1, by simp [hdeg], Subsingleton.elim _ _⟩

/-- Reversing words via `FreeAlgebra.reverseOpEquiv` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_unop_reverseOpEquiv (f : FreeAlgebra R X) :
    (reverseOpEquiv R X f).unop.totalDegree = f.totalDegree := by
  have hle : ∀ g : FreeAlgebra R X, (reverseOpEquiv R X g).unop.totalDegree ≤ g.totalDegree :=
    fun g ↦ totalDegree_le_iff.mpr fun u hu ↦ by
      let w : FreeMonoid X := FreeMonoid.ofList u.toList.reverse
      have hu' : FreeMonoid.ofList w.toList.reverse = u := by ext1; simp [w]
      have hw : wordCoeff g w ≠ 0 := by rwa [← wordCoeff_unop_reverseOpEquiv, hu']
      have hlen : u.toList.length = w.toList.length := by simp [w]
      exact hlen ▸ length_le_totalDegree hw
  refine le_antisymm (hle f) ?_
  calc f.totalDegree
      = (reverseOpEquiv R X (reverseOpEquiv R X f).unop).unop.totalDegree := by
          rw [unop_reverseOpEquiv_unop_reverseOpEquiv]
    _ ≤ (reverseOpEquiv R X f).unop.totalDegree := hle _

/-- Reversing words via `FreeAlgebra.reverseOpEquiv` preserves `IsMonic`. -/
@[simp]
theorem isMonic_unop_reverseOpEquiv_iff {f : FreeAlgebra R X} :
    (reverseOpEquiv R X f).unop.IsMonic ↔ f.IsMonic := by
  have himp : ∀ g : FreeAlgebra R X, g.IsMonic → (reverseOpEquiv R X g).unop.IsMonic := by
    rintro g ⟨w, hw_len, hw_one⟩
    refine ⟨FreeMonoid.ofList w.toList.reverse, ?_, ?_⟩
    · simp [hw_len]
    · rwa [wordCoeff_unop_reverseOpEquiv]
  refine ⟨fun h ↦ ?_, himp f⟩
  have h' := himp _ h
  rwa [unop_reverseOpEquiv_unop_reverseOpEquiv] at h'

end IsMonic

section StandardAndCommutatorMonic

variable (R : Type*) [CommRing R]

/-- Expressing `FreeAlgebra.standardPoly` as a multilinear polynomial with sign coefficients. -/
theorem standardPoly_eq_multilinearPoly (d : ℕ) :
    standardPoly R d = multilinearPoly R (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : R)) := by
  rw [standardPoly_def, multilinearPoly_def]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, Int.cast_smul_eq_zsmul]

/-- The degree-`2` standard polynomial equals the commutator polynomial. -/
theorem standardPoly_two : standardPoly R 2 = commutatorPoly R := by
  have hid : FreeAlgebra.lift R (FreeAlgebra.ι R) (standardPoly R 2) = standardPoly R 2 :=
    DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun _ ↦ by simp) :
      FreeAlgebra.lift R (FreeAlgebra.ι R) = AlgHom.id R _) _
  rw [← hid, lift_standardPoly, Algebra.standardIdentity_two, commutatorPoly_def]

@[simp]
theorem totalDegree_standardPoly [Nontrivial R] (d : ℕ) : (standardPoly R d).totalDegree = d := by
  rw [standardPoly_eq_multilinearPoly]; exact totalDegree_multilinearPoly_of_one (by simp)

/-- Every standard polynomial `FreeAlgebra.standardPoly R d` is monic. -/
theorem isMonic_standardPoly (d : ℕ) : (standardPoly R d).IsMonic := by
  rw [standardPoly_eq_multilinearPoly]; exact isMonic_multilinearPoly (by simp)

@[simp]
theorem totalDegree_commutatorPoly [Nontrivial R] : (commutatorPoly R).totalDegree = 2 := by
  rw [← standardPoly_two, totalDegree_standardPoly]

/-- The commutator polynomial `FreeAlgebra.commutatorPoly R` is monic. -/
theorem isMonic_commutatorPoly : (commutatorPoly R).IsMonic := by
  rw [← standardPoly_two]; exact isMonic_standardPoly R 2

end StandardAndCommutatorMonic

end FreeAlgebra

/-! ### 2. Minimal PI Degree, PI Degree, and Central Module Generation -/

namespace Algebra

section MinPIDegreeAndPIDegree

/-- The set of positive degrees `d ≥ 1` of monic integer polynomials satisfied by a ring `A`. -/
def monicPIDegreeSet (A : Type*) [Ring A] : Set ℕ :=
  { d : ℕ | 1 ≤ d ∧ ∃ (k : ℕ) (f : FreeAlgebra ℤ (Fin k)),
    f.IsMonic ∧ f.totalDegree = d ∧ SatisfiesPoly ℤ A f }

/-- Definitional expansion of `Algebra.monicPIDegreeSet`. -/
theorem monicPIDegreeSet_def (A : Type*) [Ring A] :
    monicPIDegreeSet A = { d : ℕ | 1 ≤ d ∧ ∃ (k : ℕ) (f : FreeAlgebra ℤ (Fin k)),
      f.IsMonic ∧ f.totalDegree = d ∧ SatisfiesPoly ℤ A f } := by
  rfl

@[simp, grind =]
theorem mem_monicPIDegreeSet_iff {A : Type*} [Ring A] {d : ℕ} :
    d ∈ monicPIDegreeSet A ↔ 1 ≤ d ∧ ∃ (k : ℕ) (f : FreeAlgebra ℤ (Fin k)),
      f.IsMonic ∧ f.totalDegree = d ∧ SatisfiesPoly ℤ A f := by
  exact Iff.rfl

/-- The **minimal polynomial-identity degree** of an associative unital ring `A`: the least
`d ≥ 1` such that `A` satisfies a monic noncommutative polynomial over `ℤ` of total degree `d`
(`0` when no such polynomial exists). -/
noncomputable def minPIDegree (A : Type*) [Ring A] : ℕ := sInf (monicPIDegreeSet A)

/-- Definitional expansion of `Algebra.minPIDegree`. -/
theorem minPIDegree_def (A : Type*) [Ring A] : minPIDegree A = sInf (monicPIDegreeSet A) := by
  rfl

/-- The **PI degree** $\mathrm{pideg}(A) := \lfloor \mathrm{minPIDegree}(A) / 2 \rfloor$. -/
noncomputable def piDegree (A : Type*) [Ring A] : ℕ := minPIDegree A / 2

/-- Definitional expansion of `Algebra.piDegree`. -/
theorem piDegree_def (A : Type*) [Ring A] : piDegree A = minPIDegree A / 2 := by
  rfl

/-- Any monic integer polynomial identity of degree `d ≥ 1` bounds `minPIDegree A` between `1` and
`d`. -/
theorem minPIDegree_le_of_satisfiesPoly {A : Type*} [Ring A] {d k : ℕ} (hd : 1 ≤ d)
    {f : FreeAlgebra ℤ (Fin k)} (hf : f.IsMonic) (hdeg : f.totalDegree = d)
    (hsat : SatisfiesPoly ℤ A f) :
    1 ≤ minPIDegree A ∧ minPIDegree A ≤ d :=
  let hmem : d ∈ monicPIDegreeSet A := ⟨hd, k, f, hf, hdeg, hsat⟩
  ⟨(Nat.sInf_mem ⟨d, hmem⟩).1, Nat.sInf_le hmem⟩

/-- `1 ≤ minPIDegree A` holds if and only if `monicPIDegreeSet A` is nonempty. -/
theorem one_le_minPIDegree_iff {A : Type*} [Ring A] :
    1 ≤ minPIDegree A ↔ (monicPIDegreeSet A).Nonempty := by
  refine ⟨fun h ↦ ?_, fun hne ↦ (Nat.sInf_mem hne).1⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [minPIDegree, hemp] at h

/-- When `1 ≤ minPIDegree A`, `minPIDegree A` is itself achieved by a monic integer identity. -/
theorem minPIDegree_mem_of_one_le {A : Type*} [Ring A] (h : 1 ≤ minPIDegree A) :
    minPIDegree A ∈ monicPIDegreeSet A :=
  Nat.sInf_mem (one_le_minPIDegree_iff.mp h)

/-- No nontrivial associative unital ring `A` satisfies a monic integer polynomial of degree
`1`. -/
theorem not_satisfiesPoly_of_isMonic_of_totalDegree_eq_one {A : Type*} [Ring A] [Nontrivial A]
    {k : ℕ} {f : FreeAlgebra ℤ (Fin k)} (hf : f.IsMonic) (hd : f.totalDegree = 1) :
    ¬ SatisfiesPoly ℤ A f := by
  intro hsat
  obtain ⟨w₀, hw₀_len, hw₀_one⟩ := hf
  obtain ⟨⟨c, hc1, hsat_ml⟩, _, _⟩ := exists_multilinear_satisfiesPoly_of_satisfiesPoly
    hd.le le_rfl (hw₀_len.trans hd) (hw₀_one ▸ isUnit_one) hsat
  have hv := hsat_ml (fun _ : Fin 1 ↦ (1 : A))
  rw [FreeAlgebra.lift_multilinearPoly, Fintype.sum_unique,
    show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _, hc1] at hv
  simp at hv

/-- Every monic integer identity degree of a nontrivial ring is at least `2`. -/
theorem two_le_of_mem_monicPIDegreeSet {A : Type*} [Ring A] [Nontrivial A] {d : ℕ}
    (hd : d ∈ monicPIDegreeSet A) : 2 ≤ d := by
  obtain ⟨hd1, k, f, hf, hdeg, hsat⟩ := hd
  by_contra hlt
  exact not_satisfiesPoly_of_isMonic_of_totalDegree_eq_one hf (hdeg.trans (by omega)) hsat

@[simp]
theorem minPIDegree_of_commRing (R : Type*) [CommRing R] [Nontrivial R] : minPIDegree R = 2 := by
  have hmem : 2 ∈ monicPIDegreeSet R :=
    ⟨by omega, 2, FreeAlgebra.commutatorPoly ℤ, FreeAlgebra.isMonic_commutatorPoly ℤ,
      FreeAlgebra.totalDegree_commutatorPoly ℤ, satisfiesPoly_commutatorPoly_iff.mpr mul_comm⟩
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ fun _ ↦ two_le_of_mem_monicPIDegreeSet)

@[simp]
theorem piDegree_of_commRing (R : Type*) [CommRing R] [Nontrivial R] : piDegree R = 1 := by
  rw [piDegree_def, minPIDegree_of_commRing]

/-- Concrete values of `minPIDegree` and `piDegree` on `ℤ`. -/
theorem minPIDegree_and_piDegree_int : minPIDegree ℤ = 2 ∧ piDegree ℤ = 1 :=
  ⟨minPIDegree_of_commRing ℤ, piDegree_of_commRing ℤ⟩

/-- Negative witness: `FreeAlgebra ℚ ℕ` has `minPIDegree = 0` and `piDegree = 0`. -/
theorem minPIDegree_and_piDegree_freeAlgebra_nat :
    minPIDegree (FreeAlgebra ℚ ℕ) = 0 ∧ piDegree (FreeAlgebra ℚ ℕ) = 0 := by
  have hemp : monicPIDegreeSet (FreeAlgebra ℚ ℕ) = ∅ := by
    ext d; simp only [mem_monicPIDegreeSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨k, f, ⟨w, _, hw⟩, _, hsat⟩
    let fQ : FreeAlgebra ℚ (Fin k) := FreeAlgebra.mapRingHom (Int.castRingHom ℚ) f
    have hunit : fQ.HasUnitWordCoeff := ⟨w, by rw [FreeAlgebra.wordCoeff_mapRingHom, hw]; simp⟩
    exact not_isPI_freeAlgebra_nat (R := ℚ) (IsPI.of_satisfiesPoly_fin hunit fun v ↦ by
      rw [FreeAlgebra.lift_mapRingHom_intCast]; exact hsat v)
  have hm : minPIDegree (FreeAlgebra ℚ ℕ) = 0 := by simp [minPIDegree, hemp]
  exact ⟨hm, by simp [piDegree, hm]⟩

private lemma satisfiesPoly_int_of_injective {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (hφ : Function.Injective φ) {X : Type*} {f : FreeAlgebra ℤ X} (hf : SatisfiesPoly ℤ B f) :
    SatisfiesPoly ℤ A f :=
  hf.of_injective { φ with commutes' := fun _ ↦ by simp } hφ

private lemma satisfiesPoly_int_of_surjective {A B : Type*} [Ring A] [Ring B] (π : A →+* B)
    (hπ : Function.Surjective π) {X : Type*} {f : FreeAlgebra ℤ X} (hf : SatisfiesPoly ℤ A f) :
    SatisfiesPoly ℤ B f :=
  hf.of_surjective { π with commutes' := fun _ ↦ by simp } hπ

/-- Injective ring homomorphisms reflect monic identity degrees when `1 ≤ minPIDegree B`. -/
theorem minPIDegree_and_piDegree_le_of_injective {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (hφ : Function.Injective φ) (hB : 1 ≤ minPIDegree B) :
    1 ≤ minPIDegree A ∧ minPIDegree A ≤ minPIDegree B ∧ piDegree A ≤ piDegree B := by
  obtain ⟨hd, k, f, hf, hdeg, hsat⟩ := minPIDegree_mem_of_one_le hB
  obtain ⟨h1, hle⟩ := minPIDegree_le_of_satisfiesPoly hd hf hdeg
    (satisfiesPoly_int_of_injective φ hφ hsat)
  exact ⟨h1, hle, Nat.div_le_div_right hle⟩

/-- Surjective ring homomorphisms push forward monic identity degrees when `1 ≤ minPIDegree A`. -/
theorem minPIDegree_and_piDegree_le_of_surjective {A B : Type*} [Ring A] [Ring B] (π : A →+* B)
    (hπ : Function.Surjective π) (hA : 1 ≤ minPIDegree A) :
    1 ≤ minPIDegree B ∧ minPIDegree B ≤ minPIDegree A ∧ piDegree B ≤ piDegree A := by
  obtain ⟨hd, k, f, hf, hdeg, hsat⟩ := minPIDegree_mem_of_one_le hA
  obtain ⟨h1, hle⟩ := minPIDegree_le_of_satisfiesPoly hd hf hdeg
    (satisfiesPoly_int_of_surjective π hπ hsat)
  exact ⟨h1, hle, Nat.div_le_div_right hle⟩

private lemma satisfiesPoly_int_mulOpposite_iff {A : Type*} [Ring A] {X : Type*}
    {f : FreeAlgebra ℤ X} :
    SatisfiesPoly ℤ Aᵐᵒᵖ f ↔ SatisfiesPoly ℤ A (FreeAlgebra.reverseOpEquiv ℤ X f).unop := by
  let instA : Algebra ℤ A := Ring.toIntAlgebra A
  have halg : (inferInstance : Algebra ℤ Aᵐᵒᵖ) = @MulOpposite.instAlgebra ℤ A _ _ instA :=
    Subsingleton.elim _ _
  rw [show SatisfiesPoly ℤ Aᵐᵒᵖ f = @SatisfiesPoly ℤ X Aᵐᵒᵖ _ MulOpposite.instSemiring
      (@MulOpposite.instAlgebra ℤ A _ _ instA) f from
    congrArg (fun inst ↦ @SatisfiesPoly ℤ X Aᵐᵒᵖ _ MulOpposite.instSemiring inst f) halg]
  exact @satisfiesPoly_mulOpposite_iff ℤ X A _ _ instA f

/-- Opposite-ring invariance of `Algebra.minPIDegree`. -/
@[simp]
theorem minPIDegree_mulOpposite (A : Type*) [Ring A] :
    minPIDegree Aᵐᵒᵖ = minPIDegree A := by
  have hset : monicPIDegreeSet Aᵐᵒᵖ = monicPIDegreeSet A := by
    ext d; simp only [mem_monicPIDegreeSet_iff]
    refine and_congr_right fun _ ↦ exists_congr fun k ↦ ⟨?_, ?_⟩
    · rintro ⟨f, hf_m, hf_d, hsat⟩
      exact ⟨(FreeAlgebra.reverseOpEquiv ℤ (Fin k) f).unop,
        FreeAlgebra.isMonic_unop_reverseOpEquiv_iff.mpr hf_m,
        by rw [FreeAlgebra.totalDegree_unop_reverseOpEquiv, hf_d],
        satisfiesPoly_int_mulOpposite_iff.mp hsat⟩
    · rintro ⟨f, hf_m, hf_d, hsat⟩
      refine ⟨(FreeAlgebra.reverseOpEquiv ℤ (Fin k) f).unop,
        FreeAlgebra.isMonic_unop_reverseOpEquiv_iff.mpr hf_m,
        by rw [FreeAlgebra.totalDegree_unop_reverseOpEquiv, hf_d], ?_⟩
      refine satisfiesPoly_int_mulOpposite_iff.mpr ?_
      rwa [FreeAlgebra.unop_reverseOpEquiv_unop_reverseOpEquiv]
  rw [minPIDegree_def, minPIDegree_def, hset]

/-- Opposite-ring invariance of `Algebra.piDegree`. -/
@[simp]
theorem piDegree_mulOpposite (A : Type*) [Ring A] :
    piDegree Aᵐᵒᵖ = piDegree A := by
  rw [piDegree_def, piDegree_def, minPIDegree_mulOpposite]

end MinPIDegreeAndPIDegree

section CentralModuleCriterion

/-- **Finite central module criterion**: if `A` is spanned over a central subring
`C ≤ Subring.center A` by `s : Finset A`, then `A` satisfies `S_{|s| + 1} = 0`. -/
theorem satisfiesPoly_standardPoly_of_span_subring_le_center {A : Type*} [Ring A]
    {C : Subring A} (hC : C ≤ Subring.center A) {s : Finset A}
    (hs : ∀ a : A, a ∈ Submodule.span C (s : Set A)) :
    SatisfiesPoly ℤ A (FreeAlgebra.standardPoly ℤ (s.card + 1)) := by
  let _ : Algebra (Subring.center A) A :=
    ((Subring.center A).subtype).toAlgebra' fun z a ↦ (Subring.mem_center_iff.mp z.property a).symm
  have hspan : ∀ a : A, a ∈ Submodule.span (Subring.center A) (s : Set A) := fun a ↦
    Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx) (zero_mem _)
      (fun _ _ _ _ ↦ add_mem)
      (fun c _ _ hx ↦ Submodule.smul_mem _ (⟨c.val, hC c.property⟩ : Subring.center A) hx) (hs a)
  intro v; rw [FreeAlgebra.lift_standardPoly]
  exact standardIdentity_eq_zero_of_mem_span_finset_card_lt (R := Subring.center A)
    (Nat.lt_succ_self s.card) fun i ↦ hspan (v i)

/-- Any `R`-algebra finitely generated as a module over `C ≤ Subring.center A` is `PI`. -/
theorem isPI_of_finite_subring_le_center (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (C : Subring A) (hC : C ≤ Subring.center A) [Module.Finite C A] :
    IsPI R A := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := A)
  have hsatZ :=
    satisfiesPoly_standardPoly_of_span_subring_le_center hC fun a ↦ by rw [hs]; trivial
  exact IsPI.of_satisfiesPoly_fin
    (PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly R (s.card + 1))
    fun v ↦ by
      rw [FreeAlgebra.lift_standardPoly]
      simpa [FreeAlgebra.lift_standardPoly] using hsatZ v

/-- Any `R`-algebra finite as a module over its center is `PI`. -/
theorem isPI_of_finite_center (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite (Subring.center A) A] : IsPI R A :=
  isPI_of_finite_subring_le_center R (Subring.center A) le_rfl

end CentralModuleCriterion

end Algebra

namespace RingEquiv

/-- `Algebra.minPIDegree` is invariant under ring isomorphism. -/
theorem minPIDegree_eq {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    Algebra.minPIDegree A = Algebra.minPIDegree B := by
  have hset : Algebra.monicPIDegreeSet A = Algebra.monicPIDegreeSet B := by
    ext d; simp only [Algebra.mem_monicPIDegreeSet_iff]
    exact and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨Algebra.satisfiesPoly_int_of_surjective e.toRingHom e.surjective,
         Algebra.satisfiesPoly_int_of_injective e.toRingHom e.injective⟩
  rw [Algebra.minPIDegree_def, Algebra.minPIDegree_def, hset]

/-- `Algebra.piDegree` is invariant under ring isomorphism. -/
theorem piDegree_eq {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    Algebra.piDegree A = Algebra.piDegree B := by
  rw [Algebra.piDegree_def, Algebra.piDegree_def, e.minPIDegree_eq]

end RingEquiv

namespace Matrix

/-- Over any nontrivial commutative ring `R` and `n ≥ 1`, `Matrix (Fin n) (Fin n) R` has
`minPIDegree = 2 * n`. -/
theorem minPIDegree_eq_two_mul (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    Algebra.minPIDegree (Matrix (Fin n) (Fin n) R) = 2 * n := by
  have hsatZ : Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) R)
      (FreeAlgebra.standardPoly ℤ (2 * n)) := fun v ↦ by
    rw [FreeAlgebra.lift_standardPoly]; exact PaperLib.Matrix.standardIdentity_two_mul R n v
  have hmem : 2 * n ∈ Algebra.monicPIDegreeSet (Matrix (Fin n) (Fin n) R) :=
    ⟨by omega, 2 * n, FreeAlgebra.standardPoly ℤ (2 * n), FreeAlgebra.isMonic_standardPoly ℤ _,
      FreeAlgebra.totalDegree_standardPoly ℤ _, hsatZ⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2 * n, hmem⟩ fun d hd ↦ ?_)
  obtain ⟨hd1, k, f, ⟨w₀, hw₀_len, hw₀_one⟩, hdeg, hsat⟩ := hd
  subst hdeg; by_contra hlt; push Not at hlt
  obtain ⟨⟨c, hc1, hsat_ml⟩, _, _⟩ := Algebra.exists_multilinear_satisfiesPoly_of_satisfiesPoly
    le_rfl le_rfl hw₀_len (hw₀_one ▸ isUnit_one) hsat
  have h0 := multilinear_eq_zero_imp_coeff_eq_zero hd1 hlt (c := fun σ ↦ ((c σ : ℤ) : R))
    (fun v ↦ by
      simpa [FreeAlgebra.lift_multilinearPoly, Int.cast_smul_eq_zsmul] using hsat_ml v) 1
  rw [hc1, Int.cast_one] at h0; exact one_ne_zero h0

/-- Over any nontrivial commutative ring `R` and `n ≥ 1`,
`Algebra.piDegree (Matrix (Fin n) (Fin n) R) = n`. -/
theorem piDegree_eq (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    Algebra.piDegree (Matrix (Fin n) (Fin n) R) = n := by
  rw [Algebra.piDegree_def, minPIDegree_eq_two_mul R hn, Nat.mul_div_right _ (by omega)]

/-- Concrete values of `minPIDegree` and `piDegree` on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem minPIDegree_and_piDegree_fin_two_int :
    Algebra.minPIDegree (Matrix (Fin 2) (Fin 2) ℤ) = 4 ∧
      Algebra.piDegree (Matrix (Fin 2) (Fin 2) ℤ) = 2 :=
  ⟨minPIDegree_eq_two_mul ℤ (by omega), piDegree_eq ℤ (by omega)⟩

end Matrix
