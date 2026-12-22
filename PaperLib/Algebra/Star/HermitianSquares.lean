module

public import PaperLib.Algebra.Star.SelfAdjointFree
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Sums of Hermitian Squares, Helton's Gram-Matrix Lemma, and State Optimality Conditions

Algebraic sums of Hermitian squares (SOHS) in unital $*$-semirings and complex $*$-algebras,
word degree and non-cancellation of highest-degree Hermitian squares on
`StarAlgebra.SelfAdjointFreeAlgebra`, Helton's Gram-matrix LMI and truncated moment matrices, and
first- and second-order optimality conditions for energy-minimizing states on unital complex
$*$-algebras.

## References

* Jie Wang, David Jansen, Irénée Frerot, Marc-Olivier Renou, Victor Magron, et al., *Scalable
  Ground-State Certification of Quantum Spin Systems via Structured Noncommutative Polynomial
  Optimization*, arXiv:2604.01555 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace StarAlgebra

/-! ### Algebraic Sums of Hermitian Squares -/

section IsSumOfHermitianSquares

variable {A : Type*} [Semiring A] [StarRing A]

/-- An element `a : A` is a *sum of Hermitian squares* if `a = ∑ i : Fin t, star (g i) * g i`. -/
def IsSumOfHermitianSquares (a : A) : Prop :=
  ∃ (t : ℕ) (g : Fin t → A), a = ∑ i, star (g i) * g i

/-- Definitional unfolding of `StarAlgebra.IsSumOfHermitianSquares`. -/
theorem isSumOfHermitianSquares_def (a : A) :
    IsSumOfHermitianSquares a = (∃ (t : ℕ) (g : Fin t → A), a = ∑ i, star (g i) * g i) := (rfl)

/-- Characterization of `StarAlgebra.IsSumOfHermitianSquares`. -/
theorem isSumOfHermitianSquares_iff (a : A) :
    IsSumOfHermitianSquares a ↔ ∃ (t : ℕ) (g : Fin t → A), a = ∑ i, star (g i) * g i := Iff.rfl

/-- Zero is a sum of Hermitian squares. -/
theorem isSumOfHermitianSquares_zero : IsSumOfHermitianSquares (0 : A) := ⟨0, Fin.elim0, by simp⟩

/-- Every single Hermitian square `star g * g` is a sum of Hermitian squares. -/
theorem isSumOfHermitianSquares_star_mul_self (g : A) : IsSumOfHermitianSquares (star g * g) :=
  ⟨1, fun _ ↦ g, by simp⟩

/-- The unit `1` is a sum of Hermitian squares. -/
theorem isSumOfHermitianSquares_one : IsSumOfHermitianSquares (1 : A) := by
  simpa using isSumOfHermitianSquares_star_mul_self (1 : A)

/-- The sum of two sums of Hermitian squares is a sum of Hermitian squares. -/
theorem IsSumOfHermitianSquares.add {a b : A} (ha : IsSumOfHermitianSquares a)
    (hb : IsSumOfHermitianSquares b) : IsSumOfHermitianSquares (a + b) := by
  rcases ha with ⟨t₁, g₁, rfl⟩; rcases hb with ⟨t₂, g₂, rfl⟩
  exact ⟨t₁ + t₂, Fin.append g₁ g₂, by simp [Fin.sum_univ_add]⟩

/-- Any finite sum of sums of Hermitian squares is a sum of Hermitian squares. -/
theorem IsSumOfHermitianSquares.sum {ι : Type*} (s : Finset ι) {f : ι → A}
    (hf : ∀ i ∈ s, IsSumOfHermitianSquares (f i)) : IsSumOfHermitianSquares (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsSumOfHermitianSquares (fun _ _ ha hb ↦ ha.add hb)
    isSumOfHermitianSquares_zero hf

/-- Every sum of Hermitian squares is self-adjoint. -/
theorem IsSumOfHermitianSquares.isSelfAdjoint {a : A} (ha : IsSumOfHermitianSquares a) :
    IsSelfAdjoint a := by
  rcases ha with ⟨t, g, rfl⟩; rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]

/-- Conjugating a sum of Hermitian squares by `x` preserves sums of Hermitian squares. -/
theorem IsSumOfHermitianSquares.conjugate {a : A} (ha : IsSumOfHermitianSquares a) (x : A) :
    IsSumOfHermitianSquares (star x * a * x) := by
  rcases ha with ⟨t, g, rfl⟩
  exact ⟨t, fun i ↦ g i * x, by simp only [Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc]⟩

/-- Any $*$-semiring homomorphism maps sums of Hermitian squares to sums of Hermitian squares. -/
theorem IsSumOfHermitianSquares.map {B : Type*} [Semiring B] [StarRing B] {F : Type*}
    [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B] (f : F) {a : A}
    (ha : IsSumOfHermitianSquares a) : IsSumOfHermitianSquares (f a) := by
  rcases ha with ⟨t, g, rfl⟩; exact ⟨t, fun i ↦ f (g i), by simp [map_sum, map_mul, map_star]⟩

/-- Scaling a sum of Hermitian squares by a nonnegative real scalar preserves SOHS. -/
theorem IsSumOfHermitianSquares.smul_real {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] {c : ℝ} (hc : 0 ≤ c) {a : B} (ha : IsSumOfHermitianSquares a) :
    IsSumOfHermitianSquares ((c : ℂ) • a) := by
  rcases ha with ⟨t, g, rfl⟩; refine ⟨t, fun i ↦ ((Real.sqrt c : ℝ) : ℂ) • g i, ?_⟩
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
    show (Real.sqrt c : ℂ) * Real.sqrt c = c by norm_cast; exact Real.mul_self_sqrt hc]

/-- Every state on a unital complex $*$-algebra is nonnegative on every SOHS element. -/
theorem IsState.apply_nonneg_of_isSumOfHermitianSquares {B : Type*} [Ring B] [Algebra ℂ B]
    [StarRing B] {φ : B →ₗ[ℂ] ℂ} (hφ : IsState φ) {a : B} (ha : IsSumOfHermitianSquares a) :
    0 ≤ φ a := by
  rcases ha with ⟨t, g, rfl⟩; rw [map_sum]; exact Finset.sum_nonneg fun i _ ↦ hφ.square_nonneg _

/-- A complex-linear functional is a state iff `φ 1 = 1` and `0 ≤ φ a` for all SOHS `a`. -/
theorem isState_iff_forall_isSumOfHermitianSquares_nonneg {B : Type*} [Ring B] [Algebra ℂ B]
    [StarRing B] (φ : B →ₗ[ℂ] ℂ) :
    IsState φ ↔ φ 1 = 1 ∧ ∀ a : B, IsSumOfHermitianSquares a → 0 ≤ φ a :=
  ⟨fun hφ ↦ ⟨hφ.map_one, fun _ ha ↦ hφ.apply_nonneg_of_isSumOfHermitianSquares ha⟩,
    fun ⟨h1, hpos⟩ ↦ (isState_iff φ).mpr ⟨h1, fun a ↦
      hpos _ (isSumOfHermitianSquares_star_mul_self a)⟩⟩

end IsSumOfHermitianSquares

/-! ### Word Degree, Bounded Words, and Helton's Gram-Matrix LMI -/

namespace SelfAdjointFreeAlgebra

section WordDeg

variable {R ι : Type*} [CommSemiring R]

/-- The *word degree* of `p : SelfAdjointFreeAlgebra R ι`: maximum word length in its support. -/
def wordDeg (p : SelfAdjointFreeAlgebra R ι) : ℕ :=
  (toMonoidAlgebra R ι p).coeff.support.sup fun m ↦ (FreeMonoid.toList m).length

/-- Definitional unfolding of `SelfAdjointFreeAlgebra.wordDeg`. -/
theorem wordDeg_def (p : SelfAdjointFreeAlgebra R ι) :
    wordDeg p = (toMonoidAlgebra R ι p).coeff.support.sup fun m ↦ (FreeMonoid.toList m).length :=
  (rfl)

/-- `wordDeg p ≤ d` iff every word with nonzero coefficient in `p` has length at most `d`. -/
theorem wordDeg_le_iff {p : SelfAdjointFreeAlgebra R ι} {d : ℕ} :
    wordDeg p ≤ d ↔ ∀ w : List ι, coeff w p ≠ 0 → w.length ≤ d := by
  rw [wordDeg_def, Finset.sup_le_iff]
  exact ⟨fun h w hw ↦ by
      have hm : FreeMonoid.ofList w ∈ (toMonoidAlgebra R ι p).coeff.support := by
        rwa [Finsupp.mem_support_iff, ← coeff_def]
      simpa [FreeMonoid.toList_ofList] using h _ hm,
    fun h m hm ↦ h _ (by simpa [coeff_def] using Finsupp.mem_support_iff.mp hm)⟩

/-- Every nonzero element `p` admits a word in its support whose length equals `wordDeg p`. -/
theorem exists_coeff_ne_zero_and_length_eq_wordDeg {p : SelfAdjointFreeAlgebra R ι} (hp : p ≠ 0) :
    ∃ w : List ι, coeff w p ≠ 0 ∧ w.length = wordDeg p := by
  have hsupp : (toMonoidAlgebra R ι p).coeff.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro he
    apply hp ((toMonoidAlgebra R ι).injective (MonoidAlgebra.coeff_injective ?_))
    rw [map_zero, MonoidAlgebra.coeff_zero, ← Finsupp.support_eq_empty]; exact he
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup (toMonoidAlgebra R ι p).coeff.support hsupp
    fun m ↦ (FreeMonoid.toList m).length
  exact ⟨FreeMonoid.toList m, by simpa [coeff_def] using Finsupp.mem_support_iff.mp hm, hsup.symm⟩

/-- The zero polynomial has word degree `0`. -/
@[simp] theorem wordDeg_zero : wordDeg (0 : SelfAdjointFreeAlgebra R ι) = 0 := by simp [wordDeg_def]

/-- Word degree is subadditive with respect to addition. -/
theorem wordDeg_add_le (p q : SelfAdjointFreeAlgebra R ι) :
    wordDeg (p + q) ≤ max (wordDeg p) (wordDeg q) := by
  refine wordDeg_le_iff.mpr fun w hw ↦ ?_; rw [map_add] at hw
  by_cases hp : coeff w p = 0
  · rw [hp, zero_add] at hw; exact (wordDeg_le_iff.mp le_rfl w hw).trans (le_max_right _ _)
  · exact (wordDeg_le_iff.mp le_rfl w hp).trans (le_max_left _ _)

/-- Word degree of a finite sum is bounded by the supremum of the summand word degrees. -/
theorem wordDeg_sum_le {κ : Type*} (s : Finset κ) (f : κ → SelfAdjointFreeAlgebra R ι) :
    wordDeg (∑ k ∈ s, f k) ≤ s.sup fun k ↦ wordDeg (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sup_insert]
    exact (wordDeg_add_le _ _).trans (max_le_max_left _ ih)

/-- Scalar multiplication does not increase word degree. -/
theorem wordDeg_smul_le (r : R) (p : SelfAdjointFreeAlgebra R ι) : wordDeg (r • p) ≤ wordDeg p :=
  wordDeg_le_iff.mpr fun w hw ↦
    wordDeg_le_iff.mp le_rfl w (right_ne_zero_of_mul (by simpa using hw))

/-- Every word monomial `monomial w` has word degree at most `w.length`. -/
theorem wordDeg_monomial_le (w : List ι) : wordDeg (monomial (R := R) w) ≤ w.length := by
  classical
  refine wordDeg_le_iff.mpr fun u hu ↦ ?_
  rw [coeff_monomial] at hu; by_cases h : u = w; · subst h; rfl
  · simp [h] at hu

/-- Over a nontrivial scalar semiring, `monomial w` has word degree `w.length`. -/
@[simp] theorem wordDeg_monomial [Nontrivial R] (w : List ι) :
    wordDeg (monomial (R := R) w) = w.length :=
  le_antisymm (wordDeg_monomial_le w) (wordDeg_le_iff.mp le_rfl w (by simp))

/-- The unit `1` has word degree `0`. -/
@[simp] theorem wordDeg_one : wordDeg (1 : SelfAdjointFreeAlgebra R ι) = 0 := by
  rw [← monomial_nil]; exact Nat.le_zero.mp (wordDeg_monomial_le [])

/-- Embedded scalars have word degree at most `0`. -/
theorem wordDeg_algebraMap_le (r : R) :
    wordDeg (algebraMap R (SelfAdjointFreeAlgebra R ι) r) ≤ 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact (wordDeg_smul_le r 1).trans (by simp)

/-- Embedded scalars have word degree `0`. -/
@[simp] theorem wordDeg_algebraMap (r : R) :
    wordDeg (algebraMap R (SelfAdjointFreeAlgebra R ι) r) = 0 :=
  Nat.le_zero.mp (wordDeg_algebraMap_le r)

/-- Every generator `X i` has word degree at most `1`. -/
theorem wordDeg_X_le (i : ι) : wordDeg (X (R := R) i) ≤ 1 := by
  rw [← monomial_singleton]; exact wordDeg_monomial_le [i]

/-- Over a nontrivial scalar semiring, every generator `X i` has word degree `1`. -/
@[simp] theorem wordDeg_X [Nontrivial R] (i : ι) : wordDeg (X (R := R) i) = 1 := by
  rw [← monomial_singleton, wordDeg_monomial]; rfl

/-- Word degree is subadditive under multiplication. -/
theorem wordDeg_mul_le (p q : SelfAdjointFreeAlgebra R ι) :
    wordDeg (p * q) ≤ wordDeg p + wordDeg q := by
  classical
  refine wordDeg_le_iff.mpr fun w hw ↦ ?_; rw [coeff_def, map_mul, MonoidAlgebra.coeff_mul] at hw
  have hne : ∃ m₁ ∈ (toMonoidAlgebra R ι p).coeff.support,
      ∃ m₂ ∈ (toMonoidAlgebra R ι q).coeff.support, m₁ * m₂ = FreeMonoid.ofList w := by
    by_contra hnone; push Not at hnone
    exact hw (Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (hnone m₁ hm₁ m₂ hm₂))
  rcases hne with ⟨m₁, hm₁, m₂, hm₂, heq⟩
  rw [show w = FreeMonoid.toList m₁ ++ FreeMonoid.toList m₂ by
    rw [← FreeMonoid.toList_ofList w, ← heq, FreeMonoid.toList_mul], List.length_append]
  exact Nat.add_le_add
    (wordDeg_le_iff.mp le_rfl _ (by simpa [coeff_def] using Finsupp.mem_support_iff.mp hm₁))
    (wordDeg_le_iff.mp le_rfl _ (by simpa [coeff_def] using Finsupp.mem_support_iff.mp hm₂))

/-- The involution `star` preserves word degree. -/
@[simp] theorem wordDeg_star [StarRing R] (p : SelfAdjointFreeAlgebra R ι) :
    wordDeg (star p) = wordDeg p := by
  refine le_antisymm ?_ ?_ <;> refine wordDeg_le_iff.mpr fun w hw ↦ ?_
  · rw [coeff_star, star_ne_zero] at hw
    simpa [List.length_reverse] using wordDeg_le_iff.mp le_rfl w.reverse hw
  · simpa [List.length_reverse] using wordDeg_le_iff.mp le_rfl w.reverse (by simpa using hw)

end WordDeg

section WordDegRing

/-- Negation preserves word degree. -/
@[simp] theorem wordDeg_neg {R ι : Type*} [CommRing R] (p : SelfAdjointFreeAlgebra R ι) :
    wordDeg (-p) = wordDeg p :=
  le_antisymm (wordDeg_le_iff.mpr fun w hw ↦ wordDeg_le_iff.mp le_rfl w (by simpa using hw))
    (wordDeg_le_iff.mpr fun w hw ↦ wordDeg_le_iff.mp le_rfl w (by simpa using hw))

/-- Word degree of a difference is bounded by the maximum of the two word degrees. -/
theorem wordDeg_sub_le {R ι : Type*} [CommRing R] (p q : SelfAdjointFreeAlgebra R ι) :
    wordDeg (p - q) ≤ max (wordDeg p) (wordDeg q) := by
  rw [sub_eq_add_neg]; simpa [wordDeg_neg] using wordDeg_add_le p (-q)

end WordDegRing

section NonCancellation

variable {ι : Type*}

private lemma coeff_append_reverse_self_sum_star_mul_self {t : ℕ}
    (g : Fin t → SelfAdjointFreeAlgebra ℂ ι) (w : List ι)
    (hmax : ∀ k : Fin t, (g k).wordDeg ≤ w.length) :
    coeff (w.reverse ++ w) (∑ k, star (g k) * g k) =
      ∑ k : Fin t, star (coeff w (g k)) * coeff w (g k) := by
  classical
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_def, map_mul, MonoidAlgebra.coeff_mul]
  have hsingle {m₁ m₂} (hm₁ : m₁ ∈ (toMonoidAlgebra ℂ ι (star (g k))).coeff.support)
      (hm₂ : m₂ ∈ (toMonoidAlgebra ℂ ι (g k)).coeff.support)
      (heq : m₁ * m₂ = FreeMonoid.ofList (w.reverse ++ w)) :
      m₁ = FreeMonoid.ofList w.reverse ∧ m₂ = FreeMonoid.ofList w := by
    have hl1 := wordDeg_le_iff.mp (wordDeg_star (g k) ▸ hmax k) _
      (by simpa [coeff_def] using Finsupp.mem_support_iff.mp hm₁)
    have hl2 := wordDeg_le_iff.mp (hmax k) _
      (by simpa [coeff_def] using Finsupp.mem_support_iff.mp hm₂)
    have happ : FreeMonoid.toList m₁ ++ FreeMonoid.toList m₂ = w.reverse ++ w := by
      rw [← FreeMonoid.toList_mul, heq, FreeMonoid.toList_ofList]
    have hlen := congrArg List.length happ
    simp only [List.length_append, List.length_reverse] at hlen
    have hinj := List.append_inj happ (by rw [List.length_reverse]; omega)
    exact ⟨by rw [← FreeMonoid.ofList_toList m₁, hinj.1],
      by rw [← FreeMonoid.ofList_toList m₂, hinj.2]⟩
  by_cases hw : coeff w (g k) = 0
  · rw [hw, star_zero, zero_mul]
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
      ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
    obtain ⟨_, rfl⟩ := hsingle hm₁ hm₂ heq
    exact Finsupp.mem_support_iff.mp hm₂ (by simpa [coeff_def] using hw)
  · have hw1 : FreeMonoid.ofList w.reverse ∈ (toMonoidAlgebra ℂ ι (star (g k))).coeff.support := by
      rwa [Finsupp.mem_support_iff, ← coeff_def, coeff_star, List.reverse_reverse, star_ne_zero]
    rw [Finsupp.sum_eq_single (FreeMonoid.ofList w.reverse)
      (fun m₁ hm₁ hne ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (hsingle (Finsupp.mem_support_iff.mpr hm₁) hm₂ heq).1 hne) (fun _ ↦ by simp),
      Finsupp.sum_eq_single (FreeMonoid.ofList w)
      (fun m₂ hm₂ hne ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (hsingle hw1 (Finsupp.mem_support_iff.mpr hm₂) heq).2 hne) (fun _ ↦ by simp),
      ite_eq_left_iff.mpr fun h ↦ absurd (FreeMonoid.ofList_append w.reverse w).symm h,
      ← coeff_def, ← coeff_def, coeff_star, List.reverse_reverse]

private lemma exists_max_word_coeff_pos {t : ℕ} (g : Fin t → SelfAdjointFreeAlgebra ℂ ι)
    (hg : ∃ k, g k ≠ 0) :
    ∃ w : List ι, w.length = Finset.univ.sup (fun k ↦ (g k).wordDeg) ∧
      0 < (coeff (w.reverse ++ w) (∑ k, star (g k) * g k)).re := by
  classical
  let s : Finset (Fin t) := Finset.univ.filter fun k ↦ g k ≠ 0
  have hs : s.Nonempty := let ⟨k, hk⟩ := hg; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hsup : s.sup (fun k ↦ (g k).wordDeg) = Finset.univ.sup (fun k ↦ (g k).wordDeg) :=
    le_antisymm (Finset.sup_mono (Finset.filter_subset _ _)) (Finset.sup_le fun k _ ↦ by
      by_cases hk : g k = 0; · simp [hk]
      · exact Finset.le_sup (f := fun j ↦ (g j).wordDeg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  obtain ⟨k₀, hk₀, hdeg⟩ := Finset.exists_mem_eq_sup s hs fun k ↦ (g k).wordDeg
  obtain ⟨w, hcw, hlen⟩ := exists_coeff_ne_zero_and_length_eq_wordDeg (Finset.mem_filter.mp hk₀).2
  have hlen_eq : w.length = Finset.univ.sup fun k ↦ (g k).wordDeg :=
    hlen.trans (hdeg.symm.trans hsup)
  have hre_eq (z : ℂ) : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  refine ⟨w, hlen_eq, ?_⟩
  rw [coeff_append_reverse_self_sum_star_mul_self g w fun k ↦
    hlen_eq ▸ Finset.le_sup (f := fun j ↦ (g j).wordDeg) (Finset.mem_univ k), Complex.re_sum]
  exact Finset.sum_pos' (fun k _ ↦ by rw [hre_eq]; positivity) ⟨k₀, Finset.mem_univ k₀, by
    rw [hre_eq]; simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hcw⟩

/-- Over `ℂ`, highest-degree terms in a sum of Hermitian squares cannot cancel: if some `g k ≠ 0`,
`wordDeg (∑ k, star (g k) * g k) = 2 * Finset.univ.sup fun k ↦ (g k).wordDeg`. -/
theorem wordDeg_sum_star_mul_self_eq {t : ℕ} (g : Fin t → SelfAdjointFreeAlgebra ℂ ι)
    (hg : ∃ k, g k ≠ 0) :
    (∑ k, star (g k) * g k).wordDeg = 2 * Finset.univ.sup fun k ↦ (g k).wordDeg := by
  refine le_antisymm ((wordDeg_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)) ?_
  · refine (wordDeg_mul_le _ _).trans ?_; rw [wordDeg_star, two_mul]
    exact Nat.add_le_add (Finset.le_sup (f := fun j ↦ (g j).wordDeg) (Finset.mem_univ k))
      (Finset.le_sup (f := fun j ↦ (g j).wordDeg) (Finset.mem_univ k))
  · obtain ⟨w, hlen, hpos⟩ := exists_max_word_coeff_pos g hg
    have hne : coeff (w.reverse ++ w) (∑ k, star (g k) * g k) ≠ 0 :=
      fun h ↦ by rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    simpa [List.length_append, List.length_reverse, two_mul, hlen] using
      wordDeg_le_iff.mp le_rfl (w.reverse ++ w) hne

/-- `SelfAdjointFreeAlgebra ℂ ι` is very proper: a finite sum of Hermitian squares vanishes iff
every summand vanishes. -/
theorem sum_star_mul_self_eq_zero_iff {t : ℕ} (g : Fin t → SelfAdjointFreeAlgebra ℂ ι) :
    (∑ k, star (g k) * g k) = 0 ↔ ∀ k, g k = 0 := by
  refine ⟨fun hsum ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hnot; push Not at hnot
  obtain ⟨_, _, hpos⟩ := exists_max_word_coeff_pos g hnot
  rw [hsum, map_zero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- The word degree of `star g * g` over `ℂ` equals `2 * g.wordDeg`. -/
theorem wordDeg_star_mul_self (g : SelfAdjointFreeAlgebra ℂ ι) :
    (star g * g).wordDeg = 2 * g.wordDeg := by
  by_cases hg : g = 0; · simp [hg]
  · simpa using wordDeg_sum_star_mul_self_eq (fun _ : Fin 1 ↦ g) ⟨0, hg⟩

/-- **Helton's degree bound:** if `(∑ k, star (g k) * g k).wordDeg ≤ 2 * d` over `ℂ`, then every
summand `g k` has word degree at most `d`. -/
theorem wordDeg_le_of_sum_star_mul_self_wordDeg_le {t d : ℕ}
    (g : Fin t → SelfAdjointFreeAlgebra ℂ ι)
    (hdeg : (∑ k, star (g k) * g k).wordDeg ≤ 2 * d) (k : Fin t) : (g k).wordDeg ≤ d := by
  by_cases hg : ∃ j, g j ≠ 0
  · rw [wordDeg_sum_star_mul_self_eq g hg] at hdeg
    have hk := (Nat.mul_le_mul_left 2
      (Finset.le_sup (f := fun j ↦ (g j).wordDeg) (Finset.mem_univ k))).trans hdeg
    omega
  · push Not at hg; simp [hg k]

/-- Every sum of Hermitian squares in `SelfAdjointFreeAlgebra ℂ ι` has even word degree. -/
theorem even_wordDeg_of_isSumOfHermitianSquares {f : SelfAdjointFreeAlgebra ℂ ι}
    (hf : StarAlgebra.IsSumOfHermitianSquares f) : Even f.wordDeg := by
  rcases hf with ⟨t, g, rfl⟩
  by_cases hg : ∃ k, g k ≠ 0
  · rw [wordDeg_sum_star_mul_self_eq g hg]; exact even_two_mul _
  · push Not at hg; simp [hg]

end NonCancellation

section BoundedWords

/-- Words in `List ι` of length at most `d`. -/
abbrev BoundedWord (ι : Type*) (d : ℕ) : Type _ := { w : List ι // w.length ≤ d }

/-- `BoundedWord ι d` is always inhabited by the empty word `[]`. -/
instance instNonemptyBoundedWord {ι : Type*} {d : ℕ} : Nonempty (BoundedWord ι d) :=
  ⟨⟨[], Nat.zero_le d⟩⟩

private lemma sigma_fin_ext {ι : Type*} {d : ℕ} {n m : Fin (d + 1)} (h : n = m)
    {g : Fin n.val → ι} {f : Fin m.val → ι} (hgf : ∀ i : Fin n.val, g i = f ⟨i.val, h ▸ i.isLt⟩) :
    (⟨n, g⟩ : Σ k : Fin (d + 1), Fin k.val → ι) = ⟨m, f⟩ := by
        cases h; congr 1; funext i; exact hgf i

/-- Canonical bijection `BoundedWord ι d ≃ Σ k : Fin (d + 1), Fin k.1 → ι`. -/
def boundedWordEquivSigma (ι : Type*) (d : ℕ) :
    BoundedWord ι d ≃ Σ k : Fin (d + 1), Fin k.val → ι where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, fun i ↦ w.val[i]⟩
  invFun s := ⟨List.ofFn s.2, by simpa using Nat.le_of_lt_succ s.1.isLt⟩
  left_inv _ := Subtype.ext List.ofFn_getElem
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, f⟩; exact sigma_fin_ext (Fin.ext (by simp)) fun i ↦ by simp

/-- Evaluation of `boundedWordEquivSigma`. -/
@[simp, grind =] theorem boundedWordEquivSigma_apply {ι : Type*} {d : ℕ} (w : BoundedWord ι d) :
    boundedWordEquivSigma ι d w =
        ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, fun i ↦ w.val[i]⟩ := (rfl)

/-- Inverse of `boundedWordEquivSigma` sends `⟨k, f⟩` to `List.ofFn f`. -/
@[simp, grind =] theorem boundedWordEquivSigma_symm_apply_coe {ι : Type*} {d : ℕ}
    (s : Σ k : Fin (d + 1), Fin k.val → ι) :
    ((boundedWordEquivSigma ι d).symm s).val = List.ofFn s.2 := (rfl)

/-- `BoundedWord ι d` is finite whenever `ι` is finite. -/
instance instFintypeBoundedWord {ι : Type*} [Fintype ι] {d : ℕ} : Fintype (BoundedWord ι d) :=
  Fintype.ofEquiv _ (boundedWordEquivSigma ι d).symm

/-- Exact cardinality of `BoundedWord ι d`: `∑ k ∈ Finset.range (d + 1), (Fintype.card ι) ^ k`. -/
theorem card_boundedWord (ι : Type*) [Fintype ι] (d : ℕ) :
    Fintype.card (BoundedWord ι d) = ∑ k ∈ Finset.range (d + 1), Fintype.card ι ^ k := by
  rw [Fintype.card_congr (boundedWordEquivSigma ι d), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card ι ^ k) (d + 1)

/-- Every element `p` with `p.wordDeg ≤ d` expands uniquely over `BoundedWord ι d`. -/
theorem eq_sum_boundedWord_of_wordDeg_le {R ι : Type*} [CommSemiring R] [Fintype ι]
    {d : ℕ} {p : SelfAdjointFreeAlgebra R ι} (hp : p.wordDeg ≤ d) :
    p = ∑ w : BoundedWord ι d, coeff w.val p • monomial w.val := by
  classical
  ext u; rw [map_sum]; simp only [map_smul, smul_eq_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  by_cases hu : u.length ≤ d
  · rw [Finset.sum_eq_single (⟨u, hu⟩ : BoundedWord ι d)
      (fun w _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq.symm) hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]; simp
  · have h0 : coeff u p = 0 := by by_contra hne; exact hu (wordDeg_le_iff.mp hp u hne)
    rw [h0]; exact (Finset.sum_eq_zero fun w _ ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (heq.symm ▸ w.property) hu).symm

end BoundedWords

section HeltonGram

/-- An element `p` is a *degree-`d` bounded SOHS* if `p = ∑ k, star (g k) * g k` with
`(g k).wordDeg ≤ d` for all `k`. -/
def IsBoundedSOHS {R ι : Type*} [CommSemiring R] [StarRing R] (d : ℕ)
    (p : SelfAdjointFreeAlgebra R ι) : Prop :=
  ∃ (t : ℕ) (g : Fin t → SelfAdjointFreeAlgebra R ι),
    (∀ k, (g k).wordDeg ≤ d) ∧ p = ∑ k, star (g k) * g k

/-- Definitional unfolding of `SelfAdjointFreeAlgebra.IsBoundedSOHS`. -/
theorem isBoundedSOHS_def {R ι : Type*} [CommSemiring R] [StarRing R] (d : ℕ)
    (p : SelfAdjointFreeAlgebra R ι) :
    IsBoundedSOHS d p =
      (∃ (t : ℕ) (g : Fin t → SelfAdjointFreeAlgebra R ι),
        (∀ k, (g k).wordDeg ≤ d) ∧ p = ∑ k, star (g k) * g k) := (rfl)

/-- Characterization of `SelfAdjointFreeAlgebra.IsBoundedSOHS`. -/
theorem isBoundedSOHS_iff {R ι : Type*} [CommSemiring R] [StarRing R] (d : ℕ)
    (p : SelfAdjointFreeAlgebra R ι) :
    IsBoundedSOHS d p ↔
      ∃ (t : ℕ) (g : Fin t → SelfAdjointFreeAlgebra R ι),
        (∀ k, (g k).wordDeg ≤ d) ∧ p = ∑ k, star (g k) * g k := Iff.rfl

section BoundedSOHSBasic

variable {R ι : Type*} [CommSemiring R] [StarRing R]

/-- Zero is a degree-`d` bounded sum of Hermitian squares for every `d`. -/
theorem isBoundedSOHS_zero (d : ℕ) : IsBoundedSOHS d (0 : SelfAdjointFreeAlgebra R ι) :=
  ⟨0, Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩

/-- Every single square `star g * g` with `g.wordDeg ≤ d` is a degree-`d` bounded SOHS. -/
theorem isBoundedSOHS_star_mul_self {d : ℕ} {g : SelfAdjointFreeAlgebra R ι}
    (hg : g.wordDeg ≤ d) : IsBoundedSOHS d (star g * g) := ⟨1, fun _ ↦ g, fun _ ↦ hg, by simp⟩

/-- The unit `1` is a degree-`d` bounded SOHS for every `d`. -/
theorem isBoundedSOHS_one (d : ℕ) : IsBoundedSOHS d (1 : SelfAdjointFreeAlgebra R ι) := by
  simpa using isBoundedSOHS_star_mul_self (g := (1 : SelfAdjointFreeAlgebra R ι)) (by simp)

/-- Addition preserves degree-`d` bounded sums of Hermitian squares. -/
theorem IsBoundedSOHS.add {d : ℕ} {p q : SelfAdjointFreeAlgebra R ι}
    (hp : IsBoundedSOHS d p) (hq : IsBoundedSOHS d q) : IsBoundedSOHS d (p + q) := by
  rcases hp with ⟨t₁, g₁, hg₁, rfl⟩; rcases hq with ⟨t₂, g₂, hg₂, rfl⟩
  exact ⟨t₁ + t₂, Fin.append g₁ g₂,
    Fin.addCases (fun i ↦ by simpa using hg₁ i) (fun j ↦ by simpa using hg₂ j),
    by simp [Fin.sum_univ_add]⟩

/-- Monotonicity of `IsBoundedSOHS` in the degree bound `d`. -/
theorem IsBoundedSOHS.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : SelfAdjointFreeAlgebra R ι}
    (hp : IsBoundedSOHS d₁ p) : IsBoundedSOHS d₂ p := by
  rcases hp with ⟨t, g, hg, rfl⟩; exact ⟨t, g, fun k ↦ (hg k).trans hd, rfl⟩

/-- Every degree-`d` bounded SOHS has word degree at most `2 * d`. -/
theorem IsBoundedSOHS.wordDeg_le {d : ℕ} {p : SelfAdjointFreeAlgebra R ι}
    (hp : IsBoundedSOHS d p) : p.wordDeg ≤ 2 * d := by
  rcases hp with ⟨t, g, hg, rfl⟩
  refine (wordDeg_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (wordDeg_mul_le _ _).trans ?_; rw [wordDeg_star, two_mul]
  exact Nat.add_le_add (hg k) (hg k)

/-- Every degree-`d` bounded SOHS is an algebraic sum of Hermitian squares. -/
theorem IsBoundedSOHS.isSumOfHermitianSquares {d : ℕ} {p : SelfAdjointFreeAlgebra R ι}
    (hp : IsBoundedSOHS d p) : StarAlgebra.IsSumOfHermitianSquares p := by
  rcases hp with ⟨t, g, _, rfl⟩; exact ⟨t, g, rfl⟩

/-- Every degree-`d` bounded SOHS is self-adjoint. -/
theorem IsBoundedSOHS.isSelfAdjoint {d : ℕ} {p : SelfAdjointFreeAlgebra R ι}
    (hp : IsBoundedSOHS d p) : IsSelfAdjoint p := hp.isSumOfHermitianSquares.isSelfAdjoint

end BoundedSOHSBasic

section GramMatrix

variable {ι : Type*}

/-- The *Gram polynomial* `∑ u v, G u v • (star (monomial u.1) * monomial v.1)`. -/
def gramPoly [Fintype ι] {d : ℕ}
    (G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) : SelfAdjointFreeAlgebra ℂ ι :=
  ∑ u : BoundedWord ι d, ∑ v : BoundedWord ι d, G u v • (star (monomial u.val) * monomial v.val)

/-- Definitional unfolding of `SelfAdjointFreeAlgebra.gramPoly`. -/
theorem gramPoly_def [Fintype ι] {d : ℕ} (G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) :
    gramPoly G =
      ∑ u : BoundedWord ι d, ∑ v : BoundedWord ι d, G u v • (star
          (monomial u.val) * monomial v.val) :=
  (rfl)

/-- The Gram polynomial of the zero matrix is zero. -/
@[simp, grind =] theorem gramPoly_zero [Fintype ι] {d : ℕ} :
    gramPoly (0 : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) = 0 := by simp [gramPoly_def]

/-- `gramPoly` is additive in the Gram matrix. -/
@[simp, grind =] theorem gramPoly_add [Fintype ι] {d : ℕ}
    (G H : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) :
    gramPoly (G + H) = gramPoly G + gramPoly H := by
  simp [gramPoly_def, add_smul, Finset.sum_add_distrib]

/-- `gramPoly` is `ℂ`-homogeneous in the Gram matrix. -/
@[simp, grind =] theorem gramPoly_smul [Fintype ι] {d : ℕ} (c : ℂ)
    (G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) :
    gramPoly (c • G) = c • gramPoly G := by simp [gramPoly_def, Finset.smul_sum, smul_smul]

/-- Expanding `gramPoly (Aᴴ * A)` recovers the sum of Hermitian squares of the rows of `A`. -/
theorem gramPoly_conjTranspose_mul_self [Fintype ι] {m : Type*} [Fintype m] {d : ℕ}
    (A : Matrix m (BoundedWord ι d) ℂ) :
    gramPoly (Aᴴ * A) =
      ∑ k : m, star (∑ u : BoundedWord ι d, A k u • monomial (R := ℂ) u.val) *
          (∑ v : BoundedWord ι d, A k v • monomial (R := ℂ) v.val) := by
  symm
  have hterm (k : m) :
      star (∑ u : BoundedWord ι d, A k u • monomial (R := ℂ) u.val) *
        (∑ v : BoundedWord ι d, A k v • monomial (R := ℂ) v.val) =
        ∑ u : BoundedWord ι d, ∑ v : BoundedWord ι d,
          (star (A k u) * A k v) • (star (monomial (R := ℂ) u.val) * monomial (R := ℂ) v.val) := by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp_rw [hterm]; rw [Finset.sum_comm, gramPoly_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul]

/-- Every Gram polynomial on degree-`d` words has word degree at most `2 * d`. -/
theorem gramPoly_wordDeg_le [Fintype ι] {d : ℕ}
    (G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) : (gramPoly G).wordDeg ≤ 2 * d := by
  rw [gramPoly_def]
  refine (wordDeg_sum_le Finset.univ _).trans (Finset.sup_le fun u _ ↦
    (wordDeg_sum_le Finset.univ _).trans (Finset.sup_le fun v _ ↦
      (wordDeg_smul_le _ _).trans ((wordDeg_mul_le _ _).trans ?_)))
  rw [wordDeg_star, two_mul]
  exact Nat.add_le_add ((wordDeg_monomial_le u.val).trans u.property)
      ((wordDeg_monomial_le v.val).trans v.property)

/-- **Helton's Gram-Matrix Lemma (bounded-degree form):** `IsBoundedSOHS d f` iff `f = gramPoly G`
for some positive semidefinite matrix `G` indexed by `BoundedWord ι d`. -/
theorem isBoundedSOHS_iff_exists_posSemidef [Fintype ι] {d : ℕ}
    {f : SelfAdjointFreeAlgebra ℂ ι} :
    IsBoundedSOHS d f ↔
      ∃ G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ, G.PosSemidef ∧ f = gramPoly G := by
  constructor
  · rintro ⟨t, g, hg, rfl⟩
    let A : Matrix (Fin t) (BoundedWord ι d) ℂ := fun k v ↦ coeff v.val (g k)
    refine ⟨Aᴴ * A, Matrix.posSemidef_conjTranspose_mul_self A, ?_⟩
    rw [gramPoly_conjTranspose_mul_self]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← eq_sum_boundedWord_of_wordDeg_le (hg k)]
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
    let e := Fintype.equivFin (BoundedWord ι d)
    refine ⟨Fintype.card (BoundedWord ι d),
      fun k ↦ ∑ v : BoundedWord ι d, A (e.symm k) v • monomial v.val, fun k ↦
      (wordDeg_sum_le Finset.univ _).trans (Finset.sup_le fun v _ ↦
        (wordDeg_smul_le _ _).trans ((wordDeg_monomial_le v.val).trans v.property)), ?_⟩
    rw [gramPoly_conjTranspose_mul_self]
    exact (Equiv.sum_comp e.symm fun k ↦
      star (∑ u : BoundedWord ι d, A k u • monomial (R := ℂ) u.val) *
        (∑ v : BoundedWord ι d, A k v • monomial (R := ℂ) v.val)).symm

/-- **Helton's Degree-Bound Equivalence:** if `f.wordDeg ≤ 2 * d`, `IsSumOfHermitianSquares f ↔
IsBoundedSOHS d f`. -/
theorem isSumOfHermitianSquares_iff_isBoundedSOHS_of_wordDeg_le {d : ℕ}
    {f : SelfAdjointFreeAlgebra ℂ ι} (hdeg : f.wordDeg ≤ 2 * d) :
    StarAlgebra.IsSumOfHermitianSquares f ↔ IsBoundedSOHS d f :=
  ⟨fun ⟨t, g, h⟩ ↦ ⟨t, g, fun k ↦ wordDeg_le_of_sum_star_mul_self_wordDeg_le g (h ▸ hdeg) k, h⟩,
    IsBoundedSOHS.isSumOfHermitianSquares⟩

/-- **Helton's Gram-Matrix LMI:** if `f.wordDeg ≤ 2 * d`, `f` is SOHS iff `f = gramPoly G` for a
positive semidefinite matrix `G`. -/
theorem isSumOfHermitianSquares_iff_exists_posSemidef_of_wordDeg_le [Fintype ι] {d : ℕ}
    {f : SelfAdjointFreeAlgebra ℂ ι} (hdeg : f.wordDeg ≤ 2 * d) :
    StarAlgebra.IsSumOfHermitianSquares f ↔
      ∃ G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ, G.PosSemidef ∧ f = gramPoly G :=
  (isSumOfHermitianSquares_iff_isBoundedSOHS_of_wordDeg_le hdeg).trans
    isBoundedSOHS_iff_exists_posSemidef

/-- Equality-degree specialization of Helton's Gram-matrix LMI when `f.wordDeg = 2 * d`. -/
theorem isSumOfHermitianSquares_iff_exists_posSemidef_of_wordDeg_eq [Fintype ι] {d : ℕ}
    {f : SelfAdjointFreeAlgebra ℂ ι} (hdeg : f.wordDeg = 2 * d) :
    StarAlgebra.IsSumOfHermitianSquares f ↔
      ∃ G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ, G.PosSemidef ∧ f = gramPoly G :=
  isSumOfHermitianSquares_iff_exists_posSemidef_of_wordDeg_le hdeg.le

/-- The degree-`d` *truncated moment matrix* of `ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ`. -/
def momentMatrix (d : ℕ) (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ) :
    Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ :=
  Matrix.of fun u v ↦ ℓ (star (monomial u.val) * monomial v.val)

/-- Definitional unfolding of `SelfAdjointFreeAlgebra.momentMatrix`. -/
theorem momentMatrix_def (d : ℕ) (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ) :
    momentMatrix d ℓ = Matrix.of fun u v ↦ ℓ (star (monomial u.val) * monomial v.val) := (rfl)

/-- Entrywise evaluation of the truncated moment matrix `momentMatrix d ℓ`. -/
@[simp, grind =] theorem momentMatrix_apply (d : ℕ) (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ)
    (u v : BoundedWord ι d) :
    momentMatrix d ℓ u v = ℓ (star (monomial u.val) * monomial v.val) := (rfl)

/-- Trace-duality pairing: `ℓ (gramPoly G) = (G * (momentMatrix d ℓ)ᵀ).trace`. -/
theorem apply_gramPoly_eq_trace_mul [Fintype ι] {d : ℕ}
    (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ)
    (G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) :
    ℓ (gramPoly G) = (G * (momentMatrix d ℓ)ᵀ).trace := by
  rw [gramPoly_def, map_sum]; simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, momentMatrix_apply]

/-- Transposed trace-duality pairing: `ℓ (gramPoly G) = (Gᵀ * momentMatrix d ℓ).trace`. -/
theorem apply_gramPoly_eq_trace_transpose_mul [Fintype ι] {d : ℕ}
    (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ)
    (G : Matrix (BoundedWord ι d) (BoundedWord ι d) ℂ) :
    ℓ (gramPoly G) = (Gᵀ * momentMatrix d ℓ).trace := by
  rw [apply_gramPoly_eq_trace_mul, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

private lemma apply_star_mul_self_eq_finsupp_sum {d : ℕ}
    (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ) (x : BoundedWord ι d →₀ ℂ) :
    ℓ (star (x.sum fun u cu ↦ cu • monomial u.val) * (x.sum fun v cv ↦ cv • monomial v.val)) =
      x.sum fun u cu ↦ x.sum fun v cv ↦ star cu * momentMatrix d ℓ u v * cv := by
  change ℓ (star (∑ u ∈ x.support, x u • monomial u.val) *
      (∑ v ∈ x.support, x v • monomial v.val)) =
    ∑ u ∈ x.support, ∑ v ∈ x.support, star (x u) * momentMatrix d ℓ u v * x v
  rw [star_sum, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
    momentMatrix_apply]; ring

private lemma exists_finsupp_boundedWord_eq_of_wordDeg_le {d : ℕ}
    {g : SelfAdjointFreeAlgebra ℂ ι} (hg : g.wordDeg ≤ d) :
    ∃ x : BoundedWord ι d →₀ ℂ, g = x.sum fun u cu ↦ cu • monomial (R := ℂ) u.val := by
  classical
  let s : Finset (BoundedWord ι d) :=
    (toMonoidAlgebra ℂ ι g).coeff.support.attach.image fun m ↦ ⟨FreeMonoid.toList m.val,
      wordDeg_le_iff.mp hg _ (by simpa [coeff_def] using Finsupp.mem_support_iff.mp m.property)⟩
  let hmem : ∀ w : BoundedWord ι d, coeff w.val g ≠ 0 → w ∈ s := fun w hw ↦
    Finset.mem_image.mpr ⟨⟨FreeMonoid.ofList w.val, by rwa [Finsupp.mem_support_iff, ← coeff_def]⟩,
      Finset.mem_attach _ _, Subtype.ext (FreeMonoid.toList_ofList w.val)⟩
  let x : BoundedWord ι d →₀ ℂ := Finsupp.onFinset s (fun w ↦ coeff w.val g) hmem
  refine ⟨x, ext_coeff fun v ↦ ?_⟩
  rw [Finsupp.sum, map_sum]; simp only [map_smul, smul_eq_mul]
  by_cases hv : coeff v g = 0
  · rw [hv]; refine (Finset.sum_eq_zero fun u hu ↦ ?_).symm
    have hne : v ≠ u.val := fun h ↦ by rw [Finsupp.mem_support_onFinset] at hu; exact hu (h ▸ hv)
    simp [hne]
  · let u₀ : BoundedWord ι d := ⟨v, wordDeg_le_iff.mp hg v hv⟩
    have hu₀ : u₀ ∈ x.support := (Finsupp.mem_support_onFinset hmem).mpr hv
    rw [Finset.sum_eq_single u₀ (fun u _ hne ↦ by
      simp [show v ≠ u.val from fun heq ↦ hne (Subtype.ext heq.symm)]) (fun h ↦ absurd hu₀ h)]
    simp [u₀, x]

private lemma isHermitian_momentMatrix_of_nonneg {d : ℕ}
    (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ)
    (hℓ : ∀ f : SelfAdjointFreeAlgebra ℂ ι, IsBoundedSOHS d f → 0 ≤ ℓ f) :
    (momentMatrix d ℓ).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply, momentMatrix_apply]
  have him : ∀ p : SelfAdjointFreeAlgebra ℂ ι, p.wordDeg ≤ d → (ℓ (star p * p)).im = 0 :=
    fun p hp ↦ ((Complex.le_def.mp (hℓ _ (isBoundedSOHS_star_mul_self hp))).2).symm
  let p := monomial (R := ℂ) u.val; let q := monomial (R := ℂ) v.val
  have hp : p.wordDeg ≤ d := (wordDeg_monomial_le _).trans u.property
  have hq : q.wordDeg ≤ d := (wordDeg_monomial_le _).trans v.property
  have h1_im := him (p + q) ((wordDeg_add_le _ _).trans (max_le hp hq))
  have h2_im := him (p + Complex.I • q)
    ((wordDeg_add_le _ _).trans (max_le hp ((wordDeg_smul_le _ _).trans hq)))
  have hg1 : ℓ (star (p + q) * (p + q)) =
      ℓ (star p * p) + ℓ (star q * q) + (ℓ (star p * q) + ℓ (star q * p)) := by
    simp only [star_add, add_mul, mul_add, map_add]; ring
  have hg2 : ℓ (star (p + Complex.I • q) * (p + Complex.I • q)) =
      ℓ (star p * p) + ℓ (star q * q) + Complex.I * (ℓ (star p * q) - ℓ (star q * p)) := by
    simp only [star_add, add_mul, mul_add, map_add, star_smul, Complex.star_def, Complex.conj_I,
      mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
  rw [hg1] at h1_im; rw [hg2] at h2_im
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.sub_re, him p hp, him q hq, zero_add, zero_mul, one_mul, add_zero] at h1_im h2_im
  apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] <;> linarith

/-- `momentMatrix d ℓ` is positive semidefinite iff `ℓ` is nonnegative on every degree-`d`
bounded sum of Hermitian squares. -/
theorem posSemidef_momentMatrix_iff {d : ℕ} (ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ) :
    (momentMatrix d ℓ).PosSemidef ↔
      ∀ f : SelfAdjointFreeAlgebra ℂ ι, IsBoundedSOHS d f → 0 ≤ ℓ f := by
  classical
  refine ⟨fun hM f hf ↦ ?_, fun hℓ ↦ ⟨isHermitian_momentMatrix_of_nonneg ℓ hℓ, fun x ↦ ?_⟩⟩
  · rcases hf with ⟨t, g, hg, rfl⟩; rw [map_sum]; refine Finset.sum_nonneg fun k _ ↦ ?_
    obtain ⟨x, hgx⟩ := exists_finsupp_boundedWord_eq_of_wordDeg_le (hg k)
    rw [hgx, apply_star_mul_self_eq_finsupp_sum]; exact hM.2 x
  · rw [← apply_star_mul_self_eq_finsupp_sum]; refine hℓ _ (isBoundedSOHS_star_mul_self ?_)
    rw [Finsupp.sum]; exact (wordDeg_sum_le x.support _).trans (Finset.sup_le fun v _ ↦
      (wordDeg_smul_le _ _).trans ((wordDeg_monomial_le v.val).trans v.property))

/-- The truncated moment matrix of every state on `SelfAdjointFreeAlgebra ℂ ι` is positive
semidefinite at every degree `d`. -/
theorem posSemidef_momentMatrix_of_isState (d : ℕ)
    {ℓ : SelfAdjointFreeAlgebra ℂ ι →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) :
    (momentMatrix d ℓ).PosSemidef :=
  (posSemidef_momentMatrix_iff ℓ).mpr fun _ hf ↦
    hℓ.apply_nonneg_of_isSumOfHermitianSquares hf.isSumOfHermitianSquares

end GramMatrix

end HeltonGram

end SelfAdjointFreeAlgebra

/-! ### State Optimality Conditions on Unital Complex Star Algebras -/

section StateOptimality

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- A state evaluates every self-adjoint element to a complex number with zero imaginary part. -/
theorem IsState.apply_im_eq_zero_of_isSelfAdjoint {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h) : (φ h).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, ← hφ.map_star h, hh.star_eq])

/-- For a state `φ` and self-adjoint `h`, `((φ h).re : ℂ) = φ h`. -/
theorem IsState.ofReal_re_apply_of_isSelfAdjoint {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h) : ((φ h).re : ℂ) = φ h :=
  Complex.ext rfl (hφ.apply_im_eq_zero_of_isSelfAdjoint hh).symm

/-- In `ComplexOrder`, comparison of two states on a self-adjoint element reduces to their real
parts. -/
theorem IsState.apply_le_iff_re_le_of_isSelfAdjoint {φ ψ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    (hψ : IsState ψ) {h : A} (hh : IsSelfAdjoint h) : φ h ≤ ψ h ↔ (φ h).re ≤ (ψ h).re := by
  rw [Complex.le_def, hφ.apply_im_eq_zero_of_isSelfAdjoint hh,
    hψ.apply_im_eq_zero_of_isSelfAdjoint hh]; simp

private lemma isSelfAdjoint_sub_apply {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h) : IsSelfAdjoint (h - φ h • 1) := by
  rw [IsSelfAdjoint, star_sub, hh.star_eq, star_smul, Complex.star_def,
    Complex.conj_eq_iff_im.mpr (hφ.apply_im_eq_zero_of_isSelfAdjoint hh), star_one]

/-- If `φ` minimizes `(ψ h).re` among all states `ψ`, then `0 ≤ φ (star x * (h - φ h • 1) * x)`
for every `x : A`. -/
theorem IsState.apply_star_mul_sub_mul_self_nonneg_of_isMin {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsState φ) {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (x : A) :
    0 ≤ φ (star x * (h - φ h • 1) * x) := by
  let H₀ : A := h - φ h • 1
  have hH₀_sa : IsSelfAdjoint H₀ := isSelfAdjoint_sub_apply hφ hh
  have him : (φ (star x * H₀ * x)).im = 0 := hφ.apply_im_eq_zero_of_isSelfAdjoint
    (by rw [IsSelfAdjoint, star_mul, star_mul, star_star, hH₀_sa.star_eq, mul_assoc])
  refine Complex.le_def.mpr ⟨?_, him.symm⟩
  by_cases hx : φ (star x * x) = 0
  · have hnull :=
      (TauCeti.StarPositiveFunctional.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero
        hφ.toStarPositiveFunctional x).mpr (by rwa [IsState.toStarPositiveFunctional_apply])
    have hpair := (TauCeti.StarPositiveFunctional.mem_nullSubmodule
      hφ.toStarPositiveFunctional x).mp hnull (H₀ * x)
    rw [IsState.toStarPositiveFunctional_apply, star_mul, hH₀_sa.star_eq] at hpair
    rw [hpair, Complex.zero_re]
  · have hsq := hφ.square_nonneg x; set r : ℝ := (φ (star x * x)).re
    have hr_pos : 0 < r := lt_of_le_of_ne (Complex.le_def.mp hsq).1 fun hr0 ↦
      hx (Complex.ext hr0.symm (Complex.le_def.mp hsq).2.symm)
    let ψ : A →ₗ[ℂ] ℂ :=
      { toFun y := (r⁻¹ : ℂ) * φ (star x * y * x)
        map_add' _ _ := by simp [mul_add, add_mul, map_add]
        map_smul' _ _ := by
          simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    have hψ : IsState ψ := (isState_iff ψ).mpr ⟨by
      change (r⁻¹ : ℂ) * φ (star x * 1 * x) = 1
      have hr_eq : (r : ℂ) = φ (star x * x) := Complex.ext rfl (Complex.le_def.mp hsq).2
      rw [mul_one, ← hr_eq]; norm_cast; exact inv_mul_cancel₀ hr_pos.ne', fun b ↦ by
      change 0 ≤ (r⁻¹ : ℂ) * φ (star x * (star b * b) * x)
      rw [show star x * (star b * b) * x = star (b * x) * (b * x) by simp [star_mul, mul_assoc],
        ← Complex.ofReal_inv]
      exact mul_nonneg (Complex.le_def.mpr ⟨by simpa using inv_nonneg.mpr hr_pos.le, rfl⟩)
        (hφ.square_nonneg (b * x))⟩
    have hψ_sub : ψ H₀ = ψ h - φ h := by rw [map_sub, map_smul, hψ.map_one, smul_eq_mul, mul_one]
    have hψ_re : (ψ H₀).re = r⁻¹ * (φ (star x * H₀ * x)).re := by
      change ((r⁻¹ : ℂ) * φ (star x * H₀ * x)).re = r⁻¹ * (φ (star x * H₀ * x)).re
      simp [Complex.mul_re]
    exact nonneg_of_mul_nonneg_right
      (by rw [← hψ_re, hψ_sub, Complex.sub_re]; linarith [hmin ψ hψ]) (inv_pos.mpr hr_pos)

/-- First-order left annihilation for an energy-minimizing state:
`φ ((h - φ h • 1) * y) = 0` for all `y : A`. -/
theorem IsState.apply_sub_mul_eq_zero_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (y : A) :
    φ ((h - φ h • 1) * y) = 0 := by
  let H₀ : A := h - φ h • 1
  have hH₀_sa : IsSelfAdjoint H₀ := isSelfAdjoint_sub_apply hφ hh
  have hc_im : (φ (star y * H₀ * y)).im = 0 := hφ.apply_im_eq_zero_of_isSelfAdjoint
    (by rw [IsSelfAdjoint, star_mul, star_mul, star_star, hH₀_sa.star_eq, mul_assoc])
  let w : ℂ := φ (H₀ * y); let c : ℝ := (φ (star y * H₀ * y)).re
  have hquad (z : ℂ) : 0 ≤ 2 * (z * w).re + (z.re ^ 2 + z.im ^ 2) * c := by
    have hre := (Complex.le_def.mp
      (hφ.apply_star_mul_sub_mul_self_nonneg_of_isMin hh hmin (1 + z • y))).1
    have hexp : star (1 + z • y) * H₀ * (1 + z • y) =
        H₀ + (z • (H₀ * y) + star z • star (H₀ * y)) + (star z * z) • (star y * H₀ * y) := by
      simp only [star_add, star_one, star_smul, star_mul, hH₀_sa.star_eq, add_mul, mul_add,
        one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm z (star z)]
      abel
    change 0 ≤ (φ (star (1 + z • y) * H₀ * (1 + z • y))).re at hre
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      show φ H₀ = 0 by simp [H₀, hφ.map_one], zero_add, hφ.map_star] at hre
    have hz1 : (z • w + star z • star w).re = 2 * (z * w).re := by
      simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]; ring
    have hz2 : ((star z * z) • φ (star y * H₀ * y)).re = (z.re ^ 2 + z.im ^ 2) * c := by
      simp only [smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, hc_im, mul_zero, sub_zero, c]; ring
    rwa [Complex.add_re, hz1, hz2] at hre
  by_contra hw
  let n2 : ℝ := w.re ^ 2 + w.im ^ 2
  have hn2 : 0 < n2 := by simpa [n2, Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hw
  let s : ℝ := (|c| + 1)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  have hspec := hquad (-(s : ℂ) * star w)
  have hzw : (-(s : ℂ) * star w * w).re = -(s * n2) := by
    have hww : star w * w = (n2 : ℂ) :=
      Complex.ext (by simp [Complex.mul_re, n2, sq]) (by simp [Complex.mul_im]; ring)
    rw [mul_assoc, hww]; simp
  have hzn : (-(s : ℂ) * star w).re ^ 2 + (-(s : ℂ) * star w).im ^ 2 = s ^ 2 * n2 := by
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, n2]; ring
  rw [hzw, hzn] at hspec
  have hsc : s * c < 1 := by
    rw [← div_eq_inv_mul]; exact (div_lt_one (by positivity)).mpr (by linarith [le_abs_self c])
  nlinarith [mul_pos hs_pos hn2]

/-- First-order right annihilation for an energy-minimizing state:
`φ (y * (h - φ h • 1)) = 0` for all `y : A`. -/
theorem IsState.apply_mul_sub_eq_zero_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (y : A) :
    φ (y * (h - φ h • 1)) = 0 := by
  have hstar : star ((h - φ h • 1) * star y) = y * (h - φ h • 1) := by
    rw [star_mul, star_star, (isSelfAdjoint_sub_apply hφ hh).star_eq]
  rw [← hstar, hφ.map_star, hφ.apply_sub_mul_eq_zero_of_isMin hh hmin (star y), star_zero]

/-- Multiplicative eigenstate property on the left: `φ (h * y) = φ h * φ y`. -/
theorem IsState.apply_mul_left_eq_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (y : A) :
    φ (h * y) = φ h * φ y := by
  have h0 := hφ.apply_sub_mul_eq_zero_of_isMin hh hmin y
  rwa [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0

/-- Multiplicative eigenstate property on the right: `φ (y * h) = φ h * φ y`. -/
theorem IsState.apply_mul_right_eq_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (y : A) :
    φ (y * h) = φ h * φ y := by
  have h0 := hφ.apply_mul_sub_eq_zero_of_isMin hh hmin y
  rwa [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0

/-- **First-order state optimality condition (commutator equation):** if `φ` minimizes
`(ψ h).re` among all states `ψ` and `h` is self-adjoint, then `φ (h * f - f * h) = 0`. -/
theorem commutator_eq_zero_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (f : A) :
    φ (h * f - f * h) = 0 := by
  rw [map_sub, hφ.apply_mul_left_eq_of_isMin hh hmin f,
    hφ.apply_mul_right_eq_of_isMin hh hmin f, sub_self]

private lemma apply_dissipator_eq_apply_conj {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (a b : A) :
    φ (a * h * star b - (1 / 2 : ℂ) • (h * (a * star b) + (a * star b) * h)) =
      φ (a * (h - φ h • 1) * star b) := by
  rw [map_sub, map_smul, map_add, hφ.apply_mul_left_eq_of_isMin hh hmin (a * star b),
    hφ.apply_mul_right_eq_of_isMin hh hmin (a * star b), smul_eq_mul,
    show φ (a * (h - φ h • 1) * star b) = φ (a * h * star b) - φ h * φ (a * star b) by
      rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, map_sub, map_smul, smul_eq_mul]]
  ring

/-- **Second-order state optimality condition (dissipator inequality):** if `φ` minimizes
`(ψ h).re` among all states `ψ` and `h` is self-adjoint, then
`0 ≤ φ (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h))`. -/
theorem dissipator_nonneg_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (f : A) :
    0 ≤ φ (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h)) := by
  rw [apply_dissipator_eq_apply_conj hφ hh hmin f f]
  simpa using hφ.apply_star_mul_sub_mul_self_nonneg_of_isMin hh hmin (star f)

/-- Star-dual variant of the second-order state optimality condition. -/
theorem dissipator_star_nonneg_of_isMin {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (f : A) :
    0 ≤ φ (star f * h * f - (1 / 2 : ℂ) • (h * (star f * f) + (star f * f) * h)) := by
  simpa using dissipator_nonneg_of_isMin hφ hh hmin (star f)

/-- **Matrix second-order state optimality condition:** the dissipator matrix of any family
`b : ι → A` is positive semidefinite when `φ` minimizes `(ψ h).re` among all states. -/
theorem posSemidef_dissipatorMatrix_of_isMin {ι : Type*} {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsState φ) {h : A} (hh : IsSelfAdjoint h)
    (hmin : ∀ ψ : A →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) (b : ι → A) :
    (Matrix.of fun i j ↦
      φ (b i * h * star (b j) -
        (1 / 2 : ℂ) • (h * (b i * star (b j)) + (b i * star (b j)) * h))).PosSemidef := by
  let H₀ : A := h - φ h • 1
  have hH₀_sa : IsSelfAdjoint H₀ := isSelfAdjoint_sub_apply hφ hh
  have hentry (i j : ι) :
      φ (b i * h * star (b j) -
        (1 / 2 : ℂ) • (h * (b i * star (b j)) + (b i * star (b j)) * h)) =
        φ (b i * H₀ * star (b j)) :=
    apply_dissipator_eq_apply_conj hφ hh hmin (b i) (b j)
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hentry]
    have hstar : star (b j * H₀ * star (b i)) = b i * H₀ * star (b j) := by
      rw [star_mul, star_mul, star_star, hH₀_sa.star_eq, mul_assoc]
    rw [← hφ.map_star, hstar]
  · simp only [Matrix.of_apply, hentry]
    let g : A := x.sum fun j cj ↦ cj • star (b j)
    have hquad : φ (star g * H₀ * g) =
        x.sum fun i ci ↦ x.sum fun j cj ↦ star ci * φ (b i * H₀ * star (b j)) * cj := by
      change φ (star (∑ i ∈ x.support, x i • star (b i)) * H₀ *
          (∑ j ∈ x.support, x j • star (b j))) =
        ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * φ (b i * H₀ * star (b j)) * x j
      rw [star_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_smul, star_star, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
        map_smul, smul_eq_mul]; ring
    rw [← hquad]; exact hφ.apply_star_mul_sub_mul_self_nonneg_of_isMin hh hmin g

end StateOptimality

/-! ### Benchmark and Separation Witnesses -/

section Witnesses

namespace SelfAdjointFreeAlgebra

/-- Positive witness: `1 + X 0 * X 0` is a degree-`1` bounded SOHS. -/
theorem isBoundedSOHS_one_add_X_mul_X :
    IsBoundedSOHS 1 (1 + X (R := ℂ) (0 : Fin 2) * X 0) :=
  (isBoundedSOHS_one 1).add (by
    simpa [star_X] using isBoundedSOHS_star_mul_self (g := X (R := ℂ) (0 : Fin 2)) (wordDeg_X_le 0))

/-- Positive witness: `1 + X 0 * X 0` is a sum of Hermitian squares. -/
theorem isSumOfHermitianSquares_one_add_X_mul_X :
    StarAlgebra.IsSumOfHermitianSquares (1 + X (R := ℂ) (0 : Fin 2) * X 0) :=
  isBoundedSOHS_one_add_X_mul_X.isSumOfHermitianSquares

/-- Negative witness: `-1` is not a sum of Hermitian squares. -/
theorem not_isSumOfHermitianSquares_neg_one :
    ¬ StarAlgebra.IsSumOfHermitianSquares (-1 : SelfAdjointFreeAlgebra ℂ (Fin 2)) := by
  intro h
  have hpos := isState_constantCoeff.apply_nonneg_of_isSumOfHermitianSquares h
  simp only [AlgHom.toLinearMap_apply, map_neg, map_one] at hpos
  have hre := (Complex.le_def.mp hpos).1; norm_num at hre

/-- Negative witness: `X 0` is not a sum of Hermitian squares. -/
theorem not_isSumOfHermitianSquares_X :
    ¬ StarAlgebra.IsSumOfHermitianSquares (X (R := ℂ) (0 : Fin 2)) := by
  intro h
  let evNeg : SelfAdjointFreeAlgebra ℂ (Fin 2) →⋆ₐ[ℂ] ℂ :=
    lift (fun _ ↦ (-1 : ℂ)) (fun _ ↦ (IsSelfAdjoint.one ℂ).neg)
  have hpos := (IsState.of_starAlgHom evNeg).apply_nonneg_of_isSumOfHermitianSquares h
  change 0 ≤ evNeg (X 0) at hpos; dsimp only [evNeg] at hpos; rw [lift_X] at hpos
  have hre := (Complex.le_def.mp hpos).1; norm_num at hre

end SelfAdjointFreeAlgebra

private lemma isState_diag_matrix (i : Fin 2) :
    IsState ({ toFun A := A i i, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :=
  (isState_iff _).mpr ⟨by change (1 : Matrix (Fin 2) (Fin 2) ℂ) i i = 1; simp, fun A ↦ by
    change 0 ≤ (Aᴴ * A) i i; rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa [Matrix.conjTranspose_apply] using star_mul_self_nonneg (A k i)⟩

/-- Concrete positive witness for state optimality on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_matrix_two_isMin_state_optimality :
    ∃ (h : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
      (f : Matrix (Fin 2) (Fin 2) ℂ),
      IsSelfAdjoint h ∧ IsState φ ∧
      (∀ ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re) ∧
      φ (h * f - f * h) = 0 ∧
      0 < φ (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h)) := by
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let h : Matrix (Fin 2) (Fin 2) ℂ := star e11 * e11
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun A := A 0 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let f : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hh : IsSelfAdjoint h := IsSelfAdjoint.star_mul_self e11
  have hφ : IsState φ := isState_diag_matrix 0
  have hφh : φ h = 0 := by
    change (star e11 * e11) 0 0 = 0; simp [e11, Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  have hmin : ∀ ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ, IsState ψ → (φ h).re ≤ (ψ h).re := by
    intro ψ hψ; rw [hφh, Complex.zero_re]; exact (Complex.le_def.mp (hψ.square_nonneg e11)).1
  have hval : φ (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h)) = 1 := by
    change (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h)) 0 0 = 1
    simp [h, f, e11, Matrix.star_eq_conjTranspose]
  refine ⟨h, φ, f, hh, hφ, hmin, commutator_eq_zero_of_isMin hφ hh hmin f, ?_⟩
  rw [hval]; exact zero_lt_one

/-- Negative separation witness on `Matrix (Fin 2) (Fin 2) ℂ`: a non-minimizing excited state
can violate the second-order dissipator inequality. -/
theorem exists_matrix_two_nonMin_state_dissipator_neg :
    ∃ (h : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
      (f : Matrix (Fin 2) (Fin 2) ℂ),
      IsSelfAdjoint h ∧ IsState ψ ∧
      ¬ (0 ≤ ψ (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h))) := by
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let h : Matrix (Fin 2) (Fin 2) ℂ := star e11 * e11
  let ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun A := A 1 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let f : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hh : IsSelfAdjoint h := IsSelfAdjoint.star_mul_self e11
  have hψ : IsState ψ := isState_diag_matrix 1
  have hval : ψ (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h)) = -1 := by
    change (f * h * star f - (1 / 2 : ℂ) • (h * (f * star f) + (f * star f) * h)) 1 1 = -1
    simp [h, f, e11, Matrix.star_eq_conjTranspose]; norm_num
  refine ⟨h, ψ, f, hh, hψ, ?_⟩
  rw [hval]; intro hle; have hre := (Complex.le_def.mp hle).1; norm_num at hre

end Witnesses

end StarAlgebra

end
