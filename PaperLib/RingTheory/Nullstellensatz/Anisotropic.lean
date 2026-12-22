module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.Nullstellensatz

import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.Algebra.Polynomial.Homogenize.Roots
import TauCeti.Algebra.Polynomial.Homogenize.SignVariations
import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Monic Rootless Polynomials, Anisotropic Forms, and Principal Zero-Locus Reduction

Over a non-algebraically-closed field $k$, homogenizing a monic rootless univariate polynomial
$l \in k[X]$ in degree $\deg l$ yields a homogeneous anisotropic binary form in $k[X_0, X_1]$.
Evaluating this form on algebra elements and folding across finite generating lists reduces the
$k$-rational zero locus of any finitely generated multivariate polynomial ideal (hence every ideal
in finitely many variables) to a principal ideal. Conversely, the origin dimension theorem over an
algebraically closed field obstructs anisotropic polynomials in at least two variables, giving a
five-way characterization of non-algebraically-closed fields.

## Main declarations

* `Polynomial.IsMonicRootless`, `Polynomial.not_isAlgClosed_iff_exists_isMonicRootless`,
  `Polynomial.monicRootlessPoly`: monic positive-degree rootless univariate polynomials and their
  existence iff `¬ IsAlgClosed k`.
* `MvPolynomial.IsAnisotropic`, `MvPolynomial.not_isAnisotropic_of_isAlgClosed`: non-constant
  polynomials vanishing solely at `0`, and their nonexistence when `[IsAlgClosed K]` and
  `2 ≤ Nat.card σ`.
* `Polynomial.bivariateHomogenize`, `Polynomial.aeval_homogenize_natDegree_eq_bivariateHomogenize`,
  `Polynomial.eval_homogenize_natDegree_eq_bivariateHomogenize`,
  `Polynomial.bivariateHomogenize_eq_pow_mul_aeval_div`,
  `Polynomial.bivariateHomogenize_eq_pow_mul_eval_div`,
  `Polynomial.IsMonicRootless.bivariateHomogenize_eq_zero_iff`,
  `Polynomial.IsMonicRootless.isAnisotropic_homogenize`, `Polynomial.foldHomogenize`: bivariate and
  iterated list homogenizations, semifield dehomogenization, and zero detection.
* `MvPolynomial.mem_zeroLocus_iff_forall_eval_eq_zero`,
  `MvPolynomial.mem_zeroLocus_span_iff_forall_eval_eq_zero`, `MvPolynomial.commonZeroPairPoly`,
  `MvPolynomial.exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_fg`,
  `MvPolynomial.exists_mem_zeroLocus_span_singleton_eq_zeroLocus_of_fg`,
  `MvPolynomial.exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed`,
  `MvPolynomial.zeroLocusGenerator`, `MvPolynomial.not_isAlgClosed_tfae`: principal zero-locus
  reduction and five-way `List.TFAE` characterization of `¬ IsAlgClosed k`.
* `Polynomial.homogenize_X_sq_add_one`, `MvPolynomial.bivariateHomogenize_X_sq_add_one_X_sub_rat`,
  `MvPolynomial.sum_sq_X_sub_mem_span_X_zero_sub_one_X_one_sub_two_rat`,
  `MvPolynomial.isMaximal_span_X_zero_sub_one_X_one_sub_two_rat`,
  `MvPolynomial.not_isPrincipal_span_X_zero_sub_one_X_one_sub_two_rat`,
  `MvPolynomial.zeroLocus_span_X_zero_sub_one_X_one_sub_two_eq_singleton_rat`,
  `MvPolynomial.zeroLocus_span_sum_sq_X_sub_eq_singleton_rat`,
  `MvPolynomial.zeroLocus_span_X_zero_X_one`,
  `MvPolynomial.not_exists_mem_zeroLocus_span_singleton_eq_zeroLocus_span_X_zero_X_one`: rational
  witnesses on `Ideal.span {X 0 - 1, X 1 - 2}` and obstruction on `Ideal.span {X 0, X 1}`.
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial

/-! ### Monic Rootless Univariate Polynomials -/

section Semiring

variable {R : Type*} [Semiring R]

/-- A univariate polynomial `l : R[X]` over a semiring `R` is monic, has positive `natDegree`, and
has no roots in `R`. -/
def IsMonicRootless (l : R[X]) : Prop :=
  l.Monic ∧ 0 < l.natDegree ∧ ∀ x : R, l.eval x ≠ 0

/-- Definitional equality for `Polynomial.IsMonicRootless`. -/
theorem isMonicRootless_def (l : R[X]) :
    l.IsMonicRootless = (l.Monic ∧ 0 < l.natDegree ∧ ∀ x : R, l.eval x ≠ 0) := rfl

@[simp, grind =]
theorem isMonicRootless_iff {l : R[X]} :
    l.IsMonicRootless ↔ l.Monic ∧ 0 < l.natDegree ∧ ∀ x : R, l.eval x ≠ 0 := Iff.rfl

/-- A polynomial satisfying `Polynomial.IsMonicRootless` is monic. -/
theorem IsMonicRootless.monic {l : R[X]} (hl : l.IsMonicRootless) : l.Monic := hl.1

/-- A polynomial satisfying `Polynomial.IsMonicRootless` has positive `natDegree`. -/
theorem IsMonicRootless.natDegree_pos {l : R[X]} (hl : l.IsMonicRootless) : 0 < l.natDegree :=
  hl.2.1

/-- A polynomial satisfying `Polynomial.IsMonicRootless` has nonzero `natDegree`. -/
theorem IsMonicRootless.natDegree_ne_zero {l : R[X]} (hl : l.IsMonicRootless) :
    l.natDegree ≠ 0 := hl.natDegree_pos.ne'

/-- A polynomial satisfying `Polynomial.IsMonicRootless` takes nonzero values on `R`. -/
theorem IsMonicRootless.eval_ne_zero {l : R[X]} (hl : l.IsMonicRootless) (x : R) :
    l.eval x ≠ 0 := hl.2.2 x

/-- A polynomial satisfying `Polynomial.IsMonicRootless` has no root in `R`. -/
theorem IsMonicRootless.not_isRoot {l : R[X]} (hl : l.IsMonicRootless) (x : R) :
    ¬ l.IsRoot x := hl.eval_ne_zero x

/-- Any semiring admitting a polynomial satisfying `Polynomial.IsMonicRootless` is nontrivial. -/
theorem IsMonicRootless.nontrivial {l : R[X]} (hl : l.IsMonicRootless) : Nontrivial R :=
  ⟨⟨l.eval 0, 0, hl.eval_ne_zero 0⟩⟩

/-- A polynomial satisfying `Polynomial.IsMonicRootless` is nonzero. -/
theorem IsMonicRootless.ne_zero {l : R[X]} (hl : l.IsMonicRootless) : l ≠ 0 :=
  ne_zero_of_natDegree_gt hl.natDegree_pos

/-- `Polynomial.IsMonicRootless` is preserved under coefficient ring equivalences. -/
theorem IsMonicRootless.map_ringEquiv {S : Type*} [Semiring S] (e : R ≃+* S) {l : R[X]}
    (hl : l.IsMonicRootless) : (l.map (e : R →+* S)).IsMonicRootless := by
  refine ⟨hl.monic.map (e : R →+* S),
    natDegree_map_eq_of_injective (f := (e : R →+* S)) e.injective l ▸ hl.natDegree_pos, fun y ↦ ?_⟩
  rw [eval_map, show y = (e : R →+* S) (e.symm y) from (e.apply_symm_apply y).symm, eval₂_hom]
  exact (map_ne_zero_iff e e.injective).mpr (hl.eval_ne_zero (e.symm y))

/-- Ring-equivalence invariance of `Polynomial.IsMonicRootless`. -/
theorem isMonicRootless_map_ringEquiv_iff {S : Type*} [Semiring S] (e : R ≃+* S) {l : R[X]} :
    (l.map (e : R →+* S)).IsMonicRootless ↔ l.IsMonicRootless := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_ringEquiv e⟩
  have h' := h.map_ringEquiv e.symm
  rwa [Polynomial.map_map, RingEquiv.symm_comp, Polynomial.map_id] at h'

/-- The zero polynomial does not satisfy `Polynomial.IsMonicRootless`. -/
theorem not_isMonicRootless_zero : ¬ (0 : R[X]).IsMonicRootless := by simp

/-- The constant polynomial `1` does not satisfy `Polynomial.IsMonicRootless`. -/
theorem not_isMonicRootless_one : ¬ (1 : R[X]).IsMonicRootless := by simp

/-- A constant polynomial `C c` does not satisfy `Polynomial.IsMonicRootless`. -/
theorem not_isMonicRootless_C (c : R) : ¬ (C c).IsMonicRootless := by simp

/-- The indeterminate `X` does not satisfy `Polynomial.IsMonicRootless`, since `0` is a root. -/
theorem not_isMonicRootless_X : ¬ (X : R[X]).IsMonicRootless := fun h ↦ h.eval_ne_zero 0 eval_X

/-- Over any semiring `R`, there exists a polynomial not satisfying `Polynomial.IsMonicRootless`. -/
theorem exists_not_isMonicRootless : ∃ l : R[X], ¬ l.IsMonicRootless :=
  ⟨0, not_isMonicRootless_zero⟩

/-- Over any nontrivial semiring `R`, `X` is monic of positive `natDegree` yet fails
`Polynomial.IsMonicRootless`. -/
theorem exists_monic_natDegree_pos_not_isMonicRootless [Nontrivial R] :
    ∃ l : R[X], l.Monic ∧ 0 < l.natDegree ∧ ¬ l.IsMonicRootless :=
  ⟨X, monic_X, by simp, not_isMonicRootless_X⟩

end Semiring

/-- `X ^ 2 + 1` over `ℚ` is monic, has positive `natDegree`, and has no rational roots. -/
theorem isMonicRootless_X_sq_add_one_rat : (X ^ 2 + 1 : ℚ[X]).IsMonicRootless := by
  refine ⟨monic_X_pow_add_C 1 (by decide), by simp, fun x ↦ ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_one]
  positivity

/-- Non-vacuity witness showing that `Polynomial.IsMonicRootless` is satisfiable over `ℚ`. -/
theorem exists_isMonicRootless_rat : ∃ l : ℚ[X], l.IsMonicRootless :=
  ⟨X ^ 2 + 1, isMonicRootless_X_sq_add_one_rat⟩

/-- The degree-`2` binary homogenization of `X ^ 2 + 1` is `X 0 ^ 2 + X 1 ^ 2`. -/
theorem homogenize_X_sq_add_one {R : Type*} [CommSemiring R] :
    (X ^ 2 + 1 : R[X]).homogenize 2 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by simp

section Field

variable {k : Type*} [Field k]

/-- If a field `k` admits a polynomial satisfying `Polynomial.IsMonicRootless`, then `k` is not
algebraically closed. -/
theorem IsMonicRootless.not_isAlgClosed {l : k[X]} (hl : l.IsMonicRootless) : ¬ IsAlgClosed k := by
  intro hAlg
  have hdeg : l.degree ≠ 0 := mt natDegree_eq_of_degree_eq_some hl.natDegree_ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root l hdeg
  exact hl.not_isRoot x hx

/-- Over any field `k` that is not algebraically closed, there exists a monic polynomial of
positive `natDegree` without roots in `k`. -/
theorem exists_isMonicRootless_of_not_isAlgClosed (hk : ¬ IsAlgClosed k) :
    ∃ l : k[X], l.IsMonicRootless := by
  have h := mt (IsAlgClosed.of_exists_root k) hk
  push Not at h
  obtain ⟨l, hl_monic, hl_irr, hl_root⟩ := h
  exact ⟨l, hl_monic, hl_irr.natDegree_pos, hl_root⟩

/-- A field `k` is not algebraically closed if and only if there exists a monic polynomial over `k`
of positive `natDegree` without roots in `k`. -/
theorem not_isAlgClosed_iff_exists_isMonicRootless :
    ¬ IsAlgClosed k ↔ ∃ l : k[X], l.IsMonicRootless :=
  ⟨exists_isMonicRootless_of_not_isAlgClosed, fun ⟨_, hl⟩ ↦ hl.not_isAlgClosed⟩

end Field

/-- Chosen monic polynomial of positive `natDegree` without roots over a field `k` satisfying
`¬ IsAlgClosed k`. -/
noncomputable def monicRootlessPoly (k : Type*) [Field k] (hk : ¬ IsAlgClosed k) : k[X] :=
  (exists_isMonicRootless_of_not_isAlgClosed hk).choose

/-- `Polynomial.monicRootlessPoly k hk` satisfies `Polynomial.IsMonicRootless`. -/
theorem monicRootlessPoly_isMonicRootless {k : Type*} [Field k] (hk : ¬ IsAlgClosed k) :
    (monicRootlessPoly k hk).IsMonicRootless :=
  (exists_isMonicRootless_of_not_isAlgClosed hk).choose_spec

/-- `Polynomial.monicRootlessPoly k hk` is monic. -/
theorem monicRootlessPoly_monic {k : Type*} [Field k] (hk : ¬ IsAlgClosed k) :
    (monicRootlessPoly k hk).Monic := (monicRootlessPoly_isMonicRootless hk).monic

/-- `Polynomial.monicRootlessPoly k hk` has positive `natDegree`. -/
theorem monicRootlessPoly_natDegree_pos {k : Type*} [Field k] (hk : ¬ IsAlgClosed k) :
    0 < (monicRootlessPoly k hk).natDegree := (monicRootlessPoly_isMonicRootless hk).natDegree_pos

/-- `Polynomial.monicRootlessPoly k hk` has no roots in `k`. -/
theorem monicRootlessPoly_eval_ne_zero {k : Type*} [Field k] (hk : ¬ IsAlgClosed k) (x : k) :
    (monicRootlessPoly k hk).eval x ≠ 0 := (monicRootlessPoly_isMonicRootless hk).eval_ne_zero x

end Polynomial

namespace MvPolynomial

/-! ### Anisotropic Multivariate Polynomials -/

section CommSemiring

variable {R σ : Type*} [CommSemiring R]

/-- A multivariate polynomial `F : MvPolynomial σ R` over a commutative semiring `R` is anisotropic
if it is non-constant (`∀ c : R, F ≠ C c`) and vanishes on `σ → R` exclusively at `0`. -/
def IsAnisotropic (F : MvPolynomial σ R) : Prop :=
  (∀ c : R, F ≠ C c) ∧ ∀ x : σ → R, eval x F = 0 ↔ x = 0

/-- Definitional equality for `MvPolynomial.IsAnisotropic`. -/
theorem isAnisotropic_def (F : MvPolynomial σ R) :
    F.IsAnisotropic = ((∀ c : R, F ≠ C c) ∧ ∀ x : σ → R, eval x F = 0 ↔ x = 0) := rfl

@[simp, grind =]
theorem isAnisotropic_iff {F : MvPolynomial σ R} :
    F.IsAnisotropic ↔ (∀ c : R, F ≠ C c) ∧ ∀ x : σ → R, eval x F = 0 ↔ x = 0 := Iff.rfl

/-- An anisotropic multivariate polynomial is distinct from every constant polynomial `C c`. -/
theorem IsAnisotropic.ne_C {F : MvPolynomial σ R} (hF : F.IsAnisotropic) (c : R) : F ≠ C c :=
  hF.1 c

/-- An anisotropic multivariate polynomial is nonzero. -/
theorem IsAnisotropic.ne_zero {F : MvPolynomial σ R} (hF : F.IsAnisotropic) : F ≠ 0 := by
  simpa only [map_zero] using hF.ne_C 0

/-- An anisotropic multivariate polynomial vanishes at `x : σ → R` if and only if `x = 0`. -/
theorem IsAnisotropic.eval_eq_zero_iff {F : MvPolynomial σ R} (hF : F.IsAnisotropic)
    (x : σ → R) : eval x F = 0 ↔ x = 0 := hF.2 x

/-- An anisotropic multivariate polynomial vanishes at `0 : σ → R`. -/
theorem IsAnisotropic.eval_zero {F : MvPolynomial σ R} (hF : F.IsAnisotropic) : eval 0 F = 0 :=
  (hF.eval_eq_zero_iff 0).mpr rfl

/-- An anisotropic multivariate polynomial has zero constant coefficient. -/
theorem IsAnisotropic.constantCoeff_eq_zero {F : MvPolynomial σ R} (hF : F.IsAnisotropic) :
    constantCoeff F = 0 := by simpa using hF.eval_zero

/-- If an anisotropic multivariate polynomial evaluates to `0` at `x : σ → R`, then `x = 0`. -/
theorem IsAnisotropic.eq_zero_of_eval_eq_zero {F : MvPolynomial σ R} (hF : F.IsAnisotropic)
    {x : σ → R} (hx : eval x F = 0) : x = 0 := (hF.eval_eq_zero_iff x).mp hx

/-- An anisotropic multivariate polynomial has positive `totalDegree`. -/
theorem IsAnisotropic.totalDegree_pos {F : MvPolynomial σ R} (hF : F.IsAnisotropic) :
    0 < F.totalDegree :=
  Nat.pos_of_ne_zero fun h ↦ hF.ne_C (F.coeff 0) (totalDegree_eq_zero_iff_eq_C.mp h)

/-- Any commutative semiring admitting an anisotropic multivariate polynomial is nontrivial. -/
theorem IsAnisotropic.nontrivial {F : MvPolynomial σ R} (hF : F.IsAnisotropic) : Nontrivial R :=
  (subsingleton_or_nontrivial R).resolve_left fun _ ↦ hF.ne_C 0 (Subsingleton.elim F (C 0))

/-- `MvPolynomial.IsAnisotropic` is preserved under coefficient ring equivalences. -/
theorem IsAnisotropic.map_ringEquiv {S : Type*} [CommSemiring S] (e : R ≃+* S)
    {F : MvPolynomial σ R} (hF : F.IsAnisotropic) : (F.map (e : R →+* S)).IsAnisotropic := by
  have hmap (G : MvPolynomial σ R) (x : σ → R) : e (eval x G) = eval₂ (e : R →+* S) (e ∘ x) G := by
    induction G using MvPolynomial.induction_on <;> simp [*]
  refine ⟨fun c hc ↦ hF.ne_C (e.symm c)
    (by simpa [map_map, RingEquiv.symm_comp, map_id] using congr_arg (map (e.symm : S →+* R)) hc),
    fun y ↦ ?_⟩
  conv_lhs => rw [eval_map, show y = e ∘ (e.symm ∘ y) from
    funext fun i ↦ (e.apply_symm_apply (y i)).symm, ← hmap F (e.symm ∘ y)]
  rw [map_eq_zero_iff e e.injective, hF.eval_eq_zero_iff]
  exact ⟨fun h0 ↦ funext fun i ↦ by simpa using congr_arg e (congr_fun h0 i), fun h0 ↦ by simp [h0]⟩

/-- Ring-equivalence invariance of `MvPolynomial.IsAnisotropic`. -/
theorem isAnisotropic_map_ringEquiv_iff {S : Type*} [CommSemiring S] (e : R ≃+* S)
    {F : MvPolynomial σ R} : (F.map (e : R →+* S)).IsAnisotropic ↔ F.IsAnisotropic :=
  ⟨fun h ↦ by simpa [map_map, RingEquiv.symm_comp, map_id] using h.map_ringEquiv e.symm,
    fun h ↦ h.map_ringEquiv e⟩

/-- `MvPolynomial.IsAnisotropic` is preserved under variable-index equivalences. -/
theorem IsAnisotropic.rename_equiv {τ : Type*} (e : σ ≃ τ) {F : MvPolynomial σ R}
    (hF : F.IsAnisotropic) : (rename e F).IsAnisotropic := by
  refine ⟨fun c h ↦ hF.ne_C c (by simpa [rename_rename] using congr_arg (rename e.symm) h),
    fun y ↦ ?_⟩
  rw [eval_rename, hF.eval_eq_zero_iff]
  exact ⟨fun h0 ↦ funext fun j ↦ by simpa using congr_fun h0 (e.symm j),
    fun h0 ↦ funext fun i ↦ congr_fun h0 (e i)⟩

/-- Variable-equivalence invariance of `MvPolynomial.IsAnisotropic`. -/
theorem isAnisotropic_rename_equiv_iff {τ : Type*} (e : σ ≃ τ) {F : MvPolynomial σ R} :
    (rename e F).IsAnisotropic ↔ F.IsAnisotropic :=
  ⟨fun h ↦ by simpa [rename_rename] using h.rename_equiv e.symm, fun h ↦ h.rename_equiv e⟩

/-- Over a nontrivial commutative semiring and a nonempty variable index type, a polynomial
vanishing on `σ → R` precisely at `0` is non-constant and hence anisotropic. -/
theorem isAnisotropic_of_forall_eval_eq_zero_iff [Nontrivial R] [Nonempty σ]
    {F : MvPolynomial σ R} (h : ∀ x : σ → R, eval x F = 0 ↔ x = 0) : F.IsAnisotropic := by
  refine ⟨fun c hc ↦ ?_, h⟩
  have hc0 : c = 0 := by simpa [hc] using (h 0).mpr rfl
  exact one_ne_zero (congr_fun ((h 1).mp (by simp [hc, hc0])) (Classical.arbitrary σ))

/-- Over a nontrivial commutative semiring and nonempty index type, `MvPolynomial.IsAnisotropic` is
equivalent to `∀ x : σ → R, eval x F = 0 ↔ x = 0`. -/
theorem isAnisotropic_iff_forall_eval_eq_zero_iff [Nontrivial R] [Nonempty σ]
    {F : MvPolynomial σ R} : F.IsAnisotropic ↔ ∀ x : σ → R, eval x F = 0 ↔ x = 0 :=
  ⟨fun hF ↦ hF.eval_eq_zero_iff, isAnisotropic_of_forall_eval_eq_zero_iff⟩

/-- Over any commutative semiring `R` and variable index type `σ`, there exists a multivariate
polynomial that is not anisotropic. -/
theorem exists_not_isAnisotropic : ∃ F : MvPolynomial σ R, ¬ F.IsAnisotropic :=
  ⟨0, fun h ↦ h.ne_zero rfl⟩

end CommSemiring

/-- Over an algebraically closed field `K` and a finite variable index type `σ` with
`2 ≤ Nat.card σ`, no polynomial `F : MvPolynomial σ K` is anisotropic. -/
theorem not_isAnisotropic_of_isAlgClosed {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (hσ : 2 ≤ Nat.card σ) (F : MvPolynomial σ K) : ¬ F.IsAnisotropic := by
  intro hF
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_forall_aeval_eq_zero (K := K) (s := {F})
    (by rw [Finset.card_singleton]; omega) (by simp [hF.constantCoeff_eq_zero])
  have hxF : eval x F = 0 := by simpa using hx0 F (Finset.mem_singleton_self F)
  exact hx (hF.eq_zero_of_eval_eq_zero hxF)

/-- The binary quadratic form `X 0 ^ 2 + X 1 ^ 2` over `ℚ` is anisotropic. -/
theorem isAnisotropic_X_zero_sq_add_X_one_sq_rat :
    IsAnisotropic (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  refine isAnisotropic_of_forall_eval_eq_zero_iff fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  simp only [map_add, map_pow, eval_X] at hx
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))).mp hx
  ext i
  fin_cases i <;> exact sq_eq_zero_iff.mp ‹_›

/-- Non-vacuity witness showing that `MvPolynomial.IsAnisotropic` is satisfiable in two variables
over `ℚ`. -/
theorem exists_isAnisotropic_fin_two_rat : ∃ F : MvPolynomial (Fin 2) ℚ, F.IsAnisotropic :=
  ⟨X 0 ^ 2 + X 1 ^ 2, isAnisotropic_X_zero_sq_add_X_one_sq_rat⟩

/-- Over any commutative ring `R`, the linear form `X 0 - X 1 : MvPolynomial (Fin 2) R` is not
anisotropic. -/
theorem not_isAnisotropic_X_zero_sub_X_one {R : Type*} [CommRing R] :
    ¬ IsAnisotropic (X 0 - X 1 : MvPolynomial (Fin 2) R) := by
  intro h
  have : Nontrivial R := h.nontrivial
  have h1 : (1 : Fin 2 → R) = 0 := h.eq_zero_of_eval_eq_zero (by simp)
  exact one_ne_zero (congr_fun h1 0)

/-- Over any nontrivial commutative ring `R`, `X 0 - X 1 : MvPolynomial (Fin 2) R` is a
non-constant homogeneous linear form that is not anisotropic. -/
theorem exists_isHomogeneous_not_isAnisotropic {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ F : MvPolynomial (Fin 2) R, (∀ c : R, F ≠ C c) ∧ F.IsHomogeneous 1 ∧ ¬ F.IsAnisotropic := by
  refine ⟨X 0 - X 1, fun c hc ↦ ?_, (isHomogeneous_X R 0).sub (isHomogeneous_X R 1),
    not_isAnisotropic_X_zero_sub_X_one⟩
  have h0 := congr_arg (eval ![0, 0]) hc
  have h1 := congr_arg (eval ![1, 0]) hc
  simp only [map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, eval_C] at h0 h1
  exact one_ne_zero (h1.trans h0.symm)

end MvPolynomial

namespace Polynomial

/-! ### Bivariate and Iterated Homogenization -/

section BivariateSemiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Bivariate homogenization of `l : R[X]` evaluated at `f₁, f₂ : A`, defined as the sum over
`i ∈ Finset.range (l.natDegree + 1)` of
`algebraMap R A (l.coeff i) * f₁ ^ i * f₂ ^ (l.natDegree - i)`. -/
def bivariateHomogenize (l : R[X]) (f₁ f₂ : A) : A :=
  ∑ i ∈ Finset.range (l.natDegree + 1),
    algebraMap R A (l.coeff i) * f₁ ^ i * f₂ ^ (l.natDegree - i)

/-- Explicit sum formula for `Polynomial.bivariateHomogenize`. -/
theorem bivariateHomogenize_def (l : R[X]) (f₁ f₂ : A) : l.bivariateHomogenize f₁ f₂ =
    ∑ i ∈ Finset.range (l.natDegree + 1),
      algebraMap R A (l.coeff i) * f₁ ^ i * f₂ ^ (l.natDegree - i) := rfl

@[simp, grind =]
theorem bivariateHomogenize_zero (f₁ f₂ : A) : (0 : R[X]).bivariateHomogenize f₁ f₂ = 0 := by
  simp [bivariateHomogenize_def]

/-- `Polynomial.bivariateHomogenize` commutes with `R`-algebra homomorphisms. -/
theorem map_bivariateHomogenize {B : Type*} [Semiring B] [Algebra R B] (φ : A →ₐ[R] B)
    (l : R[X]) (f₁ f₂ : A) :
    φ (l.bivariateHomogenize f₁ f₂) = l.bivariateHomogenize (φ f₁) (φ f₂) := by
  simp [bivariateHomogenize_def, map_sum, AlgHom.commutes]

@[simp, grind =]
theorem bivariateHomogenize_one_right (l : R[X]) (f₁ : A) :
    l.bivariateHomogenize f₁ 1 = aeval f₁ l := by
  rw [bivariateHomogenize_def, aeval_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, Algebra.smul_def]

/-- Evaluating `l.bivariateHomogenize f₁ 0` isolates the leading term
`algebraMap R A l.leadingCoeff * f₁ ^ l.natDegree`. -/
theorem bivariateHomogenize_zero_right (l : R[X]) (f₁ : A) :
    l.bivariateHomogenize f₁ 0 = algebraMap R A l.leadingCoeff * f₁ ^ l.natDegree := by
  rw [bivariateHomogenize_def, Finset.sum_eq_single l.natDegree]
  · rw [Nat.sub_self, pow_zero, mul_one, coeff_natDegree]
  · intro i hi hne
    have hlt := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self l.natDegree)) h

/-- For a monic polynomial `l`, `l.bivariateHomogenize f₁ 0 = f₁ ^ l.natDegree`. -/
theorem Monic.bivariateHomogenize_zero_right {l : R[X]} (hl : l.Monic) (f₁ : A) :
    l.bivariateHomogenize f₁ 0 = f₁ ^ l.natDegree := by
  rw [Polynomial.bivariateHomogenize_zero_right, hl.leadingCoeff, map_one, one_mul]

/-- Evaluating `l.bivariateHomogenize 0 f₂` isolates the constant-coefficient term
`algebraMap R A (l.coeff 0) * f₂ ^ l.natDegree`. -/
theorem bivariateHomogenize_zero_left (l : R[X]) (f₂ : A) :
    l.bivariateHomogenize 0 f₂ = algebraMap R A (l.coeff 0) * f₂ ^ l.natDegree := by
  rw [bivariateHomogenize_def, Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, Nat.sub_zero]
  · exact fun _ _ hne ↦ by rw [zero_pow hne, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ l.natDegree)) h

/-- For any polynomial `l` of positive `natDegree`, `l.bivariateHomogenize 0 0 = 0`. -/
theorem bivariateHomogenize_zero_zero {l : R[X]} (hl : 0 < l.natDegree) :
    l.bivariateHomogenize (0 : A) 0 = 0 := by
  rw [bivariateHomogenize_zero_right, zero_pow hl.ne', mul_zero]

end BivariateSemiring

section BivariateCommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Evaluating the degree-`l.natDegree` binary homogenization `l.homogenize l.natDegree` at
`![f₁, f₂]` in any commutative `R`-algebra `A` equals `l.bivariateHomogenize f₁ f₂`. -/
theorem aeval_homogenize_natDegree_eq_bivariateHomogenize (l : R[X]) (f₁ f₂ : A) :
    MvPolynomial.aeval ![f₁, f₂] (l.homogenize l.natDegree) = l.bivariateHomogenize f₁ f₂ := by
  rw [aeval_homogenize_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    bivariateHomogenize_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

@[simp]
theorem aeval_bivariateHomogenize {σ : Type*} (a : σ → A) (l : R[X]) (f₁ f₂ : MvPolynomial σ R) :
    MvPolynomial.aeval a (l.bivariateHomogenize f₁ f₂) =
      l.bivariateHomogenize (MvPolynomial.aeval a f₁) (MvPolynomial.aeval a f₂) :=
  map_bivariateHomogenize (MvPolynomial.aeval a) l f₁ f₂

/-- Homogeneity of `Polynomial.bivariateHomogenize` under simultaneous scaling in a commutative
`R`-algebra `A`. -/
theorem bivariateHomogenize_mul (l : R[X]) (c f₁ f₂ : A) :
    l.bivariateHomogenize (c * f₁) (c * f₂) =
      c ^ l.natDegree * l.bivariateHomogenize f₁ f₂ := by
  rw [bivariateHomogenize_def, bivariateHomogenize_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hc : c ^ i * c ^ (l.natDegree - i) = c ^ l.natDegree := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [mul_pow, mul_pow, ← hc]
  ring

/-- If `0 < l.natDegree` and `f₁, f₂ ∈ I`, then `l.bivariateHomogenize f₁ f₂ ∈ I`. -/
theorem bivariateHomogenize_mem {I : Ideal A} {l : R[X]} (hl : 0 < l.natDegree) {f₁ f₂ : A}
    (hf₁ : f₁ ∈ I) (hf₂ : f₂ ∈ I) : l.bivariateHomogenize f₁ f₂ ∈ I := by
  refine Submodule.sum_mem I fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using I.mul_mem_left _ (I.pow_mem_of_mem hf₂ _ hl)
  · exact I.mul_mem_right _ (I.mul_mem_left _ (I.pow_mem_of_mem hf₁ _ (Nat.pos_of_ne_zero hi0)))

/-- For any `l : R[X]` with `0 < l.natDegree`, `l.bivariateHomogenize f₁ f₂` lies in
`Ideal.span {f₁, f₂}`. -/
theorem bivariateHomogenize_mem_span_pair {l : R[X]} (hl : 0 < l.natDegree) (f₁ f₂ : A) :
    l.bivariateHomogenize f₁ f₂ ∈ Ideal.span {f₁, f₂} :=
  bivariateHomogenize_mem hl (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

end BivariateCommSemiring

section BivariateSelf

variable {R : Type*} [CommSemiring R]

/-- Evaluating `l.bivariateHomogenize x 1` in `R` recovers `l.eval x`. -/
theorem bivariateHomogenize_one_right_self (l : R[X]) (x : R) :
    l.bivariateHomogenize x 1 = l.eval x := by simp [bivariateHomogenize_one_right]

/-- Evaluating `l.homogenize l.natDegree` at `![b₁, b₂]` in `R` equals
`l.bivariateHomogenize b₁ b₂`. -/
theorem eval_homogenize_natDegree_eq_bivariateHomogenize (l : R[X]) (b₁ b₂ : R) :
    MvPolynomial.eval ![b₁, b₂] (l.homogenize l.natDegree) = l.bivariateHomogenize b₁ b₂ :=
  aeval_homogenize_natDegree_eq_bivariateHomogenize l b₁ b₂

/-- Evaluating `l.homogenize l.natDegree` at `x : Fin 2 → R` equals
`l.bivariateHomogenize (x 0) (x 1)`. -/
theorem eval_homogenize_natDegree_apply (l : R[X]) (x : Fin 2 → R) :
    MvPolynomial.eval x (l.homogenize l.natDegree) = l.bivariateHomogenize (x 0) (x 1) := by
  conv_lhs => rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]
  exact eval_homogenize_natDegree_eq_bivariateHomogenize l (x 0) (x 1)

@[simp]
theorem eval_bivariateHomogenize {σ : Type*} (a : σ → R) (l : R[X])
    (f₁ f₂ : MvPolynomial σ R) :
    MvPolynomial.eval a (l.bivariateHomogenize f₁ f₂) =
      l.bivariateHomogenize (MvPolynomial.eval a f₁) (MvPolynomial.eval a f₂) :=
  map_bivariateHomogenize (MvPolynomial.aeval a) l f₁ f₂

end BivariateSelf

/-- Dehomogenization identity in a semifield `S` over `R`: for any `b₁ : S` and nonzero `b₂ : S`,
`l.bivariateHomogenize b₁ b₂ = b₂ ^ l.natDegree * aeval (b₁ / b₂) l`. -/
theorem bivariateHomogenize_eq_pow_mul_aeval_div {R S : Type*} [CommSemiring R] [Semifield S]
    [Algebra R S] (l : R[X]) (b₁ : S) {b₂ : S} (hb₂ : b₂ ≠ 0) :
    l.bivariateHomogenize b₁ b₂ = b₂ ^ l.natDegree * aeval (b₁ / b₂) l := by
  have h := l.bivariateHomogenize_mul b₂ (b₁ / b₂) 1
  rwa [mul_div_cancel₀ b₁ hb₂, mul_one, bivariateHomogenize_one_right] at h

/-- Dehomogenization identity: over a semifield `k`, for any `b₁ : k` and any nonzero `b₂ : k`,
`l.bivariateHomogenize b₁ b₂ = b₂ ^ l.natDegree * l.eval (b₁ / b₂)`. -/
theorem bivariateHomogenize_eq_pow_mul_eval_div {k : Type*} [Semifield k] (l : k[X]) (b₁ : k)
    {b₂ : k} (hb₂ : b₂ ≠ 0) :
    l.bivariateHomogenize b₁ b₂ = b₂ ^ l.natDegree * l.eval (b₁ / b₂) := by
  simpa using bivariateHomogenize_eq_pow_mul_aeval_div l b₁ hb₂

section BivariateField

variable {k σ : Type*} [Field k]

/-- For `l : k[X]` satisfying `Polynomial.IsMonicRootless` over a field `k` and `b₁, b₂ : k`,
`l.bivariateHomogenize b₁ b₂ = 0` if and only if `b₁ = 0 ∧ b₂ = 0`. -/
theorem IsMonicRootless.bivariateHomogenize_eq_zero_iff {l : k[X]} (hl : l.IsMonicRootless)
    {b₁ b₂ : k} : l.bivariateHomogenize b₁ b₂ = 0 ↔ b₁ = 0 ∧ b₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hb₁, hb₂⟩ ↦ ?_⟩
  · have hb₂ : b₂ = 0 := by
      by_contra hb₂
      rw [bivariateHomogenize_eq_pow_mul_eval_div l b₁ hb₂] at h
      exact mul_ne_zero (pow_ne_zero _ hb₂) (hl.eval_ne_zero (b₁ / b₂)) h
    rw [hb₂, hl.monic.bivariateHomogenize_zero_right] at h
    exact ⟨(pow_eq_zero_iff hl.natDegree_ne_zero).mp h, hb₂⟩
  · rw [hb₁, hb₂]
    exact bivariateHomogenize_zero_zero hl.natDegree_pos

/-- Unbundled form of `Polynomial.IsMonicRootless.bivariateHomogenize_eq_zero_iff`. -/
theorem bivariateHomogenize_eq_zero_iff {l : k[X]} (hl_monic : l.Monic)
    (hl_deg : 0 < l.natDegree) (hl_root : ∀ x : k, l.eval x ≠ 0) {b₁ b₂ : k} :
    l.bivariateHomogenize b₁ b₂ = 0 ↔ b₁ = 0 ∧ b₂ = 0 :=
  IsMonicRootless.bivariateHomogenize_eq_zero_iff ⟨hl_monic, hl_deg, hl_root⟩

/-- For `l : k[X]` satisfying `Polynomial.IsMonicRootless` and `f₁, f₂ : MvPolynomial σ k`,
`l.bivariateHomogenize f₁ f₂` vanishes at `a : σ → k` iff both `f₁` and `f₂` vanish at `a`. -/
theorem IsMonicRootless.eval_bivariateHomogenize_eq_zero_iff {l : k[X]} (hl : l.IsMonicRootless)
    (f₁ f₂ : MvPolynomial σ k) (a : σ → k) :
    MvPolynomial.eval a (l.bivariateHomogenize f₁ f₂) = 0 ↔
      MvPolynomial.eval a f₁ = 0 ∧ MvPolynomial.eval a f₂ = 0 := by
  rw [eval_bivariateHomogenize, hl.bivariateHomogenize_eq_zero_iff]

/-- Unbundled form of `Polynomial.IsMonicRootless.eval_bivariateHomogenize_eq_zero_iff`. -/
theorem eval_bivariateHomogenize_eq_zero_iff {l : k[X]} (hl_monic : l.Monic)
    (hl_deg : 0 < l.natDegree) (hl_root : ∀ x : k, l.eval x ≠ 0)
    (f₁ f₂ : MvPolynomial σ k) (a : σ → k) :
    MvPolynomial.eval a (l.bivariateHomogenize f₁ f₂) = 0 ↔
      MvPolynomial.eval a f₁ = 0 ∧ MvPolynomial.eval a f₂ = 0 :=
  IsMonicRootless.eval_bivariateHomogenize_eq_zero_iff ⟨hl_monic, hl_deg, hl_root⟩ f₁ f₂ a

/-- If `l : k[X]` satisfies `Polynomial.IsMonicRootless` over a field `k`, then its
degree-`l.natDegree` binary homogenization `l.homogenize l.natDegree` is anisotropic. -/
theorem IsMonicRootless.isAnisotropic_homogenize {l : k[X]} (hl : l.IsMonicRootless) :
    (l.homogenize l.natDegree).IsAnisotropic := by
  refine MvPolynomial.isAnisotropic_of_forall_eval_eq_zero_iff fun x ↦ ?_
  rw [eval_homogenize_natDegree_apply, hl.bivariateHomogenize_eq_zero_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption, fun hx ↦ by simp [hx]⟩

end BivariateField

section FoldSemiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Iterated bivariate homogenization folding a list of elements in an `R`-algebra `A` using a
univariate polynomial `l : R[X]`: `[]` maps to `0`, `[f]` maps to `f`, and `f :: g :: fs` maps to
`l.bivariateHomogenize f (l.foldHomogenize (g :: fs))`. -/
def foldHomogenize (l : R[X]) : List A → A
  | [] => 0
  | [f] => f
  | f :: g :: fs => l.bivariateHomogenize f (foldHomogenize l (g :: fs))

@[simp, grind =]
theorem foldHomogenize_nil (l : R[X]) : l.foldHomogenize ([] : List A) = 0 := rfl

@[simp, grind =]
theorem foldHomogenize_singleton (l : R[X]) (f : A) : l.foldHomogenize [f] = f := rfl

@[simp, grind =]
theorem foldHomogenize_cons_cons (l : R[X]) (f g : A) (fs : List A) :
    l.foldHomogenize (f :: g :: fs) = l.bivariateHomogenize f (l.foldHomogenize (g :: fs)) := rfl

/-- `Polynomial.foldHomogenize` on `[f₁, f₂]` equals `l.bivariateHomogenize f₁ f₂`. -/
theorem foldHomogenize_pair (l : R[X]) (f₁ f₂ : A) :
    l.foldHomogenize [f₁, f₂] = l.bivariateHomogenize f₁ f₂ := rfl

/-- For any nonempty list `L`, `l.foldHomogenize (f :: L)` equals
`l.bivariateHomogenize f (l.foldHomogenize L)`. -/
theorem foldHomogenize_cons_of_ne_nil (l : R[X]) (f : A) {L : List A} (hL : L ≠ []) :
    l.foldHomogenize (f :: L) = l.bivariateHomogenize f (l.foldHomogenize L) :=
  match L, hL with | _ :: _, _ => rfl

/-- `Polynomial.foldHomogenize` commutes with `R`-algebra homomorphisms. -/
theorem map_foldHomogenize {B : Type*} [Semiring B] [Algebra R B] (φ : A →ₐ[R] B) (l : R[X]) :
    ∀ L : List A, φ (l.foldHomogenize L) = l.foldHomogenize (L.map φ)
  | [] => map_zero φ
  | [_] => rfl
  | f :: g :: fs => by
    simp only [List.map_cons, foldHomogenize_cons_cons, map_bivariateHomogenize,
      map_foldHomogenize φ l (g :: fs)]

end FoldSemiring

section FoldCommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

@[simp]
theorem aeval_foldHomogenize {σ : Type*} (a : σ → A) (l : R[X])
    (L : List (MvPolynomial σ R)) :
    MvPolynomial.aeval a (l.foldHomogenize L) =
      l.foldHomogenize (L.map (MvPolynomial.aeval a)) :=
  map_foldHomogenize (MvPolynomial.aeval a) l L

/-- If `0 < l.natDegree` and every element of `L : List A` belongs to an ideal `I` of a
commutative `R`-algebra `A`, then `l.foldHomogenize L ∈ I`. -/
theorem foldHomogenize_mem {I : Ideal A} {l : R[X]} (hl : 0 < l.natDegree) :
    ∀ {L : List A}, (∀ f ∈ L, f ∈ I) → l.foldHomogenize L ∈ I
  | [], _ => I.zero_mem
  | [f], hL => hL f (List.mem_singleton.mpr rfl)
  | f :: _ :: _, hL =>
    bivariateHomogenize_mem hl (hL f List.mem_cons_self)
      (foldHomogenize_mem hl fun h hh ↦ hL h (List.mem_cons_of_mem f hh))

/-- For any `l : R[X]` with `0 < l.natDegree` and `L : List A`, `l.foldHomogenize L` belongs to
`Ideal.span {f : A | f ∈ L}`. -/
theorem foldHomogenize_mem_span {l : R[X]} (hl : 0 < l.natDegree) (L : List A) :
    l.foldHomogenize L ∈ Ideal.span {f : A | f ∈ L} :=
  foldHomogenize_mem hl fun _ hf ↦ Ideal.subset_span hf

end FoldCommSemiring

section FoldEval

variable {R : Type*} [CommSemiring R]

@[simp]
theorem eval_foldHomogenize {σ : Type*} (a : σ → R) (l : R[X])
    (L : List (MvPolynomial σ R)) :
    MvPolynomial.eval a (l.foldHomogenize L) =
      l.foldHomogenize (L.map (MvPolynomial.eval a)) :=
  map_foldHomogenize (MvPolynomial.aeval a) l L

end FoldEval

section FoldField

variable {k σ : Type*} [Field k]

/-- For `l : k[X]` satisfying `Polynomial.IsMonicRootless` and `L : List k`,
`l.foldHomogenize L = 0` if and only if every element of `L` is `0`. -/
theorem IsMonicRootless.foldHomogenize_eq_zero_iff {l : k[X]} (hl : l.IsMonicRootless) :
    ∀ L : List k, l.foldHomogenize L = 0 ↔ ∀ b ∈ L, b = 0
  | [] => by simp
  | [b] => by simp
  | b₁ :: b₂ :: bs => by
    rw [foldHomogenize_cons_cons, hl.bivariateHomogenize_eq_zero_iff,
      hl.foldHomogenize_eq_zero_iff (b₂ :: bs)]
    exact (List.forall_mem_cons (p := fun x ↦ x = 0)).symm

/-- For `l : k[X]` satisfying `Polynomial.IsMonicRootless` and `L : List (MvPolynomial σ k)`,
`l.foldHomogenize L` vanishes at `a : σ → k` iff every `f ∈ L` vanishes at `a`. -/
theorem IsMonicRootless.eval_foldHomogenize_eq_zero_iff {l : k[X]} (hl : l.IsMonicRootless)
    (a : σ → k) (L : List (MvPolynomial σ k)) :
    MvPolynomial.eval a (l.foldHomogenize L) = 0 ↔ ∀ f ∈ L, MvPolynomial.eval a f = 0 := by
  rw [eval_foldHomogenize, hl.foldHomogenize_eq_zero_iff, List.forall_mem_map]

/-- Unbundled form of `Polynomial.IsMonicRootless.eval_foldHomogenize_eq_zero_iff`. -/
theorem eval_foldHomogenize_eq_zero_iff {l : k[X]} (hl_monic : l.Monic)
    (hl_deg : 0 < l.natDegree) (hl_root : ∀ x : k, l.eval x ≠ 0)
    (a : σ → k) (L : List (MvPolynomial σ k)) :
    MvPolynomial.eval a (l.foldHomogenize L) = 0 ↔ ∀ f ∈ L, MvPolynomial.eval a f = 0 :=
  IsMonicRootless.eval_foldHomogenize_eq_zero_iff ⟨hl_monic, hl_deg, hl_root⟩ a L

end FoldField

end Polynomial

namespace MvPolynomial

/-! ### Principal Zero-Locus Reduction and Five-Way Equivalence -/

section ZeroLocusReduction

variable {k σ : Type*} [Field k]

/-- Membership in `MvPolynomial.zeroLocus k I` over the base field `k` expressed via
`MvPolynomial.eval`. -/
theorem mem_zeroLocus_iff_forall_eval_eq_zero {I : Ideal (MvPolynomial σ k)} {a : σ → k} :
    a ∈ zeroLocus k I ↔ ∀ p ∈ I, eval a p = 0 := Iff.rfl

/-- Characterization of `MvPolynomial.zeroLocus k (Ideal.span S)` over `k` via
`MvPolynomial.eval`. -/
theorem mem_zeroLocus_span_iff_forall_eval_eq_zero {S : Set (MvPolynomial σ k)} {a : σ → k} :
    a ∈ zeroLocus k (Ideal.span S) ↔ ∀ p ∈ S, eval a p = 0 := by
  simp [zeroLocus_span]

/-- Polynomial combining `f₁, f₂ : MvPolynomial σ k` over a field `k` satisfying
`¬ IsAlgClosed k` via the bivariate homogenization of `Polynomial.monicRootlessPoly k hk`. -/
noncomputable def commonZeroPairPoly (hk : ¬ IsAlgClosed k)
    (f₁ f₂ : MvPolynomial σ k) : MvPolynomial σ k :=
  (Polynomial.monicRootlessPoly k hk).bivariateHomogenize f₁ f₂

/-- Definitional formula for `MvPolynomial.commonZeroPairPoly`. -/
theorem commonZeroPairPoly_def (hk : ¬ IsAlgClosed k) (f₁ f₂ : MvPolynomial σ k) :
    commonZeroPairPoly hk f₁ f₂ =
      (Polynomial.monicRootlessPoly k hk).bivariateHomogenize f₁ f₂ := rfl

/-- If `f₁, f₂ ∈ I`, then `MvPolynomial.commonZeroPairPoly hk f₁ f₂ ∈ I`. -/
theorem commonZeroPairPoly_mem (hk : ¬ IsAlgClosed k) {I : Ideal (MvPolynomial σ k)}
    {f₁ f₂ : MvPolynomial σ k} (hf₁ : f₁ ∈ I) (hf₂ : f₂ ∈ I) :
    commonZeroPairPoly hk f₁ f₂ ∈ I :=
  Polynomial.bivariateHomogenize_mem (Polynomial.monicRootlessPoly_natDegree_pos hk) hf₁ hf₂

/-- `MvPolynomial.commonZeroPairPoly hk f₁ f₂` belongs to `Ideal.span {f₁, f₂}`. -/
theorem commonZeroPairPoly_mem_span_pair (hk : ¬ IsAlgClosed k) (f₁ f₂ : MvPolynomial σ k) :
    commonZeroPairPoly hk f₁ f₂ ∈ Ideal.span {f₁, f₂} :=
  Polynomial.bivariateHomogenize_mem_span_pair
    (Polynomial.monicRootlessPoly_natDegree_pos hk) f₁ f₂

@[simp, grind =]
theorem eval_commonZeroPairPoly_eq_zero_iff (hk : ¬ IsAlgClosed k)
    (f₁ f₂ : MvPolynomial σ k) (a : σ → k) :
    eval a (commonZeroPairPoly hk f₁ f₂) = 0 ↔ eval a f₁ = 0 ∧ eval a f₂ = 0 :=
  (Polynomial.monicRootlessPoly_isMonicRootless hk).eval_bivariateHomogenize_eq_zero_iff f₁ f₂ a

/-- Over a field `k` satisfying `¬ IsAlgClosed k`, for any `f₁, f₂ ∈ I`, there exists `p ∈ I`
cutting out the common zeroes of `f₁` and `f₂` in `σ → k`. -/
theorem exists_mem_eval_eq_zero_iff_and_of_not_isAlgClosed (hk : ¬ IsAlgClosed k)
    {I : Ideal (MvPolynomial σ k)} {f₁ f₂ : MvPolynomial σ k} (hf₁ : f₁ ∈ I) (hf₂ : f₂ ∈ I) :
    ∃ p ∈ I, ∀ a : σ → k, eval a p = 0 ↔ eval a f₁ = 0 ∧ eval a f₂ = 0 :=
  ⟨commonZeroPairPoly hk f₁ f₂, commonZeroPairPoly_mem hk hf₁ hf₂,
    eval_commonZeroPairPoly_eq_zero_iff hk f₁ f₂⟩

/-- For any finitely generated ideal `I` of `MvPolynomial σ k` over a field `k` satisfying
`¬ IsAlgClosed k`, some `p ∈ I` satisfies `∀ a : σ → k, eval a p = 0 ↔ a ∈ zeroLocus k I`. -/
theorem exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_fg (hk : ¬ IsAlgClosed k)
    {I : Ideal (MvPolynomial σ k)} (hI : I.FG) :
    ∃ p ∈ I, ∀ a : σ → k, eval a p = 0 ↔ a ∈ zeroLocus k I := by
  classical
  obtain ⟨l, hl⟩ := Polynomial.exists_isMonicRootless_of_not_isAlgClosed hk
  obtain ⟨s, hs⟩ := hI
  refine ⟨l.foldHomogenize s.toList, Polynomial.foldHomogenize_mem hl.natDegree_pos fun f hf ↦
    hs ▸ Ideal.subset_span (Finset.mem_toList.mp hf), fun a ↦ ?_⟩
  rw [hl.eval_foldHomogenize_eq_zero_iff, ← hs, mem_zeroLocus_span_iff_forall_eval_eq_zero]
  simp only [Finset.mem_toList, Finset.mem_coe]

/-- Over a field `k` satisfying `¬ IsAlgClosed k`, every finitely generated ideal `I` of
`MvPolynomial σ k` contains some `p ∈ I` with `zeroLocus k I = zeroLocus k (Ideal.span {p})` and
`zeroLocus k (Ideal.span {p}) = {a : σ → k | eval a p = 0}`. -/
theorem exists_mem_zeroLocus_span_singleton_eq_zeroLocus_of_fg (hk : ¬ IsAlgClosed k)
    {I : Ideal (MvPolynomial σ k)} (hI : I.FG) :
    ∃ p ∈ I, zeroLocus k I = zeroLocus k (Ideal.span {p}) ∧
      zeroLocus k (Ideal.span {p}) = {a : σ → k | eval a p = 0} := by
  obtain ⟨p, hpI, hp⟩ := exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_fg hk hI
  have hsp : zeroLocus k (Ideal.span {p}) = {a : σ → k | eval a p = 0} := by
    ext a
    rw [mem_zeroLocus_span_iff_forall_eval_eq_zero, Set.forall_mem_singleton, Set.mem_ofPred_eq]
  exact ⟨p, hpI, (Set.ext fun a ↦ (hp a).symm).trans hsp.symm, hsp⟩

/-- For any ideal `I` of `MvPolynomial σ k` in finitely many variables (`[Finite σ]`) over a field
`k` satisfying `¬ IsAlgClosed k`, there exists `p ∈ I` cutting out `zeroLocus k I`. -/
theorem exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed [Finite σ]
    (hk : ¬ IsAlgClosed k) (I : Ideal (MvPolynomial σ k)) :
    ∃ p ∈ I, ∀ a : σ → k, eval a p = 0 ↔ a ∈ zeroLocus k I :=
  exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_fg hk (IsNoetherian.noetherian I)

/-- Chosen polynomial in `I : Ideal (MvPolynomial σ k)` (when `[Finite σ]` and `¬ IsAlgClosed k`)
cutting out `MvPolynomial.zeroLocus k I`. -/
noncomputable def zeroLocusGenerator [Finite σ] (hk : ¬ IsAlgClosed k)
    (I : Ideal (MvPolynomial σ k)) : MvPolynomial σ k :=
  (exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed hk I).choose

/-- `MvPolynomial.zeroLocusGenerator hk I` belongs to `I`. -/
theorem zeroLocusGenerator_mem [Finite σ] (hk : ¬ IsAlgClosed k)
    (I : Ideal (MvPolynomial σ k)) : zeroLocusGenerator hk I ∈ I :=
  (exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed hk I).choose_spec.1

@[simp, grind =]
theorem eval_zeroLocusGenerator_eq_zero_iff [Finite σ] (hk : ¬ IsAlgClosed k)
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    eval a (zeroLocusGenerator hk I) = 0 ↔ a ∈ zeroLocus k I :=
  (exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed hk I).choose_spec.2 a

/-- The `k`-rational zero set of `MvPolynomial.zeroLocusGenerator hk I` equals `zeroLocus k I`. -/
theorem setOf_eval_zeroLocusGenerator_eq_zero [Finite σ] (hk : ¬ IsAlgClosed k)
    (I : Ideal (MvPolynomial σ k)) :
    {a : σ → k | eval a (zeroLocusGenerator hk I) = 0} = zeroLocus k I :=
  Set.ext fun _ ↦ by simp

@[simp]
theorem zeroLocus_span_singleton_zeroLocusGenerator [Finite σ] (hk : ¬ IsAlgClosed k)
    (I : Ideal (MvPolynomial σ k)) :
    zeroLocus k (Ideal.span {zeroLocusGenerator hk I}) = zeroLocus k I := by
  ext a
  rw [mem_zeroLocus_span_iff_forall_eval_eq_zero, Set.forall_mem_singleton,
    eval_zeroLocusGenerator_eq_zero_iff]

/-- Over a field `k` satisfying `¬ IsAlgClosed k` with `[Finite σ]`, every ideal `I` of
`MvPolynomial σ k` contains some `p ∈ I` with `zeroLocus k (Ideal.span {p}) = zeroLocus k I`. -/
theorem exists_mem_zeroLocus_span_singleton_eq_zeroLocus_of_not_isAlgClosed [Finite σ]
    (hk : ¬ IsAlgClosed k) (I : Ideal (MvPolynomial σ k)) :
    ∃ p ∈ I, zeroLocus k (Ideal.span {p}) = zeroLocus k I :=
  ⟨zeroLocusGenerator hk I, zeroLocusGenerator_mem hk I,
    zeroLocus_span_singleton_zeroLocusGenerator hk I⟩

/-- Over a field `k` satisfying `¬ IsAlgClosed k` and `[Finite σ]`, every polynomial in
`I : Ideal (MvPolynomial σ k)` has a root in `σ → k` iff `zeroLocus k I` is nonempty. -/
theorem forall_exists_eval_eq_zero_iff_zeroLocus_nonempty_of_not_isAlgClosed [Finite σ]
    (hk : ¬ IsAlgClosed k) (I : Ideal (MvPolynomial σ k)) :
    (∀ f ∈ I, ∃ a : σ → k, eval a f = 0) ↔ (zeroLocus k I).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ f hf ↦ ⟨a, ha f hf⟩⟩
  obtain ⟨a, ha⟩ := h (zeroLocusGenerator hk I) (zeroLocusGenerator_mem hk I)
  exact ⟨a, (eval_zeroLocusGenerator_eq_zero_iff hk I a).mp ha⟩

/-- A field `k` is not algebraically closed iff `MvPolynomial (Fin 2) k` admits an anisotropic
polynomial. -/
theorem not_isAlgClosed_iff_exists_isAnisotropic_fin_two :
    ¬ IsAlgClosed k ↔ ∃ F : MvPolynomial (Fin 2) k, F.IsAnisotropic := by
  refine ⟨fun hk ↦ ?_, fun ⟨F, hF⟩ hAlg ↦ not_isAnisotropic_of_isAlgClosed (by simp) F hF⟩
  obtain ⟨l, hl⟩ := Polynomial.exists_isMonicRootless_of_not_isAlgClosed hk
  exact ⟨l.homogenize l.natDegree, hl.isAnisotropic_homogenize⟩

/-- Over any field `k`, the affine zero locus of `Ideal.span {X 0, X 1}` in `Fin 2 → k` is `{0}`. -/
theorem zeroLocus_span_X_zero_X_one :
    zeroLocus k (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) k))) = {0} := by
  ext a
  rw [mem_zeroLocus_span_iff_forall_eval_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, eval_X]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption, fun ha ↦ by simp [ha]⟩

/-- A field `k` is not algebraically closed iff for every `n : ℕ` and every ideal `I` of
`MvPolynomial (Fin n) k`, some `p ∈ I` cuts out `zeroLocus k I`. -/
theorem not_isAlgClosed_iff_forall_exists_mem_eval_eq_zero_iff_mem_zeroLocus :
    ¬ IsAlgClosed k ↔
      ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
        ∃ p ∈ I, ∀ a : Fin n → k, eval a p = 0 ↔ a ∈ zeroLocus k I := by
  refine ⟨fun hk n I ↦ exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed hk I,
    fun h ↦ not_isAlgClosed_iff_exists_isAnisotropic_fin_two.mpr ?_⟩
  obtain ⟨p, -, hp⟩ := h 2 (Ideal.span {X 0, X 1})
  refine ⟨p, isAnisotropic_of_forall_eval_eq_zero_iff fun a ↦ (hp a).trans ?_⟩
  rw [zeroLocus_span_X_zero_X_one, Set.mem_singleton_iff]

end ZeroLocusReduction

/-- Five-way equivalence characterizing `¬ IsAlgClosed k` via monic rootless polynomials in `k[X]`,
positive-degree homogeneous anisotropic binary forms, anisotropic binary polynomials, and principal
zero-locus reduction across all `MvPolynomial (Fin n) k`. -/
theorem not_isAlgClosed_tfae (k : Type*) [Field k] :
    List.TFAE [¬ IsAlgClosed k, ∃ l : k[X], l.IsMonicRootless,
      ∃ F : MvPolynomial (Fin 2) k, (∃ d > 0, F.IsHomogeneous d) ∧ F.IsAnisotropic,
      ∃ F : MvPolynomial (Fin 2) k, F.IsAnisotropic,
      ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
        ∃ p ∈ I, ∀ a : Fin n → k, eval a p = 0 ↔ a ∈ zeroLocus k I] := by
  tfae_have 1 → 2 := Polynomial.exists_isMonicRootless_of_not_isAlgClosed
  tfae_have 2 → 3 := fun ⟨l, hl⟩ ↦
    ⟨l.homogenize l.natDegree,
      ⟨l.natDegree, hl.natDegree_pos, Polynomial.isHomogeneous_homogenize l⟩,
      hl.isAnisotropic_homogenize⟩
  tfae_have 3 → 4 := fun ⟨F, _, hF⟩ ↦ ⟨F, hF⟩
  tfae_have 4 → 1 := not_isAlgClosed_iff_exists_isAnisotropic_fin_two.mpr
  tfae_have 1 ↔ 5 := not_isAlgClosed_iff_forall_exists_mem_eval_eq_zero_iff_mem_zeroLocus
  tfae_finish

/-! ### Concrete Rational Witnesses and Algebraically-Closed Obstruction -/

/-- Over `ℚ`, homogenizing `X ^ 2 + 1` on `X 0 - 1` and `X 1 - 2` produces
`(X 0 - 1) ^ 2 + (X 1 - 2) ^ 2`. -/
theorem bivariateHomogenize_X_sq_add_one_X_sub_rat :
    (Polynomial.X ^ 2 + 1 : ℚ[X]).bivariateHomogenize
      (X 0 - 1 : MvPolynomial (Fin 2) ℚ) (X 1 - 2) = (X 0 - 1) ^ 2 + (X 1 - 2) ^ 2 := by
  rw [← Polynomial.aeval_homogenize_natDegree_eq_bivariateHomogenize]
  simp

/-- Over `ℚ`, `(X 0 - 1) ^ 2 + (X 1 - 2) ^ 2` belongs to `Ideal.span {X 0 - 1, X 1 - 2}`. -/
theorem sum_sq_X_sub_mem_span_X_zero_sub_one_X_one_sub_two_rat :
    (X 0 - 1) ^ 2 + (X 1 - 2) ^ 2 ∈
      Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ)) :=
  bivariateHomogenize_X_sq_add_one_X_sub_rat ▸
    Polynomial.bivariateHomogenize_mem_span_pair
      Polynomial.isMonicRootless_X_sq_add_one_rat.natDegree_pos _ _

private lemma span_X_zero_sub_one_X_one_sub_two_eq_vanishingIdeal_rat :
    Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ)) =
      vanishingIdeal ℚ ({![1, 2]} : Set (Fin 2 → ℚ)) := by
  let I := Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))
  refine le_antisymm (Ideal.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro p (rfl | rfl) <;> simp
  · have hhom : Ideal.Quotient.mkₐ ℚ I =
        (Algebra.ofId ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)).comp (aeval ![1, 2]) := by
      ext i
      fin_cases i
      · simpa using Ideal.Quotient.eq.mpr (show X 0 - 1 ∈ I from Ideal.subset_span (by simp))
      · simpa [map_ofNat] using
          Ideal.Quotient.eq.mpr (show X 1 - 2 ∈ I from Ideal.subset_span (by simp))
    have hf0 : Ideal.Quotient.mkₐ ℚ I f = 0 := by
      rw [hhom, AlgHom.comp_apply, (mem_vanishingIdeal_singleton_iff _ _).mp hf, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hf0

/-- Over `ℚ`, the point ideal `Ideal.span {X 0 - 1, X 1 - 2}` in `MvPolynomial (Fin 2) ℚ` is
maximal. -/
theorem isMaximal_span_X_zero_sub_one_X_one_sub_two_rat :
    (Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))).IsMaximal := by
  rw [span_X_zero_sub_one_X_one_sub_two_eq_vanishingIdeal_rat]
  infer_instance

/-- Over `ℚ`, the maximal ideal `Ideal.span {X 0 - 1, X 1 - 2}` in `MvPolynomial (Fin 2) ℚ` is not
principal. -/
theorem not_isPrincipal_span_X_zero_sub_one_X_one_sub_two_rat :
    ¬ (Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))).IsPrincipal := by
  rintro ⟨g, hg⟩
  have hg0 : eval ![1, 2] g = 0 := (mem_vanishingIdeal_singleton_iff _ _).mp <| by
    rw [← span_X_zero_sub_one_X_one_sub_two_eq_vanishingIdeal_rat, hg]
    exact Submodule.mem_span_singleton_self g
  obtain ⟨q₀, hq₀⟩ := Submodule.mem_span_singleton.mp
    (show X 0 - 1 ∈ MvPolynomial (Fin 2) ℚ ∙ g by rw [← hg]; exact Ideal.subset_span (by simp))
  obtain ⟨q₁, hq₁⟩ := Submodule.mem_span_singleton.mp
    (show X 1 - 2 ∈ MvPolynomial (Fin 2) ℚ ∙ g by rw [← hg]; exact Ideal.subset_span (by simp))
  have hd00 := congr_arg (fun f ↦ eval ![1, 2] (pderiv 0 f)) hq₀
  have hd01 := congr_arg (fun f ↦ eval ![1, 2] (pderiv 1 f)) hq₀
  have hd11 := congr_arg (fun f ↦ eval ![1, 2] (pderiv 1 f)) hq₁
  rw [← map_ofNat C 2] at hd11
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, smul_eq_mul, Derivation.leibniz,
    map_add, map_mul, hg0, zero_mul, add_zero, map_sub, pderiv_X, Pi.single_eq_same,
    Derivation.map_one_eq_zero, sub_zero, map_one, ne_eq, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, sub_self, map_zero, mul_eq_zero, derivation_C] at hd00 hd01 hd11
  have hq₀_ne : eval ![1, 2] q₀ ≠ 0 := left_ne_zero_of_mul (hd00.symm ▸ one_ne_zero)
  simp [hd01.resolve_left hq₀_ne] at hd11

/-- Over `ℚ`, the affine zero locus of `Ideal.span {X 0 - 1, X 1 - 2}` is `{![1, 2]}`. -/
theorem zeroLocus_span_X_zero_sub_one_X_one_sub_two_eq_singleton_rat :
    zeroLocus ℚ (Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))) = {![1, 2]} := by
  ext a
  rw [mem_zeroLocus_span_iff_forall_eval_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub,
    eval_X, map_one, map_ofNat, sub_eq_zero]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1], fun ha ↦ by simp [ha]⟩

/-- Over `ℚ`, the principal ideal `Ideal.span {(X 0 - 1) ^ 2 + (X 1 - 2) ^ 2}` cuts out the same
singleton zero locus `{![1, 2]}` as `Ideal.span {X 0 - 1, X 1 - 2}`. -/
theorem zeroLocus_span_sum_sq_X_sub_eq_singleton_rat :
    zeroLocus ℚ (Ideal.span ({(X 0 - 1) ^ 2 + (X 1 - 2) ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) =
      {![1, 2]} := by
  rw [← zeroLocus_span_X_zero_sub_one_X_one_sub_two_eq_singleton_rat]
  ext a
  rw [mem_zeroLocus_span_iff_forall_eval_eq_zero, mem_zeroLocus_span_iff_forall_eval_eq_zero,
    Set.forall_mem_singleton, ← bivariateHomogenize_X_sq_add_one_X_sub_rat,
    Polynomial.isMonicRootless_X_sq_add_one_rat.eval_bivariateHomogenize_eq_zero_iff]
  simp

/-- Over any algebraically closed field `K`, no polynomial in `Ideal.span {X 0, X 1}` generates an
ideal with the same `K`-zero locus as `Ideal.span {X 0, X 1}`. -/
theorem not_exists_mem_zeroLocus_span_singleton_eq_zeroLocus_span_X_zero_X_one
    {K : Type*} [Field K] [IsAlgClosed K] :
    ¬ ∃ p ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)),
      zeroLocus K (Ideal.span {p}) =
        zeroLocus K (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K))) := by
  rintro ⟨p, -, hp⟩
  refine not_isAnisotropic_of_isAlgClosed (by simp) p
    (isAnisotropic_of_forall_eval_eq_zero_iff fun a ↦ ?_)
  have hmem := Set.ext_iff.mp hp a
  rwa [mem_zeroLocus_span_iff_forall_eval_eq_zero, Set.forall_mem_singleton,
    zeroLocus_span_X_zero_X_one, Set.mem_singleton_iff] at hmem

end MvPolynomial
