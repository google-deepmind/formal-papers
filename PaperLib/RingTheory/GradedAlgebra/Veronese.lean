module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.GradedAlgebra.Veronese.Basic

/-!
# Veronese Subalgebras, Reynolds Retractions, and Re-Indexed Gradings

This module develops Veronese subalgebras, Reynolds operators and bimodule retractions, left-ideal
contraction, re-indexed Veronese gradings, iterated Veronese graded algebra equivalences,
integrality, ring-theoretic permanence, finite generation, and eventual generation in degree `1`
for internally `ℕ`-graded `R`-algebras (`A = ⨁ₙ 𝒜 n`):

1. **Veronese subalgebras (`GradedAlgebra.veroneseSubalgebra`)**: `A^{(d)}` for any `d : ℕ`,
   inclusion of `𝒜 0`, boundary laws at `d = 0` (`veroneseSubalgebraZeroAlgEquiv`) and `d = 1`,
   divisibility antitonicity, and homogeneity (`isHomogeneous_veroneseSubalgebra`).
2. **Reynolds operators, bimodule retractions, and ideal contraction**: `veroneseReynolds` and
   `veroneseRetract`, componentwise projection formulas, idempotence, bilateral `(A^{(d)}, A^{(d)})`
   Reynolds identities, and left-ideal contraction (`comap_span_image_veroneseSubalgebra`).
3. **Re-indexed Veronese gradings and iterated Veronese equivalence**: `veroneseGrading`,
   `SetLike.GradedMonoid`, internal `GradedAlgebra` structure (`d ≠ 0`), `veronesePieceLinearEquiv`,
   `veroneseGradeZeroAlgEquiv`, and `iteratedVeroneseGradedAlgEquiv`.
4. **Integrality, permanence, finite type, and eventual degree-one generation**: integrality of `A`
   over `veroneseSubalgebra 𝒜 d` (`d ≠ 0`), descent of `IsNoetherianRing` (including noncommutative
   graded rings), `IsReduced`, `NoZeroDivisors`, `IsDomain`, and `IsIntegrallyClosed` (plus `𝒜 0`),
   finite generation over `veroneseGrading 𝒜 d 0`, and eventual generation in degree `1`
   (`exists_veroneseGrading_pow_and_adjoin_grade_one`).
5. **Explicit `[Nontrivial]` witnesses on `ℚ[X]`**: strict chain
   `⊥ < veroneseSubalgebra (Polynomial.monomialSubmodule ℚ) 2 < ⊤`.

## Main declarations

- `GradedAlgebra.veroneseSubalgebra`, `GradedAlgebra.veroneseSubalgebraZeroAlgEquiv`,
  `GradedAlgebra.veroneseSubalgebra_zero`, `GradedAlgebra.veroneseSubalgebra_one`,
  `GradedAlgebra.veroneseSubalgebra_anti_of_dvd`, `GradedAlgebra.isHomogeneous_veroneseSubalgebra`,
  `GradedAlgebra.toSubmodule_veroneseSubalgebra`, `GradedAlgebra.pow_mem_veroneseSubalgebra_of_mem`,
  `GradedAlgebra.decompose_eq_zero_of_not_dvd`, `GradedAlgebra.veronesePow`.
- `GradedAlgebra.veroneseReynolds`, `GradedAlgebra.veroneseRetract`,
  `GradedAlgebra.veroneseRetract_mul_left`, `GradedAlgebra.veroneseRetract_mul_right`,
  `GradedAlgebra.comap_span_image_veroneseSubalgebra`, `GradedAlgebra.comap_map_veroneseSubalgebra`.
- `GradedAlgebra.veroneseGrading`, `GradedAlgebra.isInternal_veroneseGrading`,
  `GradedAlgebra.gradedAlgebraVeroneseGrading`, `GradedAlgebra.instGradedAlgebraVeroneseGrading`,
  `GradedAlgebra.veronesePieceLinearEquiv`, `GradedAlgebra.veroneseGradeZeroAlgEquiv`,
  `GradedAlgebra.veroneseOneLinearEquiv`, `GradedAlgebra.veronesePow_mem_veroneseGrading`,
  `GradedAlgebra.iteratedVeroneseGradedAlgEquiv`.
- `GradedAlgebra.isIntegral_of_veroneseSubalgebra`,
  `GradedAlgebra.instIsIntegralVeroneseSubalgebra`,
  `GradedAlgebra.instIsNoetherianRingVeroneseSubalgebra`,
  `GradedAlgebra.instIsIntegrallyClosedVeroneseSubalgebra`,
  `GradedAlgebra.instIsIntegrallyClosedGradeZero`, `GradedAlgebra.finiteType_veroneseSubalgebra`,
  `GradedAlgebra.instFiniteTypeVeroneseSubalgebra`,
  `GradedAlgebra.exists_veroneseGrading_pow_and_adjoin_grade_one`.
- `Polynomial.veroneseSubalgebra_two_monomialSubmodule_rat_strict_between`.

## References

* N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin, 1989
  (ISBN 3-540-19371-5).
* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1998 (DOI 10.1017/cbo9780511608681).
* W. Bruns, A. Conca, and T. Römer, *Koszul homology and syzygies of Veronese subalgebras*,
  Math. Ann. (2010) (DOI 10.1007/s00208-010-0616-1).
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. I. Le langage des schémas*,
  Grundlehren der mathematischen Wissenschaften 166, Springer-Verlag, Berlin, 1971
  (ISBN 978-3-540-05113-8).
-/

public section

open DirectSum

namespace GradedAlgebra

/-! ### Veronese subalgebras, boundary laws, antitonicity, and homogeneity -/

section VeroneseSubalgebra
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The `d`-th Veronese subalgebra `A^{(d)}` of an internally `ℕ`-graded `R`-algebra `A`,
consisting of all elements whose homogeneous projections vanish outside multiples of `d`. -/
@[expose] def veroneseSubalgebra (d : ℕ) : Subalgebra R A where
  carrier := {x : A | ∀ n : ℕ, ¬ d ∣ n → proj 𝒜 n x = 0}
  mul_mem' {x y} hx hy n hdn := by
    rw [proj_apply, decompose_mul, coe_mul_apply_eq_sum_antidiagonal]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases hd1 : d ∣ ij.1
    · have hd2 : ¬ d ∣ ij.2 := fun h2 ↦ hdn (hij ▸ dvd_add hd1 h2)
      rw [← proj_apply 𝒜 ij.2 y, hy ij.2 hd2, mul_zero]
    · rw [← proj_apply 𝒜 ij.1 x, hx ij.1 hd1, zero_mul]
  one_mem' n hdn := by
    rw [proj_apply, decompose_of_mem_ne 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))]
    rintro rfl; exact hdn (dvd_zero d)
  add_mem' {x y} hx hy n hdn := by rw [map_add, hx n hdn, hy n hdn, add_zero]
  zero_mem' n _ := map_zero (proj 𝒜 n)
  algebraMap_mem' r n hdn := by
    rw [proj_apply, decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r)]
    rintro rfl; exact hdn (dvd_zero d)

/-- Definitional carrier description of `GradedAlgebra.veroneseSubalgebra`. -/
theorem veroneseSubalgebra_def (d : ℕ) :
    (veroneseSubalgebra 𝒜 d : Set A) = {x : A | ∀ n : ℕ, ¬ d ∣ n → proj 𝒜 n x = 0} := rfl

/-- Membership characterization for `GradedAlgebra.veroneseSubalgebra 𝒜 d`. -/
@[grind =] theorem mem_veroneseSubalgebra_iff {d : ℕ} {x : A} :
    x ∈ veroneseSubalgebra 𝒜 d ↔ ∀ i : ℕ, ¬ d ∣ i → (decompose 𝒜 x i : A) = 0 := Iff.rfl

variable {𝒜} in
/-- Every homogeneous element `x ∈ 𝒜 n` whose degree `n` is divisible by `d` belongs to
`veroneseSubalgebra 𝒜 d`. -/
theorem mem_veroneseSubalgebra_of_mem {d n : ℕ} {x : A} (hdn : d ∣ n) (hx : x ∈ 𝒜 n) :
    x ∈ veroneseSubalgebra 𝒜 d := fun k hdk ↦ by
  rw [proj_apply, decompose_of_mem_ne 𝒜 hx]
  rintro rfl; exact hdk hdn

/-- Any homogeneous element of degree `n * d` belongs to `veroneseSubalgebra 𝒜 d`. -/
theorem mem_veroneseSubalgebra_of_mem_mul {d n : ℕ} {a : A} (ha : a ∈ 𝒜 (n * d)) :
    a ∈ veroneseSubalgebra 𝒜 d :=
  mem_veroneseSubalgebra_of_mem (dvd_mul_left d n) ha

/-- The degree-zero subalgebra `SetLike.GradeZero.subalgebra 𝒜` is contained in every Veronese
subalgebra `veroneseSubalgebra 𝒜 d`. -/
theorem gradeZero_le_veroneseSubalgebra (d : ℕ) :
    SetLike.GradeZero.subalgebra 𝒜 ≤ veroneseSubalgebra 𝒜 d :=
  fun _ hx ↦ mem_veroneseSubalgebra_of_mem (dvd_zero d) hx

/-- Every element of `𝒜 0` belongs to `veroneseSubalgebra 𝒜 d`. -/
theorem mem_veroneseSubalgebra_of_mem_zero {d : ℕ} {x : A} (hx : x ∈ 𝒜 0) :
    x ∈ veroneseSubalgebra 𝒜 d := gradeZero_le_veroneseSubalgebra 𝒜 d hx

/-- At `d = 0`, `veroneseSubalgebra 𝒜 0` coincides as a set with `𝒜 0`. -/
@[simp] theorem veroneseSubalgebra_zero : (veroneseSubalgebra 𝒜 0 : Set A) = (𝒜 0 : Set A) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_veroneseSubalgebra_of_mem_zero 𝒜 hx⟩
  classical
  have h0 : x = (decompose 𝒜 x 0 : A) := by
    let s : Finset ℕ := (decompose 𝒜 x).support
    have hs : x = ∑ n ∈ s, (decompose 𝒜 x n : A) := (sum_support_decompose 𝒜 x).symm
    have hsingle : (∑ n ∈ s, (decompose 𝒜 x n : A)) = (decompose 𝒜 x 0 : A) := by
      refine Finset.sum_eq_single (a := 0) (fun n _ hn0 ↦ ?_) fun hnot ↦ ?_
      · exact hx n (by simpa only [zero_dvd_iff] using hn0)
      · rw [DFinsupp.mem_support_iff, not_not] at hnot
        rw [hnot, ZeroMemClass.coe_zero]
    exact hs.trans hsingle
  exact h0 ▸ (decompose 𝒜 x 0).property

/-- At `d = 0`, `veroneseSubalgebra 𝒜 0` equals `SetLike.GradeZero.subalgebra 𝒜`. -/
theorem veroneseSubalgebra_zero_eq_gradeZero :
    veroneseSubalgebra 𝒜 0 = SetLike.GradeZero.subalgebra 𝒜 :=
  SetLike.ext'_iff.mpr (veroneseSubalgebra_zero 𝒜)

/-- Canonical `R`-algebra isomorphism `↥(𝒜 0) ≃ₐ[R] veroneseSubalgebra 𝒜 0`. -/
@[expose] def veroneseSubalgebraZeroAlgEquiv : ↥(𝒜 0) ≃ₐ[R] veroneseSubalgebra 𝒜 0 :=
  Subalgebra.equivOfEq (SetLike.GradeZero.subalgebra 𝒜) (veroneseSubalgebra 𝒜 0)
    (veroneseSubalgebra_zero_eq_gradeZero 𝒜).symm

/-- Unfolding lemma for `GradedAlgebra.veroneseSubalgebraZeroAlgEquiv`. -/
theorem veroneseSubalgebraZeroAlgEquiv_def : veroneseSubalgebraZeroAlgEquiv 𝒜 =
    Subalgebra.equivOfEq (SetLike.GradeZero.subalgebra 𝒜) (veroneseSubalgebra 𝒜 0)
      (veroneseSubalgebra_zero_eq_gradeZero 𝒜).symm := rfl

/-- Coercing `veroneseSubalgebraZeroAlgEquiv 𝒜 x` to `A` leaves `x` unchanged. -/
@[simp, grind =]
theorem coe_veroneseSubalgebraZeroAlgEquiv_apply (x : ↥(𝒜 0)) :
    (veroneseSubalgebraZeroAlgEquiv 𝒜 x : A) = x := rfl

/-- Coercing `(veroneseSubalgebraZeroAlgEquiv 𝒜).symm y` to `A` leaves `y` unchanged. -/
@[simp, grind =] theorem coe_veroneseSubalgebraZeroAlgEquiv_symm_apply
    (y : veroneseSubalgebra 𝒜 0) :
    ((veroneseSubalgebraZeroAlgEquiv 𝒜).symm y : A) = y := rfl

/-- At `d = 1`, `veroneseSubalgebra 𝒜 1` is the entire algebra `⊤`. -/
@[simp] theorem veroneseSubalgebra_one : veroneseSubalgebra 𝒜 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ h1 ↦ absurd (one_dvd _) h1

variable {𝒜} in
/-- Divisibility antitonicity: if `d₁ ∣ d₂`, then
`veroneseSubalgebra 𝒜 d₂ ≤ veroneseSubalgebra 𝒜 d₁`. -/
theorem veroneseSubalgebra_anti_of_dvd {d₁ d₂ : ℕ} (hd : d₁ ∣ d₂) :
    veroneseSubalgebra 𝒜 d₂ ≤ veroneseSubalgebra 𝒜 d₁ :=
  fun _ hx n hdn₁ ↦ hx n fun hdn₂ ↦ hdn₁ (hd.trans hdn₂)

/-- Every Veronese subalgebra `veroneseSubalgebra 𝒜 d` is homogeneous with respect to `𝒜`. -/
theorem isHomogeneous_veroneseSubalgebra (d : ℕ) :
    SetLike.IsHomogeneous 𝒜 (veroneseSubalgebra 𝒜 d) := by
  intro k x hx
  by_cases hdk : d ∣ k
  · exact mem_veroneseSubalgebra_of_mem hdk (decompose 𝒜 x k).property
  · have hzero : (decompose 𝒜 x k : A) = 0 := hx k hdk
    exact hzero ▸ (veroneseSubalgebra 𝒜 d).zero_mem

/-- The underlying `R`-submodule of `veroneseSubalgebra 𝒜 d` is `⨆ m : ℕ, 𝒜 (m * d)`. -/
@[simp] theorem toSubmodule_veroneseSubalgebra (d : ℕ) :
    Subalgebra.toSubmodule (veroneseSubalgebra 𝒜 d) = ⨆ m : ℕ, 𝒜 (m * d) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (iSup_le fun m _ hx ↦ mem_veroneseSubalgebra_of_mem_mul 𝒜 hx)
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine sum_mem fun n _ ↦ ?_
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    exact Submodule.mem_iSup_of_mem (p := fun m ↦ 𝒜 (m * d)) m
      (mul_comm d m ▸ (decompose 𝒜 x (d * m)).property)
  · rw [(mem_veroneseSubalgebra_iff 𝒜).mp hx n hdn]
    exact zero_mem _

/-- For `x ∈ 𝒜 k`, the `d`-th power `x ^ d` belongs to `veroneseSubalgebra 𝒜 d`. -/
theorem pow_mem_veroneseSubalgebra_of_mem (d : ℕ) {k : ℕ} {x : A} (hx : x ∈ 𝒜 k) :
    x ^ d ∈ veroneseSubalgebra 𝒜 d :=
  mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := k)
    (by simpa [mul_comm] using SetLike.pow_mem_graded d hx)

/-- Elements of `veroneseSubalgebra 𝒜 d` have zero homogeneous projection outside multiples of
`d`. -/
theorem decompose_eq_zero_of_not_dvd {d n : ℕ} {x : A}
    (hx : x ∈ veroneseSubalgebra 𝒜 d) (hdvd : ¬ d ∣ n) : decompose 𝒜 x n = 0 :=
  Subtype.ext ((mem_veroneseSubalgebra_iff 𝒜).mp hx n hdvd)

/-- The `d`-th power `f ^ d` of `f ∈ 𝒜 k` bundled in `veroneseSubalgebra 𝒜 d`. -/
@[expose] def veronesePow (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    veroneseSubalgebra 𝒜 d :=
  ⟨f ^ d, pow_mem_veroneseSubalgebra_of_mem 𝒜 d hf⟩

/-- Coercion of `veronesePow 𝒜 d hf` to `A` equals `f ^ d`. -/
@[simp, grind =] theorem coe_veronesePow (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    (veronesePow 𝒜 d hf : A) = f ^ d := rfl

end VeroneseSubalgebra

/-! ### Reynolds operator, bundled retraction, bilateral bimodule laws, and ideal contraction -/

section VeroneseReynolds
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The `d`-th Veronese Reynolds operator `ρ_d : A →ₗ[R] A`, summing the homogeneous components
of degree divisible by `d`. -/
@[expose] noncomputable def veroneseReynolds (d : ℕ) : A →ₗ[R] A :=
  (DirectSum.toModule R ℕ A fun n ↦
    if d ∣ n then (𝒜 n).subtype else 0).comp (decomposeLinearEquiv 𝒜).toLinearMap

/-- Unfolding lemma for `GradedAlgebra.veroneseReynolds`. -/
theorem veroneseReynolds_def (d : ℕ) : veroneseReynolds 𝒜 d =
    (DirectSum.toModule R ℕ A fun n ↦ if d ∣ n then (𝒜 n).subtype else 0).comp
      (decomposeLinearEquiv 𝒜).toLinearMap := rfl

/-- Explicit finite-support sum formula for `veroneseReynolds 𝒜 d x` matching
`∑_{n ∈ supp(x), d ∣ n} proj 𝒜 n x`. -/
theorem veroneseReynolds_apply_eq_sum (d : ℕ) [∀ (i : ℕ) (x : 𝒜 i), Decidable (x ≠ 0)] (x : A) :
    veroneseReynolds 𝒜 d x = ∑ n ∈ (decompose 𝒜 x).support with d ∣ n, proj 𝒜 n x := by
  let s : Finset ℕ := (decompose 𝒜 x).support
  let φ : (⨁ n : ℕ, 𝒜 n) →ₗ[R] A :=
    DirectSum.toModule R ℕ A fun n ↦ if d ∣ n then (𝒜 n).subtype else 0
  have h1 : veroneseReynolds 𝒜 d x = φ (decompose 𝒜 x) := rfl
  have hof : φ (decompose 𝒜 x) =
      ∑ n ∈ s, φ (DirectSum.of (fun i ↦ 𝒜 i) n (decompose 𝒜 x n)) := by
    conv_lhs => rw [← sum_support_of (decompose 𝒜 x)]
    exact map_sum φ _ s
  have hfilt : (∑ n ∈ s with d ∣ n, proj 𝒜 n x) =
      ∑ n ∈ s, if d ∣ n then proj 𝒜 n x else 0 := Finset.sum_filter _ _
  rw [h1, hof, hfilt]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [φ]
  rw [← DirectSum.lof_eq_of R, toModule_lof]
  split_ifs <;> rfl

/-- Evaluating `veroneseReynolds 𝒜 d` on `x ∈ 𝒜 n` yields `x` if `d ∣ n` and `0` otherwise. -/
theorem veroneseReynolds_apply_of_mem (d : ℕ) {n : ℕ} {x : A} (hx : x ∈ 𝒜 n) :
    veroneseReynolds 𝒜 d x = if d ∣ n then x else 0 := by
  have h1 : veroneseReynolds 𝒜 d x =
      DirectSum.toModule R ℕ A (fun k ↦ if d ∣ k then (𝒜 k).subtype else 0) (decompose 𝒜 x) := rfl
  rw [h1, decompose_of_mem 𝒜 hx, ← DirectSum.lof_eq_of R, toModule_lof]
  split_ifs <;> rfl

/-- Homogeneous components of `veroneseReynolds 𝒜 d x`: `proj 𝒜 n` equals `proj 𝒜 n x` when `d ∣ n`
and `0` otherwise. -/
@[grind =] theorem proj_veroneseReynolds (d n : ℕ) (x : A) :
    proj 𝒜 n (veroneseReynolds 𝒜 d x) = if d ∣ n then proj 𝒜 n x else 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous k y =>
    rw [veroneseReynolds_apply_of_mem 𝒜 d y.property]
    by_cases hkn : k = n
    · subst hkn; split_ifs <;> simp
    · have hy0 : proj 𝒜 n y.val = 0 := by rw [proj_apply, decompose_of_mem_ne 𝒜 y.property hkn]
      split_ifs <;> simp [hy0]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; split_ifs <;> simp

/-- Direct-sum decomposition of `veroneseReynolds 𝒜 d x` retains components with `d ∣ n` and zeros
all others. -/
@[simp, grind =] theorem coe_decompose_veroneseReynolds (d n : ℕ) (x : A) :
    (decompose 𝒜 (veroneseReynolds 𝒜 d x) n : A) =
      if d ∣ n then (decompose 𝒜 x n : A) else 0 :=
  proj_veroneseReynolds 𝒜 d n x

/-- Every image `veroneseReynolds 𝒜 d x` belongs to `veroneseSubalgebra 𝒜 d`. -/
theorem veroneseReynolds_mem (d : ℕ) (x : A) : veroneseReynolds 𝒜 d x ∈ veroneseSubalgebra 𝒜 d :=
  fun n hdn ↦ by rw [proj_veroneseReynolds, ite_eq_right_iff.mpr fun h ↦ absurd h hdn]

/-- `veroneseReynolds 𝒜 d` fixes every element of `veroneseSubalgebra 𝒜 d`. -/
theorem veroneseReynolds_eq_self_of_mem {d : ℕ} {y : A} (hy : y ∈ veroneseSubalgebra 𝒜 d) :
    veroneseReynolds 𝒜 d y = y := by
  apply (decompose 𝒜).injective; ext n
  change proj 𝒜 n (veroneseReynolds 𝒜 d y) = proj 𝒜 n y
  rw [proj_veroneseReynolds]; split_ifs with hdn; exacts [rfl, (hy n hdn).symm]

/-- Idempotence `ρ_d (ρ_d x) = ρ_d x` of the Veronese Reynolds operator. -/
@[simp, grind =] theorem veroneseReynolds_idem (d : ℕ) (x : A) :
    veroneseReynolds 𝒜 d (veroneseReynolds 𝒜 d x) = veroneseReynolds 𝒜 d x :=
  veroneseReynolds_eq_self_of_mem 𝒜 (veroneseReynolds_mem 𝒜 d x)

/-- Idempotence `veroneseReynolds 𝒜 d ∘ₗ veroneseReynolds 𝒜 d = veroneseReynolds 𝒜 d`. -/
@[simp] theorem veroneseReynolds_comp_self (d : ℕ) :
    (veroneseReynolds 𝒜 d).comp (veroneseReynolds 𝒜 d) = veroneseReynolds 𝒜 d :=
  LinearMap.ext (veroneseReynolds_idem 𝒜 d)

/-- The bundled `R`-linear Veronese Reynolds retraction `ρ̃_d : A →ₗ[R] veroneseSubalgebra 𝒜 d`. -/
@[expose] noncomputable def veroneseRetract (d : ℕ) : A →ₗ[R] veroneseSubalgebra 𝒜 d :=
  (veroneseReynolds 𝒜 d).codRestrict (veroneseSubalgebra 𝒜 d).toSubmodule
    (veroneseReynolds_mem 𝒜 d)

/-- Unfolding lemma for `GradedAlgebra.veroneseRetract`. -/
theorem veroneseRetract_def (d : ℕ) : veroneseRetract 𝒜 d =
    (veroneseReynolds 𝒜 d).codRestrict (veroneseSubalgebra 𝒜 d).toSubmodule
      (veroneseReynolds_mem 𝒜 d) := rfl

/-- Coercing `veroneseRetract 𝒜 d x` to `A` equals `veroneseReynolds 𝒜 d x`. -/
@[simp, grind =] theorem coe_veroneseRetract_apply (d : ℕ) (x : A) :
    (veroneseRetract 𝒜 d x : A) = veroneseReynolds 𝒜 d x := rfl

/-- `veroneseRetract 𝒜 d` is a left inverse to `(veroneseSubalgebra 𝒜 d).val`. -/
@[simp, grind =] theorem veroneseRetract_val (d : ℕ) (y : veroneseSubalgebra 𝒜 d) :
    veroneseRetract 𝒜 d (y : A) = y :=
  Subtype.ext (veroneseReynolds_eq_self_of_mem 𝒜 y.property)

/-- `veroneseRetract 𝒜 d` composed with `(veroneseSubalgebra 𝒜 d).val.toLinearMap` is `id`. -/
@[simp] theorem veroneseRetract_comp_val (d : ℕ) :
    (veroneseRetract 𝒜 d).comp (veroneseSubalgebra 𝒜 d).val.toLinearMap = LinearMap.id :=
  LinearMap.ext (veroneseRetract_val 𝒜 d)

/-- `veroneseRetract 𝒜 d` is surjective. -/
theorem veroneseRetract_surjective (d : ℕ) : Function.Surjective (veroneseRetract 𝒜 d) :=
  fun y ↦ ⟨y.val, veroneseRetract_val 𝒜 d y⟩

/-- Left `A^{(d)}`-linearity of `veroneseReynolds 𝒜 d`: for `y ∈ veroneseSubalgebra 𝒜 d` and
`x : A`, `veroneseReynolds 𝒜 d (y * x) = y * veroneseReynolds 𝒜 d x`. -/
theorem veroneseReynolds_mul_left {d : ℕ} {y : A} (hy : y ∈ veroneseSubalgebra 𝒜 d) (x : A) :
    veroneseReynolds 𝒜 d (y * x) = y * veroneseReynolds 𝒜 d x := by
  classical
  rw [← sum_support_decompose 𝒜 y, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hdi : d ∣ i
  · induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous j z =>
      have hmul : (decompose 𝒜 y i : A) * z.val ∈ 𝒜 (i + j) :=
        SetLike.GradedMul.mul_mem (decompose 𝒜 y i).property z.property
      rw [veroneseReynolds_apply_of_mem 𝒜 d hmul, veroneseReynolds_apply_of_mem 𝒜 d z.property]
      have hd_iff : d ∣ (i + j) ↔ d ∣ j := Nat.dvd_add_right hdi
      by_cases hdj : d ∣ j <;> simp [hdj, hd_iff.mpr, hd_iff]
    | add x₁ x₂ hx₁ hx₂ => rw [mul_add, map_add, hx₁, hx₂, map_add, mul_add]
  · have h0 : (decompose 𝒜 y i : A) = 0 := hy i hdi
    rw [h0, zero_mul, map_zero, zero_mul]

/-- Right `A^{(d)}`-linearity of `veroneseReynolds 𝒜 d`: for `x : A` and
`y ∈ veroneseSubalgebra 𝒜 d`, `veroneseReynolds 𝒜 d (x * y) = veroneseReynolds 𝒜 d x * y`. -/
theorem veroneseReynolds_mul_right (x : A) {d : ℕ} {y : A} (hy : y ∈ veroneseSubalgebra 𝒜 d) :
    veroneseReynolds 𝒜 d (x * y) = veroneseReynolds 𝒜 d x * y := by
  classical
  rw [← sum_support_decompose 𝒜 y, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hdj : d ∣ j
  · induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i z =>
      have hmul : z.val * (decompose 𝒜 y j : A) ∈ 𝒜 (i + j) :=
        SetLike.GradedMul.mul_mem z.property (decompose 𝒜 y j).property
      rw [veroneseReynolds_apply_of_mem 𝒜 d hmul, veroneseReynolds_apply_of_mem 𝒜 d z.property]
      have hd_iff : d ∣ (i + j) ↔ d ∣ i := Nat.dvd_add_left hdj
      by_cases hdi : d ∣ i <;> simp [hdi, hd_iff]
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
  · have h0 : (decompose 𝒜 y j : A) = 0 := hy j hdj
    rw [h0, mul_zero, map_zero, mul_zero]

/-- Left `A^{(d)}`-module Reynolds identity for the bundled retraction `veroneseRetract 𝒜 d`. -/
@[simp, grind =] theorem veroneseRetract_mul_left (d : ℕ) (y : veroneseSubalgebra 𝒜 d) (x : A) :
    veroneseRetract 𝒜 d ((y : A) * x) = y * veroneseRetract 𝒜 d x :=
  Subtype.ext (veroneseReynolds_mul_left 𝒜 y.property x)

/-- Right `A^{(d)}`-module Reynolds identity for the bundled retraction `veroneseRetract 𝒜 d`. -/
@[simp, grind =] theorem veroneseRetract_mul_right (d : ℕ) (x : A) (y : veroneseSubalgebra 𝒜 d) :
    veroneseRetract 𝒜 d (x * (y : A)) = veroneseRetract 𝒜 d x * y :=
  Subtype.ext (veroneseReynolds_mul_right 𝒜 x y.property)

/-- **Left-ideal contraction for Veronese subalgebras**: for every left ideal
`J : Ideal (veroneseSubalgebra 𝒜 d)`, contracting the extended left ideal
`Ideal.span (Subtype.val '' J)` back along `(veroneseSubalgebra 𝒜 d).val` recovers `J`. -/
@[simp] theorem comap_span_image_veroneseSubalgebra (d : ℕ) (J : Ideal (veroneseSubalgebra 𝒜 d)) :
    (Ideal.span (Subtype.val '' (J : Set (veroneseSubalgebra 𝒜 d)))).comap
      ((veroneseSubalgebra 𝒜 d).val : veroneseSubalgebra 𝒜 d →+* A) = J := by
  refine le_antisymm (fun w hw ↦ ?_)
    (fun w hw ↦ Ideal.subset_span ⟨w, hw, rfl⟩)
  rw [Ideal.mem_comap] at hw
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.mp hw
  have hw_eq : w = ∑ i, veroneseRetract 𝒜 d (c i * (g i).val) := by
    rw [← veroneseRetract_val 𝒜 d w, ← map_sum]
    exact congrArg (veroneseRetract 𝒜 d) hcg.symm
  rw [hw_eq]; refine J.sum_mem fun i _ ↦ ?_
  rcases (g i).property with ⟨u, hu, hgu⟩
  rw [← hgu]
  rw [veroneseRetract_mul_right]; exact J.mul_mem_left (veroneseRetract 𝒜 d (c i)) hu

/-- Ideal extension-contraction equality `(J.map f).comap f = J` along
`((veroneseSubalgebra 𝒜 d).val : veroneseSubalgebra 𝒜 d →+* A)`. -/
@[simp] theorem comap_map_val_veroneseSubalgebra (d : ℕ) (J : Ideal (veroneseSubalgebra 𝒜 d)) :
    (J.map ((veroneseSubalgebra 𝒜 d).val : veroneseSubalgebra 𝒜 d →+* A)).comap
      ((veroneseSubalgebra 𝒜 d).val : veroneseSubalgebra 𝒜 d →+* A) = J :=
  comap_span_image_veroneseSubalgebra 𝒜 d J

end VeroneseReynolds

section CommSemiringIdealContraction
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Over a commutative graded `R`-algebra `A`, extending any ideal `J` of `veroneseSubalgebra 𝒜 d`
along `algebraMap (veroneseSubalgebra 𝒜 d) A` and contracting back recovers `J`. -/
@[simp] theorem comap_map_veroneseSubalgebra (d : ℕ) (J : Ideal (veroneseSubalgebra 𝒜 d)) :
    (J.map (algebraMap (veroneseSubalgebra 𝒜 d) A)).comap
      (algebraMap (veroneseSubalgebra 𝒜 d) A) = J :=
  comap_map_val_veroneseSubalgebra 𝒜 d J

end CommSemiringIdealContraction

/-! ### Re-indexed Veronese gradings and iterated Veronese graded equivalence -/

section VeroneseGrading
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The re-indexed `d`-th Veronese grading on `veroneseSubalgebra 𝒜 d`, whose `m`-th submodule
consists of elements `x ∈ veroneseSubalgebra 𝒜 d` with `(x : A) ∈ 𝒜 (m * d)`. -/
@[expose] def veroneseGrading (d m : ℕ) : Submodule R (veroneseSubalgebra 𝒜 d) :=
  (𝒜 (m * d)).comap (veroneseSubalgebra 𝒜 d).val.toLinearMap

/-- Unfolding lemma for `GradedAlgebra.veroneseGrading`. -/
theorem veroneseGrading_def (d m : ℕ) :
    veroneseGrading 𝒜 d m = (𝒜 (m * d)).comap (veroneseSubalgebra 𝒜 d).val.toLinearMap := rfl

variable {𝒜} in
/-- An element `x : veroneseSubalgebra 𝒜 d` lies in `veroneseGrading 𝒜 d m` if and only if
`(x : A) ∈ 𝒜 (m * d)`. -/
@[simp, grind =] theorem mem_veroneseGrading_iff {d m : ℕ} {x : veroneseSubalgebra 𝒜 d} :
    x ∈ veroneseGrading 𝒜 d m ↔ (x : A) ∈ 𝒜 (m * d) := Iff.rfl

/-- For `f ∈ 𝒜 k`, `veronesePow 𝒜 d hf` has rescaled degree `k` in
`veroneseGrading 𝒜 d`. -/
theorem veronesePow_mem_veroneseGrading (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    veronesePow 𝒜 d hf ∈ veroneseGrading 𝒜 d k := by
  rw [mem_veroneseGrading_iff, coe_veronesePow]
  simpa [mul_comm] using SetLike.pow_mem_graded d hf

/-- Multiplicative `SetLike.GradedMonoid` structure on `veroneseGrading 𝒜 d` for any `d : ℕ`. -/
@[expose] instance instGradedMonoidVeroneseGrading (d : ℕ) :
    SetLike.GradedMonoid (veroneseGrading 𝒜 d) where
  one_mem := Eq.mp (congrArg ((1 : A) ∈ 𝒜 ·) (Nat.zero_mul d).symm)
    (SetLike.GradedOne.one_mem (A := 𝒜))
  mul_mem i j x y hx hy := Eq.mp (congrArg ((x * y : A) ∈ 𝒜 ·) (add_mul i j d).symm)
    (SetLike.GradedMul.mul_mem (A := 𝒜) hx hy)

/-- Canonical `R`-linear equivalence `veroneseGrading 𝒜 d m ≃ₗ[R] ↥(𝒜 (m * d))` induced by the
subalgebra inclusion `(veroneseSubalgebra 𝒜 d).val` (valid for every `d, m : ℕ`). -/
@[expose] def veronesePieceLinearEquiv (d m : ℕ) :
    veroneseGrading 𝒜 d m ≃ₗ[R] ↥(𝒜 (m * d)) where
  toFun x := ⟨(x.val : A), x.property⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun y := ⟨⟨y.val, mem_veroneseSubalgebra_of_mem (dvd_mul_left d m) y.property⟩, y.property⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Unfolding lemma for `GradedAlgebra.veronesePieceLinearEquiv`. -/
theorem veronesePieceLinearEquiv_def (d m : ℕ) :
    veronesePieceLinearEquiv 𝒜 d m =
      { toFun := fun x ↦ ⟨(x.val : A), x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
          fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.val, mem_veroneseSubalgebra_of_mem
            (dvd_mul_left d m) y.property⟩, y.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl

/-- Coercing `veronesePieceLinearEquiv 𝒜 d m x` to `A` gives `(x.1 : A)`. -/
@[simp, grind =] theorem coe_veronesePieceLinearEquiv_apply (d m : ℕ) (x : veroneseGrading 𝒜 d m) :
    (veronesePieceLinearEquiv 𝒜 d m x : A) = (x.val : A) := rfl

/-- Coercing `(veronesePieceLinearEquiv 𝒜 d m).symm y` to `A` gives `(y : A)`. -/
@[simp, grind =] theorem coe_veronesePieceLinearEquiv_symm_apply (d m : ℕ) (y : ↥(𝒜 (m * d))) :
    (((veronesePieceLinearEquiv 𝒜 d m).symm y : veroneseGrading 𝒜 d m) : A) = (y : A) := rfl

/-- Canonical `R`-algebra isomorphism `veroneseGrading 𝒜 d 0 ≃ₐ[R] ↥(𝒜 0)` on degree-zero
subalgebras (valid for every `d : ℕ`). -/
@[expose] def veroneseGradeZeroAlgEquiv (d : ℕ) :
    veroneseGrading 𝒜 d 0 ≃ₐ[R] ↥(𝒜 0) where
  toFun x := ⟨(x.val : A), Eq.mp (congrArg ((x.val : A) ∈ 𝒜 ·) (Nat.zero_mul d)) x.property⟩
  invFun y := ⟨⟨y.val, mem_veroneseSubalgebra_of_mem_zero 𝒜 y.property⟩,
    Eq.mp (congrArg ((y : A) ∈ 𝒜 ·) (Nat.zero_mul d).symm) y.property⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Unfolding lemma for `GradedAlgebra.veroneseGradeZeroAlgEquiv`. -/
theorem veroneseGradeZeroAlgEquiv_def (d : ℕ) :
    veroneseGradeZeroAlgEquiv 𝒜 d =
      { toFun := fun x ↦ ⟨(x.val : A), Eq.mp (congrArg ((x.val : A) ∈ 𝒜 ·)
          (Nat.zero_mul d)) x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, mem_veroneseSubalgebra_of_mem_zero 𝒜 y.property⟩,
          Eq.mp (congrArg ((y : A) ∈ 𝒜 ·) (Nat.zero_mul d).symm) y.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

/-- Coercing `veroneseGradeZeroAlgEquiv 𝒜 d x` to `A` gives `(x.1 : A)`. -/
@[simp, grind =] theorem coe_veroneseGradeZeroAlgEquiv_apply (d : ℕ) (x : veroneseGrading 𝒜 d 0) :
    (veroneseGradeZeroAlgEquiv 𝒜 d x : A) = (x.val : A) := rfl

/-- Coercing `(veroneseGradeZeroAlgEquiv 𝒜 d).symm y` to `A` gives `(y : A)`. -/
@[simp, grind =] theorem coe_veroneseGradeZeroAlgEquiv_symm_apply (d : ℕ) (y : ↥(𝒜 0)) :
    (((veroneseGradeZeroAlgEquiv 𝒜 d).symm y : veroneseGrading 𝒜 d 0) : A) = (y : A) := rfl

/-- Canonical `R`-linear isomorphism `veroneseGrading 𝒜 d 1 ≃ₗ[R] ↥(𝒜 d)` in reindexed
degree one. -/
@[expose] def veroneseOneLinearEquiv (d : ℕ) :
    veroneseGrading 𝒜 d 1 ≃ₗ[R] ↥(𝒜 d) where
  toFun y := ⟨(y.val : A), Eq.mp (congrArg ((y.val : A) ∈ 𝒜 ·) (one_mul d)) y.property⟩
  invFun z :=
    ⟨⟨(z : A), mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := 1)
        (Eq.mp (congrArg ((z : A) ∈ 𝒜 ·) (one_mul d).symm) z.property)⟩,
      Eq.mp (congrArg ((z : A) ∈ 𝒜 ·) (one_mul d).symm) z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercing `veroneseOneLinearEquiv 𝒜 d y` to `A` gives `(y.1 : A)`. -/
@[simp, grind =] theorem coe_veroneseOneLinearEquiv_apply (d : ℕ)
    (y : veroneseGrading 𝒜 d 1) :
    (veroneseOneLinearEquiv 𝒜 d y : A) = (y.val : A) := rfl

/-- Coercing `(veroneseOneLinearEquiv 𝒜 d).symm z` to `A` gives `(z : A)`. -/
@[simp, grind =] theorem coe_veroneseOneLinearEquiv_symm_apply (d : ℕ) (z : ↥(𝒜 d)) :
    (((veroneseOneLinearEquiv 𝒜 d).symm z : veroneseGrading 𝒜 d 1) : A) = (z : A) := rfl

/-- Image of `veroneseGrading 𝒜 d m` in `A` under the subalgebra inclusion equals `𝒜 (m * d)`. -/
@[simp] theorem map_val_veroneseGrading (d m : ℕ) :
    (veroneseGrading 𝒜 d m).map (veroneseSubalgebra 𝒜 d).val.toLinearMap = 𝒜 (m * d) := by
  ext a
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
    fun ha ↦ ⟨⟨a, mem_veroneseSubalgebra_of_mem (dvd_mul_left d m) ha⟩, ha, rfl⟩⟩

/-- For `d ≠ 0`, `veroneseGrading 𝒜 d` is an internal direct-sum decomposition of
`veroneseSubalgebra 𝒜 d`. -/
theorem isInternal_veroneseGrading {d : ℕ} (hd : d ≠ 0) :
    DirectSum.IsInternal (veroneseGrading 𝒜 d) := by
  classical
  let liftPiece (n : ℕ) (hdn : d ∣ n) : 𝒜 n →ₗ[R] veroneseGrading 𝒜 d (n / d) :=
    { toFun := fun y ↦ ⟨⟨y.val, mem_veroneseSubalgebra_of_mem hdn y.property⟩,
        Eq.mp (congrArg (y.val ∈ 𝒜 ·) (Nat.div_mul_cancel hdn).symm) y.property⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let g (n : ℕ) : 𝒜 n →ₗ[R] ⨁ m : ℕ, veroneseGrading 𝒜 d m :=
    if hdn : d ∣ n then
      (DirectSum.lof R ℕ (fun m ↦ veroneseGrading 𝒜 d m) (n / d)).comp (liftPiece n hdn)
    else 0
  let decomp : veroneseSubalgebra 𝒜 d →ₗ[R] ⨁ m : ℕ, veroneseGrading 𝒜 d m :=
    (DirectSum.toModule R ℕ (⨁ m : ℕ, veroneseGrading 𝒜 d m) g).comp
      ((decomposeLinearEquiv 𝒜).toLinearMap.comp (veroneseSubalgebra 𝒜 d).val.toLinearMap)
  have hleft : Function.LeftInverse (DirectSum.coeLinearMap (veroneseGrading 𝒜 d)) decomp := by
    intro x; ext
    have hdecomp : decomp x = DirectSum.toModule R ℕ _ g (decompose 𝒜 x.val) := rfl
    change (veroneseSubalgebra 𝒜 d).val
      (DirectSum.coeLinearMap (veroneseGrading 𝒜 d) (decomp x)) = x.val
    rw [hdecomp, ← sum_support_of (decompose 𝒜 x.val), map_sum, map_sum, map_sum]
    conv_rhs => rw [← sum_support_decompose 𝒜 x.val]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← DirectSum.lof_eq_of R, toModule_lof]
    dsimp only [g]
    split_ifs with hdn
    · simp [liftPiece]
    · simp only [LinearMap.zero_apply, map_zero]; exact (x.property n hdn).symm
  have hright : Function.RightInverse (DirectSum.coeLinearMap (veroneseGrading 𝒜 d)) decomp := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of m z =>
      have hz : (z.val : A) ∈ 𝒜 (m * d) := z.property
      rw [DirectSum.coeLinearMap_of]
      change DirectSum.toModule R ℕ _ g (decompose 𝒜 (z.val : A)) =
        DirectSum.of (fun k ↦ veroneseGrading 𝒜 d k) m z
      rw [decompose_of_mem 𝒜 hz, ← DirectSum.lof_eq_of R, toModule_lof]
      have hg_eq : g (m * d) =
          (DirectSum.lof R ℕ (fun k ↦ veroneseGrading 𝒜 d k) (m * d / d)).comp
            (liftPiece (m * d) (dvd_mul_left d m)) := by
        dsimp only [g]; split_ifs with hdn; exacts [rfl, absurd (dvd_mul_left d m) hdn]
      rw [hg_eq]
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
      have hdiv : m * d / d = m := Nat.mul_div_cancel m (Nat.pos_of_ne_zero hd)
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdiv rfl)
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  exact ⟨hright.injective, hleft.surjective⟩

/-- Explicit `GradedAlgebra (veroneseGrading 𝒜 d)` constructor from `hd : d ≠ 0`. -/
@[expose, instance_reducible] noncomputable def gradedAlgebraVeroneseGrading {d : ℕ}
    (hd : d ≠ 0) : GradedAlgebra (veroneseGrading 𝒜 d) :=
  (isInternal_veroneseGrading 𝒜 hd).gradedAlgebra

/-- Automatic `GradedAlgebra (veroneseGrading 𝒜 d)` instance when `[NeZero d]` is in scope. -/
noncomputable instance instGradedAlgebraVeroneseGrading (d : ℕ) [NeZero d] :
    GradedAlgebra (veroneseGrading 𝒜 d) :=
  gradedAlgebraVeroneseGrading 𝒜 (NeZero.ne d)

/-- Componentwise compatibility of homogeneous projections: for `[NeZero d]`, the `m`-th projection
of `x : veroneseSubalgebra 𝒜 d` coerces in `A` to `proj 𝒜 (m * d) x`. -/
@[grind =] theorem coe_proj_veroneseGrading (d : ℕ) [NeZero d] (m : ℕ)
    (x : veroneseSubalgebra 𝒜 d) :
    (proj (veroneseGrading 𝒜 d) m x : A) = proj 𝒜 (m * d) (x : A) := by
  induction x using DirectSum.Decomposition.inductionOn (veroneseGrading 𝒜 d) with
  | zero => simp
  | @homogeneous k y =>
    have hyA : (y.val : A) ∈ 𝒜 (k * d) := y.property
    by_cases hkm : k = m
    · subst hkm
      rw [proj_apply, decompose_of_mem_same (veroneseGrading 𝒜 d) y.property,
        proj_apply, decompose_of_mem_same 𝒜 hyA]
    · have hkdm : k * d ≠ m * d :=
        fun h ↦ hkm (Nat.mul_right_cancel (Nat.pos_of_ne_zero (NeZero.ne d)) h)
      rw [proj_apply, decompose_of_mem_ne
          (veroneseGrading 𝒜 d) y.property hkm, ZeroMemClass.coe_zero,
        proj_apply, decompose_of_mem_ne 𝒜 hyA hkdm]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, Subalgebra.coe_add, hx₁, hx₂, Subalgebra.coe_add, map_add]

/-- Coercing the `m`-th Veronese decomposition component of `x` to `A` yields the `(m * d)`-th
component of `(x : A)` under `𝒜`. -/
@[simp, grind =] theorem coe_decompose_veroneseGrading (d : ℕ) [NeZero d] (m : ℕ)
    (x : veroneseSubalgebra 𝒜 d) :
    (((decompose (veroneseGrading 𝒜 d) x m : veroneseGrading 𝒜 d m) :
        veroneseSubalgebra 𝒜 d) : A) = (decompose 𝒜 (x : A) (m * d) : A) :=
  coe_proj_veroneseGrading 𝒜 d m x

/-- Characterization of iterated Veronese membership inside `veroneseSubalgebra 𝒜 d`: for
`[NeZero d]`, `x ∈ veroneseSubalgebra (veroneseGrading 𝒜 d) e` iff
`(x : A) ∈ veroneseSubalgebra 𝒜 (d * e)`. -/
theorem mem_iterated_veroneseSubalgebra_iff (d e : ℕ) [NeZero d] (x : veroneseSubalgebra 𝒜 d) :
    x ∈ veroneseSubalgebra (veroneseGrading 𝒜 d) e ↔
      (x : A) ∈ veroneseSubalgebra 𝒜 (d * e) := by
  constructor
  · intro hx n hdne
    by_cases hdn : d ∣ n
    · obtain ⟨m, rfl⟩ := hdn
      have hem : ¬ e ∣ m := fun ⟨q, hq⟩ ↦ hdne ⟨q, by rw [hq]; ring⟩
      have h0 := congrArg Subtype.val (hx m hem)
      rw [Subalgebra.coe_zero, coe_proj_veroneseGrading, mul_comm m d] at h0
      exact h0
    · exact x.property n hdn
  · intro hx m hem; ext; rw [Subalgebra.coe_zero, coe_proj_veroneseGrading]
    exact hx (m * d) fun hde ↦ hem
      ((Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne d))).mp (mul_comm m d ▸ hde))

/-- Canonical `R`-algebra isomorphism `(A^{(d)})^{(e)} ≃ₐ[R] A^{(d * e)}` for `[NeZero d]`. -/
@[expose] def iteratedVeroneseAlgEquiv (d e : ℕ) [NeZero d] :
    veroneseSubalgebra (veroneseGrading 𝒜 d) e ≃ₐ[R] veroneseSubalgebra 𝒜 (d * e) where
  toFun x := ⟨(x.val : A), (mem_iterated_veroneseSubalgebra_iff 𝒜 d e x.val).mp x.property⟩
  invFun y := ⟨⟨(y : A), veroneseSubalgebra_anti_of_dvd (dvd_mul_right d e) y.property⟩,
    (mem_iterated_veroneseSubalgebra_iff 𝒜 d e
      ⟨(y : A), veroneseSubalgebra_anti_of_dvd (dvd_mul_right d e) y.property⟩).mpr y.property⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Unfolding lemma for `GradedAlgebra.iteratedVeroneseAlgEquiv`. -/
theorem iteratedVeroneseAlgEquiv_def (d e : ℕ) [NeZero d] :
    iteratedVeroneseAlgEquiv 𝒜 d e =
      { toFun := fun x ↦ ⟨(x.val : A),
          (mem_iterated_veroneseSubalgebra_iff 𝒜 d e x.val).mp x.property⟩
        invFun := fun y ↦ ⟨⟨(y : A), veroneseSubalgebra_anti_of_dvd (dvd_mul_right d e) y.property⟩,
          (mem_iterated_veroneseSubalgebra_iff 𝒜 d e
            ⟨(y : A), veroneseSubalgebra_anti_of_dvd
                (dvd_mul_right d e) y.property⟩).mpr y.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

/-- Coercing `iteratedVeroneseAlgEquiv 𝒜 d e x` to `A` preserves the underlying element. -/
@[simp, grind =] theorem coe_iteratedVeroneseAlgEquiv_apply (d e : ℕ) [NeZero d]
    (x : veroneseSubalgebra (veroneseGrading 𝒜 d) e) :
    (iteratedVeroneseAlgEquiv 𝒜 d e x : A) = ((x : veroneseSubalgebra 𝒜 d) : A) := rfl

/-- Coercing `(iteratedVeroneseAlgEquiv 𝒜 d e).symm y` to `A` preserves the underlying element. -/
@[simp, grind =] theorem coe_iteratedVeroneseAlgEquiv_symm_apply (d e : ℕ) [NeZero d]
    (y : veroneseSubalgebra 𝒜 (d * e)) :
    (((iteratedVeroneseAlgEquiv 𝒜 d e).symm y : veroneseSubalgebra 𝒜 d) : A) = (y : A) := rfl

/-- Canonical graded `R`-algebra equivalence
`veroneseGrading (veroneseGrading 𝒜 d) e ≃ₐᵍ[R] veroneseGrading 𝒜 (d * e)` for `[NeZero d]` and
`[NeZero e]`. -/
@[expose] noncomputable def iteratedVeroneseGradedAlgEquiv (d e : ℕ) [NeZero d] [NeZero e] :
    veroneseGrading (veroneseGrading 𝒜 d) e ≃ₐᵍ[R] veroneseGrading 𝒜 (d * e) :=
  { iteratedVeroneseAlgEquiv 𝒜 d e, (iteratedVeroneseAlgEquiv 𝒜 d e).toAlgHom with
    map_mem := fun {k x} hx ↦
      Eq.mp (congrArg (((x : veroneseSubalgebra 𝒜 d) : A) ∈ 𝒜 ·)
        (by ring : k * e * d = k * (d * e))) hx }

/-- Unfolding lemma for `GradedAlgebra.iteratedVeroneseGradedAlgEquiv`. -/
theorem iteratedVeroneseGradedAlgEquiv_def (d e : ℕ) [NeZero d] [NeZero e] :
    iteratedVeroneseGradedAlgEquiv 𝒜 d e =
      { iteratedVeroneseAlgEquiv 𝒜 d e, (iteratedVeroneseAlgEquiv 𝒜 d e).toAlgHom with
        map_mem := fun {k x} hx ↦
          Eq.mp (congrArg (((x : veroneseSubalgebra 𝒜 d) : A) ∈ 𝒜 ·)
            (by ring : k * e * d = k * (d * e))) hx } := rfl

/-- Coercing `iteratedVeroneseGradedAlgEquiv 𝒜 d e x` to `A` preserves the underlying element. -/
@[simp, grind =] theorem coe_iteratedVeroneseGradedAlgEquiv_apply (d e : ℕ) [NeZero d] [NeZero e]
    (x : veroneseSubalgebra (veroneseGrading 𝒜 d) e) :
    (iteratedVeroneseGradedAlgEquiv 𝒜 d e x : A) = ((x : veroneseSubalgebra 𝒜 d) : A) := rfl

/-- Coercing `(iteratedVeroneseGradedAlgEquiv 𝒜 d e).symm y` to `A` preserves the underlying
element. -/
@[simp, grind =] theorem coe_iteratedVeroneseGradedAlgEquiv_symm_apply (d e : ℕ) [NeZero d]
    [NeZero e] (y : veroneseSubalgebra 𝒜 (d * e)) :
    (((GradedAlgEquiv.symm (iteratedVeroneseGradedAlgEquiv 𝒜 d e)) y :
        veroneseSubalgebra 𝒜 d) : A) = (y : A) := rfl

end VeroneseGrading

/-! ### Ring and commutative ring instances on Veronese subalgebras over `[CommSemiring R]` -/

section RingStructure
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Negation stability of `veroneseSubalgebra 𝒜 d` when `A` is a `Ring` over `CommSemiring R`. -/
theorem neg_mem_veroneseSubalgebra {d : ℕ} {x : A} (hx : x ∈ veroneseSubalgebra 𝒜 d) :
    -x ∈ veroneseSubalgebra 𝒜 d := fun n hdn ↦ by
  rw [map_neg, hx n hdn, neg_zero]

/-- Negation stability of `𝒜 0` when `A` is a `Ring` over `CommSemiring R`. -/
theorem neg_mem_gradeZero {x : A} (hx : x ∈ 𝒜 0) : -x ∈ 𝒜 0 := by
  have hneg := neg_mem_veroneseSubalgebra 𝒜 (d := 0) (mem_veroneseSubalgebra_of_mem_zero 𝒜 hx)
  change -x ∈ (𝒜 0 : Set A)
  rwa [← veroneseSubalgebra_zero 𝒜]

/-- Canonical `Ring` structure on `veroneseSubalgebra 𝒜 d` when `A` is a `Ring`. -/
instance (priority := 50) instRingVeroneseSubalgebra (d : ℕ) :
    Ring (veroneseSubalgebra 𝒜 d) :=
  fast_instance%
  { (inferInstance : Semiring (veroneseSubalgebra 𝒜 d)) with
    neg x := ⟨-x.val, neg_mem_veroneseSubalgebra 𝒜 x.property⟩
    sub x y := ⟨x.val - y.val, by
      rw [sub_eq_add_neg]
      exact (veroneseSubalgebra 𝒜 d).add_mem x.property (neg_mem_veroneseSubalgebra 𝒜 y.property)⟩
    zsmul n x := ⟨n • x.val, by
      cases n with
      | ofNat m =>
        simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using nsmul_mem x.property m
      | negSucc m =>
        simpa only [negSucc_zsmul] using
          neg_mem_veroneseSubalgebra 𝒜 (nsmul_mem x.property (m + 1))⟩
    intCast n := ⟨n, by
      cases n with
      | ofNat m =>
        simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
          (veroneseSubalgebra 𝒜 d).natCast_mem m
      | negSucc m =>
        simpa only [Int.cast_negSucc] using
          neg_mem_veroneseSubalgebra 𝒜 ((veroneseSubalgebra 𝒜 d).natCast_mem (m + 1))⟩
    sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
    zsmul_zero' _ := Subtype.ext (zero_zsmul _)
    zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
    intCast_ofNat _ := Subtype.ext (Int.cast_natCast _)
    intCast_negSucc _ := Subtype.ext (Int.cast_negSucc _) }

end RingStructure

section CommRingStructure
variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Canonical `CommRing` structure on `veroneseSubalgebra 𝒜 d` when `A` is a `CommRing`. -/
instance (priority := 50) instCommRingVeroneseSubalgebra (d : ℕ) :
    CommRing (veroneseSubalgebra 𝒜 d) :=
  fast_instance%
  { instRingVeroneseSubalgebra 𝒜 d,
    (inferInstance : CommSemiring (veroneseSubalgebra 𝒜 d)) with }

/-- Canonical `CommRing` structure on `↥(𝒜 0)` when `A` is a `CommRing` over `CommSemiring R`. -/
instance (priority := 50) instCommRingGradeZero : CommRing ↥(𝒜 0) :=
  fast_instance%
  { SetLike.GradeZero.instCommSemiring 𝒜 with
    neg x := ⟨-x.val, neg_mem_gradeZero 𝒜 x.property⟩
    sub x y := ⟨x.val - y.val, by
      rw [sub_eq_add_neg]
      exact (𝒜 0).add_mem x.property (neg_mem_gradeZero 𝒜 y.property)⟩
    zsmul n x := ⟨n • x.val, by
      cases n with
      | ofNat m =>
        simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using nsmul_mem x.property m
      | negSucc m =>
        simpa only [negSucc_zsmul] using
          neg_mem_gradeZero 𝒜 (nsmul_mem x.property (m + 1))⟩
    intCast n := ⟨n, by
      cases n with
      | ofNat m =>
        simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
          (show (m : A) ∈ 𝒜 0 from (SetLike.GradeZero.subalgebra 𝒜).natCast_mem m)
      | negSucc m =>
        simpa only [Int.cast_negSucc] using
          neg_mem_gradeZero 𝒜
            (show (↑(m + 1) : A) ∈ 𝒜 0 from (SetLike.GradeZero.subalgebra 𝒜).natCast_mem (m + 1))⟩
    sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
    zsmul_zero' _ := Subtype.ext (zero_zsmul _)
    zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
    intCast_ofNat _ := Subtype.ext (Int.cast_natCast _)
    intCast_negSucc _ := Subtype.ext (Int.cast_negSucc _) }

end CommRingStructure

/-! ### Integrality and ring-theoretic permanence -/

section Integrality
variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Every homogeneous element `x ∈ 𝒜 n` is integral over `veroneseSubalgebra 𝒜 d` when `d ≠ 0`,
witnessed by the monic polynomial `X ^ d - C (x ^ d)`. -/
theorem isIntegral_veroneseSubalgebra_of_mem {d n : ℕ} (hd : d ≠ 0) {x : A} (hx : x ∈ 𝒜 n) :
    IsIntegral (veroneseSubalgebra 𝒜 d) x := by
  have hxpow : x ^ d ∈ veroneseSubalgebra 𝒜 d := by
    have hgr := SetLike.pow_mem_graded d hx
    rw [smul_eq_mul] at hgr
    exact mem_veroneseSubalgebra_of_mem (dvd_mul_right d n) hgr
  let y : veroneseSubalgebra 𝒜 d := ⟨x ^ d, hxpow⟩
  refine ⟨Polynomial.X ^ d - Polynomial.C y, Polynomial.monic_X_pow_sub_C y hd, ?_⟩
  simp [y, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

/-- **Integrality over Veronese subalgebras**: for every `d ≠ 0`, any internally `ℕ`-graded
commutative ring `A` is integral over `veroneseSubalgebra 𝒜 d`. -/
theorem isIntegral_of_veroneseSubalgebra {d : ℕ} (hd : d ≠ 0) :
    Algebra.IsIntegral (veroneseSubalgebra 𝒜 d) A := by
  refine ⟨fun x ↦ ?_⟩
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact isIntegral_zero
  | @homogeneous n y => exact isIntegral_veroneseSubalgebra_of_mem 𝒜 hd y.property
  | add x₁ x₂ hx₁ hx₂ => exact hx₁.add hx₂

/-- Typeclass instance: `A` is integral over `veroneseSubalgebra 𝒜 d` when `[NeZero d]` holds. -/
instance instIsIntegralVeroneseSubalgebra (d : ℕ) [NeZero d] :
    Algebra.IsIntegral (veroneseSubalgebra 𝒜 d) A :=
  isIntegral_of_veroneseSubalgebra 𝒜 (NeZero.ne d)

end Integrality

section Permanence

section SemiringPermanence
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- **Noetherian permanence of Veronese subalgebras**: if `A` is left-Noetherian, then
`veroneseSubalgebra 𝒜 d` is left-Noetherian for every `d : ℕ`. -/
instance instIsNoetherianRingVeroneseSubalgebra [IsNoetherianRing A] (d : ℕ) :
    IsNoetherianRing (veroneseSubalgebra 𝒜 d) := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let F : ℕ →o Ideal A :=
    { toFun := fun k ↦
        Ideal.span (Subtype.val '' (f k : Set (veroneseSubalgebra 𝒜 d)))
      monotone' := fun i j hij ↦ Ideal.span_mono (Set.image_mono (f.monotone hij)) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  refine ⟨N, fun m hm ↦ ?_⟩
  have hFNm :
      Ideal.span (Subtype.val '' (f N : Set (veroneseSubalgebra 𝒜 d))) =
        Ideal.span (Subtype.val '' (f m : Set (veroneseSubalgebra 𝒜 d))) :=
    hN m hm
  rw [← comap_span_image_veroneseSubalgebra 𝒜 d (f N),
    ← comap_span_image_veroneseSubalgebra 𝒜 d (f m), hFNm]

/-- Reducedness passes from `A` to `veroneseSubalgebra 𝒜 d`. -/
instance instIsReducedVeroneseSubalgebra [IsReduced A] (d : ℕ) :
    IsReduced (veroneseSubalgebra 𝒜 d) :=
  ⟨fun x ⟨n, hn⟩ ↦ Subtype.ext (IsNilpotent.eq_zero ⟨n, by
    simpa only [Subalgebra.coe_pow, Subalgebra.coe_zero] using congrArg Subtype.val hn⟩)⟩

/-- Absence of zero divisors passes from `A` to `veroneseSubalgebra 𝒜 d`. -/
instance instNoZeroDivisorsVeroneseSubalgebra [NoZeroDivisors A] (d : ℕ) :
    NoZeroDivisors (veroneseSubalgebra 𝒜 d) :=
  Function.Injective.noZeroDivisors Subtype.val Subtype.val_injective rfl fun _ _ ↦ rfl

/-- Over any domain `A` (`IsDomain A`), `veroneseSubalgebra 𝒜 d` is a domain. -/
instance instIsDomainVeroneseSubalgebra [IsDomain A] (d : ℕ) :
    IsDomain (veroneseSubalgebra 𝒜 d) :=
  Function.Injective.isDomain (veroneseSubalgebra 𝒜 d).val.toRingHom Subtype.val_injective

end SemiringPermanence

section IntegrallyClosedPermanence
open nonZeroDivisors
variable {R A : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- **Normal permanence of Veronese subalgebras**: if `A` is an integrally closed domain, then
`veroneseSubalgebra 𝒜 d` is an integrally closed domain for every `d : ℕ`. -/
instance instIsIntegrallyClosedVeroneseSubalgebra (d : ℕ) :
    IsIntegrallyClosed (veroneseSubalgebra 𝒜 d) := by
  let B := veroneseSubalgebra 𝒜 d
  let φ : FractionRing B →ₐ[B] FractionRing A :=
    IsFractionRing.liftAlgHom (R := B) (A := B) (K := FractionRing B) (L := FractionRing A)
      (g := Algebra.ofId B (FractionRing A))
      ((IsFractionRing.injective A (FractionRing A)).comp Subtype.val_injective)
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro q hq
  obtain ⟨⟨u, v⟩, hq_eq⟩ := IsLocalization.surj B⁰ q
  have hφq : IsIntegral A (φ q) :=
    IsIntegral.tower_top (R := B) (A := A) (IsIntegral.map φ hq)
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := FractionRing A)).mp hφq
  have hmulA : algebraMap A (FractionRing A) (a * (v.val : A)) =
      algebraMap A (FractionRing A) (u : A) := by
    have h1 := congrArg φ hq_eq
    rw [map_mul, φ.commutes, φ.commutes,
      IsScalarTower.algebraMap_apply B A (FractionRing A),
      IsScalarTower.algebraMap_apply B A (FractionRing A)] at h1
    change φ q * algebraMap A (FractionRing A) (v.val : A) =
      algebraMap A (FractionRing A) (u : A) at h1
    rw [← ha, ← map_mul] at h1
    exact h1
  have huv : a * (v.val : A) = (u : A) := IsFractionRing.injective A (FractionRing A) hmulA
  have hρ : veroneseRetract 𝒜 d a * v.val = u := by
    rw [← veroneseRetract_mul_right, huv, veroneseRetract_val]
  exact ⟨veroneseRetract 𝒜 d a,
    (IsLocalization.map_units (FractionRing B) v).mul_left_inj.mp (by rw [← map_mul, hρ, ← hq_eq])⟩

/-- Corollary (`d = 0`): the degree-zero subalgebra `↥(𝒜 0)` of an integrally closed graded domain
`A` is integrally closed. -/
instance instIsIntegrallyClosedGradeZero : IsIntegrallyClosed ↥(𝒜 0) :=
  IsIntegrallyClosed.of_equiv (veroneseSubalgebraZeroAlgEquiv 𝒜).symm.toRingEquiv

end IntegrallyClosedPermanence

end Permanence

/-! ### Finite generation and eventual generation in degree `1` -/

section FiniteTypeAndDegreeOne
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- **Finite-type permanence of Veronese subalgebras**: if `A` is finitely generated as an
`𝒜 0`-algebra and `d ≠ 0`, then `veroneseSubalgebra 𝒜 d` is finitely generated as a
`veroneseGrading 𝒜 d 0`-algebra. -/
theorem finiteType_veroneseSubalgebra [Algebra.FiniteType (𝒜 0) A] {d : ℕ} (hd : d ≠ 0) :
    Algebra.FiniteType (veroneseGrading 𝒜 d 0) (veroneseSubalgebra 𝒜 d) := by
  classical
  let B := veroneseSubalgebra 𝒜 d
  let 𝒱 := veroneseGrading 𝒜 d
  obtain ⟨s, hs, hdeg⟩ := TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  choose! deg _ hmem_deg using hdeg
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let K : Finset (s → ℕ) :=
    (Fintype.piFinset fun _ : s ↦ Finset.range d).filter
      fun k ↦ d ∣ ∑ g : s, k g * deg g.val
  let remMonomial (k : s → ℕ) : A := ∏ g : s, g.val ^ k g
  have hrem_mem (k : s → ℕ) (hk : k ∈ K) : remMonomial k ∈ B := by
    have hdvd : d ∣ ∑ g : s, k g • deg g.val := by
      simpa only [smul_eq_mul] using (Finset.mem_filter.mp hk).2
    have hgr : remMonomial k ∈ 𝒜 (∑ g : s, k g • deg g.val) :=
      SetLike.prod_pow_mem_graded 𝒜 (fun g : s ↦ deg g.val) (fun g : s ↦ g.val) k
        fun g _ ↦ hmem_deg g.val g.property
    exact mem_veroneseSubalgebra_of_mem hdvd hgr
  have hpow_mem (g : s) : g.val ^ d ∈ B := by
    have hgr := SetLike.pow_mem_graded d (hmem_deg g.val g.property)
    rw [smul_eq_mul] at hgr
    exact mem_veroneseSubalgebra_of_mem (dvd_mul_right d (deg g.val)) hgr
  let F : Finset B :=
    (K.attach.image fun k ↦ ⟨remMonomial k.val, hrem_mem k.val k.property⟩) ∪
      (Finset.univ.image fun g : s ↦ ⟨g.val ^ d, hpow_mem g⟩)
  let T : Subalgebra (𝒱 0) B := Algebra.adjoin (𝒱 0) (F : Set B)
  have hmon {μ : A} (hμ : μ ∈ Submonoid.closure (s : Set A)) {n : ℕ} (hdn : d ∣ n) :
      ∃ z : B, z ∈ T ∧ (z : A) = decompose 𝒜 μ n := by
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_multiset_of_mem_closure hμ
    rw [Finset.prod_multiset_count_of_subset l s fun x hx ↦ hl x (Multiset.mem_toFinset.mp hx)]
    have hprod_attach : (∏ x ∈ s, x ^ l.count x) = ∏ g : s, g.val ^ l.count g.val :=
      (Finset.prod_attach s fun x ↦ x ^ l.count x).symm
    rw [hprod_attach]
    let e : s → ℕ := fun g ↦ l.count g.val
    have hgr : (∏ g : s, g.val ^ e g) ∈ 𝒜 (∑ g : s, e g • deg g.val) :=
      SetLike.prod_pow_mem_graded 𝒜 (fun g : s ↦ deg g.val) (fun g : s ↦ g.val) e
        fun g _ ↦ hmem_deg g.val g.property
    by_cases hsum : ∑ g : s, e g • deg g.val = n
    · rw [decompose_of_mem_same 𝒜 (hsum ▸ hgr)]
      let q : s → ℕ := fun g ↦ e g / d
      let k : s → ℕ := fun g ↦ e g % d
      have hk_mem : k ∈ K := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun g ↦
          Finset.mem_range.mpr (Nat.mod_lt (e g) hd_pos), ?_⟩
        have hcong : ∑ g : s, e g * deg g.val =
            d * (∑ g : s, q g * deg g.val) + ∑ g : s, k g * deg g.val := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hdiv := (Nat.div_add_mod (e g) d).symm
          calc e g * deg g.val = (d * q g + k g) * deg g.val := by rw [← hdiv]
            _ = d * (q g * deg g.val) + k g * deg g.val := by ring
        have hdvd_e : d ∣ ∑ g : s, e g * deg g.val := by
          have hsum' : ∑ g : s, e g * deg g.val = n := by simpa only [smul_eq_mul] using hsum
          exact hsum'.symm ▸ hdn
        exact (Nat.dvd_add_right (dvd_mul_right d _)).mp (hcong ▸ hdvd_e)
      let z_rem : B := ⟨remMonomial k, hrem_mem k hk_mem⟩
      have hz_rem : z_rem ∈ T :=
        Algebra.subset_adjoin (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨k, hk_mem⟩, Finset.mem_univ _, rfl⟩))
      let z_quot : B := ∏ g : s, (⟨g.val ^ d, hpow_mem g⟩ : B) ^ q g
      have hz_quot : z_quot ∈ T :=
        Subalgebra.prod_mem T fun g _ ↦ Subalgebra.pow_mem T
          (Algebra.subset_adjoin (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩))) _
      refine ⟨z_quot * z_rem, Subalgebra.mul_mem T hz_quot hz_rem, ?_⟩
      have hval_quot : (z_quot : A) = ∏ g : s, (g.val ^ d) ^ q g := by simp [z_quot]
      rw [Subalgebra.coe_mul, hval_quot, show (z_rem : A) = ∏ g : s, g.val ^ k g from rfl,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun g _ ↦ by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    · exact ⟨0, T.zero_mem, (decompose_of_mem_ne 𝒜 hgr hsum).symm⟩
  have hpiece {n : ℕ} (hdn : d ∣ n) {a : A} (ha : a ∈ 𝒜 n) :
      ∃ z : B, z ∈ T ∧ (z : A) = a := by
    have hspan : a ∈ Submodule.span (𝒜 0) (Submonoid.closure (s : Set A) : Set A) := by
      rw [← Algebra.adjoin_eq_span, hs]; trivial
    rw [← decompose_of_mem_same 𝒜 ha]; clear ha
    induction hspan using Submodule.span_induction with
    | mem μ hμ => exact hmon hμ hdn
    | zero => exact ⟨0, T.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx, hy with ⟨⟨zx, hzx, hzx_eq⟩, ⟨zy, hzy, hzy_eq⟩⟩
      exact ⟨zx + zy, T.add_mem hzx hzy, by simp [hzx_eq, hzy_eq]⟩
    | smul c x _ hx =>
      obtain ⟨zx, hzx, hzx_eq⟩ := hx
      let c₀ : 𝒱 0 := ⟨⟨c.val, mem_veroneseSubalgebra_of_mem_zero 𝒜 c.property⟩,
        Eq.mp (congrArg ((c : A) ∈ 𝒜 ·) (Nat.zero_mul d).symm) c.property⟩
      refine ⟨c₀ • zx, T.smul_mem hzx c₀, ?_⟩
      rw [Algebra.smul_def c x, SetLike.GradeZero.algebraMap_apply,
        coe_decompose_mul_of_left_mem_zero 𝒜 c.property, ← hzx_eq]
      rfl
  refine ⟨⟨F, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
  change y ∈ T
  let supp : Finset ℕ := (decompose 𝒜 (y : A)).support
  have hy_sum : (y : A) = ∑ n ∈ supp, (decompose 𝒜 (y : A) n : A) :=
    (sum_support_decompose 𝒜 (y : A)).symm
  have hterm (n : ℕ) : ∃ z : B, z ∈ T ∧ (z : A) = decompose 𝒜 (y : A) n := by
    by_cases hdn : d ∣ n
    · exact hpiece hdn (SetLike.coe_mem _)
    · have h0 : (decompose 𝒜 (y : A) n : A) = 0 := y.property n hdn
      exact ⟨0, T.zero_mem, h0.symm⟩
  choose z hzT hzeq using hterm
  have hy_eq : y = ∑ n ∈ supp, z n := Subtype.ext <| by
    change (y : A) = B.val (∑ n ∈ supp, z n)
    rw [map_sum, hy_sum]; exact Finset.sum_congr rfl fun n _ ↦ (hzeq n).symm
  exact hy_eq ▸ T.sum_mem fun n _ ↦ hzT n

/-- Typeclass instance: `veroneseSubalgebra 𝒜 d` is of finite type over `veroneseGrading 𝒜 d 0`
when `A` is of finite type over `𝒜 0` and `[NeZero d]` holds. -/
instance instFiniteTypeVeroneseSubalgebra [Algebra.FiniteType (𝒜 0) A] (d : ℕ) [NeZero d] :
    Algebra.FiniteType (veroneseGrading 𝒜 d 0) (veroneseSubalgebra 𝒜 d) :=
  finiteType_veroneseSubalgebra 𝒜 (NeZero.ne d)

private lemma map_val_pow_veroneseGrading {d : ℕ} (M : Submodule R (veroneseSubalgebra 𝒜 d))
    {m : ℕ} (hm : m ≠ 0) :
    Submodule.map (veroneseSubalgebra 𝒜 d).val.toLinearMap (M ^ m) =
      Submodule.map (veroneseSubalgebra 𝒜 d).val.toLinearMap M ^ m := by
  have hmul (P Q : Submodule R (veroneseSubalgebra 𝒜 d)) :
      Submodule.map (veroneseSubalgebra 𝒜 d).val.toLinearMap (P * Q) =
        Submodule.map (veroneseSubalgebra 𝒜 d).val.toLinearMap P *
          Submodule.map (veroneseSubalgebra 𝒜 d).val.toLinearMap Q := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro p hp q hq
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hp) (Submodule.mem_map_of_mem hq)
    · rw [Submodule.mul_le]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p * q, Submodule.mul_mem_mul hp hq, rfl⟩
  induction m with
  | zero => exact absurd rfl hm
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [pow_succ, pow_succ, hmul, ih hk]

/-- Transporting `𝒜 (m * d) = 𝒜 d ^ m` (`m ≠ 0`) to
`veroneseGrading 𝒜 d m = veroneseGrading 𝒜 d 1 ^ m` and degree-`1` generation
`Algebra.adjoin (veroneseGrading 𝒜 d 0) (veroneseGrading 𝒜 d 1) = ⊤`. -/
theorem veroneseGrading_pow_and_adjoin_grade_one (d : ℕ) [NeZero d]
    (hpow : ∀ ⦃m : ℕ⦄, m ≠ 0 → 𝒜 (m * d) = 𝒜 d ^ m) :
    (∀ ⦃m : ℕ⦄, m ≠ 0 → veroneseGrading 𝒜 d m = veroneseGrading 𝒜 d 1 ^ m) ∧
      Algebra.adjoin (veroneseGrading 𝒜 d 0)
        (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) = ⊤ := by
  have hgrade_pow : ∀ ⦃m : ℕ⦄, m ≠ 0 → veroneseGrading 𝒜 d m = veroneseGrading 𝒜 d 1 ^ m := by
    intro m hm
    apply Submodule.map_injective_of_injective (f := (veroneseSubalgebra 𝒜 d).val.toLinearMap)
      Subtype.val_injective
    rw [map_val_veroneseGrading, map_val_pow_veroneseGrading 𝒜 _ hm, map_val_veroneseGrading,
      one_mul, hpow hm]
  refine ⟨hgrade_pow, ?_⟩
  classical
  let 𝒱 := veroneseGrading 𝒜 d
  let T : Subalgebra (𝒱 0) (veroneseSubalgebra 𝒜 d) :=
    Algebra.adjoin (𝒱 0) (𝒱 1 : Set (veroneseSubalgebra 𝒜 d))
  have hpow_le (m : ℕ) (hm : m ≠ 0) :
      (𝒱 1 ^ m : Submodule R (veroneseSubalgebra 𝒜 d)) ≤ T.toSubmodule.restrictScalars R := by
    induction m with
    | zero => exact absurd rfl hm
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · rw [zero_add, pow_one]; exact fun x hx ↦ Algebra.subset_adjoin hx
      · rw [pow_succ, Submodule.mul_le]
        exact fun _ hx _ hy ↦ T.mul_mem (ih hk hx) (Algebra.subset_adjoin hy)
  refine eq_top_iff.mpr fun y _ ↦ ?_
  change y ∈ T
  rw [← sum_support_decompose 𝒱 y]
  refine T.sum_mem fun m _ ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subalgebra.algebraMap_mem T (decompose 𝒱 y 0)
  · exact hpow_le m hm (hgrade_pow hm ▸ (decompose 𝒱 y m).property)

/-- **Eventual generation in degree `1` for Veronese subalgebras**: if `A` is finitely generated
over `𝒜 0`, some `e > 0` makes `(veroneseSubalgebra 𝒜 d, veroneseGrading 𝒜 d)` generated in degree
`1` (`veroneseGrading 𝒜 d m = veroneseGrading 𝒜 d 1 ^ m`) for every nonzero multiple `d` of `e`. -/
theorem exists_veroneseGrading_pow_and_adjoin_grade_one [Algebra.FiniteType (𝒜 0) A] :
    ∃ e > 0, ∀ ⦃d : ℕ⦄, e ∣ d → ∀ [NeZero d],
      (∀ ⦃m : ℕ⦄, m ≠ 0 → veroneseGrading 𝒜 d m = veroneseGrading 𝒜 d 1 ^ m) ∧
        Algebra.adjoin (veroneseGrading 𝒜 d 0)
          (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) = ⊤ := by
  obtain ⟨e, he_pos, he_pow⟩ := TauCeti.GradedAlgebra.exists_grade_mul_eq_pow 𝒜
  exact ⟨e, he_pos, fun d hed _ ↦ veroneseGrading_pow_and_adjoin_grade_one 𝒜 d (he_pow hed)⟩

end FiniteTypeAndDegreeOne

end GradedAlgebra

/-! ### Explicit `[Nontrivial]` strict-inclusion witnesses on `ℚ[X]` -/

namespace Polynomial

/-- `X ^ 2` belongs to `GradedAlgebra.veroneseSubalgebra (monomialSubmodule ℚ) 2`. -/
theorem X_sq_mem_veroneseSubalgebra_two_rat :
    (X ^ 2 : ℚ[X]) ∈ GradedAlgebra.veroneseSubalgebra (monomialSubmodule ℚ) 2 :=
  GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl (X_pow_mem_monomialSubmodule ℚ 2)

/-- In `ℚ[X]`, `X ^ 2` does not belong to the scalar subalgebra `⊥`. -/
theorem X_sq_notMem_bot_rat : (X ^ 2 : ℚ[X]) ∉ (⊥ : Subalgebra ℚ ℚ[X]) := by
  rw [Algebra.mem_bot]; rintro ⟨r, hr⟩
  have h2 := congr_arg (fun p : ℚ[X] ↦ p.coeff 2) hr
  rw [algebraMap_eq, coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0), coeff_X_pow_self] at h2
  exact zero_ne_one h2

/-- `X` does not belong to `GradedAlgebra.veroneseSubalgebra (monomialSubmodule ℚ) 2`. -/
theorem X_notMem_veroneseSubalgebra_two_rat :
    (X : ℚ[X]) ∉ GradedAlgebra.veroneseSubalgebra (monomialSubmodule ℚ) 2 := by
  intro hX
  have hproj := hX 1 (by decide : ¬ (2 : ℕ) ∣ 1)
  rw [GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same (monomialSubmodule ℚ)
      (X_mem_monomialSubmodule ℚ)] at hproj
  exact X_ne_zero hproj

/-- `[Nontrivial]` witness on `ℚ[X]`: `⊥ < veroneseSubalgebra (monomialSubmodule ℚ) 2 < ⊤`. -/
theorem veroneseSubalgebra_two_monomialSubmodule_rat_strict_between :
    ⊥ < GradedAlgebra.veroneseSubalgebra (monomialSubmodule ℚ) 2 ∧
      GradedAlgebra.veroneseSubalgebra (monomialSubmodule ℚ) 2 < ⊤ :=
  ⟨lt_of_le_not_ge bot_le fun hle ↦ X_sq_notMem_bot_rat (hle X_sq_mem_veroneseSubalgebra_two_rat),
    lt_of_le_not_ge le_top fun hge ↦ X_notMem_veroneseSubalgebra_two_rat (hge Algebra.mem_top)⟩

end Polynomial
