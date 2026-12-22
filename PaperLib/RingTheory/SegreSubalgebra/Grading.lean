module

public import PaperLib.RingTheory.SegreSubalgebra.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Homogeneous Grading and Diagonal Bidegree Decomposition of the Segre Subalgebra

For arbitrary index types `σ` and `τ` and a commutative semiring `R`, the polynomial algebra
`MvPolynomial (σ ⊕ τ) R` carries three canonical internal `ℕ`-gradings: the standard total-degree
grading `MvPolynomial.homogeneousSubmodule (σ ⊕ τ) R`, the left-degree weighted grading associated
with `Sum.elim 1 0`, and the right-degree weighted grading associated with `Sum.elim 0 1`.

In this module we introduce the diagonal bidegree `R`-submodules
`MvPolynomial.SegreSubalgebra.diagonalSubmodule R σ τ n` consisting of polynomials supported on
multi-indices `d` with `degLeft d = n` and `degRight d = n`, prove that the Segre coordinate
subalgebra `MvPolynomial.segreSubalgebra R σ τ` is a homogeneous subalgebra with respect to all
three ambient gradings (and thus inherits internal `ℕ`-graded `R`-algebra structures via
`Subalgebra.gradedAlgebra`), show that odd total-degree homogeneous components vanish on
`segreSubalgebra R σ τ` while the `(2 * n)`-th total-degree component agrees with both `n`-th
weighted homogeneous components and lands in `diagonalSubmodule R σ τ n`, and establish the
multiplicative power formula `diagonalSubmodule R σ τ n = diagonalSubmodule R σ τ 1 ^ n` together
with the subalgebra intersection identities.

## Main declarations

- `MvPolynomial.SegreSubalgebra.diagonalSubmodule`: the `n`-th diagonal bidegree `R`-submodule of
  `MvPolynomial (σ ⊕ τ) R`.
- `MvPolynomial.isHomogeneous_segreGen`, `MvPolynomial.isWeightedHomogeneous_left_segreGen`,
  `MvPolynomial.isWeightedHomogeneous_right_segreGen`,
  `MvPolynomial.segreGen_mem_diagonalSubmodule`: homogeneity and diagonal bidegree membership of
  each Segre generator.
- `MvPolynomial.isHomogeneous_segreSubalgebra`,
  `MvPolynomial.isWeightedHomogeneous_left_segreSubalgebra`,
  `MvPolynomial.isWeightedHomogeneous_right_segreSubalgebra`: homogeneity of
  `segreSubalgebra R σ τ` in all three ambient gradings.
- `MvPolynomial.SegreSubalgebra.gradedAlgebraTotal`,
  `MvPolynomial.SegreSubalgebra.gradedAlgebraLeft`,
  `MvPolynomial.SegreSubalgebra.gradedAlgebraRight`: induced `GradedAlgebra` structures on
  `segreSubalgebra R σ τ`.
- `MvPolynomial.homogeneousComponent_odd_of_mem_segreSubalgebra`,
  `MvPolynomial.homogeneousComponent_two_mul_eq_weighted_left`,
  `MvPolynomial.homogeneousComponent_two_mul_eq_weighted_right`,
  `MvPolynomial.homogeneousComponent_two_mul_mem_diagonalSubmodule`: collapse of homogeneous
  projections along diagonal bidegrees on `segreSubalgebra R σ τ`.
- `MvPolynomial.SegreSubalgebra.diagonalSubmodule_zero`,
  `MvPolynomial.SegreSubalgebra.diagonalSubmodule_one`,
  `MvPolynomial.SegreSubalgebra.diagonalSubmodule_mul_le`,
  `MvPolynomial.SegreSubalgebra.diagonalSubmodule_eq_pow`: multiplicative structure of the diagonal
  bidegree submodules.
- `MvPolynomial.SegreSubalgebra.diagonalSubmodule_eq_inf_homogeneousSubmodule`,
  `MvPolynomial.SegreSubalgebra.diagonalSubmodule_eq_inf_weightedLeft`,
  `MvPolynomial.SegreSubalgebra.diagonalSubmodule_eq_inf_weightedRight`: subalgebra intersection
  descriptions of `diagonalSubmodule R σ τ n`.
-/

@[expose] public section

namespace MvPolynomial

variable {R σ τ : Type*} [CommSemiring R]

namespace SegreSubalgebra

variable (R σ τ) in
/-- The `n`-th diagonal bidegree `R`-submodule of `MvPolynomial (σ ⊕ τ) R`, consisting of all
polynomials whose nonzero coefficients occur only at multi-indices `d` satisfying `degLeft d = n`
and `degRight d = n`. -/
def diagonalSubmodule (n : ℕ) : Submodule R (MvPolynomial (σ ⊕ τ) R) where
  carrier := {p | ∀ ⦃d : σ ⊕ τ →₀ ℕ⦄, p.coeff d ≠ 0 → degLeft d = n ∧ degRight d = n}
  zero_mem' _ hd := False.elim (hd (by simp))
  add_mem' {p q} hp hq d hd := by
    rw [AddMonoidAlgebra.coeff_add, add_apply] at hd
    by_cases hp0 : p.coeff d = 0
    · rw [hp0, zero_add] at hd
      exact hq hd
    · exact hp hp0
  smul_mem' _ _ hp d hd := by
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hd
    exact hp (right_ne_zero_of_mul hd)

/-- Unfolding equation for the underlying set of `diagonalSubmodule`. -/
theorem diagonalSubmodule_def (n : ℕ) :
    (diagonalSubmodule R σ τ n : Set (MvPolynomial (σ ⊕ τ) R)) =
      {p | ∀ ⦃d : σ ⊕ τ →₀ ℕ⦄, p.coeff d ≠ 0 → degLeft d = n ∧ degRight d = n} :=
  rfl

/-- A polynomial `p` belongs to `diagonalSubmodule R σ τ n` if and only if every `d` with
`p.coeff d ≠ 0` has `degLeft d = n` and `degRight d = n`. -/
@[grind =]
theorem mem_diagonalSubmodule_iff {n : ℕ} {p : MvPolynomial (σ ⊕ τ) R} :
    p ∈ diagonalSubmodule R σ τ n ↔
      ∀ ⦃d : σ ⊕ τ →₀ ℕ⦄, p.coeff d ≠ 0 → degLeft d = n ∧ degRight d = n :=
  Iff.rfl

/-- `diagonalSubmodule R σ τ n` is the intersection of the left-degree-`n` and right-degree-`n`
weighted homogeneous submodules of `MvPolynomial (σ ⊕ τ) R`. -/
theorem diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule (n : ℕ) :
    diagonalSubmodule R σ τ n =
      weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) n ⊓
        weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) n := by
  ext p
  simp only [mem_diagonalSubmodule_iff, Submodule.mem_inf, mem_weightedHomogeneousSubmodule,
    IsWeightedHomogeneous, ← degLeft_apply_eq_weight, ← degRight_apply_eq_weight]
  exact ⟨fun h ↦ ⟨fun _ hd ↦ (h hd).1, fun _ hd ↦ (h hd).2⟩,
    fun ⟨hL, hR⟩ _ hd ↦ ⟨hL hd, hR hd⟩⟩

/-- Every monomial `monomial d c` with `degLeft d = n` and `degRight d = n` belongs to
`diagonalSubmodule R σ τ n`. -/
theorem monomial_mem_diagonalSubmodule {d : σ ⊕ τ →₀ ℕ} {n : ℕ} (c : R)
    (hL : degLeft d = n) (hR : degRight d = n) :
    monomial d c ∈ diagonalSubmodule R σ τ n := by
  classical
  rw [mem_diagonalSubmodule_iff]
  intro d' hd'
  rw [coeff_monomial] at hd'
  split_ifs at hd' with h
  · subst h
    exact ⟨hL, hR⟩
  · exact False.elim (hd' rfl)

/-- For a nonzero scalar `c ≠ 0`, `monomial d c` belongs to `diagonalSubmodule R σ τ n` if and
only if `degLeft d = n` and `degRight d = n`. -/
@[simp, grind =]
theorem monomial_mem_diagonalSubmodule_iff {d : σ ⊕ τ →₀ ℕ} {n : ℕ} {c : R} (hc : c ≠ 0) :
    monomial d c ∈ diagonalSubmodule R σ τ n ↔ degLeft d = n ∧ degRight d = n := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hL, hR⟩ ↦ monomial_mem_diagonalSubmodule c hL hR⟩
  rw [mem_diagonalSubmodule_iff] at h
  exact h (by simpa [coeff_monomial] using hc)

/-- Over a nontrivial semiring `R`, no left indeterminate `X (Sum.inl i)` belongs to
`diagonalSubmodule R σ τ n` for any `n : ℕ`. -/
theorem X_inl_notMem_diagonalSubmodule [Nontrivial R] (i : σ) (n : ℕ) :
    (X (Sum.inl i) : MvPolynomial (σ ⊕ τ) R) ∉ diagonalSubmodule R σ τ n := by
  intro h
  rw [X, monomial_mem_diagonalSubmodule_iff one_ne_zero, degLeft_single_inl,
    degRight_single_inl] at h
  omega

/-- Over a nontrivial semiring `R`, no right indeterminate `X (Sum.inr j)` belongs to
`diagonalSubmodule R σ τ n` for any `n : ℕ`. -/
theorem X_inr_notMem_diagonalSubmodule [Nontrivial R] (j : τ) (n : ℕ) :
    (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R) ∉ diagonalSubmodule R σ τ n := by
  intro h
  rw [X, monomial_mem_diagonalSubmodule_iff one_ne_zero, degLeft_single_inr,
    degRight_single_inr] at h
  omega

end SegreSubalgebra

/-- Every Segre generator `segreGen i j` is homogeneous of total degree `2`. -/
theorem isHomogeneous_segreGen (i : σ) (j : τ) :
    IsHomogeneous (segreGen (R := R) i j) 2 := by
  rw [segreGen_eq_monomial]
  exact isHomogeneous_monomial 1 (degree_segreExponent (i, j))

/-- Every Segre generator `segreGen i j` is weighted-homogeneous of degree `1` for the left weight
`Sum.elim 1 0`. -/
theorem isWeightedHomogeneous_left_segreGen (i : σ) (j : τ) :
    IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) (segreGen (R := R) i j) 1 := by
  rw [segreGen_eq_monomial]
  refine isWeightedHomogeneous_monomial _ _ 1 ?_
  rw [← degLeft_apply_eq_weight, degLeft_segreExponent]

/-- Every Segre generator `segreGen i j` is weighted-homogeneous of degree `1` for the right
weight `Sum.elim 0 1`. -/
theorem isWeightedHomogeneous_right_segreGen (i : σ) (j : τ) :
    IsWeightedHomogeneous (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) (segreGen (R := R) i j) 1 := by
  rw [segreGen_eq_monomial]
  refine isWeightedHomogeneous_monomial _ _ 1 ?_
  rw [← degRight_apply_eq_weight, degRight_segreExponent]

/-- Every Segre generator `segreGen i j` lies in the first diagonal bidegree submodule
`SegreSubalgebra.diagonalSubmodule R σ τ 1`. -/
theorem segreGen_mem_diagonalSubmodule (i : σ) (j : τ) :
    segreGen (R := R) i j ∈ SegreSubalgebra.diagonalSubmodule R σ τ 1 := by
  rw [segreGen_eq_monomial]
  exact SegreSubalgebra.monomial_mem_diagonalSubmodule 1
    (degLeft_segreExponent (i, j)) (degRight_segreExponent (i, j))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `segreSubalgebra R σ τ` is a homogeneous subalgebra of `MvPolynomial (σ ⊕ τ) R` with respect
to the standard total-degree grading `homogeneousSubmodule (σ ⊕ τ) R`. -/
theorem isHomogeneous_segreSubalgebra :
    DirectSum.SetLike.IsHomogeneous (homogeneousSubmodule (σ ⊕ τ) R) (segreSubalgebra R σ τ) := by
  rw [segreSubalgebra_def]
  refine Algebra.isHomogeneous_adjoin (𝒜 := homogeneousSubmodule (σ ⊕ τ) R) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨2, isHomogeneous_segreGen i j⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- `segreSubalgebra R σ τ` is a homogeneous subalgebra of `MvPolynomial (σ ⊕ τ) R` with respect
to the left-degree weighted grading `weightedHomogeneousSubmodule R (Sum.elim 1 0)`. -/
theorem isWeightedHomogeneous_left_segreSubalgebra :
    DirectSum.SetLike.IsHomogeneous
      (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))
      (segreSubalgebra R σ τ) := by
  rw [segreSubalgebra_def]
  refine Algebra.isHomogeneous_adjoin ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨1, isWeightedHomogeneous_left_segreGen i j⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- `segreSubalgebra R σ τ` is a homogeneous subalgebra of `MvPolynomial (σ ⊕ τ) R` with respect
to the right-degree weighted grading `weightedHomogeneousSubmodule R (Sum.elim 0 1)`. -/
theorem isWeightedHomogeneous_right_segreSubalgebra :
    DirectSum.SetLike.IsHomogeneous
      (weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)))
      (segreSubalgebra R σ τ) := by
  rw [segreSubalgebra_def]
  refine Algebra.isHomogeneous_adjoin ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨1, isWeightedHomogeneous_right_segreGen i j⟩

namespace SegreSubalgebra

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The induced total-degree grading on `segreSubalgebra R σ τ` is internal. -/
theorem isInternal_grading_total :
    DirectSum.IsInternal ((segreSubalgebra R σ τ).grading (homogeneousSubmodule (σ ⊕ τ) R)) :=
  Subalgebra.isInternal_grading isHomogeneous_segreSubalgebra

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The `ℕ`-graded `R`-algebra structure on `segreSubalgebra R σ τ` induced by the ambient
total-degree grading `homogeneousSubmodule (σ ⊕ τ) R`. -/
@[instance_reducible]
noncomputable def gradedAlgebraTotal :
    GradedAlgebra ((segreSubalgebra R σ τ).grading (homogeneousSubmodule (σ ⊕ τ) R)) :=
  Subalgebra.gradedAlgebra isHomogeneous_segreSubalgebra

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Unfolding equation for `gradedAlgebraTotal`. -/
theorem gradedAlgebraTotal_def :
    gradedAlgebraTotal (R := R) (σ := σ) (τ := τ) =
      Subalgebra.gradedAlgebra isHomogeneous_segreSubalgebra :=
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra gradedAlgebraTotal in
/-- Coercing the `m`-th component of `x : segreSubalgebra R σ τ` under `gradedAlgebraTotal`
agrees with the ambient `m`-th homogeneous component. -/
theorem coe_decompose_grading_total (x : segreSubalgebra R σ τ) (m : ℕ) :
    ((DirectSum.decompose ((segreSubalgebra R σ τ).grading (homogeneousSubmodule (σ ⊕ τ) R)) x m :
        segreSubalgebra R σ τ) : MvPolynomial (σ ⊕ τ) R) =
      homogeneousComponent m (x : MvPolynomial (σ ⊕ τ) R) := by
  exact (Subalgebra.coe_decompose_grading _ _ x m).trans (decomposition.decompose'_apply _ m)

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The induced left-degree weighted grading on `segreSubalgebra R σ τ` is internal. -/
theorem isInternal_grading_left :
    DirectSum.IsInternal
      ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) :=
  Subalgebra.isInternal_grading isWeightedHomogeneous_left_segreSubalgebra

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The `ℕ`-graded `R`-algebra structure on `segreSubalgebra R σ τ` induced by the ambient
left-degree weighted grading `weightedHomogeneousSubmodule R (Sum.elim 1 0)`. -/
@[instance_reducible]
noncomputable def gradedAlgebraLeft :
    GradedAlgebra
      ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) :=
  Subalgebra.gradedAlgebra isWeightedHomogeneous_left_segreSubalgebra

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Unfolding equation for `gradedAlgebraLeft`. -/
theorem gradedAlgebraLeft_def :
    gradedAlgebraLeft (R := R) (σ := σ) (τ := τ) =
      Subalgebra.gradedAlgebra isWeightedHomogeneous_left_segreSubalgebra :=
  rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra gradedAlgebraLeft in
/-- Coercing the `n`-th component of `x : segreSubalgebra R σ τ` under `gradedAlgebraLeft`
agrees with the ambient `n`-th left-weighted homogeneous component. -/
theorem coe_decompose_grading_left (x : segreSubalgebra R σ τ) (n : ℕ) :
    ((DirectSum.decompose
        ((segreSubalgebra R σ τ).grading
          (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) x n :
        segreSubalgebra R σ τ) : MvPolynomial (σ ⊕ τ) R) =
      weightedHomogeneousComponent (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) n
        (x : MvPolynomial (σ ⊕ τ) R) := by
  exact (Subalgebra.coe_decompose_grading _ _ x n).trans
    (weightedDecomposition.decompose'_apply R _ _ n)

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The induced right-degree weighted grading on `segreSubalgebra R σ τ` is internal. -/
theorem isInternal_grading_right :
    DirectSum.IsInternal
      ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)))) :=
  Subalgebra.isInternal_grading isWeightedHomogeneous_right_segreSubalgebra

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The `ℕ`-graded `R`-algebra structure on `segreSubalgebra R σ τ` induced by the ambient
right-degree weighted grading `weightedHomogeneousSubmodule R (Sum.elim 0 1)`. -/
@[instance_reducible]
noncomputable def gradedAlgebraRight :
    GradedAlgebra
      ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)))) :=
  Subalgebra.gradedAlgebra isWeightedHomogeneous_right_segreSubalgebra

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Unfolding equation for `gradedAlgebraRight`. -/
theorem gradedAlgebraRight_def :
    gradedAlgebraRight (R := R) (σ := σ) (τ := τ) =
      Subalgebra.gradedAlgebra isWeightedHomogeneous_right_segreSubalgebra :=
  rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra gradedAlgebraRight in
/-- Coercing the `n`-th component of `x : segreSubalgebra R σ τ` under `gradedAlgebraRight`
agrees with the ambient `n`-th right-weighted homogeneous component. -/
theorem coe_decompose_grading_right (x : segreSubalgebra R σ τ) (n : ℕ) :
    ((DirectSum.decompose
        ((segreSubalgebra R σ τ).grading
          (weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)))) x n :
        segreSubalgebra R σ τ) : MvPolynomial (σ ⊕ τ) R) =
      weightedHomogeneousComponent (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) n
        (x : MvPolynomial (σ ⊕ τ) R) := by
  exact (Subalgebra.coe_decompose_grading _ _ x n).trans
    (weightedDecomposition.decompose'_apply R _ _ n)

end SegreSubalgebra

private lemma degLeft_eq_degRight_of_mem_segreSubalgebra {a : MvPolynomial (σ ⊕ τ) R}
    (ha : a ∈ segreSubalgebra R σ τ) :
    ∀ ⦃d : σ ⊕ τ →₀ ℕ⦄, a.coeff d ≠ 0 → degLeft d = degRight d := by
  rw [segreSubalgebra_def] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    intro d hd
    dsimp only at hd
    classical
    rw [segreGen_eq_monomial, coeff_monomial] at hd
    split_ifs at hd with h
    · subst h
      rw [degLeft_segreExponent, degRight_segreExponent]
    · exact False.elim (hd rfl)
  | algebraMap r =>
    intro d hd
    classical
    rw [algebraMap_eq, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      rw [map_zero, map_zero]
    · exact False.elim (hd rfl)
  | add x y _ _ hx hy =>
    intro d hd
    rw [AddMonoidAlgebra.coeff_add, add_apply] at hd
    by_cases hx0 : x.coeff d = 0
    · rw [hx0, zero_add] at hd
      exact hy hd
    · exact hx hx0
  | mul x y _ _ hx hy =>
    intro d hd
    classical
    rw [coeff_mul] at hd
    obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [← Finset.mem_antidiagonal.mp hmem, map_add, map_add,
      hx (left_ne_zero_of_mul hne), hy (right_ne_zero_of_mul hne)]

/-- For every `a ∈ segreSubalgebra R σ τ` and `n : ℕ`, the `(2 * n + 1)`-th total-degree
homogeneous component of `a` vanishes. -/
@[simp, grind =]
theorem homogeneousComponent_odd_of_mem_segreSubalgebra {a : MvPolynomial (σ ⊕ τ) R}
    (ha : a ∈ segreSubalgebra R σ τ) (n : ℕ) :
    homogeneousComponent (2 * n + 1) a = 0 := by
  ext d
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hd
  · by_contra ha0
    have hbal := degLeft_eq_degRight_of_mem_segreSubalgebra ha ha0
    have hdeg := degLeft_add_degRight d
    omega
  · rfl

/-- For every `a ∈ segreSubalgebra R σ τ` and `n : ℕ`, the `(2 * n)`-th total-degree homogeneous
component of `a` coincides with its `n`-th left-degree weighted homogeneous component. -/
theorem homogeneousComponent_two_mul_eq_weighted_left {a : MvPolynomial (σ ⊕ τ) R}
    (ha : a ∈ segreSubalgebra R σ τ) (n : ℕ) :
    homogeneousComponent (2 * n) a =
      weightedHomogeneousComponent (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) n a := by
  ext d
  rw [coeff_homogeneousComponent, coeff_weightedHomogeneousComponent, ← degLeft_apply_eq_weight]
  by_cases ha0 : a.coeff d = 0
  · split_ifs <;> simp only [ha0]
  · have hbal := degLeft_eq_degRight_of_mem_segreSubalgebra ha ha0
    have hdeg := degLeft_add_degRight d
    have heq : d.degree = 2 * n ↔ degLeft d = n := by omega
    simp only [heq]

/-- For every `a ∈ segreSubalgebra R σ τ` and `n : ℕ`, the `(2 * n)`-th total-degree homogeneous
component of `a` coincides with its `n`-th right-degree weighted homogeneous component. -/
theorem homogeneousComponent_two_mul_eq_weighted_right {a : MvPolynomial (σ ⊕ τ) R}
    (ha : a ∈ segreSubalgebra R σ τ) (n : ℕ) :
    homogeneousComponent (2 * n) a =
      weightedHomogeneousComponent (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) n a := by
  ext d
  rw [coeff_homogeneousComponent, coeff_weightedHomogeneousComponent, ← degRight_apply_eq_weight]
  by_cases ha0 : a.coeff d = 0
  · split_ifs <;> simp only [ha0]
  · have hbal := degLeft_eq_degRight_of_mem_segreSubalgebra ha ha0
    have hdeg := degLeft_add_degRight d
    have heq : d.degree = 2 * n ↔ degRight d = n := by omega
    simp only [heq]

/-- For every `a ∈ segreSubalgebra R σ τ` and `n : ℕ`, the `(2 * n)`-th total-degree homogeneous
component of `a` belongs to `SegreSubalgebra.diagonalSubmodule R σ τ n`. -/
theorem homogeneousComponent_two_mul_mem_diagonalSubmodule {a : MvPolynomial (σ ⊕ τ) R}
    (ha : a ∈ segreSubalgebra R σ τ) (n : ℕ) :
    homogeneousComponent (2 * n) a ∈ SegreSubalgebra.diagonalSubmodule R σ τ n := by
  rw [SegreSubalgebra.diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [homogeneousComponent_two_mul_eq_weighted_left ha n]
    exact weightedHomogeneousComponent_mem _ a n
  · rw [homogeneousComponent_two_mul_eq_weighted_right ha n]
    exact weightedHomogeneousComponent_mem _ a n

namespace SegreSubalgebra

private lemma exists_add_segreExponent_of_pos {d : σ ⊕ τ →₀ ℕ}
    (hL : 0 < degLeft d) (hR : 0 < degRight d) :
    ∃ (i : σ) (j : τ) (d' : σ ⊕ τ →₀ ℕ),
      d = d' + segreExponent (i, j) ∧
        degLeft d' + 1 = degLeft d ∧ degRight d' + 1 = degRight d := by
  classical
  have hL0 : ¬ ∀ i : σ, d (Sum.inl i) = 0 := degLeft_eq_zero_iff.not.mp hL.ne'
  push Not at hL0
  obtain ⟨i, hi⟩ := hL0
  have hR0 : ¬ ∀ j : τ, d (Sum.inr j) = 0 := degRight_eq_zero_iff.not.mp hR.ne'
  push Not at hR0
  obtain ⟨j, hj⟩ := hR0
  have hle : segreExponent (i, j) ≤ d := by
    intro v
    rw [segreExponent_def, add_apply]
    cases v with
    | inl i' =>
      simp only [Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      split_ifs with h
      · subst h
        exact Nat.one_le_iff_ne_zero.mpr hi
      · exact Nat.zero_le _
    | inr j' =>
      simp only [Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      split_ifs with h
      · subst h
        exact Nat.one_le_iff_ne_zero.mpr hj
      · exact Nat.zero_le _
  refine ⟨i, j, d - segreExponent (i, j), (tsub_add_cancel_of_le hle).symm, ?_, ?_⟩
  · have h := congrArg degLeft (tsub_add_cancel_of_le hle)
    rwa [map_add, degLeft_segreExponent] at h
  · have h := congrArg degRight (tsub_add_cancel_of_le hle)
    rwa [map_add, degRight_segreExponent] at h

/-- The degree-`0` diagonal bidegree submodule `diagonalSubmodule R σ τ 0` is the scalar submodule
`1 = R • 1`. -/
@[simp]
theorem diagonalSubmodule_zero : diagonalSubmodule R σ τ 0 = 1 := by
  classical
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [Submodule.mem_one]
    refine ⟨p.coeff 0, ?_⟩
    ext d
    rw [algebraMap_eq, coeff_C]
    split_ifs with hd
    · subst hd
      rfl
    · symm
      by_contra hne
      exact hd (eq_zero_iff_degLeft_eq_zero_and_degRight_eq_zero.mpr (hp hne))
  · rw [Submodule.one_le]
    simpa only [monomial_zero', C_1] using
      monomial_mem_diagonalSubmodule (R := R) (d := (0 : σ ⊕ τ →₀ ℕ)) 1
        (map_zero degLeft) (map_zero degRight)

/-- The degree-`1` diagonal bidegree submodule `diagonalSubmodule R σ τ 1` equals the `R`-linear
span of all Segre generators `segreGen p.1 p.2`. -/
theorem diagonalSubmodule_one :
    diagonalSubmodule R σ τ 1 = Submodule.span R (Set.range fun p : σ × τ ↦ segreGen p.1 p.2) := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [← p.support_sum_monomial_coeff]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hcoeff : p.coeff d ≠ 0 := mem_support_iff.mp hd
    obtain ⟨hL, hR⟩ := hp hcoeff
    obtain ⟨i, j, d', rfl, hdL, hdR⟩ :=
      exists_add_segreExponent_of_pos (d := d) (by omega) (by omega)
    have hd'0 : d' = 0 :=
      eq_zero_iff_degLeft_eq_zero_and_degRight_eq_zero.mpr ⟨by omega, by omega⟩
    subst hd'0
    have hmon : monomial (0 + segreExponent (i, j)) (p.coeff (0 + segreExponent (i, j))) =
        p.coeff (segreExponent (i, j)) • segreGen (R := R) i j := by
      rw [zero_add, segreGen_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact segreGen_mem_diagonalSubmodule i j

/-- Multiplication in `MvPolynomial (σ ⊕ τ) R` carries `diagonalSubmodule R σ τ m` and
`diagonalSubmodule R σ τ n` into `diagonalSubmodule R σ τ (m + n)`. -/
theorem diagonalSubmodule_mul_le (m n : ℕ) :
    diagonalSubmodule R σ τ m * diagonalSubmodule R σ τ n ≤
      diagonalSubmodule R σ τ (m + n) := by
  rw [diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule m,
    diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule n,
    diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule (m + n)]
  exact le_inf
    ((mul_le_mul' inf_le_left inf_le_left).trans (weightedHomogeneousSubmodule_mul _ m n))
    ((mul_le_mul' inf_le_right inf_le_right).trans (weightedHomogeneousSubmodule_mul _ m n))

/-- Every `n`-th diagonal bidegree submodule equals the `n`-th submodule power of
`diagonalSubmodule R σ τ 1`. -/
theorem diagonalSubmodule_eq_pow (n : ℕ) :
    diagonalSubmodule R σ τ n = diagonalSubmodule R σ τ 1 ^ n := by
  induction n with
  | zero => rw [diagonalSubmodule_zero, pow_zero]
  | succ n ih =>
    refine le_antisymm (fun p hp ↦ ?_) ?_
    · rw [← p.support_sum_monomial_coeff]
      refine Submodule.sum_mem _ fun d hd ↦ ?_
      have hcoeff : p.coeff d ≠ 0 := mem_support_iff.mp hd
      obtain ⟨hL, hR⟩ := hp hcoeff
      obtain ⟨i, j, d', hd_eq, hdL, hdR⟩ :=
        exists_add_segreExponent_of_pos (d := d) (by omega) (by omega)
      have hfac : monomial d (p.coeff d) = monomial d' (p.coeff d) * segreGen i j := by
        rw [hd_eq, segreGen_eq_monomial, monomial_mul_monomial, mul_one]
      rw [hfac, pow_succ]
      refine Submodule.mul_mem_mul ?_ (segreGen_mem_diagonalSubmodule i j)
      rw [← ih]
      exact monomial_mem_diagonalSubmodule (p.coeff d) (by omega) (by omega)
    · rw [pow_succ, ← ih]
      exact diagonalSubmodule_mul_le n 1

/-- Every diagonal bidegree submodule `diagonalSubmodule R σ τ n` is contained in
`segreSubalgebra R σ τ`. -/
theorem diagonalSubmodule_le_segreSubalgebra (n : ℕ) :
    diagonalSubmodule R σ τ n ≤ (segreSubalgebra R σ τ).toSubmodule := by
  have h1 : diagonalSubmodule R σ τ 1 ≤ (segreSubalgebra R σ τ).toSubmodule := by
    rw [diagonalSubmodule_one, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact segreGen_mem_segreSubalgebra i j
  rw [diagonalSubmodule_eq_pow]
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact (segreSubalgebra R σ τ).one_mem
  | succ n ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr fun _ hx _ hy ↦ (segreSubalgebra R σ τ).mul_mem (ih hx) (h1 hy)

/-- `diagonalSubmodule R σ τ n` equals the intersection of `segreSubalgebra R σ τ` with the
total-degree-`(2 * n)` homogeneous submodule of `MvPolynomial (σ ⊕ τ) R`. -/
theorem diagonalSubmodule_eq_inf_homogeneousSubmodule (n : ℕ) :
    diagonalSubmodule R σ τ n =
      (segreSubalgebra R σ τ).toSubmodule ⊓ homogeneousSubmodule (σ ⊕ τ) R (2 * n) := by
  refine le_antisymm (le_inf (diagonalSubmodule_le_segreSubalgebra n) fun p hp d hd ↦ ?_)
    fun a ⟨ha₁, ha₂⟩ ↦ ?_
  · rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, ← degLeft_add_degRight, (hp hd).1, (hp hd).2]
    ring
  · rw [← homogeneousComponent_eq_self ha₂]
    exact homogeneousComponent_two_mul_mem_diagonalSubmodule ha₁ n

/-- `diagonalSubmodule R σ τ n` equals the intersection of `segreSubalgebra R σ τ` with the
left-degree-`n` weighted homogeneous submodule of `MvPolynomial (σ ⊕ τ) R`. -/
theorem diagonalSubmodule_eq_inf_weightedLeft (n : ℕ) :
    diagonalSubmodule R σ τ n =
      (segreSubalgebra R σ τ).toSubmodule ⊓
        weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) n := by
  refine le_antisymm
    (le_inf (diagonalSubmodule_le_segreSubalgebra n)
      ((diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule n).trans_le inf_le_left))
    fun a ⟨ha₁, ha₂⟩ ↦ ?_
  rw [← weightedHomogeneousComponent_eq_self ha₂,
    ← homogeneousComponent_two_mul_eq_weighted_left ha₁ n]
  exact homogeneousComponent_two_mul_mem_diagonalSubmodule ha₁ n

/-- `diagonalSubmodule R σ τ n` equals the intersection of `segreSubalgebra R σ τ` with the
right-degree-`n` weighted homogeneous submodule of `MvPolynomial (σ ⊕ τ) R`. -/
theorem diagonalSubmodule_eq_inf_weightedRight (n : ℕ) :
    diagonalSubmodule R σ τ n =
      (segreSubalgebra R σ τ).toSubmodule ⊓
        weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) n := by
  refine le_antisymm
    (le_inf (diagonalSubmodule_le_segreSubalgebra n)
      ((diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule n).trans_le inf_le_right))
    fun a ⟨ha₁, ha₂⟩ ↦ ?_
  rw [← weightedHomogeneousComponent_eq_self ha₂,
    ← homogeneousComponent_two_mul_eq_weighted_right ha₁ n]
  exact homogeneousComponent_two_mul_mem_diagonalSubmodule ha₁ n

/-- Every odd-degree piece `(segreSubalgebra R σ τ).grading (homogeneousSubmodule (σ ⊕ τ) R)
(2 * n + 1)` of the induced total-degree grading vanishes. -/
@[simp]
theorem grading_homogeneousSubmodule_odd (n : ℕ) :
    (segreSubalgebra R σ τ).grading (homogeneousSubmodule (σ ⊕ τ) R) (2 * n + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  rw [ZeroMemClass.coe_zero, ← homogeneousComponent_odd_of_mem_segreSubalgebra a.property n]
  exact (homogeneousComponent_eq_self (Subalgebra.mem_grading_iff _ _ |>.mp ha)).symm

/-- Pushing forward the `(2 * n)`-th induced total-degree piece of `segreSubalgebra R σ τ` along
the subalgebra inclusion recovers `diagonalSubmodule R σ τ n`. -/
theorem map_val_grading_homogeneousSubmodule_two_mul (n : ℕ) :
    ((segreSubalgebra R σ τ).grading (homogeneousSubmodule (σ ⊕ τ) R) (2 * n)).map
        (segreSubalgebra R σ τ).val.toLinearMap =
      diagonalSubmodule R σ τ n := by
  rw [Subalgebra.map_val_grading, diagonalSubmodule_eq_inf_homogeneousSubmodule]

/-- Pushing forward the `n`-th induced left-degree piece of `segreSubalgebra R σ τ` along the
subalgebra inclusion recovers `diagonalSubmodule R σ τ n`. -/
theorem map_val_grading_weightedLeft (n : ℕ) :
    ((segreSubalgebra R σ τ).grading
          (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))) n).map
        (segreSubalgebra R σ τ).val.toLinearMap =
      diagonalSubmodule R σ τ n := by
  rw [Subalgebra.map_val_grading, diagonalSubmodule_eq_inf_weightedLeft]

/-- Pushing forward the `n`-th induced right-degree piece of `segreSubalgebra R σ τ` along the
subalgebra inclusion recovers `diagonalSubmodule R σ τ n`. -/
theorem map_val_grading_weightedRight (n : ℕ) :
    ((segreSubalgebra R σ τ).grading
          (weightedHomogeneousSubmodule R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ))) n).map
        (segreSubalgebra R σ τ).val.toLinearMap =
      diagonalSubmodule R σ τ n := by
  rw [Subalgebra.map_val_grading, diagonalSubmodule_eq_inf_weightedRight]

end SegreSubalgebra

end MvPolynomial
