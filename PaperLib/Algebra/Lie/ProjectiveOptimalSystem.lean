module

public import PaperLib.Algebra.Lie.OptimalSubalgebra

/-!
# Projective Optimal Systems of One-Dimensional Subalgebras

This module develops optimal systems of one-dimensional Lie subalgebras when the symmetry group
is trivial (`{LieEquiv.refl}`), including Schubert cell normal forms for `Module.Basis (Fin n) K L`
and projective line (`ℙ¹(K)`) parameterizations in dimension two.

## References

* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Springer (1993).
* N. Jacobson, *Lie Algebras*, Interscience / Dover (1962).
-/

@[expose] public section

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

@[simp]
theorem areConjugateUnder_singleton_refl_iff (H₁ H₂ : LieSubalgebra R L) :
    AreConjugateUnder ({LieEquiv.refl} : Set (L ≃ₗ⁅R⁆ L)) H₁ H₂ ↔ H₁ = H₂ := by
  unfold AreConjugateUnder
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    ext x
    have h' := congrArg (x ∈ ·) h
    simpa [LieSubalgebra.mem_map] using Eq.to_iff h'
  · rintro rfl
    ext x
    simp

end LieSubalgebra

namespace LieAlgebra

section Helpers

private theorem lieEquiv_refl_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) : (LieEquiv.refl : L ≃ₗ⁅R⁆ L) x = x := by
  simp

private theorem mem_oneDimSubalgebra_aux {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (x y : L) :
    y ∈ oneDimSubalgebra K x ↔ ∃ c : K, c • x = y := by
  rw [LieAlgebra.mem_oneDimSubalgebra_iff]

private theorem oneDimSubalgebra_eq_smul_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {x y : L} (hx : x ≠ 0) :
    oneDimSubalgebra K x = oneDimSubalgebra K y ↔ ∃ c : K, c ≠ 0 ∧ x = c • y := by
  constructor
  · intro h
    have hx_mem : x ∈ oneDimSubalgebra K y := by
      rw [← h]
      exact (mem_oneDimSubalgebra_aux x x).mpr ⟨1, one_smul K x⟩
    rcases (mem_oneDimSubalgebra_aux y x).mp hx_mem with ⟨c, hcx⟩
    refine ⟨c, ?_, hcx.symm⟩
    rintro rfl
    rw [zero_smul] at hcx
    exact hx hcx.symm
  · rintro ⟨c, hc, rfl⟩
    ext z
    simp only [mem_oneDimSubalgebra_aux]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a * c, by rw [mul_smul]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b * c⁻¹, by rw [mul_smul, inv_smul_smul₀ hc]⟩

private theorem smul_exists_swap {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (x y : L) : (∃ c : K, c ≠ 0 ∧ x = c • y) ↔ (∃ c : K, c ≠ 0 ∧ y = c • x) := by
  constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c⁻¹, inv_ne_zero hc, (inv_smul_smul₀ hc _).symm⟩

end Helpers

section TrivialOneDim

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

theorem isOptimalOneDimSystem_singleton_refl_iff (S : Set L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) S ↔
      (∀ x ∈ S, x ≠ 0) ∧
        (∀ x : L, x ≠ 0 → ∃ y ∈ S, ∃ c : K, c ≠ 0 ∧ x = c • y) ∧
        (∀ x ∈ S, ∀ y ∈ S, (∃ c : K, c ≠ 0 ∧ x = c • y) → x = y) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro x hx
      rcases h2 x hx with ⟨y, hy, hxy⟩
      simp only [Set.mem_singleton_iff, exists_eq_left, lieEquiv_refl_apply] at hxy
      exact ⟨y, hy, hxy⟩
    · intro x hx y hy hxy
      apply h3 x hx y hy
      simp only [Set.mem_singleton_iff, exists_eq_left, lieEquiv_refl_apply]
      exact hxy
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro x hx
      rcases h2 x hx with ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      simp only [Set.mem_singleton_iff, exists_eq_left, lieEquiv_refl_apply]
      exact hxy
    · intro x hx y hy hxy
      apply h3 x hx y hy
      simp only [Set.mem_singleton_iff, exists_eq_left, lieEquiv_refl_apply] at hxy
      exact hxy

end TrivialOneDim

section AbelianAdjoint

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

theorem ad_hom_eq_zero_of_isLieAbelian [IsLieAbelian L] : LieAlgebra.ad R L = 0 := by
  ext x y
  simp

variable {R L}

end AbelianAdjoint

section SchubertBase

variable {K L : Type*} [Semiring K] [AddCommMonoid L] [Module K L] {n : ℕ}

/-- The Schubert normal-form representative set for 1-dimensional subspaces relative to a basis:
vectors whose first nonzero coordinate is `1`. -/
def schubertOneDimSet (b : Module.Basis (Fin n) K L) : Set L :=
  {x : L | ∃ i : Fin n, b.repr x i = 1 ∧ ∀ j : Fin n, j < i → b.repr x j = 0}

@[simp]
theorem mem_schubertOneDimSet_iff (b : Module.Basis (Fin n) K L) (x : L) :
    x ∈ schubertOneDimSet b ↔
      ∃ i : Fin n, b.repr x i = 1 ∧ ∀ j : Fin n, j < i → b.repr x j = 0 := by
  rfl

end SchubertBase

section SchubertField

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {n : ℕ}

end SchubertField

section SchubertLie

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}

theorem isOptimalOneDimSystem_schubertOneDimSet (b : Module.Basis (Fin n) K L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) (schubertOneDimSet b) := by
  rw [isOptimalOneDimSystem_singleton_refl_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨i, hi, _⟩ rfl
    have h0 : b.repr (0 : L) i = 0 := by simp
    rw [h0] at hi
    exact zero_ne_one hi
  · intro x hx
    have hrepr_ne : b.repr x ≠ 0 := fun h ↦
      hx (b.repr.injective (h.trans (map_zero b.repr).symm))
    have hsupp : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.mpr hrepr_ne
    let i : Fin n := (b.repr x).support.min' hsupp
    have hi_ne : b.repr x i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
    refine ⟨(b.repr x i)⁻¹ • x, ⟨i, ?_, ?_⟩, b.repr x i, hi_ne, (smul_inv_smul₀ hi_ne x).symm⟩
    · simp only [map_smul, smul_apply, smul_eq_mul, inv_mul_cancel₀ hi_ne]
    · intro j hji
      have hj0 : b.repr x j = 0 := by
        by_contra hj
        have hj_mem : j ∈ (b.repr x).support := Finsupp.mem_support_iff.mpr hj
        exact absurd (Finset.min'_le _ j hj_mem) (not_le_of_gt hji)
      simp only [map_smul, smul_apply, smul_eq_mul, hj0, mul_zero]
  · rintro x ⟨ix, hix, hltx⟩ y ⟨iy, hiy, hlty⟩ ⟨c, hc, hxy⟩
    rcases lt_trichotomy ix iy with hlt | rfl | hgt
    · have h0 : b.repr y ix = 0 := hlty ix hlt
      have heq := congrArg (fun z : L ↦ b.repr z ix) hxy
      simp only [map_smul, smul_apply, smul_eq_mul, hix, h0, mul_zero] at heq
      exact absurd heq one_ne_zero
    · have heq := congrArg (fun z : L ↦ b.repr z ix) hxy
      simp only [map_smul, smul_apply, smul_eq_mul, hix, hiy, mul_one] at heq
      rw [hxy, ← heq, one_smul]
    · have h0 : b.repr x iy = 0 := hltx iy hgt
      have heq := congrArg (fun z : L ↦ b.repr z iy) hxy
      simp only [map_smul, smul_apply, smul_eq_mul, h0, hiy, mul_one] at heq
      exact absurd heq.symm hc

end SchubertLie

section TwoDimRing

variable {K L : Type*} [Ring K] [AddCommGroup L] [Module K L]

/-- The projective line `ℙ¹(K)` represented as vectors in a 2-dimensional `K`-module:
the point at infinity `b 1` together with the affine line `b 0 - γ • b 1` for `γ : K`. -/
noncomputable def twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) : Set L :=
  {b 1} ∪ Set.range (fun γ : K ↦ b 0 - γ • b 1)

@[simp]
theorem mem_twoDimProjectiveVecSet_iff (b : Module.Basis (Fin 2) K L) (x : L) :
    x ∈ twoDimProjectiveVecSet b ↔ x = b 1 ∨ ∃ γ : K, b 0 - γ • b 1 = x := by
  simp only [twoDimProjectiveVecSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]

end TwoDimRing

section TwoDimCommRing

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The projective line `ℙ¹(K)` of 1-dimensional Lie subalgebras associated to a 2-element basis. -/
noncomputable def twoDimProjectiveSubalgebraSet (b : Module.Basis (Fin 2) K L) :
    Set (LieSubalgebra K L) :=
  {oneDimSubalgebra K (b 1)} ∪ Set.range (fun γ : K ↦ oneDimSubalgebra K (b 0 - γ • b 1))

theorem twoDimProjectiveSubalgebraSet_def (b : Module.Basis (Fin 2) K L) :
    twoDimProjectiveSubalgebraSet b =
      {oneDimSubalgebra K (b 1)} ∪ Set.range (fun γ : K ↦ oneDimSubalgebra K (b 0 - γ • b 1)) :=
  rfl

@[simp]
theorem oneDimSubalgebra_image_twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) :
    oneDimSubalgebra K '' twoDimProjectiveVecSet b = twoDimProjectiveSubalgebraSet b := by
  ext H
  simp only [Set.mem_image, mem_twoDimProjectiveVecSet_iff, twoDimProjectiveSubalgebraSet,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨x, rfl | ⟨γ, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨γ, rfl⟩
  · rintro (rfl | ⟨γ, rfl⟩)
    · exact ⟨b 1, Or.inl rfl, rfl⟩
    · exact ⟨b 0 - γ • b 1, Or.inr ⟨γ, rfl⟩, rfl⟩

end TwoDimCommRing

section TwoDimField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private theorem repr_basis_zero (b : Module.Basis (Fin 2) K L) : b.repr (b 0) 0 = 1 := by
  simp

private theorem repr_basis_zero_one (b : Module.Basis (Fin 2) K L) : b.repr (b 0) 1 = 0 := by
  simp

private theorem repr_basis_one_zero (b : Module.Basis (Fin 2) K L) : b.repr (b 1) 0 = 0 := by
  simp

private theorem repr_basis_one_one (b : Module.Basis (Fin 2) K L) : b.repr (b 1) 1 = 1 := by
  simp

private theorem fin_two_repr_eq (b : Module.Basis (Fin 2) K L) (x : L) :
    x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
  apply b.repr.injective
  ext i
  rcases i with ⟨_ | _ | k, hk⟩
  · change b.repr x 0 = b.repr (b.repr x 0 • b 0 + b.repr x 1 • b 1) 0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      repr_basis_zero, repr_basis_one_zero, mul_one, mul_zero, add_zero]
  · change b.repr x 1 = b.repr (b.repr x 0 • b 0 + b.repr x 1 • b 1) 1
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      repr_basis_zero_one, repr_basis_one_one, mul_one, mul_zero, zero_add]
  · omega

private theorem repr_basis_one_ne_zero (b : Module.Basis (Fin 2) K L) : b 1 ≠ 0 := by
  intro h
  have heq := congrArg (fun z : L ↦ b.repr z 1) h
  simp only [repr_basis_one_one, map_zero, zero_apply] at heq
  exact one_ne_zero heq

private theorem repr_sub_smul_zero (b : Module.Basis (Fin 2) K L) (γ : K) :
    b.repr (b 0 - γ • b 1) 0 = 1 := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    repr_basis_zero, repr_basis_one_zero, mul_zero, sub_zero]

private theorem repr_sub_smul_one (b : Module.Basis (Fin 2) K L) (γ : K) :
    b.repr (b 0 - γ • b 1) 1 = -γ := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    repr_basis_zero_one, repr_basis_one_one, mul_one, zero_sub]

private theorem repr_basis_sub_smul_ne_zero (b : Module.Basis (Fin 2) K L) (γ : K) :
    b 0 - γ • b 1 ≠ 0 := by
  intro h
  have heq := congrArg (fun z : L ↦ b.repr z 0) h
  simp only [repr_sub_smul_zero, map_zero, zero_apply] at heq
  exact one_ne_zero heq

theorem isOptimalOneDimSystem_twoDimProjectiveVecSet (b : Module.Basis (Fin 2) K L) :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L)) (twoDimProjectiveVecSet b) := by
  rw [isOptimalOneDimSystem_singleton_refl_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_twoDimProjectiveVecSet_iff] at hx
    rcases hx with rfl | ⟨γ, rfl⟩
    · exact repr_basis_one_ne_zero b
    · exact repr_basis_sub_smul_ne_zero b γ
  · intro x hx
    by_cases h0 : b.repr x 0 = 0
    · have h1 : b.repr x 1 ≠ 0 := by
        intro h1
        apply hx
        rw [fin_two_repr_eq b x, h0, h1, zero_smul, zero_smul, add_zero]
      refine ⟨b 1, ?_, b.repr x 1, h1, ?_⟩
      · rw [mem_twoDimProjectiveVecSet_iff]
        exact Or.inl rfl
      · conv_lhs => rw [fin_two_repr_eq b x, h0, zero_smul, zero_add]
    · refine ⟨b 0 - (-(b.repr x 1) / b.repr x 0) • b 1, ?_, b.repr x 0, h0, ?_⟩
      · rw [mem_twoDimProjectiveVecSet_iff]
        exact Or.inr ⟨-(b.repr x 1) / b.repr x 0, rfl⟩
      · rw [smul_sub, smul_smul, mul_div_cancel₀ _ h0, neg_smul, sub_neg_eq_add]
        exact fin_two_repr_eq b x
  · intro x hx y hy ⟨c, hc, hxy⟩
    rw [mem_twoDimProjectiveVecSet_iff] at hx hy
    rcases hx with rfl | ⟨γ₁, rfl⟩ <;> rcases hy with rfl | ⟨γ₂, rfl⟩
    · rfl
    · have heq := congrArg (fun z : L ↦ b.repr z 0) hxy
      rw [repr_basis_one_zero, map_smul, smul_apply, smul_eq_mul,
        repr_sub_smul_zero, mul_one] at heq
      exact absurd heq.symm hc
    · have heq := congrArg (fun z : L ↦ b.repr z 0) hxy
      rw [repr_sub_smul_zero, map_smul, smul_apply, smul_eq_mul,
        repr_basis_one_zero, mul_zero] at heq
      exact absurd heq one_ne_zero
    · have heq := congrArg (fun z : L ↦ b.repr z 0) hxy
      rw [repr_sub_smul_zero, map_smul, smul_apply, smul_eq_mul,
        repr_sub_smul_zero, mul_one] at heq
      rw [hxy, ← heq, one_smul]

theorem isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet (b : Module.Basis (Fin 2) K L) :
    LieSubalgebra.IsOptimalSubalgebraSystem ({LieEquiv.refl} : Set (L ≃ₗ⁅K⁆ L))
      (oneDimSubalgebras K L) (twoDimProjectiveSubalgebraSet b) := by
  have hsys :=
    (isOptimalOneDimSystem_singleton_refl_iff _).mp
      (isOptimalOneDimSystem_twoDimProjectiveVecSet b)
  rcases hsys with ⟨hne, hcov, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    rw [← oneDimSubalgebra_image_twoDimProjectiveVecSet b] at hH
    rcases hH with ⟨x, hx, rfl⟩
    exact (mem_oneDimSubalgebras_iff _).mpr ⟨x, hne x hx, rfl⟩
  · intro H hH
    rcases (mem_oneDimSubalgebras_iff H).mp hH with ⟨x, hx, rfl⟩
    rcases hcov x hx with ⟨y, hy, c, hc, rfl⟩
    have hy0 : y ≠ 0 := hne y hy
    have heq : oneDimSubalgebra K (c • y) = oneDimSubalgebra K y :=
      (oneDimSubalgebra_eq_smul_iff (smul_ne_zero hc hy0)).mpr ⟨c, hc, rfl⟩
    refine ⟨oneDimSubalgebra K y, ?_, ?_⟩
    · rw [← oneDimSubalgebra_image_twoDimProjectiveVecSet b]
      exact ⟨y, hy, rfl⟩
    · simp only [LieSubalgebra.areConjugateUnder_singleton_refl_iff]
      exact heq
  · intro H₁ _ H₂ _ hconj
    simp only [LieSubalgebra.areConjugateUnder_singleton_refl_iff] at hconj
    exact hconj

theorem oneDimSubalgebra_basis_one_ne_sub_smul (b : Module.Basis (Fin 2) K L) (γ : K) :
    oneDimSubalgebra K (b 1) ≠ oneDimSubalgebra K (b 0 - γ • b 1) := by
  intro h
  rcases (oneDimSubalgebra_eq_smul_iff (repr_basis_one_ne_zero b)).mp h with ⟨c, hc, hce⟩
  have heq := congrArg (fun z : L ↦ b.repr z 0) hce
  rw [repr_basis_one_zero, map_smul, smul_apply, smul_eq_mul,
    repr_sub_smul_zero, mul_one] at heq
  exact hc heq.symm

theorem oneDimSubalgebra_basis_sub_smul_eq_iff (b : Module.Basis (Fin 2) K L) (γ₁ γ₂ : K) :
    oneDimSubalgebra K (b 0 - γ₁ • b 1) = oneDimSubalgebra K (b 0 - γ₂ • b 1) ↔ γ₁ = γ₂ := by
  constructor
  · intro h
    rcases (oneDimSubalgebra_eq_smul_iff (repr_basis_sub_smul_ne_zero b γ₁)).mp h with ⟨c, _, hce⟩
    have hc1 := congrArg (fun z : L ↦ b.repr z 0) hce
    rw [repr_sub_smul_zero, map_smul, smul_apply, smul_eq_mul,
      repr_sub_smul_zero, mul_one] at hc1
    have hγ := congrArg (fun z : L ↦ b.repr z 1) hce
    rw [repr_sub_smul_one, map_smul, smul_apply, smul_eq_mul,
      repr_sub_smul_one, ← hc1, one_mul, neg_inj] at hγ
    exact hγ
  · rintro rfl
    rfl

end TwoDimField

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

theorem isOptimalOneDimSystem_fin_two_real :
    IsOptimalOneDimSystem ({LieEquiv.refl} : Set ((Fin 2 → ℝ) ≃ₗ⁅ℝ⁆ (Fin 2 → ℝ)))
      (twoDimProjectiveVecSet (Pi.basisFun ℝ (Fin 2))) :=
  isOptimalOneDimSystem_twoDimProjectiveVecSet (Pi.basisFun ℝ (Fin 2))

theorem isOptimalSubalgebraSystem_fin_two_real :
    LieSubalgebra.IsOptimalSubalgebraSystem
      ({LieEquiv.refl} : Set ((Fin 2 → ℝ) ≃ₗ⁅ℝ⁆ (Fin 2 → ℝ)))
      (oneDimSubalgebras ℝ (Fin 2 → ℝ)) (twoDimProjectiveSubalgebraSet (Pi.basisFun ℝ (Fin 2))) :=
  isOptimalSubalgebraSystem_twoDimProjectiveSubalgebraSet (Pi.basisFun ℝ (Fin 2))

end Witnesses

section AffineLineWitness

variable (K : Type*) [CommRing K] [Nontrivial K]

/-- Lie ring instance on affine-line derivations (`EndAffineLine`). -/
local instance instLieRingEndAffineLine :
    LieRing (Module.End K (TauCeti.LieAlgebra.AffineLine K)) :=
  LieRing.ofAssociativeRing

end AffineLineWitness

end LieAlgebra
