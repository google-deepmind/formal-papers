module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.SymplecticLeftSymmetric
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic

/-!
# Compatible, Matching, and Annihilator-Valued Bilinear Structures

Coordinate-free theory of compatible, $\sigma$-matching, interchangeable, totally compatible, and
mutually annihilating $R$-bilinear multiplications on a module $V$, together with compatible
associative algebra structures, mutations, isomorphism and anti-isomorphism transport, centroid
multiplications, annihilator-valued bilinear maps and endomorphisms, and proper totally compatible
structures on associative algebras.

## Main declarations

- **Bilinear annihilators and compatibility** (`LinearMap`): `bilinAnnihilator`,
  `bilinAnnihilator_mul_eq_annihilator`, `mulSpan_mul_eq_squareSubmodule`, `IsCompatibleAssoc`,
  `isAssociative_add_iff_isCompatibleAssoc`, `isAssociative_smul_add_smul_of_isCompatibleAssoc`,
  `IsSigmaMatching`, `isSigmaMatching_one_iff`, `isSigmaMatching_swap_iff`,
  `isSigmaMatching_self_iff_isAssociative`, `IsSigmaMatching.isCompatibleAssoc`,
  `IsInterchangeable`, `isInterchangeable_refl`, `IsTotallyCompatible`,
  `isTotallyCompatible_self_iff_isAssociative`, `isTotallyCompatible_iff_forall_isSigmaMatching`,
  `isTotallyCompatible_iff_isInterchangeable_and_exists_isSigmaMatching`,
  `AreMutuallyAnnihilating`, `areMutuallyAnnihilating_iff_mulSpan_le_bilinAnnihilator`,
  `isInterchangeable_sum`, `isInterchangeable_sum_of_pairwise`, `isSigmaMatching_sum_of_forall`,
  `isTotallyCompatible_sum_of_forall`, `isSigmaMatching_sum_of_pairwise`,
  `isTotallyCompatible_sum_of_pairwise`, `isSigmaMatching_sum_right`,
  `isTotallyCompatible_sum_right`, `isAssociative_sum_of_pairwise_isCompatibleAssoc`,
  `nonAssocBilinProd2`, `interchangeableNonCompatMul₁`, `interchangeableNonCompatMul₂`.
- **Algebra structures, mutations, centroids, and proper structures** (`NonAssocAlgebra`):
  `IsSigmaMatchingStructure`, `IsInterchangeableStructure`, `IsTotallyCompatibleStructure`,
  `isSigmaMatchingStructure_add_iff_isAssociative`,
  `isTotallyCompatibleStructure_add_iff_isAssociative`, `mutationMul`, `IsAntiAut`,
  `antiAutEquivMulOpposite`, `mapBilin`, `antiMapBilin`, `AreIsomorphicStructures`,
  `AreAntiIsomorphicStructures`, `centroidMul`, `IsAnnihilatorValuedBilin`,
  `annihilatorValuedBilinOfCompl`, `isAnnihilatorValuedBilin_iff_exists_compl_bilin`,
  `IsAnnihilatorValuedMap`, `NonAssocRing.IsCentroidMap.isTotallyCompatibleStructure_centroidMul`,
  `IsAnnihilatorValuedStructure`, `isTotallyCompatibleStructure_centroidMul_add_iff`,
  `IsProperTotallyCompatibleStructure`, `isProperTotallyCompatibleStructure_of_unital`,
  `isProperTotallyCompatibleStructure_of_squareSubmodule_eq_bot`.

## References

* Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence algebra*,
  arXiv:2512.24881 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace LinearMap
private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases fin_two_eq_zero_or_one (σ 0) with h0 | h0 <;>
    rcases fin_two_eq_zero_or_one (σ 1) with h1 | h1
  · exact (Fin.zero_ne_one (σ.injective (h0.trans h1.symm))).elim
  · refine Or.inl (Equiv.ext fun i ↦ ?_)
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;> assumption
  · refine Or.inr (Equiv.ext fun i ↦ ?_)
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;> [simpa using h0; simpa using h1]
  · exact (Fin.zero_ne_one (σ.injective (h0.trans h1.symm))).elim

section BilinAnnihilator
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
/-- The two-sided annihilator `{a : V | ∀ b : V, μ a b = 0 ∧ μ b a = 0}` of `μ`. -/
def bilinAnnihilator (μ : V →ₗ[R] V →ₗ[R] V) : Submodule R V where
  carrier := {a : V | ∀ b : V, μ a b = 0 ∧ μ b a = 0}
  add_mem' {x y} hx hy b :=
    ⟨by rw [map_add, LinearMap.add_apply, (hx b).1, (hy b).1, add_zero],
      by rw [map_add, (hx b).2, (hy b).2, add_zero]⟩
  zero_mem' b := ⟨by simp, by simp⟩
  smul_mem' r {x} hx b :=
    ⟨by rw [map_smul, LinearMap.smul_apply, (hx b).1, smul_zero],
      by rw [map_smul, (hx b).2, smul_zero]⟩

theorem bilinAnnihilator_def (μ : V →ₗ[R] V →ₗ[R] V) :
    (bilinAnnihilator μ : Set V) = {a : V | ∀ b : V, μ a b = 0 ∧ μ b a = 0} := rfl

theorem mem_bilinAnnihilator_iff {μ : V →ₗ[R] V →ₗ[R] V} {a : V} :
    a ∈ bilinAnnihilator μ ↔ ∀ b : V, μ a b = 0 ∧ μ b a = 0 := Iff.rfl

@[simp] theorem bilinAnnihilator_zero : bilinAnnihilator (0 : V →ₗ[R] V →ₗ[R] V) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ ⟨rfl, rfl⟩
end BilinAnnihilator

section AlgebraBridges
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- `mulSpan (LinearMap.mul R A)` coincides with `NonAssocAlgebra.squareSubmodule R A`. -/
theorem mulSpan_mul_eq_squareSubmodule :
    mulSpan (LinearMap.mul R A) = NonAssocAlgebra.squareSubmodule R A := by
  refine le_antisymm ((mulSpan_le_iff _).mpr NonAssocAlgebra.mul_mem_squareSubmodule) ?_
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  exact fun u _ v _ ↦ mul_mem_mulSpan (LinearMap.mul R A) u v

/-- `bilinAnnihilator (LinearMap.mul R A)` coincides with `NonAssocAlgebra.annihilator R A`. -/
theorem bilinAnnihilator_mul_eq_annihilator :
    bilinAnnihilator (LinearMap.mul R A) = NonAssocAlgebra.annihilator R A := by
  ext a; simp only [mem_bilinAnnihilator_iff, mul_apply', NonAssocAlgebra.mem_annihilator_iff]
end AlgebraBridges

section CompatibilitySemiring
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  {σ : Equiv.Perm (Fin 2)} {μ μ₁ μ₂ ν : V →ₗ[R] V →ₗ[R] V}
/-- Linearized associative compatibility
`(a ·₁ b) ·₂ c + (a ·₂ b) ·₁ c = a ·₁ (b ·₂ c) + a ·₂ (b ·₁ c)` for `μ₁, μ₂`. -/
def IsCompatibleAssoc (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ a b c : V, μ₂ (μ₁ a b) c + μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) + μ₂ a (μ₁ b c)

theorem isCompatibleAssoc_def (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : IsCompatibleAssoc μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c + μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) + μ₂ a (μ₁ b c) := Iff.rfl

theorem isCompatibleAssoc_iff : IsCompatibleAssoc μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c + μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) + μ₂ a (μ₁ b c) := Iff.rfl

/-- Symmetry of `LinearMap.IsCompatibleAssoc`. -/
theorem IsCompatibleAssoc.symm (h : IsCompatibleAssoc μ₁ μ₂) : IsCompatibleAssoc μ₂ μ₁ :=
  fun a b c ↦ by rw [add_comm (μ₁ (μ₂ a b) c), h a b c, add_comm (μ₁ a (μ₂ b c))]

/-- `IsCompatibleAssoc` is symmetric in its two bilinear arguments. -/
theorem isCompatibleAssoc_comm : IsCompatibleAssoc μ₁ μ₂ ↔ IsCompatibleAssoc μ₂ μ₁ :=
  ⟨.symm, .symm⟩

/-- Scaling two compatible bilinear multiplications preserves `IsCompatibleAssoc`. -/
theorem IsCompatibleAssoc.smul (h : IsCompatibleAssoc μ₁ μ₂) (α β : R) :
    IsCompatibleAssoc (α • μ₁) (β • μ₂) := fun a b c ↦ by
  simp only [LinearMap.smul_apply, map_smul, smul_smul, mul_comm β α, ← smul_add, h a b c]

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are `σ`-matching (`σ : Equiv.Perm (Fin 2)`) if
`(a ·₁ b) ·₂ c = a ·_{σ 0} (b ·_{σ 1} c)` and `(a ·₂ b) ·₁ c = a ·_{σ 1} (b ·_{σ 0} c)`. -/
def IsSigmaMatching (σ : Equiv.Perm (Fin 2)) (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  let p : Fin 2 → V →ₗ[R] V →ₗ[R] V := ![μ₁, μ₂]
  ∀ a b c : V, μ₂ (μ₁ a b) c = p (σ 0) a (p (σ 1) b c) ∧ μ₁ (μ₂ a b) c = p (σ 1) a (p (σ 0) b c)

theorem isSigmaMatching_def (σ : Equiv.Perm (Fin 2)) (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) :
    IsSigmaMatching σ μ₁ μ₂ ↔ ∀ a b c : V,
      μ₂ (μ₁ a b) c = (![μ₁, μ₂] (σ 0)) a ((![μ₁, μ₂] (σ 1)) b c) ∧
        μ₁ (μ₂ a b) c = (![μ₁, μ₂] (σ 1)) a ((![μ₁, μ₂] (σ 0)) b c) := Iff.rfl

theorem isSigmaMatching_one_iff : IsSigmaMatching 1 μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c = μ₁ a (μ₂ b c) ∧ μ₁ (μ₂ a b) c = μ₂ a (μ₁ b c) := by
  simp only [isSigmaMatching_def, Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem isSigmaMatching_swap_iff : IsSigmaMatching (Equiv.swap 0 1) μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c = μ₂ a (μ₁ b c) ∧ μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) := by
  simp only [isSigmaMatching_def, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Symmetry of `LinearMap.IsSigmaMatching` for every `σ : Equiv.Perm (Fin 2)`. -/
theorem IsSigmaMatching.symm (h : IsSigmaMatching σ μ₁ μ₂) : IsSigmaMatching σ μ₂ μ₁ := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff] at h ⊢; exact fun a b c ↦ (h a b c).symm
  · rw [isSigmaMatching_swap_iff] at h ⊢; exact fun a b c ↦ (h a b c).symm

/-- `IsSigmaMatching σ` is symmetric in its two bilinear arguments. -/
theorem isSigmaMatching_comm : IsSigmaMatching σ μ₁ μ₂ ↔ IsSigmaMatching σ μ₂ μ₁ :=
  ⟨.symm, .symm⟩

/-- Every `σ`-matching pair of bilinear multiplications satisfies `IsCompatibleAssoc`. -/
theorem IsSigmaMatching.isCompatibleAssoc (h : IsSigmaMatching σ μ₁ μ₂) :
    IsCompatibleAssoc μ₁ μ₂ := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff] at h; exact fun a b c ↦ by rw [(h a b c).1, (h a b c).2]
  · rw [isSigmaMatching_swap_iff] at h
    exact fun a b c ↦ by rw [(h a b c).1, (h a b c).2, add_comm]

/-- Scaling two `σ`-matching bilinear multiplications preserves `IsSigmaMatching σ`. -/
theorem IsSigmaMatching.smul (h : IsSigmaMatching σ μ₁ μ₂) (α β : R) :
    IsSigmaMatching σ (α • μ₁) (β • μ₂) := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff] at h ⊢
    exact fun a b c ↦
      ⟨by simp only [LinearMap.smul_apply, map_smul, smul_smul, mul_comm β α, (h a b c).1],
        by simp only [LinearMap.smul_apply, map_smul, smul_smul, mul_comm α β, (h a b c).2]⟩
  · rw [isSigmaMatching_swap_iff] at h ⊢
    exact fun a b c ↦ ⟨by simp only [LinearMap.smul_apply, map_smul, smul_smul, (h a b c).1],
      by simp only [LinearMap.smul_apply, map_smul, smul_smul, (h a b c).2]⟩

/-- `IsSigmaMatching σ` is closed under addition in the right argument. -/
theorem IsSigmaMatching.add_right (h₁ : IsSigmaMatching σ ν μ₁) (h₂ : IsSigmaMatching σ ν μ₂) :
    IsSigmaMatching σ ν (μ₁ + μ₂) := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff] at h₁ h₂ ⊢
    exact fun a b c ↦ ⟨by simp only [LinearMap.add_apply, map_add, (h₁ a b c).1, (h₂ a b c).1],
      by simp only [LinearMap.add_apply, map_add, (h₁ a b c).2, (h₂ a b c).2]⟩
  · rw [isSigmaMatching_swap_iff] at h₁ h₂ ⊢
    exact fun a b c ↦ ⟨by simp only [LinearMap.add_apply, (h₁ a b c).1, (h₂ a b c).1],
      by simp only [LinearMap.add_apply, map_add, (h₁ a b c).2, (h₂ a b c).2]⟩

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are interchangeable if
`(a ·₁ b) ·₂ c = (a ·₂ b) ·₁ c` and `a ·₁ (b ·₂ c) = a ·₂ (b ·₁ c)` for all `a, b, c : V`. -/
def IsInterchangeable (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ a b c : V, μ₂ (μ₁ a b) c = μ₁ (μ₂ a b) c ∧ μ₁ a (μ₂ b c) = μ₂ a (μ₁ b c)

theorem isInterchangeable_def (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : IsInterchangeable μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c = μ₁ (μ₂ a b) c ∧ μ₁ a (μ₂ b c) = μ₂ a (μ₁ b c) := Iff.rfl

theorem isInterchangeable_iff : IsInterchangeable μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c = μ₁ (μ₂ a b) c ∧ μ₁ a (μ₂ b c) = μ₂ a (μ₁ b c) := Iff.rfl

/-- Every bilinear multiplication is interchangeable with itself, without associativity. -/
theorem isInterchangeable_refl (μ : V →ₗ[R] V →ₗ[R] V) : IsInterchangeable μ μ :=
  fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- Symmetry of `LinearMap.IsInterchangeable`. -/
theorem IsInterchangeable.symm (h : IsInterchangeable μ₁ μ₂) : IsInterchangeable μ₂ μ₁ :=
  fun a b c ↦ ⟨(h a b c).1.symm, (h a b c).2.symm⟩

/-- `IsInterchangeable` is symmetric in its two bilinear arguments. -/
theorem isInterchangeable_comm : IsInterchangeable μ₁ μ₂ ↔ IsInterchangeable μ₂ μ₁ :=
  ⟨.symm, .symm⟩

/-- When `(2 : R) = 0`, every interchangeable pair satisfies `IsCompatibleAssoc`. -/
theorem IsInterchangeable.isCompatibleAssoc_of_two_eq_zero (h2 : (2 : R) = 0)
    (h : IsInterchangeable μ₁ μ₂) : IsCompatibleAssoc μ₁ μ₂ := fun a b c ↦ by
  rw [(h a b c).1, (h a b c).2, ← two_smul R (μ₁ (μ₂ a b) c), ← two_smul R (μ₂ a (μ₁ b c)),
    h2, zero_smul, zero_smul]

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are totally compatible if all four mixed triple
products coincide: `(a ·₁ b) ·₂ c = (a ·₂ b) ·₁ c = a ·₁ (b ·₂ c) = a ·₂ (b ·₁ c)`. -/
def IsTotallyCompatible (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ a b c : V,
    μ₂ (μ₁ a b) c = μ₁ (μ₂ a b) c ∧ μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) ∧ μ₁ a (μ₂ b c) = μ₂ a (μ₁ b c)

theorem isTotallyCompatible_def (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : IsTotallyCompatible μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c = μ₁ (μ₂ a b) c ∧
      μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) ∧ μ₁ a (μ₂ b c) = μ₂ a (μ₁ b c) := Iff.rfl

theorem isTotallyCompatible_iff : IsTotallyCompatible μ₁ μ₂ ↔
    ∀ a b c : V, μ₂ (μ₁ a b) c = μ₁ (μ₂ a b) c ∧
      μ₁ (μ₂ a b) c = μ₁ a (μ₂ b c) ∧ μ₁ a (μ₂ b c) = μ₂ a (μ₁ b c) := Iff.rfl

/-- Symmetry of `LinearMap.IsTotallyCompatible`. -/
theorem IsTotallyCompatible.symm (h : IsTotallyCompatible μ₁ μ₂) : IsTotallyCompatible μ₂ μ₁ :=
  fun a b c ↦ let ⟨h1, h2, h3⟩ := h a b c; ⟨h1.symm, h1.trans (h2.trans h3), h3.symm⟩

/-- `IsTotallyCompatible` is symmetric in its two bilinear arguments. -/
theorem isTotallyCompatible_comm : IsTotallyCompatible μ₁ μ₂ ↔ IsTotallyCompatible μ₂ μ₁ :=
  ⟨.symm, .symm⟩

/-- Every totally compatible pair is `σ`-matching for every `σ : Equiv.Perm (Fin 2)`. -/
theorem IsTotallyCompatible.isSigmaMatching (h : IsTotallyCompatible μ₁ μ₂)
    (σ : Equiv.Perm (Fin 2)) : IsSigmaMatching σ μ₁ μ₂ := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff]
    exact fun a b c ↦ ⟨(h a b c).1.trans (h a b c).2.1, (h a b c).2.1.trans (h a b c).2.2⟩
  · rw [isSigmaMatching_swap_iff]
    exact fun a b c ↦ ⟨(h a b c).1.trans ((h a b c).2.1.trans (h a b c).2.2), (h a b c).2.1⟩

/-- Every totally compatible pair is interchangeable. -/
theorem IsTotallyCompatible.isInterchangeable (h : IsTotallyCompatible μ₁ μ₂) :
    IsInterchangeable μ₁ μ₂ := fun a b c ↦ ⟨(h a b c).1, (h a b c).2.2⟩

/-- Total compatibility holds iff `σ`-matching holds for all `σ : Equiv.Perm (Fin 2)`. -/
theorem isTotallyCompatible_iff_forall_isSigmaMatching :
    IsTotallyCompatible μ₁ μ₂ ↔ ∀ σ : Equiv.Perm (Fin 2), IsSigmaMatching σ μ₁ μ₂ := by
  refine ⟨fun h σ ↦ h.isSigmaMatching σ, fun h a b c ↦ ?_⟩
  obtain ⟨h11, h12⟩ := isSigmaMatching_one_iff.mp (h 1) a b c
  obtain ⟨_, h22⟩ := isSigmaMatching_swap_iff.mp (h (Equiv.swap 0 1)) a b c
  exact ⟨h11.trans h22.symm, h22, h22.symm.trans h12⟩

/-- Total compatibility holds iff interchangeability and some `σ`-matching hold. -/
theorem isTotallyCompatible_iff_isInterchangeable_and_exists_isSigmaMatching :
    IsTotallyCompatible μ₁ μ₂ ↔
      IsInterchangeable μ₁ μ₂ ∧ ∃ σ : Equiv.Perm (Fin 2), IsSigmaMatching σ μ₁ μ₂ := by
  refine ⟨fun h ↦ ⟨h.isInterchangeable, 1, h.isSigmaMatching 1⟩, fun ⟨hint, σ, hσ⟩ a b c ↦ ?_⟩
  obtain ⟨hi1, hi2⟩ := hint a b c
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · exact ⟨hi1, hi1.symm.trans (isSigmaMatching_one_iff.mp hσ a b c).1, hi2⟩
  · exact ⟨hi1, (isSigmaMatching_swap_iff.mp hσ a b c).2, hi2⟩

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are mutually annihilating if all four mixed triple
products vanish identically. -/
def AreMutuallyAnnihilating (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ a b c : V, μ₂ (μ₁ a b) c = 0 ∧ μ₁ (μ₂ a b) c = 0 ∧ μ₁ a (μ₂ b c) = 0 ∧ μ₂ a (μ₁ b c) = 0

theorem areMutuallyAnnihilating_def (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : AreMutuallyAnnihilating μ₁ μ₂ ↔
    ∀ a b c : V,
      μ₂ (μ₁ a b) c = 0 ∧ μ₁ (μ₂ a b) c = 0 ∧ μ₁ a (μ₂ b c) = 0 ∧ μ₂ a (μ₁ b c) = 0 := Iff.rfl

theorem areMutuallyAnnihilating_iff : AreMutuallyAnnihilating μ₁ μ₂ ↔
    ∀ a b c : V,
      μ₂ (μ₁ a b) c = 0 ∧ μ₁ (μ₂ a b) c = 0 ∧ μ₁ a (μ₂ b c) = 0 ∧ μ₂ a (μ₁ b c) = 0 := Iff.rfl

/-- Submodule characterization: `mulSpan μ₁ ≤ bilinAnnihilator μ₂` and
`mulSpan μ₂ ≤ bilinAnnihilator μ₁`. -/
theorem areMutuallyAnnihilating_iff_mulSpan_le_bilinAnnihilator :
    AreMutuallyAnnihilating μ₁ μ₂ ↔
      mulSpan μ₁ ≤ bilinAnnihilator μ₂ ∧ mulSpan μ₂ ≤ bilinAnnihilator μ₁ := by
  simp only [areMutuallyAnnihilating_iff, mulSpan_le_iff, mem_bilinAnnihilator_iff]
  exact ⟨fun h ↦ ⟨fun a b c ↦ ⟨(h a b c).1, (h c a b).2.2.2⟩,
      fun a b c ↦ ⟨(h a b c).2.1, (h c a b).2.2.1⟩⟩,
    fun ⟨h1, h2⟩ a b c ↦ ⟨(h1 a b c).1, (h2 a b c).1, (h2 b c a).2, (h1 b c a).2⟩⟩

/-- Symmetry of `LinearMap.AreMutuallyAnnihilating`. -/
theorem AreMutuallyAnnihilating.symm (h : AreMutuallyAnnihilating μ₁ μ₂) :
    AreMutuallyAnnihilating μ₂ μ₁ :=
  fun a b c ↦ ⟨(h a b c).2.1, (h a b c).1, (h a b c).2.2.2, (h a b c).2.2.1⟩

/-- Every pair of mutually annihilating bilinear multiplications is totally compatible. -/
theorem AreMutuallyAnnihilating.isTotallyCompatible (h : AreMutuallyAnnihilating μ₁ μ₂) :
    IsTotallyCompatible μ₁ μ₂ := fun a b c ↦
  let ⟨h1, h2, h3, h4⟩ := h a b c; ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩

private lemma areMutuallyAnnihilating_zero_left : AreMutuallyAnnihilating 0 μ :=
  fun _ _ _ ↦ by simp

private lemma areMutuallyAnnihilating_zero_right : AreMutuallyAnnihilating μ 0 :=
  fun _ _ _ ↦ by simp
end CompatibilitySemiring

section CompatibilityRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {σ : Equiv.Perm (Fin 2)} {μ μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V}
/-- Scaling an associative bilinear multiplication preserves associativity. -/
theorem IsAssociative.smul (h : IsAssociative μ) (α : R) : IsAssociative (α • μ) :=
  fun a b c ↦ by simp only [LinearMap.smul_apply, map_smul, smul_smul, h a b c]

/-- For associative `μ₁, μ₂`, `μ₁ + μ₂` is associative iff `IsCompatibleAssoc μ₁ μ₂` holds. -/
theorem isAssociative_add_iff_isCompatibleAssoc (h₁ : IsAssociative μ₁) (h₂ : IsAssociative μ₂) :
    IsAssociative (μ₁ + μ₂) ↔ IsCompatibleAssoc μ₁ μ₂ := by
  simp only [isAssociative_iff, isCompatibleAssoc_iff, LinearMap.add_apply, map_add]
  refine ⟨fun h a b c ↦ ?_, fun h a b c ↦ ?_⟩
  · have habc := h a b c; rw [h₁ a b c, h₂ a b c] at habc
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at habc; rw [← habc]; abel)
  · calc
      μ₁ (μ₁ a b) c + μ₂ (μ₁ a b) c + (μ₁ (μ₂ a b) c + μ₂ (μ₂ a b) c)
          = μ₁ (μ₁ a b) c + (μ₂ (μ₁ a b) c + μ₁ (μ₂ a b) c) + μ₂ (μ₂ a b) c := by abel
      _ = μ₁ a (μ₁ b c) + (μ₁ a (μ₂ b c) + μ₂ a (μ₁ b c)) + μ₂ a (μ₂ b c) := by
          rw [h₁ a b c, h a b c, h₂ a b c]
      _ = μ₁ a (μ₁ b c) + μ₂ a (μ₁ b c) + (μ₁ a (μ₂ b c) + μ₂ a (μ₂ b c)) := by abel

/-- Any `R`-linear combination `α • μ₁ + β • μ₂` of compatible associative products is
associative. -/
theorem isAssociative_smul_add_smul_of_isCompatibleAssoc (h₁ : IsAssociative μ₁)
    (h₂ : IsAssociative μ₂) (h₁₂ : IsCompatibleAssoc μ₁ μ₂) (α β : R) :
    IsAssociative (α • μ₁ + β • μ₂) :=
  (isAssociative_add_iff_isCompatibleAssoc (h₁.smul α) (h₂.smul β)).mpr (h₁₂.smul α β)

/-- A bilinear multiplication is `σ`-matching with itself iff it is associative. -/
theorem isSigmaMatching_self_iff_isAssociative : IsSigmaMatching σ μ μ ↔ IsAssociative μ := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl <;>
    simp only [isSigmaMatching_one_iff, isSigmaMatching_swap_iff, isAssociative_iff, and_self]

/-- A bilinear multiplication is totally compatible with itself iff it is associative. -/
theorem isTotallyCompatible_self_iff_isAssociative : IsTotallyCompatible μ μ ↔ IsAssociative μ :=
  isTotallyCompatible_iff_forall_isSigmaMatching.trans
    ⟨fun h ↦ isSigmaMatching_self_iff_isAssociative.mp (h 1),
      fun h _ ↦ isSigmaMatching_self_iff_isAssociative.mpr h⟩
end CompatibilityRing

section FiniteLinearCombinationsSemiring
variable {ι R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
/-- Finite linear combinations of bilinear multiplications that are pairwise interchangeable on
distinct indices remain interchangeable, without associativity on overlapping indices. -/
theorem isInterchangeable_sum (s₁ s₂ : Finset ι) (α β : ι → R) (μ : ι → V →ₗ[R] V →ₗ[R] V)
    (h : ∀ i ∈ s₁, ∀ j ∈ s₂, i ≠ j → IsInterchangeable (μ i) (μ j)) :
    IsInterchangeable (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) := fun a b c ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_comm (α i) (β j)]
    by_cases hij : i = j; · subst hij; rfl
    · rw [(h i hi j hj hij a b c).1]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_comm (β j) (α i)]
    by_cases hij : i = j; · subst hij; rfl
    · rw [(h i hi j hj hij a b c).2]

/-- Any two finite linear combinations of a `Pairwise`-interchangeable family are
interchangeable. -/
theorem isInterchangeable_sum_of_pairwise (s₁ s₂ : Finset ι) (α β : ι → R)
    (μ : ι → V →ₗ[R] V →ₗ[R] V) (h : Pairwise fun i j ↦ IsInterchangeable (μ i) (μ j)) :
    IsInterchangeable (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  isInterchangeable_sum s₁ s₂ α β μ fun _ _ _ _ hij ↦ h hij

/-- Finite linear combinations of bilinear multiplications that are `σ`-matching on all index pairs
`(i, j) ∈ s₁ ×ˢ s₂` are `σ`-matching. -/
theorem isSigmaMatching_sum_of_forall {σ : Equiv.Perm (Fin 2)} (s₁ s₂ : Finset ι)
    (α β : ι → R) (μ : ι → V →ₗ[R] V →ₗ[R] V)
    (h : ∀ i ∈ s₁, ∀ j ∈ s₂, IsSigmaMatching σ (μ i) (μ j)) :
    IsSigmaMatching σ (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff]; intro a b c
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [mul_comm (α i) (β j), (isSigmaMatching_one_iff.mp (h i hi j hj) a b c).1]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [mul_comm (β j) (α i), (isSigmaMatching_one_iff.mp (h i hi j hj) a b c).2]
  · rw [isSigmaMatching_swap_iff]; intro a b c
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    exact ⟨Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [(isSigmaMatching_swap_iff.mp (h i hi j hj) a b c).1],
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [(isSigmaMatching_swap_iff.mp (h i hi j hj) a b c).2]⟩

/-- Finite linear combinations of bilinear multiplications that are totally compatible on all index
pairs `(i, j) ∈ s₁ ×ˢ s₂` are totally compatible. -/
theorem isTotallyCompatible_sum_of_forall (s₁ s₂ : Finset ι) (α β : ι → R)
    (μ : ι → V →ₗ[R] V →ₗ[R] V) (h : ∀ i ∈ s₁, ∀ j ∈ s₂, IsTotallyCompatible (μ i) (μ j)) :
    IsTotallyCompatible (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  isTotallyCompatible_iff_forall_isSigmaMatching.mpr fun σ ↦
    isSigmaMatching_sum_of_forall s₁ s₂ α β μ fun i hi j hj ↦ (h i hi j hj).isSigmaMatching σ

private lemma isCompatibleAssoc_sum_right {ν : V →ₗ[R] V →ₗ[R] V} (s : Finset ι) (α : ι → R)
    (μ : ι → V →ₗ[R] V →ₗ[R] V) (h : ∀ i ∈ s, IsCompatibleAssoc ν (μ i)) :
    IsCompatibleAssoc ν (∑ i ∈ s, α i • μ i) := fun a b c ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, ← Finset.sum_add_distrib,
    ← smul_add]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (α i • ·) (h i hi a b c)

/-- If `ν` is `σ`-matching with every `μ i` (`i ∈ s`), then `ν` is `σ`-matching with
`∑ i ∈ s, α i • μ i`. -/
theorem isSigmaMatching_sum_right {σ : Equiv.Perm (Fin 2)} {ν : V →ₗ[R] V →ₗ[R] V}
    (s : Finset ι) (α : ι → R) (μ : ι → V →ₗ[R] V →ₗ[R] V)
    (h : ∀ i ∈ s, IsSigmaMatching σ ν (μ i)) :
    IsSigmaMatching σ ν (∑ i ∈ s, α i • μ i) := by
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff]; intro a b c
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact ⟨Finset.sum_congr rfl fun i hi ↦
        congrArg (α i • ·) (isSigmaMatching_one_iff.mp (h i hi) a b c).1,
      Finset.sum_congr rfl fun i hi ↦
        congrArg (α i • ·) (isSigmaMatching_one_iff.mp (h i hi) a b c).2⟩
  · rw [isSigmaMatching_swap_iff]; intro a b c
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact ⟨Finset.sum_congr rfl fun i hi ↦
        congrArg (α i • ·) (isSigmaMatching_swap_iff.mp (h i hi) a b c).1,
      Finset.sum_congr rfl fun i hi ↦
        congrArg (α i • ·) (isSigmaMatching_swap_iff.mp (h i hi) a b c).2⟩

/-- If `ν` is totally compatible with every `μ i` (`i ∈ s`), then `ν` is totally compatible with
`∑ i ∈ s, α i • μ i`. -/
theorem isTotallyCompatible_sum_right {ν : V →ₗ[R] V →ₗ[R] V} (s : Finset ι) (α : ι → R)
    (μ : ι → V →ₗ[R] V →ₗ[R] V) (h : ∀ i ∈ s, IsTotallyCompatible ν (μ i)) :
    IsTotallyCompatible ν (∑ i ∈ s, α i • μ i) :=
  isTotallyCompatible_iff_forall_isSigmaMatching.mpr fun σ ↦
    isSigmaMatching_sum_right s α μ fun i hi ↦ (h i hi).isSigmaMatching σ
end FiniteLinearCombinationsSemiring

section FiniteLinearCombinationsRing
variable {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- Finite linear combinations of bilinear multiplications that are pairwise `σ`-matching on
distinct indices and associative on overlapping nonzero-coefficient indices are `σ`-matching. -/
theorem isSigmaMatching_sum_of_pairwise {σ : Equiv.Perm (Fin 2)} (s₁ s₂ : Finset ι)
    (α β : ι → R) (μ : ι → V →ₗ[R] V →ₗ[R] V)
    (hpair : ∀ i ∈ s₁, ∀ j ∈ s₂, i ≠ j → IsSigmaMatching σ (μ i) (μ j))
    (hdiag : ∀ i ∈ s₁, i ∈ s₂ → α i ≠ 0 → β i ≠ 0 → IsAssociative (μ i)) :
    IsSigmaMatching σ (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) := by
  have hterm : ∀ i ∈ s₁, ∀ j ∈ s₂, IsSigmaMatching σ (α i • μ i) (β j • μ j) := fun i hi j hj ↦ by
    by_cases hij : i = j
    · subst hij
      by_cases hα : α i = 0
      · rw [hα, zero_smul]
        exact areMutuallyAnnihilating_zero_left.isTotallyCompatible.isSigmaMatching σ
      · by_cases hβ : β i = 0
        · rw [hβ, zero_smul]
          exact areMutuallyAnnihilating_zero_right.isTotallyCompatible.isSigmaMatching σ
        · exact (isSigmaMatching_self_iff_isAssociative.mpr (hdiag i hi hj hα hβ)).smul (α i) (β i)
    · exact (hpair i hi j hj hij).smul (α i) (β j)
  rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [isSigmaMatching_one_iff]; intro a b c; simp only [LinearMap.sum_apply, map_sum]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦
        (isSigmaMatching_one_iff.mp (hterm i hi j hj) a b c).1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        (isSigmaMatching_one_iff.mp (hterm i hi j hj) a b c).2
  · rw [isSigmaMatching_swap_iff]; intro a b c; simp only [LinearMap.sum_apply, map_sum]
    exact ⟨Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        (isSigmaMatching_swap_iff.mp (hterm i hi j hj) a b c).1,
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦
        (isSigmaMatching_swap_iff.mp (hterm i hi j hj) a b c).2⟩

/-- Finite linear combinations of bilinear multiplications that are pairwise totally compatible on
distinct indices and associative on overlapping nonzero-coefficient indices are totally
compatible. -/
theorem isTotallyCompatible_sum_of_pairwise (s₁ s₂ : Finset ι) (α β : ι → R)
    (μ : ι → V →ₗ[R] V →ₗ[R] V)
    (hpair : ∀ i ∈ s₁, ∀ j ∈ s₂, i ≠ j → IsTotallyCompatible (μ i) (μ j))
    (hdiag : ∀ i ∈ s₁, i ∈ s₂ → α i ≠ 0 → β i ≠ 0 → IsAssociative (μ i)) :
    IsTotallyCompatible (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  isTotallyCompatible_iff_forall_isSigmaMatching.mpr fun σ ↦
    isSigmaMatching_sum_of_pairwise s₁ s₂ α β μ
      (fun i hi j hj hij ↦ (hpair i hi j hj hij).isSigmaMatching σ) hdiag

/-- Any finite `R`-linear combination of associative bilinear multiplications that are pairwise
compatible on distinct indices is associative. -/
theorem isAssociative_sum_of_pairwise_isCompatibleAssoc (s : Finset ι) (α : ι → R)
    (μ : ι → V →ₗ[R] V →ₗ[R] V) (hassoc : ∀ i ∈ s, IsAssociative (μ i))
    (hcomp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCompatibleAssoc (μ i) (μ j)) :
    IsAssociative (∑ i ∈ s, α i • μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, isAssociative_iff, LinearMap.zero_apply, map_zero, implies_true]
  | insert k t hkt ih =>
    rw [Finset.sum_insert hkt]
    have hk : IsAssociative (α k • μ k) := (hassoc k (Finset.mem_insert_self k t)).smul (α k)
    have ht : IsAssociative (∑ i ∈ t, α i • μ i) :=
      ih (fun i hi ↦ hassoc i (Finset.mem_insert_of_mem hi)) fun i hi j hj hij ↦
        hcomp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    refine (isAssociative_add_iff_isCompatibleAssoc hk ht).mpr <|
      isCompatibleAssoc_sum_right t α μ fun i hi ↦ ?_
    simpa only [one_smul] using
      (hcomp k (Finset.mem_insert_self k t) i (Finset.mem_insert_of_mem hi)
        fun heq ↦ hkt (heq ▸ hi)).smul (α k) 1
end FiniteLinearCombinationsRing

section SharpnessWitnesses
variable (R : Type*) [CommRing R]
/-- Two-dimensional non-associative `R`-bilinear multiplication
`(x₁, x₂) · (y₁, y₂) = (x₂ * y₁, x₁ * y₁)` on `R × R`. -/
def nonAssocBilinProd2 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x := { toFun := fun y ↦ (x.2 * y.1, x.1 * y.1)
               map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
               map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := by apply LinearMap.ext; intro; ext <;> simp [add_mul]
  map_smul' _ _ := by apply LinearMap.ext; intro; ext <;> simp [mul_assoc]

@[simp, grind =] theorem nonAssocBilinProd2_apply (x y : R × R) :
    nonAssocBilinProd2 R x y = (x.2 * y.1, x.1 * y.1) := rfl

/-- Over any nontrivial commutative ring `R`, `nonAssocBilinProd2 R` is not associative. -/
theorem not_isAssociative_nonAssocBilinProd2 [Nontrivial R] :
    ¬ IsAssociative (nonAssocBilinProd2 R) := fun hassoc ↦ by
  have h := congrArg Prod.fst (hassoc ((1 : R), 0) (1, 0) (1, 0))
  simp only [nonAssocBilinProd2_apply, mul_one, mul_zero] at h
  exact one_ne_zero h

/-- The `Fin 2`-indexed family `![0, nonAssocBilinProd2 R]` is `Pairwise` totally compatible and
`Pairwise` `σ`-matching, yet `(1 : R) • (![0, nonAssocBilinProd2 R] 1)` fails self-matching. -/
theorem pairwise_nonAssocBilinProd2_not_self_compatible [Nontrivial R] (σ : Equiv.Perm (Fin 2)) :
    (Pairwise fun i j : Fin 2 ↦
        IsTotallyCompatible (![0, nonAssocBilinProd2 R] i) (![0, nonAssocBilinProd2 R] j)) ∧
      (Pairwise fun i j : Fin 2 ↦
        IsSigmaMatching σ (![0, nonAssocBilinProd2 R] i) (![0, nonAssocBilinProd2 R] j)) ∧
      ¬ IsSigmaMatching σ ((1 : R) • (![0, nonAssocBilinProd2 R] 1))
          ((1 : R) • (![0, nonAssocBilinProd2 R] 1)) ∧
      ¬ IsTotallyCompatible ((1 : R) • (![0, nonAssocBilinProd2 R] 1))
          ((1 : R) • (![0, nonAssocBilinProd2 R] 1)) := by
  have hpair : Pairwise fun i j : Fin 2 ↦
      IsTotallyCompatible (![0, nonAssocBilinProd2 R] i) (![0, nonAssocBilinProd2 R] j) :=
    fun i j hij ↦ by
      rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j with rfl | rfl
      · exact (hij rfl).elim
      · exact areMutuallyAnnihilating_zero_left.isTotallyCompatible
      · exact areMutuallyAnnihilating_zero_right.isTotallyCompatible
      · exact (hij rfl).elim
  refine ⟨hpair, fun _ _ hij ↦ (hpair hij).isSigmaMatching σ, ?_, ?_⟩ <;>
    rw [one_smul, Matrix.cons_val_one]
  · exact isSigmaMatching_self_iff_isAssociative.not.mpr (not_isAssociative_nonAssocBilinProd2 R)
  · exact isTotallyCompatible_self_iff_isAssociative.not.mpr
      (not_isAssociative_nonAssocBilinProd2 R)

/-- First four-dimensional 3-step nilpotent associative multiplication on `R × R × R × R`. -/
def interchangeableNonCompatMul₁ :
    (R × R × R × R) →ₗ[R] (R × R × R × R) →ₗ[R] (R × R × R × R) where
  toFun x := { toFun := fun y ↦ (0, x.1 * y.1, 0, x.2.2.1 * y.1)
               map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
               map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := by apply LinearMap.ext; intro; ext <;> simp [add_mul]
  map_smul' _ _ := by apply LinearMap.ext; intro; ext <;> simp [mul_assoc]

/-- Second four-dimensional 3-step nilpotent associative multiplication on `R × R × R × R`. -/
def interchangeableNonCompatMul₂ :
    (R × R × R × R) →ₗ[R] (R × R × R × R) →ₗ[R] (R × R × R × R) where
  toFun x := { toFun := fun y ↦ (0, 0, x.1 * y.1, x.2.1 * y.1)
               map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
               map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := by apply LinearMap.ext; intro; ext <;> simp [add_mul]
  map_smul' _ _ := by apply LinearMap.ext; intro; ext <;> simp [mul_assoc]

@[simp, grind =] theorem interchangeableNonCompatMul₁_apply (x y : R × R × R × R) :
    interchangeableNonCompatMul₁ R x y = (0, x.1 * y.1, 0, x.2.2.1 * y.1) := rfl

@[simp, grind =] theorem interchangeableNonCompatMul₂_apply (x y : R × R × R × R) :
    interchangeableNonCompatMul₂ R x y = (0, 0, x.1 * y.1, x.2.1 * y.1) := rfl

variable {R} in
/-- `interchangeableNonCompatMul₁ R` and `interchangeableNonCompatMul₂ R` are associative and
interchangeable, yet fail `IsCompatibleAssoc` whenever `(2 : R) ≠ 0`. -/
theorem interchangeableNonCompatMul_properties (h2 : (2 : R) ≠ 0) :
    IsAssociative (interchangeableNonCompatMul₁ R) ∧
      IsAssociative (interchangeableNonCompatMul₂ R) ∧
      IsInterchangeable (interchangeableNonCompatMul₁ R) (interchangeableNonCompatMul₂ R) ∧
      ¬ IsCompatibleAssoc (interchangeableNonCompatMul₁ R) (interchangeableNonCompatMul₂ R) := by
  refine ⟨fun _ _ _ ↦ by ext <;> simp, fun _ _ _ ↦ by ext <;> simp,
    fun _ _ _ ↦ ⟨by ext <;> simp, by ext <;> simp⟩, fun hcomp ↦ ?_⟩
  have h := congrArg (fun z : R × R × R × R ↦ z.2.2.2)
    (hcomp (1, 0, 0, 0) (1, 0, 0, 0) (1, 0, 0, 0))
  simp only [Prod.snd_add, interchangeableNonCompatMul₁_apply, interchangeableNonCompatMul₂_apply,
    mul_one, mul_zero, add_zero] at h
  exact h2 (one_add_one_eq_two (R := R) ▸ h)
end SharpnessWitnesses

end LinearMap

namespace NonAssocAlgebra

section AssociativeStructures
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  {σ : Equiv.Perm (Fin 2)} {star star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
/-- An associative `R`-bilinear product `star` on `(A, ·)` that is `σ`-matching with `·`. -/
def IsSigmaMatchingStructure (σ : Equiv.Perm (Fin 2)) (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.IsAssociative star ∧ LinearMap.IsSigmaMatching σ (LinearMap.mul R A) star

theorem isSigmaMatchingStructure_def (σ : Equiv.Perm (Fin 2)) (star : A →ₗ[R] A →ₗ[R] A) :
    IsSigmaMatchingStructure R σ star ↔
      LinearMap.IsAssociative star ∧ LinearMap.IsSigmaMatching σ (LinearMap.mul R A) star :=
  Iff.rfl

@[simp, grind =] theorem isSigmaMatchingStructure_iff : IsSigmaMatchingStructure R σ star ↔
    LinearMap.IsAssociative star ∧ LinearMap.IsSigmaMatching σ (LinearMap.mul R A) star := Iff.rfl

/-- An associative `R`-bilinear product `star` on `(A, ·)` interchangeable with `·`. -/
def IsInterchangeableStructure (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.IsAssociative star ∧ LinearMap.IsInterchangeable (LinearMap.mul R A) star

theorem isInterchangeableStructure_def (star : A →ₗ[R] A →ₗ[R] A) :
    IsInterchangeableStructure R star ↔
      LinearMap.IsAssociative star ∧ LinearMap.IsInterchangeable (LinearMap.mul R A) star :=
  Iff.rfl

@[simp, grind =] theorem isInterchangeableStructure_iff : IsInterchangeableStructure R star ↔
    LinearMap.IsAssociative star ∧ LinearMap.IsInterchangeable (LinearMap.mul R A) star := Iff.rfl

/-- An associative `R`-bilinear product `star` on `(A, ·)` totally compatible with `·`. -/
def IsTotallyCompatibleStructure (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.IsAssociative star ∧ LinearMap.IsTotallyCompatible (LinearMap.mul R A) star

theorem isTotallyCompatibleStructure_def (star : A →ₗ[R] A →ₗ[R] A) :
    IsTotallyCompatibleStructure R star ↔
      LinearMap.IsAssociative star ∧ LinearMap.IsTotallyCompatible (LinearMap.mul R A) star :=
  Iff.rfl

@[simp, grind =] theorem isTotallyCompatibleStructure_iff : IsTotallyCompatibleStructure R star ↔
    LinearMap.IsAssociative star ∧ LinearMap.IsTotallyCompatible (LinearMap.mul R A) star := Iff.rfl

variable (A) in
/-- `LinearMap.mul R A` is a totally compatible structure on `(A, ·)`. -/
theorem isTotallyCompatibleStructure_mul :
    IsTotallyCompatibleStructure R (LinearMap.mul R A) :=
  ⟨Associative.isAssociative_mul,
    LinearMap.isTotallyCompatible_self_iff_isAssociative.mpr Associative.isAssociative_mul⟩

variable {R} in
/-- Every totally compatible structure is a `σ`-matching structure for every `σ`. -/
theorem IsTotallyCompatibleStructure.isSigmaMatchingStructure
    (h : IsTotallyCompatibleStructure R star) (σ : Equiv.Perm (Fin 2)) :
    IsSigmaMatchingStructure R σ star := ⟨h.1, h.2.isSigmaMatching σ⟩

variable {R} in
/-- Every totally compatible structure is an interchangeable structure. -/
theorem IsTotallyCompatibleStructure.isInterchangeableStructure
    (h : IsTotallyCompatibleStructure R star) : IsInterchangeableStructure R star :=
  ⟨h.1, h.2.isInterchangeable⟩

/-- `IsTotallyCompatibleStructure` holds iff `IsSigmaMatchingStructure R σ` holds for all `σ`. -/
theorem isTotallyCompatibleStructure_iff_forall_isSigmaMatchingStructure :
    IsTotallyCompatibleStructure R star ↔
      ∀ σ : Equiv.Perm (Fin 2), IsSigmaMatchingStructure R σ star := by
  rw [isTotallyCompatibleStructure_def, LinearMap.isTotallyCompatible_iff_forall_isSigmaMatching]
  exact ⟨fun ⟨ha, hm⟩ σ ↦ ⟨ha, hm σ⟩, fun h ↦ ⟨(h 1).1, fun σ ↦ (h σ).2⟩⟩

/-- `IsTotallyCompatibleStructure` holds iff interchangeable and `σ`-matching for some `σ`. -/
theorem isTotallyCompatibleStructure_iff_interchangeable_and_exists_matching :
    IsTotallyCompatibleStructure R star ↔
      IsInterchangeableStructure R star ∧
        ∃ σ : Equiv.Perm (Fin 2), IsSigmaMatchingStructure R σ star := by
  rw [isTotallyCompatibleStructure_def,
    LinearMap.isTotallyCompatible_iff_isInterchangeable_and_exists_isSigmaMatching]
  exact ⟨fun ⟨ha, hi, σ, hm⟩ ↦ ⟨⟨ha, hi⟩, σ, ha, hm⟩,
    fun ⟨⟨ha, hi⟩, σ, _, hm⟩ ↦ ⟨ha, hi, σ, hm⟩⟩

variable {R} in
/-- When `·`, `star₁`, `star₂` are pairwise `σ`-matching and `star₁` is associative,
`star₁ + star₂` is a `σ`-matching structure iff `star₂` is associative. -/
theorem isSigmaMatchingStructure_add_iff_isAssociative (h₁ : IsSigmaMatchingStructure R σ star₁)
    (hm₂ : LinearMap.IsSigmaMatching σ (LinearMap.mul R A) star₂)
    (hm₁₂ : LinearMap.IsSigmaMatching σ star₁ star₂) :
    IsSigmaMatchingStructure R σ (star₁ + star₂) ↔ LinearMap.IsAssociative star₂ := by
  refine ⟨fun hsum ↦ ?_, fun h₂ ↦ ?_⟩
  · have hself : LinearMap.IsSigmaMatching σ star₁ star₁ :=
      LinearMap.isSigmaMatching_self_iff_isAssociative.mpr h₁.1
    have hcomp : LinearMap.IsCompatibleAssoc (star₁ + star₂) ((-1 : R) • star₁) := by
      simpa only [one_smul] using
        (LinearMap.IsSigmaMatching.smul (hself.symm.add_right hm₁₂).symm 1 (-1)).isCompatibleAssoc
    have hassoc :=
      (LinearMap.isAssociative_add_iff_isCompatibleAssoc hsum.1 (h₁.1.smul (-1))).mpr hcomp
    rwa [show (star₁ + star₂) + (-1 : R) • star₁ = star₂ by ext; simp] at hassoc
  · exact ⟨(LinearMap.isAssociative_add_iff_isCompatibleAssoc h₁.1 h₂).mpr hm₁₂.isCompatibleAssoc,
      h₁.2.add_right hm₂⟩

variable {R} in
/-- When `·`, `star₁`, `star₂` are pairwise totally compatible and `star₁` is associative,
`star₁ + star₂` is a totally compatible structure iff `star₂` is associative. -/
theorem isTotallyCompatibleStructure_add_iff_isAssociative
    (h₁ : IsTotallyCompatibleStructure R star₁)
    (hm₂ : LinearMap.IsTotallyCompatible (LinearMap.mul R A) star₂)
    (hm₁₂ : LinearMap.IsTotallyCompatible star₁ star₂) :
    IsTotallyCompatibleStructure R (star₁ + star₂) ↔ LinearMap.IsAssociative star₂ :=
  ⟨fun h ↦ (isSigmaMatchingStructure_add_iff_isAssociative (h₁.isSigmaMatchingStructure 1)
      (hm₂.isSigmaMatching 1) (hm₁₂.isSigmaMatching 1)).mp (h.isSigmaMatchingStructure 1),
    fun h₂ ↦ ⟨(LinearMap.isAssociative_add_iff_isCompatibleAssoc h₁.1 h₂).mpr
        (hm₁₂.isSigmaMatching 1).isCompatibleAssoc,
      LinearMap.isTotallyCompatible_iff_forall_isSigmaMatching.mpr fun σ ↦
        (h₁.2.isSigmaMatching σ).add_right (hm₂.isSigmaMatching σ)⟩⟩
end AssociativeStructures

section Mutations
/-- The `x`-mutation product `a ·_x b = (a * x) * b` on a non-associative `R`-algebra `A`. -/
def mutationMul (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x : A) : A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compl₁₂ (LinearMap.mulRight R x) LinearMap.id

theorem mutationMul_def (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x : A) :
    mutationMul R x = (LinearMap.mul R A).compl₁₂ (LinearMap.mulRight R x) LinearMap.id := rfl

@[simp, grind =] theorem mutationMul_apply {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (x a b : A) : mutationMul R x a b = a * x * b := rfl

section AssociativeMutations
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- Every mutation `mutationMul R x` on an associative `R`-algebra is a `1`-matching structure. -/
theorem isSigmaMatchingStructure_one_mutationMul (x : A) :
    IsSigmaMatchingStructure R 1 (mutationMul R x) :=
  ⟨fun _ _ _ ↦ by simp only [mutationMul_apply, mul_assoc],
    LinearMap.isSigmaMatching_one_iff.mpr fun _ _ _ ↦ by
      simp only [mutationMul_apply, LinearMap.mul_apply', mul_assoc, and_self]⟩

variable {R} in
/-- Every mutation by `x ∈ NonAssocRing.commCenter R A` is a totally compatible structure. -/
theorem isTotallyCompatibleStructure_mutationMul_of_mem_commCenter {x : A}
    (hx : x ∈ NonAssocRing.commCenter R A) :
    IsTotallyCompatibleStructure R (mutationMul R x) := by
  have hxc : ∀ b : A, x * b = b * x := NonAssocRing.mem_commCenter_iff.mp hx
  refine ⟨(isSigmaMatchingStructure_one_mutationMul R x).1, fun a b c ↦ ?_⟩
  simp only [mutationMul_apply, LinearMap.mul_apply']
  refine ⟨by rw [mul_assoc a b x, ← hxc b, ← mul_assoc a x b],
    by rw [mul_assoc a x b, hxc b, mul_assoc a (b * x) c], ?_⟩
  calc a * (b * x * c) = a * (x * b * c) := by rw [hxc b]
    _ = a * x * (b * c) := by simp only [mul_assoc]
end AssociativeMutations

section UnitalClassification
variable {R A : Type*} [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {star : A →ₗ[R] A →ₗ[R] A}
/-- On a unital associative `R`-algebra, `1`-matching maps equal `mutationMul R (star 1 1)`. -/
theorem eq_mutationMul_of_isSigmaMatching_one
    (h : LinearMap.IsSigmaMatching 1 (LinearMap.mul R A) star) :
    star = mutationMul R (star 1 1) := by
  have hm := LinearMap.isSigmaMatching_one_iff.mp h; ext a b
  have h1 : star a b = a * star 1 b := by
    simpa only [LinearMap.mul_apply', mul_one] using (hm a 1 b).1
  have h2 : star 1 1 * b = star 1 b := by
    simpa only [LinearMap.mul_apply', one_mul] using (hm 1 1 b).2
  rw [mutationMul_apply, mul_assoc, h2, h1]

/-- On a unital associative `R`-algebra, `1`-matching structures are mutations `mutationMul R x`. -/
theorem isSigmaMatchingStructure_one_iff_exists_mutationMul :
    IsSigmaMatchingStructure R 1 star ↔ ∃ x : A, star = mutationMul R x :=
  ⟨fun h ↦ ⟨star 1 1, eq_mutationMul_of_isSigmaMatching_one h.2⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ isSigmaMatchingStructure_one_mutationMul R x⟩

/-- On a unital associative `R`-algebra, every `(swap 0 1)`-matching map is a central mutation and
totally compatible structure. -/
theorem eq_mutationMul_and_mem_commCenter_of_swap
    (h : LinearMap.IsSigmaMatching (Equiv.swap 0 1) (LinearMap.mul R A) star) :
    star = mutationMul R (star 1 1) ∧
      star 1 1 ∈ NonAssocRing.commCenter R A ∧ IsTotallyCompatibleStructure R star := by
  have hm := LinearMap.isSigmaMatching_swap_iff.mp h
  have hleft : ∀ c : A, star 1 c = star 1 1 * c := fun c ↦ by
    simpa only [LinearMap.mul_apply', one_mul] using (hm 1 1 c).2.symm
  have hright : ∀ a : A, star a 1 = a * star 1 1 := fun a ↦ by
    simpa only [LinearMap.mul_apply', mul_one] using (hm a 1 1).2
  have hpl : ∀ a b : A, star a b = star 1 1 * (a * b) := fun a b ↦ by
    have h0 : star a b = star 1 (a * b) := by
      simpa only [LinearMap.mul_apply', one_mul] using (hm 1 a b).1
    exact h0.trans (hleft (a * b))
  have hpr : ∀ a b : A, star a b = a * b * star 1 1 := fun a b ↦ by
    have h0 : star a b = star (a * b) 1 := by
      simpa only [LinearMap.mul_apply', mul_one] using (hm a b 1).1.symm
    exact h0.trans (hright (a * b))
  have hcomm : star 1 1 ∈ NonAssocRing.commCenter R A :=
    NonAssocRing.mem_commCenter_iff.mpr fun a ↦ by
      simpa only [mul_one] using (hpl a 1).symm.trans (hpr a 1)
  have heq : star = mutationMul R (star 1 1) := LinearMap.ext₂ fun a b ↦ by
    rw [hpr a b, mutationMul_apply, mul_assoc a b, ← NonAssocRing.mem_commCenter_iff.mp hcomm b,
      ← mul_assoc]
  exact ⟨heq, hcomm, heq ▸ isTotallyCompatibleStructure_mutationMul_of_mem_commCenter hcomm⟩

/-- On a unital associative `R`-algebra, every interchangeable map is a central mutation and
totally compatible structure. -/
theorem eq_mutationMul_and_mem_commCenter_of_isInterchangeable
    (h : LinearMap.IsInterchangeable (LinearMap.mul R A) star) :
    star = mutationMul R (star 1 1) ∧
      star 1 1 ∈ NonAssocRing.commCenter R A ∧ IsTotallyCompatibleStructure R star := by
  have hleft : ∀ c : A, star 1 c = star 1 1 * c := fun c ↦ by
    simpa only [LinearMap.mul_apply', one_mul] using (h 1 1 c).1
  have hright : ∀ a : A, a * star 1 1 = star a 1 := fun a ↦ by
    simpa only [LinearMap.mul_apply', mul_one] using (h a 1 1).2
  have hmut : ∀ a b : A, star a b = a * star 1 1 * b := fun a b ↦ by
    have h0 : a * star 1 b = star a b := by
      simpa only [LinearMap.mul_apply', one_mul] using (h a 1 b).2
    rw [← h0, hleft b, mul_assoc]
  have hpr : ∀ a b : A, star a b = a * b * star 1 1 := fun a b ↦ by
    have h0 : star a b = star (a * b) 1 := by
      simpa only [LinearMap.mul_apply', mul_one] using (h a b 1).1.symm
    exact h0.trans (hright (a * b)).symm
  have hcomm : star 1 1 ∈ NonAssocRing.commCenter R A :=
    NonAssocRing.mem_commCenter_iff.mpr fun b ↦ by
      simpa only [one_mul] using (hmut 1 b).symm.trans (hpr 1 b)
  have heq : star = mutationMul R (star 1 1) := LinearMap.ext₂ hmut
  exact ⟨heq, hcomm, heq ▸ isTotallyCompatibleStructure_mutationMul_of_mem_commCenter hcomm⟩

/-- On a unital associative `R`-algebra, totally compatible structures are central mutations. -/
theorem isTotallyCompatibleStructure_iff_exists_mutationMul_mem_commCenter :
    IsTotallyCompatibleStructure R star ↔
      ∃ x ∈ NonAssocRing.commCenter R A, star = mutationMul R x :=
  ⟨fun h ↦ by
      obtain ⟨heq, hc, _⟩ := eq_mutationMul_and_mem_commCenter_of_isInterchangeable
        h.isInterchangeableStructure.2
      exact ⟨star 1 1, hc, heq⟩,
    fun ⟨_, hx, heq⟩ ↦ heq ▸ isTotallyCompatibleStructure_mutationMul_of_mem_commCenter hx⟩
end UnitalClassification
end Mutations

section Transport
section AntiAut
variable (R : Type*) [CommSemiring R] {A B : Type*}
  [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
/-- An `R`-linear equivalence `ϕ : A ≃ₗ[R] B` is an anti-isomorphism if `ϕ (a * b) = ϕ b * ϕ a`. -/
def IsAntiAut (ϕ : A ≃ₗ[R] B) : Prop := ∀ a b : A, ϕ (a * b) = ϕ b * ϕ a

theorem isAntiAut_def (ϕ : A ≃ₗ[R] B) : IsAntiAut R ϕ ↔ ∀ a b : A, ϕ (a * b) = ϕ b * ϕ a := Iff.rfl

variable {R} in
theorem isAntiAut_iff {ϕ : A ≃ₗ[R] B} :
    IsAntiAut R ϕ ↔ ∀ a b : A, ϕ (a * b) = ϕ b * ϕ a := Iff.rfl

variable {R} in
/-- The inverse of an anti-isomorphism is an anti-isomorphism. -/
theorem IsAntiAut.symm {ϕ : A ≃ₗ[R] B} (h : IsAntiAut R ϕ) : IsAntiAut R ϕ.symm := fun x y ↦
  ϕ.injective (by rw [ϕ.apply_symm_apply, h, ϕ.apply_symm_apply, ϕ.apply_symm_apply])

variable (A B) in
/-- Equivalence between anti-isomorphisms `A ≃ₗ[R] B` and algebra equivalences `A ≃ₙₐ[R] Bᵐᵒᵖ`. -/
def antiAutEquivMulOpposite : {ϕ : A ≃ₗ[R] B // IsAntiAut R ϕ} ≃ (A ≃ₙₐ[R] Bᵐᵒᵖ) where
  toFun ϕ :=
    { toFun := fun a ↦ MulOpposite.op (ϕ.val a), invFun := fun y ↦ ϕ.val.symm (MulOpposite.unop y)
      left_inv := fun a ↦ ϕ.val.symm_apply_apply a
      right_inv := fun y ↦ by simp [ϕ.val.apply_symm_apply]
      map_add' := fun a b ↦ by simp [map_add], map_smul' := fun r a ↦ by simp [map_smul]
      map_mul' := fun a b ↦ by simp [ϕ.property a b] }
  invFun e :=
    ⟨{ toFun := fun a ↦ MulOpposite.unop (e a), invFun := fun b ↦ e.symm (MulOpposite.op b)
       left_inv := fun a ↦ by simp [e.symm_apply_apply]
       right_inv := fun b ↦ by simp [e.apply_symm_apply]
       map_add' := fun a b ↦ by simp [map_add], map_smul' := fun r a ↦ by simp [map_smul] },
      fun a b ↦ by simp [map_mul]⟩
  left_inv _ := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)
  right_inv _ := NonUnitalAlgEquiv.ext fun _ ↦ rfl

variable {R} in
@[simp, grind =] theorem antiAutEquivMulOpposite_apply_apply
    (ϕ : {ϕ : A ≃ₗ[R] B // IsAntiAut R ϕ}) (a : A) :
    antiAutEquivMulOpposite R A B ϕ a = MulOpposite.op (ϕ.val a) := rfl

variable {R} in
@[simp, grind =] theorem antiAutEquivMulOpposite_symm_apply_apply (e : A ≃ₙₐ[R] Bᵐᵒᵖ) (a : A) :
    ((antiAutEquivMulOpposite R A B).symm e).val a = MulOpposite.unop (e a) := rfl
end AntiAut

section BilinPushforward
variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B]
/-- Pushforward `(a, b) ↦ ϕ (star (ϕ.symm a) (ϕ.symm b))` of a bilinear product along `ϕ`. -/
def mapBilin (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) : B →ₗ[R] B →ₗ[R] B :=
  (star.compr₂ ϕ.toLinearMap).compl₁₂ ϕ.symm.toLinearMap ϕ.symm.toLinearMap

theorem mapBilin_def (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) : mapBilin ϕ star =
    (star.compr₂ ϕ.toLinearMap).compl₁₂ ϕ.symm.toLinearMap ϕ.symm.toLinearMap := rfl

@[simp, grind =] theorem mapBilin_apply (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) (a b : B) :
    mapBilin ϕ star a b = ϕ (star (ϕ.symm a) (ϕ.symm b)) := rfl

/-- Opposite pushforward `(a, b) ↦ ϕ (star (ϕ.symm b) (ϕ.symm a))` along `ϕ : A ≃ₗ[R] B`. -/
def antiMapBilin (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) : B →ₗ[R] B →ₗ[R] B :=
  (mapBilin ϕ star).flip

theorem antiMapBilin_def (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) :
    antiMapBilin ϕ star = (mapBilin ϕ star).flip := rfl

@[simp, grind =] theorem antiMapBilin_apply (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) (a b : B) :
    antiMapBilin ϕ star a b = ϕ (star (ϕ.symm b) (ϕ.symm a)) := rfl

@[simp] theorem mapBilin_add (ϕ : A ≃ₗ[R] B) (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) :
    mapBilin ϕ (star₁ + star₂) = mapBilin ϕ star₁ + mapBilin ϕ star₂ := by ext; simp [map_add]

@[simp] theorem antiMapBilin_add (ϕ : A ≃ₗ[R] B) (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) :
    antiMapBilin ϕ (star₁ + star₂) = antiMapBilin ϕ star₁ + antiMapBilin ϕ star₂ := by
  ext; simp [map_add]
end BilinPushforward

section BilinPushforwardAssoc
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
/-- `mapBilin` preserves associativity of bilinear multiplications. -/
theorem isAssociative_mapBilin {ϕ : A ≃ₗ[R] B} {star : A →ₗ[R] A →ₗ[R] A}
    (h : LinearMap.IsAssociative star) : LinearMap.IsAssociative (mapBilin ϕ star) :=
  fun a b c ↦ by simp only [mapBilin_apply, ϕ.symm_apply_apply, h (ϕ.symm a) (ϕ.symm b) (ϕ.symm c)]

/-- `antiMapBilin` preserves associativity of bilinear multiplications. -/
theorem isAssociative_antiMapBilin {ϕ : A ≃ₗ[R] B} {star : A →ₗ[R] A →ₗ[R] A}
    (h : LinearMap.IsAssociative star) : LinearMap.IsAssociative (antiMapBilin ϕ star) :=
  fun a b c ↦ by
    simp only [antiMapBilin_apply, ϕ.symm_apply_apply, ← h (ϕ.symm c) (ϕ.symm b) (ϕ.symm a)]
end BilinPushforwardAssoc

section StructureEquivalence
variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
/-- Two bilinear structures `star₁, star₂` on `(A, ·)` are isomorphic via `ϕ : A ≃ₙₐ[R] A`. -/
def AreIsomorphicStructures (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∃ ϕ : A ≃ₙₐ[R] A, ∀ a b : A, ϕ (star₁ a b) = star₂ (ϕ a) (ϕ b)

theorem areIsomorphicStructures_def (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) :
    AreIsomorphicStructures R star₁ star₂ ↔
      ∃ ϕ : A ≃ₙₐ[R] A, ∀ a b : A, ϕ (star₁ a b) = star₂ (ϕ a) (ϕ b) := Iff.rfl

@[simp, grind =] theorem areIsomorphicStructures_iff : AreIsomorphicStructures R star₁ star₂ ↔
    ∃ ϕ : A ≃ₙₐ[R] A, ∀ a b : A, ϕ (star₁ a b) = star₂ (ϕ a) (ϕ b) := Iff.rfl

/-- `AreIsomorphicStructures R star₁ star₂` holds iff `star₂ = mapBilin (toLinearEquiv ϕ) star₁`. -/
theorem areIsomorphicStructures_iff_exists_mapBilin :
    AreIsomorphicStructures R star₁ star₂ ↔
      ∃ ϕ : A ≃ₙₐ[R] A, star₂ = mapBilin (toLinearEquiv ϕ) star₁ := by
  refine ⟨fun ⟨ϕ, hϕ⟩ ↦ ⟨ϕ, LinearMap.ext₂ fun a b ↦ ?_⟩, fun ⟨ϕ, hϕ⟩ ↦ ⟨ϕ, fun a b ↦ ?_⟩⟩
  · simp only [mapBilin_apply, toLinearEquiv_apply, toLinearEquiv_symm_apply]
    simpa only [ϕ.apply_symm_apply] using (hϕ (ϕ.symm a) (ϕ.symm b)).symm
  · simp only [hϕ, mapBilin_apply, toLinearEquiv_apply, toLinearEquiv_symm_apply,
      ϕ.symm_apply_apply]

/-- For every automorphism `ϕ : A ≃ₙₐ[R] A`, `mapBilin (toLinearEquiv ϕ) star` is isomorphic to
`star`. -/
theorem areIsomorphicStructures_mapBilin (ϕ : A ≃ₙₐ[R] A) (star : A →ₗ[R] A →ₗ[R] A) :
    AreIsomorphicStructures R star (mapBilin (toLinearEquiv ϕ) star) :=
  (areIsomorphicStructures_iff_exists_mapBilin R).mpr ⟨ϕ, rfl⟩

/-- Two bilinear structures `star₁, star₂` on `(A, ·)` are anti-isomorphic via an `IsAntiAut`. -/
def AreAntiIsomorphicStructures (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∃ ϕ : A ≃ₗ[R] A, IsAntiAut R ϕ ∧ ∀ a b : A, ϕ (star₁ a b) = star₂ (ϕ b) (ϕ a)

theorem areAntiIsomorphicStructures_def (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) :
    AreAntiIsomorphicStructures R star₁ star₂ ↔
      ∃ ϕ : A ≃ₗ[R] A, IsAntiAut R ϕ ∧ ∀ a b : A, ϕ (star₁ a b) = star₂ (ϕ b) (ϕ a) := Iff.rfl

@[simp, grind =] theorem areAntiIsomorphicStructures_iff :
    AreAntiIsomorphicStructures R star₁ star₂ ↔
      ∃ ϕ : A ≃ₗ[R] A, IsAntiAut R ϕ ∧ ∀ a b : A, ϕ (star₁ a b) = star₂ (ϕ b) (ϕ a) := Iff.rfl

/-- `AreAntiIsomorphicStructures` holds iff `star₂ = antiMapBilin ϕ star₁` for an `IsAntiAut`. -/
theorem areAntiIsomorphicStructures_iff_exists_antiMapBilin :
    AreAntiIsomorphicStructures R star₁ star₂ ↔
      ∃ ϕ : A ≃ₗ[R] A, IsAntiAut R ϕ ∧ star₂ = antiMapBilin ϕ star₁ := by
  refine ⟨fun ⟨ϕ, hanti, hϕ⟩ ↦ ⟨ϕ, hanti, LinearMap.ext₂ fun a b ↦ ?_⟩,
    fun ⟨ϕ, hanti, hϕ⟩ ↦ ⟨ϕ, hanti, fun a b ↦ ?_⟩⟩
  · simp only [antiMapBilin_apply]
    simpa only [ϕ.apply_symm_apply] using (hϕ (ϕ.symm b) (ϕ.symm a)).symm
  · simp only [hϕ, antiMapBilin_apply, ϕ.symm_apply_apply]

/-- For every anti-automorphism `ϕ`, `antiMapBilin ϕ star` is anti-isomorphic to `star`. -/
theorem areAntiIsomorphicStructures_antiMapBilin {ϕ : A ≃ₗ[R] A} (hϕ : IsAntiAut R ϕ)
    (star : A →ₗ[R] A →ₗ[R] A) :
    AreAntiIsomorphicStructures R star (antiMapBilin ϕ star) :=
  (areAntiIsomorphicStructures_iff_exists_antiMapBilin R).mpr ⟨ϕ, hϕ, rfl⟩
end StructureEquivalence

section StructureTransport
variable {R A B : Type*} [CommRing R] [NonUnitalRing A] [NonUnitalRing B]
  [Module R A] [Module R B] [IsScalarTower R A A] [SMulCommClass R A A]
  [IsScalarTower R B B] [SMulCommClass R B B]
  {σ : Equiv.Perm (Fin 2)} {star : A →ₗ[R] A →ₗ[R] A}
/-- Transport of a `σ`-matching structure along `e : A ≃ₙₐ[R] B`. -/
theorem IsSigmaMatchingStructure.mapBilin (e : A ≃ₙₐ[R] B) (h : IsSigmaMatchingStructure R σ star) :
    IsSigmaMatchingStructure R σ (NonAssocAlgebra.mapBilin (toLinearEquiv e) star) := by
  refine ⟨isAssociative_mapBilin h.1, ?_⟩
  rcases LinearMap.perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [LinearMap.isSigmaMatching_one_iff]; intro a b c
    obtain ⟨h1, h2⟩ := LinearMap.isSigmaMatching_one_iff.mp h.2 (e.symm a) (e.symm b) (e.symm c)
    simp only [LinearMap.mul_apply'] at h1 h2 ⊢
    simp only [mapBilin_apply, toLinearEquiv_apply, toLinearEquiv_symm_apply]
    exact ⟨by rw [map_mul e.symm, h1, map_mul e, e.apply_symm_apply],
      by rw [map_mul e.symm, ← h2, map_mul e, e.apply_symm_apply]⟩
  · rw [LinearMap.isSigmaMatching_swap_iff]; intro a b c
    obtain ⟨h1, h2⟩ := LinearMap.isSigmaMatching_swap_iff.mp h.2 (e.symm a) (e.symm b) (e.symm c)
    simp only [LinearMap.mul_apply'] at h1 h2 ⊢
    simp only [mapBilin_apply, toLinearEquiv_apply, toLinearEquiv_symm_apply]
    exact ⟨by rw [map_mul e.symm, h1, map_mul e.symm],
      calc e (star (e.symm a) (e.symm b)) * c
          = e (star (e.symm a) (e.symm b) * e.symm c) := by rw [map_mul e, e.apply_symm_apply]
        _ = a * e (star (e.symm b) (e.symm c)) := by rw [h2, map_mul e, e.apply_symm_apply]⟩

/-- Transport of a `σ`-matching structure along an anti-isomorphism `ϕ : A ≃ₗ[R] B`. -/
theorem IsSigmaMatchingStructure.antiMapBilin {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ)
    (h : IsSigmaMatchingStructure R σ star) :
    IsSigmaMatchingStructure R σ (NonAssocAlgebra.antiMapBilin ϕ star) := by
  have hsymm : IsAntiAut R ϕ.symm := hϕ.symm
  refine ⟨isAssociative_antiMapBilin h.1, ?_⟩
  rcases LinearMap.perm_fin_two_eq_one_or_swap σ with rfl | rfl
  · rw [LinearMap.isSigmaMatching_one_iff]; intro a b c
    obtain ⟨h1, h2⟩ := LinearMap.isSigmaMatching_one_iff.mp h.2 (ϕ.symm c) (ϕ.symm b) (ϕ.symm a)
    simp only [LinearMap.mul_apply'] at h1 h2 ⊢; simp only [antiMapBilin_apply]
    exact ⟨by rw [hsymm a b, ← h2, hϕ, ϕ.apply_symm_apply],
      by rw [hsymm b c, h1, hϕ, ϕ.apply_symm_apply]⟩
  · rw [LinearMap.isSigmaMatching_swap_iff]; intro a b c
    obtain ⟨h1, h2⟩ := LinearMap.isSigmaMatching_swap_iff.mp h.2 (ϕ.symm c) (ϕ.symm b) (ϕ.symm a)
    simp only [LinearMap.mul_apply'] at h1 h2 ⊢; simp only [antiMapBilin_apply]
    exact ⟨by rw [hsymm a b, ← h1, hsymm b c],
      calc ϕ (star (ϕ.symm b) (ϕ.symm a)) * c
          = ϕ (ϕ.symm c * star (ϕ.symm b) (ϕ.symm a)) := by rw [hϕ, ϕ.apply_symm_apply]
        _ = a * ϕ (star (ϕ.symm c) (ϕ.symm b)) := by rw [← h2, hϕ, ϕ.apply_symm_apply]⟩

/-- Transport of an interchangeable structure along `e : A ≃ₙₐ[R] B`. -/
theorem IsInterchangeableStructure.mapBilin (e : A ≃ₙₐ[R] B)
    (h : IsInterchangeableStructure R star) :
    IsInterchangeableStructure R (NonAssocAlgebra.mapBilin (toLinearEquiv e) star) := by
  refine ⟨isAssociative_mapBilin h.1, fun a b c ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.2 (e.symm a) (e.symm b) (e.symm c)
  simp only [LinearMap.mul_apply'] at h1 h2 ⊢
  simp only [mapBilin_apply, toLinearEquiv_apply, toLinearEquiv_symm_apply]
  exact ⟨by rw [map_mul e.symm, h1, map_mul e, e.apply_symm_apply],
    by rw [map_mul e.symm, ← h2, map_mul e, e.apply_symm_apply]⟩

/-- Transport of an interchangeable structure along an anti-isomorphism `ϕ : A ≃ₗ[R] B`. -/
theorem IsInterchangeableStructure.antiMapBilin {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ)
    (h : IsInterchangeableStructure R star) :
    IsInterchangeableStructure R (NonAssocAlgebra.antiMapBilin ϕ star) := by
  have hsymm : IsAntiAut R ϕ.symm := hϕ.symm
  refine ⟨isAssociative_antiMapBilin h.1, fun a b c ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.2 (ϕ.symm c) (ϕ.symm b) (ϕ.symm a)
  simp only [LinearMap.mul_apply'] at h1 h2 ⊢; simp only [antiMapBilin_apply]
  exact ⟨by rw [hsymm a b, ← h2, hϕ, ϕ.apply_symm_apply],
    calc a * ϕ (star (ϕ.symm c) (ϕ.symm b))
        = ϕ (star (ϕ.symm c) (ϕ.symm b) * ϕ.symm a) := by rw [hϕ, ϕ.apply_symm_apply]
      _ = ϕ (star (ϕ.symm (b * c)) (ϕ.symm a)) := by rw [← h1, hsymm b c]⟩

/-- Transport of a totally compatible structure along `e : A ≃ₙₐ[R] B`. -/
theorem IsTotallyCompatibleStructure.mapBilin (e : A ≃ₙₐ[R] B)
    (h : IsTotallyCompatibleStructure R star) :
    IsTotallyCompatibleStructure R (NonAssocAlgebra.mapBilin (toLinearEquiv e) star) :=
  (isTotallyCompatibleStructure_iff_forall_isSigmaMatchingStructure R).mpr fun σ ↦
    (h.isSigmaMatchingStructure σ).mapBilin e

/-- Transport of a totally compatible structure along an anti-isomorphism `ϕ : A ≃ₗ[R] B`. -/
theorem IsTotallyCompatibleStructure.antiMapBilin {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ)
    (h : IsTotallyCompatibleStructure R star) :
    IsTotallyCompatibleStructure R (NonAssocAlgebra.antiMapBilin ϕ star) :=
  (isTotallyCompatibleStructure_iff_forall_isSigmaMatchingStructure R).mpr fun σ ↦
    (h.isSigmaMatchingStructure σ).antiMapBilin hϕ
end StructureTransport
end Transport

section CentroidAndAnnihilatorValued
section NonAssocSemiring
variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {φ : A →ₗ[R] A} {bl star : A →ₗ[R] A →ₗ[R] A}
/-- The `R`-bilinear multiplication `a *_{φ} b = φ (a * b)` determined by `φ : A →ₗ[R] A`. -/
def centroidMul (φ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := (LinearMap.mul R A).compr₂ φ

theorem centroidMul_def (φ : A →ₗ[R] A) : centroidMul R φ = (LinearMap.mul R A).compr₂ φ := rfl

variable {R} in
@[simp, grind =] theorem centroidMul_apply (φ : A →ₗ[R] A) (a b : A) :
    centroidMul R φ a b = φ (a * b) := rfl

variable (A) in
@[simp] theorem centroidMul_id :
    centroidMul R (LinearMap.id : A →ₗ[R] A) = LinearMap.mul R A := by ext; rfl

variable (A) in
@[simp] theorem centroidMul_zero : centroidMul R (0 : A →ₗ[R] A) = 0 := by ext; rfl

/-- An `R`-bilinear product `bl` on `(A, ·)` mutually annihilating with `LinearMap.mul R A`. -/
def IsAnnihilatorValuedBilin (bl : A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.AreMutuallyAnnihilating (LinearMap.mul R A) bl

theorem isAnnihilatorValuedBilin_def (bl : A →ₗ[R] A →ₗ[R] A) :
    IsAnnihilatorValuedBilin R bl ↔ LinearMap.AreMutuallyAnnihilating (LinearMap.mul R A) bl :=
  Iff.rfl

@[simp, grind =] theorem isAnnihilatorValuedBilin_iff :
    IsAnnihilatorValuedBilin R bl ↔ LinearMap.AreMutuallyAnnihilating (LinearMap.mul R A) bl :=
  Iff.rfl

variable {R} in
/-- Submodule characterization: `mulSpan bl ≤ annihilator R A` and
`squareSubmodule R A ≤ bilinAnnihilator bl`. -/
theorem isAnnihilatorValuedBilin_iff_submodules :
    IsAnnihilatorValuedBilin R bl ↔
      LinearMap.mulSpan bl ≤ annihilator R A ∧
        squareSubmodule R A ≤ LinearMap.bilinAnnihilator bl := by
  rw [isAnnihilatorValuedBilin_def,
    LinearMap.areMutuallyAnnihilating_iff_mulSpan_le_bilinAnnihilator,
    LinearMap.mulSpan_mul_eq_squareSubmodule, LinearMap.bilinAnnihilator_mul_eq_annihilator,
    and_comm]

variable {R} in
/-- Every annihilator-valued bilinear product is totally compatible with multiplication. -/
theorem IsAnnihilatorValuedBilin.isTotallyCompatible (h : IsAnnihilatorValuedBilin R bl) :
    LinearMap.IsTotallyCompatible (LinearMap.mul R A) bl :=
  LinearMap.AreMutuallyAnnihilating.isTotallyCompatible h

variable (A) in
/-- The zero bilinear product is annihilator-valued on every non-associative algebra. -/
theorem isAnnihilatorValuedBilin_zero :
    IsAnnihilatorValuedBilin R (0 : A →ₗ[R] A →ₗ[R] A) := fun _ _ _ ↦ by simp

variable {R} in
/-- On a null algebra (`squareSubmodule R A = ⊥`), every bilinear product is
annihilator-valued. -/
theorem isAnnihilatorValuedBilin_of_squareSubmodule_eq_bot
    (hnull : squareSubmodule R A = ⊥) (bl : A →ₗ[R] A →ₗ[R] A) :
    IsAnnihilatorValuedBilin R bl := by
  rw [isAnnihilatorValuedBilin_iff_submodules, hnull]
  have hann : annihilator R A = ⊤ := eq_top_iff.mpr fun a _ ↦ mem_annihilator_iff.mpr fun b ↦
    ⟨(Submodule.mem_bot R).mp (hnull ▸ mul_mem_squareSubmodule a b),
      (Submodule.mem_bot R).mp (hnull ▸ mul_mem_squareSubmodule b a)⟩
  rw [hann]; exact ⟨le_top, bot_le⟩

variable {R} in
/-- For any centroid map `φ` and annihilator-valued `bl`, `centroidMul R φ` and `bl` are mutually
annihilating. -/
theorem areMutuallyAnnihilating_centroidMul_of_isAnnihilatorValuedBilin
    (hφ : NonAssocRing.IsCentroidMap φ) (hbl : IsAnnihilatorValuedBilin R bl) :
    LinearMap.AreMutuallyAnnihilating (centroidMul R φ) bl := by
  obtain ⟨hmul, hsq⟩ := isAnnihilatorValuedBilin_iff_submodules.mp hbl; intro a b c
  have hφab : φ (a * b) ∈ squareSubmodule R A :=
    hφ.map_mul_right a b ▸ mul_mem_squareSubmodule (φ a) b
  have hφbc : φ (b * c) ∈ squareSubmodule R A :=
    hφ.map_mul_right b c ▸ mul_mem_squareSubmodule (φ b) c
  have hblab : bl a b ∈ annihilator R A := hmul (LinearMap.mul_mem_mulSpan bl a b)
  have hblbc : bl b c ∈ annihilator R A := hmul (LinearMap.mul_mem_mulSpan bl b c)
  simp only [centroidMul_apply]
  exact ⟨(LinearMap.mem_bilinAnnihilator_iff.mp (hsq hφab) c).1,
    by rw [(mem_annihilator_iff.mp hblab c).1, map_zero],
    by rw [(mem_annihilator_iff.mp hblbc a).2, map_zero],
    (LinearMap.mem_bilinAnnihilator_iff.mp (hsq hφbc) a).2⟩

variable {R} in
/-- If `star` is interchangeable with multiplication on `(A, ·)`, then `a * b = 0` forces
`star a b ∈ annihilator R A`. -/
theorem mem_annihilator_of_isInterchangeable_of_mul_eq_zero
    (h : LinearMap.IsInterchangeable (LinearMap.mul R A) star) {a b : A} (hab : a * b = 0) :
    star a b ∈ annihilator R A :=
  mem_annihilator_iff.mpr fun c ↦ by
    have h1 := (h a b c).1; have h2 := (h c a b).2
    simp only [LinearMap.mul_apply', hab, map_zero, LinearMap.zero_apply] at h1 h2
    exact ⟨h1.symm, h2⟩

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` with `range φ ≤ annihilator R A` and
`squareSubmodule R A ≤ ker φ`. -/
def IsAnnihilatorValuedMap (φ : A →ₗ[R] A) : Prop :=
  LinearMap.range φ ≤ annihilator R A ∧ squareSubmodule R A ≤ LinearMap.ker φ

theorem isAnnihilatorValuedMap_def (φ : A →ₗ[R] A) : IsAnnihilatorValuedMap R φ ↔
    LinearMap.range φ ≤ annihilator R A ∧ squareSubmodule R A ≤ LinearMap.ker φ := Iff.rfl

@[simp, grind =] theorem isAnnihilatorValuedMap_iff : IsAnnihilatorValuedMap R φ ↔
    LinearMap.range φ ≤ annihilator R A ∧ squareSubmodule R A ≤ LinearMap.ker φ := Iff.rfl

variable {R} in
/-- Every annihilator-valued linear map belongs to the centroid of `A`. -/
theorem IsAnnihilatorValuedMap.isCentroidMap (h : IsAnnihilatorValuedMap R φ) :
    NonAssocRing.IsCentroidMap φ :=
  NonAssocRing.isCentroidMap_iff.mpr fun a b ↦ by
    have hab : φ (a * b) = 0 := LinearMap.mem_ker.mp (h.2 (mul_mem_squareSubmodule a b))
    have ha : φ a * b = 0 := (mem_annihilator_iff.mp (h.1 (LinearMap.mem_range_self φ a)) b).1
    have hb : a * φ b = 0 := (mem_annihilator_iff.mp (h.1 (LinearMap.mem_range_self φ b)) a).2
    exact ⟨hab.trans ha.symm, hab.trans hb.symm⟩

variable {R} in
/-- The centroid multiplication determined by an annihilator-valued linear map vanishes. -/
theorem centroidMul_eq_zero_of_isAnnihilatorValuedMap (h : IsAnnihilatorValuedMap R φ) :
    centroidMul R φ = 0 :=
  LinearMap.ext₂ fun a b ↦ LinearMap.mem_ker.mp (h.2 (mul_mem_squareSubmodule a b))
end NonAssocSemiring

section NonAssocRingCompl
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- If `annihilator R A ≤ squareSubmodule R A`, then every annihilator-valued bilinear product on
`A` is associative. -/
theorem IsAnnihilatorValuedBilin.isAssociative_of_annihilator_le_squareSubmodule
    {bl : A →ₗ[R] A →ₗ[R] A} (h : IsAnnihilatorValuedBilin R bl)
    (hle : annihilator R A ≤ squareSubmodule R A) : LinearMap.IsAssociative bl := by
  obtain ⟨hmul, hsq⟩ := isAnnihilatorValuedBilin_iff_submodules.mp h
  have hsub := hmul.trans (hle.trans hsq)
  exact fun a b c ↦
    (LinearMap.mem_bilinAnnihilator_iff.mp (hsub (LinearMap.mul_mem_mulSpan bl a b)) c).1.trans
      (LinearMap.mem_bilinAnnihilator_iff.mp (hsub (LinearMap.mul_mem_mulSpan bl b c)) a).2.symm

/-- Annihilator-valued bilinear product on `A` induced by a complement `V` of `squareSubmodule R A`
and `μ : V →ₗ[R] V →ₗ[R] annihilator R A`. -/
noncomputable def annihilatorValuedBilinOfCompl {V : Submodule R A}
    (hV : IsCompl (squareSubmodule R A) V) (μ : V →ₗ[R] V →ₗ[R] annihilator R A) :
    A →ₗ[R] A →ₗ[R] A :=
  (μ.compr₂ (annihilator R A).subtype).compl₁₂
    (V.projectionOnto (squareSubmodule R A) hV.symm)
    (V.projectionOnto (squareSubmodule R A) hV.symm)

/-- Evaluating `annihilatorValuedBilinOfCompl hV μ` on decomposed sums `a₁ + a₂` and `b₁ + b₂`
with `a₁, b₁ ∈ squareSubmodule R A` and `a₂, b₂ ∈ V` yields `(μ a₂ b₂ : A)`. -/
@[grind =] theorem annihilatorValuedBilinOfCompl_apply_add {V : Submodule R A}
    (hV : IsCompl (squareSubmodule R A) V) (μ : V →ₗ[R] V →ₗ[R] annihilator R A)
    {a₁ b₁ : A} (ha₁ : a₁ ∈ squareSubmodule R A) (hb₁ : b₁ ∈ squareSubmodule R A) (a₂ b₂ : V) :
    annihilatorValuedBilinOfCompl hV μ (a₁ + a₂) (b₁ + b₂) = (μ a₂ b₂ : A) := by
  simp only [annihilatorValuedBilinOfCompl, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    Submodule.coe_subtype]
  rw [map_add (V.projectionOnto (squareSubmodule R A) hV.symm) a₁ a₂,
    map_add (V.projectionOnto (squareSubmodule R A) hV.symm) b₁ b₂,
    Submodule.projectionOnto_apply_of_mem_right hV.symm ha₁,
    Submodule.projectionOnto_apply_of_mem_right hV.symm hb₁,
    Submodule.projectionOnto_apply_left hV.symm a₂,
    Submodule.projectionOnto_apply_left hV.symm b₂, zero_add, zero_add]

/-- Every bilinear product `annihilatorValuedBilinOfCompl hV μ` is annihilator-valued. -/
theorem isAnnihilatorValuedBilin_annihilatorValuedBilinOfCompl {V : Submodule R A}
    (hV : IsCompl (squareSubmodule R A) V) (μ : V →ₗ[R] V →ₗ[R] annihilator R A) :
    IsAnnihilatorValuedBilin R (annihilatorValuedBilinOfCompl hV μ) := by
  rw [isAnnihilatorValuedBilin_iff_submodules]
  refine ⟨(LinearMap.mulSpan_le_iff _).mpr fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [annihilatorValuedBilinOfCompl, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
      Submodule.coe_subtype]; exact SetLike.coe_mem _
  · rw [LinearMap.mem_bilinAnnihilator_iff]; intro y
    simp only [annihilatorValuedBilinOfCompl, LinearMap.compl₁₂_apply,
      Submodule.projectionOnto_apply_of_mem_right hV.symm hx, map_zero, LinearMap.zero_apply,
      and_self]

/-- Given `IsCompl (squareSubmodule R A) V`, `bl` is annihilator-valued iff there exists
`μ : V →ₗ[R] V →ₗ[R] annihilator R A` with `bl (a₁ + a₂) (b₁ + b₂) = μ a₂ b₂`. -/
theorem isAnnihilatorValuedBilin_iff_exists_compl_bilin {V : Submodule R A}
    (hV : IsCompl (squareSubmodule R A) V) {bl : A →ₗ[R] A →ₗ[R] A} :
    IsAnnihilatorValuedBilin R bl ↔
      ∃ μ : V →ₗ[R] V →ₗ[R] annihilator R A,
        ∀ (a₁ b₁ : A), a₁ ∈ squareSubmodule R A → b₁ ∈ squareSubmodule R A →
          ∀ (a₂ b₂ : V), bl (a₁ + a₂) (b₁ + b₂) = (μ a₂ b₂ : A) := by
  constructor
  · intro hbl
    obtain ⟨hmul, hsq⟩ := isAnnihilatorValuedBilin_iff_submodules.mp hbl
    refine ⟨{ toFun := fun u ↦ ((bl u.val).comp V.subtype).codRestrict (annihilator R A) fun v ↦
                hmul (LinearMap.mul_mem_mulSpan bl u.val v.val)
              map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp)
              map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) },
      fun a₁ b₁ ha₁ hb₁ a₂ b₂ ↦ ?_⟩
    have ha₁_ann := LinearMap.mem_bilinAnnihilator_iff.mp (hsq ha₁)
    have hb₁_ann := LinearMap.mem_bilinAnnihilator_iff.mp (hsq hb₁)
    simp only [map_add, LinearMap.add_apply, (ha₁_ann b₁).1, (ha₁_ann b₂.val).1,
      (hb₁_ann a₂.val).2, zero_add]; rfl
  · rintro ⟨μ, hμ⟩
    have heq : bl = annihilatorValuedBilinOfCompl hV μ := LinearMap.ext₂ fun x y ↦ by
      let q := (squareSubmodule R A).projectionOnto V hV
      let p := V.projectionOnto (squareSubmodule R A) hV.symm
      conv_lhs =>
        rw [← Submodule.projection_add_projection_eq_self hV x,
          ← Submodule.projection_add_projection_eq_self hV y]
      conv_rhs =>
        rw [← Submodule.projection_add_projection_eq_self hV x,
          ← Submodule.projection_add_projection_eq_self hV y]
      simp only [← Submodule.coe_projectionOnto_apply]
      rw [hμ (q x) (q y) (SetLike.coe_mem _) (SetLike.coe_mem _) (p x) (p y),
        annihilatorValuedBilinOfCompl_apply_add hV μ (SetLike.coe_mem _) (SetLike.coe_mem _)
          (p x) (p y)]
    exact heq ▸ isAnnihilatorValuedBilin_annihilatorValuedBilinOfCompl hV μ
end NonAssocRingCompl
end CentroidAndAnnihilatorValued

/-- For an associative `R`-algebra `(A, ·)`, `centroidMul R φ` determined by any centroid map `φ`
is a totally compatible structure on `(A, ·)`. -/
theorem _root_.NonAssocRing.IsCentroidMap.isTotallyCompatibleStructure_centroidMul
    {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    {φ : A →ₗ[R] A} (hφ : NonAssocRing.IsCentroidMap φ) :
    IsTotallyCompatibleStructure R (centroidMul R φ) := by
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [centroidMul_apply]
    rw [← hφ.map_mul_right (a * b) c, mul_assoc, hφ.map_mul_left a (b * c)]
  · simp only [centroidMul_apply, LinearMap.mul_apply']
    exact ⟨hφ.map_mul_right (a * b) c,
      by rw [← hφ.map_mul_right (a * b) c, mul_assoc, hφ.map_mul_left a (b * c)],
      (hφ.map_mul_left a (b * c)).symm⟩

section ProperStructures
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  {φ : A →ₗ[R] A} {bl star : A →ₗ[R] A →ₗ[R] A}
/-- An associative annihilator-valued bilinear product on an associative `R`-algebra `(A, ·)`. -/
def IsAnnihilatorValuedStructure (bl : A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.IsAssociative bl ∧ IsAnnihilatorValuedBilin R bl

theorem isAnnihilatorValuedStructure_def (bl : A →ₗ[R] A →ₗ[R] A) :
    IsAnnihilatorValuedStructure R bl ↔
      LinearMap.IsAssociative bl ∧ IsAnnihilatorValuedBilin R bl := Iff.rfl

@[simp, grind =] theorem isAnnihilatorValuedStructure_iff : IsAnnihilatorValuedStructure R bl ↔
    LinearMap.IsAssociative bl ∧ IsAnnihilatorValuedBilin R bl := Iff.rfl

variable (A) in
/-- The zero bilinear map is an annihilator-valued structure. -/
theorem isAnnihilatorValuedStructure_zero :
    IsAnnihilatorValuedStructure R (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ by simp, isAnnihilatorValuedBilin_zero R A⟩

variable {R} in
/-- For `IsCentroidMap φ` and annihilator-valued `bl`, `centroidMul R φ + bl` is a totally
compatible structure iff `bl` is associative. -/
theorem isTotallyCompatibleStructure_centroidMul_add_iff (hφ : NonAssocRing.IsCentroidMap φ)
    (hbl : IsAnnihilatorValuedBilin R bl) :
    IsTotallyCompatibleStructure R (centroidMul R φ + bl) ↔ LinearMap.IsAssociative bl :=
  isTotallyCompatibleStructure_add_iff_isAssociative hφ.isTotallyCompatibleStructure_centroidMul
    hbl.isTotallyCompatible
    (areMutuallyAnnihilating_centroidMul_of_isAnnihilatorValuedBilin hφ hbl).isTotallyCompatible

/-- A bilinear product `star` on `(A, ·)` of the form `centroidMul R φ + bl` with `IsCentroidMap φ`
and `IsAnnihilatorValuedStructure R bl`. -/
def IsProperTotallyCompatibleStructure (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∃ (φ : A →ₗ[R] A) (bl : A →ₗ[R] A →ₗ[R] A),
    NonAssocRing.IsCentroidMap φ ∧ IsAnnihilatorValuedStructure R bl ∧ star = centroidMul R φ + bl

theorem isProperTotallyCompatibleStructure_def (star : A →ₗ[R] A →ₗ[R] A) :
    IsProperTotallyCompatibleStructure R star ↔ ∃ (φ : A →ₗ[R] A) (bl : A →ₗ[R] A →ₗ[R] A),
      NonAssocRing.IsCentroidMap φ ∧
        IsAnnihilatorValuedStructure R bl ∧ star = centroidMul R φ + bl := Iff.rfl

@[simp, grind =] theorem isProperTotallyCompatibleStructure_iff :
    IsProperTotallyCompatibleStructure R star ↔ ∃ (φ : A →ₗ[R] A) (bl : A →ₗ[R] A →ₗ[R] A),
      NonAssocRing.IsCentroidMap φ ∧
        IsAnnihilatorValuedStructure R bl ∧ star = centroidMul R φ + bl := Iff.rfl

variable {R} in
/-- Every proper totally compatible structure is a totally compatible structure. -/
theorem IsProperTotallyCompatibleStructure.isTotallyCompatibleStructure
    (h : IsProperTotallyCompatibleStructure R star) : IsTotallyCompatibleStructure R star := by
  obtain ⟨φ, bl, hφ, hbl, rfl⟩ := h
  exact (isTotallyCompatibleStructure_centroidMul_add_iff hφ hbl.2).mpr hbl.1

variable {R} in
/-- Every centroid-determined multiplication `centroidMul R φ` (`IsCentroidMap φ`) is proper. -/
theorem isProperTotallyCompatibleStructure_centroidMul (hφ : NonAssocRing.IsCentroidMap φ) :
    IsProperTotallyCompatibleStructure R (centroidMul R φ) :=
  ⟨φ, 0, hφ, isAnnihilatorValuedStructure_zero R A, (add_zero _).symm⟩

variable {R} in
/-- On a null associative `R`-algebra (`squareSubmodule R A = ⊥`), every totally compatible
structure is proper. -/
theorem isProperTotallyCompatibleStructure_of_squareSubmodule_eq_bot
    (hnull : squareSubmodule R A = ⊥) (h : IsTotallyCompatibleStructure R star) :
    IsProperTotallyCompatibleStructure R star :=
  ⟨0, star, NonAssocRing.isCentroidMap_zero,
    ⟨h.1, isAnnihilatorValuedBilin_of_squareSubmodule_eq_bot hnull star⟩, by simp⟩
end ProperStructures

section UnitalProper
variable {R A : Type*} [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- On any unital associative `R`-algebra `A`, every totally compatible structure is proper. -/
theorem isProperTotallyCompatibleStructure_of_unital {star : A →ₗ[R] A →ₗ[R] A}
    (h : IsTotallyCompatibleStructure R star) :
    IsProperTotallyCompatibleStructure R star := by
  obtain ⟨x, hx, rfl⟩ := isTotallyCompatibleStructure_iff_exists_mutationMul_mem_commCenter.mp h
  have hx_assoc : x ∈ NonAssocRing.assocCenter A :=
    (NonAssocRing.mem_assocCenter_iff_mem_commCenter (R := R)).mpr hx
  have hcent : NonAssocRing.IsCentroidMap (LinearMap.mulLeft R x) :=
    NonAssocRing.isCentroidMap_mulLeft_iff_mem_assocCenter.mpr hx_assoc
  have heq : mutationMul R x = centroidMul R (LinearMap.mulLeft R x) := LinearMap.ext₂ fun a b ↦ by
    simp only [mutationMul_apply, centroidMul_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      NonAssocRing.mem_commCenter_iff.mp hx a]
  exact heq ▸ isProperTotallyCompatibleStructure_centroidMul hcent
end UnitalProper

section ProperTransport
variable {R A B : Type*} [CommRing R] [NonUnitalRing A] [NonUnitalRing B]
  [Module R A] [Module R B] [IsScalarTower R A A] [SMulCommClass R A A]
  [IsScalarTower R B B] [SMulCommClass R B B] {bl star star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
/-- Pushforward of an annihilator-valued structure along `e : A ≃ₙₐ[R] B` is annihilator-valued. -/
theorem IsAnnihilatorValuedStructure.mapBilin (e : A ≃ₙₐ[R] B)
    (hbl : IsAnnihilatorValuedStructure R bl) :
    IsAnnihilatorValuedStructure R (NonAssocAlgebra.mapBilin (toLinearEquiv e) bl) := by
  refine ⟨isAssociative_mapBilin hbl.1, fun a b c ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hbl.2 (e.symm a) (e.symm b) (e.symm c)
  simp only [LinearMap.mul_apply'] at h1 h2 h3 h4 ⊢
  simp only [mapBilin_apply, toLinearEquiv_apply, toLinearEquiv_symm_apply]
  exact ⟨by rw [map_mul e.symm, h1, map_zero],
    by rw [← e.apply_symm_apply c, ← map_mul e, h2, map_zero],
    by rw [← e.apply_symm_apply a, ← map_mul e, h3, map_zero],
    by rw [map_mul e.symm, h4, map_zero]⟩

/-- Opposite pushforward of an annihilator-valued structure along `ϕ` is annihilator-valued. -/
theorem IsAnnihilatorValuedStructure.antiMapBilin {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ)
    (hbl : IsAnnihilatorValuedStructure R bl) :
    IsAnnihilatorValuedStructure R (NonAssocAlgebra.antiMapBilin ϕ bl) := by
  have hsymm : IsAntiAut R ϕ.symm := hϕ.symm
  refine ⟨isAssociative_antiMapBilin hbl.1, fun a b c ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hbl.2 (ϕ.symm c) (ϕ.symm b) (ϕ.symm a)
  simp only [LinearMap.mul_apply'] at h1 h2 h3 h4 ⊢; simp only [antiMapBilin_apply]
  exact ⟨by rw [hsymm a b, h4, map_zero], by rw [← ϕ.apply_symm_apply c, ← hϕ, h3, map_zero],
    by rw [← ϕ.apply_symm_apply a, ← hϕ, h2, map_zero], by rw [hsymm b c, h1, map_zero]⟩

/-- Pushforward of a proper totally compatible structure along `e : A ≃ₙₐ[R] B` is proper. -/
theorem IsProperTotallyCompatibleStructure.mapBilin (e : A ≃ₙₐ[R] B)
    (h : IsProperTotallyCompatibleStructure R star) :
    IsProperTotallyCompatibleStructure R (NonAssocAlgebra.mapBilin (toLinearEquiv e) star) := by
  obtain ⟨φ, bl, hφ, hbl, rfl⟩ := h
  let ψ : B →ₗ[R] B := (toLinearEquiv e).toLinearMap ∘ₗ φ ∘ₗ (toLinearEquiv e).symm.toLinearMap
  have hψ : NonAssocRing.IsCentroidMap ψ := NonAssocRing.isCentroidMap_iff.mpr fun a b ↦ by
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toLinearEquiv_apply,
      toLinearEquiv_symm_apply, map_mul e.symm]
    exact ⟨by rw [hφ.map_mul_right, map_mul e, e.apply_symm_apply],
      by rw [hφ.map_mul_left, map_mul e, e.apply_symm_apply]⟩
  have hcent_eq :
      NonAssocAlgebra.mapBilin (toLinearEquiv e) (centroidMul R φ) = centroidMul R ψ := by
    ext a b
    simp only [mapBilin_apply, centroidMul_apply, ψ, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
      toLinearEquiv_apply, toLinearEquiv_symm_apply, map_mul e.symm]
  exact ⟨ψ, NonAssocAlgebra.mapBilin (toLinearEquiv e) bl, hψ, hbl.mapBilin e,
    by rw [mapBilin_add, hcent_eq]⟩

/-- Opposite pushforward of a proper totally compatible structure along `ϕ` is proper. -/
theorem IsProperTotallyCompatibleStructure.antiMapBilin {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ)
    (h : IsProperTotallyCompatibleStructure R star) :
    IsProperTotallyCompatibleStructure R (NonAssocAlgebra.antiMapBilin ϕ star) := by
  have hsymm : IsAntiAut R ϕ.symm := hϕ.symm
  obtain ⟨φ, bl, hφ, hbl, rfl⟩ := h
  let ψ : B →ₗ[R] B := ϕ.toLinearMap ∘ₗ φ ∘ₗ ϕ.symm.toLinearMap
  have hψ : NonAssocRing.IsCentroidMap ψ := NonAssocRing.isCentroidMap_iff.mpr fun a b ↦ by
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm a b]
    exact ⟨by rw [hφ.map_mul_left, hϕ, ϕ.apply_symm_apply],
      by rw [hφ.map_mul_right, hϕ, ϕ.apply_symm_apply]⟩
  have hcent_eq : NonAssocAlgebra.antiMapBilin ϕ (centroidMul R φ) = centroidMul R ψ := by
    ext a b
    simp only [antiMapBilin_apply, centroidMul_apply, ψ, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, hsymm a b]
  exact ⟨ψ, NonAssocAlgebra.antiMapBilin ϕ bl, hψ, hbl.antiMapBilin hϕ,
    by rw [antiMapBilin_add, hcent_eq]⟩

/-- Closure of `IsProperTotallyCompatibleStructure` under structure isomorphisms on `(A, ·)`. -/
theorem IsProperTotallyCompatibleStructure.of_areIsomorphicStructures
    (h : IsProperTotallyCompatibleStructure R star₁)
    (hiso : AreIsomorphicStructures R star₁ star₂) :
    IsProperTotallyCompatibleStructure R star₂ := by
  obtain ⟨ϕ, rfl⟩ := (areIsomorphicStructures_iff_exists_mapBilin R).mp hiso; exact h.mapBilin ϕ

/-- Closure of `IsProperTotallyCompatibleStructure` under structure anti-isomorphisms on `A`. -/
theorem IsProperTotallyCompatibleStructure.of_areAntiIsomorphicStructures
    (h : IsProperTotallyCompatibleStructure R star₁)
    (hanti : AreAntiIsomorphicStructures R star₁ star₂) :
    IsProperTotallyCompatibleStructure R star₂ := by
  obtain ⟨ϕ, hϕ, rfl⟩ := (areAntiIsomorphicStructures_iff_exists_antiMapBilin R).mp hanti
  exact h.antiMapBilin hϕ
end ProperTransport

end NonAssocAlgebra
