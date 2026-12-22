module

public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import PaperLib.RingTheory.GradedAlgebra.GroupRadical
public import PaperLib.RingTheory.NonUnitalSubring.LocalUnits
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Graded-Simple Algebras and Induced Matrix and Tensor Gradings

This module develops foundational Layer 3 infrastructure for graded-simple `K`-algebras and
induced group gradings on matrix algebras `Matrix (Fin t) (Fin t) D` and tensor products
`Matrix (Fin t) (Fin t) K ⊗[K] D` over a `G`-graded `K`-algebra `(D, 𝒟)`:

1. **Graded-simple `K`-algebras (`GradedAlgebra.IsGradedSimple`)**:
   definition, `_def`/`_iff` characterizations, bridge to `Ring.IsGradedSimple`, implication from
   `IsSimpleRing`, invariance under `GradedAlgEquiv` (`IsGradedSimple.congr`), and `[Nontrivial]`
   positive (`ℚ`) and negative (`ℚ × ℚ`) witnesses.
2. **Induced matrix and matrix-tensor gradings (`GradedAlgebra.matrixGrading`,
   `GradedAlgebra.matrixTensorGrading`)**:
   for an `Additive G`-graded `K`-algebra `(D, 𝒟)` and a tuple `γ : Fin t → G`, defines the matrix
   grading `M ∈ matrixGrading 𝒟 γ g ↔ ∀ i j, M i j ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * g * γ j))`,
   the canonical algebra equivalence `matrixTensorAlgEquiv : Matrix (Fin t) (Fin t) K ⊗[K] D ≃ₐ[K]
   Matrix (Fin t) (Fin t) D`, and the pulled-back tensor grading `matrixTensorGrading 𝒟 γ`, proves
   both are internal `GradedAlgebra`s with `matrixTensorGradingEquiv : matrixTensorGrading 𝒟 γ
   ≃ₐᵍ[K] matrixGrading 𝒟 γ`, and records degree formulas for matrix units and pure tensors.
3. **Symmetries and block-grouped tuples**:
   graded equivalences under multiplying `γ i` by support elements
   (`matrixGradingEquivMulSupport`), permuting `γ` (`matrixGradingEquivPerm`),
   right-translating `γ` by a constant when `G` is abelian (`matrixGrading_mul_const`),
   transporting graded equivalences `𝒟 ≃ₐᵍ[K] 𝒟'` (`matrixGradingEquivCongr`,
   `matrixTensorGradingEquivCongr`), block-grouped tuples `blockTuple κ γ` with `blockIndex κ`
   and `blockInterval κ l`, `matrixBlockGrading`, `matrixBlockTensorGrading`, and the degree-zero
   block decomposition `matrixGradingZeroBlockEquiv : (matrixBlockGrading 𝒟 κ γ 0) ≃ₐ[K]
   ∏ l, Matrix (Fin (κ l)) (Fin (κ l)) (𝒟 0)` when the `γ l` lie in distinct cosets of
   `supportSubgroup 𝒟`.

## Main declarations

- `GradedAlgebra.IsGradedSimple`, `GradedAlgebra.isGradedSimple_def`,
  `GradedAlgebra.isGradedSimple_iff`, `GradedAlgebra.isGradedSimple_iff_ring`,
  `GradedAlgebra.IsGradedSimple.of_isSimpleRing`, `GradedAlgebra.IsGradedSimple.congr`,
  `GradedAlgebra.isGradedSimple_ratTrivialGrading`,
  `GradedAlgebra.not_isGradedSimple_ratProdTrivialGrading`.
- `GradedAlgebra.matrixTensorAlgEquiv`, `GradedAlgebra.matrixGrading`,
  `GradedAlgebra.instGradedAlgebraMatrixGrading`, `GradedAlgebra.matrixTensorGrading`,
  `GradedAlgebra.instGradedAlgebraMatrixTensorGrading`, `GradedAlgebra.matrixTensorGradingEquiv`,
  `GradedAlgebra.single_mem_matrixGrading`, `GradedAlgebra.single_tmul_mem_matrixTensorGrading`.
- `GradedAlgebra.matrixGradingEquivMulSupport`, `GradedAlgebra.matrixGradingEquivPerm`,
  `GradedAlgebra.matrixGrading_mul_const`, `GradedAlgebra.matrixGradingEquivCongr`,
  `GradedAlgebra.matrixTensorGradingEquivCongr`.
- `GradedAlgebra.blockIndex`, `GradedAlgebra.blockInterval`, `GradedAlgebra.blockTuple`,
  `GradedAlgebra.matrixBlockGrading`, `GradedAlgebra.matrixBlockTensorGrading`,
  `GradedAlgebra.matrixBlockTensorGradingEquiv`, `GradedAlgebra.matrixGradingZeroBlockEquiv`.
-/

@[expose] public section

open scoped TensorProduct

namespace GradedAlgebra

/-! ### 1. Graded-simple algebras -/

section GradedSimple

variable {ι K A : Type*} [DecidableEq ι] [CommSemiring K] [Ring A] [Algebra K A]

/-- An internally `ι`-graded `K`-algebra `(A, 𝒜)` is **graded-simple** if `A` is nontrivial and
every homogeneous two-sided ideal of `A` is `⊥` or `⊤`. -/
def IsGradedSimple (𝒜 : ι → Submodule K A) [DirectSum.Decomposition 𝒜] : Prop :=
  Nontrivial A ∧
    ∀ I : TwoSidedIdeal A, (∀ x ∈ I, ∀ g : ι, (DirectSum.decompose 𝒜 x g : A) ∈ I) →
      I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `GradedAlgebra.IsGradedSimple`. -/
theorem isGradedSimple_def (𝒜 : ι → Submodule K A) [DirectSum.Decomposition 𝒜] :
    IsGradedSimple 𝒜 =
      (Nontrivial A ∧
        ∀ I : TwoSidedIdeal A, (∀ x ∈ I, ∀ g : ι, (DirectSum.decompose 𝒜 x g : A) ∈ I) →
          I = ⊥ ∨ I = ⊤) := rfl

/-- Characterization of `GradedAlgebra.IsGradedSimple`. -/
@[simp, grind =]
theorem isGradedSimple_iff (𝒜 : ι → Submodule K A) [DirectSum.Decomposition 𝒜] :
    IsGradedSimple 𝒜 ↔
      Nontrivial A ∧
        ∀ I : TwoSidedIdeal A, (∀ x ∈ I, ∀ g : ι, (DirectSum.decompose 𝒜 x g : A) ∈ I) →
          I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Underlying additive-subgroup decomposition of an `R`-submodule decomposition when `R` is a
commutative ring. -/
@[instance_reducible]
def toAddSubgroupDecomposition {R : Type*} [CommRing R] [Algebra R A]
    (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (fun i ↦ (𝒜 i).toAddSubgroup) where
  decompose' x :=
    DirectSum.map (fun i ↦ AddMonoidHom.id (𝒜 i)) (DirectSum.decompose 𝒜 x)
  left_inv x := by
    have h := DirectSum.Decomposition.left_inv (ℳ := 𝒜) x
    have hmap : ∀ y : DirectSum ι (fun i ↦ 𝒜 i),
        DirectSum.coeAddMonoidHom (fun i ↦ (𝒜 i).toAddSubgroup)
          (DirectSum.map (fun i ↦ AddMonoidHom.id (𝒜 i)) y) =
        DirectSum.coeAddMonoidHom 𝒜 y := fun y ↦ by
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i z =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of 𝒜 i z]
        exact DirectSum.coeAddMonoidHom_of (fun j ↦ (𝒜 j).toAddSubgroup) i z
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    exact (hmap (DirectSum.decompose 𝒜 x)).trans h
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i z =>
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.decompose_of_mem 𝒜 z.property, DirectSum.map_of]
      rfl
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      rw [map_add, DirectSum.decompose_add, map_add, hx, hy]

/-- Bridge between `GradedAlgebra.IsGradedSimple 𝒜` and `Ring.IsGradedSimple` on the underlying
family of additive subgroups `fun i ↦ (𝒜 i).toAddSubgroup`. -/
theorem isGradedSimple_iff_ring {R : Type*} [CommRing R] [Algebra R A]
    (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜] :
    let _ : DirectSum.Decomposition (fun i ↦ (𝒜 i).toAddSubgroup) := toAddSubgroupDecomposition 𝒜
    IsGradedSimple 𝒜 ↔ Ring.IsGradedSimple (fun i ↦ (𝒜 i).toAddSubgroup) := by
  dsimp only
  let _ : DirectSum.Decomposition (fun i ↦ (𝒜 i).toAddSubgroup) := toAddSubgroupDecomposition 𝒜
  rw [isGradedSimple_iff, Ring.isGradedSimple_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun I ↦ imp_congr_left ?_
  rw [Ring.isGradedTwoSidedIdeal_iff]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have heq : ((DirectSum.decompose (fun i ↦ (𝒜 i).toAddSubgroup) x g : (𝒜 g).toAddSubgroup) : A) =
      (DirectSum.decompose 𝒜 x g : A) := by
    change ((DirectSum.map (fun i ↦ AddMonoidHom.id (𝒜 i)) (DirectSum.decompose 𝒜 x) g : 𝒜 g) : A) =
      (DirectSum.decompose 𝒜 x g : A)
    simp
  rw [heq]

/-- Every simple ring equipped with an internal `K`-algebra grading is graded-simple. -/
theorem IsGradedSimple.of_isSimpleRing (𝒜 : ι → Submodule K A) [DirectSum.Decomposition 𝒜]
    [hS : IsSimpleRing A] : IsGradedSimple 𝒜 :=
  ⟨inferInstance, fun I _ ↦ hS.simple.eq_bot_or_eq_top I⟩

/-- A graded-simple algebra is nontrivial. -/
theorem IsGradedSimple.nontrivial {𝒜 : ι → Submodule K A} [DirectSum.Decomposition 𝒜]
    (h : IsGradedSimple 𝒜) : Nontrivial A := h.1

/-- Every homogeneous two-sided ideal of a graded-simple algebra is `⊥` or `⊤`. -/
theorem IsGradedSimple.eq_bot_or_eq_top {𝒜 : ι → Submodule K A} [DirectSum.Decomposition 𝒜]
    (h : IsGradedSimple 𝒜) {I : TwoSidedIdeal A}
    (hI : ∀ x ∈ I, ∀ g : ι, (DirectSum.decompose 𝒜 x g : A) ∈ I) : I = ⊥ ∨ I = ⊤ :=
  h.2 I hI

private lemma decompose_mul_mem_twoSided [AddMonoid ι] {𝒜 : ι → Submodule K A} [GradedAlgebra 𝒜]
    (I : TwoSidedIdeal A) (a b : A)
    (h : ∀ i j : ι, (DirectSum.decompose 𝒜 a i : A) * (DirectSum.decompose 𝒜 b j : A) ∈ I)
    (g : ι) : (DirectSum.decompose 𝒜 (a * b) g : A) ∈ I := by
  classical
  have hexpand : a * b = ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
      ∑ j ∈ (DirectSum.decompose 𝒜 b).support,
        (DirectSum.decompose 𝒜 a i : A) * (DirectSum.decompose 𝒜 b j : A) := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose 𝒜 a, ← DirectSum.sum_support_decompose 𝒜 b]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  rw [hexpand, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun i _ ↦ ?_
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun j _ ↦ ?_
  have hij : (DirectSum.decompose 𝒜 a i : A) * (DirectSum.decompose 𝒜 b j : A) ∈ 𝒜 (i + j) :=
    SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a i).property
      (DirectSum.decompose 𝒜 b j).property
  by_cases hdeg : i + j = g
  · subst hdeg; rw [DirectSum.decompose_of_mem_same 𝒜 hij]; exact h i j
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hij hdeg]; exact I.zero_mem

/-- Every nonzero homogeneous element of a graded-simple algebra generates `⊤` as a two-sided
ideal. -/
theorem IsGradedSimple.twoSidedIdeal_span_singleton_eq_top [AddMonoid ι]
    {𝒜 : ι → Submodule K A} [GradedAlgebra 𝒜] (h : IsGradedSimple 𝒜)
    {g : ι} {a : A} (ha : a ∈ 𝒜 g) (hne : a ≠ 0) :
    TwoSidedIdeal.span ({a} : Set A) = ⊤ := by
  have hhom : ∀ x ∈ TwoSidedIdeal.span ({a} : Set A), ∀ k : ι,
      (DirectSum.decompose 𝒜 x k : A) ∈ TwoSidedIdeal.span ({a} : Set A) := by
    intro x hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem s hs =>
      intro k
      have hs' : s = a := Set.mem_singleton_iff.mp hs
      subst hs'
      by_cases hgk : g = k
      · subst hgk; rw [DirectSum.decompose_of_mem_same 𝒜 ha]; exact TwoSidedIdeal.subset_span rfl
      · rw [DirectSum.decompose_of_mem_ne 𝒜 ha hgk]; exact (TwoSidedIdeal.span _).zero_mem
    | zero => intro k; simp
    | add x y _ _ ihx ihy =>
      intro k
      rw [DirectSum.decompose_add, DFinsupp.add_apply, AddMemClass.coe_add]
      exact (TwoSidedIdeal.span _).add_mem (ihx k) (ihy k)
    | neg x _ ihx =>
      intro k
      have hneg : (DirectSum.decompose 𝒜 (-x) k : A) = -(DirectSum.decompose 𝒜 x k : A) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← AddMemClass.coe_add, ← DFinsupp.add_apply, ← DirectSum.decompose_add,
          neg_add_cancel, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
      rw [hneg]
      exact (TwoSidedIdeal.span _).neg_mem (ihx k)
    | left_absorb c y _ ihy =>
      exact decompose_mul_mem_twoSided (TwoSidedIdeal.span _) c y fun _ j ↦
        (TwoSidedIdeal.span _).mul_mem_left _ _ (ihy j)
    | right_absorb c y _ ihy =>
      exact decompose_mul_mem_twoSided (TwoSidedIdeal.span _) y c fun i _ ↦
        (TwoSidedIdeal.span _).mul_mem_right _ _ (ihy i)
  refine (h.eq_bot_or_eq_top hhom).resolve_left fun hbot ↦ hne ?_
  have hmem : a ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ TwoSidedIdeal.subset_span (Set.mem_singleton a)
  exact (TwoSidedIdeal.mem_bot (R := A)).mp hmem

private theorem isGradedSimple_of_gradedAlgEquiv [AddMonoid ι] {B : Type*} [Ring B] [Algebra K B]
    {𝒜 : ι → Submodule K A} {ℬ : ι → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (e : 𝒜 ≃ₐᵍ[K] ℬ) (hA : IsGradedSimple 𝒜) : IsGradedSimple ℬ := by
  obtain ⟨x₁, x₂, hne⟩ := hA.nontrivial
  refine ⟨⟨e x₁, e x₂, fun h ↦ hne (e.injective h)⟩, fun J hJ ↦ ?_⟩
  let I : TwoSidedIdeal A := J.comap e.toRingHom
  have hI : ∀ x ∈ I, ∀ g : ι, (DirectSum.decompose 𝒜 x g : A) ∈ I := fun x hx g ↦ by
    rw [TwoSidedIdeal.mem_comap] at hx ⊢
    change e (DirectSum.decompose 𝒜 x g : A) ∈ J
    rw [e.map_directSumDecompose x g]
    exact hJ (e x) hx g
  rcases hA.eq_bot_or_eq_top hI with hbot | htop
  · left
    ext y
    constructor
    · intro hy
      have hmem : e.symm y ∈ I := by
        rw [TwoSidedIdeal.mem_comap]
        change e (e.symm y) ∈ J
        simpa using hy
      rw [hbot, TwoSidedIdeal.mem_bot] at hmem
      have hy0 : y = 0 := by simpa using congrArg e hmem
      exact (TwoSidedIdeal.mem_bot (R := B)).mpr hy0
    · intro hy
      rw [(TwoSidedIdeal.mem_bot (R := B)).mp hy]
      exact J.zero_mem
  · right
    ext y
    refine ⟨fun _ ↦ TwoSidedIdeal.mem_top _, fun _ ↦ ?_⟩
    have hmem : e.symm y ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_comap] at hmem
    change e (e.symm y) ∈ J at hmem
    simpa using hmem

/-- `IsGradedSimple` is invariant under graded `K`-algebra equivalences. -/
theorem IsGradedSimple.congr [AddMonoid ι] {B : Type*} [Ring B] [Algebra K B]
    {𝒜 : ι → Submodule K A} {ℬ : ι → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (e : 𝒜 ≃ₐᵍ[K] ℬ) : IsGradedSimple 𝒜 ↔ IsGradedSimple ℬ :=
  ⟨isGradedSimple_of_gradedAlgEquiv e, isGradedSimple_of_gradedAlgEquiv e.symm⟩

end GradedSimple

section GradedSimpleWitnesses

/-- Trivial `ZMod 2`-grading on `ℚ`, concentrating everything in degree `0`. -/
def ratTrivialGrading (g : Additive (Multiplicative (ZMod 2))) : Submodule ℚ ℚ :=
  if g = 0 then ⊤ else ⊥

/-- `SetLike.GradedMonoid` instance for the trivial `ZMod 2`-grading on `ℚ`. -/
instance instGradedMonoidRatTrivialGrading : SetLike.GradedMonoid ratTrivialGrading where
  one_mem := by simp [ratTrivialGrading]
  mul_mem i j x y hx hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj; simp [ratTrivialGrading]
    · simp [ratTrivialGrading, hj] at hy; simp [hy]
    · simp [ratTrivialGrading, hi] at hx; simp [hx]
    · simp [ratTrivialGrading, hi] at hx; simp [hx]

/-- `DirectSum.Decomposition` instance for the trivial `ZMod 2`-grading on `ℚ`. -/
instance instDecompositionRatTrivialGrading : DirectSum.Decomposition ratTrivialGrading where
  decompose' x :=
    DirectSum.of (fun g ↦ ratTrivialGrading g) 0 ⟨x, by simp [ratTrivialGrading]⟩
  left_inv x := by simp
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      rw [show (⟨(0 : ℚ), by simp [ratTrivialGrading]⟩ : ratTrivialGrading 0) = 0 from rfl,
        map_zero]
    | of g z =>
      simp only [DirectSum.coeAddMonoidHom_of]
      by_cases hg : g = 0
      · subst hg; rfl
      · have hz : z = 0 := by
          apply Subtype.ext
          set x : ℚ := z.val
          have hmem : x ∈ ratTrivialGrading g := z.property
          rw [ratTrivialGrading, ite_eq_right_iff.mpr (fun h ↦ absurd h hg),
            Submodule.mem_bot] at hmem
          exact hmem
        subst hz
        simp only [ZeroMemClass.coe_zero, map_zero]
        rw [show (⟨(0 : ℚ), by simp [ratTrivialGrading]⟩ : ratTrivialGrading 0) = 0 from rfl,
          map_zero]
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      have hsub : (⟨DirectSum.coeAddMonoidHom ratTrivialGrading (x + y),
            by simp [ratTrivialGrading]⟩ : ratTrivialGrading 0) =
          ⟨DirectSum.coeAddMonoidHom ratTrivialGrading x, by simp [ratTrivialGrading]⟩ +
          ⟨DirectSum.coeAddMonoidHom ratTrivialGrading y, by simp [ratTrivialGrading]⟩ :=
        Subtype.ext (map_add _ x y)
      rw [hsub, map_add, hx, hy]

/-- `GradedAlgebra` instance for the trivial `ZMod 2`-grading on `ℚ`. -/
instance instGradedAlgebraRatTrivialGrading : GradedAlgebra ratTrivialGrading := {}

/-- Positive `[Nontrivial]` witness: `ℚ` with the trivial `ZMod 2`-grading is graded-simple. -/
theorem isGradedSimple_ratTrivialGrading : IsGradedSimple ratTrivialGrading :=
  IsGradedSimple.of_isSimpleRing ratTrivialGrading

@[simp]
theorem ratProdTrivialGrading_zero : ratProdTrivialGrading 0 = ⊤ := rfl

@[simp]
theorem ratProdTrivialGrading_ne_zero {g : Additive (Multiplicative (ZMod 2))} (hg : g ≠ 0) :
    ratProdTrivialGrading g = ⊥ := ite_eq_right_iff.mpr (fun h ↦ absurd h hg)

/-- `SetLike.GradedMonoid` instance for the trivial `ZMod 2`-grading on `ℚ × ℚ`. -/
instance instGradedMonoidRatProdTrivialGrading : SetLike.GradedMonoid ratProdTrivialGrading where
  one_mem := by rw [ratProdTrivialGrading_zero]; trivial
  mul_mem i j x y hx hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj; rw [zero_add, ratProdTrivialGrading_zero]; trivial
    · rw [ratProdTrivialGrading_ne_zero hj, Submodule.mem_bot] at hy
      rw [hy, mul_zero]; exact Submodule.zero_mem _
    · rw [ratProdTrivialGrading_ne_zero hi, Submodule.mem_bot] at hx
      rw [hx, zero_mul]; exact Submodule.zero_mem _
    · rw [ratProdTrivialGrading_ne_zero hi, Submodule.mem_bot] at hx
      rw [hx, zero_mul]; exact Submodule.zero_mem _

/-- `DirectSum.Decomposition` instance for the trivial `ZMod 2`-grading on `ℚ × ℚ`. -/
instance instDecompositionRatProdTrivialGrading :
    DirectSum.Decomposition ratProdTrivialGrading where
  decompose' x :=
    DirectSum.of (fun g ↦ ratProdTrivialGrading g) 0
      ⟨x, by rw [ratProdTrivialGrading_zero]; trivial⟩
  left_inv x := DirectSum.coeAddMonoidHom_of ratProdTrivialGrading 0 _
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      rw [show (⟨(0 : ℚ × ℚ), by rw [ratProdTrivialGrading_zero]; trivial⟩ :
          ratProdTrivialGrading 0) = 0 from rfl, map_zero]
    | of g z =>
      simp only [DirectSum.coeAddMonoidHom_of]
      by_cases hg : g = 0
      · subst hg; rfl
      · have hz : z = 0 := by
          apply Subtype.ext
          set x : ℚ × ℚ := z.val
          have hmem : x ∈ ratProdTrivialGrading g := z.property
          rw [ratProdTrivialGrading_ne_zero hg, Submodule.mem_bot] at hmem
          exact hmem
        subst hz
        simp only [ZeroMemClass.coe_zero, map_zero]
        rw [show (⟨(0 : ℚ × ℚ), by rw [ratProdTrivialGrading_zero]; trivial⟩ :
            ratProdTrivialGrading 0) = 0 from rfl, map_zero]
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      have hsub : (⟨DirectSum.coeAddMonoidHom ratProdTrivialGrading (x + y),
            by rw [ratProdTrivialGrading_zero]; trivial⟩ : ratProdTrivialGrading 0) =
          ⟨DirectSum.coeAddMonoidHom ratProdTrivialGrading x,
            by rw [ratProdTrivialGrading_zero]; trivial⟩ +
          ⟨DirectSum.coeAddMonoidHom ratProdTrivialGrading y,
            by rw [ratProdTrivialGrading_zero]; trivial⟩ :=
        Subtype.ext (map_add _ x y)
      rw [hsub, map_add, hx, hy]

/-- `GradedAlgebra` instance for the trivial `ZMod 2`-grading on `ℚ × ℚ`. -/
instance instGradedAlgebraRatProdTrivialGrading : GradedAlgebra ratProdTrivialGrading := {}

/-- Negative `[Nontrivial]` witness: `ℚ × ℚ` with the trivial `ZMod 2`-grading is not
graded-simple, witnessed by the proper nonzero homogeneous two-sided ideal `ℚ × {0}`. -/
theorem not_isGradedSimple_ratProdTrivialGrading : ¬ IsGradedSimple ratProdTrivialGrading := by
  intro hgs
  let I : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.span {((1 : ℚ), (0 : ℚ))}
  have hmem : ∀ p : ℚ × ℚ, p ∈ I ↔ p.2 = 0 := fun p ↦ by
    constructor
    · intro hp
      induction hp using TwoSidedIdeal.span_induction with
      | mem x hx => rw [Set.mem_singleton_iff.mp hx]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | neg x _ hx => simp [hx]
      | left_absorb a y _ hy => simp [hy]
      | right_absorb b y _ hy => simp [hy]
    · intro hp
      have hprod : p = p * ((1 : ℚ), (0 : ℚ)) := Prod.ext (by simp) (by simp [hp])
      rw [hprod]
      exact I.mul_mem_left p _ (TwoSidedIdeal.subset_span rfl)
  have hhom : ∀ x ∈ I, ∀ g, (DirectSum.decompose ratProdTrivialGrading x g : ℚ × ℚ) ∈ I := by
    intro x hx g
    have hx0 : x ∈ ratProdTrivialGrading 0 := by rw [ratProdTrivialGrading_zero]; trivial
    by_cases hg : g = 0
    · subst hg
      rwa [DirectSum.decompose_of_mem_same ratProdTrivialGrading hx0]
    · rw [DirectSum.decompose_of_mem_ne ratProdTrivialGrading hx0 (Ne.symm hg)]
      exact I.zero_mem
  rcases hgs.eq_bot_or_eq_top hhom with hbot | htop
  · have h10 : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : TwoSidedIdeal (ℚ × ℚ)) :=
      hbot ▸ TwoSidedIdeal.subset_span rfl
    have := congrArg Prod.fst ((TwoSidedIdeal.mem_bot (R := ℚ × ℚ)).mp h10)
    norm_num at this
  · have h11 : ((1 : ℚ), (1 : ℚ)) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    have := (hmem (1, 1)).mp h11
    norm_num at this

end GradedSimpleWitnesses

/-! ### 2. Induced matrix and matrix-tensor gradings -/

section MatrixAndTensorGrading

/-- Canonical `K`-algebra isomorphism
`Matrix (Fin t) (Fin t) K ⊗[K] D ≃ₐ[K] Matrix (Fin t) (Fin t) D` sending
`Matrix.single i j 1 ⊗ₜ d` to `Matrix.single i j d`. -/
def matrixTensorAlgEquiv (K D : Type*) [CommSemiring K] [Semiring D] [Algebra K D] (t : ℕ) :
    Matrix (Fin t) (Fin t) K ⊗[K] D ≃ₐ[K] Matrix (Fin t) (Fin t) D :=
  (Algebra.TensorProduct.comm K (Matrix (Fin t) (Fin t) K) D).trans
    (matrixEquivTensor (Fin t) K D).symm

/-- Unfolding lemma for `matrixTensorAlgEquiv`. -/
theorem matrixTensorAlgEquiv_def (K D : Type*) [CommSemiring K] [Semiring D] [Algebra K D]
    (t : ℕ) :
    matrixTensorAlgEquiv K D t =
      (Algebra.TensorProduct.comm K (Matrix (Fin t) (Fin t) K) D).trans
        (matrixEquivTensor (Fin t) K D).symm := rfl

variable {K G D : Type*} [CommSemiring K] [Group G] [Ring D] [Algebra K D]

@[simp, grind =]
theorem matrixTensorAlgEquiv_tmul (t : ℕ) (M : Matrix (Fin t) (Fin t) K) (d : D) :
    matrixTensorAlgEquiv K D t (M ⊗ₜ[K] d) = d • M.map (algebraMap K D) := rfl

@[grind =]
theorem matrixTensorAlgEquiv_single_tmul (t : ℕ) (i j : Fin t) (d : D) :
    matrixTensorAlgEquiv K D t (Matrix.single i j (1 : K) ⊗ₜ[K] d) = Matrix.single i j d := by
  ext a b
  simp only [matrixTensorAlgEquiv_tmul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.single]
  by_cases h : i = a ∧ j = b <;> simp [h]

@[simp, grind =]
theorem matrixTensorAlgEquiv_symm_single (t : ℕ) (i j : Fin t) (d : D) :
    (matrixTensorAlgEquiv K D t).symm (Matrix.single i j d) =
      Matrix.single i j (1 : K) ⊗ₜ[K] d := by
  apply (matrixTensorAlgEquiv K D t).injective
  rw [AlgEquiv.apply_symm_apply, matrixTensorAlgEquiv_single_tmul]

/-- The induced `Additive G`-grading on `Matrix (Fin t) (Fin t) D` associated with an
`Additive G`-grading `𝒟` on `D` and a tuple `γ : Fin t → G`:
`M ∈ matrixGrading 𝒟 γ g ↔ ∀ i j, M i j ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j))`.
Equivalently, `Matrix.single i j d` has degree `γ i * h * (γ j)⁻¹` when `d ∈ 𝒟 (Additive.ofMul h)`.
-/
def matrixGrading {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G) (g : Additive G) :
    Submodule K (Matrix (Fin t) (Fin t) D) where
  carrier := {M | ∀ i j, M i j ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j))}
  add_mem' hM hN i j := (𝒟 _).add_mem (hM i j) (hN i j)
  zero_mem' _ _ := (𝒟 _).zero_mem
  smul_mem' c _ hM i j := (𝒟 _).smul_mem c (hM i j)

/-- Unfolding lemma for `GradedAlgebra.matrixGrading`. -/
theorem matrixGrading_def {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G)
    (g : Additive G) (M : Matrix (Fin t) (Fin t) D) :
    M ∈ matrixGrading 𝒟 γ g ↔
      ∀ i j, M i j ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j)) := Iff.rfl

/-- Membership characterization of `GradedAlgebra.matrixGrading`. -/
@[simp, grind =]
theorem mem_matrixGrading_iff {t : ℕ} {𝒟 : Additive G → Submodule K D} {γ : Fin t → G}
    {g : Additive G} {M : Matrix (Fin t) (Fin t) D} :
    M ∈ matrixGrading 𝒟 γ g ↔
      ∀ i j, M i j ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j)) := Iff.rfl

/-- A matrix unit `Matrix.single i j d` with `d ∈ 𝒟 (Additive.ofMul h)` lies in
`matrixGrading 𝒟 γ (Additive.ofMul (γ i * h * (γ j)⁻¹))`. -/
theorem single_mem_matrixGrading {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G)
    {i j : Fin t} {h : G} {d : D} (hd : d ∈ 𝒟 (Additive.ofMul h)) :
    Matrix.single i j d ∈ matrixGrading 𝒟 γ (Additive.ofMul (γ i * h * (γ j)⁻¹)) := by
  intro a b
  by_cases hab : i = a ∧ j = b
  · rcases hab with ⟨rfl, rfl⟩
    rw [Matrix.single_apply_same, toMul_ofMul]
    have heq : (γ i)⁻¹ * (γ i * h * (γ j)⁻¹) * γ j = h := by group
    simpa [heq] using hd
  · have h0 : Matrix.single i j d a b = 0 := by simp [Matrix.single, hab]
    rw [h0]; exact (𝒟 _).zero_mem

/-- Entrywise characterization of `Matrix.single i j d ∈ matrixGrading 𝒟 γ g`. -/
theorem single_mem_matrixGrading_iff {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G)
    (i j : Fin t) (g : Additive G) (d : D) :
    Matrix.single i j d ∈ matrixGrading 𝒟 γ g ↔
      d ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j)) := by
  constructor
  · intro h; simpa using h i j
  · intro hd a b
    by_cases hab : i = a ∧ j = b
    · rcases hab with ⟨rfl, rfl⟩; simpa using hd
    · have h0 : Matrix.single i j d a b = 0 := by simp [Matrix.single, hab]
      rw [h0]; exact (𝒟 _).zero_mem

/-- `SetLike.GradedMonoid` instance for the induced matrix grading `matrixGrading 𝒟 γ`. -/
instance instGradedMonoidMatrixGrading {t : ℕ} (𝒟 : Additive G → Submodule K D)
    [SetLike.GradedMonoid 𝒟] (γ : Fin t → G) :
    SetLike.GradedMonoid (matrixGrading 𝒟 γ) where
  one_mem := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, toMul_zero, mul_one, inv_mul_cancel]
      exact SetLike.one_mem_graded 𝒟
    · simp only [Matrix.one_apply_ne hij]; exact (𝒟 _).zero_mem
  mul_mem g₁ g₂ M N hM hN i j := by
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hmul := SetLike.mul_mem_graded (hM i k) (hN k j)
    have hdeg : Additive.ofMul ((γ i)⁻¹ * Additive.toMul g₁ * γ k) +
        Additive.ofMul ((γ k)⁻¹ * Additive.toMul g₂ * γ j) =
        Additive.ofMul ((γ i)⁻¹ * Additive.toMul (g₁ + g₂) * γ j) := by
      apply Additive.toMul.injective
      simp only [toMul_add, toMul_ofMul]
      group
    rwa [hdeg] at hmul

/-- Decomposition homomorphism for `matrixGrading 𝒟 γ`, decomposing each matrix entrywise. -/
noncomputable def matrixGradingDecompose {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [DirectSum.Decomposition 𝒟] (γ : Fin t → G) :
    Matrix (Fin t) (Fin t) D →+ DirectSum (Additive G) (fun g ↦ matrixGrading 𝒟 γ g) := by
  classical
  exact
    { toFun := fun M ↦ ∑ i : Fin t, ∑ j : Fin t,
        (DirectSum.decompose 𝒟 (M i j)).sum fun h dh ↦
          DirectSum.of (fun g ↦ matrixGrading 𝒟 γ g)
            (Additive.ofMul (γ i * Additive.toMul h * (γ j)⁻¹))
            ⟨Matrix.single i j (dh : D),
              single_mem_matrixGrading 𝒟 γ (h := Additive.toMul h) dh.property⟩
      map_zero' := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.zero_apply, DirectSum.decompose_zero, DFinsupp.sum_zero_index]
      map_add' := fun M N ↦ by
        simp only [Matrix.add_apply, DirectSum.decompose_add]
        have hterm0 : ∀ (i j : Fin t) (h : Additive G),
            DirectSum.of (fun g ↦ matrixGrading 𝒟 γ g)
              (Additive.ofMul (γ i * Additive.toMul h * (γ j)⁻¹))
              ⟨Matrix.single i j ((0 : 𝒟 h) : D),
                single_mem_matrixGrading 𝒟 γ (h := Additive.toMul h) (0 : 𝒟 h).property⟩ = 0 := by
          intro i j h
          rw [show (⟨Matrix.single i j ((0 : 𝒟 h) : D), _⟩ :
            matrixGrading 𝒟 γ (Additive.ofMul (γ i * Additive.toMul h * (γ j)⁻¹))) = 0 from
            Subtype.ext (by simp), map_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact DFinsupp.sum_add_index (fun h ↦ hterm0 i j h) fun h a b ↦ by
          rw [← map_add]
          congr 1
          exact Subtype.ext (by simp [Matrix.single_add]) }

/-- `DirectSum.Decomposition` instance for the induced matrix grading `matrixGrading 𝒟 γ`. -/
noncomputable instance instDecompositionMatrixGrading {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [DirectSum.Decomposition 𝒟] (γ : Fin t → G) :
    DirectSum.Decomposition (matrixGrading 𝒟 γ) where
  decompose' := matrixGradingDecompose 𝒟 γ
  left_inv M := by
    classical
    change DirectSum.coeAddMonoidHom (fun g ↦ matrixGrading 𝒟 γ g)
      (matrixGradingDecompose 𝒟 γ M) = M
    simp only [matrixGradingDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
      map_dfinsuppSum, DirectSum.coeAddMonoidHom_of]
    ext a b
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [DFinsupp.sum, Matrix.sum_apply]
        exact Finset.sum_eq_zero fun h _ ↦ by simp [Matrix.single, hia])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    rw [Finset.sum_eq_single b (fun j _ hjb ↦ by
        rw [DFinsupp.sum, Matrix.sum_apply]
        exact Finset.sum_eq_zero fun h _ ↦ by simp [Matrix.single, hjb])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    rw [DFinsupp.sum, Matrix.sum_apply]
    have hsimp : ∑ x ∈ (DirectSum.decompose 𝒟 (M a b)).support,
        Matrix.single a b ((DirectSum.decompose 𝒟 (M a b) x : 𝒟 x) : D) a b =
        ∑ x ∈ (DirectSum.decompose 𝒟 (M a b)).support,
          ((DirectSum.decompose 𝒟 (M a b) x : 𝒟 x) : D) :=
      Finset.sum_congr rfl fun _ _ ↦ Matrix.single_apply_same _ _ _
    rw [hsimp]
    exact DirectSum.sum_support_decompose 𝒟 (M a b)
  right_inv y := by
    classical
    induction y using DirectSum.induction_on with
    | zero => simp
    | of g M =>
      rw [DirectSum.coeAddMonoidHom_of]
      simp only [matrixGradingDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hentry : ∀ i j : Fin t,
          (DirectSum.decompose 𝒟 (M.val i j)).sum (fun h dh ↦
            DirectSum.of (fun g' ↦ matrixGrading 𝒟 γ g')
              (Additive.ofMul (γ i * Additive.toMul h * (γ j)⁻¹))
              ⟨Matrix.single i j (dh : D),
                single_mem_matrixGrading 𝒟 γ (h := Additive.toMul h) dh.property⟩) =
          DirectSum.of (fun g' ↦ matrixGrading 𝒟 γ g') g
            ⟨Matrix.single i j (M.val i j),
              (single_mem_matrixGrading_iff 𝒟 γ i j g (M.val i j)).mpr (M.property i j)⟩ := by
        intro i j
        have hmem := M.property i j
        rw [DirectSum.decompose_of_mem 𝒟 hmem]
        have hof : DirectSum.of (fun h ↦ 𝒟 h)
            (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j)) ⟨M.val i j, hmem⟩ =
            DFinsupp.single (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j))
              (⟨M.val i j, hmem⟩ : 𝒟 _) := rfl
        rw [hof, DFinsupp.sum_single_index]
        · have hdeg : Additive.ofMul (γ i * Additive.toMul
              (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j)) * (γ j)⁻¹) = g := by
            apply Additive.toMul.injective
            simp only [toMul_ofMul]
            group
          have hof_eq : ∀ {a b : Additive G} (_ : a = b) (x : matrixGrading 𝒟 γ a)
              (y : matrixGrading 𝒟 γ b), x.val = y.val →
              DirectSum.of (fun g' ↦ matrixGrading 𝒟 γ g') a x =
                DirectSum.of (fun g' ↦ matrixGrading 𝒟 γ g') b y := by
            rintro a _ rfl x y hxy; exact congrArg _ (Subtype.ext hxy)
          exact hof_eq hdeg _ _ rfl
        · rw [show (⟨Matrix.single i j ((0 : 𝒟 _) : D), _⟩ :
              matrixGrading 𝒟 γ _) = 0 from Subtype.ext (by simp), map_zero]
      simp_rw [hentry, ← map_sum]
      congr 1
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      exact (Matrix.matrix_eq_sum_single M.val).symm
    | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]

/-- `GradedAlgebra` instance for the induced matrix grading `matrixGrading 𝒟 γ`. -/
noncomputable instance instGradedAlgebraMatrixGrading {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (γ : Fin t → G) :
    GradedAlgebra (matrixGrading 𝒟 γ) := {}

/-- Entrywise formula for `DirectSum.decompose (matrixGrading 𝒟 γ) M g`: the `(i, j)` entry of
the degree-`g` component of `M` is the degree-`(γ i)⁻¹ * g * γ j` component of `M i j`. -/
theorem decompose_matrixGrading_apply {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (γ : Fin t → G)
    (M : Matrix (Fin t) (Fin t) D) (g : Additive G) (i j : Fin t) :
    (DirectSum.decompose (matrixGrading 𝒟 γ) M g : Matrix (Fin t) (Fin t) D) i j =
      (DirectSum.decompose 𝒟 (M i j) (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j)) : D) := by
  classical
  have hM : M = ∑ g' ∈ (DirectSum.decompose (matrixGrading 𝒟 γ) M).support,
      (DirectSum.decompose (matrixGrading 𝒟 γ) M g' : Matrix (Fin t) (Fin t) D) :=
    (DirectSum.sum_support_decompose (matrixGrading 𝒟 γ) M).symm
  have hentry : M i j = ∑ g' ∈ (DirectSum.decompose (matrixGrading 𝒟 γ) M).support,
      (DirectSum.decompose (matrixGrading 𝒟 γ) M g' : Matrix (Fin t) (Fin t) D) i j := by
    conv_lhs => rw [hM]
    rw [Matrix.sum_apply]
  conv_rhs => rw [hentry]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hg : g ∈ (DirectSum.decompose (matrixGrading 𝒟 γ) M).support
  · rw [Finset.sum_eq_single g]
    · exact (DirectSum.decompose_of_mem_same 𝒟
        ((DirectSum.decompose (matrixGrading 𝒟 γ) M g).property i j)).symm
    · intro g' _ hg'
      have hne : Additive.ofMul ((γ i)⁻¹ * Additive.toMul g' * γ j) ≠
          Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j) := fun heq ↦ hg' <| by
        apply Additive.toMul.injective
        have := Additive.ofMul.injective heq
        exact mul_left_cancel (mul_right_cancel this)
      exact DirectSum.decompose_of_mem_ne 𝒟
        ((DirectSum.decompose (matrixGrading 𝒟 γ) M g').property i j) hne
    · intro hnot; exact absurd hg hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : DirectSum.decompose (matrixGrading 𝒟 γ) M g = 0 :=
        DFinsupp.notMem_support_iff.mp hg
      simp [h0]
    · intro g' hg'
      have hne' : g' ≠ g := fun heq ↦ hg (heq ▸ hg')
      have hne : Additive.ofMul ((γ i)⁻¹ * Additive.toMul g' * γ j) ≠
          Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j) := fun heq ↦ hne' <| by
        apply Additive.toMul.injective
        have := Additive.ofMul.injective heq
        exact mul_left_cancel (mul_right_cancel this)
      exact DirectSum.decompose_of_mem_ne 𝒟
        ((DirectSum.decompose (matrixGrading 𝒟 γ) M g').property i j) hne

/-- The induced `Additive G`-grading on `Matrix (Fin t) (Fin t) K ⊗[K] D` associated with an
`Additive G`-grading `𝒟` on `D` and a tuple `γ : Fin t → G`, defined as the pullback of
`matrixGrading 𝒟 γ` along `matrixTensorAlgEquiv K D t`. -/
def matrixTensorGrading {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G) (g : Additive G) :
    Submodule K (Matrix (Fin t) (Fin t) K ⊗[K] D) :=
  (matrixGrading 𝒟 γ g).comap (matrixTensorAlgEquiv K D t).toLinearMap

/-- Unfolding lemma for `GradedAlgebra.matrixTensorGrading`. -/
theorem matrixTensorGrading_def {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G)
    (g : Additive G) :
    matrixTensorGrading 𝒟 γ g =
      (matrixGrading 𝒟 γ g).comap (matrixTensorAlgEquiv K D t).toLinearMap := rfl

/-- Membership characterization of `GradedAlgebra.matrixTensorGrading`. -/
@[simp, grind =]
theorem mem_matrixTensorGrading_iff {t : ℕ} {𝒟 : Additive G → Submodule K D} {γ : Fin t → G}
    {g : Additive G} {x : Matrix (Fin t) (Fin t) K ⊗[K] D} :
    x ∈ matrixTensorGrading 𝒟 γ g ↔
      matrixTensorAlgEquiv K D t x ∈ matrixGrading 𝒟 γ g := Iff.rfl

/-- A pure tensor `Matrix.single i j 1 ⊗ₜ d` with `d ∈ 𝒟 (Additive.ofMul h)` lies in
`matrixTensorGrading 𝒟 γ (Additive.ofMul (γ i * h * (γ j)⁻¹))`. -/
theorem single_tmul_mem_matrixTensorGrading {t : ℕ} (𝒟 : Additive G → Submodule K D)
    (γ : Fin t → G) {i j : Fin t} {h : G} {d : D} (hd : d ∈ 𝒟 (Additive.ofMul h)) :
    Matrix.single i j (1 : K) ⊗ₜ[K] d ∈
      matrixTensorGrading 𝒟 γ (Additive.ofMul (γ i * h * (γ j)⁻¹)) := by
  rw [mem_matrixTensorGrading_iff, matrixTensorAlgEquiv_single_tmul]
  exact single_mem_matrixGrading 𝒟 γ hd

/-- `SetLike.GradedMonoid` instance for the induced matrix-tensor grading
`matrixTensorGrading 𝒟 γ`. -/
instance instGradedMonoidMatrixTensorGrading {t : ℕ} (𝒟 : Additive G → Submodule K D)
    [SetLike.GradedMonoid 𝒟] (γ : Fin t → G) :
    SetLike.GradedMonoid (matrixTensorGrading 𝒟 γ) where
  one_mem := by
    rw [mem_matrixTensorGrading_iff, map_one]
    exact SetLike.one_mem_graded (matrixGrading 𝒟 γ)
  mul_mem _ _ _ _ hx hy := by
    rw [mem_matrixTensorGrading_iff, map_mul]
    exact SetLike.mul_mem_graded hx hy

/-- Componentwise additive map from `matrixGrading 𝒟 γ g` to `matrixTensorGrading 𝒟 γ g` induced
by `(matrixTensorAlgEquiv K D t).symm`. -/
def matrixTensorPieceSymmHom {t : ℕ} (𝒟 : Additive G → Submodule K D) (γ : Fin t → G)
    (g : Additive G) :
    matrixGrading 𝒟 γ g →+ matrixTensorGrading 𝒟 γ g where
  toFun m := ⟨(matrixTensorAlgEquiv K D t).symm m.val, by
    rw [mem_matrixTensorGrading_iff, AlgEquiv.apply_symm_apply]; exact m.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- `DirectSum.Decomposition` instance for the induced matrix-tensor grading
`matrixTensorGrading 𝒟 γ`. -/
noncomputable instance instDecompositionMatrixTensorGrading {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [DirectSum.Decomposition 𝒟] (γ : Fin t → G) :
    DirectSum.Decomposition (matrixTensorGrading 𝒟 γ) where
  decompose' x :=
    DirectSum.map (matrixTensorPieceSymmHom 𝒟 γ)
      (DirectSum.decompose (matrixGrading 𝒟 γ) (matrixTensorAlgEquiv K D t x))
  left_inv x := by
    let e := matrixTensorAlgEquiv K D t
    have hcomp :
        DirectSum.coeAddMonoidHom (fun g ↦ matrixTensorGrading 𝒟 γ g)
          (DirectSum.map (matrixTensorPieceSymmHom 𝒟 γ)
            (DirectSum.decompose (matrixGrading 𝒟 γ) (e x))) =
        e.symm (DirectSum.coeAddMonoidHom (fun g ↦ matrixGrading 𝒟 γ g)
          (DirectSum.decompose (matrixGrading 𝒟 γ) (e x))) := by
      generalize DirectSum.decompose (matrixGrading 𝒟 γ) (e x) = z
      induction z using DirectSum.induction_on with
      | zero => simp
      | of g m =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    have hleft : DirectSum.coeAddMonoidHom (fun g ↦ matrixGrading 𝒟 γ g)
        (DirectSum.decompose (matrixGrading 𝒟 γ) (e x)) = e x :=
      DirectSum.Decomposition.left_inv (ℳ := matrixGrading 𝒟 γ) (e x)
    exact hcomp.trans (by rw [hleft, e.symm_apply_apply])
  right_inv y := by
    let e := matrixTensorAlgEquiv K D t
    induction y using DirectSum.induction_on with
    | zero => simp
    | of g z =>
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      have hz : e z.val ∈ matrixGrading 𝒟 γ g := z.property
      rw [DirectSum.decompose_of_mem (matrixGrading 𝒟 γ) hz, DirectSum.map_of]
      congr 1
      exact Subtype.ext (e.symm_apply_apply z.val)
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      rw [map_add, map_add, DirectSum.decompose_add, map_add, hx, hy]

/-- `GradedAlgebra` instance for the induced matrix-tensor grading `matrixTensorGrading 𝒟 γ`. -/
noncomputable instance instGradedAlgebraMatrixTensorGrading {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (γ : Fin t → G) :
    GradedAlgebra (matrixTensorGrading 𝒟 γ) := {}

/-- Canonical graded `K`-algebra equivalence between `matrixTensorGrading 𝒟 γ` and
`matrixGrading 𝒟 γ`. -/
noncomputable def matrixTensorGradingEquiv {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (γ : Fin t → G) :
    matrixTensorGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 γ :=
  { matrixTensorAlgEquiv K D t, (matrixTensorAlgEquiv K D t).toAlgHom with
    map_mem := fun hx ↦ hx }

/-- Unfolding lemma for `GradedAlgebra.matrixTensorGradingEquiv`. -/
theorem matrixTensorGradingEquiv_def {t : ℕ} [DecidableEq G] (𝒟 : Additive G → Submodule K D)
    [GradedAlgebra 𝒟] (γ : Fin t → G) :
    (matrixTensorGradingEquiv 𝒟 γ).toAlgEquiv = matrixTensorAlgEquiv K D t := rfl

@[simp, grind =]
theorem matrixTensorGradingEquiv_apply {t : ℕ} [DecidableEq G] (𝒟 : Additive G → Submodule K D)
    [GradedAlgebra 𝒟] (γ : Fin t → G) (x : Matrix (Fin t) (Fin t) K ⊗[K] D) :
    matrixTensorGradingEquiv 𝒟 γ x = matrixTensorAlgEquiv K D t x := rfl

@[simp, grind =]
theorem matrixTensorGradingEquiv_symm_apply {t : ℕ} [DecidableEq G]
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (γ : Fin t → G)
    (M : Matrix (Fin t) (Fin t) D) :
    (matrixTensorGradingEquiv 𝒟 γ).symm M = (matrixTensorAlgEquiv K D t).symm M := rfl

end MatrixAndTensorGrading

/-! ### 3. Symmetries of induced matrix gradings -/

section MatrixGradingSymmetries

variable {K G D : Type*} [CommSemiring K] [Group G] [DecidableEq G] [Ring D] [Algebra K D]

/-- Multiplying each entry `γ i` on the right by a support element `h i ∈ hdiv.supportSubgroup 𝒟`
produces a graded-isomorphic matrix grading via diagonal conjugation by homogeneous units. -/
noncomputable def matrixGradingEquivMulSupport {t : ℕ} {𝒟 : Additive G → Submodule K D}
    [GradedAlgebra 𝒟] (hdiv : IsGradedDivision 𝒟)
    (γ : Fin t → G) (h : Fin t → G) (hh : ∀ i, h i ∈ hdiv.supportSubgroup 𝒟) :
    matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 (fun i ↦ γ i * h i) := by
  have hu_ex : ∀ i : Fin t, ∃ u : Dˣ, (u : D) ∈ 𝒟 (Additive.ofMul (h i)) := fun i ↦ by
    have := (hdiv.mem_supportSubgroup_iff_mem_homogeneousUnitDegrees 𝒟).mp (hh i)
    exact TauCeti.mem_homogeneousUnitDegrees_iff.mp this
  choose u hu using hu_ex
  let U : (Matrix (Fin t) (Fin t) D)ˣ :=
    { val := Matrix.diagonal fun i ↦ (u i : D)
      inv := Matrix.diagonal fun i ↦ ((u i)⁻¹ : Dˣ)
      val_inv := by
        ext i j
        rw [Matrix.diagonal_mul_diagonal]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      inv_val := by
        ext i j
        rw [Matrix.diagonal_mul_diagonal]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij] }
  let eAlg : Matrix (Fin t) (Fin t) D ≃ₐ[K] Matrix (Fin t) (Fin t) D :=
    { toFun := fun M ↦ (U⁻¹ : (Matrix (Fin t) (Fin t) D)ˣ).val * M * U.val
      invFun := fun N ↦ U.val * N * (U⁻¹ : (Matrix (Fin t) (Fin t) D)ˣ).val
      left_inv := fun M ↦ by simp [mul_assoc]
      right_inv := fun N ↦ by simp [mul_assoc]
      map_mul' := fun M N ↦ by simp [mul_assoc]
      map_add' := fun M N ↦ by simp [mul_add, add_mul]
      map_smul' := fun c M ↦ by simp }
  refine { eAlg, eAlg.toAlgHom with map_mem := fun {g M} hM i j ↦ ?_ }
  have hentry : ((U⁻¹ : (Matrix (Fin t) (Fin t) D)ˣ).val * M * U.val) i j =
      ((u i)⁻¹ : Dˣ) * M i j * (u j : D) := by
    change ((Matrix.diagonal fun k ↦ (((u k)⁻¹ : Dˣ) : D)) * M *
      (Matrix.diagonal fun k ↦ (u k : D))) i j = _
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change ((U⁻¹ : (Matrix (Fin t) (Fin t) D)ˣ).val * M * U.val) i j ∈ _
  rw [hentry]
  have h1 := SetLike.mul_mem_graded ((u i).val_inv_mem_graded (hu i)) (hM i j)
  have h2 := SetLike.mul_mem_graded h1 (hu j)
  have hdeg : -Additive.ofMul (h i) + Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j) +
      Additive.ofMul (h j) =
      Additive.ofMul ((γ i * h i)⁻¹ * Additive.toMul g * (γ j * h j)) := by
    apply Additive.toMul.injective
    simp only [toMul_add, toMul_neg, toMul_ofMul]
    group
  rwa [hdeg] at h2

/-- Permuting the tuple `γ : Fin t → G` by `σ : Equiv.Perm (Fin t)` gives a graded equivalence
`matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 (γ ∘ σ)` via matrix reindexing. -/
noncomputable def matrixGradingEquivPerm {t : ℕ} (𝒟 : Additive G → Submodule K D)
    [GradedAlgebra 𝒟] (γ : Fin t → G) (σ : Equiv.Perm (Fin t)) :
    matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 (γ ∘ σ) :=
  { Matrix.reindexAlgEquiv K D σ.symm, (Matrix.reindexAlgEquiv K D σ.symm).toAlgHom with
    map_mem := fun {_ M} hM i j ↦ by
      simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply] using
        hM (σ i) (σ j) }

@[simp, grind =]
theorem matrixGradingEquivPerm_apply {t : ℕ} (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟]
    (γ : Fin t → G) (σ : Equiv.Perm (Fin t)) (M : Matrix (Fin t) (Fin t) D) (i j : Fin t) :
    matrixGradingEquivPerm 𝒟 γ σ M i j = M (σ i) (σ j) := rfl

/-- When `G` is abelian, multiplying every entry of `γ : Fin t → G` by a constant `c : G` leaves
`matrixGrading 𝒟 γ` literally equal. -/
theorem matrixGrading_mul_const {G' : Type*} [CommGroup G'] {t : ℕ}
    (𝒟' : Additive G' → Submodule K D) (γ : Fin t → G') (c : G') :
    matrixGrading 𝒟' (fun i ↦ γ i * c) = matrixGrading 𝒟' γ := by
  funext g
  ext M
  simp only [mem_matrixGrading_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have heq : (γ i * c)⁻¹ * Additive.toMul g * (γ j * c) = (γ i)⁻¹ * Additive.toMul g * γ j := by
    rw [mul_inv_rev]
    calc c⁻¹ * (γ i)⁻¹ * Additive.toMul g * (γ j * c)
        = (c⁻¹ * c) * ((γ i)⁻¹ * Additive.toMul g * γ j) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (γ i)⁻¹ * Additive.toMul g * γ j := by rw [inv_mul_cancel, one_mul]
  rw [heq]

/-- Transporting a graded `K`-algebra equivalence `e : 𝒟 ≃ₐᵍ[K] 𝒟'` to `matrixGrading`. -/
noncomputable def matrixGradingEquivCongr {D' : Type*} [Ring D'] [Algebra K D']
    {𝒟 : Additive G → Submodule K D} {𝒟' : Additive G → Submodule K D'}
    [GradedAlgebra 𝒟] [GradedAlgebra 𝒟'] {t : ℕ}
    (e : 𝒟 ≃ₐᵍ[K] 𝒟') (γ : Fin t → G) :
    matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟' γ :=
  { e.toAlgEquiv.mapMatrix (m := Fin t), (e.toAlgEquiv.mapMatrix (m := Fin t)).toAlgHom with
    map_mem := fun {_ M} hM i j ↦ by
      simpa using e.map_mem (hM i j) }

@[simp, grind =]
theorem matrixGradingEquivCongr_apply {D' : Type*} [Ring D'] [Algebra K D']
    {𝒟 : Additive G → Submodule K D} {𝒟' : Additive G → Submodule K D'}
    [GradedAlgebra 𝒟] [GradedAlgebra 𝒟'] {t : ℕ}
    (e : 𝒟 ≃ₐᵍ[K] 𝒟') (γ : Fin t → G) (M : Matrix (Fin t) (Fin t) D) (i j : Fin t) :
    matrixGradingEquivCongr e γ M i j = e (M i j) := rfl

/-- Transporting a graded `K`-algebra equivalence `e : 𝒟 ≃ₐᵍ[K] 𝒟'` to `matrixTensorGrading`. -/
noncomputable def matrixTensorGradingEquivCongr {D' : Type*} [Ring D'] [Algebra K D']
    {𝒟 : Additive G → Submodule K D} {𝒟' : Additive G → Submodule K D'}
    [GradedAlgebra 𝒟] [GradedAlgebra 𝒟'] {t : ℕ}
    (e : 𝒟 ≃ₐᵍ[K] 𝒟') (γ : Fin t → G) :
    matrixTensorGrading 𝒟 γ ≃ₐᵍ[K] matrixTensorGrading 𝒟' γ :=
  (matrixTensorGradingEquiv 𝒟 γ).trans
    ((matrixGradingEquivCongr e γ).trans (matrixTensorGradingEquiv 𝒟' γ).symm)

end MatrixGradingSymmetries

/-! ### 4. Block-grouped tuples and degree-zero Wedderburn block decomposition -/

section BlockTuple

variable {G : Type*}

/-- The block index `Fin (∑ i, κ i) → Fin s` sending each flat position back to its block
`l : Fin s` via `finSigmaFinEquiv.symm`. -/
def blockIndex {s : ℕ} (κ : Fin s → ℕ) (p : Fin (∑ i, κ i)) : Fin s :=
  (finSigmaFinEquiv.symm p).1

/-- Unfolding lemma for `GradedAlgebra.blockIndex`. -/
theorem blockIndex_def {s : ℕ} (κ : Fin s → ℕ) (p : Fin (∑ i, κ i)) :
    blockIndex κ p = (finSigmaFinEquiv.symm p).1 := rfl

@[simp, grind =]
theorem blockIndex_finSigmaFinEquiv {s : ℕ} (κ : Fin s → ℕ) (l : Fin s) (a : Fin (κ l)) :
    blockIndex κ (finSigmaFinEquiv ⟨l, a⟩) = l := by
  simp [blockIndex]

private theorem sigma_mk_finCast_eq {s : ℕ} {κ : Fin s → ℕ} {x : (i : Fin s) × Fin (κ i)}
    {l : Fin s} (h : x.1 = l) :
    (⟨l, Fin.cast (congrArg κ h) x.2⟩ : (i : Fin s) × Fin (κ i)) = x := by
  rcases x with ⟨l', a'⟩
  dsimp only at h
  subst h
  rfl

/-- The finite set of flat indices belonging to block `l : Fin s`. -/
def blockInterval {s : ℕ} (κ : Fin s → ℕ) (l : Fin s) : Finset (Fin (∑ i, κ i)) :=
  Finset.univ.image fun a : Fin (κ l) ↦ finSigmaFinEquiv (n := κ) ⟨l, a⟩

/-- Unfolding lemma for `GradedAlgebra.blockInterval`. -/
theorem blockInterval_def {s : ℕ} (κ : Fin s → ℕ) (l : Fin s) :
    blockInterval κ l =
      Finset.univ.image fun a : Fin (κ l) ↦ finSigmaFinEquiv (n := κ) ⟨l, a⟩ := rfl

@[simp, grind =]
theorem mem_blockInterval_iff {s : ℕ} (κ : Fin s → ℕ) (l : Fin s) (p : Fin (∑ i, κ i)) :
    p ∈ blockInterval κ l ↔ blockIndex κ p = l := by
  simp only [blockInterval, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro hp
    have hp' : (finSigmaFinEquiv.symm p).1 = l := hp
    refine ⟨Fin.cast (congrArg κ hp') (finSigmaFinEquiv.symm p).2, ?_⟩
    rw [sigma_mk_finCast_eq hp', Equiv.apply_symm_apply]

/-- The `l`-th block interval has cardinality `κ l`. -/
@[simp, grind =]
theorem card_blockInterval {s : ℕ} (κ : Fin s → ℕ) (l : Fin s) :
    (blockInterval κ l).card = κ l := by
  rw [blockInterval, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h := finSigmaFinEquiv.injective hab
    exact eq_of_heq (Sigma.mk.inj h).2

/-- The block-grouped tuple repeating `γ l` exactly `κ l` times for each `l : Fin s`. -/
def blockTuple {s : ℕ} (κ : Fin s → ℕ) (γ : Fin s → G) : Fin (∑ i, κ i) → G :=
  fun p ↦ γ (blockIndex κ p)

/-- Unfolding lemma for `GradedAlgebra.blockTuple`. -/
theorem blockTuple_def {s : ℕ} (κ : Fin s → ℕ) (γ : Fin s → G) (p : Fin (∑ i, κ i)) :
    blockTuple κ γ p = γ (blockIndex κ p) := rfl

@[simp, grind =]
theorem blockTuple_finSigmaFinEquiv {s : ℕ} (κ : Fin s → ℕ) (γ : Fin s → G)
    (l : Fin s) (a : Fin (κ l)) :
    blockTuple κ γ (finSigmaFinEquiv ⟨l, a⟩) = γ l := by
  simp [blockTuple]

end BlockTuple

section MatrixBlockGrading

variable {K G D : Type*} [CommSemiring K] [Group G] [Ring D] [Algebra K D]

/-- The block-grouped induced matrix grading `matrixGrading 𝒟 (blockTuple κ γ)`. -/
abbrev matrixBlockGrading {s : ℕ} (𝒟 : Additive G → Submodule K D)
    (κ : Fin s → ℕ) (γ : Fin s → G) :
    Additive G → Submodule K (Matrix (Fin (∑ i, κ i)) (Fin (∑ i, κ i)) D) :=
  matrixGrading 𝒟 (blockTuple κ γ)

/-- The block-grouped induced matrix-tensor grading `matrixTensorGrading 𝒟 (blockTuple κ γ)`. -/
abbrev matrixBlockTensorGrading {s : ℕ} (𝒟 : Additive G → Submodule K D)
    (κ : Fin s → ℕ) (γ : Fin s → G) :
    Additive G → Submodule K (Matrix (Fin (∑ i, κ i)) (Fin (∑ i, κ i)) K ⊗[K] D) :=
  matrixTensorGrading 𝒟 (blockTuple κ γ)

/-- Graded equivalence `matrixBlockTensorGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockGrading 𝒟 κ γ`. -/
noncomputable def matrixBlockTensorGradingEquiv [DecidableEq G] {s : ℕ}
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (κ : Fin s → ℕ) (γ : Fin s → G) :
    matrixBlockTensorGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockGrading 𝒟 κ γ :=
  matrixTensorGradingEquiv 𝒟 (blockTuple κ γ)

/-- **Degree-zero block decomposition**: when the block degrees `γ : Fin s → G` lie in pairwise
distinct cosets of `hdiv.supportSubgroup 𝒟` (i.e. `(γ i)⁻¹ * γ j ∉ supportSubgroup 𝒟` for `i ≠ j`),
the degree-`0` subalgebra `(matrixBlockGrading 𝒟 κ γ) 0` is canonically `K`-algebra isomorphic to
the direct product `∏ l : Fin s, Matrix (Fin (κ l)) (Fin (κ l)) (𝒟 0)` of diagonal matrix blocks
over the degree-`0` subalgebra `𝒟 0`. -/
def matrixGradingZeroBlockEquiv [DecidableEq G] {s : ℕ}
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (hdiv : IsGradedDivision 𝒟)
    (κ : Fin s → ℕ) (γ : Fin s → G)
    (hdist : ∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟) :
    ↥(matrixBlockGrading 𝒟 κ γ 0) ≃ₐ[K]
      ∀ l : Fin s, Matrix (Fin (κ l)) (Fin (κ l)) ↥(𝒟 0) where
  toFun M l a b :=
    ⟨M.val (finSigmaFinEquiv ⟨l, a⟩) (finSigmaFinEquiv ⟨l, b⟩), by
      have hm := M.property (finSigmaFinEquiv ⟨l, a⟩) (finSigmaFinEquiv ⟨l, b⟩)
      simpa [blockTuple_finSigmaFinEquiv] using hm⟩
  invFun B :=
    ⟨Matrix.of fun p q ↦
        let p' := finSigmaFinEquiv.symm p
        let q' := finSigmaFinEquiv.symm q
        if h : p'.1 = q'.1 then (B p'.1 p'.2 (Fin.cast (congrArg κ h.symm) q'.2) : D) else 0,
      fun p q ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · have hdeg : (blockTuple κ γ p)⁻¹ * Additive.toMul (0 : Additive G) * blockTuple κ γ q =
              1 := by
            simp only [blockTuple_def, blockIndex_def, h, toMul_zero, mul_one, inv_mul_cancel]
          rw [hdeg]
          exact (B (finSigmaFinEquiv.symm p).1 _ _).property
        · exact (𝒟 _).zero_mem⟩
  left_inv M := Subtype.ext <| by
    ext p q
    change (if h : (finSigmaFinEquiv.symm p).1 = (finSigmaFinEquiv.symm q).1 then _ else 0) =
      M.val p q
    split_ifs with h
    · have hp : finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p).1, (finSigmaFinEquiv.symm p).2⟩ =
          p := Equiv.apply_symm_apply _ p
      have hq : finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p).1,
          Fin.cast (congrArg κ h.symm) (finSigmaFinEquiv.symm q).2⟩ = q := by
        rw [sigma_mk_finCast_eq h.symm, Equiv.apply_symm_apply]
      change M.val (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p).1, (finSigmaFinEquiv.symm p).2⟩)
        (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p).1,
          Fin.cast (congrArg κ h.symm) (finSigmaFinEquiv.symm q).2⟩) = M.val p q
      rw [hp, hq]
    · have hmem := M.property p q
      have hnot : (γ (blockIndex κ p))⁻¹ * γ (blockIndex κ q) ∉ hdiv.supportSubgroup 𝒟 :=
        hdist _ _ h
      rw [IsGradedDivision.mem_supportSubgroup_iff, not_not] at hnot
      have hdeg : (blockTuple κ γ p)⁻¹ * Additive.toMul (0 : Additive G) * blockTuple κ γ q =
          (γ (blockIndex κ p))⁻¹ * γ (blockIndex κ q) := by
        simp [blockTuple_def]
      rw [hdeg, hnot, Submodule.mem_bot] at hmem
      exact hmem.symm
  right_inv B := by
    funext l
    ext a b
    have hsimp : ∀ (x y : (i : Fin s) × Fin (κ i)) (h : x.1 = y.1)
        (hx : x = ⟨l, a⟩) (hy : y = ⟨l, b⟩),
        (B x.1 x.2 (Fin.cast (congrArg κ h.symm) y.2) : D) = (B l a b : D) := by
      rintro ⟨lx, ax⟩ ⟨ly, ay⟩ h hx hy
      cases hx; cases hy; rfl
    change (if h : (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, a⟩)).1 =
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, b⟩)).1 then
          (B (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, a⟩)).1
            (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, a⟩)).2
            (Fin.cast (congrArg κ h.symm)
              (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, b⟩)).2) : D)
        else 0) = (B l a b : D)
    have hcond : (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := κ) ⟨l, a⟩)).1 =
        (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := κ) ⟨l, b⟩)).1 := by simp
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact hsimp _ _ hcond (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  map_add' _ _ := by funext l; ext a b; rfl
  map_mul' M N := by
    funext l
    ext a b
    let fM : ∀ l' : Fin s, Matrix (Fin (κ l')) (Fin (κ l')) ↥(𝒟 0) := fun l' x y ↦
      ⟨M.val (finSigmaFinEquiv ⟨l', x⟩) (finSigmaFinEquiv ⟨l', y⟩), by
        have hm := M.property (finSigmaFinEquiv ⟨l', x⟩) (finSigmaFinEquiv ⟨l', y⟩)
        simpa [blockTuple_finSigmaFinEquiv] using hm⟩
    let fN : ∀ l' : Fin s, Matrix (Fin (κ l')) (Fin (κ l')) ↥(𝒟 0) := fun l' x y ↦
      ⟨N.val (finSigmaFinEquiv ⟨l', x⟩) (finSigmaFinEquiv ⟨l', y⟩), by
        have hm := N.property (finSigmaFinEquiv ⟨l', x⟩) (finSigmaFinEquiv ⟨l', y⟩)
        simpa [blockTuple_finSigmaFinEquiv] using hm⟩
    change (M.val * N.val) (finSigmaFinEquiv ⟨l, a⟩) (finSigmaFinEquiv ⟨l, b⟩) =
      (((fM * fN) l) a b : D)
    have hR : (((fM * fN) l) a b : D) =
        ∑ c : Fin (κ l), M.val (finSigmaFinEquiv ⟨l, a⟩) (finSigmaFinEquiv ⟨l, c⟩) *
          N.val (finSigmaFinEquiv ⟨l, c⟩) (finSigmaFinEquiv ⟨l, b⟩) := by
      rw [Pi.mul_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hR, Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    rw [Finset.sum_eq_single l]
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hmem := M.property (finSigmaFinEquiv ⟨l, a⟩) (finSigmaFinEquiv ⟨l', c⟩)
      have hnot := hdist l l' (Ne.symm hl')
      rw [IsGradedDivision.mem_supportSubgroup_iff, not_not] at hnot
      have hdeg : Additive.ofMul ((blockTuple κ γ (finSigmaFinEquiv ⟨l, a⟩))⁻¹ *
          Additive.toMul (0 : Additive G) * blockTuple κ γ (finSigmaFinEquiv ⟨l', c⟩)) =
          Additive.ofMul ((γ l)⁻¹ * γ l') := by
        simp [blockTuple_finSigmaFinEquiv]
      rw [hdeg, hnot, Submodule.mem_bot] at hmem
      rw [hmem, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  map_smul' _ _ := by funext l; ext a b; rfl

@[simp, grind =]
theorem matrixGradingZeroBlockEquiv_apply [DecidableEq G] {s : ℕ}
    (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟] (hdiv : IsGradedDivision 𝒟)
    (κ : Fin s → ℕ) (γ : Fin s → G)
    (hdist : ∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟)
    (M : ↥(matrixBlockGrading 𝒟 κ γ 0)) (l : Fin s) (a b : Fin (κ l)) :
    (matrixGradingZeroBlockEquiv 𝒟 hdiv κ γ hdist M l a b : D) =
      M.val (finSigmaFinEquiv ⟨l, a⟩) (finSigmaFinEquiv ⟨l, b⟩) := rfl

end MatrixBlockGrading

end GradedAlgebra
