module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coordinate Permutation Orbits, Blockwise Rearrangement, and Unary Threshold Extended Formulations

Reusable optimization infrastructure under standard Lean axioms for permutation symmetry groups of
mixed-binary linear programs: the left coordinate-permutation action `vecPerm`, Young subgroups
preserving a variable coloring `cls : ι → κ` and their product decomposition across color fibers,
blockwise non-increasing rearrangements `blockSortedDesc`, Hardy–Littlewood–Pólya rearrangement
maximization of linear forms over Young subgroups, unary threshold linking constraints
`IsUnaryThresholdLinked`, and the exact binary extended formulation collapsing exponentially large
Young-orbit cut families into a single aggregated linear inequality.

## Main declarations

- **Coordinate permutation action**: `Optimization.vecPerm`, `Optimization.vecPerm_mul`,
  `Optimization.vecPerm_comp_eq`, `Optimization.vecPerm_injective`,
  `Optimization.vecPerm_bijective`, `Optimization.vecPermEquiv`,
  `Optimization.vecPerm_inv_eq_self_iff`, `Optimization.isBinaryVec_vecPerm_iff`,
  `Optimization.isBinaryVec_single_one`, `Optimization.vecPerm_single`,
  `Optimization.isUnitIntervalVec_vecPerm_iff`, `Optimization.sum_vecPerm`,
  `Optimization.dotProduct_vecPerm`, `Optimization.dotProduct_vecPerm_right`,
  `Optimization.dotProduct_vecPerm_left`, `Optimization.forall_dotProduct_vecPerm_eq_iff`,
  `Optimization.forall_isBinaryVec_dotProduct_vecPerm_eq_iff`,
  `Optimization.dotProduct_eq_forall_iff`.
- **Young subgroups and color fibers**: `Optimization.youngSubgroup`, `Optimization.classFinset`,
  `Optimization.disjoint_classFinset`, `Optimization.sum_classFinset`,
  `Optimization.youngSubgroupMulEquiv`.
- **Blockwise non-increasing rearrangement**: `Optimization.blockSortedDescEquiv`,
  `Optimization.blockSortedDesc`, `Optimization.eq_of_antitone_of_exists_perm`,
  `Optimization.exists_equiv_blockSortedDesc`, `Optimization.antitone_blockSortedDesc`,
  `Optimization.sum_blockSortedDesc`, `Optimization.blockSortedDesc_vecPerm_of_stabilizes`,
  `Optimization.blockSortedDesc_vecPerm_inv_of_stabilizes`.
- **Rearrangement maximization over Young subgroups**:
  `Optimization.dotProduct_vecPerm_le_sum_blockSortedDesc`,
  `Optimization.exists_mem_youngSubgroup_dotProduct_eq`,
  `Optimization.forall_mem_youngSubgroup_cut_le_iff`,
  `Optimization.exists_mem_youngSubgroup_cut_violated_iff`.
- **Unary threshold linking and binary extended formulation**:
  `Optimization.IsUnaryThresholdLinked`, `Optimization.unaryThresholdVec`,
  `Optimization.isBinaryVec_unaryThresholdVec`, `Optimization.antitone_unaryThresholdVec`,
  `Optimization.isUnaryThresholdLinked_unaryThresholdVec`,
  `Optimization.isUnaryThresholdLinked_iff_eq_unaryThresholdVec`,
  `Optimization.sum_unaryThresholdVec_eq_sum`, `Optimization.blockSortedDesc_eq_unaryThresholdVec`,
  `Optimization.youngSubgroup_cut_iff_extended`.
- **Sharpness and separation witnesses**:
  `Optimization.exists_fractional_unaryThresholdLinked_ne_blockSortedDesc`,
  `Optimization.exists_fin4_twoBlock_extended_cut_separation`.

## References

* Christopher Hojny, Cédric Roy, *A Framework for Handling and Exploiting Symmetry in Benders
  Decomposition*, arXiv:2511.22251 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Left coordinate-permutation action on vectors -/

section VecPerm

section Basic
variable {ι R : Type*}

/-- Left action of a coordinate permutation `π : Equiv.Perm ι` on vectors `x : ι → R`, moving the
entry at index `i` to index `π i`, i.e., `(vecPerm π x)_j = x_{π⁻¹(j)}`. -/
@[expose] def vecPerm (π : Equiv.Perm ι) (x : ι → R) : ι → R := fun j ↦ x (π.symm j)

lemma vecPerm_def (π : Equiv.Perm ι) (x : ι → R) : vecPerm π x = fun j ↦ x (π.symm j) := rfl

@[simp, grind =] lemma vecPerm_apply (π : Equiv.Perm ι) (x : ι → R) (j : ι) :
    vecPerm π x j = x (π.symm j) := rfl

@[simp] theorem vecPerm_one (x : ι → R) : vecPerm (1 : Equiv.Perm ι) x = x := rfl

/-- `vecPerm` is a left group action of `Equiv.Perm ι` on `ι → R`. -/
theorem vecPerm_mul (π τ : Equiv.Perm ι) (x : ι → R) :
    vecPerm (π * τ) x = vecPerm π (vecPerm τ x) := by
  ext j; simp [Equiv.Perm.mul_def]

@[simp] theorem vecPerm_inv_self (π : Equiv.Perm ι) (x : ι → R) :
    vecPerm π⁻¹ (vecPerm π x) = x := by
  rw [← vecPerm_mul, inv_mul_cancel, vecPerm_one]

@[simp] theorem vecPerm_self_inv (π : Equiv.Perm ι) (x : ι → R) :
    vecPerm π (vecPerm π⁻¹ x) = x := by
  rw [← vecPerm_mul, mul_inv_cancel, vecPerm_one]

/-- Coordinate permutation by `π` is injective on `ι → R`. -/
theorem vecPerm_injective (π : Equiv.Perm ι) :
    Function.Injective (vecPerm π : (ι → R) → (ι → R)) :=
  Function.LeftInverse.injective (vecPerm_inv_self π)

/-- Coordinate permutation by `π` is bijective on `ι → R`. -/
theorem vecPerm_bijective (π : Equiv.Perm ι) :
    Function.Bijective (vecPerm π : (ι → R) → (ι → R)) :=
  ⟨vecPerm_injective π, fun y ↦ ⟨vecPerm π⁻¹ y, vecPerm_self_inv π y⟩⟩

/-- Bundled self-equivalence `(ι → R) ≃ (ι → R)` induced by coordinate permutation `π`. -/
@[expose] def vecPermEquiv (π : Equiv.Perm ι) : (ι → R) ≃ (ι → R) where
  toFun := vecPerm π
  invFun := vecPerm π⁻¹
  left_inv := vecPerm_inv_self π
  right_inv := vecPerm_self_inv π

lemma vecPermEquiv_def (π : Equiv.Perm ι) :
    vecPermEquiv (R := R) π =
      ⟨vecPerm π, vecPerm π⁻¹, vecPerm_inv_self π, vecPerm_self_inv π⟩ := rfl

@[simp, grind =] lemma vecPermEquiv_apply (π : Equiv.Perm ι) (x : ι → R) :
    vecPermEquiv π x = vecPerm π x := rfl

@[simp, grind =] lemma vecPermEquiv_symm_apply (π : Equiv.Perm ι) (x : ι → R) :
    (vecPermEquiv π).symm x = vecPerm π⁻¹ x := rfl

/-- The identity permutation induces the identity equivalence on `ι → R`. -/
@[simp] lemma vecPermEquiv_one : vecPermEquiv (1 : Equiv.Perm ι) = Equiv.refl (ι → R) := by
  ext x i; rfl

/-- Multiplication of permutations corresponds to composition of `vecPermEquiv`. -/
lemma vecPermEquiv_mul (π τ : Equiv.Perm ι) :
    vecPermEquiv (R := R) (π * τ) = (vecPermEquiv τ).trans (vecPermEquiv π) := by
  ext x i; rfl

/-- Expressing `vecPerm π x` as precomposition with `π.symm`. -/
theorem vecPerm_comp_eq (π : Equiv.Perm ι) (x : ι → R) : vecPerm π x = x ∘ π.symm := rfl

/-- Fixed-point symmetry between `π⁻¹` and `π` under `vecPerm`. -/
theorem vecPerm_inv_eq_self_iff {c : ι → R} {π : Equiv.Perm ι} :
    vecPerm π⁻¹ c = c ↔ vecPerm π c = c :=
  ⟨fun h ↦ by simpa using (congrArg (vecPerm π) h).symm,
   fun h ↦ by simpa using (congrArg (vecPerm π⁻¹) h).symm⟩

/-- `vecPerm π` maps the single-coordinate vector `Pi.single i a` to `Pi.single (π i) a`. -/
@[simp, grind =] theorem vecPerm_single [DecidableEq ι] [Zero R] (π : Equiv.Perm ι) (i : ι)
    (a : R) :
    vecPerm π (Pi.single i a) = Pi.single (π i) a := by
  ext j
  simp only [vecPerm_apply, Pi.single_apply, Equiv.symm_apply_eq]

end Basic

section BinaryAndUnitInterval
variable {ι : Type*}

/-- Coordinate permutation preserves and reflects binarity in `{0, 1}^ι`. -/
theorem isBinaryVec_vecPerm_iff {x : ι → ℝ} (π : Equiv.Perm ι) :
    IsBinaryVec (vecPerm π x) ↔ IsBinaryVec x :=
  isBinaryVec_comp_equiv_iff π.symm

/-- Every standard unit vector `Pi.single i 1` over `ℝ` is binary. -/
theorem isBinaryVec_single_one [DecidableEq ι] (i : ι) :
    IsBinaryVec (Pi.single i (1 : ℝ)) := by
  rw [isBinaryVec_iff]
  intro j
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same]
    exact isBinary_one
  · rw [Pi.single_eq_of_ne h]
    exact isBinary_zero

/-- Coordinate permutation preserves and reflects membership in the unit hypercube `[0, 1]^ι`. -/
theorem isUnitIntervalVec_vecPerm_iff {x : ι → ℝ} (π : Equiv.Perm ι) :
    IsUnitIntervalVec (vecPerm π x) ↔ IsUnitIntervalVec x :=
  ⟨fun h j ↦ by simpa using h (π j), fun h j ↦ h (π.symm j)⟩

end BinaryAndUnitInterval

section FiniteAlgebra
variable {ι : Type*} [Fintype ι]

/-- Summing coordinates of `vecPerm π x` over a finite index type equals the sum of `x`. -/
theorem sum_vecPerm {R : Type*} [AddCommMonoid R] (π : Equiv.Perm ι) (x : ι → R) :
    ∑ j : ι, vecPerm π x j = ∑ j : ι, x j :=
  π.symm.sum_comp x

/-- Simultaneous coordinate permutation by `π` preserves the standard dot product. -/
theorem dotProduct_vecPerm {R : Type*} [Semiring R] (π : Equiv.Perm ι) (x y : ι → R) :
    vecPerm π x ⬝ᵥ vecPerm π y = x ⬝ᵥ y := by
  simp only [dotProduct, vecPerm_apply]; exact π.symm.sum_comp (fun j ↦ x j * y j)

/-- Adjoint identity for `vecPerm` with respect to the standard dot product:
`α ⬝ᵥ vecPerm π z = vecPerm π⁻¹ α ⬝ᵥ z`. -/
theorem dotProduct_vecPerm_right {R : Type*} [Semiring R] (π : Equiv.Perm ι) (α z : ι → R) :
    α ⬝ᵥ vecPerm π z = vecPerm π⁻¹ α ⬝ᵥ z := by
  simp only [dotProduct, vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [← Equiv.sum_comp π (fun j ↦ α j * z (π.symm j))]; simp

/-- Left adjoint identity for `vecPerm` with respect to the standard dot product:
`vecPerm π α ⬝ᵥ z = α ⬝ᵥ vecPerm π⁻¹ z`. -/
theorem dotProduct_vecPerm_left {R : Type*} [Semiring R] (π : Equiv.Perm ι) (α z : ι → R) :
    vecPerm π α ⬝ᵥ z = α ⬝ᵥ vecPerm π⁻¹ z := by
  rw [dotProduct_vecPerm_right, inv_inv]

/-- Universal `dotProduct` invariance under `vecPerm π` over a semiring holds if and only if
`vecPerm π c = c`. -/
theorem forall_dotProduct_vecPerm_eq_iff {R : Type*} [Semiring R]
    {π : Equiv.Perm ι} {c : ι → R} :
    (∀ x : ι → R, c ⬝ᵥ x = c ⬝ᵥ vecPerm π x) ↔ vecPerm π c = c := by
  refine ⟨fun h ↦ ?_, fun hc x ↦ ?_⟩
  · classical
    ext i
    have hi := h (Pi.single (π.symm i) 1)
    rw [vecPerm_single, Equiv.apply_symm_apply, dotProduct_single_one, dotProduct_single_one] at hi
    simpa using hi
  · rw [dotProduct_vecPerm_right, vecPerm_inv_eq_self_iff.mpr hc]

/-- Universal `dotProduct` invariance over all binary vectors `x ∈ {0, 1}^ι` holds if and only if
`vecPerm π c = c`. -/
theorem forall_isBinaryVec_dotProduct_vecPerm_eq_iff {π : Equiv.Perm ι} {c : ι → ℝ} :
    (∀ x : ι → ℝ, IsBinaryVec x → c ⬝ᵥ x = c ⬝ᵥ vecPerm π x) ↔ vecPerm π c = c := by
  refine ⟨fun h ↦ ?_, fun hc x _ ↦ forall_dotProduct_vecPerm_eq_iff.mpr hc x⟩
  classical
  ext i
  have hi := h (Pi.single (π.symm i) 1) (isBinaryVec_single_one (π.symm i))
  rw [vecPerm_single, Equiv.apply_symm_apply, dotProduct_single_one, dotProduct_single_one] at hi
  simpa using hi

/-- A linear objective `x ↦ c ⬝ᵥ x` on `ι → ℝ` is `π`-invariant for all `x` if and only if
`vecPerm π⁻¹ c = c`. -/
theorem dotProduct_eq_forall_iff {c : ι → ℝ} {π : Equiv.Perm ι} :
    (∀ x : ι → ℝ, c ⬝ᵥ x = c ⬝ᵥ vecPerm π x) ↔ vecPerm π⁻¹ c = c :=
  forall_dotProduct_vecPerm_eq_iff.trans vecPerm_inv_eq_self_iff.symm

end FiniteAlgebra
end VecPerm

/-! ### Young subgroups and color-class decompositions -/

section YoungSubgroup
variable {ι κ : Type*}

/-- The Young subgroup of `Equiv.Perm ι` consisting of all permutations preserving the class
coloring `cls : ι → κ`. -/
def youngSubgroup (cls : ι → κ) : Subgroup (Equiv.Perm ι) where
  carrier := {π : Equiv.Perm ι | IsClassPreservingPerm cls π}
  one_mem' := isClassPreservingPerm_one cls
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := h.symm

lemma youngSubgroup_def (cls : ι → κ) :
    (youngSubgroup cls : Set (Equiv.Perm ι)) =
      {π : Equiv.Perm ι | IsClassPreservingPerm cls π} := by
  rfl

@[simp, grind =] lemma mem_youngSubgroup_iff {cls : ι → κ} {π : Equiv.Perm ι} :
    π ∈ youngSubgroup cls ↔ IsClassPreservingPerm cls π := by exact Iff.rfl

/-- Canonical group isomorphism between the Young subgroup `youngSubgroup cls` and the direct
product `(c : κ) → Equiv.Perm {j : ι // cls j = c}` of symmetric groups on the color fibers. -/
def youngSubgroupMulEquiv (cls : ι → κ) :
    youngSubgroup cls ≃* ((c : κ) → Equiv.Perm {j : ι // cls j = c}) where
  toFun π c :=
    { toFun := fun x ↦ ⟨π.val x.val, (π.property x.val).trans x.property⟩
      invFun := fun x ↦ ⟨π.val.symm x.val, (π.property.symm x.val).trans x.property⟩
      left_inv := fun x ↦ Subtype.ext (π.val.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (π.val.apply_symm_apply x.val) }
  invFun f :=
    ⟨{ toFun := fun j ↦ (f (cls j) ⟨j, rfl⟩).val
       invFun := fun j ↦ ((f (cls j)).symm ⟨j, rfl⟩).val
       left_inv := fun j ↦ by
         have aux : ∀ (c : κ) (hc : cls j = c),
             ((f (cls (f c ⟨j, hc⟩).val)).symm ⟨(f c ⟨j, hc⟩).val, rfl⟩).val = j := fun c hc ↦ by
           rcases hw : f c ⟨j, hc⟩ with ⟨y, hy⟩; subst hy
           exact congrArg Subtype.val (congrArg (f (cls y)).symm hw.symm |>.trans
             ((f (cls y)).symm_apply_apply ⟨j, hc⟩))
         exact aux (cls j) rfl
       right_inv := fun j ↦ by
         have aux : ∀ (c : κ) (hc : cls j = c),
             (f (cls ((f c).symm ⟨j, hc⟩).val) ⟨((f c).symm ⟨j, hc⟩).val, rfl⟩).val = j :=
               fun c hc ↦ by
           rcases hw : (f c).symm ⟨j, hc⟩ with ⟨y, hy⟩; subst hy
           exact congrArg Subtype.val (congrArg (f (cls y)) hw.symm |>.trans
             ((f (cls y)).apply_symm_apply ⟨j, hc⟩))
         exact aux (cls j) rfl },
     fun j ↦ (f (cls j) ⟨j, rfl⟩).property⟩
  left_inv π := by ext j; rfl
  right_inv f := by ext c ⟨j, hj⟩; cases hj; rfl
  map_mul' π₁ π₂ := by ext c ⟨j, hj⟩; rfl

@[simp] lemma youngSubgroupMulEquiv_apply_coe (cls : ι → κ) (π : youngSubgroup cls) (c : κ)
    (x : {j : ι // cls j = c}) :
    ((youngSubgroupMulEquiv cls π c x : {j : ι // cls j = c}) : ι) = π.val x.val := by rfl

@[simp] lemma youngSubgroupMulEquiv_symm_apply_coe (cls : ι → κ)
    (f : (c : κ) → Equiv.Perm {j : ι // cls j = c}) (j : ι) :
    ((youngSubgroupMulEquiv cls).symm f : Equiv.Perm ι) j = (f (cls j) ⟨j, rfl⟩).val := by rfl

section ClassFinset
variable [Fintype ι]

/-- The finite fiber `{j : ι | cls j = c}` of coordinates assigned color `c : κ`. -/
noncomputable def classFinset (cls : ι → κ) (c : κ) : Finset ι :=
  @Finset.filter ι (fun j ↦ cls j = c) (Classical.decPred _) Finset.univ

lemma classFinset_def (cls : ι → κ) (c : κ) :
    classFinset cls c = @Finset.filter ι (fun j ↦ cls j = c) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =] lemma mem_classFinset_iff {cls : ι → κ} {c : κ} {j : ι} :
    j ∈ classFinset cls c ↔ cls j = c := by simp [classFinset_def]

/-- Distinct color classes have disjoint coordinate fibers. -/
theorem disjoint_classFinset (cls : ι → κ) {c₁ c₂ : κ} (hc : c₁ ≠ c₂) :
    Disjoint (classFinset cls c₁) (classFinset cls c₂) := by
  rw [Finset.disjoint_left]
  exact fun _ hj₁ hj₂ ↦ hc ((mem_classFinset_iff.mp hj₁).symm.trans (mem_classFinset_iff.mp hj₂))

/-- The family of fibers `classFinset cls` is pairwise disjoint on `Set.univ`. -/
theorem pairwiseDisjoint_classFinset (cls : ι → κ) :
    (Set.univ : Set κ).PairwiseDisjoint (classFinset cls) :=
  fun _ _ _ _ hc ↦ disjoint_classFinset cls hc

/-- Every permutation in `youngSubgroup cls` stabilizes each fiber `classFinset cls c`. -/
theorem mem_classFinset_perm_iff_of_mem_youngSubgroup {cls : ι → κ} {π : Equiv.Perm ι}
    (hπ : π ∈ youngSubgroup cls) (c : κ) (j : ι) :
    π j ∈ classFinset cls c ↔ j ∈ classFinset cls c := by
  rw [mem_classFinset_iff, mem_classFinset_iff, isClassPreservingPerm_iff.mp
    (mem_youngSubgroup_iff.mp hπ) j]

/-- Fiberwise summation across color classes `c : κ` recovers the full sum over `ι`. -/
theorem sum_classFinset [Fintype κ] {M : Type*} [AddCommMonoid M] (cls : ι → κ) (f : ι → M) :
    ∑ c : κ, ∑ j ∈ classFinset cls c, f j = ∑ j : ι, f j := by
  classical
  have hFilter : ∀ c : κ, classFinset cls c = Finset.univ.filter (fun j ↦ cls j = c) := by
    intro c; ext j; simp
  simp_rw [hFilter]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

end ClassFinset
end YoungSubgroup

/-! ### Non-increasing blockwise rearrangement and Young-subgroup maximization -/

section BlockRearrangement

/-- Two antitone tuples on `Fin n` that differ by a coordinate permutation are equal. -/
theorem eq_of_antitone_of_exists_perm {n : ℕ} {f₁ f₂ : Fin n → ℝ}
    (hf₁ : Antitone f₁) (hf₂ : Antitone f₂) (hPerm : ∃ σ : Equiv.Perm (Fin n), f₁ = f₂ ∘ σ) :
    f₁ = f₂ := by
  rcases hPerm with ⟨σ, rfl⟩
  exact Tuple.unique_antitone (τ := Equiv.refl (Fin n)) hf₁ hf₂

section SingleBlock
variable {ι : Type*}

/-- Bijection `Fin G.card ≃ G` enumerating the elements of `G` in non-increasing order of `α`. -/
noncomputable def blockSortedDescEquiv (G : Finset ι) (α : ι → ℝ) : Fin G.card ≃ G :=
  let e₀ : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  (Tuple.sortDesc (fun r : Fin G.card ↦ α (e₀ r))).trans e₀

/-- Non-increasing rearrangement `Fin G.card → ℝ` of the values `{α j | j ∈ G}`. -/
noncomputable def blockSortedDesc (G : Finset ι) (α : ι → ℝ) : Fin G.card → ℝ :=
  fun k ↦ α (blockSortedDescEquiv G α k)

lemma blockSortedDesc_def (G : Finset ι) (α : ι → ℝ) :
    blockSortedDesc G α = fun k ↦ α (blockSortedDescEquiv G α k) := by rfl

lemma blockSortedDesc_apply (G : Finset ι) (α : ι → ℝ) (k : Fin G.card) :
    blockSortedDesc G α k = α (blockSortedDescEquiv G α k) := by rfl

/-- There exists a bijection `e : Fin G.card ≃ G` realizing `blockSortedDesc G α`. -/
theorem exists_equiv_blockSortedDesc (G : Finset ι) (α : ι → ℝ) :
    ∃ e : Fin G.card ≃ G, ∀ k : Fin G.card, blockSortedDesc G α k = α (e k) :=
  ⟨blockSortedDescEquiv G α, fun _ ↦ rfl⟩

/-- The block rearrangement `blockSortedDesc G α` is non-increasing (`Antitone`). -/
theorem antitone_blockSortedDesc (G : Finset ι) (α : ι → ℝ) :
    Antitone (blockSortedDesc G α) :=
  fun _ _ h ↦ Tuple.antitone_sortDesc
    (fun r ↦ α ((Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm r)) h

/-- Summing `blockSortedDesc G α` over `Fin G.card` equals the sum of `α` over `G`. -/
theorem sum_blockSortedDesc (G : Finset ι) (α : ι → ℝ) :
    ∑ k : Fin G.card, blockSortedDesc G α k = ∑ j ∈ G, α j := by
  rw [blockSortedDesc_def, (blockSortedDescEquiv G α).sum_comp (fun x : G ↦ α x),
    Finset.sum_coe_sort G α]

private def permRestrictFinset {G : Finset ι} {π : Equiv.Perm ι} (hπ : ∀ j, π j ∈ G ↔ j ∈ G) :
    Equiv.Perm G where
  toFun x := ⟨π x.val, (hπ x.val).mpr x.property⟩
  invFun x := ⟨π.symm x.val, (hπ (π.symm x.val)).mp (by simp)⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.val)
  right_inv x := Subtype.ext (π.apply_symm_apply x.val)

/-- If `π` stabilizes `G`, then `vecPerm π α` has the same non-increasing rearrangement on `G`
as `α`. -/
theorem blockSortedDesc_vecPerm_of_stabilizes {G : Finset ι} {π : Equiv.Perm ι}
    (hπ : ∀ j, π j ∈ G ↔ j ∈ G) (α : ι → ℝ) :
    blockSortedDesc G (vecPerm π α) = blockSortedDesc G α := by
  apply eq_of_antitone_of_exists_perm (antitone_blockSortedDesc G _) (antitone_blockSortedDesc G α)
  let πG := (permRestrictFinset hπ).symm
  refine ⟨((blockSortedDescEquiv G (vecPerm π α)).trans πG).trans
    (blockSortedDescEquiv G α).symm, ?_⟩
  ext k; simp [blockSortedDesc_def, πG, permRestrictFinset]

/-- If `π` stabilizes `G`, then `vecPerm π⁻¹ α` has the same non-increasing rearrangement on `G`
as `α`. -/
theorem blockSortedDesc_vecPerm_inv_of_stabilizes {G : Finset ι} {π : Equiv.Perm ι}
    (hπ : ∀ j, π j ∈ G ↔ j ∈ G) (α : ι → ℝ) :
    blockSortedDesc G (vecPerm π⁻¹ α) = blockSortedDesc G α :=
  blockSortedDesc_vecPerm_of_stabilizes (fun j ↦ by simpa using (hπ (π⁻¹ j)).symm) α

end SingleBlock

section YoungRearrangementMax
variable {ι κ : Type*} [Fintype ι]

/-- Within each color fiber `classFinset cls c`, any `π ∈ youngSubgroup cls` leaves
`blockSortedDesc` invariant under `vecPerm π`. -/
theorem blockSortedDesc_classFinset_vecPerm {cls : ι → κ} {π : Equiv.Perm ι}
    (hπ : π ∈ youngSubgroup cls) (α : ι → ℝ) (c : κ) :
    blockSortedDesc (classFinset cls c) (vecPerm π α) = blockSortedDesc (classFinset cls c) α :=
  blockSortedDesc_vecPerm_of_stabilizes (mem_classFinset_perm_iff_of_mem_youngSubgroup hπ c) α

/-- Within each color fiber `classFinset cls c`, any `π ∈ youngSubgroup cls` leaves
`blockSortedDesc` invariant under `vecPerm π⁻¹`. -/
theorem blockSortedDesc_classFinset_vecPerm_inv {cls : ι → κ} {π : Equiv.Perm ι}
    (hπ : π ∈ youngSubgroup cls) (α : ι → ℝ) (c : κ) :
    blockSortedDesc (classFinset cls c) (vecPerm π⁻¹ α) = blockSortedDesc (classFinset cls c) α :=
  blockSortedDesc_vecPerm_inv_of_stabilizes (mem_classFinset_perm_iff_of_mem_youngSubgroup hπ c) α

section FiniteColors
variable [Fintype κ]

/-- Blockwise Hardy–Littlewood–Pólya rearrangement upper bound: for every `π ∈ youngSubgroup cls`,
`vecPerm π⁻¹ α ⬝ᵥ z` is bounded above by the sum of sorted within-block inner products. -/
theorem dotProduct_vecPerm_le_sum_blockSortedDesc {cls : ι → κ} {π : Equiv.Perm ι}
    (hπ : π ∈ youngSubgroup cls) (α z : ι → ℝ) :
    vecPerm π⁻¹ α ⬝ᵥ z ≤
      ∑ c : κ, ∑ k : Fin (classFinset cls c).card,
        blockSortedDesc (classFinset cls c) α k * blockSortedDesc (classFinset cls c) z k := by
  rw [dotProduct, ← sum_classFinset cls (fun j ↦ vecPerm π⁻¹ α j * z j)]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  set G := classFinset cls c
  let πG := permRestrictFinset (mem_classFinset_perm_iff_of_mem_youngSubgroup hπ c)
  let eα := blockSortedDescEquiv G α
  let ez := blockSortedDescEquiv G z
  let σ : Equiv.Perm (Fin G.card) := (ez.trans πG).trans eα.symm
  have hReindex :
      ∑ j ∈ G, vecPerm π⁻¹ α j * z j =
        ∑ k : Fin G.card, blockSortedDesc G α (σ k) * blockSortedDesc G z k := by
    rw [← Finset.sum_coe_sort G (fun j ↦ vecPerm π⁻¹ α j * z j), ← ez.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hα : blockSortedDesc G α (σ k) = α (π (ez k)) := by
      simp [blockSortedDesc_def, σ, eα, πG, permRestrictFinset]
    rw [hα, vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]; rfl
  rw [hReindex]
  exact ((antitone_blockSortedDesc G α).monovary
    (antitone_blockSortedDesc G z)).sum_comp_perm_mul_le_sum_mul

private noncomputable def fiberClassFinsetEquiv (cls : ι → κ) (c : κ) :
    {j : ι // cls j = c} ≃ classFinset cls c where
  toFun x := ⟨x.val, mem_classFinset_iff.mpr x.property⟩
  invFun x := ⟨x.val, mem_classFinset_iff.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attainment of the blockwise rearrangement maximum: there exists `π ∈ youngSubgroup cls` whose
permuted inner product `vecPerm π⁻¹ α ⬝ᵥ z` equals the sum of sorted within-block inner products. -/
theorem exists_mem_youngSubgroup_dotProduct_eq (cls : ι → κ) (α z : ι → ℝ) :
    ∃ π ∈ youngSubgroup cls,
      vecPerm π⁻¹ α ⬝ᵥ z =
        ∑ c : κ, ∑ k : Fin (classFinset cls c).card,
          blockSortedDesc (classFinset cls c) α k * blockSortedDesc (classFinset cls c) z k := by
  let τ : (c : κ) → Equiv.Perm {j : ι // cls j = c} := fun c ↦
    let G := classFinset cls c
    let eG : G ≃ G := (blockSortedDescEquiv G z).symm.trans (blockSortedDescEquiv G α)
    ((fiberClassFinsetEquiv cls c).trans eG).trans (fiberClassFinsetEquiv cls c).symm
  let πSub := (youngSubgroupMulEquiv cls).symm τ
  refine ⟨πSub.val, πSub.property, ?_⟩
  rw [dotProduct, ← sum_classFinset cls (fun j ↦ vecPerm πSub.val⁻¹ α j * z j)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_coe_sort (classFinset cls c) (fun j ↦ vecPerm πSub.val⁻¹ α j * z j),
    ← (blockSortedDescEquiv (classFinset cls c) z).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hπApply : πSub.val (blockSortedDescEquiv (classFinset cls c) z k).val =
      (blockSortedDescEquiv (classFinset cls c) α k).val := by
    change ((youngSubgroupMulEquiv cls).symm τ : Equiv.Perm ι)
      (blockSortedDescEquiv (classFinset cls c) z k).val = _
    rw [youngSubgroupMulEquiv_symm_apply_coe]
    rcases hEq : blockSortedDescEquiv (classFinset cls c) z k with ⟨y, hyG⟩
    have hy : cls y = c := mem_classFinset_iff.mp hyG
    subst hy
    have hSub : (⟨y, mem_classFinset_iff.mpr rfl⟩ : classFinset cls (cls y)) =
        blockSortedDescEquiv (classFinset cls (cls y)) z k := hEq.symm
    simp [τ, fiberClassFinsetEquiv, hSub]
  simp only [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm, hπApply, blockSortedDesc_def]

/-- Exact characterization of satisfaction of the entire Young-orbit cut family
`∀ π ∈ youngSubgroup cls, vecPerm π⁻¹ α ⬝ᵥ z + β ≤ x` by a single rearranged inequality. -/
theorem forall_mem_youngSubgroup_cut_le_iff (cls : ι → κ) (α z : ι → ℝ) (β x : ℝ) :
    (∀ π ∈ youngSubgroup cls, vecPerm π⁻¹ α ⬝ᵥ z + β ≤ x) ↔
      (∑ c : κ, ∑ k : Fin (classFinset cls c).card,
        blockSortedDesc (classFinset cls c) α k * blockSortedDesc (classFinset cls c) z k) +
        β ≤ x := by
  refine ⟨fun h ↦ ?_, fun h π hπ ↦ ?_⟩
  · rcases exists_mem_youngSubgroup_dotProduct_eq cls α z with ⟨π, hπ, hEq⟩
    exact hEq ▸ h π hπ
  · linarith [dotProduct_vecPerm_le_sum_blockSortedDesc hπ α z]

/-- Exact characterization of violation of some Young-orbit cut `x < vecPerm π⁻¹ α ⬝ᵥ z + β` by
strict violation of the blockwise rearranged inequality. -/
theorem exists_mem_youngSubgroup_cut_violated_iff (cls : ι → κ) (α z : ι → ℝ) (β x : ℝ) :
    (∃ π ∈ youngSubgroup cls, x < vecPerm π⁻¹ α ⬝ᵥ z + β) ↔
      x < (∑ c : κ, ∑ k : Fin (classFinset cls c).card,
        blockSortedDesc (classFinset cls c) α k * blockSortedDesc (classFinset cls c) z k) +
        β := by
  rw [← not_iff_not]; push Not
  exact forall_mem_youngSubgroup_cut_le_iff cls α z β x

end FiniteColors
end YoungRearrangementMax
end BlockRearrangement

/-! ### Unary threshold linking constraints and binary extended formulation -/

section UnaryThreshold
variable {ι : Type*}

/-- Linear unary-threshold linking inequalities coupling `∑_{j ∈ G} z_j` with an auxiliary vector
`ζ : Fin G.card → ℝ`: for every `k : Fin G.card`,
`∑_{j ∈ G} z_j ≤ k + (|G| - k) ζ_k` and `(k + 1) ζ_k ≤ ∑_{j ∈ G} z_j`. -/
def IsUnaryThresholdLinked (G : Finset ι) (z : ι → ℝ) (ζ : Fin G.card → ℝ) : Prop :=
  ∀ k : Fin G.card,
    ∑ j ∈ G, z j ≤ (k.val : ℝ) + ((G.card - k.val : ℕ) : ℝ) * ζ k ∧
      ((k.val + 1 : ℕ) : ℝ) * ζ k ≤ ∑ j ∈ G, z j

lemma isUnaryThresholdLinked_def (G : Finset ι) (z : ι → ℝ) (ζ : Fin G.card → ℝ) :
    IsUnaryThresholdLinked G z ζ =
      (∀ k : Fin G.card,
        ∑ j ∈ G, z j ≤ (k.val : ℝ) + ((G.card - k.val : ℕ) : ℝ) * ζ k ∧
          ((k.val + 1 : ℕ) : ℝ) * ζ k ≤ ∑ j ∈ G, z j) := by rfl

@[simp, grind =] lemma isUnaryThresholdLinked_iff {G : Finset ι} {z : ι → ℝ} {ζ : Fin G.card → ℝ} :
    IsUnaryThresholdLinked G z ζ ↔
      ∀ k : Fin G.card,
        ∑ j ∈ G, z j ≤ (k.val : ℝ) + ((G.card - k.val : ℕ) : ℝ) * ζ k ∧
          ((k.val + 1 : ℕ) : ℝ) * ζ k ≤ ∑ j ∈ G, z j := by exact Iff.rfl

/-- Canonical `{0, 1}` unary threshold indicator vector on `G`, whose `k`-th entry equals `1` if
and only if `k + 1 ≤ ∑_{j ∈ G} z_j`. -/
noncomputable def unaryThresholdVec (G : Finset ι) (z : ι → ℝ) (k : Fin G.card) : ℝ :=
  @ite ℝ (((k.val + 1 : ℕ) : ℝ) ≤ ∑ j ∈ G, z j) (Classical.propDecidable _) 1 0

lemma unaryThresholdVec_def (G : Finset ι) (z : ι → ℝ) :
    unaryThresholdVec G z = fun k : Fin G.card ↦
      @ite ℝ (((k.val + 1 : ℕ) : ℝ) ≤ ∑ j ∈ G, z j) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =] lemma unaryThresholdVec_apply (G : Finset ι) (z : ι → ℝ) (k : Fin G.card) :
    unaryThresholdVec G z k =
      @ite ℝ (((k.val + 1 : ℕ) : ℝ) ≤ ∑ j ∈ G, z j) (Classical.propDecidable _) 1 0 := by rfl

/-- The canonical threshold indicator vector `unaryThresholdVec G z` is binary. -/
theorem isBinaryVec_unaryThresholdVec (G : Finset ι) (z : ι → ℝ) :
    IsBinaryVec (unaryThresholdVec G z) :=
  isBinaryVec_iff.mpr fun _ ↦ isBinary_ite _

/-- The canonical threshold indicator vector `unaryThresholdVec G z` is non-increasing. -/
theorem antitone_unaryThresholdVec (G : Finset ι) (z : ι → ℝ) :
    Antitone (unaryThresholdVec G z) := by
  intro k₁ k₂ hk; rw [unaryThresholdVec_apply, unaryThresholdVec_apply]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact False.elim (h₂ (le_trans (by exact_mod_cast Nat.add_le_add_right hk 1) h₁))
  · norm_num
  · exact le_rfl

private lemma exists_nat_sum_of_isBinary_on (G : Finset ι) {z : ι → ℝ}
    (hz : ∀ j ∈ G, IsBinary (z j)) :
    ∃ m : ℕ, m ≤ G.card ∧ ∑ j ∈ G, z j = (m : ℝ) := by
  classical
  let ones := G.filter (fun j ↦ z j = 1)
  refine ⟨ones.card, Finset.card_filter_le G _, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not G (fun j ↦ z j = 1)]
  have hOne : ∑ j ∈ ones, z j = (ones.card : ℝ) := by
    trans ∑ _j ∈ ones, (1 : ℝ)
    · exact Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
    · simp
  have hZero : ∑ j ∈ G.filter (fun j ↦ ¬ z j = 1), z j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      (hz j (Finset.mem_filter.mp hj).1).eq_zero_of_ne_one (Finset.mem_filter.mp hj).2
  rw [hOne, hZero, add_zero]

/-- When `z` is binary on `G`, `unaryThresholdVec G z` satisfies `IsUnaryThresholdLinked G z`. -/
theorem isUnaryThresholdLinked_unaryThresholdVec {G : Finset ι} {z : ι → ℝ}
    (hz : ∀ j ∈ G, IsBinary (z j)) :
    IsUnaryThresholdLinked G z (unaryThresholdVec G z) := by
  rcases exists_nat_sum_of_isBinary_on G hz with ⟨m, hmLe, hmSum⟩
  rw [isUnaryThresholdLinked_iff]; intro k; rw [unaryThresholdVec_apply, hmSum]
  have hSub : ((G.card - k.val : ℕ) : ℝ) = (G.card : ℝ) - (k.val : ℝ) :=
    Nat.cast_sub (le_of_lt k.isLt)
  split_ifs with hk
  · have hmR : (m : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hmLe
    exact ⟨by linarith, by linarith⟩
  · have hmLt : m < k.val + 1 := by
      by_contra hNotLt; exact hk (by exact_mod_cast le_of_not_gt hNotLt)
    have hmLeK : (m : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hmLt
    have hmNonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact ⟨by linarith, by linarith⟩

/-- For `z` binary on `G` and binary `ζ : Fin G.card → ℝ`, the linear linking constraints
`IsUnaryThresholdLinked G z ζ` hold if and only if `ζ = unaryThresholdVec G z`. -/
theorem isUnaryThresholdLinked_iff_eq_unaryThresholdVec {G : Finset ι} {z : ι → ℝ}
    {ζ : Fin G.card → ℝ} (hz : ∀ j ∈ G, IsBinary (z j)) (hζ : IsBinaryVec ζ) :
    IsUnaryThresholdLinked G z ζ ↔ ζ = unaryThresholdVec G z := by
  refine ⟨fun hLink ↦ ?_, fun hEq ↦ hEq ▸ isUnaryThresholdLinked_unaryThresholdVec hz⟩
  ext k; rcases isUnaryThresholdLinked_iff.mp hLink k with ⟨hUpper, hLower⟩
  rw [unaryThresholdVec_apply]
  rcases isBinaryVec_iff.mp hζ k with h0 | h1
  · rw [h0] at hUpper ⊢
    have hkCast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := Nat.cast_add_one k.val
    split_ifs with hCond
    · linarith
    · rfl
  · rw [h1] at hLower ⊢
    split_ifs with hCond
    · rfl
    · exact False.elim (hCond (by linarith))

/-- When `z` is binary on `G`, summing `unaryThresholdVec G z` recovers `∑_{j ∈ G} z_j`. -/
theorem sum_unaryThresholdVec_eq_sum {G : Finset ι} {z : ι → ℝ}
    (hz : ∀ j ∈ G, IsBinary (z j)) :
    ∑ k : Fin G.card, unaryThresholdVec G z k = ∑ j ∈ G, z j := by
  classical
  rcases exists_nat_sum_of_isBinary_on G hz with ⟨m, hmLe, hmSum⟩
  rw [hmSum]
  have hTerm : ∀ k : Fin G.card,
      unaryThresholdVec G z k = if k.val < m then (1 : ℝ) else 0 := by
    intro k; rw [unaryThresholdVec_apply, hmSum]
    by_cases hkm : k.val < m
    · have hk1 : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkm
      simpa [hkm] using hk1
    · have hk1 : (m : ℝ) < (k.val : ℝ) + 1 := by
        exact_mod_cast Nat.lt_succ_of_le (le_of_not_gt hkm)
      simpa [hkm] using hk1
  simp_rw [hTerm, Finset.sum_boole]
  congr 1
  let S := Finset.univ.filter (fun k : Fin G.card ↦ k.val < m)
  change S.card = m
  rw [← Fintype.card_coe S, ← Fintype.card_fin m]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hmLe⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma eq_of_isBinaryVec_of_antitone_of_sum_eq {n : ℕ} {f g : Fin n → ℝ}
    (hfBin : IsBinaryVec f) (hgBin : IsBinaryVec g) (hfAnti : Antitone f) (hgAnti : Antitone g)
    (hSum : ∑ k : Fin n, f k = ∑ k : Fin n, g k) : f = g := by
  by_contra hNe
  rcases Function.ne_iff.mp hNe with ⟨k₀, hk₀⟩
  have hLeOr : (∀ k, f k ≤ g k) ∧ f k₀ < g k₀ ∨ (∀ k, g k ≤ f k) ∧ g k₀ < f k₀ := by
    rcases isBinaryVec_iff.mp hfBin k₀ with hf0 | hf1 <;>
      rcases isBinaryVec_iff.mp hgBin k₀ with hg0 | hg1
    · exact absurd (hf0.trans hg0.symm) hk₀
    · left; refine ⟨fun k ↦ ?_, by linarith⟩
      rcases le_total k k₀ with hkk | hkk
      · exact le_trans (isBinaryVec_iff.mp hfBin k).le_one (hg1 ▸ hgAnti hkk)
      · exact le_trans (hf0 ▸ hfAnti hkk) (isBinaryVec_iff.mp hgBin k).nonneg
    · right; refine ⟨fun k ↦ ?_, by linarith⟩
      rcases le_total k k₀ with hkk | hkk
      · exact le_trans (isBinaryVec_iff.mp hgBin k).le_one (hf1 ▸ hfAnti hkk)
      · exact le_trans (hg0 ▸ hgAnti hkk) (isBinaryVec_iff.mp hfBin k).nonneg
    · exact absurd (hf1.trans hg1.symm) hk₀
  rcases hLeOr with ⟨hLe, hLt⟩ | ⟨hLe, hLt⟩
  · exact ne_of_lt (Finset.sum_lt_sum (fun k _ ↦ hLe k) ⟨k₀, Finset.mem_univ k₀, hLt⟩) hSum
  · exact ne_of_gt (Finset.sum_lt_sum (fun k _ ↦ hLe k) ⟨k₀, Finset.mem_univ k₀, hLt⟩) hSum

/-- When `z` is binary on `G`, the non-increasing rearrangement `blockSortedDesc G z` coincides
pointwise with the unary threshold vector `unaryThresholdVec G z`. -/
theorem blockSortedDesc_eq_unaryThresholdVec {G : Finset ι} {z : ι → ℝ}
    (hz : ∀ j ∈ G, IsBinary (z j)) :
    blockSortedDesc G z = unaryThresholdVec G z := by
  have hBinBlock : IsBinaryVec (blockSortedDesc G z) :=
    isBinaryVec_iff.mpr fun k ↦ hz _ (blockSortedDescEquiv G z k).property
  refine eq_of_isBinaryVec_of_antitone_of_sum_eq hBinBlock (isBinaryVec_unaryThresholdVec G z)
    (antitone_blockSortedDesc G z) (antitone_unaryThresholdVec G z) ?_
  rw [sum_blockSortedDesc, sum_unaryThresholdVec_eq_sum hz]

/-- Binary extended formulation of a Young-subgroup cut orbit: when `z` and every `ζ c` are binary
and linked via `IsUnaryThresholdLinked (classFinset cls c) z (ζ c)`, the entire orbit family
`∀ π ∈ youngSubgroup cls, vecPerm π⁻¹ α ⬝ᵥ z + β ≤ x` is equivalent to a single linear inequality
in `(z, ζ, x)`. -/
theorem youngSubgroup_cut_iff_extended {κ : Type*} [Fintype ι] [Fintype κ]
    (cls : ι → κ) (α z : ι → ℝ) (β x : ℝ)
    (ζ : ∀ c : κ, Fin (classFinset cls c).card → ℝ)
    (hz : IsBinaryVec z) (hζ : ∀ c : κ, IsBinaryVec (ζ c))
    (hLink : ∀ c : κ, IsUnaryThresholdLinked (classFinset cls c) z (ζ c)) :
    (∀ π ∈ youngSubgroup cls, vecPerm π⁻¹ α ⬝ᵥ z + β ≤ x) ↔
      (∑ c : κ, ∑ k : Fin (classFinset cls c).card,
        blockSortedDesc (classFinset cls c) α k * ζ c k) + β ≤ x := by
  have hEq : ∀ c : κ, blockSortedDesc (classFinset cls c) z = ζ c := fun c ↦ by
    have hzC : ∀ j ∈ classFinset cls c, IsBinary (z j) :=
      fun j _ ↦ isBinaryVec_iff.mp hz j
    rw [blockSortedDesc_eq_unaryThresholdVec hzC,
      (isUnaryThresholdLinked_iff_eq_unaryThresholdVec hzC (hζ c)).mp (hLink c)]
  rw [forall_mem_youngSubgroup_cut_le_iff]; simp_rw [hEq]

end UnaryThreshold

/-! ### Fractional relaxation sharpness and multi-block separation witnesses -/

section Witnesses

private lemma blockSortedDesc_pair_of_lt {ι : Type*} [DecidableEq ι] {G : Finset ι} {a b : ι}
    (hab : a ≠ b) (hG : G = {a, b}) {α : ι → ℝ} (hLt : α b < α a) (k : Fin G.card) :
    blockSortedDesc G α k = if k.val = 0 then α a else α b := by
  have hCard : G.card = 2 := by rw [hG, Finset.card_pair hab]
  let k0 : Fin G.card := ⟨0, by omega⟩
  let k1 : Fin G.card := ⟨1, by omega⟩
  rcases exists_equiv_blockSortedDesc G α with ⟨e, he⟩
  have hMem : ∀ r : Fin G.card, (e r).val = a ∨ (e r).val = b := fun r ↦ by
    have hr : (e r).val ∈ ({a, b} : Finset ι) := hG ▸ (e r).property
    simpa using hr
  have hNe01 : (e k0).val ≠ (e k1).val := fun hEq ↦ by
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (e.injective (Subtype.ext hEq))
    omega
  have hAnti : α (e k1).val ≤ α (e k0).val := by
    have hle := antitone_blockSortedDesc G α (show k0 ≤ k1 from Fin.mk_le_mk.mpr (by omega))
    rwa [he k1, he k0] at hle
  have hVal : (e k0).val = a ∧ (e k1).val = b := by
    rcases hMem k0 with h0a | h0b <;> rcases hMem k1 with h1a | h1b
    · exact absurd (h0a.trans h1a.symm) hNe01
    · exact ⟨h0a, h1b⟩
    · rw [h0b, h1a] at hAnti; linarith
    · exact absurd (h0b.trans h1b.symm) hNe01
  rcases k with ⟨kv, hkv⟩
  rcases (by omega : kv = 0 ∨ kv = 1) with rfl | rfl
  · change blockSortedDesc G α k0 = _; simp [k0, he, hVal.1]
  · change blockSortedDesc G α k1 = _; simp [k1, he, hVal.2]

/-- Fractional relaxation sharpness on `Fin 2`: fractional `z = ![1 / 2, 1 / 2]` and binary
`ζ = ![1, 0]` satisfy `IsUnitIntervalVec z`, `IsBinaryVec ζ`, and
`IsUnaryThresholdLinked Finset.univ z ζ`, yet `blockSortedDesc Finset.univ z ≠ ζ` and for
`α = ![2, 0]` the extended-formulation expression strictly overestimates
`vecPerm π⁻¹ α ⬝ᵥ z` for every `π : Equiv.Perm (Fin 2)`. -/
theorem exists_fractional_unaryThresholdLinked_ne_blockSortedDesc :
    let z : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ζ : Fin (Finset.univ : Finset (Fin 2)).card → ℝ := ![1, 0]
    let α : Fin 2 → ℝ := ![2, 0]
    IsUnitIntervalVec z ∧ IsBinaryVec ζ ∧
      IsUnaryThresholdLinked (Finset.univ : Finset (Fin 2)) z ζ ∧
      blockSortedDesc (Finset.univ : Finset (Fin 2)) z ≠ ζ ∧
      ∀ π : Equiv.Perm (Fin 2),
        vecPerm π⁻¹ α ⬝ᵥ z <
          ∑ k : Fin (Finset.univ : Finset (Fin 2)).card,
            blockSortedDesc (Finset.univ : Finset (Fin 2)) α k * ζ k := by
  intro z ζ α
  let G : Finset (Fin 2) := Finset.univ
  have hzConst : ∀ j : Fin 2, z j = 1 / 2 := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hSumZ : ∑ j ∈ G, z j = 1 := by
    change ∑ j : Fin 2, z j = 1; rw [Fin.sum_univ_two]; norm_num [z]
  refine ⟨isUnitIntervalVec_iff.mpr fun j ↦ by rw [hzConst j]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isBinaryVec_iff]
    exact Fin.forall_fin_two.mpr ⟨by simp [ζ], by simp [ζ]⟩
  · rw [isUnaryThresholdLinked_iff]
    change ∀ k : Fin 2, ∑ j ∈ G, z j ≤ (k.val : ℝ) + ((2 - k.val : ℕ) : ℝ) * ζ k ∧
      ((k.val + 1 : ℕ) : ℝ) * ζ k ≤ ∑ j ∈ G, z j
    simp_rw [hSumZ]; exact Fin.forall_fin_two.mpr ⟨by norm_num [ζ], by norm_num [ζ]⟩
  · intro hEq
    rcases exists_equiv_blockSortedDesc G z with ⟨e, he⟩
    have h0 : blockSortedDesc G z (0 : Fin 2) = ζ (0 : Fin 2) := congrFun hEq (0 : Fin 2)
    rw [he (0 : Fin 2), hzConst] at h0; norm_num [ζ] at h0
  · intro π
    have hG : G = {(0 : Fin 2), 1} := by
      ext j; match j with | ⟨0, _⟩ => simp [G] | ⟨1, _⟩ => simp [G]
    have hSort := blockSortedDesc_pair_of_lt (by decide : (0 : Fin 2) ≠ 1) hG
      (by norm_num [α] : α 1 < α 0)
    have hRHS : ∑ k : Fin G.card, blockSortedDesc G α k * ζ k = 2 := by
      change ∑ k : Fin 2, blockSortedDesc G α k * ζ k = 2
      rw [Fin.sum_univ_two, hSort (0 : Fin 2), hSort (1 : Fin 2)]; norm_num [α, ζ]
    have hLHS : vecPerm π⁻¹ α ⬝ᵥ z = 1 := by
      have hSumα : ∑ j : Fin 2, α (π j) = 2 := by
        rw [Equiv.sum_comp π α, Fin.sum_univ_two]; norm_num [α]
      simp only [dotProduct, vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm, hzConst]
      rw [← Finset.sum_mul, hSumα]; norm_num
    change vecPerm π⁻¹ α ⬝ᵥ z < ∑ k : Fin G.card, blockSortedDesc G α k * ζ k
    rw [hRHS, hLHS]; norm_num

/-- Concrete `Fin 4` two-block benchmark witness: for `cls = ![0, 0, 1, 1]`, `α = ![3, 1, 4, 0]`,
`β = 0`, and binary `z = ![0, 1, 0, 1]`, the unpermuted base cut `α ⬝ᵥ z + β ≤ x` is satisfied at
`x = 2`, whereas the aggregated extended-formulation cut is strictly violated at `x = 2` and holds
(together with all `|S₂ × S₂| = 4` Young-subgroup cuts) at `x = 7`. -/
theorem exists_fin4_twoBlock_extended_cut_separation :
    ∃ (cls : Fin 4 → Fin 2) (α z : Fin 4 → ℝ)
      (ζ : ∀ c : Fin 2, Fin (classFinset cls c).card → ℝ),
      (∀ c : Fin 2, (classFinset cls c).card = 2) ∧
      IsBinaryVec z ∧
      (∀ c : Fin 2, IsBinaryVec (ζ c)) ∧
      (∀ c : Fin 2, IsUnaryThresholdLinked (classFinset cls c) z (ζ c)) ∧
      α ⬝ᵥ z ≤ 2 ∧
      ¬ ((∑ c : Fin 2, ∑ k : Fin (classFinset cls c).card,
          blockSortedDesc (classFinset cls c) α k * ζ c k) ≤ 2) ∧
      (∀ π ∈ youngSubgroup cls, vecPerm π⁻¹ α ⬝ᵥ z ≤ 7) := by
  let cls : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let α : Fin 4 → ℝ := ![3, 1, 4, 0]
  let z : Fin 4 → ℝ := ![0, 1, 0, 1]
  let ζ : ∀ c : Fin 2, Fin (classFinset cls c).card → ℝ :=
    fun c ↦ unaryThresholdVec (classFinset cls c) z
  have hG0 : classFinset cls 0 = {(0 : Fin 4), 1} := by
    ext j; match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [cls]
  have hG1 : classFinset cls 1 = {(2 : Fin 4), 3} := by
    ext j; match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [cls]
  have hCard0 : (classFinset cls 0).card = 2 := by rw [hG0]; decide
  have hCard1 : (classFinset cls 1).card = 2 := by rw [hG1]; decide
  have hz : IsBinaryVec z :=
    isBinaryVec_iff.mpr fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => by simp [z]
  have hζBin : ∀ c : Fin 2, IsBinaryVec (ζ c) :=
    fun c ↦ isBinaryVec_unaryThresholdVec (classFinset cls c) z
  have hζLink : ∀ c : Fin 2, IsUnaryThresholdLinked (classFinset cls c) z (ζ c) :=
    fun c ↦ isUnaryThresholdLinked_unaryThresholdVec (fun j _ ↦ isBinaryVec_iff.mp hz j)
  have hSum0 : ∑ j ∈ classFinset cls 0, z j = 1 := by
    rw [hG0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]; norm_num [z]
  have hSum1 : ∑ j ∈ classFinset cls 1, z j = 1 := by
    rw [hG1, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; norm_num [z]
  have hExtSum :
      (∑ c : Fin 2, ∑ k : Fin (classFinset cls c).card,
        blockSortedDesc (classFinset cls c) α k * ζ c k) = 7 := by
    rw [Fin.sum_univ_two]
    have hSort0 := blockSortedDesc_pair_of_lt (by decide : (0 : Fin 4) ≠ 1) hG0
      (by norm_num [α] : α 1 < α 0)
    have hSort1 := blockSortedDesc_pair_of_lt (by decide : (2 : Fin 4) ≠ 3) hG1
      (by norm_num [α] : α 3 < α 2)
    have hBlock0 : ∑ k : Fin (classFinset cls 0).card,
        blockSortedDesc (classFinset cls 0) α k * ζ 0 k = 3 := by
      rw [← (finCongr hCard0.symm).sum_comp, Fin.sum_univ_two]
      simp only [ζ, unaryThresholdVec_apply, hSum0, hSort0, finCongr_apply, Fin.val_cast]
      norm_num [α]
    have hBlock1 : ∑ k : Fin (classFinset cls 1).card,
        blockSortedDesc (classFinset cls 1) α k * ζ 1 k = 4 := by
      rw [← (finCongr hCard1.symm).sum_comp, Fin.sum_univ_two]
      simp only [ζ, unaryThresholdVec_apply, hSum1, hSort1, finCongr_apply, Fin.val_cast]
      norm_num [α]
    rw [hBlock0, hBlock1]; norm_num
  refine ⟨cls, α, z, ζ, fun | ⟨0, _⟩ => hCard0 | ⟨1, _⟩ => hCard1, hz, hζBin, hζLink, ?_, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_four]; norm_num [α, z]
  · rw [hExtSum]; norm_num
  · intro π hπ
    have hAll := (youngSubgroup_cut_iff_extended cls α z 0 7 ζ hz hζBin hζLink).mpr
      (by linarith [hExtSum]) π hπ
    linarith

end Witnesses

end Optimization
