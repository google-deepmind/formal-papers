module

public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.LinearAlgebra.Graded.Shift

/-!
# Shift Group Calculus, Extension-by-Zero Homogeneity Bridges, and Signed Suspension Equivalences

This module completes the algebraic calculus of shifted gradings `TauCeti.Graded.shift`, the
extension-by-zero bridge `TauCeti.Graded.extendByZero` from $\mathbb{N}$-indexed to
$\mathbb{Z}$-indexed gradings, and the signed suspension linear equivalences on multilinear maps:

1. **Shift group action, internal decompositions, and homogeneous map submodules**: cancellation,
   injectivity, supremum/independence/internal-sum invariance (`TauCeti.Graded.iSup_shift`,
   `TauCeti.Graded.iSupIndep_shift_iff`, `TauCeti.Graded.isInternal_shift_iff`), shifted
   `DirectSum.Decomposition` projections (`TauCeti.Graded.coe_decompose_shift`), homogeneous
   subobject invariance (`TauCeti.Graded.isHomogeneous_submodule_shift_iff`), and shifted
   `homogeneousSubmodule` identities for linear and multilinear maps.
2. **Extension-by-zero lattice, decomposition, and homogeneity bridges**: monotonicity, supremum
   and `iSupIndep` preservation (`TauCeti.Graded.iSup_extendByZero`,
   `TauCeti.Graded.iSupIndep_extendByZero_iff`), homogeneous component formulas on `extendByZero`,
   and exact linear and multilinear `IsHomogeneous` characterizations across nonnegative and
   arbitrary signed degrees (`LinearMap.isHomogeneous_extendByZero_iff`,
   `LinearMap.isHomogeneous_extendByZero_neg_one_iff`,
   `MultilinearMap.isHomogeneous_extendByZero_natCast_iff`).
3. **Koszul sign identities and signed suspension linear equivalences**: zero, involution,
   negation, and disjoint-union multiplicativity identities for `MultilinearMap.koszulSign`,
   degree-zero collapse of `MultilinearMap.signedOneSlot`, the involutive linear automorphism
   `MultilinearMap.suspendLinearEquiv`, the shifted-to-unshifted homogeneous submodule equivalence
   `MultilinearMap.suspendHomogeneousSubmoduleEquiv`, and non-degenerate witnesses over
   $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

* `TauCeti.Graded.shift_neg_cancel_right`, `TauCeti.Graded.shift_neg_cancel_left`,
  `TauCeti.Graded.shift_injective`, `TauCeti.Graded.shift_eq_iff`: group-action cancellation and
  injectivity of `TauCeti.Graded.shift`.
* `TauCeti.InternalGrading.shift_piece_eq_graded_shift`: piece-family bridge between
  `TauCeti.InternalGrading.shift` and `TauCeti.Graded.shift`.
* `TauCeti.Graded.iSup_shift`, `TauCeti.Graded.iSupIndep_shift_iff`,
    `TauCeti.Graded.isInternal_shift_iff`, `TauCeti.Graded.decompositionShift`,
  `TauCeti.Graded.coe_decompose_shift`, `TauCeti.Graded.isHomogeneous_submodule_shift_iff`:
  internal direct-sum decompositions and homogeneous subobjects under degree shifts.
* `LinearMap.homogeneousSubmodule_shift_source`,
  `LinearMap.homogeneousSubmodule_shift`,
  `LinearMap.homogeneousSubmodule_shift_source_target`,
  `MultilinearMap.homogeneousSubmodule_shift`,
  `MultilinearMap.homogeneousSubmodule_shift_const`: degree translation of homogeneous
  linear and multilinear map submodules.
* `TauCeti.Graded.extendByZero_of_nonneg`, `TauCeti.Graded.extendByZero_bot`,
  `TauCeti.Graded.extendByZero_mono`, `TauCeti.Graded.iSup_extendByZero`,
  `TauCeti.Graded.iSupIndep_extendByZero_iff`, `TauCeti.Graded.decompositionExtendByZero`,
  `TauCeti.Graded.coe_decompose_extendByZero_natCast`,
  `TauCeti.Graded.coe_decompose_extendByZero_of_neg`,
  `TauCeti.Graded.isHomogeneous_submodule_extendByZero_iff`: lattice and decomposition API for
  `TauCeti.Graded.extendByZero`.
* `LinearMap.isHomogeneous_extendByZero_iff`,
  `LinearMap.isHomogeneous_extendByZero_natCast_iff`,
  `LinearMap.homogeneousSubmodule_extendByZero_natCast`,
  `LinearMap.isHomogeneous_extendByZero_neg_one_iff`,
  `MultilinearMap.isHomogeneous_extendByZero_natCast_iff`,
  `MultilinearMap.homogeneousSubmodule_extendByZero_natCast`: signed and nonnegative
  homogeneity bridges on `TauCeti.Graded.extendByZero`.
* `MultilinearMap.koszulSign_zero_left`, `MultilinearMap.koszulSign_zero_right`,
  `MultilinearMap.koszulSign_mul_self`, `MultilinearMap.koszulSign_neg_left`,
  `MultilinearMap.koszulSign_sum_elim`, `MultilinearMap.signedOneSlot_zero_degree`: algebraic
  calculus of `MultilinearMap.koszulSign` and `MultilinearMap.signedOneSlot`.
* `MultilinearMap.suspendLinearEquiv`,
  `MultilinearMap.suspendHomogeneousSubmoduleEquiv`: bundled linear equivalences for signed
  suspension of multilinear operations.
* `MultilinearMap.exists_koszulSign_eq_neg_one_int`,
  `MultilinearMap.exists_koszulSign_eq_one_of_ne_zero_int`,
  `LinearMap.exists_isHomogeneous_extendByZero_neg_one_prod_int`,
  `LinearMap.exists_not_isHomogeneous_extendByZero_neg_one_prod_int`: non-degenerate
  witnesses over $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$.

## References

* R. García-Delgado, *Homogeneous quadratic Lie super algebras*, arXiv:2411.08830 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum

universe uR uι uκ uM uN

namespace TauCeti

namespace Graded

section ShiftGroup

variable {ι : Type uι} {σM : Type*} [AddGroup ι]

/-- Shifting a graded family by `c` and then by `-c` recovers the original family. -/
theorem shift_neg_cancel_right (𝒜 : ι → σM) (c : ι) :
    shift (shift 𝒜 c) (-c) = 𝒜 := by
  rw [shift_shift, neg_add_cancel, shift_zero]

/-- Shifting a graded family by `-c` and then by `c` recovers the original family. -/
theorem shift_neg_cancel_left (𝒜 : ι → σM) (c : ι) :
    shift (shift 𝒜 (-c)) c = 𝒜 := by
  rw [shift_shift, add_neg_cancel, shift_zero]

/-- Shifting by a fixed group element `c` is an injective operation on `ι`-indexed families. -/
theorem shift_injective (c : ι) :
    Function.Injective (fun 𝒜 : ι → σM ↦ shift 𝒜 c) := fun 𝒜 ℬ h ↦ by
  dsimp only at h
  rw [← shift_neg_cancel_right 𝒜 c, ← shift_neg_cancel_right ℬ c, h]

/-- Two `ι`-indexed families have equal `c`-shifts if and only if they are equal. -/
@[simp, grind =]
theorem shift_eq_iff {𝒜 ℬ : ι → σM} {c : ι} :
    shift 𝒜 c = shift ℬ c ↔ 𝒜 = ℬ :=
  (shift_injective c).eq_iff

end ShiftGroup

section ShiftLattice

variable {ι : Type uι} {α : Type*} [AddGroup ι] [CompleteLattice α]

/-- Shifting an `ι`-indexed family in a complete lattice by `c` preserves its supremum. -/
theorem iSup_shift (𝒜 : ι → α) (c : ι) :
    (⨆ p : ι, shift 𝒜 c p) = ⨆ p : ι, 𝒜 p := by
  simp only [shift_apply]
  exact (Equiv.addRight c).iSup_comp

private theorem iSupIndep_shift_of {𝒜 : ι → α} (c : ι) (h : iSupIndep 𝒜) :
    iSupIndep (shift 𝒜 c) := fun i ↦ by
  have hsup : (⨆ j, ⨆ (_ : j ≠ i), shift 𝒜 c j) = ⨆ k, ⨆ (_ : k ≠ i + c), 𝒜 k :=
    (Equiv.addRight c).iSup_congr fun j ↦ by
      simp only [Equiv.coe_addRight, shift_apply, ne_eq, add_left_inj]
  rw [shift_apply, hsup]
  exact h (i + c)

/-- Shifting an `ι`-indexed family in a complete lattice by `c` preserves `iSupIndep`. -/
@[simp]
theorem iSupIndep_shift_iff {𝒜 : ι → α} {c : ι} :
    iSupIndep (shift 𝒜 c) ↔ iSupIndep 𝒜 :=
  ⟨fun h ↦ shift_neg_cancel_right 𝒜 c ▸ iSupIndep_shift_of (-c) h, iSupIndep_shift_of c⟩

end ShiftLattice

section ShiftInternal

variable {R : Type uR} {M : Type uM} {ι : Type uι}
  [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι] [AddGroup ι]

/-- Shifting a family of submodules by `c` preserves internal direct-sum decompositions. -/
@[simp]
theorem isInternal_shift_iff {𝒜 : ι → Submodule R M} {c : ι} :
    DirectSum.IsInternal (shift 𝒜 c) ↔ DirectSum.IsInternal 𝒜 := by
  have hcomp : ∀ (ℬ : ι → Submodule R M) (d : ι), ℬ ∘ Equiv.addRight d = shift ℬ d :=
    fun ℬ d ↦ funext fun p ↦ (shift_apply ℬ d p).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← shift_neg_cancel_right 𝒜 c, ← hcomp (shift 𝒜 c) (-c)]
    exact h.comp_equiv (Equiv.addRight (-c))
  · rw [← hcomp 𝒜 c]
    exact h.comp_equiv (Equiv.addRight c)

/-- The canonical `DirectSum.Decomposition` on the `c`-shift of a decomposed submodule family. -/
@[instance_reducible]
noncomputable def decompositionShift (𝒜 : ι → Submodule R M) [DirectSum.Decomposition 𝒜]
    (c : ι) : DirectSum.Decomposition (shift 𝒜 c) :=
  (isInternal_shift_iff.mpr (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition

/-- Definition of `TauCeti.Graded.decompositionShift` via `chooseDecomposition`. -/
theorem decompositionShift_def (𝒜 : ι → Submodule R M) [DirectSum.Decomposition 𝒜] (c : ι) :
    decompositionShift 𝒜 c =
      (isInternal_shift_iff.mpr (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition :=
  (rfl)

end ShiftInternal

section ShiftDecompose

/-- In any right-cancellative additive index type, the degree-`p` component of `x` with respect to
`Graded.shift 𝒜 c` equals its degree-`(p + c)` component with respect to `𝒜`. -/
@[simp]
theorem coe_decompose_shift {ι M σM : Type*} [DecidableEq ι] [Add ι] [IsRightCancelAdd ι]
    [AddCommMonoid M] [SetLike σM M] [AddSubmonoidClass σM M]
    (𝒜 : ι → σM) (c : ι) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition (shift 𝒜 c)]
    (x : M) (p : ι) :
    (DirectSum.decompose (shift 𝒜 c) x p : M) = (DirectSum.decompose 𝒜 x (p + c) : M) :=
  DirectSum.map_decompose_shift (shift 𝒜 c) 𝒜 (AddMonoidHom.id M) (· + c)
    (add_left_injective c) (fun i y hy ↦ by rwa [shift_apply] at hy) p x

/-- Over an additive group of degrees, a set-like subobject `U` of `M` is homogeneous for
`Graded.shift 𝒜 c` if and only if it is homogeneous for `𝒜`. -/
@[simp]
theorem isHomogeneous_submodule_shift_iff {ι M σM P : Type*} [DecidableEq ι] [AddGroup ι]
    [AddCommMonoid M] [SetLike σM M] [AddSubmonoidClass σM M] [SetLike P M]
    (𝒜 : ι → σM) (c : ι) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition (shift 𝒜 c)]
    (U : P) :
    DirectSum.SetLike.IsHomogeneous (shift 𝒜 c) U ↔ DirectSum.SetLike.IsHomogeneous 𝒜 U := by
  refine ⟨fun h i m hm ↦ ?_, fun h i m hm ↦ ?_⟩
  · have hi := h (i - c) hm
    rwa [coe_decompose_shift, sub_add_cancel] at hi
  · rw [coe_decompose_shift]
    exact h (i + c) hm

end ShiftDecompose

end Graded

namespace InternalGrading

/-- The piece family of a shifted `InternalGrading` agrees with `TauCeti.Graded.shift` applied to
its piece family. -/
theorem shift_piece_eq_graded_shift {R : Type uR} {M : Type uM} {ι : Type}
    [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι] [AddGroup ι]
    (G : InternalGrading R M ι) (c : ι) :
    (G.shift c).piece = Graded.shift G.piece c :=
  funext fun p ↦ by rw [shift_piece, Graded.shift_apply]

end InternalGrading

end TauCeti

namespace LinearMap

section ShiftHomogeneousSubmodule

variable {R : Type uR} {S : Type*} {ι : Type uι} {M : Type uM} {N : Type uN} {σM σN : Type*}
  [Semiring R] [AddCommGroup ι] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [SetLike σM M] [SetLike σN N]

/-- Shifting the source grading by `c` and the target grading by `d` translates homogeneity of
degree `q` to homogeneity of degree `q + d - c`. -/
theorem isHomogeneous_shift_source_target_iff {f : M →ₗ[R] N} {𝒜 : ι → σM} {ℬ : ι → σN}
    {q c d : ι} :
    IsHomogeneous f (TauCeti.Graded.shift 𝒜 c) (TauCeti.Graded.shift ℬ d) q ↔
      IsHomogeneous f 𝒜 ℬ (q + d - c) := by
  rw [isHomogeneous_shift_target_iff, isHomogeneous_shift_source_iff]

variable [Semiring S] [Module S N] [SMulCommClass R S N] [AddSubmonoidClass σN N]
  [SMulMemClass σN S N]

/-- Shifting the source grading by `c` translates the degree-`q` homogeneous map submodule to
degree `q - c`. -/
@[simp]
theorem homogeneousSubmodule_shift_source (𝒜 : ι → σM) (ℬ : ι → σN) (q c : ι) :
    homogeneousSubmodule (R := R) (S := S) (TauCeti.Graded.shift 𝒜 c) ℬ q =
      homogeneousSubmodule 𝒜 ℬ (q - c) := by
  ext f
  simp only [mem_homogeneousSubmodule, isHomogeneous_shift_source_iff]

/-- Shifting both source and target gradings by the same amount `c` preserves the submodule of
degree-`q` homogeneous linear maps. -/
theorem homogeneousSubmodule_shift (𝒜 : ι → σM) (ℬ : ι → σN) (q c : ι) :
    homogeneousSubmodule (R := R) (S := S)
        (TauCeti.Graded.shift 𝒜 c) (TauCeti.Graded.shift ℬ c) q =
      homogeneousSubmodule 𝒜 ℬ q := by
  rw [homogeneousSubmodule_shift_target, homogeneousSubmodule_shift_source, add_sub_cancel_right]

/-- Shifting the source grading by `c` and the target grading by `d` translates the degree-`q`
homogeneous map submodule to degree `q + d - c`. -/
theorem homogeneousSubmodule_shift_source_target (𝒜 : ι → σM) (ℬ : ι → σN) (q c d : ι) :
    homogeneousSubmodule (R := R) (S := S)
        (TauCeti.Graded.shift 𝒜 c) (TauCeti.Graded.shift ℬ d) q =
      homogeneousSubmodule 𝒜 ℬ (q + d - c) := by
  rw [homogeneousSubmodule_shift_target, homogeneousSubmodule_shift_source]

end ShiftHomogeneousSubmodule

end LinearMap

namespace MultilinearMap

section ShiftHomogeneousSubmodule

variable {R : Type uR} {S : Type*} {ι : Type uι} {κ : Type uκ}
  {M : κ → Type uM} {N : Type uN} {σM : κ → Type*} {σN : Type*}
  [Semiring R] [AddCommGroup ι] [Fintype κ]
  [∀ i, AddCommMonoid (M i)] [AddCommMonoid N]
  [∀ i, Module R (M i)] [Module R N]
  [∀ i, SetLike (σM i) (M i)] [SetLike σN N]
  [Semiring S] [Module S N] [SMulCommClass R S N] [AddSubmonoidClass σN N] [SMulMemClass σN S N]

/-- Shifting input gradings by `c i` and target grading by `r` translates the degree-`q`
homogeneous multilinear map submodule to degree `q + r - ∑ i, c i`. -/
theorem homogeneousSubmodule_shift (𝒜 : (i : κ) → ι → σM i) (ℬ : ι → σN) (q r : ι)
    (c : κ → ι) :
    homogeneousSubmodule (R := R) (S := S) (fun i ↦ TauCeti.Graded.shift (𝒜 i) (c i))
        (TauCeti.Graded.shift ℬ r) q =
      homogeneousSubmodule 𝒜 ℬ (q + r - ∑ i, c i) := by
  ext f
  simp only [mem_homogeneousSubmodule, isHomogeneous_shift_iff]

/-- Shifting every input grading and the target grading by `c` translates the degree-`q`
homogeneous multilinear map submodule to degree `q + c - Fintype.card κ • c`. -/
theorem homogeneousSubmodule_shift_const (𝒜 : (i : κ) → ι → σM i) (ℬ : ι → σN) (q c : ι) :
    homogeneousSubmodule (R := R) (S := S) (fun i ↦ TauCeti.Graded.shift (𝒜 i) c)
        (TauCeti.Graded.shift ℬ c) q =
      homogeneousSubmodule 𝒜 ℬ (q + c - Fintype.card κ • c) := by
  rw [homogeneousSubmodule_shift]
  simp only [Finset.sum_const, Finset.card_univ]

end ShiftHomogeneousSubmodule

end MultilinearMap

namespace TauCeti.Graded

section ExtendByZeroLattice

/-- In nonnegative integer degrees `0 ≤ d`, `extendByZero 𝒜 d` evaluates to `𝒜 d.toNat`. -/
theorem extendByZero_of_nonneg {α : Type*} [Bot α] (𝒜 : ℕ → α) {d : ℤ} (hd : 0 ≤ d) :
    extendByZero 𝒜 d = 𝒜 d.toNat := by
  conv_lhs => rw [← Int.toNat_of_nonneg hd]
  exact extendByZero_natCast 𝒜 d.toNat

/-- Explicit piecewise formula for `extendByZero 𝒜 d` across all integers `d : ℤ`. -/
theorem extendByZero_apply {α : Type*} [Bot α] (𝒜 : ℕ → α) (d : ℤ) :
    extendByZero 𝒜 d = if 0 ≤ d then 𝒜 d.toNat else ⊥ := by
  split_ifs with hd
  · exact extendByZero_of_nonneg 𝒜 hd
  · exact extendByZero_of_neg 𝒜 (lt_of_not_ge hd)

/-- Extending the identically `⊥` family by zero yields the identically `⊥` integer-indexed
family. -/
@[simp]
theorem extendByZero_bot {α : Type*} [Bot α] :
    extendByZero (⊥ : ℕ → α) = ⊥ := by
  funext d
  rw [extendByZero_apply]
  split_ifs <;> rfl

/-- Extending `ℕ`-indexed families by `⊥` in negative degrees is monotone. -/
theorem extendByZero_mono {α : Type*} [Preorder α] [OrderBot α] :
    Monotone (extendByZero (α := α)) := by
  intro 𝒜 ℬ h d
  rcases lt_or_ge d 0 with hd | hd
  · simp only [extendByZero_of_neg _ hd, le_refl]
  · rw [extendByZero_of_nonneg 𝒜 hd, extendByZero_of_nonneg ℬ hd]
    exact h d.toNat

/-- In a complete lattice, the supremum of `extendByZero 𝒜` over `ℤ` equals the supremum of `𝒜`
over `ℕ`. -/
@[simp]
theorem iSup_extendByZero {α : Type*} [CompleteLattice α] (𝒜 : ℕ → α) :
    (⨆ d : ℤ, extendByZero 𝒜 d) = ⨆ n : ℕ, 𝒜 n := by
  apply le_antisymm
  · refine iSup_le fun d ↦ ?_
    rcases lt_or_ge d 0 with hd | hd
    · rw [extendByZero_of_neg 𝒜 hd]
      exact bot_le
    · rw [extendByZero_of_nonneg 𝒜 hd]
      exact le_iSup 𝒜 d.toNat
  · refine iSup_le fun n ↦ ?_
    rw [← extendByZero_natCast 𝒜 n]
    exact le_iSup (extendByZero 𝒜) (n : ℤ)

/-- In a complete lattice, `extendByZero 𝒜` is `iSupIndep` if and only if `𝒜` is `iSupIndep`. -/
@[simp]
theorem iSupIndep_extendByZero_iff {α : Type*} [CompleteLattice α] {𝒜 : ℕ → α} :
    iSupIndep (extendByZero 𝒜) ↔ iSupIndep 𝒜 := by
  rw [iSupIndep_def, iSupIndep_def]
  refine ⟨fun h n ↦ ?_, fun h d ↦ ?_⟩
  · have hn := h (n : ℤ)
    rw [extendByZero_natCast] at hn
    refine hn.mono_right (iSup₂_le fun m hm ↦ ?_)
    exact le_iSup₂_of_le (m : ℤ) (Nat.cast_injective.ne hm) (extendByZero_natCast 𝒜 m).ge
  · rcases lt_or_ge d 0 with hd | hd
    · rw [extendByZero_of_neg 𝒜 hd]
      exact disjoint_bot_left
    · lift d to ℕ using hd
      rw [extendByZero_natCast]
      refine (h d).mono_right (iSup₂_le fun e he ↦ ?_)
      rcases lt_or_ge e 0 with he0 | he0
      · rw [extendByZero_of_neg 𝒜 he0]
        exact bot_le
      · lift e to ℕ using he0
        rw [extendByZero_natCast]
        exact le_iSup₂_of_le e (fun hed ↦ he (congrArg Nat.cast hed)) le_rfl

end ExtendByZeroLattice

section ExtendByZeroDecomposition

variable {R : Type uR} {M : Type uM} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The canonical `DirectSum.Decomposition` on `extendByZero 𝒜` induced by a decomposition of an
`ℕ`-indexed submodule family `𝒜`. -/
@[instance_reducible]
noncomputable def decompositionExtendByZero (𝒜 : ℕ → Submodule R M) [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (extendByZero 𝒜) :=
  (isInternal_extendByZero_iff.mpr (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition

/-- Definition of `TauCeti.Graded.decompositionExtendByZero` via `chooseDecomposition`. -/
theorem decompositionExtendByZero_def (𝒜 : ℕ → Submodule R M) [DirectSum.Decomposition 𝒜] :
    decompositionExtendByZero 𝒜 =
      (isInternal_extendByZero_iff.mpr
        (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition :=
  (rfl)

/-- In nonnegative degree `(n : ℤ)`, the homogeneous projection for `extendByZero 𝒜` agrees with
the degree-`n` projection for `𝒜`. -/
@[simp]
theorem coe_decompose_extendByZero_natCast (𝒜 : ℕ → Submodule R M) [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition (extendByZero 𝒜)] (x : M) (n : ℕ) :
    (DirectSum.decompose (extendByZero 𝒜) x (n : ℤ) : M) = (DirectSum.decompose 𝒜 x n : M) :=
  (DirectSum.map_decompose_shift 𝒜 (extendByZero 𝒜) (AddMonoidHom.id M) Nat.cast
    Nat.cast_injective (fun m y hy ↦ by rwa [extendByZero_natCast]) n x).symm

/-- In negative degree `d < 0`, the homogeneous projection for `extendByZero 𝒜` vanishes. -/
theorem coe_decompose_extendByZero_of_neg (𝒜 : ℕ → Submodule R M)
    [DirectSum.Decomposition (extendByZero 𝒜)] {d : ℤ} (hd : d < 0) (x : M) :
    (DirectSum.decompose (extendByZero 𝒜) x d : M) = 0 :=
  (Submodule.eq_bot_iff _).mp (extendByZero_of_neg 𝒜 hd) _
    (DirectSum.decompose (extendByZero 𝒜) x d).property

/-- A zero-containing set-like subobject `U` of `M` is homogeneous for `extendByZero 𝒜` if and
only if it is homogeneous for `𝒜`. -/
@[simp]
theorem isHomogeneous_submodule_extendByZero_iff {P : Type*} [SetLike P M] [ZeroMemClass P M]
    (𝒜 : ℕ → Submodule R M) [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition (extendByZero 𝒜)] (U : P) :
    DirectSum.SetLike.IsHomogeneous (extendByZero 𝒜) U ↔ DirectSum.SetLike.IsHomogeneous 𝒜 U := by
  refine ⟨fun h n m hm ↦ ?_, fun h d m hm ↦ ?_⟩
  · rw [← coe_decompose_extendByZero_natCast]
    exact h (n : ℤ) hm
  · rcases lt_or_ge d 0 with hd | hd
    · rw [coe_decompose_extendByZero_of_neg 𝒜 hd]
      exact zero_mem U
    · lift d to ℕ using hd
      rw [coe_decompose_extendByZero_natCast]
      exact h d hm

end ExtendByZeroDecomposition

end TauCeti.Graded

namespace LinearMap

section ExtendByZeroHomogeneous

variable {R : Type uR} {M : Type uM} {N : Type uN}
  [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Characterization of degree-`d` homogeneity for `f : M →ₗ[R] N` between `extendByZero`
gradings at an arbitrary signed integer degree `d : ℤ`: `f` annihilates every piece `𝒜 n` with
`(n : ℤ) + d < 0` and maps every piece `𝒜 n` with `0 ≤ (n : ℤ) + d` into `ℬ ((n : ℤ) + d).toNat`.
-/
theorem isHomogeneous_extendByZero_iff {f : M →ₗ[R] N} {𝒜 : ℕ → Submodule R M}
    {ℬ : ℕ → Submodule R N} {d : ℤ} :
    IsHomogeneous f (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero ℬ) d ↔
      (∀ n : ℕ, (n : ℤ) + d < 0 → ∀ x ∈ 𝒜 n, f x = 0) ∧
        (∀ n : ℕ, 0 ≤ (n : ℤ) + d → ∀ x ∈ 𝒜 n, f x ∈ ℬ ((n : ℤ) + d).toNat) := by
  rw [isHomogeneous_def]
  refine ⟨fun hf ↦ ⟨fun n hneg x hx ↦ ?_, fun n hnonneg x hx ↦ ?_⟩, fun ⟨hneg, hnonneg⟩ p x hx ↦ ?_⟩
  · have hfx := hf (n : ℤ) x (by rwa [TauCeti.Graded.extendByZero_natCast])
    rwa [TauCeti.Graded.extendByZero_of_neg ℬ hneg, Submodule.mem_bot] at hfx
  · have hfx := hf (n : ℤ) x (by rwa [TauCeti.Graded.extendByZero_natCast])
    rwa [TauCeti.Graded.extendByZero_of_nonneg ℬ hnonneg] at hfx
  · rcases lt_or_ge p 0 with hp | hp
    · rw [TauCeti.Graded.extendByZero_of_neg 𝒜 hp, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    · lift p to ℕ using hp
      rw [TauCeti.Graded.extendByZero_natCast] at hx
      rcases lt_or_ge ((p : ℤ) + d) 0 with hpd | hpd
      · rw [hneg p hpd x hx]
        exact Submodule.zero_mem _
      · rw [TauCeti.Graded.extendByZero_of_nonneg ℬ hpd]
        exact hnonneg p hpd x hx

/-- For a nonnegative degree `q : ℕ`, homogeneity of degree `(q : ℤ)` between `extendByZero`
gradings is equivalent to homogeneity of degree `q` between the original `ℕ`-gradings. -/
@[simp]
theorem isHomogeneous_extendByZero_natCast_iff {f : M →ₗ[R] N} {𝒜 : ℕ → Submodule R M}
    {ℬ : ℕ → Submodule R N} {q : ℕ} :
    IsHomogeneous f (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero ℬ) (q : ℤ) ↔
      IsHomogeneous f 𝒜 ℬ q := by
  rw [isHomogeneous_extendByZero_iff, isHomogeneous_def]
  refine ⟨fun ⟨_, hnonneg⟩ n x hx ↦ ?_, fun hf ↦ ⟨fun n hlt ↦ absurd hlt (by omega), ?_⟩⟩
  · have hq : 0 ≤ (n : ℤ) + (q : ℤ) := by omega
    have htoNat : ((n : ℤ) + (q : ℤ)).toNat = n + q := by omega
    simpa only [htoNat] using hnonneg n hq x hx
  · intro n _ x hx
    have htoNat : ((n : ℤ) + (q : ℤ)).toNat = n + q := by omega
    rw [htoNat]
    exact hf n x hx

/-- For a nonnegative degree `q : ℕ`, the submodule of degree-`(q : ℤ)` homogeneous linear maps
between `extendByZero` gradings equals the submodule of degree-`q` homogeneous linear maps. -/
@[simp]
theorem homogeneousSubmodule_extendByZero_natCast {S : Type*} [Semiring S] [Module S N]
    [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (𝒜 : ℕ → Submodule R M) (ℬ : ℕ → Submodule R N) (q : ℕ) :
    homogeneousSubmodule (R := R) (S := S)
        (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero ℬ) (q : ℤ) =
      homogeneousSubmodule 𝒜 ℬ q := by
  ext f
  simp only [mem_homogeneousSubmodule, isHomogeneous_extendByZero_natCast_iff]

/-- A linear map has signed degree `-1` between `extendByZero` gradings (e.g., a chain-complex
differential on an `ℕ`-graded module) if and only if it vanishes on degree `0` and maps `𝒜 (n + 1)`
into `ℬ n` for every `n : ℕ`. -/
theorem isHomogeneous_extendByZero_neg_one_iff {f : M →ₗ[R] N} {𝒜 : ℕ → Submodule R M}
    {ℬ : ℕ → Submodule R N} :
    IsHomogeneous f (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero ℬ) (-1) ↔
      (∀ x ∈ 𝒜 0, f x = 0) ∧ (∀ n : ℕ, ∀ x ∈ 𝒜 (n + 1), f x ∈ ℬ n) := by
  rw [isHomogeneous_extendByZero_iff]
  refine ⟨fun ⟨hneg, hnonneg⟩ ↦ ⟨hneg 0 (by omega), fun n x hx ↦ ?_⟩,
    fun ⟨h0, hsucc⟩ ↦ ⟨fun n hn ↦ ?_, fun n hn x hx ↦ ?_⟩⟩
  · have hge : 0 ≤ ((n + 1 : ℕ) : ℤ) + (-1) := by omega
    have htoNat : (((n + 1 : ℕ) : ℤ) + (-1)).toNat = n := by omega
    simpa only [htoNat] using hnonneg (n + 1) hge x hx
  · obtain rfl : n = 0 := by omega
    exact h0
  · cases n with
    | zero => omega
    | succ m =>
      have htoNat : (((m + 1 : ℕ) : ℤ) + (-1)).toNat = m := by omega
      rw [htoNat]
      exact hsucc m x hx

end ExtendByZeroHomogeneous

end LinearMap

namespace MultilinearMap

section ExtendByZeroHomogeneous

variable {R : Type uR} {κ : Type uκ} {M : κ → Type uM} {N : Type uN}
  [Semiring R] [Fintype κ]
  [∀ i, AddCommMonoid (M i)] [AddCommMonoid N]
  [∀ i, Module R (M i)] [Module R N]

/-- For a nonnegative degree `q : ℕ`, homogeneity of degree `(q : ℤ)` for a multilinear map
between `extendByZero` gradings is equivalent to homogeneity of degree `q` between the original
`ℕ`-gradings. -/
@[simp]
theorem isHomogeneous_extendByZero_natCast_iff {f : MultilinearMap (RingHom.id R) M N}
    {𝒜 : ∀ i : κ, ℕ → Submodule R (M i)} {ℬ : ℕ → Submodule R N} {q : ℕ} :
    IsHomogeneous f (fun i ↦ TauCeti.Graded.extendByZero (𝒜 i))
        (TauCeti.Graded.extendByZero ℬ) (q : ℤ) ↔
      IsHomogeneous f 𝒜 ℬ q := by
  rw [isHomogeneous_def, isHomogeneous_def]
  refine ⟨fun hf d x hx ↦ ?_, fun hf d x hx ↦ ?_⟩
  · have hfx := hf (fun i ↦ (d i : ℤ)) x fun i ↦ by
      rw [TauCeti.Graded.extendByZero_natCast]
      exact hx i
    rwa [← Nat.cast_sum, ← Nat.cast_add, TauCeti.Graded.extendByZero_natCast] at hfx
  · classical
    by_cases hneg : ∃ i, d i < 0
    · obtain ⟨i, hi⟩ := hneg
      have hxi := hx i
      rw [TauCeti.Graded.extendByZero_of_neg (𝒜 i) hi, Submodule.mem_bot] at hxi
      rw [f.map_coord_zero i hxi]
      exact Submodule.zero_mem _
    · have hnonneg : ∀ i, 0 ≤ d i := fun i ↦ not_lt.mp (not_exists.mp hneg i)
      let e : κ → ℕ := fun i ↦ (d i).toNat
      have he : ∀ i, (e i : ℤ) = d i := fun i ↦ Int.toNat_of_nonneg (hnonneg i)
      have hxe : ∀ i, x i ∈ 𝒜 i (e i) := fun i ↦ by
        have hxi := hx i
        rwa [TauCeti.Graded.extendByZero_of_nonneg (𝒜 i) (hnonneg i)] at hxi
      have hsum : (((∑ i, e i) + q : ℕ) : ℤ) = (∑ i, d i) + (q : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sum]
        exact congrArg (· + (q : ℤ)) (Finset.sum_congr rfl fun i _ ↦ he i)
      rw [← hsum, TauCeti.Graded.extendByZero_natCast]
      exact hf e x hxe

/-- For a nonnegative degree `q : ℕ`, the submodule of degree-`(q : ℤ)` homogeneous multilinear
maps between `extendByZero` gradings equals the submodule of degree-`q` homogeneous multilinear
maps. -/
@[simp]
theorem homogeneousSubmodule_extendByZero_natCast {S : Type*} [Semiring S] [Module S N]
    [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (𝒜 : ∀ i : κ, ℕ → Submodule R (M i)) (ℬ : ℕ → Submodule R N) (q : ℕ) :
    homogeneousSubmodule (R := R) (S := S) (fun i ↦ TauCeti.Graded.extendByZero (𝒜 i))
        (TauCeti.Graded.extendByZero ℬ) (q : ℤ) =
      homogeneousSubmodule 𝒜 ℬ q := by
  ext f
  simp only [mem_homogeneousSubmodule, isHomogeneous_extendByZero_natCast_iff]

end ExtendByZeroHomogeneous

section KoszulSignCalculus

variable {R : Type uR} [Ring R]

/-- Moving a degree-zero operation past any prefix tuple produces Koszul sign `1`. -/
theorem koszulSign_zero_left {α : Type*} [Fintype α] (d : α → ℤ) :
    koszulSign (R := R) 0 d = 1 := by
  simp only [koszulSign_eq_negOnePowCast, zero_mul, TauCeti.negOnePowCast_zero]

/-- Moving any operation past a tuple of degree-zero inputs produces Koszul sign `1`. -/
theorem koszulSign_zero_right {α : Type*} [Fintype α] (q : ℤ) :
    koszulSign (R := R) q (0 : α → ℤ) = 1 := by
  simp only [koszulSign_eq_negOnePowCast, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
    TauCeti.negOnePowCast_zero]

/-- Every Koszul sign squares to `1` in the ground ring. -/
theorem koszulSign_mul_self {α : Type*} [Fintype α] (q : ℤ) (d : α → ℤ) :
    koszulSign (R := R) q d * koszulSign (R := R) q d = 1 := by
  simp only [koszulSign_eq_negOnePowCast, TauCeti.negOnePowCast_mul_self]

/-- Negating the operation degree preserves the Koszul sign. -/
theorem koszulSign_neg_left {α : Type*} [Fintype α] (q : ℤ) (d : α → ℤ) :
    koszulSign (R := R) (-q) d = koszulSign (R := R) q d := by
  simp only [koszulSign_eq_negOnePowCast, neg_mul, TauCeti.negOnePowCast_neg]

/-- Across a disjoint union of finite prefix index sets, the Koszul sign multiplies. -/
theorem koszulSign_sum_elim {α β : Type*} [Fintype α] [Fintype β] (q : ℤ)
    (d₁ : α → ℤ) (d₂ : β → ℤ) :
    koszulSign (R := R) q (Sum.elim d₁ d₂) =
      koszulSign (R := R) q d₁ * koszulSign (R := R) q d₂ := by
  simp only [koszulSign_eq_negOnePowCast, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_add, TauCeti.negOnePowCast_add]

end KoszulSignCalculus

section SignedOneSlotZero

variable {R : Type uR} [CommRing R]

/-- Inserting an operation of degree zero via `signedOneSlot` agrees with unsigned `oneSlot`
substitution regardless of the prefix degrees. -/
@[simp]
theorem signedOneSlot_zero_degree {M : Type uM} {N : Type uN} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {α β γ : Type*} [Fintype α]
    (d : α → ℤ) (f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N)
    (g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M) :
    signedOneSlot 0 d f g = f.oneSlot g := by
  ext x
  rw [signedOneSlot_apply, koszulSign_zero_left, one_smul, oneSlot_apply]

end SignedOneSlotZero

section SuspendLinearEquiv

variable {R : Type uR} [CommRing R]

/-- For a fixed degree sequence `d : ℕ → ℤ`, signed suspension `MultilinearMap.suspend d` is an
involutive `R`-linear automorphism of `MultilinearMap R M N`. -/
def suspendLinearEquiv {k : ℕ} {M : Fin k → Type uM} {N : Type uN}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
    (d : ℕ → ℤ) : MultilinearMap (RingHom.id R) M N ≃ₗ[R] MultilinearMap (RingHom.id R) M N where
  toFun := suspend d
  map_add' f g := by simp only [suspend_eq_smul, smul_add]
  map_smul' r f := by
    rw [RingHom.id_apply, suspend_eq_smul, suspend_eq_smul, smul_comm]
  invFun := suspend d
  left_inv := suspend_suspend d
  right_inv := suspend_suspend d

/-- Definitional characterization of `MultilinearMap.suspendLinearEquiv` by its underlying
`suspend` action on functions. -/
theorem suspendLinearEquiv_def {k : ℕ} {M : Fin k → Type uM} {N : Type uN}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
    (d : ℕ → ℤ) :
    (suspendLinearEquiv (R := R) (M := M) (N := N) d :
      MultilinearMap (RingHom.id R) M N → MultilinearMap (RingHom.id R) M N) = suspend d :=
  (rfl)

/-- Evaluating `suspendLinearEquiv d` on a multilinear map `f` applies `suspend d` to `f`. -/
@[simp, grind =]
theorem suspendLinearEquiv_apply {k : ℕ} {M : Fin k → Type uM} {N : Type uN}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
    (d : ℕ → ℤ) (f : MultilinearMap (RingHom.id R) M N) :
    suspendLinearEquiv d f = suspend d f :=
  (rfl)

/-- `suspendLinearEquiv d` is self-inverse (`symm` equals `suspendLinearEquiv d`). -/
@[simp]
theorem suspendLinearEquiv_symm {k : ℕ} {M : Fin k → Type uM} {N : Type uN}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
    (d : ℕ → ℤ) :
    (suspendLinearEquiv (R := R) (M := M) (N := N) d).symm = suspendLinearEquiv d :=
  (rfl)

end SuspendLinearEquiv

section SuspendHomogeneousSubmoduleEquiv

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommMonoid M] [Module R M]
  {σ : Type*} [SetLike σ M] [AddSubmonoidClass σ M] [SMulMemClass σ R M]

/-- Signed suspension `MultilinearMap.suspend d` restricts to an `R`-linear equivalence between the
submodule of arity-`k` operations homogeneous of degree `2 - (k : ℤ)` on `(M, 𝒜)` and the
submodule of arity-`k` operations homogeneous of degree `1` on the suspended grading
`(M, TauCeti.Graded.shift 𝒜 1)`. -/
def suspendHomogeneousSubmoduleEquiv (k : ℕ) (𝒜 : ℤ → σ) (d : ℕ → ℤ) :
    homogeneousSubmodule (R := R) (S := R) (fun _ : Fin k ↦ 𝒜) 𝒜 (2 - (k : ℤ)) ≃ₗ[R]
      homogeneousSubmodule (R := R) (S := R)
        (fun _ : Fin k ↦ TauCeti.Graded.shift 𝒜 1) (TauCeti.Graded.shift 𝒜 1) 1 where
  toFun f := ⟨suspend d f.val,
    mem_homogeneousSubmodule.mpr (mem_homogeneousSubmodule.mp f.property).suspend⟩
  map_add' f g := Subtype.ext ((suspendLinearEquiv d).map_add f.val g.val)
  map_smul' r f := Subtype.ext ((suspendLinearEquiv d).map_smul r f.val)
  invFun g := ⟨suspend d g.val,
    mem_homogeneousSubmodule.mpr ((isHomogeneous_suspend_iff (d := d)).mp (by
      simpa only [suspend_suspend] using mem_homogeneousSubmodule.mp g.property))⟩
  left_inv f := Subtype.ext (suspend_suspend d f.val)
  right_inv g := Subtype.ext (suspend_suspend d g.val)

/-- Definitional formula for `MultilinearMap.suspendHomogeneousSubmoduleEquiv` on subtype
values. -/
theorem suspendHomogeneousSubmoduleEquiv_def (k : ℕ) (𝒜 : ℤ → σ) (d : ℕ → ℤ)
    (f : homogeneousSubmodule (R := R) (S := R) (fun _ : Fin k ↦ 𝒜) 𝒜 (2 - (k : ℤ))) :
    suspendHomogeneousSubmoduleEquiv k 𝒜 d f =
      ⟨suspend d f.val,
        mem_homogeneousSubmodule.mpr (mem_homogeneousSubmodule.mp f.property).suspend⟩ :=
  (rfl)

/-- Evaluating `suspendHomogeneousSubmoduleEquiv k 𝒜 d` on `f` coerces to `MultilinearMap.suspend d`
applied to `f.val`. -/
@[simp, grind =]
theorem coe_suspendHomogeneousSubmoduleEquiv_apply (k : ℕ) (𝒜 : ℤ → σ) (d : ℕ → ℤ)
    (f : homogeneousSubmodule (R := R) (S := R) (fun _ : Fin k ↦ 𝒜) 𝒜 (2 - (k : ℤ))) :
    (suspendHomogeneousSubmoduleEquiv k 𝒜 d f : MultilinearMap (RingHom.id R)
      (fun _ : Fin k ↦ M) M) =
      suspend d f.val :=
  (rfl)

/-- Evaluating `(suspendHomogeneousSubmoduleEquiv k 𝒜 d).symm` on `g` coerces to
`MultilinearMap.suspend d` applied to `g.val`. -/
@[simp, grind =]
theorem coe_suspendHomogeneousSubmoduleEquiv_symm_apply (k : ℕ) (𝒜 : ℤ → σ) (d : ℕ → ℤ)
    (g : homogeneousSubmodule (R := R) (S := R)
      (fun _ : Fin k ↦ TauCeti.Graded.shift 𝒜 1) (TauCeti.Graded.shift 𝒜 1) 1) :
    ((suspendHomogeneousSubmoduleEquiv k 𝒜 d).symm g : MultilinearMap (RingHom.id R)
      (fun _ : Fin k ↦ M) M) =
      suspend d g.val :=
  (rfl)

end SuspendHomogeneousSubmoduleEquiv

end MultilinearMap

section Witnesses

namespace MultilinearMap

/-- Over `ℤ`, there exist an operation degree `q` and a binary prefix degree tuple `d : Fin 2 → ℤ`
whose Koszul sign is `-1` (and hence distinct from `1`). -/
theorem exists_koszulSign_eq_neg_one_int :
    ∃ (q : ℤ) (d : Fin 2 → ℤ),
      koszulSign (R := ℤ) q d = -1 ∧ koszulSign (R := ℤ) q d ≠ 1 := by
  refine ⟨1, ![1, 0], ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- Over `ℤ`, there exist a nonzero operation degree `q` and a binary prefix tuple `d : Fin 2 → ℤ`
with every entry nonzero whose Koszul sign nevertheless equals `1`. -/
theorem exists_koszulSign_eq_one_of_ne_zero_int :
    ∃ (q : ℤ) (d : Fin 2 → ℤ),
      q ≠ 0 ∧ (∀ i, d i ≠ 0) ∧ koszulSign (R := ℤ) q d = 1 := by
  refine ⟨1, ![1, 1], one_ne_zero, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rw [koszulSign_eq_negOnePowCast, Fin.sum_univ_two]
    exact TauCeti.negOnePowCast_two_mul 1

end MultilinearMap

namespace LinearMap

private def twoStepNatGradingIntProd : ℕ → Submodule ℤ (ℤ × ℤ)
  | 0 => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  | 1 => LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
  | _ + 2 => ⊥

/-- On `ℤ × ℤ` graded in degrees `0` and `1` by its two coordinate summands, there exists a
nonzero `ℤ`-linear map that is homogeneous of signed degree `-1` with respect to `extendByZero`. -/
theorem exists_isHomogeneous_extendByZero_neg_one_prod_int :
    ∃ (𝒜 : ℕ → Submodule ℤ (ℤ × ℤ)) (f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)),
      f ≠ 0 ∧
        IsHomogeneous f (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero 𝒜) (-1) := by
  refine ⟨twoStepNatGradingIntProd,
    (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ), ?_, ?_⟩
  · intro hzero
    have hval := LinearMap.congr_fun hzero (0, 1)
    exact one_ne_zero (congrArg Prod.fst hval)
  · rw [isHomogeneous_extendByZero_neg_one_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rfl
    · intro n x hx
      cases n with
      | zero =>
        rcases hx with ⟨b, rfl⟩
        exact ⟨b, rfl⟩
      | succ m =>
        rw [show twoStepNatGradingIntProd (m + 2) = ⊥ from rfl, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _

/-- On `ℤ × ℤ` with a nontrivial degree-`0` piece, the identity map is homogeneous of degree `0`
under `extendByZero` but not homogeneous of signed degree `-1`. -/
theorem exists_not_isHomogeneous_extendByZero_neg_one_prod_int :
    ∃ (𝒜 : ℕ → Submodule ℤ (ℤ × ℤ)) (f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)),
      IsHomogeneous f (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero 𝒜) (0 : ℕ) ∧
        ¬ IsHomogeneous f
            (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero 𝒜) (-1) := by
  refine ⟨twoStepNatGradingIntProd, LinearMap.id, ?_, ?_⟩
  · rw [isHomogeneous_extendByZero_natCast_iff]
    exact isHomogeneous_id twoStepNatGradingIntProd
  · rw [isHomogeneous_extendByZero_neg_one_iff]
    rintro ⟨h0, _⟩
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ twoStepNatGradingIntProd 0 := ⟨1, rfl⟩
    exact one_ne_zero (congrArg Prod.fst (h0 (1, 0) hmem))

end LinearMap

end Witnesses
