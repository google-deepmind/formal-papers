module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Slice Rank, Partition Rank, Mode Flattenings, and Diagonal Array Tensors

This module develops the foundational complexity hierarchy for multi-way indexed array tensors
`T : ((j : ι) → X j) → R` (and homogeneous tensors `(ι → B) → R`) over commutative semirings and
fields:

- **Coordinate insertion (`PaperLib.Function.insertCoord`)**: insertion of a single coordinate
  `xi : X i` into a complementary tuple `xrest : (j : {j : ι // j ≠ i}) → X j.1` without
  `[DecidableEq ι]` in public signatures, with evaluation, restriction, and `Function.update`
  compatibility lemmas.
- **Mode slices and slice rank (`PaperLib.Function.IsModeSlice`, `PaperLib.Function.IsSlice`,
  `PaperLib.Function.HasSliceRankLe`, `PaperLib.Function.sliceRank`)**: mode-`i` slice
  factorizations `T x = f (x i) * g (fun j ↦ x j.1)`, finite slice decompositions, attainment on
  finite domains, subadditivity, scalar invariance, and pullback monotonicity.
- **Partition-rank-one tensors and partition rank (`PaperLib.Function.IsPartitionRankOneWRT`,
  `PaperLib.Function.IsPartitionRankOne`, `PaperLib.Function.HasPartitionRankLe`,
  `PaperLib.Function.partitionRank`)**: factorizations across nontrivial set partitions `π ≠ ⊤` in
  `Setoid ι`, equivalence with two-block bipartitions `A` and `Aᶜ`
  (`PaperLib.Function.isPartitionRankOne_iff_bipartition`), the bound
  `partitionRank T ≤ sliceRank T` for `2 ≤ Fintype.card ι`, subadditivity, nonzero scalar
  invariance over a field, and coordinate-pullback monotonicity.
- **Mode flattening matrix and flattening rank (`PaperLib.Function.flatteningMatrix`,
  `PaperLib.Function.coordLine`, `PaperLib.Function.modeFlatteningRank`)**: the matrix
  `(xi, xrest) ↦ T (insertCoord i xi xrest)` and coordinate fibers
  `b ↦ T (insertCoord i b (fun j ↦ a j.1))`, equality of `modeFlatteningRank i T` with `finrank`
  of the span of coordinate fibers and with minimal mode-`i` slice decompositions, pullback
  monotonicity, positivity on nonzero tensors, and the hierarchy
  `partitionRank T ≤ sliceRank T ≤ modeFlatteningRank i T`.
- **Diagonal and semi-diagonal tensors (`PaperLib.Function.IsDiagonalTensor`,
  `PaperLib.Function.IsSemiDiagonal`)**: stability under injective domain pullbacks and nonzero
  scalar multiples, implication from diagonal to semi-diagonal on `[Nontrivial ι]`, and concrete
  benchmark witnesses on `(Fin 3 → Fin 2) → ℚ`.

## Main declarations

- `PaperLib.Function.insertCoord`, `PaperLib.Function.insertCoord_self`,
  `PaperLib.Function.insertCoord_of_ne`, `PaperLib.Function.insertCoord_restrict_self`,
  `PaperLib.Function.update_eq_insertCoord`.
- `PaperLib.Function.IsModeSlice`, `PaperLib.Function.IsSlice`,
  `PaperLib.Function.HasSliceRankLe`, `PaperLib.Function.sliceRank`,
  `PaperLib.Function.exists_hasSliceRankLe`, `PaperLib.Function.sliceRank_le_iff`,
  `PaperLib.Function.sliceRank_add_le`.
- `PaperLib.Function.IsPartitionRankOneWRT`, `PaperLib.Function.IsPartitionRankOne`,
  `PaperLib.Function.isPartitionRankOne_iff_bipartition`,
  `PaperLib.Function.HasPartitionRankLe`, `PaperLib.Function.partitionRank`,
  `PaperLib.Function.partitionRank_le_iff`, `PaperLib.Function.partitionRank_le_sliceRank`,
  `PaperLib.Function.partitionRank_add_le`, `PaperLib.Function.partitionRank_sum_le`,
  `PaperLib.Function.partitionRank_smul_eq`, `PaperLib.Function.partitionRank_comp_le`.
- `PaperLib.Function.flatteningMatrix`, `PaperLib.Function.coordLine`,
  `PaperLib.Function.modeFlatteningRank`,
  `PaperLib.Function.modeFlatteningRank_eq_finrank_span_coordLine`,
  `PaperLib.Function.modeFlatteningRank_le_iff_exists_sum_mul`,
  `PaperLib.Function.modeFlatteningRank_comp_le`,
  `PaperLib.Function.one_le_modeFlatteningRank_of_ne_zero`,
  `PaperLib.Function.sliceRank_le_modeFlatteningRank`,
  `PaperLib.Function.partitionRank_le_modeFlatteningRank`.
- `PaperLib.Function.IsDiagonalTensor`, `PaperLib.Function.IsSemiDiagonal`,
  `PaperLib.Function.IsDiagonalTensor.isSemiDiagonal`, `PaperLib.Function.diagWitness32`,
  `PaperLib.Function.singleDiagWitness32`, `PaperLib.Function.constOneWitness32`.

## References

* Ayşegül Kula, Mohamed Omar, Jonah Stockwell, Mckinley Xie, *Multiple Distance Ramsey Bounds
  For Graphs in Euclidean Spaces*, arXiv:2608.05860 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Function

/-! ### 1. Coordinate Insertion -/

section InsertCoord

variable {ι : Type*} {X : ι → Type*}

/-- Insert a single coordinate `xi : X i` at mode `i : ι` into a complementary tuple
`xrest : (j : {j : ι // j ≠ i}) → X j.1` to form a full tuple `(j : ι) → X j`. -/
noncomputable def insertCoord (i : ι) (xi : X i)
    (xrest : (j : {j : ι // j ≠ i}) → X j.val) (j : ι) : X j := by
  classical
  exact if h : j = i then h ▸ xi else xrest ⟨j, h⟩

@[simp, grind =]
theorem insertCoord_self (i : ι) (xi : X i) (xrest : (j : {j : ι // j ≠ i}) → X j.val) :
    insertCoord i xi xrest i = xi := by
  classical
  simp [insertCoord]

@[simp, grind =]
theorem insertCoord_of_ne (i : ι) (xi : X i) (xrest : (j : {j : ι // j ≠ i}) → X j.val)
    {j : ι} (h : j ≠ i) :
    insertCoord i xi xrest j = xrest ⟨j, h⟩ := by
  classical
  simp [insertCoord, h]

theorem restrict_insertCoord (i : ι) (xi : X i) (xrest : (j : {j : ι // j ≠ i}) → X j.val) :
    (fun j : {j : ι // j ≠ i} ↦ insertCoord i xi xrest j.val) = xrest := by
  ext ⟨j, hj⟩
  simp [hj]

/-- Inserting `x i` into the restriction of `x` away from `i` recovers `x`. -/
@[simp]
theorem insertCoord_restrict_self (i : ι) (x : (j : ι) → X j) :
    insertCoord i (x i) (fun j ↦ x j.val) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Under `[DecidableEq ι]`, `Function.update x i xi` coincides with `insertCoord` applied to the
restriction of `x` away from `i`. -/
theorem update_eq_insertCoord [DecidableEq ι] (x : (j : ι) → X j) (i : ι) (xi : X i) :
    Function.update x i xi = insertCoord i xi (fun j ↦ x j.val) := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

end InsertCoord

/-! ### 2. Mode Slices and Slice Rank -/

section SliceRankDefs

variable {ι : Type*} {X : ι → Type*} {R : Type*} [CommSemiring R]

/-- An array tensor `T : ((j : ι) → X j) → R` is a *mode-`i` slice* if it factors as a function of
`x i` times a function of the remaining coordinates `fun j : {j : ι // j ≠ i} ↦ x j.1`. -/
@[expose]
def IsModeSlice (i : ι) (T : ((j : ι) → X j) → R) : Prop :=
  ∃ (f : X i → R) (g : ((j : {j : ι // j ≠ i}) → X j.val) → R),
    ∀ x, T x = f (x i) * g (fun j ↦ x j.val)

theorem isModeSlice_def (i : ι) (T : ((j : ι) → X j) → R) :
    IsModeSlice i T =
      ∃ (f : X i → R) (g : ((j : {j : ι // j ≠ i}) → X j.val) → R),
        ∀ x, T x = f (x i) * g (fun j ↦ x j.val) :=
  rfl

@[grind =]
theorem isModeSlice_iff {i : ι} {T : ((j : ι) → X j) → R} :
    IsModeSlice i T ↔
      ∃ (f : X i → R) (g : ((j : {j : ι // j ≠ i}) → X j.val) → R),
        ∀ x, T x = f (x i) * g (fun j ↦ x j.val) :=
  Iff.rfl

/-- An array tensor `T : ((j : ι) → X j) → R` is a *slice* if it is a mode-`i` slice for some mode
`i : ι`. -/
@[expose]
def IsSlice (T : ((j : ι) → X j) → R) : Prop :=
  ∃ i : ι, IsModeSlice i T

theorem isSlice_def (T : ((j : ι) → X j) → R) :
    IsSlice T = ∃ i : ι, IsModeSlice i T :=
  rfl

@[grind =]
theorem isSlice_iff {T : ((j : ι) → X j) → R} :
    IsSlice T ↔ ∃ i : ι, IsModeSlice i T :=
  Iff.rfl

/-- Every mode-`i` slice is a slice. -/
theorem IsModeSlice.isSlice {i : ι} {T : ((j : ι) → X j) → R} (h : IsModeSlice i T) :
    IsSlice T :=
  ⟨i, h⟩

/-- An array tensor `T` has *slice rank at most `r`* if it decomposes as a finite sum of `m ≤ r`
slices. -/
@[expose]
def HasSliceRankLe (T : ((j : ι) → X j) → R) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → ((j : ι) → X j) → R),
    m ≤ r ∧ (∀ a, IsSlice (S a)) ∧ T = ∑ a, S a

theorem hasSliceRankLe_def (T : ((j : ι) → X j) → R) (r : ℕ) :
    HasSliceRankLe T r =
      ∃ (m : ℕ) (S : Fin m → ((j : ι) → X j) → R),
        m ≤ r ∧ (∀ a, IsSlice (S a)) ∧ T = ∑ a, S a :=
  rfl

/-- The *slice rank* of an array tensor `T : ((j : ι) → X j) → R` is the infimum of all `r : ℕ`
such that `HasSliceRankLe T r`. -/
noncomputable def sliceRank (T : ((j : ι) → X j) → R) : ℕ :=
  sInf {r : ℕ | HasSliceRankLe T r}

theorem sliceRank_def (T : ((j : ι) → X j) → R) :
    sliceRank T = sInf {r : ℕ | HasSliceRankLe T r} := by
  rfl

/-- A tensor has slice rank at most `0` if and only if it is the zero tensor. -/
@[simp]
theorem hasSliceRankLe_zero_iff {T : ((j : ι) → X j) → R} :
    HasSliceRankLe T 0 ↔ T = 0 := by
  constructor
  · rintro ⟨m, S, hm, -, rfl⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  · rintro rfl
    exact ⟨0, Fin.elim0, le_rfl, fun a ↦ a.elim0, by simp⟩

/-- The slice rank of the zero tensor is `0`. -/
@[simp]
theorem sliceRank_zero : sliceRank (0 : ((j : ι) → X j) → R) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasSliceRankLe_zero_iff.mpr rfl))

/-- Every slice has slice rank at most `1`. -/
theorem IsSlice.hasSliceRankLe_one {T : ((j : ι) → X j) → R} (h : IsSlice T) :
    HasSliceRankLe T 1 :=
  ⟨1, fun _ ↦ T, le_rfl, fun _ ↦ h, by simp⟩

/-- Every mode-`i` slice has slice rank at most `1`. -/
theorem IsModeSlice.hasSliceRankLe_one {i : ι} {T : ((j : ι) → X j) → R} (h : IsModeSlice i T) :
    HasSliceRankLe T 1 :=
  h.isSlice.hasSliceRankLe_one

/-- Monotonicity of `HasSliceRankLe` in the rank bound. -/
theorem HasSliceRankLe.mono {T : ((j : ι) → X j) → R} {r₁ r₂ : ℕ}
    (h : HasSliceRankLe T r₁) (hle : r₁ ≤ r₂) : HasSliceRankLe T r₂ := by
  rcases h with ⟨m, S, hm, hS, hT⟩
  exact ⟨m, S, hm.trans hle, hS, hT⟩

/-- Any witness to `HasSliceRankLe T r` bounds `sliceRank T` from above by `r`. -/
theorem HasSliceRankLe.sliceRank_le {T : ((j : ι) → X j) → R} {r : ℕ}
    (h : HasSliceRankLe T r) : sliceRank T ≤ r :=
  Nat.sInf_le h

/-- Subadditivity of `HasSliceRankLe` under pointwise addition of tensors. -/
theorem HasSliceRankLe.add {T₁ T₂ : ((j : ι) → X j) → R} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLe T₁ r₁) (h₂ : HasSliceRankLe T₂ r₂) :
    HasSliceRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨m₁, S₁, hm₁, hS₁, rfl⟩
  rcases h₂ with ⟨m₂, S₂, hm₂, hS₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases S₁ S₂, Nat.add_le_add hm₁ hm₂, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simpa using hS₁ i
    · simpa using hS₂ j
  · simp [Fin.sum_univ_add]

/-- Subadditivity of `HasSliceRankLe` over finite sums. -/
theorem hasSliceRankLe_sum {α : Type*} (s : Finset α)
    {T : α → ((j : ι) → X j) → R} {r : α → ℕ}
    (h : ∀ a ∈ s, HasSliceRankLe (T a) (r a)) :
    HasSliceRankLe (∑ a ∈ s, T a) (∑ a ∈ s, r a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Precomposition with coordinate maps preserves `IsModeSlice`. -/
theorem IsModeSlice.comp {Y : ι → Type*} {i : ι} {T : ((j : ι) → X j) → R}
    (h : IsModeSlice i T) (φ : (j : ι) → Y j → X j) :
    IsModeSlice i (fun y ↦ T (fun j ↦ φ j (y j))) := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨fun yi ↦ f (φ i yi), fun yrest ↦ g (fun j ↦ φ j.val (yrest j)), fun y ↦ hfg _⟩

/-- Precomposition with coordinate maps preserves `IsSlice`. -/
theorem IsSlice.comp {Y : ι → Type*} {T : ((j : ι) → X j) → R}
    (h : IsSlice T) (φ : (j : ι) → Y j → X j) :
    IsSlice (fun y ↦ T (fun j ↦ φ j (y j))) := by
  rcases h with ⟨i, hi⟩
  exact ⟨i, hi.comp φ⟩

/-- Precomposition with coordinate maps preserves `HasSliceRankLe`. -/
theorem HasSliceRankLe.comp {Y : ι → Type*} {T : ((j : ι) → X j) → R} {r : ℕ}
    (h : HasSliceRankLe T r) (φ : (j : ι) → Y j → X j) :
    HasSliceRankLe (fun y ↦ T (fun j ↦ φ j (y j))) r := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  refine ⟨m, fun a y ↦ S a (fun j ↦ φ j (y j)), hm, fun a ↦ (hS a).comp φ, ?_⟩
  ext y
  simp

end SliceRankDefs

section SliceRankFinite

variable {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*} [∀ j, Finite (X j)]
  {R : Type*} [CommSemiring R]

/-- On a finite nonempty mode set with finite coordinate sets, every tensor admits a finite slice
decomposition. -/
theorem exists_hasSliceRankLe (T : ((j : ι) → X j) → R) : ∃ r, HasSliceRankLe T r := by
  classical
  let _ : Fintype ((j : ι) → X j) := Fintype.ofFinite _
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let E : ((j : ι) → X j) → ((j : ι) → X j) → R := fun y x ↦ if x = y then T y else 0
  have hE : ∀ y : (j : ι) → X j, HasSliceRankLe (E y) 1 := by
    intro y
    refine IsModeSlice.hasSliceRankLe_one (i := i₀) ⟨fun u ↦ if u = y i₀ then T y else 0,
      fun w ↦ if w = (fun j : {j : ι // j ≠ i₀} ↦ y j.val) then 1 else 0, fun x ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp [E]
    · simp only [E, hxy, ↓reduceIte]
      by_cases hxi : x i₀ = y i₀
      · have hw : (fun j : {j : ι // j ≠ i₀} ↦ x j.val) ≠
            (fun j : {j : ι // j ≠ i₀} ↦ y j.val) := by
          intro hEq
          apply hxy
          ext j
          by_cases hj : j = i₀
          · exact hj ▸ hxi
          · exact congr_fun hEq ⟨j, hj⟩
        simp [hxi, hw]
      · simp [hxi]
  have hsum : T = ∑ y : (j : ι) → X j, E y := by ext x; simp [E]
  exact ⟨∑ _ : (j : ι) → X j, 1, hsum ▸ hasSliceRankLe_sum Finset.univ fun y _ ↦ hE y⟩

/-- On a finite nonempty mode set with finite coordinate sets, `sliceRank T ≤ r` holds if and only
if `HasSliceRankLe T r`. -/
theorem sliceRank_le_iff {T : ((j : ι) → X j) → R} {r : ℕ} :
    sliceRank T ≤ r ↔ HasSliceRankLe T r := by
  refine ⟨fun hle ↦ ?_, HasSliceRankLe.sliceRank_le⟩
  have hne : {k : ℕ | HasSliceRankLe T k}.Nonempty := exists_hasSliceRankLe T
  exact (Nat.sInf_mem hne).mono hle

/-- `sliceRank T` is attained by a slice decomposition of length at most `sliceRank T`. -/
theorem hasSliceRankLe_sliceRank (T : ((j : ι) → X j) → R) :
    HasSliceRankLe T (sliceRank T) :=
  sliceRank_le_iff.mp le_rfl

/-- Subadditivity of `sliceRank` under pointwise addition. -/
theorem sliceRank_add_le (T₁ T₂ : ((j : ι) → X j) → R) :
    sliceRank (T₁ + T₂) ≤ sliceRank T₁ + sliceRank T₂ :=
  ((hasSliceRankLe_sliceRank T₁).add (hasSliceRankLe_sliceRank T₂)).sliceRank_le

/-- Subadditivity of `sliceRank` over finite sums. -/
theorem sliceRank_sum_le {α : Type*} (s : Finset α) (T : α → ((j : ι) → X j) → R) :
    sliceRank (∑ a ∈ s, T a) ≤ ∑ a ∈ s, sliceRank (T a) :=
  (hasSliceRankLe_sum s fun a _ ↦ hasSliceRankLe_sliceRank (T a)).sliceRank_le

/-- Pullback monotonicity of `sliceRank` under coordinate maps. -/
theorem sliceRank_comp_le {Y : ι → Type*} (T : ((j : ι) → X j) → R)
    (φ : (j : ι) → Y j → X j) :
    sliceRank (fun y ↦ T (fun j ↦ φ j (y j))) ≤ sliceRank T :=
  ((hasSliceRankLe_sliceRank T).comp φ).sliceRank_le

end SliceRankFinite

section SliceRankField

variable {ι : Type*} {X : ι → Type*} {F : Type*} [Field F]

private theorem hasSliceRankLe_smul {c : F} {T : ((j : ι) → X j) → F} {r : ℕ}
    (h : HasSliceRankLe T r) : HasSliceRankLe (c • T) r := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  refine ⟨m, fun a ↦ c • S a, hm, fun a ↦ ?_, ?_⟩
  · rcases hS a with ⟨i, f, g, hfg⟩
    exact ⟨i, fun u ↦ c * f u, g, fun x ↦ by simp [hfg x, mul_assoc]⟩
  · ext x
    simp [Finset.mul_sum]

/-- Nonzero scalar multiplication over a field preserves `sliceRank`. -/
theorem sliceRank_smul_eq {c : F} (hc : c ≠ 0) (T : ((j : ι) → X j) → F) :
    sliceRank (c • T) = sliceRank T := by
  have hset : {r : ℕ | HasSliceRankLe (c • T) r} = {r : ℕ | HasSliceRankLe T r} := by
    ext r
    refine ⟨fun h ↦ ?_, hasSliceRankLe_smul⟩
    have h' := hasSliceRankLe_smul (c := c⁻¹) h
    rwa [inv_smul_smul₀ hc] at h'
  simp [sliceRank, hset]

end SliceRankField

/-! ### 3. Partition-Rank-One Tensors and Partition Rank -/

section PartitionRankDefs

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {R : Type*} [CommSemiring R]

/-- An array tensor `T : ((j : ι) → X j) → R` is *partition-rank-one with respect to `π : Setoid ι`*
if `π ≠ ⊤` and `T` factors as the product over equivalence classes `q : Quotient π` of block
functions `F q : ((j : {j : ι // Quotient.mk π j = q}) → X j.1) → R`. -/
@[expose]
def IsPartitionRankOneWRT (π : Setoid ι) (T : ((j : ι) → X j) → R) : Prop :=
  have : Fintype (Quotient π) := Fintype.ofFinite (Quotient π)
  π ≠ ⊤ ∧ ∃ F : (q : Quotient π) → ((j : {j : ι // Quotient.mk π j = q}) → X j.val) → R,
    ∀ x, T x = ∏ q : Quotient π, F q (fun j ↦ x j.val)

theorem isPartitionRankOneWRT_def (π : Setoid ι) (T : ((j : ι) → X j) → R) :
    IsPartitionRankOneWRT π T =
      (have : Fintype (Quotient π) := Fintype.ofFinite (Quotient π)
      π ≠ ⊤ ∧ ∃ F : (q : Quotient π) → ((j : {j : ι // Quotient.mk π j = q}) → X j.val) → R,
        ∀ x, T x = ∏ q : Quotient π, F q (fun j ↦ x j.val)) :=
  rfl

/-- An array tensor `T` is *partition-rank-one* if it is partition-rank-one with respect to some
nontrivial set partition `π : Setoid ι`. -/
@[expose]
def IsPartitionRankOne (T : ((j : ι) → X j) → R) : Prop :=
  ∃ π : Setoid ι, IsPartitionRankOneWRT π T

theorem isPartitionRankOne_def (T : ((j : ι) → X j) → R) :
    IsPartitionRankOne T = ∃ π : Setoid ι, IsPartitionRankOneWRT π T :=
  rfl

@[grind =]
theorem isPartitionRankOne_iff {T : ((j : ι) → X j) → R} :
    IsPartitionRankOne T ↔ ∃ π : Setoid ι, IsPartitionRankOneWRT π T :=
  Iff.rfl

/-- **Two-block bipartition characterization of partition-rank-one tensors**: `IsPartitionRankOne T`
holds if and only if there exists a subset `A : Set ι` with both `A` and `Aᶜ` nonempty such that
`T x = f (fun j : A ↦ x j.1) * g (fun j : ↑Aᶜ ↦ x j.1)` for all `x`. -/
theorem isPartitionRankOne_iff_bipartition {T : ((j : ι) → X j) → R} :
    IsPartitionRankOne T ↔
      ∃ A : Set ι, A.Nonempty ∧ Aᶜ.Nonempty ∧
        ∃ (f : ((j : A) → X j.val) → R) (g : ((j : ↑Aᶜ) → X j.val) → R),
          ∀ x, T x = f (fun j ↦ x j.val) * g (fun j ↦ x j.val) := by
  classical
  constructor
  · rintro ⟨π, hπ, F, hT⟩
    let _ : Fintype (Quotient π) := Fintype.ofFinite (Quotient π)
    have hnot : ∃ i₁ i₂ : ι, ¬ π i₁ i₂ := by
      by_contra! hall
      exact hπ (Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x y⟩)
    rcases hnot with ⟨i₁, i₂, hi₁₂⟩
    let q₀ : Quotient π := Quotient.mk π i₁
    let A : Set ι := {j : ι | Quotient.mk π j = q₀}
    have hA : A.Nonempty := ⟨i₁, rfl⟩
    have hAc : Aᶜ.Nonempty := ⟨i₂, fun hEq ↦ hi₁₂ (Quotient.exact hEq.symm)⟩
    let f : ((j : A) → X j.val) → R := fun y ↦ F q₀ (fun j ↦ y ⟨j.val, j.property⟩)
    let g : ((j : ↑Aᶜ) → X j.val) → R := fun z ↦
      ∏ q ∈ (Finset.univ : Finset (Quotient π)).erase q₀,
        if hq : q = q₀ then 1
        else F q (fun j ↦ z ⟨j.val, fun hmem ↦ hq (j.property.symm.trans hmem)⟩)
    refine ⟨A, hA, hAc, f, g, fun x ↦ ?_⟩
    have hprod := (Finset.mul_prod_erase (Finset.univ : Finset (Quotient π))
      (fun q ↦ F q (fun j ↦ x j.val)) (Finset.mem_univ q₀)).symm
    have hSub : (Finset.univ : Finset (Quotient π)) =
        @Finset.univ (Quotient π) (Fintype.ofFinite (Quotient π)) := by congr 1
    rw [hT x, ← hSub, hprod]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp [Finset.ne_of_mem_erase hq]
  · rintro ⟨A, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, f, g, hT⟩
    have hb₀' : b₀ ∉ A := hb₀
    let π : Setoid ι := Setoid.ker (fun j : ι ↦ decide (j ∈ A))
    have hπ : π ≠ ⊤ := by
      intro htop
      have hab : π a₀ b₀ := by rw [htop]; trivial
      have hdec : decide (a₀ ∈ A) = decide (b₀ ∈ A) := hab
      rw [decide_eq_true ha₀, decide_eq_false hb₀'] at hdec
      exact Bool.noConfusion hdec
    let _ : Fintype (Quotient π) := Fintype.ofFinite (Quotient π)
    let q₁ : Quotient π := Quotient.mk π a₀
    let q₂ : Quotient π := Quotient.mk π b₀
    have hq₁₂ : q₁ ≠ q₂ := by
      intro hEq
      have hdec : decide (a₀ ∈ A) = decide (b₀ ∈ A) := Quotient.exact hEq
      rw [decide_eq_true ha₀, decide_eq_false hb₀'] at hdec
      exact Bool.noConfusion hdec
    have hmkA : ∀ {j : ι}, j ∈ A → Quotient.mk π j = q₁ := fun {j} hj ↦
      Quotient.sound (show decide (j ∈ A) = decide (a₀ ∈ A) by
        rw [decide_eq_true hj, decide_eq_true ha₀])
    have hmkAc : ∀ {j : ι}, j ∉ A → Quotient.mk π j = q₂ := fun {j} hj ↦
      Quotient.sound (show decide (j ∈ A) = decide (b₀ ∈ A) by
        rw [decide_eq_false hj, decide_eq_false hb₀'])
    have huniv : (Finset.univ : Finset (Quotient π)) = {q₁, q₂} := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      refine Quotient.inductionOn q fun j ↦ ?_
      by_cases hj : j ∈ A
      · exact Or.inl (hmkA hj)
      · exact Or.inr (hmkAc hj)
    let F : (q : Quotient π) → ((j : {j : ι // Quotient.mk π j = q}) → X j.val) → R :=
      fun q y ↦
        if h₁ : q = q₁ then
          f (fun j : A ↦ y ⟨j.val, (hmkA j.property).trans h₁.symm⟩)
        else if h₂ : q = q₂ then
          g (fun j : ↑Aᶜ ↦ y ⟨j.val, (hmkAc j.property).trans h₂.symm⟩)
        else 1
    refine ⟨π, hπ, F, fun x ↦ ?_⟩
    have hSub : @Finset.univ (Quotient π) (Fintype.ofFinite (Quotient π)) = {q₁, q₂} := by
      rw [← huniv]
    rw [hT x]
    symm
    calc
      @Finset.prod (Quotient π) R _ (@Finset.univ (Quotient π) (Fintype.ofFinite (Quotient π)))
          (fun q ↦ F q (fun j ↦ x j.val))
        = F q₁ (fun j ↦ x j.val) * F q₂ (fun j ↦ x j.val) := by
            rw [hSub, Finset.prod_pair hq₁₂]
      _ = f (fun j ↦ x j.val) * g (fun j ↦ x j.val) := by
            simp [F, hq₁₂.symm]

/-- When `Fintype.card ι < 2`, no tensor is partition-rank-one. -/
private theorem not_isPartitionRankOne_of_card_lt_two (hι : Fintype.card ι < 2)
    (T : ((j : ι) → X j) → R) : ¬ IsPartitionRankOne T := by
  rw [isPartitionRankOne_iff_bipartition]
  rintro ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  have hcard : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  omega

/-- An array tensor `T` has *partition rank at most `r`* if it decomposes as a finite sum of `m ≤ r`
partition-rank-one tensors. -/
@[expose]
def HasPartitionRankLe (T : ((j : ι) → X j) → R) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → ((j : ι) → X j) → R),
    m ≤ r ∧ (∀ a, IsPartitionRankOne (S a)) ∧ T = ∑ a, S a

theorem hasPartitionRankLe_def (T : ((j : ι) → X j) → R) (r : ℕ) :
    HasPartitionRankLe T r =
      ∃ (m : ℕ) (S : Fin m → ((j : ι) → X j) → R),
        m ≤ r ∧ (∀ a, IsPartitionRankOne (S a)) ∧ T = ∑ a, S a :=
  rfl

/-- The *partition rank* of an array tensor `T : ((j : ι) → X j) → R` is the infimum of all `r : ℕ`
such that `HasPartitionRankLe T r`. -/
noncomputable def partitionRank (T : ((j : ι) → X j) → R) : ℕ :=
  sInf {r : ℕ | HasPartitionRankLe T r}

theorem partitionRank_def (T : ((j : ι) → X j) → R) :
    partitionRank T = sInf {r : ℕ | HasPartitionRankLe T r} := by
  rfl

/-- A tensor has partition rank at most `0` if and only if it is the zero tensor. -/
@[simp]
theorem hasPartitionRankLe_zero_iff {T : ((j : ι) → X j) → R} :
    HasPartitionRankLe T 0 ↔ T = 0 := by
  constructor
  · rintro ⟨m, S, hm, -, rfl⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  · rintro rfl
    exact ⟨0, Fin.elim0, le_rfl, fun a ↦ a.elim0, by simp⟩

/-- The partition rank of the zero tensor is `0`. -/
@[simp]
theorem partitionRank_zero : partitionRank (0 : ((j : ι) → X j) → R) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasPartitionRankLe_zero_iff.mpr rfl))

private theorem partitionRank_eq_zero_of_card_lt_two (hι : Fintype.card ι < 2)
    (T : ((j : ι) → X j) → R) : partitionRank T = 0 := by
  by_cases hT : T = 0
  · subst hT
    exact partitionRank_zero
  · have hemp : {r : ℕ | HasPartitionRankLe T r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, S, -, hS, rfl⟩
      cases m with
      | zero => exact hT (by simp)
      | succ m => exact not_isPartitionRankOne_of_card_lt_two hι (S 0) (hS 0)
    simp [partitionRank, hemp]

/-- Every partition-rank-one tensor has partition rank at most `1`. -/
theorem IsPartitionRankOne.hasPartitionRankLe_one {T : ((j : ι) → X j) → R}
    (h : IsPartitionRankOne T) : HasPartitionRankLe T 1 :=
  ⟨1, fun _ ↦ T, le_rfl, fun _ ↦ h, by simp⟩

/-- Monotonicity of `HasPartitionRankLe` in the rank bound. -/
theorem HasPartitionRankLe.mono {T : ((j : ι) → X j) → R} {r₁ r₂ : ℕ}
    (h : HasPartitionRankLe T r₁) (hle : r₁ ≤ r₂) : HasPartitionRankLe T r₂ := by
  rcases h with ⟨m, S, hm, hS, hT⟩
  exact ⟨m, S, hm.trans hle, hS, hT⟩

/-- Any witness to `HasPartitionRankLe T r` bounds `partitionRank T` from above by `r`. -/
theorem HasPartitionRankLe.partitionRank_le {T : ((j : ι) → X j) → R} {r : ℕ}
    (h : HasPartitionRankLe T r) : partitionRank T ≤ r :=
  Nat.sInf_le h

/-- Subadditivity of `HasPartitionRankLe` under pointwise addition of tensors. -/
theorem HasPartitionRankLe.add {T₁ T₂ : ((j : ι) → X j) → R} {r₁ r₂ : ℕ}
    (h₁ : HasPartitionRankLe T₁ r₁) (h₂ : HasPartitionRankLe T₂ r₂) :
    HasPartitionRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨m₁, S₁, hm₁, hS₁, rfl⟩
  rcases h₂ with ⟨m₂, S₂, hm₂, hS₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases S₁ S₂, Nat.add_le_add hm₁ hm₂, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simpa using hS₁ i
    · simpa using hS₂ j
  · simp [Fin.sum_univ_add]

/-- Subadditivity of `HasPartitionRankLe` over finite sums. -/
theorem hasPartitionRankLe_sum {α : Type*} (s : Finset α)
    {T : α → ((j : ι) → X j) → R} {r : α → ℕ}
    (h : ∀ a ∈ s, HasPartitionRankLe (T a) (r a)) :
    HasPartitionRankLe (∑ a ∈ s, T a) (∑ a ∈ s, r a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Precomposition with coordinate maps preserves `IsPartitionRankOne`. -/
theorem IsPartitionRankOne.comp {Y : ι → Type*} {T : ((j : ι) → X j) → R}
    (h : IsPartitionRankOne T) (φ : (j : ι) → Y j → X j) :
    IsPartitionRankOne (fun y ↦ T (fun j ↦ φ j (y j))) := by
  rw [isPartitionRankOne_iff_bipartition] at h ⊢
  rcases h with ⟨A, hA, hAc, f, g, hfg⟩
  exact ⟨A, hA, hAc, fun y ↦ f (fun j ↦ φ j.val (y j)), fun z ↦ g (fun j ↦ φ j.val (z j)),
    fun y ↦ hfg _⟩

/-- Precomposition with coordinate maps preserves `HasPartitionRankLe`. -/
theorem HasPartitionRankLe.comp {Y : ι → Type*} {T : ((j : ι) → X j) → R} {r : ℕ}
    (h : HasPartitionRankLe T r) (φ : (j : ι) → Y j → X j) :
    HasPartitionRankLe (fun y ↦ T (fun j ↦ φ j (y j))) r := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  refine ⟨m, fun a y ↦ S a (fun j ↦ φ j (y j)), hm, fun a ↦ (hS a).comp φ, ?_⟩
  ext y
  simp

/-- When `2 ≤ Fintype.card ι`, every mode-`i` slice is partition-rank-one. -/
theorem IsModeSlice.isPartitionRankOne {i : ι} {T : ((j : ι) → X j) → R}
    (h : IsModeSlice i T) (hι : 2 ≤ Fintype.card ι) : IsPartitionRankOne T := by
  rcases h with ⟨f, g, hfg⟩
  rw [isPartitionRankOne_iff_bipartition]
  have hne : ∃ j : ι, j ≠ i := Fintype.exists_ne_of_one_lt_card (by omega) i
  rcases hne with ⟨j₀, hj₀⟩
  refine ⟨{i}, ⟨i, rfl⟩, ⟨j₀, hj₀⟩, fun y ↦ f (y ⟨i, rfl⟩),
    fun z ↦ g (fun j ↦ z ⟨j.val, j.property⟩), fun x ↦ hfg x⟩

/-- When `2 ≤ Fintype.card ι`, every slice is partition-rank-one. -/
theorem IsSlice.isPartitionRankOne {T : ((j : ι) → X j) → R}
    (h : IsSlice T) (hι : 2 ≤ Fintype.card ι) : IsPartitionRankOne T := by
  rcases h with ⟨i, hi⟩
  exact hi.isPartitionRankOne hι

/-- When `2 ≤ Fintype.card ι`, `HasSliceRankLe T r` implies `HasPartitionRankLe T r`. -/
theorem HasSliceRankLe.hasPartitionRankLe {T : ((j : ι) → X j) → R} {r : ℕ}
    (h : HasSliceRankLe T r) (hι : 2 ≤ Fintype.card ι) : HasPartitionRankLe T r := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  exact ⟨m, S, hm, fun a ↦ (hS a).isPartitionRankOne hι, rfl⟩

end PartitionRankDefs

section PartitionRankFinite

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, Finite (X j)]
  {R : Type*} [CommSemiring R]

/-- When `2 ≤ Fintype.card ι` and each coordinate set is finite, every tensor admits a finite
partition-rank decomposition. -/
theorem exists_hasPartitionRankLe (hι : 2 ≤ Fintype.card ι) (T : ((j : ι) → X j) → R) :
    ∃ r, HasPartitionRankLe T r := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, hr⟩ := exists_hasSliceRankLe T
  exact ⟨r, hr.hasPartitionRankLe hι⟩

/-- When `2 ≤ Fintype.card ι` and each coordinate set is finite, `partitionRank T ≤ r` holds if and
only if `HasPartitionRankLe T r`. -/
theorem partitionRank_le_iff (hι : 2 ≤ Fintype.card ι) {T : ((j : ι) → X j) → R} {r : ℕ} :
    partitionRank T ≤ r ↔ HasPartitionRankLe T r := by
  refine ⟨fun hle ↦ ?_, HasPartitionRankLe.partitionRank_le⟩
  have hne : {k : ℕ | HasPartitionRankLe T k}.Nonempty := exists_hasPartitionRankLe hι T
  exact (Nat.sInf_mem hne).mono hle

/-- When `2 ≤ Fintype.card ι` and each coordinate set is finite, `partitionRank T` is attained by a
partition-rank decomposition of length at most `partitionRank T`. -/
theorem hasPartitionRankLe_partitionRank (hι : 2 ≤ Fintype.card ι) (T : ((j : ι) → X j) → R) :
    HasPartitionRankLe T (partitionRank T) :=
  (partitionRank_le_iff hι).mp le_rfl

/-- When `2 ≤ Fintype.card ι` and each coordinate set is finite, `partitionRank T ≤ sliceRank T`. -/
theorem partitionRank_le_sliceRank (hι : 2 ≤ Fintype.card ι) (T : ((j : ι) → X j) → R) :
    partitionRank T ≤ sliceRank T := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact ((hasSliceRankLe_sliceRank T).hasPartitionRankLe hι).partitionRank_le

/-- Subadditivity of `partitionRank` under pointwise addition. -/
theorem partitionRank_add_le (T₁ T₂ : ((j : ι) → X j) → R) :
    partitionRank (T₁ + T₂) ≤ partitionRank T₁ + partitionRank T₂ := by
  by_cases hι : 2 ≤ Fintype.card ι
  · exact ((hasPartitionRankLe_partitionRank hι T₁).add
      (hasPartitionRankLe_partitionRank hι T₂)).partitionRank_le
  · have h0 : ∀ S : ((j : ι) → X j) → R, partitionRank S = 0 :=
      partitionRank_eq_zero_of_card_lt_two (by omega)
    simp [h0]

/-- Subadditivity of `partitionRank` over finite sums. -/
theorem partitionRank_sum_le {α : Type*} (s : Finset α) (T : α → ((j : ι) → X j) → R) :
    partitionRank (∑ a ∈ s, T a) ≤ ∑ a ∈ s, partitionRank (T a) := by
  by_cases hι : 2 ≤ Fintype.card ι
  · exact (hasPartitionRankLe_sum s fun a _ ↦
      hasPartitionRankLe_partitionRank hι (T a)).partitionRank_le
  · have h0 : ∀ S : ((j : ι) → X j) → R, partitionRank S = 0 :=
      partitionRank_eq_zero_of_card_lt_two (by omega)
    simp [h0]

/-- Pullback monotonicity of `partitionRank` under coordinate maps `φ : (j : ι) → Y j → X j`. -/
theorem partitionRank_comp_le {Y : ι → Type*} (T : ((j : ι) → X j) → R)
    (φ : (j : ι) → Y j → X j) :
    partitionRank (fun y ↦ T (fun j ↦ φ j (y j))) ≤ partitionRank T := by
  by_cases hι : 2 ≤ Fintype.card ι
  · exact ((hasPartitionRankLe_partitionRank hι T).comp φ).partitionRank_le
  · have hlt : Fintype.card ι < 2 := by omega
    rw [partitionRank_eq_zero_of_card_lt_two hlt, partitionRank_eq_zero_of_card_lt_two hlt]

end PartitionRankFinite

section PartitionRankField

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {F : Type*} [Field F]

private theorem isPartitionRankOne_smul {c : F} (T : ((j : ι) → X j) → F)
    (h : IsPartitionRankOne T) : IsPartitionRankOne (c • T) := by
  rw [isPartitionRankOne_iff_bipartition] at h ⊢
  rcases h with ⟨A, hA, hAc, f, g, hfg⟩
  refine ⟨A, hA, hAc, fun y ↦ c * f y, g, fun x ↦ ?_⟩
  simp [hfg x, mul_assoc]

private theorem hasPartitionRankLe_smul {c : F} {T : ((j : ι) → X j) → F} {r : ℕ}
    (h : HasPartitionRankLe T r) : HasPartitionRankLe (c • T) r := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  refine ⟨m, fun a ↦ c • S a, hm, fun a ↦ isPartitionRankOne_smul (S a) (hS a), ?_⟩
  ext x
  simp [Finset.mul_sum]

/-- Nonzero scalar multiplication over a field preserves `partitionRank`. -/
theorem partitionRank_smul_eq {c : F} (hc : c ≠ 0) (T : ((j : ι) → X j) → F) :
    partitionRank (c • T) = partitionRank T := by
  have hset : {r : ℕ | HasPartitionRankLe (c • T) r} = {r : ℕ | HasPartitionRankLe T r} := by
    ext r
    refine ⟨fun h ↦ ?_, hasPartitionRankLe_smul⟩
    have h' := hasPartitionRankLe_smul (c := c⁻¹) h
    rwa [inv_smul_smul₀ hc] at h'
  simp [partitionRank, hset]

end PartitionRankField

/-! ### 4. Mode Flattening Matrix and Mode Flattening Rank -/

section FlatteningDefs

variable {ι : Type*} {X : ι → Type*} {R : Type*}

/-- The *mode-`i` flattening matrix* of `T : ((j : ι) → X j) → R`, with rows indexed by `X i` and
columns indexed by `(j : {j : ι // j ≠ i}) → X j.1`. -/
noncomputable def flatteningMatrix (i : ι) (T : ((j : ι) → X j) → R) :
    Matrix (X i) ((j : {j : ι // j ≠ i}) → X j.val) R :=
  Matrix.of fun xi xrest ↦ T (insertCoord i xi xrest)

theorem flatteningMatrix_def (i : ι) (T : ((j : ι) → X j) → R) :
    flatteningMatrix i T = Matrix.of fun xi xrest ↦ T (insertCoord i xi xrest) := by
  rfl

@[simp, grind =]
theorem flatteningMatrix_apply (i : ι) (T : ((j : ι) → X j) → R)
    (xi : X i) (xrest : (j : {j : ι // j ≠ i}) → X j.val) :
    flatteningMatrix i T xi xrest = T (insertCoord i xi xrest) := by
  rfl

/-- The *mode-`i` coordinate fiber* (or coordinate line) of `T` through a base tuple `a`, sending
`b : X i` to `T (insertCoord i b (fun j ↦ a j.1))`. -/
noncomputable def coordLine (T : ((j : ι) → X j) → R) (i : ι) (a : (j : ι) → X j) : X i → R :=
  fun b ↦ T (insertCoord i b (fun j ↦ a j.val))

theorem coordLine_def (T : ((j : ι) → X j) → R) (i : ι) (a : (j : ι) → X j) :
    coordLine T i a = fun b ↦ T (insertCoord i b (fun j ↦ a j.val)) := by
  rfl

@[grind =]
theorem coordLine_apply (T : ((j : ι) → X j) → R) (i : ι) (a : (j : ι) → X j) (b : X i) :
    coordLine T i a b = T (insertCoord i b (fun j ↦ a j.val)) := by
  rfl

/-- Evaluating the mode-`i` coordinate line through `a` at `a i` recovers `T a`. -/
@[simp]
theorem coordLine_apply_self (T : ((j : ι) → X j) → R) (i : ι) (a : (j : ι) → X j) :
    coordLine T i a (a i) = T a := by
  simp [coordLine]

/-- Under `[DecidableEq ι]`, `coordLine T i a` equals `fun b ↦ T (Function.update a i b)`. -/
theorem coordLine_eq_update [DecidableEq ι] (T : ((j : ι) → X j) → R) (i : ι)
    (a : (j : ι) → X j) :
    coordLine T i a = fun b ↦ T (Function.update a i b) := by
  ext b
  rw [update_eq_insertCoord]
  rfl

end FlatteningDefs

section ModeFlatteningRank

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, Fintype (X j)]
  {F : Type*} [Field F]

/-- The *mode-`i` flattening rank* of an array tensor `T : ((j : ι) → X j) → F` over a field `F`,
defined as the matrix rank `(flatteningMatrix i T).rank`. -/
noncomputable def modeFlatteningRank (i : ι) (T : ((j : ι) → X j) → F) : ℕ :=
  have : Fintype ((j : {j : ι // j ≠ i}) → X j.val) := Fintype.ofFinite _
  (flatteningMatrix i T).rank

theorem modeFlatteningRank_def (i : ι) (T : ((j : ι) → X j) → F) :
    modeFlatteningRank i T =
      (have : Fintype ((j : {j : ι // j ≠ i}) → X j.val) := Fintype.ofFinite _
      (flatteningMatrix i T).rank) := by
  rfl

/-- `modeFlatteningRank i T` equals the dimension of the subspace of `X i → F` spanned by all
mode-`i` coordinate lines `coordLine T i a`. -/
theorem modeFlatteningRank_eq_finrank_span_coordLine (i : ι) (T : ((j : ι) → X j) → F) :
    modeFlatteningRank i T =
      Module.finrank F (Submodule.span F (Set.range (coordLine T i))) := by
  let _ : Fintype ((j : {j : ι // j ≠ i}) → X j.val) := Fintype.ofFinite _
  have hrank : modeFlatteningRank i T =
      Module.finrank F (Submodule.span F (Set.range (flatteningMatrix i T).col)) := by
    rw [modeFlatteningRank_def, Matrix.finrank_span_range_col]
  rw [hrank]
  rcases isEmpty_or_nonempty (X i) with hEmp | hNe
  · have htop : Module.finrank F (X i → F) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card, @Fintype.card_eq_zero _ _ hEmp]
    have h₁ : Module.finrank F (Submodule.span F (Set.range (flatteningMatrix i T).col)) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans_eq htop)
    have h₂ : Module.finrank F (Submodule.span F (Set.range (coordLine T i))) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans_eq htop)
    rw [h₁, h₂]
  · have hrange : Set.range (flatteningMatrix i T).col = Set.range (coordLine T i) := by
      ext v
      constructor
      · rintro ⟨xrest, rfl⟩
        refine ⟨insertCoord i hNe.some xrest, ?_⟩
        ext b
        simp [coordLine, Matrix.col, restrict_insertCoord]
      · rintro ⟨a, rfl⟩
        refine ⟨fun j ↦ a j.val, ?_⟩
        ext b
        simp [coordLine, Matrix.col]
    rw [hrange]

/-- **Mode-`i` slice decomposition characterization of `modeFlatteningRank`**:
`modeFlatteningRank i T ≤ r` holds if and only if `T` decomposes as a sum of `m ≤ r` mode-`i`
slices `f s (x i) * g s (fun j ↦ x j.1)`. -/
theorem modeFlatteningRank_le_iff_exists_sum_mul (i : ι) (T : ((j : ι) → X j) → F) (r : ℕ) :
    modeFlatteningRank i T ≤ r ↔
      ∃ (m : ℕ) (f : Fin m → X i → F) (g : Fin m → ((j : {j : ι // j ≠ i}) → X j.val) → F),
        m ≤ r ∧ ∀ x, T x = ∑ s : Fin m, f s (x i) * g s (fun j ↦ x j.val) := by
  let _ : Fintype ((j : {j : ι // j ≠ i}) → X j.val) := Fintype.ofFinite _
  let W : Submodule F (X i → F) := Submodule.span F (Set.range (flatteningMatrix i T).col)
  have hrank : modeFlatteningRank i T = Module.finrank F W := by
    rw [modeFlatteningRank_def, Matrix.finrank_span_range_col]
  constructor
  · intro hle
    rw [hrank] at hle
    let b : Module.Basis (Fin (Module.finrank F W)) F W := Module.finBasis F W
    let f : Fin (Module.finrank F W) → X i → F := fun s ↦ (b s : X i → F)
    let g : Fin (Module.finrank F W) → ((j : {j : ι // j ≠ i}) → X j.val) → F :=
      fun s xrest ↦ b.repr ⟨(flatteningMatrix i T).col xrest, Submodule.subset_span ⟨xrest, rfl⟩⟩ s
    refine ⟨Module.finrank F W, f, g, hle, fun x ↦ ?_⟩
    let c : W := ⟨(flatteningMatrix i T).col (fun j ↦ x j.val),
      Submodule.subset_span ⟨fun j ↦ x j.val, rfl⟩⟩
    have hrepr := congr_arg (fun w : W ↦ (w : X i → F) (x i)) (b.sum_repr c).symm
    have hcx : (c : X i → F) (x i) = T x := by simp [c, Matrix.col]
    rw [← hcx, hrepr, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨m, f, g, hm, hT⟩
    rw [hrank]
    have hsub : W ≤ Submodule.span F (Set.range f) := by
      rw [Submodule.span_le]
      rintro _ ⟨xrest, rfl⟩
      have hcol : (flatteningMatrix i T).col xrest = ∑ s : Fin m, g s xrest • f s := by
        ext xi
        rw [Matrix.col_apply, flatteningMatrix_apply, hT (insertCoord i xi xrest), Finset.sum_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [insertCoord_self, restrict_insertCoord, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hcol]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    exact (Submodule.finrank_mono hsub).trans
      ((finrank_range_le_card f).trans (by simpa using hm))

/-- The mode-`i` flattening rank of the zero tensor is `0`. -/
@[simp]
theorem modeFlatteningRank_zero (i : ι) :
    modeFlatteningRank i (0 : ((j : ι) → X j) → F) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [modeFlatteningRank_le_iff_exists_sum_mul]
  exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun _ ↦ by simp⟩

/-- `modeFlatteningRank i T = 0` holds if and only if `T = 0`. -/
@[simp]
theorem modeFlatteningRank_eq_zero_iff (i : ι) {T : ((j : ι) → X j) → F} :
    modeFlatteningRank i T = 0 ↔ T = 0 := by
  constructor
  · intro h0
    have hle : modeFlatteningRank i T ≤ 0 := h0.le
    rw [modeFlatteningRank_le_iff_exists_sum_mul] at hle
    rcases hle with ⟨m, f, g, hm, hT⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    ext x
    simp [hT x]
  · rintro rfl
    exact modeFlatteningRank_zero i

/-- If `T x ≠ 0` at some tuple `x`, then `1 ≤ modeFlatteningRank i T` for every mode `i : ι`. -/
theorem one_le_modeFlatteningRank_of_ne_zero (i : ι) {T : ((j : ι) → X j) → F}
    {x : (j : ι) → X j} (hx : T x ≠ 0) :
    1 ≤ modeFlatteningRank i T := by
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rw [Ne, modeFlatteningRank_eq_zero_iff]
  rintro rfl
  exact hx rfl

/-- Over a field on finite domains, `IsModeSlice i T` holds if and only if
`modeFlatteningRank i T ≤ 1`. -/
theorem isModeSlice_iff_modeFlatteningRank_le_one (i : ι) (T : ((j : ι) → X j) → F) :
    IsModeSlice i T ↔ modeFlatteningRank i T ≤ 1 := by
  rw [modeFlatteningRank_le_iff_exists_sum_mul]
  constructor
  · rintro ⟨f, g, hT⟩
    exact ⟨1, fun _ ↦ f, fun _ ↦ g, le_rfl, fun x ↦ by simp [hT x]⟩
  · rintro ⟨m, f, g, hm, hT⟩
    interval_cases m
    · exact ⟨0, 0, fun x ↦ by simp [hT x]⟩
    · exact ⟨f 0, g 0, fun x ↦ by simp [hT x]⟩

/-- Pullback monotonicity of `modeFlatteningRank` under coordinate maps
`φ : (j : ι) → Y j → X j`. -/
theorem modeFlatteningRank_comp_le {Y : ι → Type*} [∀ j, Fintype (Y j)]
    (i : ι) (T : ((j : ι) → X j) → F) (φ : (j : ι) → Y j → X j) :
    modeFlatteningRank i (fun y ↦ T (fun j ↦ φ j (y j))) ≤ modeFlatteningRank i T := by
  obtain ⟨m, f, g, hm, hT⟩ :=
    (modeFlatteningRank_le_iff_exists_sum_mul i T (modeFlatteningRank i T)).mp le_rfl
  rw [modeFlatteningRank_le_iff_exists_sum_mul]
  exact ⟨m, fun s yi ↦ f s (φ i yi), fun s yrest ↦ g s (fun j ↦ φ j.val (yrest j)), hm,
    fun y ↦ hT (fun j ↦ φ j (y j))⟩

/-- For every mode `i : ι`, `sliceRank T ≤ modeFlatteningRank i T`. -/
theorem sliceRank_le_modeFlatteningRank (i : ι) (T : ((j : ι) → X j) → F) :
    sliceRank T ≤ modeFlatteningRank i T := by
  obtain ⟨m, f, g, hm, hT⟩ :=
    (modeFlatteningRank_le_iff_exists_sum_mul i T (modeFlatteningRank i T)).mp le_rfl
  refine HasSliceRankLe.sliceRank_le ⟨m, fun s x ↦ f s (x i) * g s (fun j ↦ x j.val), hm,
    fun s ↦ ⟨i, f s, g s, fun _ ↦ rfl⟩, ?_⟩
  ext x
  simp [hT x]

/-- When `2 ≤ Fintype.card ι`, `partitionRank T ≤ modeFlatteningRank i T` for every mode `i : ι`. -/
theorem partitionRank_le_modeFlatteningRank (hι : 2 ≤ Fintype.card ι)
    (i : ι) (T : ((j : ι) → X j) → F) :
    partitionRank T ≤ modeFlatteningRank i T :=
  (partitionRank_le_sliceRank hι T).trans (sliceRank_le_modeFlatteningRank i T)

/-- Subadditivity of `modeFlatteningRank` under pointwise addition. -/
theorem modeFlatteningRank_add_le (i : ι) (T₁ T₂ : ((j : ι) → X j) → F) :
    modeFlatteningRank i (T₁ + T₂) ≤ modeFlatteningRank i T₁ + modeFlatteningRank i T₂ := by
  obtain ⟨m₁, f₁, g₁, hm₁, hT₁⟩ :=
    (modeFlatteningRank_le_iff_exists_sum_mul i T₁ (modeFlatteningRank i T₁)).mp le_rfl
  obtain ⟨m₂, f₂, g₂, hm₂, hT₂⟩ :=
    (modeFlatteningRank_le_iff_exists_sum_mul i T₂ (modeFlatteningRank i T₂)).mp le_rfl
  rw [modeFlatteningRank_le_iff_exists_sum_mul]
  refine ⟨m₁ + m₂, Fin.addCases f₁ f₂, Fin.addCases g₁ g₂, Nat.add_le_add hm₁ hm₂, fun x ↦ ?_⟩
  simp [Fin.sum_univ_add, hT₁ x, hT₂ x]

/-- Nonzero scalar multiplication preserves `modeFlatteningRank`. -/
theorem modeFlatteningRank_smul_eq {c : F} (hc : c ≠ 0) (i : ι)
    (T : ((j : ι) → X j) → F) :
    modeFlatteningRank i (c • T) = modeFlatteningRank i T := by
  have hle : ∀ {d : F} (S : ((j : ι) → X j) → F),
      modeFlatteningRank i (d • S) ≤ modeFlatteningRank i S := by
    intro d S
    obtain ⟨m, f, g, hm, hS⟩ :=
      (modeFlatteningRank_le_iff_exists_sum_mul i S (modeFlatteningRank i S)).mp le_rfl
    rw [modeFlatteningRank_le_iff_exists_sum_mul]
    exact ⟨m, fun s u ↦ d * f s u, g, hm, fun x ↦ by simp [hS x, Finset.mul_sum, mul_assoc]⟩
  refine le_antisymm (hle T) ?_
  simpa [inv_smul_smul₀ hc] using hle (d := c⁻¹) (c • T)

end ModeFlatteningRank

/-! ### 5. Diagonal and Semi-Diagonal Tensors and Concrete Benchmarks -/

section DiagonalDefs

variable {ι B R : Type*} [Zero R]

/-- A homogeneous tensor `T : (ι → B) → R` is *diagonal* if `T (fun _ ↦ b) ≠ 0` for every `b : B`
and `T x ≠ 0` implies `x i = x j` for all `i, j : ι`. -/
@[expose]
def IsDiagonalTensor (T : (ι → B) → R) : Prop :=
  (∀ b : B, T (fun _ ↦ b) ≠ 0) ∧ ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j

theorem isDiagonalTensor_def (T : (ι → B) → R) :
    IsDiagonalTensor T =
      ((∀ b : B, T (fun _ ↦ b) ≠ 0) ∧ ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j) :=
  rfl

@[grind =]
theorem isDiagonalTensor_iff {T : (ι → B) → R} :
    IsDiagonalTensor T ↔
      (∀ b : B, T (fun _ ↦ b) ≠ 0) ∧ ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j :=
  Iff.rfl

/-- Every diagonal entry `T (fun _ ↦ b)` of a diagonal tensor is nonzero. -/
theorem IsDiagonalTensor.diag_ne_zero {T : (ι → B) → R} (hT : IsDiagonalTensor T) (b : B) :
    T (fun _ ↦ b) ≠ 0 :=
  hT.1 b

/-- A diagonal tensor vanishes on any tuple with two distinct coordinates `x i ≠ x j`. -/
theorem IsDiagonalTensor.eq_zero_of_ne {T : (ι → B) → R} (hT : IsDiagonalTensor T)
    {x : ι → B} {i j : ι} (hij : x i ≠ x j) : T x = 0 := by
  by_contra hne
  exact hij (hT.2 x hne i j)

/-- Precomposing a diagonal tensor coordinatewise with an injective map `φ : C → B` yields a
diagonal tensor. -/
theorem IsDiagonalTensor.comp_injective {C : Type*} {T : (ι → B) → R}
    (hT : IsDiagonalTensor T) {φ : C → B} (hφ : Function.Injective φ) :
    IsDiagonalTensor (fun y : ι → C ↦ T (fun i ↦ φ (y i))) :=
  ⟨fun c ↦ hT.diag_ne_zero (φ c), fun y hne i j ↦ hφ (hT.2 (fun k ↦ φ (y k)) hne i j)⟩

/-- A homogeneous tensor `T : (ι → B) → R` is *semi-diagonal* if `T (fun _ ↦ b) ≠ 0` for every
`b : B` and `T x = 0` for every injective map `x : ι → B`. -/
@[expose]
def IsSemiDiagonal (T : (ι → B) → R) : Prop :=
  (∀ b : B, T (fun _ ↦ b) ≠ 0) ∧ ∀ x : ι → B, Function.Injective x → T x = 0

theorem isSemiDiagonal_def (T : (ι → B) → R) :
    IsSemiDiagonal T =
      ((∀ b : B, T (fun _ ↦ b) ≠ 0) ∧ ∀ x : ι → B, Function.Injective x → T x = 0) :=
  rfl

@[grind =]
theorem isSemiDiagonal_iff {T : (ι → B) → R} :
    IsSemiDiagonal T ↔
      (∀ b : B, T (fun _ ↦ b) ≠ 0) ∧ ∀ x : ι → B, Function.Injective x → T x = 0 :=
  Iff.rfl

/-- Every diagonal entry `T (fun _ ↦ b)` of a semi-diagonal tensor is nonzero. -/
theorem IsSemiDiagonal.diag_ne_zero {T : (ι → B) → R} (hT : IsSemiDiagonal T) (b : B) :
    T (fun _ ↦ b) ≠ 0 :=
  hT.1 b

/-- A semi-diagonal tensor vanishes on every injective tuple `x : ι → B`. -/
theorem IsSemiDiagonal.eq_zero_of_injective {T : (ι → B) → R} (hT : IsSemiDiagonal T)
    {x : ι → B} (hx : Function.Injective x) : T x = 0 :=
  hT.2 x hx

/-- Precomposing a semi-diagonal tensor coordinatewise with an injective map `φ : C → B` yields a
semi-diagonal tensor. -/
theorem IsSemiDiagonal.comp_injective {C : Type*} {T : (ι → B) → R}
    (hT : IsSemiDiagonal T) {φ : C → B} (hφ : Function.Injective φ) :
    IsSemiDiagonal (fun y : ι → C ↦ T (fun i ↦ φ (y i))) :=
  ⟨fun c ↦ hT.diag_ne_zero (φ c), fun _ hy ↦ hT.eq_zero_of_injective (hφ.comp hy)⟩

/-- Over a nontrivial mode index type `[Nontrivial ι]`, every diagonal tensor is semi-diagonal. -/
theorem IsDiagonalTensor.isSemiDiagonal [Nontrivial ι] {T : (ι → B) → R}
    (hT : IsDiagonalTensor T) : IsSemiDiagonal T := by
  refine ⟨hT.1, fun x hx ↦ ?_⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact hT.eq_zero_of_ne (hx.ne hij)

end DiagonalDefs

section DiagonalSMul

variable {ι B R : Type*} [MulZeroClass R] [NoZeroDivisors R]

/-- Scaling a diagonal tensor by a nonzero scalar in a `NoZeroDivisors` structure preserves
`IsDiagonalTensor`. -/
theorem IsDiagonalTensor.smul {T : (ι → B) → R} (hT : IsDiagonalTensor T) {c : R} (hc : c ≠ 0) :
    IsDiagonalTensor (c • T) :=
  ⟨fun b ↦ mul_ne_zero hc (hT.diag_ne_zero b),
    fun x hne i j ↦ hT.2 x (right_ne_zero_of_mul hne) i j⟩

/-- Scaling a semi-diagonal tensor by a nonzero scalar in a `NoZeroDivisors` structure preserves
`IsSemiDiagonal`. -/
theorem IsSemiDiagonal.smul {T : (ι → B) → R} (hT : IsSemiDiagonal T) {c : R} (hc : c ≠ 0) :
    IsSemiDiagonal (c • T) :=
  ⟨fun b ↦ mul_ne_zero hc (hT.diag_ne_zero b), fun x hx ↦ by simp [hT.eq_zero_of_injective hx]⟩

end DiagonalSMul

section Benchmarks

/-- Concrete diagonal benchmark tensor on `(Fin 3 → Fin 2) → ℚ`, evaluating to `1` on constant
tuples `(b, b, b)` and `0` otherwise. -/
def diagWitness32 (x : Fin 3 → Fin 2) : ℚ :=
  if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

/-- Degenerate single-point diagonal witness on `(Fin 3 → Fin 2) → ℚ`, evaluating to `1` at
`(0, 0, 0)` and `0` elsewhere (failing `IsDiagonalTensor` solely at `b = 1`). -/
def singleDiagWitness32 (x : Fin 3 → Fin 2) : ℚ :=
  if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then 1 else 0

/-- Semi-diagonal non-diagonal benchmark tensor on `(Fin 3 → Fin 2) → ℚ`, constantly equal to
`1`. -/
def constOneWitness32 (_ : Fin 3 → Fin 2) : ℚ := 1

/-- `diagWitness32` is a diagonal tensor on `(Fin 3 → Fin 2) → ℚ`. -/
theorem isDiagonalTensor_diagWitness32 : IsDiagonalTensor diagWitness32 := by
  refine ⟨fun b ↦ by simp [diagWitness32], fun x hne i j ↦ ?_⟩
  have hx : x 0 = x 1 ∧ x 1 = x 2 := by
    by_contra hnot
    exact hne (by simp [diagWitness32, hnot])
  fin_cases i <;> fin_cases j <;> simp_all

/-- `diagWitness32` is semi-diagonal on `(Fin 3 → Fin 2) → ℚ`. -/
theorem isSemiDiagonal_diagWitness32 : IsSemiDiagonal diagWitness32 :=
  isDiagonalTensor_diagWitness32.isSemiDiagonal

/-- `singleDiagWitness32` is not a diagonal tensor because its `(1, 1, 1)` entry vanishes. -/
theorem not_isDiagonalTensor_singleDiagWitness32 : ¬ IsDiagonalTensor singleDiagWitness32 := by
  intro h
  exact h.diag_ne_zero 1 (by simp [singleDiagWitness32])

/-- `constOneWitness32` is semi-diagonal on `(Fin 3 → Fin 2) → ℚ`, since no map `Fin 3 → Fin 2` is
injective. -/
theorem isSemiDiagonal_constOneWitness32 : IsSemiDiagonal constOneWitness32 := by
  refine ⟨fun _ ↦ one_ne_zero, fun x hx ↦ ?_⟩
  have hcard := Fintype.card_le_of_injective x hx
  simp at hcard

/-- `constOneWitness32` is not diagonal on `(Fin 3 → Fin 2) → ℚ`. -/
theorem not_isDiagonalTensor_constOneWitness32 : ¬ IsDiagonalTensor constOneWitness32 := by
  intro h
  have h01 := h.2 ![0, 0, 1] one_ne_zero 0 2
  simp at h01

private theorem two_le_modeFlatteningRank_diagWitness32 (i : Fin 3) :
    2 ≤ modeFlatteningRank i diagWitness32 := by
  by_contra hlt
  have hle : modeFlatteningRank i diagWitness32 ≤ 1 := by omega
  rw [← isModeSlice_iff_modeFlatteningRank_le_one] at hle
  rcases hle with ⟨f, g, hfg⟩
  have h00 : f 0 * g (fun _ ↦ 0) = 1 := by simpa [diagWitness32] using (hfg (fun _ ↦ 0)).symm
  have h11 : f 1 * g (fun _ ↦ 1) = 1 := by simpa [diagWitness32] using (hfg (fun _ ↦ 1)).symm
  have hf0 : f 0 ≠ 0 := left_ne_zero_of_mul_eq_one h00
  have hg1 : g (fun _ ↦ 1) ≠ 0 := right_ne_zero_of_mul_eq_one h11
  let x : Fin 3 → Fin 2 := insertCoord i 0 (fun _ ↦ 1)
  have hx0 : diagWitness32 x = 0 := by
    refine isDiagonalTensor_diagWitness32.eq_zero_of_ne (i := i)
      (j := if i = 0 then 1 else 0) ?_
    fin_cases i <;> simp [x]
  have hprod : diagWitness32 x = f 0 * g (fun _ ↦ 1) := by
    simpa [x, restrict_insertCoord] using hfg x
  exact mul_ne_zero hf0 hg1 (hx0 ▸ hprod.symm)

/-- For every mode `i : Fin 3`, `modeFlatteningRank i diagWitness32 = 2`. -/
theorem modeFlatteningRank_diagWitness32 (i : Fin 3) :
    modeFlatteningRank i diagWitness32 = 2 := by
  refine le_antisymm ?_ (two_le_modeFlatteningRank_diagWitness32 i)
  rw [modeFlatteningRank_eq_finrank_span_coordLine]
  exact (Submodule.finrank_le _).trans (by simp)

private theorem isSlice_of_isPartitionRankOne_fin3 {B R : Type*} [CommSemiring R]
    {T : (Fin 3 → B) → R} (h : IsPartitionRankOne T) : IsSlice T := by
  rw [isPartitionRankOne_iff_bipartition] at h
  rcases h with ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, f, g, hfg⟩
  have hb' : b ∉ A := hb
  have hsing : (∃ i : Fin 3, ∀ j : Fin 3, j ∈ A ↔ j = i) ∨
      (∃ i : Fin 3, ∀ j : Fin 3, j ∉ A ↔ j = i) := by
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A
    · exfalso; fin_cases b <;> contradiction
    · exact Or.inr ⟨2, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact Or.inr ⟨1, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact Or.inl ⟨0, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact Or.inr ⟨0, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact Or.inl ⟨1, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact Or.inl ⟨2, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exfalso; fin_cases a <;> contradiction
  rcases hsing with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨i, fun u ↦ f (fun _ ↦ u),
      fun w ↦ g (fun j ↦ w ⟨j.val, fun hji ↦ j.property ((hi j.val).mpr hji)⟩), fun x ↦ ?_⟩
    rw [hfg x]
    congr 1
    congr 1
    ext ⟨j, hj⟩
    change x j = x i
    rw [(hi j).mp hj]
  · refine ⟨i, fun u ↦ g (fun _ ↦ u),
      fun w ↦ f (fun j ↦ w ⟨j.val, fun hji ↦ ((hi j.val).mpr hji) j.property⟩), fun x ↦ ?_⟩
    rw [hfg x, mul_comm]
    congr 1
    congr 1
    ext ⟨j, hj⟩
    change x j = x i
    rw [(hi j).mp hj]

/-- `partitionRank diagWitness32 = 2`. -/
theorem partitionRank_diagWitness32 : partitionRank diagWitness32 = 2 := by
  have hle_srank : sliceRank diagWitness32 ≤ 2 :=
    (sliceRank_le_modeFlatteningRank 0 diagWitness32).trans_eq
      (modeFlatteningRank_diagWitness32 0)
  have hle : partitionRank diagWitness32 ≤ 2 :=
    (partitionRank_le_sliceRank (by decide) diagWitness32).trans hle_srank
  refine le_antisymm hle ?_
  by_contra hlt
  have hpr1 : HasPartitionRankLe diagWitness32 1 :=
    (partitionRank_le_iff (by decide)).mp (by omega)
  rcases hpr1 with ⟨m, S, hm, hS, hsum⟩
  interval_cases m
  · have h0 : diagWitness32 (fun _ ↦ 0) = 0 := by simp [hsum]
    simp [diagWitness32] at h0
  · have hS0 : S 0 = diagWitness32 := by ext x; simpa using (congr_fun hsum x).symm
    obtain ⟨i, hi⟩ := isSlice_of_isPartitionRankOne_fin3 (hS0 ▸ hS 0)
    have hfrank_le := (isModeSlice_iff_modeFlatteningRank_le_one i diagWitness32).mp hi
    have hfrank_eq := modeFlatteningRank_diagWitness32 i
    omega

/-- `sliceRank diagWitness32 = 2`. -/
theorem sliceRank_diagWitness32 : sliceRank diagWitness32 = 2 := by
  refine le_antisymm
    ((sliceRank_le_modeFlatteningRank 0 diagWitness32).trans_eq
      (modeFlatteningRank_diagWitness32 0)) ?_
  exact (partitionRank_diagWitness32).symm.trans_le
    (partitionRank_le_sliceRank (by decide) diagWitness32)

/-- `partitionRank singleDiagWitness32 = 1`, witnessing sharpness of the nonzero-diagonal-entries
hypothesis in `IsDiagonalTensor`. -/
theorem partitionRank_singleDiagWitness32 : partitionRank singleDiagWitness32 = 1 := by
  have hslice : IsModeSlice 0 singleDiagWitness32 := by
    refine ⟨fun u ↦ if u = 0 then 1 else 0,
      fun w ↦ if w ⟨1, by decide⟩ = 0 ∧ w ⟨2, by decide⟩ = 0 then 1 else 0, fun x ↦ ?_⟩
    simp [singleDiagWitness32]
    grind
  have hle : partitionRank singleDiagWitness32 ≤ 1 :=
    (hslice.isPartitionRankOne (by decide)).hasPartitionRankLe_one.partitionRank_le
  have hne0 : partitionRank singleDiagWitness32 ≠ 0 := by
    intro h0
    have hzero : singleDiagWitness32 = 0 :=
      hasPartitionRankLe_zero_iff.mp ((partitionRank_le_iff (by decide)).mp h0.le)
    have hval : singleDiagWitness32 (fun _ ↦ 0) = 0 := congr_fun hzero (fun _ ↦ 0)
    simp [singleDiagWitness32] at hval
  omega

/-- `partitionRank constOneWitness32 = 1`. -/
theorem partitionRank_constOneWitness32 : partitionRank constOneWitness32 = 1 := by
  have hslice : IsModeSlice 0 constOneWitness32 :=
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp [constOneWitness32]⟩
  have hle : partitionRank constOneWitness32 ≤ 1 :=
    (hslice.isPartitionRankOne (by decide)).hasPartitionRankLe_one.partitionRank_le
  have hne0 : partitionRank constOneWitness32 ≠ 0 := by
    intro h0
    have hzero : constOneWitness32 = 0 :=
      hasPartitionRankLe_zero_iff.mp ((partitionRank_le_iff (by decide)).mp h0.le)
    have hval : constOneWitness32 (fun _ ↦ 0) = 0 := congr_fun hzero (fun _ ↦ 0)
    simp [constOneWitness32] at hval
  omega

end Benchmarks

end PaperLib.Function
