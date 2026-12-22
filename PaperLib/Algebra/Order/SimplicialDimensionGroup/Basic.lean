module

public import PaperLib.Algebra.Order.DimensionGroup
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Simplicial Direct Limits and Projective Weight-Sequence State Spaces

This module develops simplicial direct limits (`Order.SimplicialLimitGroup`,
`Order.simplicialLimitCone`) along nonnegative integer matrices, proves that every such inductive
limit is a dimension group with inherited order units (`Order.isOrderUnit_simplicialOf_zero`), and
establishes the canonical state-space bijection with projective nonnegative weight sequences
(`Order.dimensionStateSimplicialEquivWeightSeq`).

## Main declarations
- `Order.stdSimplicialCone`, `Order.mulVec_mem_stdSimplicialCone`, `Order.simplicialTransMatrix`,
  `Order.simplicialTransMatrix_nonneg`, `Order.simplicialTransMap`, `Order.SimplicialLimitGroup`,
  `Order.simplicialOf`, `Order.exists_simplicialOf`, `Order.simplicialLimitCone`,
  `Order.isPointed_simplicialLimitCone`, `Order.simplicialOrderHom`,
  `Order.isDimensionGroup_withCone_simplicialLimitCone`, `Order.isOrderUnit_simplicialOf_zero`,
  `Order.isOrderUnit_simplicialOf_zero_of_step`,
  `Order.isOrderUnit_simplicialOf_zero_of_no_zero_row`, `Order.IsSimplicialWeightSeq`,
  `Order.SimplicialWeightSeq`, `Order.weightStageLinearMap`,
  `Order.dimensionStateSimplicialEquivWeightSeq`
-/

@[expose] public section

namespace Order

section SimplicialDirectLimit
/-- The standard simplicial cone `ℤ_+^m = {x ∈ ℤ^m | ∀ i, 0 ≤ x i}`. -/
def stdSimplicialCone (m : ℕ) : AddSubmonoid (Fin m → ℤ) where
  carrier := {x | ∀ i, 0 ≤ x i}; zero_mem' _ := le_rfl; add_mem' ha hb i := add_nonneg (ha i) (hb i)

/-- Definitional carrier formula for `Order.stdSimplicialCone`. -/
theorem stdSimplicialCone_def (m : ℕ) :
    (stdSimplicialCone m : Set (Fin m → ℤ)) = {x | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization of `Order.stdSimplicialCone`. -/
@[simp, grind =] theorem mem_stdSimplicialCone_iff {m : ℕ} {x : Fin m → ℤ} :
    x ∈ stdSimplicialCone m ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Left multiplication by an entrywise nonnegative integer matrix preserves
`Order.stdSimplicialCone`. -/
theorem mulVec_mem_stdSimplicialCone {m n : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : ∀ i j, 0 ≤ A i j) {x : Fin m → ℤ} (hx : x ∈ stdSimplicialCone m) :
    A.mulVec x ∈ stdSimplicialCone n := by
  intro i; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)

/-- Composite transition matrix `M_{j-1} ⋯ M_i : Matrix (Fin (r j)) (Fin (r i)) ℤ` for `i ≤ j`. -/
def simplicialTransMatrix (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) :
    ∀ (i j : ℕ), i ≤ j → Matrix (Fin (r j)) (Fin (r i)) ℤ
  | _, 0, hij => Nat.eq_zero_of_le_zero hij ▸ 1
  | i, j + 1, hij => if h : i = j + 1 then h ▸ 1
    else M j * simplicialTransMatrix r M i j (Nat.le_of_lt_succ (lt_of_le_of_ne hij h))

/-- The self-transition matrix `simplicialTransMatrix r M i i le_rfl` is the identity matrix. -/
@[simp] theorem simplicialTransMatrix_self (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (i : ℕ) :
    simplicialTransMatrix r M i i le_rfl = 1 := by cases i <;> simp [simplicialTransMatrix]

private lemma simplicialTransMatrix_eq_self (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (i : ℕ) (hii : i ≤ i) :
    simplicialTransMatrix r M i i hii = 1 := simplicialTransMatrix_self r M i

/-- Step recurrence `simplicialTransMatrix r M i (j + 1) = M j * simplicialTransMatrix r M i j`
for `i ≤ j`. -/
theorem simplicialTransMatrix_succ_of_le (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) {i j : ℕ} (hij : i ≤ j) :
    simplicialTransMatrix r M i (j + 1) (Nat.le_succ_of_le hij) =
      M j * simplicialTransMatrix r M i j hij := by
  simp [simplicialTransMatrix, show i ≠ j + 1 by omega]

/-- Single-step transition matrix `simplicialTransMatrix r M k (k + 1)` equals `M k`. -/
@[simp] theorem simplicialTransMatrix_step (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (k : ℕ) :
    simplicialTransMatrix r M k (k + 1) (Nat.le_succ k) = M k := by
  rw [simplicialTransMatrix_succ_of_le r M le_rfl, simplicialTransMatrix_self, Matrix.mul_one]

/-- Cocycle multiplicativity of `Order.simplicialTransMatrix` for `i ≤ j ≤ k`. -/
theorem simplicialTransMatrix_mul (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    simplicialTransMatrix r M j k hjk * simplicialTransMatrix r M i j hij =
      simplicialTransMatrix r M i k (hij.trans hjk) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjk; obtain rfl := Nat.eq_zero_of_le_zero hij; simp
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; rw [simplicialTransMatrix_eq_self, Matrix.one_mul]
    · have hjm' := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjm)
      rw [simplicialTransMatrix_succ_of_le r M hjm',
        simplicialTransMatrix_succ_of_le r M (hij.trans hjm'), Matrix.mul_assoc, ih hjm']

/-- Composite transition matrices of an entrywise nonnegative integer matrix system are entrywise
nonnegative. -/
theorem simplicialTransMatrix_nonneg {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ}
    (hM : ∀ k a b, 0 ≤ M k a b) {i j : ℕ} (hij : i ≤ j) :
    ∀ a b, 0 ≤ simplicialTransMatrix r M i j hij a b := by
  have hone : ∀ {n : ℕ} (a b : Fin n), 0 ≤ (1 : Matrix (Fin n) (Fin n) ℤ) a b := fun a b ↦ by
    by_cases hab : a = b
    · rw [hab, Matrix.one_apply_eq]; exact zero_le_one
    · rw [Matrix.one_apply_ne hab]
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; intro a b; simp [hone]
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; intro a b; rw [simplicialTransMatrix_eq_self]; exact hone a b
    · have him' := Nat.le_of_lt_succ (lt_of_le_of_ne hij him)
      intro a b; rw [simplicialTransMatrix_succ_of_le r M him', Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hM m a c) (ih him' c b)

/-- Stage-to-stage `ℤ`-linear transition map `(Fin (r i) → ℤ) →ₗ[ℤ] (Fin (r j) → ℤ)`. -/
def simplicialTransMap (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (i j : ℕ) (hij : i ≤ j) : (Fin (r i) → ℤ) →ₗ[ℤ] (Fin (r j) → ℤ) :=
  Matrix.mulVecLin (simplicialTransMatrix r M i j hij)

/-- Definitional formula for `Order.simplicialTransMap`. -/
theorem simplicialTransMap_def (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (i j : ℕ) (hij : i ≤ j) :
    simplicialTransMap r M i j hij = Matrix.mulVecLin (simplicialTransMatrix r M i j hij) := rfl

/-- Evaluation formula for `Order.simplicialTransMap` via matrix-vector multiplication. -/
@[simp, grind =] theorem simplicialTransMap_apply (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (i j : ℕ) (hij : i ≤ j) (x : Fin (r i) → ℤ) :
    simplicialTransMap r M i j hij x = (simplicialTransMatrix r M i j hij).mulVec x := rfl

/-- `Order.simplicialTransMap` forms a `DirectedSystem` over `ℕ`. -/
instance instDirectedSystemSimplicialTransMap (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) :
    DirectedSystem (fun k ↦ Fin (r k) → ℤ) (fun i j h ↦ simplicialTransMap r M i j h) :=
  ⟨fun _ _ ↦ by simp [simplicialTransMap],
   fun hij hjk _ ↦ by simp [simplicialTransMap, Matrix.mulVec_mulVec, simplicialTransMatrix_mul]⟩

/-- Algebraic direct limit `lim_k ℤ^{r_k}` of a simplicial transition system `(r, M)`. -/
abbrev SimplicialLimitGroup (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) : Type :=
  DirectLimit (fun k ↦ Fin (r k) → ℤ) (simplicialTransMap r M)

/-- Canonical `ℤ`-linear map `ι_k : (Fin (r k) → ℤ) →ₗ[ℤ] SimplicialLimitGroup r M`. -/
noncomputable def simplicialOf (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (k : ℕ) : (Fin (r k) → ℤ) →ₗ[ℤ] SimplicialLimitGroup r M :=
  DirectLimit.Module.of ℤ ℕ (fun k ↦ Fin (r k) → ℤ) (simplicialTransMap r M) k

/-- Definitional formula for `Order.simplicialOf`. -/
theorem simplicialOf_def (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (k : ℕ) :
    simplicialOf r M k =
      DirectLimit.Module.of ℤ ℕ (fun k ↦ Fin (r k) → ℤ) (simplicialTransMap r M) k := rfl

/-- Compatibility of `Order.simplicialOf` with `Order.simplicialTransMap` for `i ≤ j`. -/
theorem simplicialOf_transMap (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    {i j : ℕ} (hij : i ≤ j) (x : Fin (r i) → ℤ) :
    simplicialOf r M j (simplicialTransMap r M i j hij x) = simplicialOf r M i x :=
  DirectLimit.Module.of_f

/-- One-step compatibility `ι_{k+1}(M_k x) = ι_k(x)` for `Order.simplicialOf`. -/
@[simp] theorem simplicialOf_step (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (k : ℕ) (x : Fin (r k) → ℤ) :
    simplicialOf r M (k + 1) ((M k).mulVec x) = simplicialOf r M k x := by
  simpa [simplicialTransMap] using simplicialOf_transMap r M (Nat.le_succ k) x

/-- Every element of `Order.SimplicialLimitGroup r M` is represented at some finite stage `k` by
`Order.simplicialOf r M k`. -/
theorem exists_simplicialOf (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (g : SimplicialLimitGroup r M) : ∃ (k : ℕ) (x : Fin (r k) → ℤ), g = simplicialOf r M k x :=
  DirectLimit.exists_eq_mk _ g

private lemma simplicialOf_eq_iff (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    {i j : ℕ} (x : Fin (r i) → ℤ) (y : Fin (r j) → ℤ) :
    simplicialOf r M i x = simplicialOf r M j y ↔ ∃ (k : ℕ) (hik : i ≤ k) (hjk : j ≤ k),
      simplicialTransMap r M i k hik x = simplicialTransMap r M j k hjk y := Quotient.eq

/-- Inductive positive cone `G⁺ = ⋃_{k ≥ 0} ι_k(ℤ_+^{r_k})` inside `SimplicialLimitGroup r M`. -/
noncomputable def simplicialLimitCone (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (hM : ∀ k a b, 0 ≤ M k a b) : AddSubmonoid (SimplicialLimitGroup r M) where
  carrier := ⋃ k : ℕ, simplicialOf r M k '' (stdSimplicialCone (r k) : Set (Fin (r k) → ℤ))
  zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, fun _ ↦ le_rfl, map_zero _⟩
  add_mem' {a b} ha hb := by
    obtain ⟨k₁, x₁, hx₁, rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨k₂, x₂, hx₂, rfl⟩ := Set.mem_iUnion.mp hb
    refine Set.mem_iUnion.mpr
      ⟨max k₁ k₂, simplicialTransMap r M k₁ _ (le_max_left _ _) x₁ +
        simplicialTransMap r M k₂ _ (le_max_right _ _) x₂,
        (stdSimplicialCone _).add_mem
          (mulVec_mem_stdSimplicialCone (simplicialTransMatrix_nonneg hM _) hx₁)
          (mulVec_mem_stdSimplicialCone (simplicialTransMatrix_nonneg hM _) hx₂), ?_⟩
    rw [map_add, simplicialOf_transMap, simplicialOf_transMap]

/-- Definitional carrier formula for `Order.simplicialLimitCone`. -/
theorem simplicialLimitCone_def (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (hM : ∀ k a b, 0 ≤ M k a b) :
    (simplicialLimitCone r M hM : Set (SimplicialLimitGroup r M)) =
      ⋃ k : ℕ, simplicialOf r M k '' (stdSimplicialCone (r k) : Set (Fin (r k) → ℤ)) := rfl

/-- Membership characterization of `Order.simplicialLimitCone`. -/
@[simp, grind =] theorem mem_simplicialLimitCone_iff {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {hM : ∀ k a b, 0 ≤ M k a b}
    {g : SimplicialLimitGroup r M} :
    g ∈ simplicialLimitCone r M hM ↔
      ∃ (k : ℕ) (x : Fin (r k) → ℤ), x ∈ stdSimplicialCone (r k) ∧ simplicialOf r M k x = g := by
  simp [simplicialLimitCone]

private lemma simplicialOf_mem_simplicialLimitCone_iff {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} (hM : ∀ k a b, 0 ≤ M k a b)
    {k : ℕ} {x : Fin (r k) → ℤ} :
    simplicialOf r M k x ∈ simplicialLimitCone r M hM ↔
      ∃ (m : ℕ) (hkm : k ≤ m), simplicialTransMap r M k m hkm x ∈ stdSimplicialCone (r m) := by
  rw [mem_simplicialLimitCone_iff]
  refine ⟨fun ⟨j, y, hy, heq⟩ ↦ ?_, fun ⟨m, hkm, hmem⟩ ↦
    ⟨m, simplicialTransMap r M k m hkm x, hmem, simplicialOf_transMap r M hkm x⟩⟩
  obtain ⟨m, hjm, hkm, hmap⟩ := (simplicialOf_eq_iff r M y x).mp heq
  exact ⟨m, hkm, hmap ▸ mulVec_mem_stdSimplicialCone (simplicialTransMatrix_nonneg hM hjm) hy⟩

/-- For any nonnegative integer matrix system, `simplicialLimitCone r M hM` is pointed. -/
theorem isPointed_simplicialLimitCone (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b) :
    (simplicialLimitCone r M hM).IsPointed := by
  intro g hg hng; obtain ⟨k, x, rfl⟩ := exists_simplicialOf r M g; rw [← map_neg] at hng
  obtain ⟨m₁, hkm₁, hm₁⟩ := (simplicialOf_mem_simplicialLimitCone_iff hM).mp hg
  obtain ⟨m₂, hkm₂, hm₂⟩ := (simplicialOf_mem_simplicialLimitCone_iff hM).mp hng
  let m := max m₁ m₂; have hkm : k ≤ m := hkm₁.trans (le_max_left _ _)
  have hpos : simplicialTransMap r M k m hkm x ∈ stdSimplicialCone (r m) := by
    rw [← DirectedSystem.map_map' (simplicialTransMap r M) hkm₁ (le_max_left _ _) x]
    exact mulVec_mem_stdSimplicialCone (simplicialTransMatrix_nonneg hM _) hm₁
  have hneg : -(simplicialTransMap r M k m hkm x) ∈ stdSimplicialCone (r m) := by
    rw [← map_neg, ← DirectedSystem.map_map' (simplicialTransMap r M) hkm₂ (le_max_right _ _) (-x)]
    exact mulVec_mem_stdSimplicialCone (simplicialTransMatrix_nonneg hM _) hm₂
  rw [← simplicialOf_transMap r M hkm x,
    show simplicialTransMap r M k m hkm x = 0 from
      funext fun i ↦ le_antisymm (neg_nonneg.mp (hneg i)) (hpos i), map_zero]

/-- Registered `Fact` instance for `Order.isPointed_simplicialLimitCone`. -/
instance instFactIsPointedSimplicialLimitCone (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b) :
    Fact (simplicialLimitCone r M hM).IsPointed := ⟨isPointed_simplicialLimitCone r M hM⟩

/-- Monotone stage homomorphism `(Fin (r k) → ℤ) →+o WithCone (simplicialLimitCone r M hM)`. -/
noncomputable def simplicialOrderHom (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b) (k : ℕ) :
    (Fin (r k) → ℤ) →+o WithCone (simplicialLimitCone r M hM) where
  toAddMonoidHom := (WithCone.toCone (simplicialLimitCone r M hM)).toAddMonoidHom.comp
    (simplicialOf r M k).toAddMonoidHom
  monotone' a b hab := by
    rw [WithCone.le_iff_sub_mem]
    change simplicialOf r M k b - simplicialOf r M k a ∈ simplicialLimitCone r M hM
    rw [← map_sub]
    exact mem_simplicialLimitCone_iff.mpr ⟨k, b - a, fun i ↦ sub_nonneg.mpr (hab i), rfl⟩

/-- Unwrapped evaluation formula for `Order.simplicialOrderHom`. -/
@[simp] theorem ofCone_simplicialOrderHom_apply (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b)
    (k : ℕ) (x : Fin (r k) → ℤ) :
    WithCone.ofCone (simplicialLimitCone r M hM) (simplicialOrderHom r M hM k x) =
      simplicialOf r M k x := rfl

/-- Every simplicial direct limit along nonnegative integer matrices is a dimension group. -/
theorem isDimensionGroup_withCone_simplicialLimitCone (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b) :
    IsDimensionGroup (WithCone (simplicialLimitCone r M hM)) := by
  rw [isDimensionGroup_iff, WithCone.isDirectedOrder_iff, WithCone.hasRieszInterpolation_iff_cone,
    WithCone.isUnperforated_iff_nsmulSaturated, AddSubmonoid.nsmulSaturated_iff_nsmul]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro g; obtain ⟨k, x, rfl⟩ := exists_simplicialOf r M g
    refine ⟨simplicialOf r M k fun i ↦ max (x i) 0,
      mem_simplicialLimitCone_iff.mpr ⟨k, _, fun _ ↦ le_max_right _ _, rfl⟩,
      simplicialOf r M k fun i ↦ max (-x i) 0,
      mem_simplicialLimitCone_iff.mpr ⟨k, _, fun _ ↦ le_max_right _ _, rfl⟩, ?_⟩
    rw [← map_sub]; congr 1; ext i; simp only [Pi.sub_apply]; omega
  · intro x₁ x₂ y₁ y₂ h11 h21 h12 h22
    obtain ⟨k₁, u₁, rfl⟩ := exists_simplicialOf r M x₁
    obtain ⟨k₂, u₂, rfl⟩ := exists_simplicialOf r M x₂
    obtain ⟨k₃, v₁, rfl⟩ := exists_simplicialOf r M y₁
    obtain ⟨k₄, v₂, rfl⟩ := exists_simplicialOf r M y₂
    let k := max (max k₁ k₂) (max k₃ k₄)
    have hk₁ : k₁ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hk₂ : k₂ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hk₃ : k₃ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hk₄ : k₄ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    let u₁' := simplicialTransMap r M k₁ k hk₁ u₁
    let u₂' := simplicialTransMap r M k₂ k hk₂ u₂
    let v₁' := simplicialTransMap r M k₃ k hk₃ v₁
    let v₂' := simplicialTransMap r M k₄ k hk₄ v₂
    rw [← simplicialOf_transMap r M hk₁ u₁] at h11 h21 ⊢
    rw [← simplicialOf_transMap r M hk₂ u₂] at h12 h22 ⊢
    rw [← simplicialOf_transMap r M hk₃ v₁] at h11 h12 ⊢
    rw [← simplicialOf_transMap r M hk₄ v₂] at h21 h22 ⊢
    rw [← map_sub, simplicialOf_mem_simplicialLimitCone_iff hM] at h11 h21 h12 h22
    obtain ⟨m₁, hm₁, hc₁⟩ := h11; obtain ⟨m₂, hm₂, hc₂⟩ := h21
    obtain ⟨m₃, hm₃, hc₃⟩ := h12; obtain ⟨m₄, hm₄, hc₄⟩ := h22
    let m := max (max m₁ m₂) (max m₃ m₄)
    have hkm : k ≤ m := hm₁.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hpush : ∀ {m₀ : ℕ} (hm₀ : k ≤ m₀) (h₀m : m₀ ≤ m) {u v : Fin (r k) → ℤ},
        simplicialTransMap r M k m₀ hm₀ (v - u) ∈ stdSimplicialCone (r m₀) →
        simplicialTransMap r M k m hkm v - simplicialTransMap r M k m hkm u ∈
          stdSimplicialCone (r m) := by
      intro m₀ hm₀ h₀m u v hc
      rw [← map_sub, ← DirectedSystem.map_map' (simplicialTransMap r M) hm₀ h₀m]
      exact mulVec_mem_stdSimplicialCone (simplicialTransMatrix_nonneg hM h₀m) hc
    have hV₁U₁ := hpush hm₁ ((le_max_left _ _).trans (le_max_left _ _)) hc₁
    have hV₂U₁ := hpush hm₂ ((le_max_right _ _).trans (le_max_left _ _)) hc₂
    have hV₁U₂ := hpush hm₃ ((le_max_left _ _).trans (le_max_right _ _)) hc₃
    have hV₂U₂ := hpush hm₄ ((le_max_right _ _).trans (le_max_right _ _)) hc₄
    set U₁ := simplicialTransMap r M k m hkm u₁'
    set U₂ := simplicialTransMap r M k m hkm u₂'
    set V₁ := simplicialTransMap r M k m hkm v₁'
    set V₂ := simplicialTransMap r M k m hkm v₂'
    let Z : Fin (r m) → ℤ := fun i ↦ max (U₁ i) (U₂ i)
    refine ⟨simplicialOf r M m Z, ?_, ?_, ?_, ?_⟩
    · rw [← simplicialOf_transMap r M hkm u₁', ← map_sub]
      exact mem_simplicialLimitCone_iff.mpr ⟨m, Z - U₁, fun i ↦ by simp [Z], rfl⟩
    · rw [← simplicialOf_transMap r M hkm u₂', ← map_sub]
      exact mem_simplicialLimitCone_iff.mpr ⟨m, Z - U₂, fun i ↦ by simp [Z], rfl⟩
    · rw [← simplicialOf_transMap r M hkm v₁', ← map_sub]
      refine mem_simplicialLimitCone_iff.mpr ⟨m, V₁ - Z, fun i ↦ ?_, rfl⟩
      have a1 : 0 ≤ V₁ i - U₁ i := hV₁U₁ i; have a2 : 0 ≤ V₁ i - U₂ i := hV₁U₂ i
      simp only [Z, Pi.sub_apply]; omega
    · rw [← simplicialOf_transMap r M hkm v₂', ← map_sub]
      refine mem_simplicialLimitCone_iff.mpr ⟨m, V₂ - Z, fun i ↦ ?_, rfl⟩
      have a1 : 0 ≤ V₂ i - U₁ i := hV₂U₁ i; have a2 : 0 ≤ V₂ i - U₂ i := hV₂U₂ i
      simp only [Z, Pi.sub_apply]; omega
  · intro n g hng; rcases eq_or_ne n 0 with rfl | hn; · exact Or.inl rfl
    right; obtain ⟨k, x, rfl⟩ := exists_simplicialOf r M g
    rw [← map_nsmul, simplicialOf_mem_simplicialLimitCone_iff hM] at hng
    obtain ⟨m, hkm, hm⟩ := hng
    rw [map_nsmul] at hm
    refine (simplicialOf_mem_simplicialLimitCone_iff hM).mpr ⟨m, hkm, fun i ↦ ?_⟩
    have hi : 0 ≤ (n : ℤ) * (simplicialTransMap r M k m hkm x i) := by
      simpa [nsmul_eq_mul] using hm i
    have hn' : (0 : ℤ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); nlinarith

/-- Order-unit inheritance: if for every stage `k` some multiple `m_k • M_{0, k} u₀` has strictly
positive coordinates, then `ι_0(u₀)` is an order unit of `WithCone (simplicialLimitCone r M hM)`. -/
theorem isOrderUnit_simplicialOf_zero {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {hM : ∀ k a b, 0 ≤ M k a b}
    {u₀ : Fin (r 0) → ℤ}
    (hpos : ∀ k : ℕ, ∃ m : ℕ, ∀ i : Fin (r k),
      1 ≤ (m • simplicialTransMap r M 0 k (Nat.zero_le k) u₀) i) :
    IsOrderUnit (simplicialOrderHom r M hM 0 u₀) := by
  change IsOrderUnit (WithCone.toCone (simplicialLimitCone r M hM) (simplicialOf r M 0 u₀))
  rw [WithCone.isOrderUnit_toCone_iff]
  have hu₀_nn : ∀ i : Fin (r 0), 0 ≤ u₀ i := fun i ↦ by
    obtain ⟨m, hm⟩ := hpos 0
    have hmi : 1 ≤ (m : ℤ) * u₀ i := by simpa [simplicialTransMap, nsmul_eq_mul] using hm i
    rcases eq_or_ne m 0 with rfl | hne; · simp at hmi
    have hm_pos : (0 : ℤ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne); nlinarith
  refine ⟨mem_simplicialLimitCone_iff.mpr ⟨0, u₀, hu₀_nn, rfl⟩, fun g ↦ ?_⟩
  obtain ⟨k, x, rfl⟩ := exists_simplicialOf r M g; obtain ⟨m, hm⟩ := hpos k
  let N : ℕ := ∑ j : Fin (r k), (x j).natAbs
  have hbd : ∀ y : Fin (r k) → ℤ, (∀ i, (y i).natAbs ≤ N) →
      simplicialOf r M k ((N * m) • simplicialTransMap r M 0 k (Nat.zero_le k) u₀ + y) ∈
        simplicialLimitCone r M hM := fun y hy ↦
    mem_simplicialLimitCone_iff.mpr ⟨k, _, fun i ↦ by
      have h1 : 1 ≤ (m : ℤ) * simplicialTransMap r M 0 k (Nat.zero_le k) u₀ i := by
        simpa [nsmul_eq_mul] using hm i
      have h2 : ((y i).natAbs : ℤ) ≤ N := Nat.cast_le.mpr (hy i)
      have h3 : -((y i).natAbs : ℤ) ≤ y i := by omega
      change 0 ≤ ((N * m : ℕ) : ℤ) * simplicialTransMap r M 0 k (Nat.zero_le k) u₀ i + y i
      push_cast; nlinarith, rfl⟩
  have hle_N : ∀ i : Fin (r k), (x i).natAbs ≤ N := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨N * m, ?_, ?_⟩
  · rw [← simplicialOf_transMap r M (Nat.zero_le k) u₀, ← map_nsmul, ← map_sub, sub_eq_add_neg]
    exact hbd (-x) fun i ↦ by simpa using hle_N i
  · rw [← simplicialOf_transMap r M (Nat.zero_le k) u₀, ← map_nsmul, ← map_add]
    exact hbd x hle_N

/-- Step-invariant specialization: when `u_k ∈ ℤ_{>0}^{r_k}` satisfies `M_k u_k = u_{k+1}`,
`ι_0(u_0)` is an order unit. -/
theorem isOrderUnit_simplicialOf_zero_of_step {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {hM : ∀ k a b, 0 ≤ M k a b}
    {u : ∀ k, Fin (r k) → ℤ} (hu_pos : ∀ k i, 1 ≤ u k i)
    (hu_step : ∀ k, (M k).mulVec (u k) = u (k + 1)) :
    IsOrderUnit (simplicialOrderHom r M hM 0 (u 0)) := by
  refine isOrderUnit_simplicialOf_zero fun k ↦ ⟨1, ?_⟩
  have heq : simplicialTransMap r M 0 k (Nat.zero_le k) (u 0) = u k := by
    induction k with
    | zero => simp [simplicialTransMap]
    | succ k ih => rw [simplicialTransMap_apply, simplicialTransMatrix_succ_of_le r M
        (Nat.zero_le k), ← Matrix.mulVec_mulVec, ← simplicialTransMap_apply, ih, hu_step k]
  rw [one_smul, heq]; exact hu_pos k

/-- Non-vanishing-row specialization: when `u₀ ∈ ℤ_{>0}^{r_0}` and no `M_k` has a zero row,
`ι_0(u₀)` is an order unit. -/
theorem isOrderUnit_simplicialOf_zero_of_no_zero_row {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {hM : ∀ k a b, 0 ≤ M k a b}
    {u₀ : Fin (r 0) → ℤ} (hu₀ : ∀ i, 1 ≤ u₀ i)
    (hrow : ∀ k (i : Fin (r (k + 1))), ∃ j : Fin (r k), 1 ≤ M k i j) :
    IsOrderUnit (simplicialOrderHom r M hM 0 u₀) := by
  refine isOrderUnit_simplicialOf_zero fun k ↦ ⟨1, ?_⟩
  rw [one_smul]; induction k with
  | zero => intro i; simpa [simplicialTransMap] using hu₀ i
  | succ k ih =>
    intro i; obtain ⟨j₀, hj₀⟩ := hrow k i
    rw [simplicialTransMap_apply, simplicialTransMatrix_succ_of_le r M (Nat.zero_le k),
      ← Matrix.mulVec_mulVec, ← simplicialTransMap_apply, Matrix.mulVec, dotProduct]
    exact (by have := ih j₀; nlinarith :
      1 ≤ M k i j₀ * simplicialTransMap r M 0 k (Nat.zero_le k) u₀ j₀).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hM k i j) (zero_le_one.trans (ih j)))
        (Finset.mem_univ j₀))

/-- Predicate characterizing projective nonnegative weight sequences `(w_k)_{k ≥ 0}`. -/
def IsSimplicialWeightSeq (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (u₀ : Fin (r 0) → ℤ) (w : ∀ k, Fin (r k) → ℝ) : Prop :=
  (∀ k i, 0 ≤ w k i) ∧ (∀ k, ((M k).transpose.map (Int.cast : ℤ → ℝ)).mulVec (w (k + 1)) = w k) ∧
    ∑ i, w 0 i * (u₀ i : ℝ) = 1

/-- Definitional formula for `Order.IsSimplicialWeightSeq`. -/
theorem isSimplicialWeightSeq_def (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (u₀ : Fin (r 0) → ℤ) (w : ∀ k, Fin (r k) → ℝ) :
    IsSimplicialWeightSeq r M u₀ w = ((∀ k i, 0 ≤ w k i) ∧
      (∀ k, ((M k).transpose.map (Int.cast : ℤ → ℝ)).mulVec (w (k + 1)) = w k) ∧
      ∑ i, w 0 i * (u₀ i : ℝ) = 1) := rfl

/-- Characterization of `Order.IsSimplicialWeightSeq`. -/
@[simp, grind =] theorem isSimplicialWeightSeq_iff {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {u₀ : Fin (r 0) → ℤ}
    {w : ∀ k, Fin (r k) → ℝ} :
    IsSimplicialWeightSeq r M u₀ w ↔ (∀ k i, 0 ≤ w k i) ∧
      (∀ k, ((M k).transpose.map (Int.cast : ℤ → ℝ)).mulVec (w (k + 1)) = w k) ∧
      ∑ i, w 0 i * (u₀ i : ℝ) = 1 := Iff.rfl

/-- Positive non-vacuity witness for `Order.IsSimplicialWeightSeq`: on the stationary
identity system of rank `2` with `u₀ = (1, 1)`, the constant sequence `(1/2, 1/2)` is a
projective weight sequence. -/
theorem isSimplicialWeightSeq_const_half :
    IsSimplicialWeightSeq (fun _ ↦ 2) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ![1, 1]
      (fun _ _ ↦ (1 / 2 : ℝ)) := by
  refine ⟨fun _ _ ↦ by positivity, fun _ ↦ funext fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; norm_num

/-- Negative non-tautology witness for `Order.IsSimplicialWeightSeq`: the identically zero
sequence fails the unit normalization condition `∑ i, w 0 i * u₀ i = 1`. -/
theorem not_isSimplicialWeightSeq_zero :
    ¬ IsSimplicialWeightSeq (fun _ ↦ 2) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ![1, 1]
      (fun _ _ ↦ (0 : ℝ)) := by
  rintro ⟨-, -, hsum⟩
  simp at hsum

/-- Subtype of projective nonnegative weight sequences for `(r, M, u₀)`. -/
def SimplicialWeightSeq (r : ℕ → ℕ) (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ)
    (u₀ : Fin (r 0) → ℤ) : Type := {w : ∀ k, Fin (r k) → ℝ // IsSimplicialWeightSeq r M u₀ w}

/-- Multi-stage compatibility `((T_{i,j})ᵀ).mulVec (w j) = w i` for a projective weight sequence
`w` and `i ≤ j`. -/
lemma weight_transMatrix_mulVec {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {u₀ : Fin (r 0) → ℤ}
    {w : ∀ k, Fin (r k) → ℝ} (hw : IsSimplicialWeightSeq r M u₀ w) {i j : ℕ} (hij : i ≤ j) :
    ((simplicialTransMatrix r M i j hij).transpose.map (Int.cast : ℤ → ℝ)).mulVec (w j) = w i := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hij
    rw [simplicialTransMatrix_eq_self, Matrix.transpose_one,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him
      rw [simplicialTransMatrix_eq_self, Matrix.transpose_one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]
    · have him' := Nat.le_of_lt_succ (lt_of_le_of_ne hij him)
      rw [simplicialTransMatrix_succ_of_le r M him', Matrix.transpose_mul,
        show ((simplicialTransMatrix r M i m him').transpose * (M m).transpose).map
            (Int.cast : ℤ → ℝ) =
          (simplicialTransMatrix r M i m him').transpose.map Int.cast *
            (M m).transpose.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℝ),
        ← Matrix.mulVec_mulVec, hw.2.1 m, ih him']

/-- Stage-`k` `ℤ`-linear functional `x ↦ ∑ i, (x i : ℝ) * w k i`. -/
def weightStageLinearMap {r : ℕ → ℕ} (w : ∀ k, Fin (r k) → ℝ) (k : ℕ) :
    (Fin (r k) → ℤ) →ₗ[ℤ] ℝ :=
  ⟨⟨fun x ↦ ∑ i, (x i : ℝ) * w k i, fun _ _ ↦ by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]⟩, fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul,
      Finset.mul_sum, mul_assoc]⟩

/-- Evaluation formula for `Order.weightStageLinearMap`. -/
@[simp] theorem weightStageLinearMap_apply {r : ℕ → ℕ} (w : ∀ k, Fin (r k) → ℝ) (k : ℕ)
    (x : Fin (r k) → ℤ) : weightStageLinearMap w k x = ∑ i, (x i : ℝ) * w k i := rfl

/-- Stage compatibility of `Order.weightStageLinearMap w` along `Order.simplicialTransMap`. -/
lemma weightStageLinearMap_compat {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {u₀ : Fin (r 0) → ℤ}
    {w : ∀ k, Fin (r k) → ℝ} (hw : IsSimplicialWeightSeq r M u₀ w)
    (i j : ℕ) (hij : i ≤ j) (x : Fin (r i) → ℤ) :
    weightStageLinearMap w j (simplicialTransMap r M i j hij x) = weightStageLinearMap w i x := by
  dsimp [weightStageLinearMap]; rw [← weight_transMatrix_mulVec hw hij]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, Matrix.transpose_apply, Matrix.map_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma addHom_apply_pi_sum {m : ℕ} (φ : (Fin m → ℤ) →+ ℝ) (x : Fin m → ℤ) :
    φ x = ∑ i : Fin m, (x i : ℝ) * φ (Pi.single i 1) := by
  conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : ℤ) from
    funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, zsmul_eq_mul]

private lemma lift_weightStage_simplicialOf {r : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ} {u₀ : Fin (r 0) → ℤ}
    {w : ∀ k, Fin (r k) → ℝ} (hw : IsSimplicialWeightSeq r M u₀ w) (k : ℕ) (x : Fin (r k) → ℤ) :
    DirectLimit.Module.lift ℤ ℕ (fun m ↦ Fin (r m) → ℤ) (simplicialTransMap r M)
      (weightStageLinearMap w) (weightStageLinearMap_compat hw) (simplicialOf r M k x) =
      ∑ i, (x i : ℝ) * w k i := by
  rw [simplicialOf_def]
  exact DirectLimit.Module.lift_of (G := fun m ↦ Fin (r m) → ℤ) (f := simplicialTransMap r M)
    (weightStageLinearMap w) (weightStageLinearMap_compat hw) (i := k) x

/-- Canonical bijection between normalized states on `(SimplicialLimitGroup r M, G⁺, ι_0(u₀))` and
projective nonnegative weight sequences `SimplicialWeightSeq r M u₀`. -/
noncomputable def dimensionStateSimplicialEquivWeightSeq (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b)
    (u₀ : Fin (r 0) → ℤ) :
    DimensionState (simplicialOrderHom r M hM 0 u₀) ≃ SimplicialWeightSeq r M u₀ where
  toFun s :=
    ⟨fun k i ↦ s.val (simplicialOrderHom r M hM k (Pi.single i 1)),
      ⟨fun k i ↦ by
          have hnn : (0 : Fin (r k) → ℤ) ≤ Pi.single i 1 := fun j ↦ by
            by_cases hij : j = i <;> simp [hij]
          have hm : simplicialOrderHom r M hM k 0 ≤ simplicialOrderHom r M hM k (Pi.single i 1) :=
            (simplicialOrderHom r M hM k).monotone' hnn
          rw [map_zero] at hm; exact s.map_nonneg hm,
        fun k ↦ funext fun i ↦ by
          have hstep : simplicialOrderHom r M hM k (Pi.single i 1) =
              simplicialOrderHom r M hM (k + 1) ((M k).mulVec (Pi.single i 1)) := by
            apply (WithCone.ofCone (simplicialLimitCone r M hM)).injective
            exact (simplicialOf_step r M k (Pi.single i 1)).symm
          have hval := addHom_apply_pi_sum
            (s.val.toAddMonoidHom.comp (simplicialOrderHom r M hM (k + 1)).toAddMonoidHom)
            ((M k).mulVec (Pi.single i 1))
          change s.val (simplicialOrderHom r M hM (k + 1) ((M k).mulVec (Pi.single i 1))) =
            ∑ j, (((M k).mulVec (Pi.single i 1)) j : ℝ) *
              s.val (simplicialOrderHom r M hM (k + 1) (Pi.single j 1)) at hval
          change ∑ j, (M k j i : ℝ) * s.val (simplicialOrderHom r M hM (k + 1) (Pi.single j 1)) =
            s.val (simplicialOrderHom r M hM k (Pi.single i 1))
          rw [hstep, hval]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmv : ((M k).mulVec (Pi.single i 1)) j = M k j i := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
            · intro hi; exact False.elim (hi (Finset.mem_univ i))
          rw [hmv],
        by
          have hval := addHom_apply_pi_sum
            (s.val.toAddMonoidHom.comp (simplicialOrderHom r M hM 0).toAddMonoidHom) u₀
          change s.val (simplicialOrderHom r M hM 0 u₀) = _ at hval
          rw [s.apply_unit] at hval; simpa [mul_comm] using hval.symm⟩⟩
  invFun w :=
    let L := DirectLimit.Module.lift ℤ ℕ (fun k ↦ Fin (r k) → ℤ) (simplicialTransMap r M)
      (weightStageLinearMap w.val) (weightStageLinearMap_compat w.property)
    ⟨⟨L.toAddMonoidHom.comp (WithCone.ofCone (simplicialLimitCone r M hM)).toAddMonoidHom,
       fun a b hab ↦ by
         obtain ⟨k, x, hx, heq⟩ := mem_simplicialLimitCone_iff.mp (WithCone.le_iff_sub_mem.mp hab)
         have hsub : L (WithCone.ofCone _ b) - L (WithCone.ofCone _ a) =
             ∑ i, (x i : ℝ) * w.val k i := by
           rw [← map_sub, ← heq]
           exact lift_weightStage_simplicialOf w.property k x
         have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
           mul_nonneg (Int.cast_nonneg_iff.mpr (hx i)) (w.property.1 k i)
         change L (WithCone.ofCone _ a) ≤ L (WithCone.ofCone _ b); linarith⟩,
     by
       have h0 : L (WithCone.ofCone (simplicialLimitCone r M hM)
           (simplicialOrderHom r M hM 0 u₀)) = ∑ i, (u₀ i : ℝ) * w.val 0 i := by
         rw [ofCone_simplicialOrderHom_apply]
         exact lift_weightStage_simplicialOf w.property 0 u₀
       simpa [mul_comm] using h0.trans (by simpa [mul_comm] using w.property.2.2)⟩
  left_inv s := DimensionState.ext fun g ↦ by
    have hinv : ∀ (w : SimplicialWeightSeq r M u₀) (k : ℕ) (x : Fin (r k) → ℤ),
        DirectLimit.Module.lift ℤ ℕ (fun m ↦ Fin (r m) → ℤ) (simplicialTransMap r M)
          (weightStageLinearMap w.val) (weightStageLinearMap_compat w.property)
          (WithCone.ofCone (simplicialLimitCone r M hM) (simplicialOrderHom r M hM k x)) =
        ∑ i, (x i : ℝ) * w.val k i := fun w k x ↦ by
      rw [ofCone_simplicialOrderHom_apply]
      exact lift_weightStage_simplicialOf w.property k x
    obtain ⟨k, x, hx⟩ := exists_simplicialOf r M (WithCone.ofCone (simplicialLimitCone r M hM) g)
    have hg : g = simplicialOrderHom r M hM k x :=
      (WithCone.ofCone (simplicialLimitCone r M hM)).injective (by simpa using hx)
    rw [hg]
    exact (hinv _ k x).trans
      (addHom_apply_pi_sum
        (s.val.toAddMonoidHom.comp (simplicialOrderHom r M hM k).toAddMonoidHom) x).symm
  right_inv w := Subtype.ext (funext fun k ↦ funext fun i ↦ by
    exact (lift_weightStage_simplicialOf w.property k (Pi.single i 1)).trans (by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))))

/-- Evaluation formula for `Order.dimensionStateSimplicialEquivWeightSeq`. -/
@[simp] theorem dimensionStateSimplicialEquivWeightSeq_apply (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b)
    (u₀ : Fin (r 0) → ℤ) (s : DimensionState (simplicialOrderHom r M hM 0 u₀))
    (k : ℕ) (i : Fin (r k)) :
    (dimensionStateSimplicialEquivWeightSeq r M hM u₀ s).val k i =
      s.val (simplicialOrderHom r M hM k (Pi.single i 1)) := rfl

/-- Evaluation formula for the inverse of `Order.dimensionStateSimplicialEquivWeightSeq`. -/
@[simp] theorem dimensionStateSimplicialEquivWeightSeq_symm_apply (r : ℕ → ℕ)
    (M : ∀ k, Matrix (Fin (r (k + 1))) (Fin (r k)) ℤ) (hM : ∀ k a b, 0 ≤ M k a b)
    (u₀ : Fin (r 0) → ℤ) (w : SimplicialWeightSeq r M u₀) (k : ℕ) (x : Fin (r k) → ℤ) :
    ((dimensionStateSimplicialEquivWeightSeq r M hM u₀).symm w).val
        (simplicialOrderHom r M hM k x) = ∑ i, (x i : ℝ) * w.val k i :=
  lift_weightStage_simplicialOf w.property k x
end SimplicialDirectLimit

end Order
