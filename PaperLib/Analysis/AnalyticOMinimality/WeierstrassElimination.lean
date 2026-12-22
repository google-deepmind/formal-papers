/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.MonicRootTerm
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Local Weierstrass Elimination for Basic Analytic Sets

This module develops the three-clause fiber elimination predicate `Real.HasFiberElimination`
(quantifier-free definability of projections in `Real.anInvFamily`, uniform connected covers, and
piecewise `Real.anStarFamily`-term fiber witnesses) together with Step 1 of the Denef–van den Dries
subanalytic elimination induction: local elimination of a single non-identically-vanishing analytic
equation via linear coordinate rotation, real Weierstrass preparation and division, finite-fiber
CAD graph decomposition, and monic polynomial root-term selection.
-/

@[expose] public section

open FirstOrder Language Filter Topology
open scoped Polynomial

namespace Real

/-! ### 1. Three-Clause Fiber Elimination Predicate and Closure Properties -/

/-- A subset `B ⊆ ℝ^{m+k}` satisfies `HasFiberElimination B` (with base dimension `m` and fiber
dimension `k`) if:
1. its projection `{x ∈ ℝ^m | ∃ y ∈ ℝ^k, (x, y) ∈ B}` is quantifier-free definable in
   `Real.anInvFamily`;
2. it admits a uniform connected cover (`Real.HasUniformConnectedCover B`);
3. finitely many `Real.anStarFamily`-term tuples on `ℝ^m` witness the fibers of `B` over every
   `x ∈ ℝ^m` having a nonempty fiber. -/
def HasFiberElimination {m k : ℕ} (B : Set (Fin (m + k) → ℝ)) : Prop :=
  IsQFDefinableIn anInvFamily {x : Fin m → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ B} ∧
  HasUniformConnectedCover B ∧
  ∃ (N : ℕ) (τ : Fin N → Fin k → (Fin m → ℝ) → ℝ),
    (∀ i j, IsTermFun anStarFamily (τ i j)) ∧
    ∀ x : Fin m → ℝ, (∃ y : Fin k → ℝ, Fin.append x y ∈ B) →
      ∃ i : Fin N, Fin.append x (fun j ↦ τ i j x) ∈ B

lemma HasFiberElimination.of_eq {m k : ℕ} {B₁ B₂ : Set (Fin (m + k) → ℝ)}
    (h : HasFiberElimination B₁) (heq : B₁ = B₂) : HasFiberElimination B₂ :=
  heq ▸ h

@[simp]
lemma hasFiberElimination_empty (m k : ℕ) :
    HasFiberElimination (∅ : Set (Fin (m + k) → ℝ)) := by
  refine ⟨?_, HasUniformConnectedCover.empty m k, 0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
  · exact (IsQFDefinableIn.empty (F := anInvFamily) (n := m)).of_eq (by ext x; simp)
  · rintro x ⟨y, hy⟩; exact False.elim hy

lemma HasFiberElimination.of_k_zero {m : ℕ} {B : Set (Fin (m + 0) → ℝ)}
    (hQ : IsQFDefinableIn anInvFamily {x : Fin m → ℝ | Fin.append x Fin.elim0 ∈ B}) :
    HasFiberElimination B := by
  refine ⟨?_, HasUniformConnectedCover.of_k_zero B, 1, fun _ j ↦ Fin.elim0 j,
    fun _ j ↦ Fin.elim0 j, fun x ⟨y, hy⟩ ↦ ⟨0, ?_⟩⟩
  · refine hQ.of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨y, hy⟩ ↦ (Subsingleton.elim y Fin.elim0) ▸ hy⟩
  · have hy_eq : (fun j : Fin 0 ↦ Fin.elim0 (α := (Fin m → ℝ) → ℝ) j x) = y :=
      Subsingleton.elim _ _
    exact hy_eq.symm ▸ hy

lemma HasFiberElimination.union {m k : ℕ} {B₁ B₂ : Set (Fin (m + k) → ℝ)}
    (h₁ : HasFiberElimination B₁) (h₂ : HasFiberElimination B₂) :
    HasFiberElimination (B₁ ∪ B₂) := by
  rcases h₁ with ⟨hQ₁, hC₁, N₁, τ₁, hτ₁, hw₁⟩
  rcases h₂ with ⟨hQ₂, hC₂, N₂, τ₂, hτ₂, hw₂⟩
  refine ⟨?_, hC₁.union hC₂, N₁ + N₂, Fin.append τ₁ τ₂, fun idx j ↦ ?_, fun x ⟨y, hy⟩ ↦ ?_⟩
  · refine (hQ₁.union hQ₂).of_eq ?_
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact ⟨y, Or.inl hy⟩
      · exact ⟨y, Or.inr hy⟩
    · rintro ⟨y, hy | hy⟩
      · exact Or.inl ⟨y, hy⟩
      · exact Or.inr ⟨y, hy⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · simpa only [Fin.append_left] using hτ₁ a j
    · simpa only [Fin.append_right] using hτ₂ b j
  · rcases hy with hy₁ | hy₂
    · obtain ⟨a, ha⟩ := hw₁ x ⟨y, hy₁⟩
      refine ⟨Fin.castAdd N₂ a, Or.inl ?_⟩
      simpa only [Fin.append_left] using ha
    · obtain ⟨b, hb⟩ := hw₂ x ⟨y, hy₂⟩
      refine ⟨Fin.natAdd N₁ b, Or.inr ?_⟩
      simpa only [Fin.append_right] using hb

lemma HasFiberElimination.iUnion_fin {m k n : ℕ} {B : Fin n → Set (Fin (m + k) → ℝ)}
    (hB : ∀ i, HasFiberElimination (B i)) : HasFiberElimination (⋃ i, B i) := by
  induction n with
  | zero => exact (hasFiberElimination_empty m k).of_eq (by ext z; simp)
  | succ n ih =>
    have hU : (⋃ i : Fin (n + 1), B i) = B 0 ∪ ⋃ i : Fin n, B i.succ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    rw [hU]
    exact (hB 0).union (ih fun i ↦ hB i.succ)

lemma HasFiberElimination.inter_base {m k : ℕ} {B : Set (Fin (m + k) → ℝ)}
    {X : Set (Fin m → ℝ)} (hB : HasFiberElimination B) (hX : IsQFDefinableIn anInvFamily X) :
    HasFiberElimination {z : Fin (m + k) → ℝ | z ∈ B ∧ z ∘ Fin.castAdd k ∈ X} := by
  rcases hB with ⟨hQ, hC, N, τ, hτ, hw⟩
  refine ⟨?_, hC.inter_base X, N, τ, hτ, fun x ⟨y, hyB, hyX⟩ ↦ ?_⟩
  · refine (hQ.inter hX).of_eq ?_
    ext x
    have hcomp : ∀ y : Fin k → ℝ, Fin.append x y ∘ Fin.castAdd k = x :=
      fun y ↦ funext (Fin.append_left x y)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hcomp]
    exact ⟨fun ⟨⟨y, hyB⟩, hx⟩ ↦ ⟨y, hyB, hx⟩, fun ⟨y, hyB, hx⟩ ↦ ⟨⟨y, hyB⟩, hx⟩⟩
  · have hxX : x ∈ X := by
      have hcomp : Fin.append x y ∘ Fin.castAdd k = x := funext (Fin.append_left x y)
      rwa [hcomp] at hyX
    obtain ⟨i, hi⟩ := hw x ⟨y, hyB⟩
    refine ⟨i, hi, ?_⟩
    have hcomp : Fin.append x (fun j ↦ τ i j x) ∘ Fin.castAdd k = x :=
      funext (Fin.append_left x _)
    rwa [hcomp]

lemma HasFiberElimination.preimage_base {m m' k : ℕ} {B : Set (Fin (m + k) → ℝ)}
    (hB : HasFiberElimination B) {φ : (Fin m' → ℝ) → (Fin m → ℝ)}
    (hφ : ∀ j, IsTermFun anInvFamily (fun x ↦ φ x j)) :
    HasFiberElimination
      {z : Fin (m' + k) → ℝ | Fin.append (φ (z ∘ Fin.castAdd k)) (z ∘ Fin.natAdd m') ∈ B} := by
  rcases hB with ⟨hQ, hC, N, τ, hτ, hw⟩
  refine ⟨?_, hC.preimage_base φ, N, fun i j x ↦ τ i j (φ x), fun i j ↦
    (hτ i j).comp_vec fun l ↦ (hφ l).mono anInvFamily_subset_anStarFamily, fun x ⟨y, hy⟩ ↦ ?_⟩
  · refine (hQ.preimage_termVec hφ).of_eq ?_
    ext x
    have hcomp1 : ∀ y : Fin k → ℝ, Fin.append x y ∘ Fin.castAdd k = x :=
      fun y ↦ funext (Fin.append_left x y)
    have hcomp2 : ∀ y : Fin k → ℝ, Fin.append x y ∘ Fin.natAdd m' = y :=
      fun y ↦ funext (Fin.append_right x y)
    simp only [Set.mem_ofPred_eq, hcomp1, hcomp2]
  · have hcomp1 : Fin.append x y ∘ Fin.castAdd k = x := funext (Fin.append_left x y)
    have hcomp2 : Fin.append x y ∘ Fin.natAdd m' = y := funext (Fin.append_right x y)
    simp only [Set.mem_ofPred_eq, hcomp1, hcomp2] at hy
    obtain ⟨i, hi⟩ := hw (φ x) ⟨y, hy⟩
    refine ⟨i, ?_⟩
    have hcomp1' : Fin.append x (fun j ↦ τ i j (φ x)) ∘ Fin.castAdd k = x :=
      funext (Fin.append_left x _)
    have hcomp2' : Fin.append x (fun j ↦ τ i j (φ x)) ∘ Fin.natAdd m' =
        fun j ↦ τ i j (φ x) := funext (Fin.append_right x _)
    simp only [Set.mem_ofPred_eq, hcomp1', hcomp2']
    exact hi

/-- Every continuous linear functional on `Fin n → ℝ` is a term function in any family `F`. -/
lemma isTermFun_clm (F : FunctionFamily) {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    IsTermFun F L := by
  have heq : (L : (Fin n → ℝ) → ℝ) = fun x ↦ ∑ i : Fin n, x i * L (Pi.single i (1 : ℝ)) := by
    ext x
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [heq]
  exact IsTermFun.finset_sum Finset.univ _ fun i _ ↦
    (IsTermFun.proj i).mul (IsTermFun.const _)

/-- **Compact-Box Affine Rescaling for `Real.HasFiberElimination`**: if the pullback of a set `B`
to `Real.unitCube (m + k)` via affine box bijections satisfies `HasFiberElimination`, then the
restriction of `B` to `compactBox ax bx × compactBox ay by_` satisfies `HasFiberElimination`. -/
theorem HasFiberElimination.of_compactBox_rescaling {m k : ℕ}
    {ax bx : Fin m → ℝ} (habx : ∀ i, ax i < bx i)
    {ay by_ : Fin k → ℝ} (haby : ∀ j, ay j < by_ j)
    {B : Set (Fin (m + k) → ℝ)}
    (hunit : HasFiberElimination
      {w : Fin (m + k) → ℝ |
        w ∈ unitCube (m + k) ∧
        Fin.append
          (fun i ↦ (ax i + bx i) / 2 + (bx i - ax i) / 2 * (w ∘ Fin.castAdd k) i)
          (fun j ↦ (ay j + by_ j) / 2 + (by_ j - ay j) / 2 * (w ∘ Fin.natAdd m) j) ∈ B}) :
    HasFiberElimination
      {z : Fin (m + k) → ℝ |
        z ∘ Fin.castAdd k ∈ compactBox ax bx ∧
        z ∘ Fin.natAdd m ∈ compactBox ay by_ ∧ z ∈ B} := by
  let cx : Fin m → ℝ := fun i ↦ (ax i + bx i) / 2
  let rx : Fin m → ℝ := fun i ↦ (bx i - ax i) / 2
  let cy : Fin k → ℝ := fun j ↦ (ay j + by_ j) / 2
  let ry : Fin k → ℝ := fun j ↦ (by_ j - ay j) / 2
  have hrx_pos : ∀ i, 0 < rx i := fun i ↦ half_pos (sub_pos.mpr (habx i))
  have hry_pos : ∀ j, 0 < ry j := fun j ↦ half_pos (sub_pos.mpr (haby j))
  let φx : (Fin m → ℝ) → (Fin m → ℝ) := fun u i ↦ cx i + rx i * u i
  let ψx : (Fin m → ℝ) → (Fin m → ℝ) := fun x i ↦ (x i - cx i) * (rx i)⁻¹
  let φy : (Fin k → ℝ) → (Fin k → ℝ) := fun v j ↦ cy j + ry j * v j
  let ψy : (Fin k → ℝ) → (Fin k → ℝ) := fun y j ↦ (y j - cy j) * (ry j)⁻¹
  have hφψx : ∀ x, φx (ψx x) = x := fun x ↦ funext fun i ↦ by
    dsimp only [φx, ψx]
    have hne : rx i ≠ 0 := (hrx_pos i).ne'
    field_simp [hne]; ring
  have hψφx : ∀ u, ψx (φx u) = u := fun u ↦ funext fun i ↦ by
    dsimp only [φx, ψx]
    have hne : rx i ≠ 0 := (hrx_pos i).ne'
    field_simp [hne]; ring
  have hφψy : ∀ y, φy (ψy y) = y := fun y ↦ funext fun j ↦ by
    dsimp only [φy, ψy]
    have hne : ry j ≠ 0 := (hry_pos j).ne'
    field_simp [hne]; ring
  have hψφy : ∀ v, ψy (φy v) = v := fun v ↦ funext fun j ↦ by
    dsimp only [φy, ψy]
    have hne : ry j ≠ 0 := (hry_pos j).ne'
    field_simp [hne]; ring
  have hmem_x : ∀ x, x ∈ compactBox ax bx ↔ ψx x ∈ unitCube m := fun x ↦ by
    rw [mem_compactBox_iff, mem_unitCube_iff]
    refine forall_congr' fun i ↦ ?_
    have hr := hrx_pos i
    dsimp only [ψx, cx, rx] at hr ⊢
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← div_eq_mul_inv, le_div_iff₀ hr]; linarith
      · rw [← div_eq_mul_inv, div_le_iff₀ hr]; linarith
    · rintro ⟨h1, h2⟩
      rw [← div_eq_mul_inv, le_div_iff₀ hr] at h1
      rw [← div_eq_mul_inv, div_le_iff₀ hr] at h2
      constructor <;> linarith
  have hmem_y : ∀ y, y ∈ compactBox ay by_ ↔ ψy y ∈ unitCube k := fun y ↦ by
    rw [mem_compactBox_iff, mem_unitCube_iff]
    refine forall_congr' fun j ↦ ?_
    have hr := hry_pos j
    dsimp only [ψy, cy, ry] at hr ⊢
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← div_eq_mul_inv, le_div_iff₀ hr]; linarith
      · rw [← div_eq_mul_inv, div_le_iff₀ hr]; linarith
    · rintro ⟨h1, h2⟩
      rw [← div_eq_mul_inv, le_div_iff₀ hr] at h1
      rw [← div_eq_mul_inv, div_le_iff₀ hr] at h2
      constructor <;> linarith
  have hψx_term : ∀ i, IsTermFun anInvFamily (fun x ↦ ψx x i) := fun i ↦
    ((IsTermFun.proj i).sub (IsTermFun.const (cx i))).mul (IsTermFun.const (rx i)⁻¹)
  have hφy_cont : Continuous φy :=
    continuous_pi fun j ↦ continuous_const.add (continuous_const.mul (continuous_apply j))
  let B_u : Set (Fin (m + k) → ℝ) :=
    {w | w ∈ unitCube (m + k) ∧ Fin.append (φx (w ∘ Fin.castAdd k)) (φy (w ∘ Fin.natAdd m)) ∈ B}
  have hiff : ∀ x y, (x ∈ compactBox ax bx ∧ y ∈ compactBox ay by_ ∧ Fin.append x y ∈ B) ↔
      Fin.append (ψx x) (ψy y) ∈ B_u := by
    intro x y
    have hcomp1 : Fin.append (ψx x) (ψy y) ∘ Fin.castAdd k = ψx x :=
      funext (Fin.append_left (ψx x) (ψy y))
    have hcomp2 : Fin.append (ψx x) (ψy y) ∘ Fin.natAdd m = ψy y :=
      funext (Fin.append_right (ψx x) (ψy y))
    simp only [B_u, Set.mem_ofPred_eq, finAppend_mem_unitCube_iff, hcomp1, hcomp2,
      hφψx, hφψy, hmem_x, hmem_y, and_assoc]
  have hunit' : HasFiberElimination B_u := hunit
  rcases hunit' with ⟨hQ_u, hC_u, N, τ_u, hτ_u, hw_u⟩
  refine ⟨?_, ?_, N, fun i j x ↦ cy j + ry j * τ_u i j (ψx x), fun i j ↦
    (IsTermFun.const (cy j)).add ((IsTermFun.const (ry j)).mul
      ((hτ_u i j).comp_vec fun l ↦ (hψx_term l).mono anInvFamily_subset_anStarFamily)),
    fun x ⟨y, hy⟩ ↦ ?_⟩
  · refine (hQ_u.preimage_termVec hψx_term).of_eq ?_
    ext x
    have hcomp1 : ∀ y : Fin k → ℝ, Fin.append x y ∘ Fin.castAdd k = x :=
      fun y ↦ funext (Fin.append_left x y)
    have hcomp2 : ∀ y : Fin k → ℝ, Fin.append x y ∘ Fin.natAdd m = y :=
      fun y ↦ funext (Fin.append_right x y)
    simp only [Set.mem_ofPred_eq, hcomp1, hcomp2]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨φy v, (hiff x (φy v)).mpr ?_⟩
      rwa [hψφy]
    · rintro ⟨y, hy⟩
      exact ⟨ψy y, (hiff x y).mp hy⟩
  · refine ((hC_u.preimage_base ψx).image_fiber (fun _ ↦ φy)
      (fun _ ↦ hφy_cont.continuousOn)).of_eq ?_
    ext z
    have hz_eq : Fin.append (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd m) = z := by
      ext idx; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · exact Fin.append_left _ _ a
      · exact Fin.append_right _ _ b
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hz_v⟩
      have h1 : Fin.append (z ∘ Fin.castAdd k) v ∘ Fin.castAdd k = z ∘ Fin.castAdd k :=
        funext (Fin.append_left _ _)
      have h2 : Fin.append (z ∘ Fin.castAdd k) v ∘ Fin.natAdd m = v :=
        funext (Fin.append_right _ _)
      rw [h1, h2] at hv
      have hv_eq : v = ψy (z ∘ Fin.natAdd m) := by rw [hz_v, hψφy]
      rw [hv_eq] at hv
      have hres := (hiff (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd m)).mpr hv
      rwa [hz_eq] at hres
    · intro hz
      refine ⟨ψy (z ∘ Fin.natAdd m), ?_, (hφψy _).symm⟩
      have h1 : Fin.append (z ∘ Fin.castAdd k) (ψy (z ∘ Fin.natAdd m)) ∘ Fin.castAdd k =
          z ∘ Fin.castAdd k := funext (Fin.append_left _ _)
      have h2 : Fin.append (z ∘ Fin.castAdd k) (ψy (z ∘ Fin.natAdd m)) ∘ Fin.natAdd m =
          ψy (z ∘ Fin.natAdd m) := funext (Fin.append_right _ _)
      rw [h1, h2]
      exact (hiff (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd m)).mp ⟨hz.1, hz.2.1, hz_eq.symm ▸ hz.2.2⟩
  · have hcomp1 : Fin.append x y ∘ Fin.castAdd k = x := funext (Fin.append_left x y)
    have hcomp2 : Fin.append x y ∘ Fin.natAdd m = y := funext (Fin.append_right x y)
    simp only [Set.mem_ofPred_eq, hcomp1, hcomp2] at hy
    obtain ⟨i, hi⟩ := hw_u (ψx x) ⟨ψy y, (hiff x y).mp hy⟩
    refine ⟨i, ?_⟩
    have hcomp1' : Fin.append x (fun j ↦ cy j + ry j * τ_u i j (ψx x)) ∘ Fin.castAdd k = x :=
      funext (Fin.append_left x _)
    have hcomp2' : Fin.append x (fun j ↦ cy j + ry j * τ_u i j (ψx x)) ∘ Fin.natAdd m =
        φy (fun j ↦ τ_u i j (ψx x)) := funext (Fin.append_right x _)
    simp only [Set.mem_ofPred_eq, hcomp1', hcomp2']
    exact (hiff x (φy (fun j ↦ τ_u i j (ψx x)))).mpr (by rwa [hψφy])

/-! ### 2. Coordinate Splitting and Semialgebraic Weierstrass Set -/

private noncomputable def splitLastCLE (k : ℕ) :
    ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last k))
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Pi.add_apply, Fin.snoc_last, Prod.snd_add]
    · simp only [Pi.add_apply, Fin.snoc_castSucc, Prod.fst_add]
  map_smul' r p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Pi.smul_apply, Fin.snoc_last, Prod.smul_snd, RingHom.id_apply]
    · simp only [Pi.smul_apply, Fin.snoc_castSucc, Prod.smul_fst, RingHom.id_apply]
  left_inv p := by
    ext j
    · simp [Fin.init]
    · simp
  right_inv y := Fin.snoc_init_self y
  continuous_toFun := by
    refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using continuous_snd
    · change Continuous (fun p : (Fin k → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_apply j.castSucc).prodMk (continuous_apply (Fin.last k))

private noncomputable def liftAppendCLE (m k : ℕ)
    (E : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ)) :
    ((Fin (m + k) → ℝ) × ℝ) →L[ℝ] (Fin (m + (k + 1)) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ Fin.append (p.1 ∘ Fin.castAdd k) (E (p.1 ∘ Fin.natAdd m, p.2))
      map_add' := fun p q ↦ by
        ext idx
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
        · simp only [Pi.add_apply, Fin.append_left, Function.comp_apply, Prod.fst_add]
        · have hpair : ((p + q).1 ∘ Fin.natAdd m, (p + q).2) =
              (p.1 ∘ Fin.natAdd m, p.2) + (q.1 ∘ Fin.natAdd m, q.2) := rfl
          simp only [Pi.add_apply, Fin.append_right, hpair, map_add]
      map_smul' := fun r p ↦ by
        ext idx
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
        · simp only [Pi.smul_apply, Fin.append_left, Function.comp_apply, Prod.smul_fst,
            RingHom.id_apply]
        · have hpair : ((r • p).1 ∘ Fin.natAdd m, (r • p).2) =
              r • (p.1 ∘ Fin.natAdd m, p.2) := rfl
          simp only [Pi.smul_apply, Fin.append_right, hpair, map_smul, RingHom.id_apply] }
    (max 1 ‖(E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖)
    (fun p ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (norm_nonneg p))]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fin.append_left]
        have h1 : ‖p.1 (Fin.castAdd k a)‖ ≤ ‖p‖ :=
          (norm_le_pi_norm p.1 (Fin.castAdd k a)).trans (norm_fst_le p)
        calc ‖p.1 (Fin.castAdd k a)‖ ≤ 1 * ‖p‖ := by simpa using h1
          _ ≤ max 1 ‖(E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖p‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg p)
      · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fin.append_right]
        have hpair_le : ‖(p.1 ∘ Fin.natAdd m, p.2)‖ ≤ ‖p‖ := by
          rw [Prod.norm_def]
          refine max_le ?_ (norm_snd_le p)
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg p)]
          intro j
          exact (norm_le_pi_norm p.1 (Fin.natAdd m j)).trans (norm_fst_le p)
        have hE_le := (norm_le_pi_norm (E (p.1 ∘ Fin.natAdd m, p.2)) b).trans
          ((E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ)).le_opNorm _)
        calc ‖E (p.1 ∘ Fin.natAdd m, p.2) b‖
            ≤ ‖(E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖(p.1 ∘ Fin.natAdd m, p.2)‖ :=
              hE_le
          _ ≤ ‖(E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖p‖ :=
              mul_le_mul_of_nonneg_left hpair_le (norm_nonneg _)
          _ ≤ max 1 ‖(E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖p‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg p))

private lemma weierstrass_semiSet_properties {d s k : ℕ} (ρt t₀ : ℝ)
    (E : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (ay by_ : Fin (k + 1) → ℝ) :
    let p := d + (s * d + k)
    let S_semi : Set (Fin (p + 1) → ℝ) :=
      {w |
        (TauCeti.Polynomial.monicOfCoeff
          (fun a : Fin d ↦ w (Fin.succ (Fin.castAdd (s * d + k) a)))).eval (w 0) = 0 ∧
        -ρt ≤ w 0 ∧ w 0 ≤ ρt ∧
        (∀ j : Fin s, 0 < ∑ a : Fin d,
          w (Fin.succ (Fin.natAdd d (Fin.castAdd k (finProdFinEquiv (j, a))))) *
            (w 0) ^ (a : ℕ)) ∧
        (∀ i : Fin (k + 1),
          ay i ≤ E (fun l : Fin k ↦ w (Fin.succ (Fin.natAdd d (Fin.natAdd (s * d) l))),
            t₀ + w 0) i ∧
          E (fun l : Fin k ↦ w (Fin.succ (Fin.natAdd d (Fin.natAdd (s * d) l))),
            t₀ + w 0) i ≤ by_ i)}
    TauCeti.IsSemialgebraic S_semi ∧
      ∀ wt : Fin p → ℝ, {sVal : ℝ | Fin.cons sVal wt ∈ S_semi}.Finite := by
  intro p S_semi
  let idxC : Fin d → Fin (p + 1) := fun a ↦ Fin.succ (Fin.castAdd (s * d + k) a)
  let idxR : Fin s → Fin d → Fin (p + 1) := fun j a ↦
    Fin.succ (Fin.natAdd d (Fin.castAdd k (finProdFinEquiv (j, a))))
  let idxV : Fin k → Fin (p + 1) := fun l ↦ Fin.succ (Fin.natAdd d (Fin.natAdd (s * d) l))
  let polyMonic : MvPolynomial (Fin (p + 1)) ℝ :=
    MvPolynomial.X 0 ^ d + ∑ a : Fin d, MvPolynomial.X (idxC a) * MvPolynomial.X 0 ^ (a : ℕ)
  let polyRem : Fin s → MvPolynomial (Fin (p + 1)) ℝ := fun j ↦
    ∑ a : Fin d, MvPolynomial.X (idxR j a) * MvPolynomial.X 0 ^ (a : ℕ)
  let eLin : Fin (k + 1) → MvPolynomial (Fin (p + 1)) ℝ := fun i ↦
    MvPolynomial.C (E (0, t₀) i) + MvPolynomial.C (E (0, 1) i) * MvPolynomial.X 0 +
      ∑ l : Fin k, MvPolynomial.C (E (Pi.single l (1 : ℝ), 0) i) * MvPolynomial.X (idxV l)
  have heLin_eval : ∀ (w : Fin (p + 1) → ℝ) (i : Fin (k + 1)),
      MvPolynomial.eval w (eLin i) = E (fun l : Fin k ↦ w (idxV l), t₀ + w 0) i := by
    intro w i
    have hdecomp : (fun l : Fin k ↦ w (idxV l), t₀ + w 0) =
        ((0 : Fin k → ℝ), t₀) + (w 0) • ((0 : Fin k → ℝ), (1 : ℝ)) +
          ∑ l : Fin k, (w (idxV l)) • (Pi.single l (1 : ℝ), (0 : ℝ)) := by
      ext j
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, zero_add]
        have hsum_fst : (∑ l : Fin k, (w (idxV l)) • (Pi.single l (1 : ℝ), (0 : ℝ))).1 =
            ∑ l : Fin k, (w (idxV l)) • Pi.single l (1 : ℝ) := by
          change (LinearMap.fst ℝ (Fin k → ℝ) ℝ) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ rfl
        rw [hsum_fst, Finset.sum_apply]
        simp [Pi.single_apply]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
        have hsum_snd : (∑ l : Fin k, (w (idxV l)) • (Pi.single l (1 : ℝ), (0 : ℝ))).2 = 0 := by
          change (LinearMap.snd ℝ (Fin k → ℝ) ℝ) _ = 0
          rw [map_sum]
          exact Finset.sum_eq_zero fun l _ ↦ by simp
        rw [hsum_snd, add_zero]
    rw [hdecomp]
    simp only [eLin, map_add, map_mul, map_sum, map_smul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hS_semi_eq : S_semi =
      {w | MvPolynomial.eval w polyMonic = 0} ∩
      ({w | 0 ≤ MvPolynomial.eval w (MvPolynomial.X 0 + MvPolynomial.C ρt)} ∩
        {w | 0 ≤ MvPolynomial.eval w (MvPolynomial.C ρt - MvPolynomial.X 0)}) ∩
      (⋂ j : Fin s, {w | 0 < MvPolynomial.eval w (polyRem j)}) ∩
      (⋂ i : Fin (k + 1),
        {w | 0 ≤ MvPolynomial.eval w (eLin i - MvPolynomial.C (ay i))} ∩
        {w | 0 ≤ MvPolynomial.eval w (MvPolynomial.C (by_ i) - eLin i)}) := by
    ext w
    simp only [S_semi, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      TauCeti.Polynomial.eval_monicOfCoeff, polyMonic, polyRem, map_add, map_sub, map_sum,
      map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, heLin_eval, sub_nonneg]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨h1, by linarith, by linarith⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨h1, by linarith, by linarith, h4, h5⟩
  constructor
  · rw [hS_semi_eq]
    refine (((TauCeti.isSemialgebraic_eval_eq_zero polyMonic).inter
      ((TauCeti.isSemialgebraic_eval_nonneg _).inter
        (TauCeti.isSemialgebraic_eval_nonneg _))).inter
      (TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_pos (polyRem j))).inter
      (TauCeti.IsSemialgebraic.iInter fun i ↦
        (TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_nonneg _))
  · intro wt
    let P : ℝ[X] := TauCeti.Polynomial.monicOfCoeff (fun a : Fin d ↦ wt (Fin.castAdd (s * d + k) a))
    have hP_ne : P ≠ 0 := (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero
    refine (P.roots.toFinset.finite_toSet).subset fun sVal hsVal ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simpa only [P, S_semi, Set.mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ] using hsVal.1

/-! ### 3. Step 1: Local Single-Equation Weierstrass Elimination -/

private lemma analyticAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun z : Fin n → ℝ ↦ z i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt x

/-- **Step 1 (Local Single-Equation Weierstrass Elimination)**: given the fiber-elimination
induction hypothesis at fiber dimension `k` and a real-analytic function `F(x, y)` at `(x₀, y₀)`
whose vertical slice `y ↦ F(x₀, y)` does not vanish identically near `y₀`, there exist positive
radii `δx, δy > 0` such that every slice `y ↦ F(x, y)` for `x ∈ closedCube(x₀, δx)` is non-zero
near `y₀`, and on every sub-box `compactBox ax bx × compactBox ay by_` inside
`closedCube(x₀, δx) × closedCube(y₀, δy)` (with `ax < bx`), the zero-and-positivity locus
`{ (x, y) | F(x, y) = 0 ∧ ∀ j, g j (x, y) > 0 }` satisfies `Real.HasFiberElimination`. -/
theorem exists_local_nhd_hasFiberElimination_of_analytic_eq
    {m k s : ℕ}
    (hIH : ∀ (m' : ℕ) (B : Set (Fin (m' + k) → ℝ)),
      IsBasicAnalyticUnit B → HasFiberElimination B)
    {x₀ : Fin m → ℝ} {y₀ : Fin (k + 1) → ℝ}
    {F : (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hF : AnalyticAt ℝ F (Fin.append x₀ y₀))
    (hF_nz : ¬ (fun y : Fin (k + 1) → ℝ ↦ F (Fin.append x₀ y)) =ᶠ[𝓝 y₀] 0)
    {g : Fin s → (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticAt ℝ (g j) (Fin.append x₀ y₀)) :
    ∃ (δx δy : ℝ), 0 < δx ∧ 0 < δy ∧
      (∀ x ∈ compactBox (fun i ↦ x₀ i - δx) (fun i ↦ x₀ i + δx),
        ¬ (fun y : Fin (k + 1) → ℝ ↦ F (Fin.append x y)) =ᶠ[𝓝 y₀] 0) ∧
      ∀ (ax bx : Fin m → ℝ), (∀ i, ax i < bx i) →
        compactBox ax bx ⊆ compactBox (fun i ↦ x₀ i - δx) (fun i ↦ x₀ i + δx) →
      ∀ (ay by_ : Fin (k + 1) → ℝ),
        compactBox ay by_ ⊆ compactBox (fun i ↦ y₀ i - δy) (fun i ↦ y₀ i + δy) →
      HasFiberElimination
        {z : Fin (m + (k + 1)) → ℝ |
          z ∘ Fin.castAdd (k + 1) ∈ compactBox ax bx ∧
          z ∘ Fin.natAdd m ∈ compactBox ay by_ ∧
          F z = 0 ∧ ∀ j : Fin s, 0 < g j z} := by
  -- Rotate `y`-coordinates via `exists_continuousLinearEquiv_analyticOrderAt_ne_top`.
  let p₀ : (Fin k → ℝ) × ℝ := (splitLastCLE k).symm y₀
  let φ₀ : (Fin k → ℝ) × ℝ → ℝ := fun p ↦ F (Fin.append x₀ (splitLastCLE k p))
  have hslice_an : AnalyticAt ℝ (fun y : Fin (k + 1) → ℝ ↦ F (Fin.append x₀ y)) y₀ := by
    let emb : (Fin (k + 1) → ℝ) → (Fin (m + (k + 1)) → ℝ) := fun y ↦ Fin.append x₀ y
    have hemb_an : AnalyticAt ℝ emb y₀ := by
      rw [analyticAt_pi_iff]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simpa only [emb, Fin.append_left] using (analyticAt_const (v := x₀ a))
      · simpa only [emb, Fin.append_right] using analyticAt_coord b y₀
    exact hF.comp hemb_an
  have hφ₀_an : AnalyticAt ℝ φ₀ p₀ :=
    hslice_an.comp_of_eq ((splitLastCLE k).analyticAt p₀) ((splitLastCLE k).apply_symm_apply y₀)
  have hφ₀_nz : ¬ φ₀ =ᶠ[𝓝 p₀] 0 := by
    intro hzero
    apply hF_nz
    have hmap : Tendsto (splitLastCLE k).symm (𝓝 y₀) (𝓝 p₀) :=
      (splitLastCLE k).symm.continuous.continuousAt
    filter_upwards [hmap.eventually hzero] with y hy
    simpa only [φ₀, ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply] using hy
  obtain ⟨L, q₀, hLq₀, hord_ne⟩ := hφ₀_an.exists_continuousLinearEquiv_analyticOrderAt_ne_top hφ₀_nz
  obtain ⟨d, hd_eq⟩ := WithTop.ne_top_iff_exists.mp hord_ne
  let E : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) := L.trans (splitLastCLE k)
  let v₀ : Fin k → ℝ := q₀.1
  let t₀ : ℝ := q₀.2
  have hE_q₀ : E (v₀, t₀) = y₀ := by
    dsimp only [E, v₀, t₀, ContinuousLinearEquiv.trans_apply]
    rw [hLq₀]
    exact (splitLastCLE k).apply_symm_apply y₀
  let z₀ : Fin (m + k) → ℝ := Fin.append x₀ v₀
  let liftE := liftAppendCLE m k E
  have hliftE_z₀ : liftE (z₀, t₀) = Fin.append x₀ y₀ := by
    change Fin.append (z₀ ∘ Fin.castAdd k) (E (z₀ ∘ Fin.natAdd m, t₀)) = Fin.append x₀ y₀
    have h1 : z₀ ∘ Fin.castAdd k = x₀ := funext (Fin.append_left x₀ v₀)
    have h2 : z₀ ∘ Fin.natAdd m = v₀ := funext (Fin.append_right x₀ v₀)
    rw [h1, h2, hE_q₀]
  let Ftilde : ((Fin (m + k) → ℝ) × ℝ) → ℝ := fun p ↦ F (liftE p)
  let gtilde : Fin s → ((Fin (m + k) → ℝ) × ℝ) → ℝ := fun j p ↦ g j (liftE p)
  have hFtilde_an : AnalyticAt ℝ Ftilde (z₀, t₀) :=
    hF.comp_of_eq (liftE.analyticAt (z₀, t₀)) hliftE_z₀
  have hgtilde_an : ∀ j, AnalyticAt ℝ (gtilde j) (z₀, t₀) := fun j ↦
    (hg j).comp_of_eq (liftE.analyticAt (z₀, t₀)) hliftE_z₀
  have hord_Ftilde : analyticOrderAt (fun t ↦ Ftilde (z₀, t)) t₀ = d := by
    have hfun : (fun t ↦ Ftilde (z₀, t)) = fun t ↦ φ₀ (L (v₀, t)) := by
      ext t
      have h1 : z₀ ∘ Fin.castAdd k = x₀ := funext (Fin.append_left x₀ v₀)
      have h2 : z₀ ∘ Fin.natAdd m = v₀ := funext (Fin.append_right x₀ v₀)
      change F (Fin.append (z₀ ∘ Fin.castAdd k) (E (z₀ ∘ Fin.natAdd m, t))) = _
      rw [h1, h2]; rfl
    rw [hfun, ← hd_eq]
    rfl
  -- Real Weierstrass preparation for `Ftilde` and division for each `gtilde j`.
  obtain ⟨c, u, hc_an, hc0, hu_an, hu0, hF_prep⟩ :=
    hFtilde_an.exists_weierstrassPreparation_real hord_Ftilde
  choose q_div r_div _ hr_an hg_div using fun j : Fin s ↦
    (hgtilde_an j).exists_weierstrassDivision_monicOfCoeff_real hc_an hc0
  have hu_ne : ∀ᶠ p in 𝓝 (z₀, t₀), u p ≠ 0 := hu_an.continuousAt.eventually_ne hu0
  have hall_nhd : ∀ᶠ p in 𝓝 (z₀, t₀),
      Ftilde p = (TauCeti.Polynomial.monicOfCoeff (fun a ↦ c a p.1)).eval (p.2 - t₀) * u p ∧
      u p ≠ 0 ∧
      ∀ j : Fin s, gtilde j p =
        (TauCeti.Polynomial.monicOfCoeff (fun a ↦ c a p.1)).eval (p.2 - t₀) * q_div j p +
          ∑ a : Fin d, r_div j a p.1 * (p.2 - t₀) ^ (a : ℕ) :=
    hF_prep.and (hu_ne.and (Filter.eventually_all.mpr hg_div))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall_nhd
  obtain ⟨Pz, hPz, Pt, hPt, hPzt⟩ := hall_nhd
  obtain ⟨r_z, hr_z_pos, hr_z_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hPz
  obtain ⟨r_t, hr_t_pos, hr_t_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hPt
  choose rc hrc_pos hrc_an using fun a : Fin d ↦ (hc_an a).exists_ball_analyticOnNhd
  choose rr hrr_pos hrr_an using fun (j : Fin s) (a : Fin d) ↦ (hr_an j a).exists_ball_analyticOnNhd
  -- Uniform radius `ρ_z > 0` below `r_z`, all `rc a`, and all `rr j a`.
  let ιR := Option (Fin d ⊕ Fin s × Fin d)
  let rad : ιR → ℝ := fun
    | none => r_z
    | some (Sum.inl a) => rc a
    | some (Sum.inr (j, a)) => rr j a
  have hne_ιR : (Finset.univ : Finset ιR).Nonempty := ⟨none, Finset.mem_univ none⟩
  let ρ_z : ℝ := Finset.univ.inf' hne_ιR rad
  have hρ_z_pos : 0 < ρ_z := by
    rw [Finset.lt_inf'_iff]
    rintro (⟨⟩ | ⟨a | ⟨j, a⟩⟩) _
    · exact hr_z_pos
    · exact hrc_pos a
    · exact hrr_pos j a
  have hρ_z_le_rz : ρ_z ≤ r_z := Finset.inf'_le rad (Finset.mem_univ none)
  have hρ_z_le_rc : ∀ a : Fin d, ρ_z ≤ rc a :=
    fun a ↦ Finset.inf'_le rad (Finset.mem_univ (some (Sum.inl a)))
  have hρ_z_le_rr : ∀ (j : Fin s) (a : Fin d), ρ_z ≤ rr j a :=
    fun j a ↦ Finset.inf'_le rad (Finset.mem_univ (some (Sum.inr (j, a))))
  let δx : ℝ := ρ_z / 2
  let ρv : ℝ := ρ_z / 2
  let ρt : ℝ := r_t / 2
  have hδx_pos : 0 < δx := half_pos hρ_z_pos
  have hρv_pos : 0 < ρv := half_pos hρ_z_pos
  have hρt_pos : 0 < ρt := half_pos hr_t_pos
  -- Choose `δy > 0` so `closedCube(y₀, δy) ⊆ E (closedCube(v₀, ρv) × Icc(t₀ - ρt, t₀ + ρt))`.
  have hEsymm_nhd : E.symm ⁻¹' (Metric.ball v₀ ρv ×ˢ Metric.ball t₀ ρt) ∈ 𝓝 y₀ := by
    have hopen : IsOpen (E.symm ⁻¹' (Metric.ball v₀ ρv ×ˢ Metric.ball t₀ ρt)) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage E.symm.continuous
    refine hopen.mem_nhds ?_
    have hsymm_y0 : E.symm y₀ = (v₀, t₀) := by rw [← hE_q₀, E.symm_apply_apply]
    simp only [Set.mem_preimage, hsymm_y0, Set.mem_prod, Metric.mem_ball_self hρv_pos,
      Metric.mem_ball_self hρt_pos, and_self]
  obtain ⟨r_y, hr_y_pos, hr_y_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hEsymm_nhd
  let δy : ℝ := r_y / 2
  have hδy_pos : 0 < δy := half_pos hr_y_pos
  have hslice_nz_box : ∀ x ∈ compactBox (fun i ↦ x₀ i - δx) (fun i ↦ x₀ i + δx),
      ¬ (fun y : Fin (k + 1) → ℝ ↦ F (Fin.append x y)) =ᶠ[𝓝 y₀] 0 := by
    intro x hx hzero
    have hzv0_ball : Fin.append x v₀ ∈ Metric.ball z₀ r_z := by
      refine Metric.ball_subset_ball hρ_z_le_rz ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hρ_z_pos]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simp only [z₀, Fin.append_left, Real.dist_eq]
        have ha := mem_compactBox_iff.mp hx a
        rw [abs_lt]; dsimp only [δx] at ha; constructor <;> linarith
      · simp only [z₀, Fin.append_right, Real.dist_eq, sub_self, abs_zero]
        exact hρ_z_pos
    have hγ_tendsto : Tendsto (fun t : ℝ ↦ E (v₀, t)) (𝓝 t₀) (𝓝 y₀) := by
      rw [← hE_q₀]
      exact (E.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    have hFt_zero : ∀ᶠ t in 𝓝 t₀, Ftilde (Fin.append x v₀, t) = 0 := by
      filter_upwards [hγ_tendsto.eventually hzero] with t ht
      have hlift : liftE (Fin.append x v₀, t) = Fin.append x (E (v₀, t)) := by
        change Fin.append (Fin.append x v₀ ∘ Fin.castAdd k)
          (E (Fin.append x v₀ ∘ Fin.natAdd m, t)) = _
        have h1 : Fin.append x v₀ ∘ Fin.castAdd k = x := funext (Fin.append_left x v₀)
        have h2 : Fin.append x v₀ ∘ Fin.natAdd m = v₀ := funext (Fin.append_right x v₀)
        rw [h1, h2]
      dsimp only [Ftilde]; rw [hlift]; exact ht
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hFt_zero
    let ε := min ε₀ r_t
    have hε_pos : 0 < ε := lt_min hε₀_pos hr_t_pos
    let P : ℝ[X] := TauCeti.Polynomial.monicOfCoeff (fun a ↦ c a (Fin.append x v₀))
    have hP_ne : P ≠ 0 := (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero
    have hsub : Set.Ioo (-ε) ε ⊆ (P.roots.toFinset : Set ℝ) := by
      intro sVal hsVal
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      have ht_ball_ε0 : t₀ + sVal ∈ Metric.ball t₀ ε₀ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
        have hle : ε ≤ ε₀ := min_le_left _ _
        constructor <;> linarith [hsVal.1, hsVal.2]
      have ht_ball_rt : t₀ + sVal ∈ Metric.ball t₀ r_t := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
        have hle : ε ≤ r_t := min_le_right _ _
        constructor <;> linarith [hsVal.1, hsVal.2]
      have hspec := hPzt (hr_z_sub hzv0_ball) (hr_t_sub ht_ball_rt)
      have hFt0 : Ftilde (Fin.append x v₀, t₀ + sVal) = 0 := hε₀_sub ht_ball_ε0
      have hprod : P.eval sVal * u (Fin.append x v₀, t₀ + sVal) = 0 := by
        simpa only [P, add_sub_cancel_left] using hspec.1.symm.trans hFt0
      exact (mul_eq_zero.mp hprod).resolve_right hspec.2.1
    exact (Set.Ioo_infinite (by linarith : -ε < ε)) ((P.roots.toFinset.finite_toSet).subset hsub)
  refine ⟨δx, δy, hδx_pos, hδy_pos, hslice_nz_box, fun ax bx habx hax_sub ay by_ hay_sub ↦ ?_⟩
  let B_loc : Set (Fin (m + (k + 1)) → ℝ) :=
    {z | z ∘ Fin.castAdd (k + 1) ∈ compactBox ax bx ∧
      z ∘ Fin.natAdd m ∈ compactBox ay by_ ∧ F z = 0 ∧ ∀ j : Fin s, 0 < g j z}
  -- Helper: any `(x, v)` in `compactBox ax bx × closedCube(v₀, ρv)` lies in `ball z₀ ρ_z`.
  let av : Fin k → ℝ := fun l ↦ v₀ l - ρv
  let bv : Fin k → ℝ := fun l ↦ v₀ l + ρv
  have hav_lt_bv : ∀ l, av l < bv l := fun l ↦ by dsimp only [av, bv]; linarith
  have hball_z : ∀ x v, x ∈ compactBox ax bx → v ∈ compactBox av bv →
      Fin.append x v ∈ Metric.ball z₀ ρ_z := by
    intro x v hx hv
    have hx' := hax_sub hx
    rw [Metric.mem_ball, dist_pi_lt_iff hρ_z_pos]
    intro idx
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · simp only [z₀, Fin.append_left, Real.dist_eq]
      have ha := mem_compactBox_iff.mp hx' a
      rw [abs_lt]; dsimp only [δx] at ha; constructor <;> linarith
    · simp only [z₀, Fin.append_right, Real.dist_eq]
      have hb := mem_compactBox_iff.mp hv b
      rw [abs_lt]; dsimp only [av, bv, ρv] at hb; constructor <;> linarith
  have hball_y : ∀ y, y ∈ compactBox ay by_ →
      (E.symm y).1 ∈ compactBox av bv ∧ |(E.symm y).2 - t₀| ≤ ρt := by
    intro y hy
    have hy' := hay_sub hy
    have hy_ball : y ∈ Metric.ball y₀ r_y := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_y_pos]
      intro i
      have hi := mem_compactBox_iff.mp hy' i
      rw [Real.dist_eq, abs_lt]; dsimp only [δy] at hi; constructor <;> linarith
    have hmem := hr_y_sub hy_ball
    rw [Set.mem_preimage, Set.mem_prod] at hmem
    constructor
    · rw [mem_compactBox_iff]
      intro l
      have hl := (dist_pi_lt_iff hρv_pos).mp (Metric.mem_ball.mp hmem.1) l
      rw [Real.dist_eq, abs_lt] at hl
      dsimp only [av, bv]; constructor <;> linarith
    · have ht := Metric.mem_ball.mp hmem.2
      rw [Real.dist_eq] at ht
      exact ht.le
  -- Case split on the Weierstrass degree `d`.
  by_cases hd0 : d = 0
  · subst hd0
    refine (hasFiberElimination_empty m (k + 1)).of_eq ?_
    ext z
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    rintro ⟨hx, hy, hFz, _⟩
    let x := z ∘ Fin.castAdd (k + 1)
    let y := z ∘ Fin.natAdd m
    have hz_eq : Fin.append x y = z := by
      ext idx; refine Fin.addCases (fun a ↦ Fin.append_left _ _ a)
        (fun b ↦ Fin.append_right _ _ b) idx
    have ⟨hv, ht_le⟩ := hball_y y hy
    have hzv_ball : Fin.append x (E.symm y).1 ∈ Metric.ball z₀ r_z :=
      Metric.ball_subset_ball hρ_z_le_rz (hball_z x (E.symm y).1 hx hv)
    have ht_ball : (E.symm y).2 ∈ Metric.ball t₀ r_t := by
      rw [Metric.mem_ball, Real.dist_eq]; dsimp only [ρt] at ht_le; linarith
    have hspec := hPzt (hr_z_sub hzv_ball) (hr_t_sub ht_ball)
    have hF_eq : Ftilde (Fin.append x (E.symm y).1, (E.symm y).2) = 0 := by
      have hlift : liftE (Fin.append x (E.symm y).1, (E.symm y).2) = z := by
        change Fin.append (Fin.append x (E.symm y).1 ∘ Fin.castAdd k)
          (E (Fin.append x (E.symm y).1 ∘ Fin.natAdd m, (E.symm y).2)) = z
        have h1 : Fin.append x (E.symm y).1 ∘ Fin.castAdd k = x := funext (Fin.append_left _ _)
        have h2 : Fin.append x (E.symm y).1 ∘ Fin.natAdd m = (E.symm y).1 :=
          funext (Fin.append_right _ _)
        rw [h1, h2, Prod.mk.eta, E.apply_symm_apply, hz_eq]
      dsimp only [Ftilde]; rw [hlift]; exact hFz
    have hmonic0 :
        (TauCeti.Polynomial.monicOfCoeff (fun a : Fin 0 ↦ c a (Fin.append x (E.symm y).1))).eval
          ((E.symm y).2 - t₀) = 1 := by
      rw [TauCeti.Polynomial.eval_monicOfCoeff]; simp
    have h0 : u (Fin.append x (E.symm y).1, (E.symm y).2) = 0 := by
      have hprod := hF_eq.symm.trans hspec.1
      rw [hmonic0, one_mul] at hprod
      exact hprod.symm
    exact hspec.2.1 h0
  · -- Degree `d ≥ 1`: apply CAD graph decomposition + `hIH` + `exists_isTermFun_roots_monic`.
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let p := d + (s * d + k)
    let S_semi : Set (Fin (p + 1) → ℝ) :=
      {w |
        (TauCeti.Polynomial.monicOfCoeff
          (fun a : Fin d ↦ w (Fin.succ (Fin.castAdd (s * d + k) a)))).eval (w 0) = 0 ∧
        -ρt ≤ w 0 ∧ w 0 ≤ ρt ∧
        (∀ j : Fin s, 0 < ∑ a : Fin d,
          w (Fin.succ (Fin.natAdd d (Fin.castAdd k (finProdFinEquiv (j, a))))) *
            (w 0) ^ (a : ℕ)) ∧
        (∀ i : Fin (k + 1),
          ay i ≤ E (fun l : Fin k ↦ w (Fin.succ (Fin.natAdd d (Fin.natAdd (s * d) l))),
            t₀ + w 0) i ∧
          E (fun l : Fin k ↦ w (Fin.succ (Fin.natAdd d (Fin.natAdd (s * d) l))),
            t₀ + w 0) i ≤ by_ i)}
    obtain ⟨hS_semi, hS_fin⟩ := weierstrass_semiSet_properties (d := d) (s := s) ρt t₀ E ay by_
    obtain ⟨M, C, θ, hC_semi, hθ_cont, hS_eq0⟩ :=
      exists_finite_cad_graph_of_finite_fibers hS_semi hS_fin
    have hS_eq : S_semi = ⋃ i : Fin M,
        {z : Fin (p + 1) → ℝ | Fin.tail z ∈ C i ∧ z 0 = θ i (Fin.tail z)} := hS_eq0
    let Φ : (Fin (m + k) → ℝ) → (Fin p → ℝ) := fun z ↦
      Fin.append (fun a : Fin d ↦ c a z)
        (Fin.append
          (fun idx : Fin (s * d) ↦
            r_div (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 z)
          (z ∘ Fin.natAdd m))
    have hΦ_an : AnalyticOnNhd ℝ Φ (Metric.ball z₀ ρ_z) := by
      intro z hz
      rw [analyticAt_pi_iff]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simpa only [Φ, Fin.append_left] using hrc_an a z (Metric.ball_subset_ball (hρ_z_le_rc a) hz)
      · refine Fin.addCases (fun q ↦ ?_) (fun l ↦ ?_) b
        · simpa only [Φ, Fin.append_right, Fin.append_left] using
            hrr_an (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 z
              (Metric.ball_subset_ball (hρ_z_le_rr _ _) hz)
        · simpa only [Φ, Fin.append_right, Function.comp_apply] using
            analyticAt_coord (Fin.natAdd m l) z
    -- Approximate `c a` on `compactBox (Fin.append ax av) (Fin.append bx bv)` by analytic terms.
    have hbox_zv_sub : compactBox (Fin.append ax av) (Fin.append bx bv) ⊆ Metric.ball z₀ ρ_z := by
      intro z hz
      have hz_eq : Fin.append (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd m) = z := by
        ext idx; refine Fin.addCases (fun a ↦ Fin.append_left _ _ a)
          (fun b ↦ Fin.append_right _ _ b) idx
      rw [← hz_eq]
      refine hball_z (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd m) ?_ ?_
      · rw [mem_compactBox_iff]; intro i
        simpa only [Function.comp_apply, Fin.append_left] using
          mem_compactBox_iff.mp hz (Fin.castAdd k i)
      · rw [mem_compactBox_iff]; intro l
        simpa only [Function.comp_apply, Fin.append_right] using
          mem_compactBox_iff.mp hz (Fin.natAdd m l)
    choose Tc hTc_term hTc_eq using fun a : Fin d ↦
      exists_isTermFun_eqOn_compactBox
        ((hrc_an a).mono (hbox_zv_sub.trans (Metric.ball_subset_ball (hρ_z_le_rc a))))
    obtain ⟨M_rt, ρ_rt, hρ_rt_term, hρ_rt_cov⟩ := exists_isTermFun_roots_monic d hd_pos
    -- Key equivalence between `B_loc` and the CAD graph union over `i : Fin M`.
    let A : Fin M → Set (Fin (m + k) → ℝ) := fun i ↦
      {z | z ∘ Fin.castAdd k ∈ compactBox ax bx ∧ z ∘ Fin.natAdd m ∈ compactBox av bv ∧ Φ z ∈ C i}
    let B_cad : Fin M → Set (Fin (m + (k + 1)) → ℝ) := fun i ↦
      {z | ∃ v : Fin k → ℝ, Fin.append (z ∘ Fin.castAdd (k + 1)) v ∈ A i ∧
        z ∘ Fin.natAdd m = E (v, t₀ + θ i (Φ (Fin.append (z ∘ Fin.castAdd (k + 1)) v)))}
    have hΦ_cons : ∀ (x : Fin m → ℝ) (v : Fin k → ℝ) (sVal : ℝ),
        x ∈ compactBox ax bx → v ∈ compactBox av bv →
        (Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x v)) ∈ S_semi ↔
          -ρt ≤ sVal ∧ sVal ≤ ρt ∧
          F (Fin.append x (E (v, t₀ + sVal))) = 0 ∧
          (∀ j : Fin s, 0 < g j (Fin.append x (E (v, t₀ + sVal)))) ∧
          E (v, t₀ + sVal) ∈ compactBox ay by_) := by
      intro x v sVal hx hv
      have hcomp_c : ∀ a : Fin d,
          Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x v))
            (Fin.succ (Fin.castAdd (s * d + k) a)) = c a (Fin.append x v) := fun a ↦ by
        simp only [Fin.cons_succ, Φ, Fin.append_left]
      have hcomp_r : ∀ (j : Fin s) (a : Fin d),
          Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x v))
            (Fin.succ (Fin.natAdd d (Fin.castAdd k (finProdFinEquiv (j, a))))) =
            r_div j a (Fin.append x v) := fun j a ↦ by
        simp only [Fin.cons_succ, Φ, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]
      have hcomp_v : (fun l : Fin k ↦
          Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x v))
            (Fin.succ (Fin.natAdd d (Fin.natAdd (s * d) l)))) = v := by
        ext l; simp only [Fin.cons_succ, Φ, Fin.append_right, Function.comp_apply]
      have hlift_eq : liftE (Fin.append x v, t₀ + sVal) = Fin.append x (E (v, t₀ + sVal)) := by
        change Fin.append (Fin.append x v ∘ Fin.castAdd k)
          (E (Fin.append x v ∘ Fin.natAdd m, t₀ + sVal)) = _
        have h1 : Fin.append x v ∘ Fin.castAdd k = x := funext (Fin.append_left x v)
        have h2 : Fin.append x v ∘ Fin.natAdd m = v := funext (Fin.append_right x v)
        rw [h1, h2]
      simp only [S_semi, Set.mem_ofPred_eq, Fin.cons_zero, hcomp_c, hcomp_r, hcomp_v,
        mem_compactBox_iff]
      constructor
      · rintro ⟨hmonic, hlo, hhi, hrem, hbox⟩
        have hzv_ball : Fin.append x v ∈ Metric.ball z₀ r_z :=
          Metric.ball_subset_ball hρ_z_le_rz (hball_z x v hx hv)
        have ht_ball : t₀ + sVal ∈ Metric.ball t₀ r_t := by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
          dsimp only [ρt] at hlo hhi; constructor <;> linarith
        have hspec := hPzt (hr_z_sub hzv_ball) (hr_t_sub ht_ball)
        have hF0 : F (Fin.append x (E (v, t₀ + sVal))) = 0 := by
          rw [← hlift_eq]
          change Ftilde (Fin.append x v, t₀ + sVal) = 0
          rw [hspec.1, add_sub_cancel_left, hmonic, zero_mul]
        have hg_pos : ∀ j : Fin s, 0 < g j (Fin.append x (E (v, t₀ + sVal))) := fun j ↦ by
          rw [← hlift_eq]
          change 0 < gtilde j (Fin.append x v, t₀ + sVal)
          rw [hspec.2.2 j, add_sub_cancel_left, hmonic, zero_mul, zero_add]
          exact hrem j
        exact ⟨hlo, hhi, hF0, hg_pos, hbox⟩
      · rintro ⟨hlo, hhi, hF0, hg_pos, hbox⟩
        have hzv_ball : Fin.append x v ∈ Metric.ball z₀ r_z :=
          Metric.ball_subset_ball hρ_z_le_rz (hball_z x v hx hv)
        have ht_ball : t₀ + sVal ∈ Metric.ball t₀ r_t := by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
          dsimp only [ρt] at hlo hhi; constructor <;> linarith
        have hspec := hPzt (hr_z_sub hzv_ball) (hr_t_sub ht_ball)
        have hmonic :
            (TauCeti.Polynomial.monicOfCoeff (fun a ↦ c a (Fin.append x v))).eval sVal = 0 := by
          have hFt0 : Ftilde (Fin.append x v, t₀ + sVal) = 0 := by
            dsimp only [Ftilde]; rw [hlift_eq]; exact hF0
          have hprod :
              (TauCeti.Polynomial.monicOfCoeff (fun a ↦ c a (Fin.append x v))).eval sVal *
                u (Fin.append x v, t₀ + sVal) = 0 := by
            simpa only [add_sub_cancel_left] using hspec.1.symm.trans hFt0
          exact (mul_eq_zero.mp hprod).resolve_right hspec.2.1
        have hrem : ∀ j : Fin s, 0 < ∑ a : Fin d, r_div j a (Fin.append x v) * sVal ^ (a : ℕ) :=
          fun j ↦ by
            have hgt : 0 < gtilde j (Fin.append x v, t₀ + sVal) := by
              dsimp only [gtilde]; rw [hlift_eq]; exact hg_pos j
            rw [hspec.2.2 j, add_sub_cancel_left, hmonic, zero_mul, zero_add] at hgt
            exact hgt
        exact ⟨hmonic, hlo, hhi, hrem, hbox⟩
    have hB_loc_eq : B_loc = ⋃ i : Fin M, B_cad i := by
      ext z
      let x := z ∘ Fin.castAdd (k + 1)
      let y := z ∘ Fin.natAdd m
      have hz_eq : Fin.append x y = z := by
        ext idx; refine Fin.addCases (fun a ↦ Fin.append_left _ _ a)
          (fun b ↦ Fin.append_right _ _ b) idx
      simp only [B_loc, B_cad, A, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hy, hFz, hgz⟩
        have ⟨hv, ht_le⟩ := hball_y y hy
        set v := (E.symm y).1
        set sVal := (E.symm y).2 - t₀
        have hy_E : E (v, t₀ + sVal) = y := by
          have hts : t₀ + sVal = (E.symm y).2 := by ring
          rw [hts]; exact E.apply_symm_apply y
        have hmem_semi : Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x v)) ∈ S_semi := by
          rw [hΦ_cons x v sVal hx hv, hy_E, hz_eq]
          exact ⟨(abs_le.mp ht_le).1, (abs_le.mp ht_le).2, hFz, hgz, hy⟩
        rw [hS_eq] at hmem_semi
        rcases Set.mem_iUnion.mp hmem_semi with ⟨i, hi_C, hi_θ⟩
        simp only [Fin.tail_cons, Fin.cons_zero] at hi_C hi_θ
        refine ⟨i, v, ⟨?_, ?_, hi_C⟩, ?_⟩
        · have h1 : Fin.append x v ∘ Fin.castAdd k = x := funext (Fin.append_left x v)
          rwa [h1]
        · have h2 : Fin.append x v ∘ Fin.natAdd m = v := funext (Fin.append_right x v)
          rwa [h2]
        · rw [← hi_θ, hy_E]
      · rintro ⟨i, v, ⟨hx', hv', hΦC⟩, hy_eq⟩
        have h1 : Fin.append x v ∘ Fin.castAdd k = x := funext (Fin.append_left x v)
        have h2 : Fin.append x v ∘ Fin.natAdd m = v := funext (Fin.append_right x v)
        rw [h1] at hx'; rw [h2] at hv'
        set sVal := θ i (Φ (Fin.append x v))
        have hmem_semi : Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x v)) ∈ S_semi := by
          rw [hS_eq]
          refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
          · simpa only [Fin.tail_cons] using hΦC
          · simp only [Fin.cons_zero, Fin.tail_cons, sVal]
        have hres := (hΦ_cons x v sVal hx' hv').mp hmem_semi
        have hz_E : Fin.append x (E (v, t₀ + sVal)) = z := by rw [← hy_eq, hz_eq]
        rw [hz_E] at hres
        exact ⟨hx', hy_eq.symm ▸ hres.2.2.2.2, hres.2.2.1, hres.2.2.2.1⟩
    -- Prove `HasFiberElimination (B_cad i)` for each `i : Fin M`.
    change HasFiberElimination B_loc
    rw [hB_loc_eq]
    refine HasFiberElimination.iUnion_fin fun i ↦ ?_
    -- Pull `C i` back to `unitCube (m + k)` via the box rescaling map.
    let cx : Fin m → ℝ := fun j ↦ (ax j + bx j) / 2
    let rx : Fin m → ℝ := fun j ↦ (bx j - ax j) / 2
    let φx : (Fin m → ℝ) → (Fin m → ℝ) := fun u j ↦ cx j + rx j * u j
    let φv : (Fin k → ℝ) → (Fin k → ℝ) := fun u l ↦ (av l + bv l) / 2 + (bv l - av l) / 2 * u l
    let φzv : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) := fun w ↦
      Fin.append (φx (w ∘ Fin.castAdd k)) (φv (w ∘ Fin.natAdd m))
    have hφzv_an : AnalyticOnNhd ℝ φzv (unitCube (m + k)) := by
      intro w _
      rw [analyticAt_pi_iff]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · exact ((analyticAt_const (v := cx a)).add ((analyticAt_const (v := rx a)).mul
          (analyticAt_coord (Fin.castAdd k a) w))).congr
          (Filter.Eventually.of_forall fun u ↦ by
            simp only [φx, Fin.append_left, Function.comp_apply, Pi.add_apply, Pi.mul_apply])
      · exact ((analyticAt_const (v := (av b + bv b) / 2)).add
          ((analyticAt_const (v := (bv b - av b) / 2)).mul
            (analyticAt_coord (Fin.natAdd m b) w))).congr
          (Filter.Eventually.of_forall fun u ↦ by
            simp only [φv, Fin.append_right, Function.comp_apply, Pi.add_apply, Pi.mul_apply])
    have hφzv_maps : Set.MapsTo φzv (unitCube (m + k)) (Metric.ball z₀ ρ_z) := by
      intro w hw
      have hw1 : w ∘ Fin.castAdd k ∈ unitCube m := by
        rw [mem_unitCube_iff]; intro j; exact mem_unitCube_iff.mp hw (Fin.castAdd k j)
      have hw2 : w ∘ Fin.natAdd m ∈ unitCube k := by
        rw [mem_unitCube_iff]; intro l; exact mem_unitCube_iff.mp hw (Fin.natAdd m l)
      refine hball_z (φx (w ∘ Fin.castAdd k)) (φv (w ∘ Fin.natAdd m)) ?_ ?_
      · rw [mem_compactBox_iff]; intro j
        have hhj := mem_unitCube_iff.mp hw1 j
        have hlt := habx j
        dsimp only [φx, cx, rx]; constructor <;> nlinarith
      · rw [mem_compactBox_iff]; intro l
        have hhl := mem_unitCube_iff.mp hw2 l
        have hlt := hav_lt_bv l
        dsimp only [φv]; constructor <;> nlinarith
    obtain ⟨Q, U_bas, hU_bas, hU_eq⟩ := isSemialgebraic_preimage_analytic_eq_finite_union_basic
      (hC_semi i) (hΦ_an.comp hφzv_an hφzv_maps)
    have hA_elim : HasFiberElimination (A i) := by
      refine HasFiberElimination.of_compactBox_rescaling habx hav_lt_bv
        (B := {z | Φ z ∈ C i}) ?_
      have hpull : {w : Fin (m + k) → ℝ | w ∈ unitCube (m + k) ∧ Φ (φzv w) ∈ C i} =
          ⋃ q : Fin Q, U_bas q := hU_eq
      exact (HasFiberElimination.iUnion_fin fun q ↦ hIH m (U_bas q) (hU_bas q)).of_eq hpull.symm
    rcases hA_elim with ⟨hQA, hCA, NA, τA, hτA_term, hwA⟩
    -- Build the 3 clauses for `B_cad i` from `A i`!
    refine ⟨?_, ?_, NA * M_rt, fun idx l x ↦
      E (fun j ↦ τA (finProdFinEquiv.symm idx).1 j x,
        t₀ + ρ_rt (finProdFinEquiv.symm idx).2
          (fun a ↦ Tc a (Fin.append x (fun j ↦ τA (finProdFinEquiv.symm idx).1 j x)))) l,
      fun idx l ↦ ?_, fun x ⟨y, hy⟩ ↦ ?_⟩
    · -- Clause 1: projection of `B_cad i` equals projection of `A i`.
      refine hQA.of_eq ?_
      ext x
      have hcomp1 : ∀ y : Fin (k + 1) → ℝ, Fin.append x y ∘ Fin.castAdd (k + 1) = x :=
        fun y ↦ funext (Fin.append_left x y)
      have hcomp2 : ∀ y : Fin (k + 1) → ℝ, Fin.append x y ∘ Fin.natAdd m = y :=
        fun y ↦ funext (Fin.append_right x y)
      simp only [B_cad, Set.mem_ofPred_eq, hcomp1, hcomp2]
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨E (v, t₀ + θ i (Φ (Fin.append x v))), v, hv, rfl⟩
      · rintro ⟨_, v, hv, _⟩
        exact ⟨v, hv⟩
    · -- Clause 2: `B_cad i` is the continuous fiber image of `A i`.
      let Ψ : (Fin m → ℝ) → (Fin k → ℝ) → (Fin (k + 1) → ℝ) :=
        fun x v ↦ E (v, t₀ + θ i (Φ (Fin.append x v)))
      refine (hCA.image_fiber Ψ fun x ↦ ?_).of_eq (by ext z; rfl)
      have happ_cont : Continuous (fun v : Fin k → ℝ ↦ Fin.append x v) :=
        continuous_pi fun idx ↦ Fin.addCases (fun a ↦ by simpa using continuous_const)
          (fun b ↦ by simpa using continuous_apply b) idx
      have hΦx_cont : ContinuousOn (fun v ↦ Φ (Fin.append x v))
          {v : Fin k → ℝ | Fin.append x v ∈ A i} := by
        refine (hΦ_an.continuousOn.comp happ_cont.continuousOn fun v hv ↦ ?_)
        have hx' : x ∈ compactBox ax bx := by
          have h1 : Fin.append x v ∘ Fin.castAdd k = x := funext (Fin.append_left x v)
          exact h1 ▸ hv.1
        have hv' : v ∈ compactBox av bv := by
          have h2 : Fin.append x v ∘ Fin.natAdd m = v := funext (Fin.append_right x v)
          exact h2 ▸ hv.2.1
        exact hball_z x v hx' hv'
      have hθx_cont : ContinuousOn (fun v ↦ θ i (Φ (Fin.append x v)))
          {v : Fin k → ℝ | Fin.append x v ∈ A i} :=
        (hθ_cont i).comp hΦx_cont fun v hv ↦ hv.2.2
      exact E.continuous.comp_continuousOn
        (continuous_id.continuousOn.prodMk (continuousOn_const.add hθx_cont))
    · -- Clause 3a: each witness coordinate is an `anStarFamily` term function.
      let r := (finProdFinEquiv.symm idx).1
      let u_idx := (finProdFinEquiv.symm idx).2
      let L_coord : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) l).comp
          ((E : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ)).comp
            ((splitLastCLE k).symm : (Fin (k + 1) → ℝ) →L[ℝ] ((Fin k → ℝ) × ℝ)))
      have hL_term : IsTermFun anStarFamily L_coord := isTermFun_clm anStarFamily L_coord
      let argVec : Fin (k + 1) → (Fin m → ℝ) → ℝ := fun idx' x ↦
        Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ τA r j x)
          (t₀ + ρ_rt u_idx (fun a ↦ Tc a (Fin.append x (fun j ↦ τA r j x)))) idx'
      have harg_term : ∀ idx', IsTermFun anStarFamily (argVec idx') := fun idx' ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) idx'
        · simp only [argVec, Fin.snoc_last]
          refine (IsTermFun.const t₀).add ((hρ_rt_term u_idx).comp_vec fun a ↦ ?_)
          have hTc_star : IsTermFun anStarFamily (Tc a) :=
            (hTc_term a).mono fun n ↦ (restrictedAnalyticFamily_subset_anInvFamily n).trans
              (anInvFamily_subset_anStarFamily n)
          refine hTc_star.comp_vec fun idx2 ↦ ?_
          refine Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) idx2
          · simpa only [Fin.append_left] using IsTermFun.proj (F := anStarFamily) a'
          · simpa only [Fin.append_right] using hτA_term r b'
        · simp only [argVec, Fin.snoc_castSucc]
          exact hτA_term r j
      have hfun_eq : (fun x ↦ E (fun j ↦ τA r j x,
          t₀ + ρ_rt u_idx (fun a ↦ Tc a (Fin.append x (fun j ↦ τA r j x)))) l) =
          fun x ↦ L_coord (fun idx' ↦ argVec idx' x) := by
        ext x
        have hsnoc : (splitLastCLE k).symm (fun idx' ↦ argVec idx' x) =
            (fun j ↦ τA r j x,
              t₀ + ρ_rt u_idx (fun a ↦ Tc a (Fin.append x (fun j ↦ τA r j x)))) := by
          have harg_eq : (fun idx' ↦ argVec idx' x) =
              splitLastCLE k (fun j ↦ τA r j x,
                t₀ + ρ_rt u_idx (fun a ↦ Tc a (Fin.append x (fun j ↦ τA r j x)))) := rfl
          rw [harg_eq]
          exact (splitLastCLE k).symm_apply_apply _
        change E _ l = E ((splitLastCLE k).symm (fun idx' ↦ argVec idx' x)) l
        rw [hsnoc]
      dsimp only
      rw [hfun_eq]
      exact hL_term.comp_vec harg_term
    · -- Clause 3b: witnessing property over every `x`.
      rcases hy with ⟨v0, hv0A, _⟩
      have h1_0 : Fin.append x y ∘ Fin.castAdd (k + 1) = x := funext (Fin.append_left x y)
      rw [h1_0] at hv0A
      obtain ⟨r, hrA⟩ := hwA x ⟨v0, hv0A⟩
      set vstar : Fin k → ℝ := fun j ↦ τA r j x
      set sVal : ℝ := θ i (Φ (Fin.append x vstar))
      have hmem_semi : Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x vstar)) ∈ S_semi := by
        rw [hS_eq]
        refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
        · simpa only [Fin.tail_cons] using hrA.2.2
        · simp only [Fin.cons_zero, Fin.tail_cons, sVal]
      have hzv_box : Fin.append x vstar ∈ compactBox (Fin.append ax av) (Fin.append bx bv) := by
        rw [mem_compactBox_iff]
        intro idx
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
        · have h1 : Fin.append x vstar ∘ Fin.castAdd k = x := funext (Fin.append_left x vstar)
          have hx' : x ∈ compactBox ax bx := h1 ▸ hrA.1
          simpa only [Fin.append_left] using mem_compactBox_iff.mp hx' a
        · have h2 : Fin.append x vstar ∘ Fin.natAdd m = vstar :=
            funext (Fin.append_right x vstar)
          have hv' : vstar ∈ compactBox av bv := h2 ▸ hrA.2.1
          simpa only [Fin.append_right] using mem_compactBox_iff.mp hv' b
      have hTc_eq_c : (fun a : Fin d ↦ Tc a (Fin.append x vstar)) =
          fun a : Fin d ↦ c a (Fin.append x vstar) := funext fun a ↦ hTc_eq a hzv_box
      have hroot : (TauCeti.Polynomial.monicOfCoeff
          (fun a : Fin d ↦ Tc a (Fin.append x vstar))).eval sVal = 0 := by
        rw [hTc_eq_c]
        have hcomp_c : ∀ a : Fin d,
            Fin.cons (α := fun _ ↦ ℝ) sVal (Φ (Fin.append x vstar))
              (Fin.succ (Fin.castAdd (s * d + k) a)) = c a (Fin.append x vstar) := fun a ↦ by
          simp only [Fin.cons_succ, Φ, Fin.append_left]
        simpa only [S_semi, Set.mem_ofPred_eq, Fin.cons_zero, hcomp_c] using hmem_semi.1
      obtain ⟨u_idx, hu_eq⟩ := hρ_rt_cov (fun a ↦ Tc a (Fin.append x vstar)) sVal hroot
      refine ⟨finProdFinEquiv (r, u_idx), vstar, ?_, ?_⟩
      · have h1 : ∀ y' : Fin (k + 1) → ℝ, Fin.append x y' ∘ Fin.castAdd (k + 1) = x :=
          fun y' ↦ funext (Fin.append_left x y')
        simpa only [h1] using hrA
      · have h1 : ∀ y' : Fin (k + 1) → ℝ, Fin.append x y' ∘ Fin.castAdd (k + 1) = x :=
          fun y' ↦ funext (Fin.append_left x y')
        have h2 : ∀ y' : Fin (k + 1) → ℝ, Fin.append x y' ∘ Fin.natAdd m = y' :=
          fun y' ↦ funext (Fin.append_right x y')
        rw [h1, h2]
        ext l
        simp only [Equiv.symm_apply_apply, vstar, hu_eq, sVal]

end Real
