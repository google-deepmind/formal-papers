/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import PaperLib.Geometry.HyperplaneArrangement.SubsetLevel

/-!
# Zaslavsky's Theorem and Region Levels under Parallel Hyperplane Addition

Topological connected-component regions, open sign-chamber characterization, Zaslavsky's
region-counting formula in terms of `charPolySet`, and Ehrenborg's parallel-addition recurrence for
region level counts of finite real affine arrangements `A : Finset (AffineHyperplane ℝ V)`.

## Main declarations

- **Complement, topological regions, and region level counts**: `setAffineComplement`, `IsRegion`,
  `Region`, `regionOfPoint`, `regionCount`, `regionLevel`, `regionLevelCount`.
- **Open sign chambers, finiteness, and affine invariance**: `openSignChamber`,
  `isRegion_iff_exists_openSignChamber`, `regionEquivSignChamber`, `Region.isOpen`, `Region.convex`,
  `setAffineComplement_nonempty`, `instNonemptyRegion`, `instFintypeRegion`, `regionCount_pos`,
  `regionLevel_le_finrank`, `sum_regionLevelCount`, `regionEquivMapAffine`, `regionCount_mapAffine`,
  `regionLevelCount_mapAffine`, `regionCount_empty`, `regionLevelCount_empty`.
- **Region splitting and Zaslavsky's theorem**: `restrictAffine_insert_self`,
  `restrictAlong_insert_self`, `splitRegionEquivRestrict`, `regionCount_insert_of_notMem`,
  `regionCount_eq_add_restrictAlong`, `regionCount_cast_eq_neg_one_pow_mul_eval_neg_one`.
- **Central levels and parallel-addition level recurrence**: `regionLevel_eq_finrank_of_zero_mem`,
  `regionLevelCount_of_zero_mem`, `regionLevelCount_insert_of_parallel`,
  `regionLevelCount_insert_top_of_parallel`.
- **Euclidean benchmark and hypothesis-sharpness witnesses**: `euclidLineXZero`, `euclidLineXOne`,
  `euclidLineYZero`, `euclidParallelLines`, `regionCount_euclidParallelLines`,
  `regionLevelCount_euclidParallelLines`, `regionLevelCount_insert_not_parallel_counterexample`.

## References

* Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements via levels
  of regions*, arXiv:2411.03756 (2024) (source licensed under CC BY 4.0).
-/

public section
namespace HyperplaneArrangement
open scoped Affine Finset
open Module (finrank)

private lemma connectedComponentIn_eq_of_isPreconnected_isOpen {α : Type*} [TopologicalSpace α]
    {M U : Set α} (V_open : Set α) {x : α} (hx : x ∈ U) (hUM : U ⊆ M)
    (hcov : connectedComponentIn M x ⊆ U ∪ V_open) (hconn : IsPreconnected U) (hU : IsOpen U)
    (hV : IsOpen V_open) (hdisj : Disjoint U V_open) : connectedComponentIn M x = U := by
  refine subset_antisymm (fun y hy ↦ ?_) (hconn.subset_connectedComponentIn hx hUM)
  by_contra hyU
  obtain ⟨z, _, hzU, hzV⟩ := isPreconnected_connectedComponentIn U V_open hU hV hcov
    ⟨x, mem_connectedComponentIn (hUM hx), hx⟩ ⟨y, hy, (hcov hy).resolve_left hyU⟩
  exact Set.disjoint_left.mp hdisj hzU hzV

private lemma notMem_finset_sum_abs_add_one (s : Finset ℝ) : (∑ r ∈ s, |r|) + 1 ∉ s := fun h ↦ by
  linarith [Finset.single_le_sum (fun r _ ↦ abs_nonneg r) h, le_abs_self ((∑ r ∈ s, |r|) + 1)]

/-! ### 1. Complement, topological connected-component regions, and region level counts -/

section Definitions
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Complement `{x : V | ∀ H ∈ A, x ∉ H}` of a finite real affine hyperplane arrangement `A`. -/
def setAffineComplement (A : Finset (AffineHyperplane ℝ V)) : Set V := {x : V | ∀ H ∈ A, x ∉ H}

lemma setAffineComplement_def (A : Finset (AffineHyperplane ℝ V)) :
    setAffineComplement A = {x : V | ∀ H ∈ A, x ∉ H} := by rfl

@[simp, grind =] theorem mem_setAffineComplement_iff {A : Finset (AffineHyperplane ℝ V)} {x : V} :
    x ∈ setAffineComplement A ↔ ∀ H ∈ A, x ∉ H := by rfl

/-- `setAffineComplement A` is the complement of the union of all hyperplanes in `A`. -/
theorem setAffineComplement_eq_compl_biUnion (A : Finset (AffineHyperplane ℝ V)) :
    setAffineComplement A = (⋃ H ∈ A, (H : Set V))ᶜ := by ext x; simp

@[simp] theorem setAffineComplement_empty :
    setAffineComplement (∅ : Finset (AffineHyperplane ℝ V)) = Set.univ := by ext x; simp

/-- Inserting `H₀` removes `(H₀ : Set V)` from `setAffineComplement A`. -/
theorem setAffineComplement_insert [DecidableEq (AffineHyperplane ℝ V)]
    (H₀ : AffineHyperplane ℝ V) (A : Finset (AffineHyperplane ℝ V)) :
    setAffineComplement (insert H₀ A) = setAffineComplement A \ (H₀ : Set V) := by
  ext x; simp only [mem_setAffineComplement_iff, Finset.mem_insert, forall_eq_or_imp]
  exact ⟨fun ⟨h₀, hA⟩ ↦ ⟨hA, h₀⟩, fun ⟨hA, h₀⟩ ↦ ⟨h₀, hA⟩⟩

/-- A subset `R ⊆ V` is a **region** of `A` if it is the topological connected component inside
`setAffineComplement A` of some point `x ∈ setAffineComplement A`. -/
def IsRegion (A : Finset (AffineHyperplane ℝ V)) (R : Set V) : Prop :=
  ∃ x ∈ setAffineComplement A, R = connectedComponentIn (setAffineComplement A) x

lemma isRegion_def (A : Finset (AffineHyperplane ℝ V)) (R : Set V) :
    IsRegion A R ↔
      ∃ x ∈ setAffineComplement A, R = connectedComponentIn (setAffineComplement A) x := by rfl

@[simp, grind =] theorem isRegion_iff {A : Finset (AffineHyperplane ℝ V)} {R : Set V} :
    IsRegion A R ↔
      ∃ x ∈ setAffineComplement A, R = connectedComponentIn (setAffineComplement A) x := by rfl

/-- Bundled topological region (connected component of `setAffineComplement A`) of `A`. -/
@[expose] def Region (A : Finset (AffineHyperplane ℝ V)) : Type _ := {R : Set V // IsRegion A R}

namespace Region
variable {A : Finset (AffineHyperplane ℝ V)} (R : Region A) {R₁ R₂ : Region A}
/-- `SetLike` structure on `Region A` with underlying point set `(R.1 : Set V)`. -/
instance instSetLike : SetLike (Region A) V := ⟨Subtype.val, fun _ _ h ↦ Subtype.ext h⟩

@[simp] theorem coe_mk (S : Set V) (hS : IsRegion A S) :
    ((⟨S, hS⟩ : Region A) : Set V) = S := by rfl

@[ext] theorem ext (h : ∀ x, x ∈ R₁ ↔ x ∈ R₂) : R₁ = R₂ := SetLike.ext h

/-- Underlying `IsRegion` witness for `R : Region A`. -/
theorem isRegion : IsRegion A (R : Set V) := R.property

/-- Every region of `A` is nonempty. -/
theorem nonempty : (R : Set V).Nonempty :=
  let ⟨x, hx, hEq⟩ := isRegion_iff.mp R.isRegion; ⟨x, hEq.symm ▸ mem_connectedComponentIn hx⟩

/-- Every region of `A` is contained in `setAffineComplement A`. -/
theorem subset_setAffineComplement : (R : Set V) ⊆ setAffineComplement A :=
  let ⟨x, _, hEq⟩ := isRegion_iff.mp R.isRegion
  hEq.symm ▸ connectedComponentIn_subset (setAffineComplement A) x

/-- Every region of `A` is topologically connected. -/
theorem isConnected : IsConnected (R : Set V) :=
  let ⟨_, hx, hEq⟩ := isRegion_iff.mp R.isRegion
  hEq.symm ▸ isConnected_connectedComponentIn_iff.mpr hx
end Region

/-- The connected-component region of `A` containing `x ∈ setAffineComplement A`. -/
noncomputable def regionOfPoint {A : Finset (AffineHyperplane ℝ V)} {x : V}
    (hx : x ∈ setAffineComplement A) : Region A :=
  ⟨connectedComponentIn (setAffineComplement A) x, ⟨x, hx, rfl⟩⟩

@[simp] theorem coe_regionOfPoint {A : Finset (AffineHyperplane ℝ V)} {x : V}
    (hx : x ∈ setAffineComplement A) :
    (regionOfPoint hx : Set V) = connectedComponentIn (setAffineComplement A) x := by rfl

/-- Every point `x ∈ setAffineComplement A` belongs to `regionOfPoint hx`. -/
theorem mem_regionOfPoint_self {A : Finset (AffineHyperplane ℝ V)} {x : V}
    (hx : x ∈ setAffineComplement A) : x ∈ regionOfPoint hx := mem_connectedComponentIn hx

/-- Any region `R : Region A` containing `x` equals `regionOfPoint` at `x`. -/
theorem eq_regionOfPoint_of_mem {A : Finset (AffineHyperplane ℝ V)} {R : Region A} {x : V}
    (hx : x ∈ R) : R = regionOfPoint (R.subset_setAffineComplement hx) :=
  let ⟨_, _, hEq⟩ := isRegion_iff.mp R.isRegion
  SetLike.coe_injective (hEq.trans (connectedComponentIn_eq (hEq ▸ hx)))

/-- Distinct regions of `A` have disjoint underlying point sets. -/
theorem Region.disjoint_of_ne {A : Finset (AffineHyperplane ℝ V)} {R₁ R₂ : Region A}
    (hne : R₁ ≠ R₂) : Disjoint (R₁ : Set V) (R₂ : Set V) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((eq_regionOfPoint_of_mem hx₁).trans (eq_regionOfPoint_of_mem hx₂).symm)

/-- Total number of regions `r(A) = |Region A|` of a finite real affine arrangement `A`. -/
noncomputable def regionCount (A : Finset (AffineHyperplane ℝ V)) : ℕ := Nat.card (Region A)

lemma regionCount_def (A : Finset (AffineHyperplane ℝ V)) :
    regionCount A = Nat.card (Region A) := by rfl

/-- Ehrenborg's metric subset level `ℓ(R)` of a region `R : Region A`. -/
noncomputable def regionLevel {A : Finset (AffineHyperplane ℝ V)} (R : Region A) : ℕ :=
  subsetLevel (R : Set V)

lemma regionLevel_def {A : Finset (AffineHyperplane ℝ V)} (R : Region A) :
    regionLevel R = subsetLevel (R : Set V) := by rfl

@[simp] theorem regionLevel_eq_subsetLevel {A : Finset (AffineHyperplane ℝ V)} (R : Region A) :
    regionLevel R = subsetLevel (R : Set V) := by rfl

/-- Number `r_k(A)` of regions of `A` having metric subset level equal to `k`. -/
noncomputable def regionLevelCount (A : Finset (AffineHyperplane ℝ V)) (k : ℕ) : ℕ :=
  Nat.card {R : Region A // regionLevel R = k}

lemma regionLevelCount_def (A : Finset (AffineHyperplane ℝ V)) (k : ℕ) :
    regionLevelCount A k = Nat.card {R : Region A // regionLevel R = k} := by rfl
end Definitions

/-! ### 2. Open sign chambers, finiteness, nonemptiness, and affine transport -/

section SignChambers
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private lemma mem_iff_toDualPair_eq (H : AffineHyperplane ℝ V) (x : V) :
    x ∈ H ↔ H.toDualPair.1 x = H.toDualPair.2 := by
  conv_lhs => rw [← H.mkOfDual_toDualPair]
  exact AffineHyperplane.mem_mkOfDual_iff H.toDualPair_fst_ne_zero H.toDualPair.2

private lemma direction_eq_ker_toDualPair (H : AffineHyperplane ℝ V) :
    H.direction = LinearMap.ker H.toDualPair.1 := by
  conv_lhs => rw [← H.mkOfDual_toDualPair]
  exact AffineHyperplane.direction_mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2

private lemma parallel_iff_exists_unit_smul (H₀ H₁ : AffineHyperplane ℝ V) :
    H₀.Parallel H₁ ↔ ∃ u : ℝˣ, H₀.toDualPair.1 = (u : ℝ) • H₁.toDualPair.1 := by
  conv_lhs => rw [← H₀.mkOfDual_toDualPair, ← H₁.mkOfDual_toDualPair]
  exact AffineHyperplane.parallel_mkOfDual_iff _ _ _ _

private lemma exists_apply_ne_zero {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ∃ v : V, f v ≠ 0 := by
  by_contra h; push Not at h; exact hf (LinearMap.ext h)

private lemma convex_openPolyhedron {ι : Type*} (g : ι → V →ₗ[ℝ] ℝ) (d : ι → ℝ) :
    Convex ℝ (openPolyhedron g d) := fun x hx y hy a b ha hb hab ↦ mem_openPolyhedron_iff.mpr
  fun i ↦ by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hxi := mem_openPolyhedron_iff.mp hx i; have hyi := mem_openPolyhedron_iff.mp hy i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add, zero_mul] at hab ⊢; rw [hab, one_mul]; exact hyi
    · exact lt_of_eq_of_lt (by rw [← one_mul (d i), ← hab]) (by nlinarith)

private lemma convex_gt_halfspace (f : V →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : V | c < f x} :=
  (show {x : V | c < f x} = openPolyhedron (fun _ : Unit ↦ f) (fun _ ↦ c) by ext x; simp) ▸
    convex_openPolyhedron _ _

/-- Open sign chamber of `A` associated with `σ : ↥A → Bool` relative to `toDualPair`. -/
noncomputable def openSignChamber (A : Finset (AffineHyperplane ℝ V)) (σ : ↥A → Bool) : Set V :=
  openPolyhedron (fun H : ↥A ↦ if σ H then H.val.toDualPair.1 else -H.val.toDualPair.1)
    (fun H : ↥A ↦ if σ H then H.val.toDualPair.2 else -H.val.toDualPair.2)

lemma openSignChamber_def (A : Finset (AffineHyperplane ℝ V)) (σ : ↥A → Bool) :
    openSignChamber A σ =
      openPolyhedron (fun H : ↥A ↦ if σ H then H.val.toDualPair.1 else -H.val.toDualPair.1)
        (fun H : ↥A ↦ if σ H then H.val.toDualPair.2 else -H.val.toDualPair.2) := by rfl

@[simp, grind =] theorem mem_openSignChamber_iff {A : Finset (AffineHyperplane ℝ V)}
    {σ : ↥A → Bool} {x : V} : x ∈ openSignChamber A σ ↔ ∀ H : ↥A,
      if σ H then H.val.toDualPair.2 < H.val.toDualPair.1 x
      else H.val.toDualPair.1 x < H.val.toDualPair.2 := by
  rw [openSignChamber_def, mem_openPolyhedron_iff]
  exact forall_congr' fun H ↦ by cases σ H <;> simp

private noncomputable def signVecOfPoint (A : Finset (AffineHyperplane ℝ V)) (x : V) :
    ↥A → Bool := by classical exact fun H ↦ decide (H.val.toDualPair.2 < H.val.toDualPair.1 x)

private lemma mem_openSignChamber_signVecOfPoint {A : Finset (AffineHyperplane ℝ V)} {x : V}
    (hx : x ∈ setAffineComplement A) : x ∈ openSignChamber A (signVecOfPoint A x) := by
  classical rw [mem_openSignChamber_iff]; intro H
  have hne := (mem_iff_toDualPair_eq H.val x).not.mp (hx H.val H.property); dsimp [signVecOfPoint]
  by_cases hlt : H.val.toDualPair.2 < H.val.toDualPair.1 x
  · simp [hlt]
  · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) hne]

/-- Every open sign chamber `openSignChamber A σ` is convex. -/
theorem convex_openSignChamber (A : Finset (AffineHyperplane ℝ V)) (σ : ↥A → Bool) :
    Convex ℝ (openSignChamber A σ) := openSignChamber_def A σ ▸ convex_openPolyhedron _ _

/-- Distinct sign vectors `σ₁ ≠ σ₂` cut out disjoint open sign chambers. -/
theorem disjoint_openSignChamber {A : Finset (AffineHyperplane ℝ V)} {σ₁ σ₂ : ↥A → Bool}
    (hne : σ₁ ≠ σ₂) : Disjoint (openSignChamber A σ₁) (openSignChamber A σ₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; funext H
  have h₁ := mem_openSignChamber_iff.mp hx₁ H; have h₂ := mem_openSignChamber_iff.mp hx₂ H
  cases hσ₁ : σ₁ H <;> cases hσ₂ : σ₂ H
  · rfl
  · rw [hσ₁] at h₁; rw [hσ₂] at h₂; exact (lt_asymm (by simpa using h₁) (by simpa using h₂)).elim
  · rw [hσ₁] at h₁; rw [hσ₂] at h₂; exact (lt_asymm (by simpa using h₁) (by simpa using h₂)).elim
  · rfl

/-- `setAffineComplement A` is the union of `openSignChamber A σ` over all `σ : ↥A → Bool`. -/
theorem setAffineComplement_eq_iUnion_openSignChamber (A : Finset (AffineHyperplane ℝ V)) :
    setAffineComplement A = ⋃ σ : ↥A → Bool, openSignChamber A σ := by
  ext x; rw [Set.mem_iUnion]
  refine ⟨fun hx ↦ ⟨signVecOfPoint A x, mem_openSignChamber_signVecOfPoint hx⟩, ?_⟩
  rintro ⟨σ, hx⟩ H hH; rw [mem_iff_toDualPair_eq]; have hσ := mem_openSignChamber_iff.mp hx ⟨H, hH⟩
  cases h : σ ⟨H, hH⟩ <;> rw [h] at hσ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hσ
  · exact hσ.ne
  · exact hσ.ne'

private lemma exists_forall_toDualPair_ne_zero (A : Finset (AffineHyperplane ℝ V)) :
    ∃ v : V, ∀ H ∈ A, H.toDualPair.1 v ≠ 0 := by
  classical induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert H₀ B _ ih =>
    obtain ⟨v, hv⟩ := ih; obtain ⟨w, hw⟩ := exists_apply_ne_zero H₀.toDualPair_fst_ne_zero
    let bad := (insert H₀ B).image fun H ↦ -H.toDualPair.1 w / H.toDualPair.1 v
    let t : ℝ := (∑ r ∈ bad, |r|) + 1; have ht := notMem_finset_sum_abs_add_one bad
    refine ⟨w + t • v, fun H hH h0 ↦ ?_⟩; rw [map_add, map_smul, smul_eq_mul] at h0
    rcases Finset.mem_insert.mp hH with rfl | hHB
    · by_cases hfv : H.toDualPair.1 v = 0
      · rw [hfv, mul_zero, add_zero] at h0; exact hw h0
      · exact ht (Finset.mem_image.mpr ⟨H, Finset.mem_insert_self H B,
          by rw [div_eq_iff hfv]; linarith⟩)
    · exact ht (Finset.mem_image.mpr ⟨H, Finset.mem_insert_of_mem hHB,
        by rw [div_eq_iff (hv H hHB)]; linarith⟩)

/-- Every finite real affine hyperplane arrangement `A` has a nonempty complement. -/
theorem setAffineComplement_nonempty (A : Finset (AffineHyperplane ℝ V)) :
    (setAffineComplement A).Nonempty := by
  classical obtain ⟨v, hv⟩ := exists_forall_toDualPair_ne_zero A
  let bad := A.image fun H ↦ H.toDualPair.2 / H.toDualPair.1 v; let t : ℝ := (∑ r ∈ bad, |r|) + 1
  refine ⟨t • v, fun H hH hx ↦ notMem_finset_sum_abs_add_one bad ?_⟩
  rw [mem_iff_toDualPair_eq, map_smul, smul_eq_mul] at hx
  exact Finset.mem_image.mpr ⟨H, hH, by rw [div_eq_iff (hv H hH)]; dsimp [t] at hx; linarith⟩

/-- Every finite real affine arrangement `A` has at least one region. -/
instance instNonemptyRegion (A : Finset (AffineHyperplane ℝ V)) : Nonempty (Region A) :=
  let ⟨_, hx⟩ := setAffineComplement_nonempty A; ⟨regionOfPoint hx⟩

/-- The empty arrangement on `V` has `regionCount` equal to `1`. -/
@[simp] theorem regionCount_empty : regionCount (∅ : Finset (AffineHyperplane ℝ V)) = 1 := by
  have : Unique (Region (∅ : Finset (AffineHyperplane ℝ V))) :=
    { default := regionOfPoint (x := (0 : V)) (by simp)
      uniq := fun R ↦ SetLike.coe_injective <| by
        obtain ⟨x, _, hEq⟩ := isRegion_iff.mp R.isRegion
        rw [hEq, coe_regionOfPoint, setAffineComplement_empty,
          convex_univ.isPreconnected.connectedComponentIn (Set.mem_univ x),
          convex_univ.isPreconnected.connectedComponentIn (Set.mem_univ (0 : V))] }
  rw [regionCount_def]; exact Nat.card_unique

section FiniteDimSignChambers
variable [FiniteDimensional ℝ V]
/-- In a finite-dimensional real normed space `V`, every `openSignChamber A σ` is open. -/
theorem isOpen_openSignChamber (A : Finset (AffineHyperplane ℝ V)) (σ : ↥A → Bool) :
    IsOpen (openSignChamber A σ) := by
  have heq : ∀ (g : ↥A → V →ₗ[ℝ] ℝ) (d : ↥A → ℝ),
      openPolyhedron g d = ⋂ H : ↥A, {x : V | d H < g H x} := fun _ _ ↦ by ext x; simp
  rw [openSignChamber_def, heq]; exact isOpen_iInter_of_finite fun _ ↦
    isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional _)

private lemma connectedComponentIn_eq_openSignChamber {A : Finset (AffineHyperplane ℝ V)}
    {σ : ↥A → Bool} {x : V} (hx : x ∈ openSignChamber A σ) :
    connectedComponentIn (setAffineComplement A) x = openSignChamber A σ := by
  have hUM : openSignChamber A σ ⊆ setAffineComplement A := by
    rw [setAffineComplement_eq_iUnion_openSignChamber]; exact Set.subset_iUnion _ σ
  let V_open : Set V := ⋃ ρ : {ρ : ↥A → Bool // ρ ≠ σ}, openSignChamber A ρ.val
  refine connectedComponentIn_eq_of_isPreconnected_isOpen V_open hx hUM (fun z hz ↦ ?_)
    (convex_openSignChamber A σ).isPreconnected (isOpen_openSignChamber A σ)
    (isOpen_iUnion fun ρ ↦ isOpen_openSignChamber A ρ.val) ?_
  · have hzM := connectedComponentIn_subset _ x hz
    rw [setAffineComplement_eq_iUnion_openSignChamber, Set.mem_iUnion] at hzM
    obtain ⟨ρ, hzρ⟩ := hzM
    exact if hρ : ρ = σ then Or.inl (hρ ▸ hzρ) else Or.inr (Set.mem_iUnion.mpr ⟨⟨ρ, hρ⟩, hzρ⟩)
  · rw [Set.disjoint_left]; intro z hzσ hzV; obtain ⟨⟨ρ, hρ⟩, hzρ⟩ := Set.mem_iUnion.mp hzV
    exact Set.disjoint_left.mp (disjoint_openSignChamber hρ.symm) hzσ hzρ

/-- In finite dimensions, `R ⊆ V` is a region of `A` iff `R` is a nonempty `openSignChamber A σ`. -/
theorem isRegion_iff_exists_openSignChamber (A : Finset (AffineHyperplane ℝ V)) (R : Set V) :
    IsRegion A R ↔ ∃ σ : ↥A → Bool, R.Nonempty ∧ R = openSignChamber A σ := by
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, ?_⟩
  · have hcomp := connectedComponentIn_eq_openSignChamber (mem_openSignChamber_signVecOfPoint hx)
    exact ⟨signVecOfPoint A x, ⟨x, hEq.symm ▸ mem_connectedComponentIn hx⟩, hEq.trans hcomp⟩
  · rintro ⟨σ, ⟨x, hx⟩, rfl⟩
    exact ⟨x, setAffineComplement_eq_iUnion_openSignChamber A ▸ Set.mem_iUnion.mpr ⟨σ, hx⟩,
      (connectedComponentIn_eq_openSignChamber hx).symm⟩

/-- Every region of `A` in a finite-dimensional real normed space is an open set. -/
theorem Region.isOpen {A : Finset (AffineHyperplane ℝ V)} (R : Region A) : IsOpen (R : Set V) :=
  let ⟨σ, _, hEq⟩ := (isRegion_iff_exists_openSignChamber A (R : Set V)).mp R.isRegion
  hEq ▸ isOpen_openSignChamber A σ

/-- Every region of `A` in a finite-dimensional real normed space is convex. -/
theorem Region.convex {A : Finset (AffineHyperplane ℝ V)} (R : Region A) : Convex ℝ (R : Set V) :=
  let ⟨σ, _, hEq⟩ := (isRegion_iff_exists_openSignChamber A (R : Set V)).mp R.isRegion
  hEq ▸ convex_openSignChamber A σ

/-- Bijection between `Region A` and nonempty open sign chambers of `A`. -/
noncomputable def regionEquivSignChamber (A : Finset (AffineHyperplane ℝ V)) :
    Region A ≃ {σ : ↥A → Bool // (openSignChamber A σ).Nonempty} where
  toFun R := ⟨signVecOfPoint A R.nonempty.some, ⟨R.nonempty.some, mem_openSignChamber_signVecOfPoint
    (R.subset_setAffineComplement R.nonempty.some_mem)⟩⟩
  invFun s := ⟨openSignChamber A s.val,
      (isRegion_iff_exists_openSignChamber A _).mpr ⟨s.val, s.property, rfl⟩⟩
  left_inv R := SetLike.coe_injective <| by
    have hxR : R.nonempty.some ∈ R := R.nonempty.some_mem
    change openSignChamber A (signVecOfPoint A R.nonempty.some) = (R : Set V)
    rw [← connectedComponentIn_eq_openSignChamber
      (mem_openSignChamber_signVecOfPoint (R.subset_setAffineComplement hxR)),
      ← coe_regionOfPoint (R.subset_setAffineComplement hxR), ← eq_regionOfPoint_of_mem hxR]
  right_inv s := Subtype.ext <| by
    let R : Region A :=
      ⟨openSignChamber A s.val,
          (isRegion_iff_exists_openSignChamber A _).mpr ⟨s.val, s.property, rfl⟩⟩
    have hx_s : R.nonempty.some ∈ openSignChamber A s.val := R.nonempty.some_mem
    by_contra hne; exact Set.disjoint_left.mp (disjoint_openSignChamber hne)
      (mem_openSignChamber_signVecOfPoint (R.subset_setAffineComplement hx_s)) hx_s

/-- Finite type instance on `Region A` in finite dimensions. -/
noncomputable instance instFintypeRegion (A : Finset (AffineHyperplane ℝ V)) :
    Fintype (Region A) := by classical exact Fintype.ofEquiv _ (regionEquivSignChamber A).symm

@[simp] theorem card_region_eq_regionCount (A : Finset (AffineHyperplane ℝ V)) :
    Fintype.card (Region A) = regionCount A := Nat.card_eq_fintype_card.symm

/-- Every finite real affine arrangement on a finite-dimensional real normed space has strictly
positive `regionCount`. -/
theorem regionCount_pos (A : Finset (AffineHyperplane ℝ V)) : 0 < regionCount A := by
  rw [← card_region_eq_regionCount]; exact Fintype.card_pos

/-- The metric subset level of any region `R : Region A` is bounded above by `finrank ℝ V`. -/
theorem regionLevel_le_finrank {A : Finset (AffineHyperplane ℝ V)} (R : Region A) :
    regionLevel R ≤ finrank ℝ V := by
  rw [regionLevel_eq_subsetLevel]; exact subsetLevel_le_finrank (R : Set V)

/-- There are no regions of level strictly greater than `finrank ℝ V`. -/
theorem regionLevelCount_eq_zero_of_gt (A : Finset (AffineHyperplane ℝ V)) {k : ℕ}
    (hk : finrank ℝ V < k) : regionLevelCount A k = 0 := by
  rw [regionLevelCount_def]
  have : IsEmpty {R : Region A // regionLevel R = k} :=
    ⟨fun ⟨R, hR⟩ ↦ by have := regionLevel_le_finrank R; omega⟩
  exact Nat.card_of_isEmpty

/-- Summing `regionLevelCount A k` over `k ∈ {0, ..., finrank ℝ V}` recovers `regionCount A`. -/
theorem sum_regionLevelCount (A : Finset (AffineHyperplane ℝ V)) :
    ∑ k ∈ Finset.range (finrank ℝ V + 1), regionLevelCount A k = regionCount A := by
  classical have hcard : ∀ k : ℕ,
      regionLevelCount A k = (Finset.univ.filter fun R : Region A ↦ regionLevel R = k).card :=
    fun k ↦ by rw [regionLevelCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcard]; rw [← card_region_eq_regionCount, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise fun R _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (regionLevel_le_finrank R))).symm
end FiniteDimSignChambers
end SignChambers

section AffineTransport
private lemma setAffineComplement_mapAffine {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ᵃ[ℝ] W) (A : Finset (AffineHyperplane ℝ V)) :
    setAffineComplement (mapAffine e A) = e '' setAffineComplement A := by
  ext y; rw [mem_setAffineComplement_iff, Set.mem_image]
  refine ⟨fun hy ↦ ⟨e.symm y, fun H hH hx ↦ hy (H.map e)
    ((mem_mapAffine_iff_exists e).mpr ⟨H, hH, rfl⟩)
    ((AffineHyperplane.mem_map_iff e).mpr hx), e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩ H' hH' hy; obtain ⟨H, hH, rfl⟩ := (mem_mapAffine_iff_exists e).mp hH'
  rw [AffineHyperplane.mem_map_iff, e.symm_apply_apply] at hy; exact hx H hH hy

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
private lemma image_connectedComponentIn_setAffineComplement (e : V ≃ᵃ[ℝ] W)
    {A : Finset (AffineHyperplane ℝ V)} {x : V} (hx : x ∈ setAffineComplement A) :
    e '' connectedComponentIn (setAffineComplement A) x =
      connectedComponentIn (setAffineComplement (mapAffine e A)) (e x) := by
  have hM := setAffineComplement_mapAffine e A; refine subset_antisymm ?_ ?_
  · rw [hM]
    exact e.continuous_of_finiteDimensional.continuousOn.image_connectedComponentIn_subset hx
  · have hex : e x ∈ setAffineComplement (mapAffine e A) := hM ▸ ⟨x, hx, rfl⟩
    have hsymm := e.symm.continuous_of_finiteDimensional.continuousOn
      |>.image_connectedComponentIn_subset hex
    have hM' : e.symm '' setAffineComplement (mapAffine e A) = setAffineComplement A := by
      rw [← setAffineComplement_mapAffine e.symm (mapAffine e A), mapAffine_symm_mapAffine]
    rw [hM', e.symm_apply_apply] at hsymm
    exact fun y hy ↦ ⟨e.symm y, hsymm ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

variable (e : V ≃ᵃ[ℝ] W) (A : Finset (AffineHyperplane ℝ V))
/-- Pushforward bijection `Region A ≃ Region (mapAffine e A)` along `e : V ≃ᵃ[ℝ] W`. -/
def regionEquivMapAffine : Region A ≃ Region (mapAffine e A) where
  toFun R := ⟨e '' (R : Set V), let ⟨x, hx, hEq⟩ := isRegion_iff.mp R.isRegion
    ⟨e x, (setAffineComplement_mapAffine e A) ▸ ⟨x, hx, rfl⟩,
      by rw [hEq, image_connectedComponentIn_setAffineComplement e hx]⟩⟩
  invFun R' := ⟨e.symm '' (R' : Set W), let ⟨y, hy, hEq⟩ := isRegion_iff.mp R'.isRegion
    ⟨e.symm y, (mapAffine_symm_mapAffine e A) ▸ (setAffineComplement_mapAffine e.symm _) ▸
      ⟨y, hy, rfl⟩, by rw [hEq, image_connectedComponentIn_setAffineComplement e.symm hy,
        mapAffine_symm_mapAffine]⟩⟩
  left_inv R := Region.ext fun x ↦ by
    change x ∈ e.symm '' (e '' (R : Set V)) ↔ x ∈ R
    exact ⟨fun ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ by rwa [← hyx, ← hzy, e.symm_apply_apply],
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv R' := Region.ext fun y ↦ by
    change y ∈ e '' (e.symm '' (R' : Set W)) ↔ y ∈ R'
    exact ⟨fun ⟨_, ⟨z, hz, hzx⟩, hxy⟩ ↦ by rwa [← hxy, ← hzx, e.apply_symm_apply],
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

@[simp, grind =] theorem coe_regionEquivMapAffine (R : Region A) :
    (regionEquivMapAffine e A R : Set W) = e '' (R : Set V) := by rfl

@[simp, grind =] theorem coe_regionEquivMapAffine_symm (R' : Region (mapAffine e A)) :
    ((regionEquivMapAffine e A).symm R' : Set V) = e.symm '' (R' : Set W) := by rfl

/-- `regionEquivMapAffine` preserves `regionLevel`. -/
theorem regionLevel_regionEquivMapAffine (R : Region A) :
    regionLevel (regionEquivMapAffine e A R) = regionLevel R := by
  rw [regionLevel_eq_subsetLevel, regionLevel_eq_subsetLevel, coe_regionEquivMapAffine,
    subsetLevel_image_affineEquiv]

@[simp] theorem regionCount_mapAffine : regionCount (mapAffine e A) = regionCount A :=
  Nat.card_congr (regionEquivMapAffine e A).symm

@[simp] theorem regionLevelCount_mapAffine (k : ℕ) :
    regionLevelCount (mapAffine e A) k = regionLevelCount A k := by
  rw [regionLevelCount_def, regionLevelCount_def]
  exact Nat.card_congr ((Equiv.subtypeEquiv (regionEquivMapAffine e A) fun _ ↦ by
    rw [regionLevel_regionEquivMapAffine]).symm)
end AffineTransport

/-! ### 3. Region splitting and Zaslavsky's theorem -/

section RestrictionInsert
variable {K V P W Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [AddCommGroup W] [Module K W] [AffineSpace W Q] [DecidableEq (AffineHyperplane K P)]
@[simp] theorem restrictAffine_insert_self (A : Finset (AffineHyperplane K P))
    (H₀ : AffineHyperplane K P) : restrictAffine (insert H₀ A) H₀ = restrictAffine A H₀ := by
  ext K'; simp only [mem_restrictAffine_iff, Finset.mem_insert]
  exact ⟨fun ⟨H, hH, hne, hinter, hEq⟩ ↦ ⟨H, hH.resolve_left hne, hne, hinter, hEq⟩,
    fun ⟨H, hH, hne, hinter, hEq⟩ ↦ ⟨H, Or.inr hH, hne, hinter, hEq⟩⟩

@[simp] theorem restrictAlong_insert_self (A : Finset (AffineHyperplane K P))
    (H₀ : AffineHyperplane K P) (e : ↥H₀ ≃ᵃ[K] Q) :
    restrictAlong (insert H₀ A) H₀ e = restrictAlong A H₀ e := by
  rw [restrictAlong_def, restrictAlong_def, restrictAffine_insert_self]
end RestrictionInsert

section SplittingAndZaslavsky
universe u
variable {V : Type u} {W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma isRegion_insert_of_disjoint [DecidableEq (AffineHyperplane ℝ V)]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} {R : Region A}
    (hdisj : Disjoint (R : Set V) (H₀ : Set V)) : IsRegion (insert H₀ A) (R : Set V) := by
  obtain ⟨x, hxR⟩ := R.nonempty
  have hsub : (R : Set V) ⊆ setAffineComplement (insert H₀ A) := fun y hy ↦
    setAffineComplement_insert H₀ A ▸
      ⟨R.subset_setAffineComplement hy, Set.disjoint_left.mp hdisj hy⟩
  refine ⟨x, hsub hxR, subset_antisymm (R.isConnected.isPreconnected.subset_connectedComponentIn
    hxR hsub) ((connectedComponentIn_mono x
      (setAffineComplement_insert H₀ A ▸ Set.sdiff_subset)).trans_eq ?_)⟩
  rw [← coe_regionOfPoint (R.subset_setAffineComplement hxR), ← eq_regionOfPoint_of_mem hxR]

private lemma mem_setAffineComplement_iff_mem_restrictAlong
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) (x : ↥H₀) :
    (x : V) ∈ setAffineComplement A ↔ e x ∈ setAffineComplement (restrictAlong A H₀ e) := by
  rw [mem_setAffineComplement_iff, mem_setAffineComplement_iff]
  refine ⟨fun hx K' hK' he ↦ ?_, fun he H hHA hxH ↦ ?_⟩
  · rw [mem_restrictAlong_iff, mem_restrictAffine_iff] at hK'
    obtain ⟨H, hHA, hne, hinter, hEq⟩ := hK'
    rw [← Equiv.apply_symm_apply (AffineHyperplane.map e) K', AffineHyperplane.map_symm,
      AffineHyperplane.mem_map_iff, e.symm_apply_apply, ← hEq, mem_restrictHyperplane_iff] at he
    exact hx H hHA he
  · have hne : H ≠ H₀ := fun h ↦ hH₀ (h ▸ hHA)
    have hinter : ((H₀ : Set V) ∩ (H : Set V)).Nonempty := ⟨x.val, x.property, hxH⟩
    let K₀ : AffineHyperplane ℝ ↥H₀ := restrictHyperplane hne hinter
    have hK₀ : K₀.map e ∈ restrictAlong A H₀ e := by
      rw [mem_restrictAlong_iff, ← AffineHyperplane.map_symm, Equiv.symm_apply_apply]
      exact mem_restrictAffine_iff.mpr ⟨H, hHA, hne, hinter, rfl⟩
    exact he (K₀.map e) hK₀ ((AffineHyperplane.mem_map_iff e).mpr
      (by rw [e.symm_apply_apply]; exact (mem_restrictHyperplane_iff hne hinter).mpr hxH))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
private lemma isRegion_slice_restrictAlong
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) (R : Region A) (hR : ((R : Set V) ∩ (H₀ : Set V)).Nonempty) :
    IsRegion (restrictAlong A H₀ e) (e '' ((Subtype.val : ↥H₀ → V) ⁻¹' (R : Set V))) := by
  classical
  let g : W →ᵃ[ℝ] V := H₀.subtype.comp e.symm.toAffineMap
  have hpre : e '' ((Subtype.val : ↥H₀ → V) ⁻¹' (R : Set V)) = g ⁻¹' (R : Set V) := by
    ext w; simp only [Set.mem_image, Set.mem_preimage, g, AffineMap.comp_apply,
      AffineEquiv.coe_toAffineMap, AffineHyperplane.subtype_apply]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ by subst hxw; simpa using hx,
      fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩
  rw [hpre]; obtain ⟨p, hpR, hpH₀⟩ := hR; let w₀ : W := e ⟨p, hpH₀⟩
  have hw₀_pre : w₀ ∈ g ⁻¹' (R : Set V) := by simp [g, w₀, hpR]
  have hsubM : ∀ S : Region A, g ⁻¹' (S : Set V) ⊆ setAffineComplement (restrictAlong A H₀ e) :=
    fun S w hw ↦ by
      simpa using (mem_setAffineComplement_iff_mem_restrictAlong hH₀ e (e.symm w)).mp
        (Region.subset_setAffineComplement S hw)
  have hcont : Continuous g := g.continuous_of_finiteDimensional
  let V_open : Set W := ⋃ T : {T : Region A // T ≠ R}, g ⁻¹' (T.val : Set V)
  refine ⟨w₀, hsubM R hw₀_pre, (connectedComponentIn_eq_of_isPreconnected_isOpen V_open hw₀_pre
    (hsubM R) (fun z hz ↦ ?_) (R.convex.affine_preimage g).isPreconnected
    (R.isOpen.preimage hcont) (isOpen_iUnion fun T ↦ T.val.isOpen.preimage hcont) ?_).symm⟩
  · have hzM := connectedComponentIn_subset _ w₀ hz
    have hgzM : (e.symm z : V) ∈ setAffineComplement A :=
      (mem_setAffineComplement_iff_mem_restrictAlong hH₀ e (e.symm z)).mpr (by simpa using hzM)
    let T : Region A := regionOfPoint hgzM
    exact if hTR : T = R then
      Or.inl (by change (e.symm z : V) ∈ R; rw [← hTR]; exact mem_regionOfPoint_self hgzM)
    else Or.inr (Set.mem_iUnion.mpr ⟨⟨T, hTR⟩, mem_regionOfPoint_self hgzM⟩)
  · rw [Set.disjoint_left]; intro z hzR hzV; obtain ⟨⟨T, hTR⟩, hzT⟩ := Set.mem_iUnion.mp hzV
    exact Set.disjoint_left.mp (Region.disjoint_of_ne hTR.symm) hzR hzT

/-- Bijection from regions `R : Region A` meeting `H₀ ∉ A` onto `Region (restrictAlong A H₀ e)`
sending `R` to `e '' (Subtype.val ⁻¹' R)`. -/
noncomputable def splitRegionEquivRestrict
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) :
    {R : Region A // ((R : Set V) ∩ (H₀ : Set V)).Nonempty} ≃ Region (restrictAlong A H₀ e) where
  toFun s := ⟨e '' ((Subtype.val : ↥H₀ → V) ⁻¹' (s.val : Set V)),
    isRegion_slice_restrictAlong hH₀ e s.val s.property⟩
  invFun Q :=
    have hgwM : (e.symm Q.nonempty.some : V) ∈ setAffineComplement A :=
      (mem_setAffineComplement_iff_mem_restrictAlong hH₀ e (e.symm Q.nonempty.some)).mpr
        (by simpa using Q.subset_setAffineComplement Q.nonempty.some_mem)
    ⟨regionOfPoint hgwM, ⟨(e.symm Q.nonempty.some : V), mem_regionOfPoint_self hgwM,
      (e.symm Q.nonempty.some).property⟩⟩
  left_inv s := Subtype.ext <| by
    let S_img : Region (restrictAlong A H₀ e) :=
      ⟨e '' ((Subtype.val : ↥H₀ →
          V) ⁻¹' (s.val : Set V)), isRegion_slice_restrictAlong hH₀ e s.val s.property⟩
    obtain ⟨x, hxR, hxw⟩ := S_img.nonempty.some_mem
    exact (eq_regionOfPoint_of_mem (by rw [← hxw, e.symm_apply_apply]; exact hxR)).symm
  right_inv Q := by
    let w := Q.nonempty.some; have hwQ : w ∈ Q := Q.nonempty.some_mem
    have hgwM : (e.symm w : V) ∈ setAffineComplement A :=
      (mem_setAffineComplement_iff_mem_restrictAlong hH₀ e (e.symm w)).mpr
        (by simpa using Q.subset_setAffineComplement hwQ)
    let Q' : Region (restrictAlong A H₀ e) :=
      ⟨e '' ((Subtype.val : ↥H₀ → V) ⁻¹' (regionOfPoint hgwM : Set V)),
        isRegion_slice_restrictAlong hH₀ e (regionOfPoint hgwM)
          ⟨(e.symm w : V), mem_regionOfPoint_self hgwM, (e.symm w).property⟩⟩
    exact (eq_regionOfPoint_of_mem (R := Q')
      ⟨e.symm w, mem_regionOfPoint_self hgwM, e.apply_symm_apply w⟩).trans
      (eq_regionOfPoint_of_mem hwQ).symm

@[simp] theorem coe_splitRegionEquivRestrict
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) (s : {R : Region A // ((R : Set V) ∩ (H₀ : Set V)).Nonempty}) :
    (splitRegionEquivRestrict hH₀ e s : Set W) =
      e '' ((Subtype.val : ↥H₀ → V) ⁻¹' (s.val : Set V)) := by rfl

private lemma split_gt_nonempty {A : Finset (AffineHyperplane ℝ V)}
    {R : Region A} {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ} (hinter : ∃ x₀ ∈ (R : Set V), f x₀ = c) :
    ((R : Set V) ∩ {x : V | c < f x}).Nonempty := by
  obtain ⟨x₀, hx₀R, hfx₀⟩ := hinter; obtain ⟨w, hw⟩ := exists_apply_ne_zero hf
  let v : V := (f w)⁻¹ • w; have hfv : f v = 1 := by simp [v, inv_mul_cancel₀ hw]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp R.isOpen x₀ hx₀R
  let δ : ℝ := ε / (2 * (‖v‖ + 1)); have hδ : 0 < δ := by positivity
  have hmul : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
  exact ⟨x₀ + δ • v, hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith [norm_nonneg v]), by simp [map_add, map_smul, hfx₀, hfv, hδ]⟩

private lemma isRegion_insert_gt [DecidableEq (AffineHyperplane ℝ V)]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} {R : Region A}
    {f : V →ₗ[ℝ] ℝ} {c : ℝ} (hH₀_iff : ∀ x : V, x ∈ H₀ ↔ f x = c)
    (hpos : ((R : Set V) ∩ {x : V | c < f x}).Nonempty) :
    IsRegion (insert H₀ A) ((R : Set V) ∩ {x : V | c < f x}) := by
  obtain ⟨x, hxU⟩ := hpos
  have hsub : (R : Set V) ∩ {x : V | c < f x} ⊆ setAffineComplement (insert H₀ A) :=
    fun y ⟨hyR, hyf⟩ ↦ setAffineComplement_insert H₀ A ▸
      ⟨R.subset_setAffineComplement hyR, fun hyH ↦ (ne_of_gt hyf) ((hH₀_iff y).mp hyH)⟩
  refine ⟨x, hsub hxU, (connectedComponentIn_eq_of_isPreconnected_isOpen
    ((R : Set V) ∩ {x : V | f x < c}) hxU hsub (fun z hz ↦ ?_)
    (R.convex.inter (convex_gt_halfspace f c)).isPreconnected
    (R.isOpen.inter (isOpen_lt continuous_const f.continuous_of_finiteDimensional))
    (R.isOpen.inter (isOpen_lt f.continuous_of_finiteDimensional continuous_const))
    (Set.disjoint_left.mpr fun z h₁ h₂ ↦
      lt_asymm (show c < f z from h₁.2) (show f z < c from h₂.2))).symm⟩
  have hzM' : z ∈ setAffineComplement A \ (H₀ : Set V) :=
    setAffineComplement_insert H₀ A ▸ connectedComponentIn_subset _ x hz
  have hzR : z ∈ R := by
    have hzC := connectedComponentIn_mono x
      (setAffineComplement_insert H₀ A ▸ Set.sdiff_subset) hz
    rwa [← coe_regionOfPoint (R.subset_setAffineComplement hxU.1),
      ← eq_regionOfPoint_of_mem hxU.1] at hzC
  exact ((lt_or_gt_of_ne ((hH₀_iff z).not.mp hzM'.2)).imp (⟨hzR, ·⟩) (⟨hzR, ·⟩)).symm

section InsertFun
variable [DecidableEq (AffineHyperplane ℝ V)] (A : Finset (AffineHyperplane ℝ V))
  (H₀ : AffineHyperplane ℝ V) (f : Region A → (V →ₗ[ℝ] ℝ)) (c : Region A → ℝ)
  (hf_ne : ∀ R, f R ≠ 0) (hH₀_iff : ∀ (R : Region A) (x : V), x ∈ H₀ ↔ f R x = c R)
private noncomputable def regionInsertFun :
    Region A ⊕ {R : Region A // ((R : Set V) ∩ (H₀ : Set V)).Nonempty} →
      Region (insert H₀ A) := by
  classical exact fun s ↦ match s with
    | Sum.inl R =>
      if hR : ((R : Set V) ∩ (H₀ : Set V)).Nonempty then
        ⟨(R : Set V) ∩ {x : V | c R < f R x}, isRegion_insert_gt (hH₀_iff R)
          (split_gt_nonempty (hf_ne R)
            (let ⟨x₀, hx₀R, hx₀H⟩ := hR; ⟨x₀, hx₀R, (hH₀_iff R x₀).mp hx₀H⟩))⟩
      else ⟨(R : Set V), isRegion_insert_of_disjoint
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hR))⟩
    | Sum.inr ⟨R, hR⟩ =>
      have hneg_iff : ∀ x : V, x ∈ H₀ ↔ (-f R) x = -c R := fun x ↦
        (hH₀_iff R x).trans ⟨neg_inj.mpr, fun h ↦ neg_inj.mp (by simpa using h)⟩
      ⟨(R : Set V) ∩ {x : V | -c R < (-f R) x}, isRegion_insert_gt hneg_iff
        (split_gt_nonempty (neg_ne_zero.mpr (hf_ne R))
          (let ⟨x₀, hx₀R, hx₀H⟩ := hR; ⟨x₀, hx₀R, (hneg_iff x₀).mp hx₀H⟩))⟩

private lemma coe_regionInsertFun_inl (R : Region A)
    [Decidable ((R : Set V) ∩ (H₀ : Set V)).Nonempty] :
    (regionInsertFun A H₀ f c hf_ne hH₀_iff (Sum.inl R) : Set V) =
      if ((R : Set V) ∩ (H₀ : Set V)).Nonempty then (R : Set V) ∩ {x : V | c R < f R x}
      else (R : Set V) := by
  by_cases hR : ((R : Set V) ∩ (H₀ : Set V)).Nonempty <;>
    { simp only [regionInsertFun, hR, ↓reduceDIte, ↓reduceIte]; rfl }

private lemma coe_regionInsertFun_inr
    (s : {R : Region A // ((R : Set V) ∩ (H₀ : Set V)).Nonempty}) :
    (regionInsertFun A H₀ f c hf_ne hH₀_iff (Sum.inr s) : Set V) =
      (s.val : Set V) ∩ {x : V | f s.val x < c s.val} := by
  rcases s with ⟨R, hR⟩
  change (R : Set V) ∩ {x : V | -c R < (-f R) x} = (R : Set V) ∩ {x : V | f R x < c R}
  ext x; simp

private lemma regionInsertFun_bijective :
    Function.Bijective (regionInsertFun A H₀ f c hf_ne hH₀_iff) := by
  classical
  let φ := regionInsertFun A H₀ f c hf_ne hH₀_iff
  let base : Region A ⊕ {R : Region A // ((R : Set V) ∩ (H₀ : Set V)).Nonempty} → Region A :=
    Sum.elim id Subtype.val
  have hsubA : ∀ s, (φ s : Set V) ⊆ (base s : Set V) := by
    rintro (R | ⟨R, hR⟩) <;> dsimp [φ, base]
    · rw [coe_regionInsertFun_inl]; split_ifs; exacts [Set.inter_subset_left, subset_rfl]
    · rw [coe_regionInsertFun_inr]; exact Set.inter_subset_left
  refine ⟨fun s₁ s₂ hEq ↦ ?_, fun S ↦ ?_⟩
  · obtain ⟨y, hy₁⟩ := (φ s₁).nonempty
    have hy₂ : y ∈ (φ s₂ : Set V) := by dsimp [φ] at hy₁ ⊢; rwa [← hEq]
    have hR_eq : base s₁ = base s₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (Region.disjoint_of_ne hne) (hsubA s₁ hy₁) (hsubA s₂ hy₂)
    have hcontra : ∀ (R : Region A) (hR : ((R : Set V) ∩ (H₀ : Set V)).Nonempty),
        y ∈ (φ (Sum.inl R) : Set V) → y ∈ (φ (Sum.inr ⟨R, hR⟩) : Set V) → False :=
      fun R hR h1 h2 ↦ lt_asymm
        (show c R < f R y from (by simpa [φ, coe_regionInsertFun_inl, hR] using h1 : _ ∧ _).2)
        (show f R y < c R from (by simpa [φ, coe_regionInsertFun_inr] using h2 : _ ∧ _).2)
    rcases s₁ with R₁ | ⟨R₁, hR₁⟩ <;> rcases s₂ with R₂ | ⟨R₂, hR₂⟩
    · exact congrArg Sum.inl hR_eq
    · dsimp [base] at hR_eq; subst hR_eq; exact (hcontra R₁ hR₂ hy₁ hy₂).elim
    · dsimp [base] at hR_eq; subst hR_eq; exact (hcontra R₁ hR₁ hy₂ hy₁).elim
    · exact congrArg Sum.inr (Subtype.ext hR_eq)
  · obtain ⟨y, hyS⟩ := S.nonempty
    have hy_diff : y ∈ setAffineComplement A \ (H₀ : Set V) :=
      setAffineComplement_insert H₀ A ▸ S.subset_setAffineComplement hyS
    let R : Region A := regionOfPoint hy_diff.1
    have hyR : y ∈ R := mem_regionOfPoint_self hy_diff.1
    by_cases hR : ((R : Set V) ∩ (H₀ : Set V)).Nonempty
    · rcases lt_or_gt_of_ne ((hH₀_iff R y).not.mp hy_diff.2) with hlt | hgt
      · refine ⟨Sum.inr ⟨R, hR⟩, (eq_regionOfPoint_of_mem ?_).trans
          (eq_regionOfPoint_of_mem hyS).symm⟩
        rw [← SetLike.mem_coe, coe_regionInsertFun_inr]; exact ⟨hyR, hlt⟩
      · refine ⟨Sum.inl R, (eq_regionOfPoint_of_mem ?_).trans (eq_regionOfPoint_of_mem hyS).symm⟩
        rw [← SetLike.mem_coe, coe_regionInsertFun_inl]
        simp only [hR, ↓reduceIte]; exact ⟨hyR, hgt⟩
    · refine ⟨Sum.inl R, (eq_regionOfPoint_of_mem ?_).trans (eq_regionOfPoint_of_mem hyS).symm⟩
      rw [← SetLike.mem_coe, coe_regionInsertFun_inl]; simp only [hR, ↓reduceIte]; exact hyR
end InsertFun

/-- Adjoining `H₀ ∉ A` increases `regionCount` by `regionCount (restrictAlong (insert H₀ A) H₀ e)`
along any affine isomorphism `e : ↥H₀ ≃ᵃ[ℝ] W`. -/
theorem regionCount_insert_of_notMem [DecidableEq (AffineHyperplane ℝ V)]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) :
    regionCount (insert H₀ A) =
      regionCount A + regionCount (restrictAlong (insert H₀ A) H₀ e) := by
  rw [restrictAlong_insert_self]
  let eqv := (Equiv.sumCongr (Equiv.refl (Region A)) (splitRegionEquivRestrict hH₀ e)).symm.trans
    (Equiv.ofBijective _ (regionInsertFun_bijective A H₀
      (fun _ ↦ H₀.toDualPair.1) (fun _ ↦ H₀.toDualPair.2)
      (fun _ ↦ H₀.toDualPair_fst_ne_zero) (fun _ x ↦ mem_iff_toDualPair_eq H₀ x)))
  rw [regionCount_def, regionCount_def, regionCount_def, ← Nat.card_congr eqv, Nat.card_sum]

/-- Deletion–restriction recurrence for `regionCount` along `H₀ ∈ A` and `e : ↥H₀ ≃ᵃ[ℝ] W`. -/
theorem regionCount_eq_add_restrictAlong [DecidableEq (AffineHyperplane ℝ V)]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) :
    regionCount A = regionCount (A.erase H₀) + regionCount (restrictAlong A H₀ e) := by
  have h := regionCount_insert_of_notMem (Finset.notMem_erase H₀ A) e
  rwa [Finset.insert_erase hH₀] at h

private lemma card_restrictAlong_lt {U Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Q] [Module ℝ Q] {A : Finset (AffineHyperplane ℝ U)}
    {H₀ : AffineHyperplane ℝ U} (hH₀ : H₀ ∈ A) (e : ↥H₀ ≃ᵃ[ℝ] Q) :
    (restrictAlong A H₀ e).card < A.card := by
  classical
  rw [restrictAlong_def, card_mapAffine]
  let S := A.filter fun H ↦ H ≠ H₀ ∧ ((H₀ : Set U) ∩ (H : Set U)).Nonempty
  let φ : ↥S → AffineHyperplane ℝ ↥H₀ := fun x ↦
    restrictHyperplane (Finset.mem_filter.mp x.property).2.1 (Finset.mem_filter.mp x.property).2.2
  have hsub : restrictAffine A H₀ ⊆ S.attach.image φ := fun K' hK' ↦ by
    obtain ⟨H, hHA, hne, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK'
    exact Finset.mem_image.mpr ⟨⟨H, Finset.mem_filter.mpr ⟨hHA, hne, hinter⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  have hlt : S.card < A.card := Finset.card_lt_card
    ⟨Finset.filter_subset _ A, fun h ↦ (Finset.mem_filter.mp (h hH₀)).2.1 rfl⟩
  exact (Finset.card_le_card hsub).trans_lt
    (Finset.card_image_le.trans_lt (by rwa [Finset.card_attach]))

/-- **Zaslavsky's Theorem**: the number of regions `regionCount A` of any finite real affine
hyperplane arrangement `A` on a finite-dimensional real normed space `V` equals
`(-1) ^ (finrank ℝ V) * (charPolySet A).eval (-1)`. -/
theorem regionCount_cast_eq_neg_one_pow_mul_eval_neg_one (A : Finset (AffineHyperplane ℝ V)) :
    (regionCount A : ℤ) = (-1) ^ (finrank ℝ V) * (charPolySet A).eval (-1) := by
  suffices ∀ (n : ℕ) {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [FiniteDimensional ℝ U] (B : Finset (AffineHyperplane ℝ U)),
      B.card = n → (regionCount B : ℤ) = (-1) ^ (finrank ℝ U) * (charPolySet B).eval (-1) from
    this A.card A rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U _ _ _ B hn; classical
    rcases B.eq_empty_or_nonempty with rfl | ⟨H₀, hH₀⟩
    · rw [regionCount_empty, charPolySet_empty, Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow]
      norm_num
    · obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
      let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ (⟨p₀, hp₀⟩ : ↥H₀)).symm
      have ih_del := ih _ (hn ▸ Finset.card_erase_lt_of_mem hH₀) (B.erase H₀) rfl
      have ih_res := ih _ (hn ▸ card_restrictAlong_lt hH₀ e) (restrictAlong B H₀ e) rfl
      rw [regionCount_eq_add_restrictAlong hH₀ e, Nat.cast_add, ih_del, ih_res,
        charPolySet_eq_sub_restrictAlong hH₀ e, Polynomial.eval_sub,
        H₀.finrank_direction_add_one.symm, pow_succ]; ring
end SplittingAndZaslavsky

/-! ### 4. Central arrangement levels and parallel-addition level recurrence -/

section CentralAndParallelLevels
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- If `A` is central (`(0 : V) ∈ H` for every `H ∈ A`), then every region `R : Region A` has full
metric subset level `finrank ℝ V`. -/
theorem regionLevel_eq_finrank_of_zero_mem {A : Finset (AffineHyperplane ℝ V)}
    (h0 : ∀ H ∈ A, (0 : V) ∈ H) (R : Region A) : regionLevel R = finrank ℝ V := by
  rw [regionLevel_eq_subsetLevel]
  obtain ⟨σ, _, hEq⟩ := (isRegion_iff_exists_openSignChamber A (R : Set V)).mp R.isRegion
  refine subsetLevel_eq_finrank_of_isOpen_addCone R.nonempty R.isOpen fun x hx y hy t ht ↦ ?_
  rw [hEq, mem_openSignChamber_iff] at hx hy ⊢; intro H
  have hc0 : H.val.toDualPair.2 = 0 := by
    have h0H := (mem_iff_toDualPair_eq H.val 0).mp
        (h0 H.val H.property); rwa [map_zero, eq_comm] at h0H
  have hxH := hx H; have hyH := hy H; rw [hc0] at hxH hyH ⊢
  cases h : σ H
  · rw [h] at hxH hyH; simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_smul,
      smul_eq_mul] at hxH hyH ⊢; linarith [mul_nonpos_of_nonneg_of_nonpos ht hyH.le]
  · rw [h] at hxH hyH; simp only [↓reduceIte, map_add, map_smul, smul_eq_mul] at hxH hyH ⊢
    linarith [mul_nonneg ht hyH.le]

/-- For a central arrangement `A` (`(0 : V) ∈ H` for all `H ∈ A`), `regionLevelCount A k` equals
`regionCount A` at `k = finrank ℝ V` and `0` for all `k ≠ finrank ℝ V`. -/
theorem regionLevelCount_of_zero_mem {A : Finset (AffineHyperplane ℝ V)}
    (h0 : ∀ H ∈ A, (0 : V) ∈ H) (k : ℕ) :
    regionLevelCount A k = if k = finrank ℝ V then regionCount A else 0 := by
  split_ifs with hk
  · subst hk; rw [regionLevelCount_def, regionCount_def]
    exact Nat.card_congr
      { toFun := Subtype.val, invFun := fun R ↦ ⟨R, regionLevel_eq_finrank_of_zero_mem h0 R⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  · rw [regionLevelCount_def]
    have : IsEmpty {R : Region A // regionLevel R = k} :=
      ⟨fun ⟨R, hR⟩ ↦ hk (hR.symm.trans (regionLevel_eq_finrank_of_zero_mem h0 R))⟩
    exact Nat.card_of_isEmpty

/-- Level counts of the empty arrangement on `V`: `1` at `k = finrank ℝ V` and `0` otherwise. -/
theorem regionLevelCount_empty (k : ℕ) :
    regionLevelCount (∅ : Finset (AffineHyperplane ℝ V)) k =
      if k = finrank ℝ V then 1 else 0 := by
  rw [regionLevelCount_of_zero_mem (by simp) k, regionCount_empty]

private lemma subsetLevel_outer_eq_regionLevel
    {A : Finset (AffineHyperplane ℝ V)} {R : Region A} {σ : ↥A → Bool}
    (hRσ : (R : Set V) = openSignChamber A σ) (i₁ : ↥A) {c : ℝ}
    (hne_out : ((R : Set V) ∩ {x : V |
      c < (if σ i₁ then i₁.val.toDualPair.1 else -i₁.val.toDualPair.1) x}).Nonempty) :
    subsetLevel ((R : Set V) ∩ {x : V |
      c < (if σ i₁ then i₁.val.toDualPair.1 else -i₁.val.toDualPair.1) x}) = regionLevel R := by
  let gA : ↥A → (V →ₗ[ℝ] ℝ) := fun j ↦ if σ j then j.val.toDualPair.1 else -j.val.toDualPair.1
  let dA : ↥A → ℝ := fun j ↦ if σ j then j.val.toDualPair.2 else -j.val.toDualPair.2
  have hEq_out : (R : Set V) ∩ {x : V | c < gA i₁ x} = openPolyhedron
      (fun o : Option ↥A ↦ o.casesOn (gA i₁) gA) (fun o ↦ o.casesOn c dA) := by
    ext x; rw [Set.mem_inter_iff, hRσ, openSignChamber_def, mem_openPolyhedron_iff,
      mem_openPolyhedron_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxR, hxc⟩ o ↦ o.casesOn hxc hxR, fun h ↦ ⟨fun j ↦ h (some j), h none⟩⟩
  have hrec : polyhedronRecCone (fun o : Option ↥A ↦ o.casesOn (gA i₁) gA) =
      polyhedronRecCone gA := by
    ext v; simp only [mem_polyhedronRecCone_iff]
    exact ⟨fun h j ↦ h (some j), fun h o ↦ o.casesOn (h i₁) h⟩
  have hneA : (openPolyhedron gA dA).Nonempty := by
    change (openSignChamber A σ).Nonempty; rw [← hRσ]; exact R.nonempty
  change subsetLevel ((R : Set V) ∩ {x : V | c < gA i₁ x}) = regionLevel R
  rw [hEq_out, subsetLevel_openPolyhedron _ _ (hEq_out ▸ hne_out), hrec,
    regionLevel_eq_subsetLevel, hRσ, openSignChamber_def, subsetLevel_openPolyhedron gA dA hneA]

private lemma subsetLevel_mid_eq_regionLevel_split
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (e : ↥H₀ ≃ᵃ[ℝ] W) {R : Region A} {σ : ↥A → Bool} (hRσ : (R : Set V) = openSignChamber A σ)
    (i₁ : ↥A) {c : ℝ}
    (hker : LinearMap.ker (if σ i₁ then i₁.val.toDualPair.1 else -i₁.val.toDualPair.1) =
        H₀.direction)
    (hR : ((R : Set V) ∩ (H₀ : Set V)).Nonempty)
    (hne_mid : ((R : Set V) ∩ {x : V |
      (if σ i₁ then i₁.val.toDualPair.1 else -i₁.val.toDualPair.1) x < c}).Nonempty) :
    subsetLevel ((R : Set V) ∩ {x : V |
      (if σ i₁ then i₁.val.toDualPair.1 else -i₁.val.toDualPair.1) x < c}) =
      regionLevel (splitRegionEquivRestrict hH₀ e ⟨R, hR⟩) := by
  let gA : ↥A → (V →ₗ[ℝ] ℝ) := fun j ↦ if σ j then j.val.toDualPair.1 else -j.val.toDualPair.1
  let dA : ↥A → ℝ := fun j ↦ if σ j then j.val.toDualPair.2 else -j.val.toDualPair.2
  let gMid : Option ↥A → (V →ₗ[ℝ] ℝ) := fun o ↦ o.casesOn (-gA i₁) gA
  let g : W →ᵃ[ℝ] V := H₀.subtype.comp e.symm.toAffineMap
  have hg_apply : ∀ w : W, g w = g.linear w + g 0 := fun w ↦
    eq_add_of_sub_eq (by simpa [vsub_eq_sub] using (g.linear_apply_vsub w (0 : W)).symm)
  let gW : ↥A → (W →ₗ[ℝ] ℝ) := fun j ↦ (gA j).comp g.linear
  let dW : ↥A → ℝ := fun j ↦ dA j - gA j (g 0)
  have hEq_mid : (R : Set V) ∩ {x : V | gA i₁ x < c} =
      openPolyhedron gMid (fun o ↦ o.casesOn (-c) dA) := by
    ext x; rw [Set.mem_inter_iff, hRσ, openSignChamber_def, mem_openPolyhedron_iff,
      mem_openPolyhedron_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxR, hxc⟩ o ↦ o.casesOn (neg_lt_neg hxc) hxR,
      fun h ↦ ⟨fun j ↦ h (some j), neg_lt_neg_iff.mp (h none)⟩⟩
  have hEq_W : (splitRegionEquivRestrict hH₀ e ⟨R, hR⟩ : Set W) = openPolyhedron gW dW := by
    ext w; rw [coe_splitRegionEquivRestrict, Set.mem_image, mem_openPolyhedron_iff]
    refine ⟨fun ⟨x, hxR, hxw⟩ j ↦ ?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · subst hxw; have hxj : dA j < gA j x.val := mem_openPolyhedron_iff.mp
        (by rw [← openSignChamber_def, ← hRσ]; exact hxR) j
      have hgx' := congrArg (gA j) ((hg_apply (e x)).symm.trans (by simp [g] : g (e x) = x.val))
      rw [map_add] at hgx'; change dA j - gA j (g 0) < gA j (g.linear (e x)); linarith
    · change (e.symm w : V) ∈ (R : Set V); rw [hRσ, openSignChamber_def, mem_openPolyhedron_iff]
      intro j; have hwj : dA j - gA j (g 0) < gA j (g.linear w) := hw j
      change dA j < gA j (g w); rw [hg_apply, map_add]; linarith
  have hcone_img : g.linear '' polyhedronRecCone gW = polyhedronRecCone gMid := by
    ext v; rw [Set.mem_image, mem_polyhedronRecCone_iff]; refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩ o; cases o with
      | none =>
        have hvw : gA i₁ (g.linear w) = 0 :=
          LinearMap.mem_ker.mp (hker.symm ▸ Submodule.coe_mem (e.symm.linear w))
        change 0 ≤ -gA i₁ (g.linear w); rw [hvw, neg_zero]
      | some j => exact mem_polyhedronRecCone_iff.mp hw j
    · have hv0 : gA i₁ v = 0 := by linarith [hv (some i₁), show 0 ≤ -gA i₁ v from hv none]
      let w : W := e.linear ⟨v, hker ▸ LinearMap.mem_ker.mpr hv0⟩
      have hgw : g.linear w = v := by
        change H₀.direction.subtype (e.symm.linear (e.linear ⟨v, _⟩)) = v; simp
      exact ⟨w, mem_polyhedronRecCone_iff.mpr fun j ↦ by
        dsimp [gW]; rw [hgw]; exact hv (some j), hgw⟩
  have hspan_dim : finrank ℝ (Submodule.span ℝ (polyhedronRecCone gMid)) =
      finrank ℝ (Submodule.span ℝ (polyhedronRecCone gW)) := by
    rw [← hcone_img, ← LinearMap.map_span]
    exact (Submodule.equivMapOfInjective g.linear
      (g.linear_injective_iff.mpr fun _ _ h ↦ e.symm.injective (Subtype.ext h)) _).symm.finrank_eq
  change subsetLevel ((R : Set V) ∩ {x : V | gA i₁ x < c}) = _
  rw [hEq_mid, subsetLevel_openPolyhedron _ _ (hEq_mid ▸ hne_mid), hspan_dim,
    regionLevel_eq_subsetLevel, hEq_W,
    subsetLevel_openPolyhedron gW dW (hEq_W ▸ (splitRegionEquivRestrict hH₀ e ⟨R, hR⟩).nonempty)]

/-- **Parallel-Addition Level Recurrence**: Let `H₀ ∉ A` be parallel to some hyperplane `H₁ ∈ A`
and let `e : ↥H₀ ≃ᵃ[ℝ] W` be any affine isomorphism onto a finite-dimensional real normed space
`W`. Then for every `k : ℕ`, `regionLevelCount (insert H₀ A) k = regionLevelCount A k +
regionLevelCount (restrictAlong (insert H₀ A) H₀ e) k`. -/
theorem regionLevelCount_insert_of_parallel [DecidableEq (AffineHyperplane ℝ V)]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (hpar : ∃ H₁ ∈ A, H₀.Parallel H₁) (e : ↥H₀ ≃ᵃ[ℝ] W) (k : ℕ) :
    regionLevelCount (insert H₀ A) k =
      regionLevelCount A k + regionLevelCount (restrictAlong (insert H₀ A) H₀ e) k := by
  classical
  rw [restrictAlong_insert_self]
  obtain ⟨H₁, hH₁A, hpar₁⟩ := hpar
  obtain ⟨u, hu⟩ := (parallel_iff_exists_unit_smul H₁ H₀).mp hpar₁.symm
  let i₁ : ↥A := ⟨H₁, hH₁A⟩
  let σR : Region A → (↥A → Bool) := fun R ↦ signVecOfPoint A R.nonempty.some
  have hR_eq_chamber : ∀ R : Region A, (R : Set V) = openSignChamber A (σR R) := fun R ↦
    (congrArg SetLike.coe (eq_regionOfPoint_of_mem R.nonempty.some_mem)).trans
      (connectedComponentIn_eq_openSignChamber (mem_openSignChamber_signVecOfPoint
        (R.subset_setAffineComplement R.nonempty.some_mem)))
  let a : Region A → ℝ := fun R ↦ if σR R i₁ then (u : ℝ) else -(u : ℝ)
  have ha_ne : ∀ R : Region A, a R ≠ 0 := fun R ↦ by dsimp [a]; split_ifs <;> simp [u.ne_zero]
  let f : Region A → (V →ₗ[ℝ] ℝ) := fun R ↦
    if σR R i₁ then i₁.val.toDualPair.1 else -i₁.val.toDualPair.1
  let c : Region A → ℝ := fun R ↦ a R * H₀.toDualPair.2
  have hf_eq_smul : ∀ R : Region A, f R = a R • H₀.toDualPair.1 := fun R ↦ by
    dsimp [f, a, i₁]; rw [hu]; split_ifs <;> simp [neg_smul]
  have hf_ne : ∀ R : Region A, f R ≠ 0 := fun R ↦
    hf_eq_smul R ▸ smul_ne_zero (ha_ne R) H₀.toDualPair_fst_ne_zero
  have hH₀_iff : ∀ (R : Region A) (x : V), x ∈ H₀ ↔ f R x = c R := fun R x ↦ by
    rw [mem_iff_toDualPair_eq H₀ x, hf_eq_smul R, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ by dsimp [c]; rw [h], fun h ↦ mul_left_cancel₀ (ha_ne R) h⟩
  have hker_R : ∀ R : Region A, LinearMap.ker (f R) = H₀.direction := fun R ↦ by
    rw [hf_eq_smul R, direction_eq_ker_toDualPair H₀]; ext v; simp [LinearMap.mem_ker, ha_ne R]
  let eqv := (Equiv.sumCongr (Equiv.refl (Region A)) (splitRegionEquivRestrict hH₀ e)).symm.trans
    (Equiv.ofBijective _ (regionInsertFun_bijective A H₀ f c hf_ne hH₀_iff))
  have hlvl : ∀ s : Region A ⊕ Region (restrictAlong A H₀ e),
      regionLevel (eqv s) = Sum.elim regionLevel regionLevel s := by
    rintro (R | Q)
    · change regionLevel (regionInsertFun A H₀ f c hf_ne hH₀_iff (Sum.inl R)) = regionLevel R
      rw [regionLevel_eq_subsetLevel, coe_regionInsertFun_inl]; split_ifs with hR
      · exact subsetLevel_outer_eq_regionLevel (hR_eq_chamber R) i₁ (split_gt_nonempty (hf_ne R)
          (let ⟨x₀, hx₀R, hx₀H⟩ := hR; ⟨x₀, hx₀R, (hH₀_iff R x₀).mp hx₀H⟩))
      · rw [regionLevel_eq_subsetLevel]
    · let s := (splitRegionEquivRestrict hH₀ e).symm Q
      have hsQ : splitRegionEquivRestrict hH₀ e s = Q :=
        (splitRegionEquivRestrict hH₀ e).apply_symm_apply Q
      change regionLevel (regionInsertFun A H₀ f c hf_ne hH₀_iff (Sum.inr s)) = regionLevel Q
      rcases s with ⟨R, hR⟩
      have hmid_ne : ((R : Set V) ∩ {x : V | f R x < c R}).Nonempty := by
        simpa using split_gt_nonempty (neg_ne_zero.mpr (hf_ne R))
          (let ⟨x₀, hx₀R, hx₀H⟩ := hR; ⟨x₀, hx₀R, neg_inj.mpr ((hH₀_iff R x₀).mp hx₀H)⟩)
      rw [regionLevel_eq_subsetLevel, coe_regionInsertFun_inr,
        subsetLevel_mid_eq_regionLevel_split hH₀ e (hR_eq_chamber R) i₁ (hker_R R) hR hmid_ne, hsQ]
  let sumSub : ({R : Region A // regionLevel R = k} ⊕
      {Q : Region (restrictAlong A H₀ e) // regionLevel Q = k}) ≃
      {s : Region A ⊕ Region (restrictAlong A H₀ e) //
        Sum.elim regionLevel regionLevel s = k} :=
    { toFun := fun x ↦ x.elim (fun r ↦ ⟨Sum.inl r.val, r.property⟩)
        (fun q ↦ ⟨Sum.inr q.val, q.property⟩)
      invFun := fun s ↦ match s with
        | ⟨Sum.inl r, hr⟩ => Sum.inl ⟨r, hr⟩
        | ⟨Sum.inr q, hq⟩ => Sum.inr ⟨q, hq⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_ | _, _⟩ <;> rfl }
  let eqv_k := sumSub.trans (Equiv.subtypeEquiv eqv
    (q := fun S : Region (insert H₀ A) ↦ regionLevel S = k) fun s ↦ by rw [hlvl])
  rw [regionLevelCount_def, regionLevelCount_def, regionLevelCount_def,
    ← Nat.card_congr eqv_k, Nat.card_sum]

/-- Adjoining a hyperplane `H₀ ∉ A` parallel to an existing hyperplane in `A` preserves the number
of top-level (`finrank ℝ V`) regions. -/
theorem regionLevelCount_insert_top_of_parallel [DecidableEq (AffineHyperplane ℝ V)]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∉ A)
    (hpar : ∃ H₁ ∈ A, H₀.Parallel H₁) :
    regionLevelCount (insert H₀ A) (finrank ℝ V) = regionLevelCount A (finrank ℝ V) := by
  obtain ⟨p₀, hp₀⟩ := H₀.nonempty_set
  let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ (⟨p₀, hp₀⟩ : ↥H₀)).symm
  have hlt : finrank ℝ ↥H₀.direction < finrank ℝ V := by
    have := H₀.finrank_direction_add_one; omega
  rw [regionLevelCount_insert_of_parallel hH₀ hpar e (finrank ℝ V),
    regionLevelCount_eq_zero_of_gt _ hlt, add_zero]
end CentralAndParallelLevels

/-! ### 5. Concrete standard Lean axioms benchmark and hypothesis-sharpness witnesses in `ℝ²` -/

section EuclideanWitnesses
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev PlaneArr : Type := Finset (AffineHyperplane ℝ E2)

private def euclidCoordForm (i : Fin 2) : E2 →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma euclidCoordForm_apply (i : Fin 2) (x : E2) : euclidCoordForm i x = x i := rfl

private lemma euclidCoordForm_ne_zero (i : Fin 2) : euclidCoordForm i ≠ 0 := fun h ↦ by
  fin_cases i
  · have := LinearMap.congr_fun h (!₂[1, 0] : E2); simp at this
  · have := LinearMap.congr_fun h (!₂[0, 1] : E2); simp at this

/-- Coordinate line `{x : ℝ² | x 0 = 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidLineXZero : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineHyperplane.mkOfDual (euclidCoordForm_ne_zero 0) 0

/-- Shifted coordinate line `{x : ℝ² | x 0 = 1}` in `EuclideanSpace ℝ (Fin 2)`, parallel to
`euclidLineXZero`. -/
noncomputable def euclidLineXOne : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineHyperplane.mkOfDual (euclidCoordForm_ne_zero 0) 1

/-- Second coordinate axis `{x : ℝ² | x 1 = 0}` in `EuclideanSpace ℝ (Fin 2)`, transverse to
`euclidLineXZero`. -/
noncomputable def euclidLineYZero : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineHyperplane.mkOfDual (euclidCoordForm_ne_zero 1) 0

private lemma euclidLineXOne_ne_euclidLineXZero : euclidLineXOne ≠ euclidLineXZero := fun h ↦ by
  have h0 : (0 : E2) ∈ euclidLineXZero := by simp [euclidLineXZero]
  rw [← h] at h0; simp [euclidLineXOne] at h0

private lemma euclidLineYZero_ne_euclidLineXZero : euclidLineYZero ≠ euclidLineXZero := fun h ↦ by
  have h1 : (!₂[0, 1] : E2) ∈ euclidLineXZero := by simp [euclidLineXZero]
  rw [← h] at h1; simp [euclidLineYZero] at h1

/-- Two-line arrangement `{x₀ = 0, x₀ = 1}` of parallel lines in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidParallelLines : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact insert euclidLineXOne {euclidLineXZero}

private lemma regionCount_singleton_euclidLineXZero :
    regionCount ({euclidLineXZero} : PlaneArr) = 2 := by
  have h := regionCount_cast_eq_neg_one_pow_mul_eval_neg_one ({euclidLineXZero} : PlaneArr)
  rw [charPolySet_singleton, finrank_euclideanSpace_fin] at h; norm_num at h; exact_mod_cast h

/-- Positive benchmark witness for `regionLevelCount_insert_of_parallel`: `{x₀ = 0, x₀ = 1}` in
`EuclideanSpace ℝ (Fin 2)` has `2` regions of level `2`, `1` strip region of level `1`, and `0`
regions of any other level. -/
theorem regionLevelCount_euclidParallelLines (k : ℕ) :
    regionLevelCount euclidParallelLines k =
      if k = 2 then 2 else if k = 1 then 1 else 0 := by
  classical
  have hnot : euclidLineXOne ∉ ({euclidLineXZero} : PlaneArr) :=
    Finset.notMem_singleton.mpr euclidLineXOne_ne_euclidLineXZero
  have hpar : ∃ H₁ ∈ ({euclidLineXZero} : PlaneArr), euclidLineXOne.Parallel H₁ :=
    ⟨euclidLineXZero, Finset.mem_singleton_self _, by
      simp [euclidLineXOne, euclidLineXZero, AffineHyperplane.parallel_def]⟩
  obtain ⟨p₀, hp₀⟩ := euclidLineXOne.nonempty_set
  let e := (AffineEquiv.vaddConst ℝ (⟨p₀, hp₀⟩ : ↥euclidLineXOne)).symm
  have h0 : ∀ H ∈ ({euclidLineXZero} : PlaneArr), (0 : E2) ∈ H := fun H hH ↦ by
    rw [Finset.mem_singleton.mp hH]; simp [euclidLineXZero]
  have hrest : restrictAffine ({euclidLineXZero} : PlaneArr) euclidLineXOne = ∅ := by
    ext K'; simp only [mem_restrictAffine_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_exists]; rintro H ⟨rfl, _, ⟨x, hx1, hx0⟩, _⟩
    simp only [SetLike.mem_coe, euclidLineXOne, euclidLineXZero, AffineHyperplane.mem_mkOfDual_iff,
      euclidCoordForm_apply] at hx1 hx0; linarith
  have hdim_dir : finrank ℝ ↥euclidLineXOne.direction = 1 := by
    have := euclidLineXOne.finrank_direction_add_one; rw [finrank_euclideanSpace_fin] at this; omega
  change regionLevelCount (insert euclidLineXOne {euclidLineXZero}) k = _
  rw [regionLevelCount_insert_of_parallel hnot hpar e k, restrictAlong_insert_self,
    restrictAlong_def, hrest, mapAffine_empty, regionLevelCount_of_zero_mem h0 k,
    regionLevelCount_empty k, finrank_euclideanSpace_fin, regionCount_singleton_euclidLineXZero,
    hdim_dir]
  rcases eq_or_ne k 2 with rfl | hk2
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · simp [hk2, hk1]

/-- Positive benchmark witness: two parallel lines `{x₀ = 0, x₀ = 1}` in `EuclideanSpace ℝ (Fin 2)`
divide the plane into `3` regions. -/
theorem regionCount_euclidParallelLines : regionCount euclidParallelLines = 3 := by
  rw [← sum_regionLevelCount euclidParallelLines, finrank_euclideanSpace_fin]
  simp [Finset.sum_range_succ, regionLevelCount_euclidParallelLines]

/-- Hypothesis-sharpness counterexample for `regionLevelCount_insert_of_parallel` and
`regionLevelCount_insert_top_of_parallel`: when `H₀ = {x₁ = 0}` is adjoined to `A = {{x₀ = 0}}` in
`EuclideanSpace ℝ (Fin 2)` without parallelism, `H₀ ∉ A` and `¬ ∃ H₁ ∈ A, H₀.Parallel H₁`, and at
`k = 2` the level count jumps from `2` to `4` instead of `2 + 0 = 2`. -/
theorem regionLevelCount_insert_not_parallel_counterexample
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : ↥euclidLineYZero ≃ᵃ[ℝ] W) :
    euclidLineYZero ∉ ({euclidLineXZero} : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      (¬ ∃ H₁ ∈ ({euclidLineXZero} : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))),
        euclidLineYZero.Parallel H₁) ∧
      regionLevelCount (insert euclidLineYZero {euclidLineXZero}) 2 ≠
        regionLevelCount ({euclidLineXZero} :
          Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))) 2 +
          regionLevelCount (restrictAlong (insert euclidLineYZero {euclidLineXZero})
            euclidLineYZero e) 2 := by
  have hnot : euclidLineYZero ∉ ({euclidLineXZero} : PlaneArr) :=
    Finset.notMem_singleton.mpr euclidLineYZero_ne_euclidLineXZero
  refine ⟨hnot, fun ⟨H₁, hH₁, hp⟩ ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hH₁] at hp
    obtain ⟨u, hu⟩ := (AffineHyperplane.parallel_mkOfDual_iff _ _ _ _).mp hp
    have h1 := LinearMap.congr_fun hu (!₂[0, 1] : E2); simp at h1
  · have h0_ins : ∀ H ∈ (insert euclidLineYZero {euclidLineXZero} : PlaneArr), (0 : E2) ∈ H := by
      intro H hH; rcases Finset.mem_insert.mp hH with rfl | hH'
      · simp [euclidLineYZero]
      · rw [Finset.mem_singleton.mp hH']; simp [euclidLineXZero]
    have hdimW_eq : finrank ℝ W = 1 := by
      have h1 := euclidLineYZero.finrank_direction_add_one; rw [finrank_euclideanSpace_fin] at h1
      have h2 : finrank ℝ ↥euclidLineYZero.direction = finrank ℝ W := e.linear.finrank_eq; omega
    have hz_ins := regionCount_cast_eq_neg_one_pow_mul_eval_neg_one
      (insert euclidLineYZero ({euclidLineXZero} : PlaneArr))
    have hinter : ((euclidLineYZero : Set E2) ∩ (euclidLineXZero : Set E2)).Nonempty :=
      ⟨0, by simp [euclidLineYZero], by simp [euclidLineXZero]⟩
    have hrest : restrictAffine (insert euclidLineYZero ({euclidLineXZero} : PlaneArr))
        euclidLineYZero = {restrictHyperplane euclidLineYZero_ne_euclidLineXZero.symm hinter} := by
      rw [restrictAffine_insert_self]; ext K'; simp only [mem_restrictAffine_iff,
        Finset.mem_singleton]
      exact ⟨fun ⟨H, hH, _, _, hEq⟩ ↦ by subst hH; exact hEq.symm,
        fun h ↦ ⟨euclidLineXZero, rfl, euclidLineYZero_ne_euclidLineXZero.symm, hinter, h.symm⟩⟩
    have herase : (insert euclidLineYZero ({euclidLineXZero} : PlaneArr)).erase euclidLineYZero =
        {euclidLineXZero} := Finset.erase_insert hnot
    have hdim_dir : finrank ℝ ↥euclidLineYZero.direction = 1 := by
      have := euclidLineYZero.finrank_direction_add_one; rw [finrank_euclideanSpace_fin] at this
      omega
    rw [charPolySet_eq_sub (Finset.mem_insert_self _ _), herase, hrest, charPolySet_singleton,
      charPolySet_singleton, finrank_euclideanSpace_fin, hdim_dir] at hz_ins; norm_num at hz_ins
    have hrc_ins : regionCount (insert euclidLineYZero ({euclidLineXZero} : PlaneArr)) = 4 := by
      exact_mod_cast hz_ins
    rw [regionLevelCount_of_zero_mem h0_ins 2,
      regionLevelCount_of_zero_mem (fun H hH ↦ h0_ins H (Finset.mem_insert_of_mem hH)) 2,
      finrank_euclideanSpace_fin, regionLevelCount_eq_zero_of_gt _ (by omega : finrank ℝ W < 2),
      hrc_ins, regionCount_singleton_euclidLineXZero]; decide
end EuclideanWitnesses
end HyperplaneArrangement
