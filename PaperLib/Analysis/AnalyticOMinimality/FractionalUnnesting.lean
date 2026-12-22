/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticSublevel

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Basic Analytic Units, Bounded Subanalytic Sets, and Fractional Unnesting

Develops the Denef–van den Dries fractional unnesting reduction for the expanded analytic family
`Real.anStarFamily` ($\mathcal{F}_{\mathrm{an}}^* = \mathcal{F}_{\mathrm{an}}(\cdot^{-1},
(\sqrt[n]{\cdot})_{n \ge 1})$):

1. Defines `Real.IsBasicAnalyticUnit` (zero/positivity loci of functions real-analytic on a
   neighborhood of `Real.unitCube n`) and `Real.IsBoundedSubanalytic` (finite unions of
   projections of basic analytic units), closed under finite unions, finite intersections,
   analytic preimages, and coordinate projections.
2. Represents every `Real.anStarFamily`-term function by its positive-denominator bounded
   fractional graph `Real.fracGraph`, proving
   `Real.isBoundedSubanalytic_fracGraph_of_isTermFun_anStar`.
3. Proves `Real.isBoundedSubanalytic_inter_unitCube_of_isQFDefinableIn_anStar` (both `S ∩ [-1,1]^m`
   and `Sᶜ ∩ [-1,1]^m` are bounded subanalytic for every QF-definable `S` in `Real.anStarFamily`).
4. Reduces global 1-variable projection elimination and piecewise `Real.anStarFamily`-term
   witnessing directly to `Real.IsBasicAnalyticUnit`, and provides the general QE bridge
   `FirstOrder.Language.hasQuantifierElimination_realExpansionTheory_of_proj_snoc`.

## Main declarations

* `Real.IsBasicAnalyticUnit`, `Real.IsBoundedSubanalytic`, `Real.fracGraph`
* `Real.isBoundedSubanalytic_inter_unitCube_of_isQFDefinableIn_anStar`
* `Real.isBoundedSubanalytic_coordInv_proj_snoc`
* `Real.exists_isTermFun_witness_of_basicAnalytic`
* `FirstOrder.Language.hasQuantifierElimination_realExpansionTheory_of_proj_snoc`
-/

@[expose] public section

open Filter Topology FirstOrder FirstOrder.Language

namespace Real

/-! ### 1. Unit Cube, Append, and Analytic Coordinate Helpers -/

lemma finAppend_mem_unitCube_iff {m k : ℕ} {x : Fin m → ℝ} {y : Fin k → ℝ} :
    Fin.append x y ∈ unitCube (m + k) ↔ x ∈ unitCube m ∧ y ∈ unitCube k := by
  constructor
  · intro h
    rw [mem_unitCube_iff] at h
    refine ⟨mem_unitCube_iff.mpr fun i ↦ ?_, mem_unitCube_iff.mpr fun j ↦ ?_⟩
    · simpa only [Fin.append_left] using h (Fin.castAdd k i)
    · simpa only [Fin.append_right] using h (Fin.natAdd m j)
  · rintro ⟨hx, hy⟩
    rw [mem_unitCube_iff] at hx hy ⊢
    intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa only [Fin.append_left] using hx a
    · simpa only [Fin.append_right] using hy b

lemma finSnoc_mem_unitCube_iff {m : ℕ} {x : Fin m → ℝ} {y : ℝ} :
    Fin.snoc x y ∈ unitCube (m + 1) ↔ x ∈ unitCube m ∧ -1 ≤ y ∧ y ≤ 1 := by
  constructor
  · intro h
    rw [mem_unitCube_iff] at h
    refine ⟨mem_unitCube_iff.mpr fun i ↦ ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using h i.castSucc
    · simpa only [Fin.snoc_last] using h (Fin.last m)
  · rintro ⟨hx, hy1, hy2⟩
    rw [mem_unitCube_iff] at hx ⊢
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using ⟨hy1, hy2⟩
    · simpa only [Fin.snoc_castSucc] using hx j

private lemma analyticOnNhd_coord {n : ℕ} (i : Fin n) (s : Set (Fin n → ℝ)) :
    AnalyticOnNhd ℝ (fun z : Fin n → ℝ ↦ z i) s :=
  fun z _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt z

private lemma analyticOnNhd_comp_coord {m n : ℕ} (σ : Fin n → Fin m) (s : Set (Fin m → ℝ)) :
    AnalyticOnNhd ℝ (fun z : Fin m → ℝ ↦ z ∘ σ) s :=
  fun z _ ↦ analyticAt_pi_iff.mpr fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) (σ j)).analyticAt z

private lemma mapsTo_comp_coord_unitCube {m n : ℕ} (σ : Fin n → Fin m) :
    Set.MapsTo (fun z : Fin m → ℝ ↦ z ∘ σ) (unitCube m) (unitCube n) :=
  fun _ hz ↦ mem_unitCube_iff.mpr fun j ↦ mem_unitCube_iff.mp hz (σ j)

private lemma coordInv_snoc {m : ℕ} (εx : Fin m → Bool) (εy : Bool) (x : Fin m → ℝ) (y : ℝ) :
    coordInv (Fin.snoc εx εy) (Fin.snoc x y) =
      Fin.snoc (coordInv εx x) (if εy then y⁻¹ else y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [coordInv_apply]

private lemma finSnoc_eq_finAppend {m : ℕ} (x : Fin m → ℝ) (y : ℝ) :
    Fin.snoc x y = Fin.append x ![y] := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hlast : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
    rw [Fin.snoc_last, hlast, Fin.append_right]; rfl
  · have hcast : j.castSucc = Fin.castAdd 1 j := rfl
    rw [Fin.snoc_castSucc, hcast, Fin.append_left]

/-! ### 2. Basic Analytic Units -/

/-- A basic analytic unit on `Real.unitCube n` is the locus inside `[-1, 1]^n` cut out by finitely
many equations `f_i = 0` and strict inequalities `g_j > 0` for functions real-analytic on a
neighborhood of `[-1, 1]^n`. -/
def IsBasicAnalyticUnit {n : ℕ} (B : Set (Fin n → ℝ)) : Prop :=
  ∃ (r s : ℕ) (f : Fin r → (Fin n → ℝ) → ℝ) (g : Fin s → (Fin n → ℝ) → ℝ),
    (∀ i, AnalyticOnNhd ℝ (f i) (unitCube n)) ∧
    (∀ j, AnalyticOnNhd ℝ (g j) (unitCube n)) ∧
    B = {x | x ∈ unitCube n ∧ (∀ i, f i x = 0) ∧ (∀ j, 0 < g j x)}

lemma isBasicAnalyticUnit_def {n : ℕ} (B : Set (Fin n → ℝ)) :
    IsBasicAnalyticUnit B =
      ∃ (r s : ℕ) (f : Fin r → (Fin n → ℝ) → ℝ) (g : Fin s → (Fin n → ℝ) → ℝ),
        (∀ i, AnalyticOnNhd ℝ (f i) (unitCube n)) ∧
        (∀ j, AnalyticOnNhd ℝ (g j) (unitCube n)) ∧
        B = {x | x ∈ unitCube n ∧ (∀ i, f i x = 0) ∧ (∀ j, 0 < g j x)} := rfl

lemma IsBasicAnalyticUnit.subset_unitCube {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsBasicAnalyticUnit B) : B ⊆ unitCube n := by
  rcases hB with ⟨_, _, _, _, _, _, rfl⟩
  exact fun _ hx ↦ hx.1

lemma IsBasicAnalyticUnit.of_eq {n : ℕ} {B₁ B₂ : Set (Fin n → ℝ)}
    (hB : IsBasicAnalyticUnit B₁) (heq : B₁ = B₂) : IsBasicAnalyticUnit B₂ := heq ▸ hB

lemma IsBasicAnalyticUnit.of_unitCube (n : ℕ) : IsBasicAnalyticUnit (unitCube n) :=
  ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, by ext x; simp⟩

lemma IsBasicAnalyticUnit.empty (n : ℕ) : IsBasicAnalyticUnit (∅ : Set (Fin n → ℝ)) :=
  ⟨0, 1, Fin.elim0, fun _ _ ↦ (-1 : ℝ), fun i ↦ Fin.elim0 i,
    fun _ _ _ ↦ analyticAt_const, by ext x; simp⟩

lemma IsBasicAnalyticUnit.eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (unitCube n)) :
    IsBasicAnalyticUnit {x | x ∈ unitCube n ∧ f x = 0} :=
  ⟨1, 0, fun _ ↦ f, Fin.elim0, fun _ ↦ hf, fun j ↦ Fin.elim0 j, by ext x; simp⟩

lemma IsBasicAnalyticUnit.pos {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube n)) :
    IsBasicAnalyticUnit {x | x ∈ unitCube n ∧ 0 < g x} :=
  ⟨0, 1, Fin.elim0, fun _ ↦ g, fun i ↦ Fin.elim0 i, fun _ ↦ hg, by ext x; simp⟩

lemma IsBasicAnalyticUnit.inter {n : ℕ} {B₁ B₂ : Set (Fin n → ℝ)}
    (h₁ : IsBasicAnalyticUnit B₁) (h₂ : IsBasicAnalyticUnit B₂) :
    IsBasicAnalyticUnit (B₁ ∩ B₂) := by
  rcases h₁ with ⟨r₁, s₁, f₁, g₁, hf₁, hg₁, rfl⟩
  rcases h₂ with ⟨r₂, s₂, f₂, g₂, hf₂, hg₂, rfl⟩
  let f : Fin (r₁ + r₂) → (Fin n → ℝ) → ℝ := Fin.append f₁ f₂
  let g : Fin (s₁ + s₂) → (Fin n → ℝ) → ℝ := Fin.append g₁ g₂
  refine ⟨r₁ + r₂, s₁ + s₂, f, g, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa only [f, Fin.append_left] using hf₁ a
    · simpa only [f, Fin.append_right] using hf₂ b
  · intro j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simpa only [g, Fin.append_left] using hg₁ a
    · simpa only [g, Fin.append_right] using hg₂ b
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hfx₁, hgx₁⟩, ⟨_, hfx₂, hgx₂⟩⟩
      refine ⟨hx, fun i ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i,
        fun j ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j⟩
      · simpa only [f, Fin.append_left] using hfx₁ a
      · simpa only [f, Fin.append_right] using hfx₂ b
      · simpa only [g, Fin.append_left] using hgx₁ a
      · simpa only [g, Fin.append_right] using hgx₂ b
    · rintro ⟨hx, hfx, hgx⟩
      refine ⟨⟨hx, fun a ↦ ?_, fun a ↦ ?_⟩, ⟨hx, fun b ↦ ?_, fun b ↦ ?_⟩⟩
      · simpa only [f, Fin.append_left] using hfx (Fin.castAdd r₂ a)
      · simpa only [g, Fin.append_left] using hgx (Fin.castAdd s₂ a)
      · simpa only [f, Fin.append_right] using hfx (Fin.natAdd r₁ b)
      · simpa only [g, Fin.append_right] using hgx (Fin.natAdd s₁ b)

lemma IsBasicAnalyticUnit.preimage_analytic {m n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsBasicAnalyticUnit B) {φ : (Fin m → ℝ) → (Fin n → ℝ)}
    (hφ : AnalyticOnNhd ℝ φ (unitCube m)) (hmaps : Set.MapsTo φ (unitCube m) (unitCube n)) :
    IsBasicAnalyticUnit {x | x ∈ unitCube m ∧ φ x ∈ B} := by
  rcases hB with ⟨r, s, f, g, hf, hg, rfl⟩
  refine ⟨r, s, fun i ↦ f i ∘ φ, fun j ↦ g j ∘ φ,
    fun i ↦ (hf i).comp hφ hmaps, fun j ↦ (hg j).comp hφ hmaps, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  exact ⟨fun ⟨hx, _, hfx, hgx⟩ ↦ ⟨hx, hfx, hgx⟩, fun ⟨hx, hfx, hgx⟩ ↦ ⟨hx, hmaps hx, hfx, hgx⟩⟩

lemma IsBasicAnalyticUnit.preimage_coord {m n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsBasicAnalyticUnit B) (σ : Fin n → Fin m) :
    IsBasicAnalyticUnit {x | x ∈ unitCube m ∧ x ∘ σ ∈ B} :=
  hB.preimage_analytic (analyticOnNhd_comp_coord σ (unitCube m)) (mapsTo_comp_coord_unitCube σ)

/-! ### 3. Bounded Subanalytic Sets -/

/-- A bounded subanalytic subset of `Real.unitCube m` is a finite union of coordinate projections
of basic analytic units `B i ⊆ Real.unitCube (m + k)`. -/
def IsBoundedSubanalytic {m : ℕ} (S : Set (Fin m → ℝ)) : Prop :=
  ∃ (N k : ℕ) (B : Fin N → Set (Fin (m + k) → ℝ)),
    (∀ i, IsBasicAnalyticUnit (B i)) ∧
    S = ⋃ i : Fin N, {x : Fin m → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ B i}

lemma isBoundedSubanalytic_def {m : ℕ} (S : Set (Fin m → ℝ)) :
    IsBoundedSubanalytic S =
      ∃ (N k : ℕ) (B : Fin N → Set (Fin (m + k) → ℝ)),
        (∀ i, IsBasicAnalyticUnit (B i)) ∧
        S = ⋃ i : Fin N, {x : Fin m → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ B i} := rfl

lemma IsBoundedSubanalytic.subset_unitCube {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : IsBoundedSubanalytic S) : S ⊆ unitCube m := by
  rcases hS with ⟨N, k, B, hB, rfl⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, y, hy⟩
  exact (finAppend_mem_unitCube_iff.mp ((hB i).subset_unitCube hy)).1

lemma IsBoundedSubanalytic.of_eq {m : ℕ} {S₁ S₂ : Set (Fin m → ℝ)}
    (hS : IsBoundedSubanalytic S₁) (heq : S₁ = S₂) : IsBoundedSubanalytic S₂ := heq ▸ hS

lemma IsBoundedSubanalytic.of_isBasicAnalyticUnit {m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : IsBasicAnalyticUnit B) : IsBoundedSubanalytic B := by
  refine ⟨1, 0, fun _ ↦ B, fun _ ↦ hB, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  have happ : ∀ y : Fin 0 → ℝ, Fin.append x y = x := fun y ↦ by
    ext i; exact Fin.append_left x y i
  exact ⟨fun hx ↦ ⟨0, Fin.elim0, by rwa [happ]⟩, fun ⟨_, y, hy⟩ ↦ by rwa [happ] at hy⟩

lemma IsBoundedSubanalytic.empty (m : ℕ) : IsBoundedSubanalytic (∅ : Set (Fin m → ℝ)) :=
  ⟨0, 0, Fin.elim0, fun i ↦ Fin.elim0 i, by ext x; simp⟩

lemma IsBoundedSubanalytic.of_unitCube (m : ℕ) : IsBoundedSubanalytic (unitCube m) :=
  IsBoundedSubanalytic.of_isBasicAnalyticUnit (IsBasicAnalyticUnit.of_unitCube m)

lemma IsBoundedSubanalytic.eq_zero {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (unitCube m)) :
    IsBoundedSubanalytic {x | x ∈ unitCube m ∧ f x = 0} :=
  IsBoundedSubanalytic.of_isBasicAnalyticUnit (IsBasicAnalyticUnit.eq_zero hf)

lemma IsBoundedSubanalytic.pos {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube m)) :
    IsBoundedSubanalytic {x | x ∈ unitCube m ∧ 0 < g x} :=
  IsBoundedSubanalytic.of_isBasicAnalyticUnit (IsBasicAnalyticUnit.pos hg)

private lemma pad_basicAnalyticUnit {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {B : Set (Fin (m + k₁) → ℝ)}
    (hB : IsBasicAnalyticUnit B) :
    ∃ B' : Set (Fin (m + k₂) → ℝ), IsBasicAnalyticUnit B' ∧
      {x : Fin m → ℝ | ∃ y : Fin k₁ → ℝ, Fin.append x y ∈ B} =
        {x : Fin m → ℝ | ∃ y : Fin k₂ → ℝ, Fin.append x y ∈ B'} := by
  let σ : Fin (m + k₁) → Fin (m + k₂) := Fin.castLE (Nat.add_le_add_left hk m)
  refine ⟨{z | z ∈ unitCube (m + k₂) ∧ z ∘ σ ∈ B}, hB.preimage_coord σ, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy⟩
    have hxy := finAppend_mem_unitCube_iff.mp (hB.subset_unitCube hy)
    let y' : Fin k₂ → ℝ := fun j ↦ if hj : j.val < k₁ then y ⟨j.val, hj⟩ else 0
    have hy' : y' ∈ unitCube k₂ := by
      rw [mem_unitCube_iff]
      intro j
      dsimp only [y']
      split_ifs with hj
      · exact mem_unitCube_iff.mp hxy.2 ⟨j.val, hj⟩
      · norm_num
    refine ⟨y', finAppend_mem_unitCube_iff.mpr ⟨hxy.1, hy'⟩, ?_⟩
    have hcomp : Fin.append x y' ∘ σ = Fin.append x y := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have hσ : σ (Fin.castAdd k₁ a) = Fin.castAdd k₂ a := rfl
        simp only [Function.comp_apply, hσ, Fin.append_left]
      · have hσ : σ (Fin.natAdd m b) = Fin.natAdd m (Fin.castLE hk b) := by
          ext; simp [σ]
        simp only [Function.comp_apply, hσ, Fin.append_right, y', Fin.val_castLE, b.isLt,
          ↓reduceDIte, Fin.eta]
    rwa [hcomp]
  · rintro ⟨y', _, hy'⟩
    refine ⟨fun j ↦ y' (Fin.castLE hk j), ?_⟩
    have hcomp : Fin.append x y' ∘ σ = Fin.append x (fun j ↦ y' (Fin.castLE hk j)) := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have hσ : σ (Fin.castAdd k₁ a) = Fin.castAdd k₂ a := rfl
        simp only [Function.comp_apply, hσ, Fin.append_left]
      · have hσ : σ (Fin.natAdd m b) = Fin.natAdd m (Fin.castLE hk b) := by
          ext; simp [σ]
        simp only [Function.comp_apply, hσ, Fin.append_right]
    rwa [← hcomp]

lemma IsBoundedSubanalytic.union {m : ℕ} {S₁ S₂ : Set (Fin m → ℝ)}
    (h₁ : IsBoundedSubanalytic S₁) (h₂ : IsBoundedSubanalytic S₂) :
    IsBoundedSubanalytic (S₁ ∪ S₂) := by
  rcases h₁ with ⟨N₁, k₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨N₂, k₂, B₂, hB₂, rfl⟩
  let k : ℕ := max k₁ k₂
  choose B₁' hB₁' heq₁ using fun i ↦ pad_basicAnalyticUnit (le_max_left k₁ k₂) (hB₁ i)
  choose B₂' hB₂' heq₂ using fun j ↦ pad_basicAnalyticUnit (le_max_right k₁ k₂) (hB₂ j)
  refine ⟨N₁ + N₂, k, Fin.append B₁' B₂', fun idx ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · simpa only [Fin.append_left] using hB₁' a
    · simpa only [Fin.append_right] using hB₂' b
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · have hi' : ∃ y : Fin k → ℝ, Fin.append x y ∈ B₁' i :=
          (Set.ext_iff.mp (heq₁ i) x).mp hi
        exact ⟨Fin.castAdd N₂ i, by simpa only [Fin.append_left] using hi'⟩
      · have hj' : ∃ y : Fin k → ℝ, Fin.append x y ∈ B₂' j :=
          (Set.ext_iff.mp (heq₂ j) x).mp hj
        exact ⟨Fin.natAdd N₁ j, by simpa only [Fin.append_right] using hj'⟩
    · rintro ⟨idx, hy⟩
      refine Fin.addCases (fun a ha ↦ Or.inl ⟨a, ?_⟩) (fun b hb ↦ Or.inr ⟨b, ?_⟩) idx hy
      · have ha' : x ∈ {x | ∃ y : Fin k → ℝ, Fin.append x y ∈ B₁' a} := by
          simpa only [Set.mem_ofPred_eq, Fin.append_left] using ha
        exact (Set.ext_iff.mp (heq₁ a) x).mpr ha'
      · have hb' : x ∈ {x | ∃ y : Fin k → ℝ, Fin.append x y ∈ B₂' b} := by
          simpa only [Set.mem_ofPred_eq, Fin.append_right] using hb
        exact (Set.ext_iff.mp (heq₂ b) x).mpr hb'

lemma IsBoundedSubanalytic.nonneg {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube m)) :
    IsBoundedSubanalytic {x | x ∈ unitCube m ∧ 0 ≤ g x} := by
  have heq : {x | x ∈ unitCube m ∧ 0 ≤ g x} =
      {x | x ∈ unitCube m ∧ 0 < g x} ∪ {x | x ∈ unitCube m ∧ g x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]
    tauto
  rw [heq]
  exact (IsBoundedSubanalytic.pos hg).union (IsBoundedSubanalytic.eq_zero hg)

lemma IsBoundedSubanalytic.iUnion_fin {m n : ℕ} {A : Fin n → Set (Fin m → ℝ)}
    (hA : ∀ i, IsBoundedSubanalytic (A i)) : IsBoundedSubanalytic (⋃ i, A i) := by
  induction n with
  | zero => exact (IsBoundedSubanalytic.empty m).of_eq (by ext x; simp)
  | succ n ih =>
    have hU : (⋃ i : Fin (n + 1), A i) = A 0 ∪ ⋃ i : Fin n, A i.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    rw [hU]
    exact (hA 0).union (ih fun i ↦ hA i.succ)

lemma IsBoundedSubanalytic.inter {m : ℕ} {S₁ S₂ : Set (Fin m → ℝ)}
    (h₁ : IsBoundedSubanalytic S₁) (h₂ : IsBoundedSubanalytic S₂) :
    IsBoundedSubanalytic (S₁ ∩ S₂) := by
  rcases h₁ with ⟨N₁, k₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨N₂, k₂, B₂, hB₂, rfl⟩
  let σ₁ : Fin (m + k₁) → Fin (m + (k₁ + k₂)) :=
    Fin.addCases (fun a ↦ Fin.castAdd (k₁ + k₂) a) (fun b ↦ Fin.natAdd m (Fin.castAdd k₂ b))
  let σ₂ : Fin (m + k₂) → Fin (m + (k₁ + k₂)) :=
    Fin.addCases (fun a ↦ Fin.castAdd (k₁ + k₂) a) (fun b ↦ Fin.natAdd m (Fin.natAdd k₁ b))
  let e : Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂) := finProdFinEquiv
  let B : Fin (N₁ * N₂) → Set (Fin (m + (k₁ + k₂)) → ℝ) := fun idx ↦
    {z | z ∈ unitCube (m + (k₁ + k₂)) ∧ z ∘ σ₁ ∈ B₁ (e.symm idx).1} ∩
      {z | z ∈ unitCube (m + (k₁ + k₂)) ∧ z ∘ σ₂ ∈ B₂ (e.symm idx).2}
  refine ⟨N₁ * N₂, k₁ + k₂, B, fun idx ↦
    ((hB₁ (e.symm idx).1).preimage_coord σ₁).inter ((hB₂ (e.symm idx).2).preimage_coord σ₂), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, y₁, hy₁⟩, ⟨j, y₂, hy₂⟩⟩
    have hxy₁ := finAppend_mem_unitCube_iff.mp ((hB₁ i).subset_unitCube hy₁)
    have hxy₂ := finAppend_mem_unitCube_iff.mp ((hB₂ j).subset_unitCube hy₂)
    have hmem : Fin.append x (Fin.append y₁ y₂) ∈ unitCube (m + (k₁ + k₂)) :=
      finAppend_mem_unitCube_iff.mpr ⟨hxy₁.1, finAppend_mem_unitCube_iff.mpr ⟨hxy₁.2, hxy₂.2⟩⟩
    have hcomp₁ : Fin.append x (Fin.append y₁ y₂) ∘ σ₁ = Fin.append x y₁ := by
      ext u; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u <;> simp [σ₁]
    have hcomp₂ : Fin.append x (Fin.append y₁ y₂) ∘ σ₂ = Fin.append x y₂ := by
      ext u; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u <;> simp [σ₂]
    refine ⟨e (i, j), Fin.append y₁ y₂, ?_⟩
    simp only [B, Equiv.symm_apply_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hcomp₁, hcomp₂]
    exact ⟨⟨hmem, hy₁⟩, ⟨hmem, hy₂⟩⟩
  · rintro ⟨idx, y, ⟨_, hy₁⟩, ⟨_, hy₂⟩⟩
    refine ⟨⟨(e.symm idx).1, y ∘ Fin.castAdd k₂, ?_⟩, ⟨(e.symm idx).2, y ∘ Fin.natAdd k₁, ?_⟩⟩
    · have hcomp₁ : Fin.append x y ∘ σ₁ = Fin.append x (y ∘ Fin.castAdd k₂) := by
        ext u; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u <;> simp [σ₁]
      rwa [← hcomp₁]
    · have hcomp₂ : Fin.append x y ∘ σ₂ = Fin.append x (y ∘ Fin.natAdd k₁) := by
        ext u; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u <;> simp [σ₂]
      rwa [← hcomp₂]

lemma IsBoundedSubanalytic.iInter_fin {m n : ℕ} {A : Fin n → Set (Fin m → ℝ)}
    (hA : ∀ i, IsBoundedSubanalytic (A i)) :
    IsBoundedSubanalytic (unitCube m ∩ ⋂ i, A i) := by
  induction n with
  | zero => exact (IsBoundedSubanalytic.of_unitCube m).of_eq (by ext x; simp)
  | succ n ih =>
    have hI : unitCube m ∩ ⋂ i : Fin (n + 1), A i =
        A 0 ∩ (unitCube m ∩ ⋂ i : Fin n, A i.succ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ]
      exact ⟨fun ⟨hx, h0, hs⟩ ↦ ⟨h0, hx, hs⟩, fun ⟨h0, hx, hs⟩ ↦ ⟨hx, h0, hs⟩⟩
    rw [hI]
    exact (hA 0).inter (ih fun i ↦ hA i.succ)

lemma IsBoundedSubanalytic.preimage_analytic {m n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsBoundedSubanalytic S) {φ : (Fin m → ℝ) → (Fin n → ℝ)}
    (hφ : AnalyticOnNhd ℝ φ (unitCube m)) (hmaps : Set.MapsTo φ (unitCube m) (unitCube n)) :
    IsBoundedSubanalytic {x | x ∈ unitCube m ∧ φ x ∈ S} := by
  rcases hS with ⟨N, k, B, hB, rfl⟩
  let ψ : (Fin (m + k) → ℝ) → (Fin (n + k) → ℝ) := fun z ↦
    Fin.append (φ (z ∘ Fin.castAdd k)) (z ∘ Fin.natAdd m)
  have hψ_an : AnalyticOnNhd ℝ ψ (unitCube (m + k)) := by
    intro z hz
    have hz_left : z ∘ Fin.castAdd k ∈ unitCube m := mapsTo_comp_coord_unitCube (Fin.castAdd k) hz
    have hφz : AnalyticAt ℝ (fun w : Fin (m + k) → ℝ ↦ φ (w ∘ Fin.castAdd k)) z :=
      AnalyticAt.comp (g := φ) (hφ (z ∘ Fin.castAdd k) hz_left)
        (analyticOnNhd_comp_coord (Fin.castAdd k) (unitCube (m + k)) z hz)
    refine analyticAt_pi_iff.mpr fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · have heq : (fun w : Fin (m + k) → ℝ ↦ ψ w (Fin.castAdd k a)) =
          fun w ↦ φ (w ∘ Fin.castAdd k) a := by
        ext w; simp only [ψ, Fin.append_left]
      rw [heq]
      exact (analyticAt_pi_iff.mp hφz) a
    · have heq : (fun w : Fin (m + k) → ℝ ↦ ψ w (Fin.natAdd n b)) =
          fun w ↦ w (Fin.natAdd m b) := by
        ext w; simp only [ψ, Fin.append_right, Function.comp_apply]
      rw [heq]
      exact analyticOnNhd_coord (Fin.natAdd m b) (unitCube (m + k)) z hz
  have hψ_maps : Set.MapsTo ψ (unitCube (m + k)) (unitCube (n + k)) := fun z hz ↦
    finAppend_mem_unitCube_iff.mpr
      ⟨hmaps (mapsTo_comp_coord_unitCube (Fin.castAdd k) hz),
       mapsTo_comp_coord_unitCube (Fin.natAdd m) hz⟩
  refine ⟨N, k, fun i ↦ {z | z ∈ unitCube (m + k) ∧ ψ z ∈ B i},
    fun i ↦ (hB i).preimage_analytic hψ_an hψ_maps, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  have hψ_app : ∀ y : Fin k → ℝ, ψ (Fin.append x y) = Fin.append (φ x) y := fun y ↦ by
    simp only [ψ, show Fin.append x y ∘ Fin.castAdd k = x from funext (Fin.append_left x y),
      show Fin.append x y ∘ Fin.natAdd m = y from funext (Fin.append_right x y)]
  constructor
  · rintro ⟨hx, i, y, hy⟩
    have hy_cube : y ∈ unitCube k := (finAppend_mem_unitCube_iff.mp ((hB i).subset_unitCube hy)).2
    exact ⟨i, y, finAppend_mem_unitCube_iff.mpr ⟨hx, hy_cube⟩, by rwa [hψ_app]⟩
  · rintro ⟨i, y, hxy, hy⟩
    exact ⟨(finAppend_mem_unitCube_iff.mp hxy).1, i, y, hψ_app y ▸ hy⟩

lemma IsBoundedSubanalytic.preimage_coord {m n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsBoundedSubanalytic S) (σ : Fin n → Fin m) :
    IsBoundedSubanalytic {x | x ∈ unitCube m ∧ x ∘ σ ∈ S} :=
  hS.preimage_analytic (analyticOnNhd_comp_coord σ (unitCube m)) (mapsTo_comp_coord_unitCube σ)

lemma IsBoundedSubanalytic.proj_append {m d : ℕ} {S : Set (Fin (m + d) → ℝ)}
    (hS : IsBoundedSubanalytic S) :
    IsBoundedSubanalytic {x : Fin m → ℝ | ∃ y : Fin d → ℝ, Fin.append x y ∈ S} := by
  rcases hS with ⟨N, k, B, hB, rfl⟩
  let e : Fin ((m + d) + k) ≃ Fin (m + (d + k)) := finCongr (Nat.add_assoc m d k)
  refine ⟨N, d + k, fun i ↦ {z | z ∈ unitCube (m + (d + k)) ∧ z ∘ e ∈ B i},
    fun i ↦ (hB i).preimage_coord e, ?_⟩
  have hcomp_eq : ∀ (x : Fin m → ℝ) (y : Fin d → ℝ) (w : Fin k → ℝ),
      Fin.append x (Fin.append y w) ∘ e = Fin.append (Fin.append x y) w := fun x y w ↦ by
    ext u
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u
    · refine Fin.addCases (fun a₁ ↦ ?_) (fun a₂ ↦ ?_) a
      · have he : e (Fin.castAdd k (Fin.castAdd d a₁)) = Fin.castAdd (d + k) a₁ := by ext; simp [e]
        simp only [Function.comp_apply, he, Fin.append_left]
      · have he : e (Fin.castAdd k (Fin.natAdd m a₂)) = Fin.natAdd m (Fin.castAdd k a₂) := by
          ext; simp [e]
        simp only [Function.comp_apply, he, Fin.append_left, Fin.append_right]
    · have he : e (Fin.natAdd (m + d) b) = Fin.natAdd m (Fin.natAdd d b) := by
        ext; simp [e, Nat.add_assoc]
      simp only [Function.comp_apply, he, Fin.append_right]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨y, i, w, hmem⟩
    have hxy := finAppend_mem_unitCube_iff.mp ((hB i).subset_unitCube hmem)
    have hxm := finAppend_mem_unitCube_iff.mp hxy.1
    have hcube : Fin.append x (Fin.append y w) ∈ unitCube (m + (d + k)) :=
      finAppend_mem_unitCube_iff.mpr ⟨hxm.1, finAppend_mem_unitCube_iff.mpr ⟨hxm.2, hxy.2⟩⟩
    exact ⟨i, Fin.append y w, hcube, (hcomp_eq x y w).symm ▸ hmem⟩
  · rintro ⟨i, u, _, hu⟩
    have hu_eq : u = Fin.append (u ∘ Fin.castAdd k) (u ∘ Fin.natAdd d) := by
      ext v; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) v <;> simp
    refine ⟨u ∘ Fin.castAdd k, i, u ∘ Fin.natAdd d, ?_⟩
    rw [← hcomp_eq, ← hu_eq]
    exact hu

/-! ### 4. Positive-Denominator Bounded Fractional Graph and Unnesting -/

/-- Bounded positive-denominator fractional graph of `f : (Fin m → ℝ) → ℝ` on `unitCube m`:
triples `(x, p, q) ∈ [-1, 1]^{m+2}` with `q > 0` and `p = f(x) · q`. -/
def fracGraph {m : ℕ} (f : (Fin m → ℝ) → ℝ) : Set (Fin (m + 2) → ℝ) :=
  {z | z ∈ unitCube (m + 2) ∧ 0 < z (Fin.natAdd m 1) ∧
    z (Fin.natAdd m 0) = f (z ∘ Fin.castAdd 2) * z (Fin.natAdd m 1)}

lemma fracGraph_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    fracGraph f =
      {z | z ∈ unitCube (m + 2) ∧ 0 < z (Fin.natAdd m 1) ∧
        z (Fin.natAdd m 0) = f (z ∘ Fin.castAdd 2) * z (Fin.natAdd m 1)} := rfl

@[simp, grind =] lemma mem_fracGraph_iff {m : ℕ} {f : (Fin m → ℝ) → ℝ} {z : Fin (m + 2) → ℝ} :
    z ∈ fracGraph f ↔ z ∈ unitCube (m + 2) ∧ 0 < z (Fin.natAdd m 1) ∧
      z (Fin.natAdd m 0) = f (z ∘ Fin.castAdd 2) * z (Fin.natAdd m 1) := Iff.rfl

private lemma exists_fracRep (r : ℝ) :
    ∃ p q : ℝ, (-1 ≤ p ∧ p ≤ 1) ∧ (0 < q ∧ q ≤ 1) ∧ p = r * q := by
  by_cases h1 : r ≤ -1
  · refine ⟨-1, -(r⁻¹), by norm_num, ?_, ?_⟩
    · have hinv : (-r)⁻¹ ≤ 1 := by
        simpa using inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ -r)
      rw [inv_neg] at hinv
      exact ⟨neg_pos.mpr (inv_lt_zero.mpr (by linarith)), hinv⟩
    · rw [mul_neg, mul_inv_cancel₀ (by linarith)]
  · by_cases h2 : 1 ≤ r
    · refine ⟨1, r⁻¹, by norm_num, ⟨inv_pos.mpr (by linarith), ?_⟩, ?_⟩
      · simpa using inv_anti₀ zero_lt_one h2
      · exact (mul_inv_cancel₀ (by linarith)).symm
    · refine ⟨r, 1, ⟨by linarith, by linarith⟩, by norm_num, by ring⟩

private lemma pair_mem_unitCube {p q : ℝ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1)
    (hq1 : -1 ≤ q) (hq2 : q ≤ 1) : (![p, q] : Fin 2 → ℝ) ∈ unitCube 2 := by
  rw [mem_unitCube_iff]; intro j; fin_cases j
  · exact ⟨hp1, hp2⟩
  · exact ⟨hq1, hq2⟩

private lemma quad_mem_unitCube {a b c d : ℝ}
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) :
    (![a, b, c, d] : Fin 4 → ℝ) ∈ unitCube 4 := by
  rw [mem_unitCube_iff]; intro j; fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private def liftFracIdx {m a d : ℕ} (j₁ j₂ : Fin d) : Fin (m + 2) → Fin ((m + a) + d) :=
  Fin.addCases (fun i ↦ Fin.castAdd d (Fin.castAdd a i))
    (fun j ↦ Fin.natAdd (m + a) (if j = 0 then j₁ else j₂))

private lemma liftFracIdx_castAdd {m a d : ℕ} (j₁ j₂ : Fin d) (z : Fin ((m + a) + d) → ℝ) :
    (z ∘ liftFracIdx j₁ j₂) ∘ Fin.castAdd 2 = (z ∘ Fin.castAdd d) ∘ Fin.castAdd a := by
  ext i; simp [liftFracIdx]

private lemma liftFracIdx_natAdd_zero {m a d : ℕ} (j₁ j₂ : Fin d) (z : Fin ((m + a) + d) → ℝ) :
    (z ∘ liftFracIdx j₁ j₂) (Fin.natAdd m 0) = z (Fin.natAdd (m + a) j₁) := by
  simp [liftFracIdx]

private lemma liftFracIdx_natAdd_one {m a d : ℕ} (j₁ j₂ : Fin d) (z : Fin ((m + a) + d) → ℝ) :
    (z ∘ liftFracIdx j₁ j₂) (Fin.natAdd m 1) = z (Fin.natAdd (m + a) j₂) := by
  simp [liftFracIdx]

private def liftPairIdx {m : ℕ} (j₁ j₂ : Fin 4) : Fin (m + 2) → Fin (m + 4) :=
  Fin.addCases (fun i ↦ Fin.castAdd 4 i) (fun j ↦ Fin.natAdd m (if j = 0 then j₁ else j₂))

private lemma liftPairIdx_castAdd {m : ℕ} (j₁ j₂ : Fin 4) (z : Fin (m + 4) → ℝ) :
    (z ∘ liftPairIdx j₁ j₂) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 4 := by
  ext i; simp [liftPairIdx]

private lemma liftPairIdx_natAdd_zero {m : ℕ} (j₁ j₂ : Fin 4) (z : Fin (m + 4) → ℝ) :
    (z ∘ liftPairIdx j₁ j₂) (Fin.natAdd m 0) = z (Fin.natAdd m j₁) := by
  simp [liftPairIdx]

private lemma liftPairIdx_natAdd_one {m : ℕ} (j₁ j₂ : Fin 4) (z : Fin (m + 4) → ℝ) :
    (z ∘ liftPairIdx j₁ j₂) (Fin.natAdd m 1) = z (Fin.natAdd m j₂) := by
  simp [liftPairIdx]

private lemma fracGraph_proj {m : ℕ} (i : Fin m) :
    IsBoundedSubanalytic (fracGraph (fun x : Fin m → ℝ ↦ x i)) := by
  have heq : fracGraph (fun x : Fin m → ℝ ↦ x i) =
      {z | z ∈ unitCube (m + 2) ∧ 0 < z (Fin.natAdd m 1)} ∩
        {z | z ∈ unitCube (m + 2) ∧
          z (Fin.natAdd m 0) - z (Fin.castAdd 2 i) * z (Fin.natAdd m 1) = 0} := by
    ext z
    simp only [mem_fracGraph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply,
      sub_eq_zero]
    tauto
  rw [heq]
  exact IsBoundedSubanalytic.of_isBasicAnalyticUnit
    ((IsBasicAnalyticUnit.pos (analyticOnNhd_coord (Fin.natAdd m 1) _)).inter
      (IsBasicAnalyticUnit.eq_zero
        ((analyticOnNhd_coord (Fin.natAdd m 0) _).sub
          ((analyticOnNhd_coord (Fin.castAdd 2 i) _).mul
            (analyticOnNhd_coord (Fin.natAdd m 1) _)))))

private lemma fracGraph_const {m : ℕ} (c : ℝ) :
    IsBoundedSubanalytic (fracGraph (fun _ : Fin m → ℝ ↦ c)) := by
  have heq : fracGraph (fun _ : Fin m → ℝ ↦ c) =
      {z | z ∈ unitCube (m + 2) ∧ 0 < z (Fin.natAdd m 1)} ∩
        {z | z ∈ unitCube (m + 2) ∧ z (Fin.natAdd m 0) - c * z (Fin.natAdd m 1) = 0} := by
    ext z
    simp only [mem_fracGraph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_eq_zero]
    tauto
  rw [heq]
  exact IsBoundedSubanalytic.of_isBasicAnalyticUnit
    ((IsBasicAnalyticUnit.pos (analyticOnNhd_coord (Fin.natAdd m 1) _)).inter
      (IsBasicAnalyticUnit.eq_zero
        ((analyticOnNhd_coord (Fin.natAdd m 0) _).sub
          ((analyticOnNhd_const (v := c)).mul (analyticOnNhd_coord (Fin.natAdd m 1) _)))))

private lemma fracGraph_binOp {m : ℕ} {f g h : (Fin m → ℝ) → ℝ}
    (hf : IsBoundedSubanalytic (fracGraph f)) (hg : IsBoundedSubanalytic (fracGraph g))
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hR_an : AnalyticOnNhd ℝ (fun z : Fin ((m + 2) + 4) → ℝ ↦
      R (z (Fin.castAdd 4 (Fin.natAdd m 0))) (z (Fin.castAdd 4 (Fin.natAdd m 1)))
        (z (Fin.natAdd (m + 2) 0)) (z (Fin.natAdd (m + 2) 1))
        (z (Fin.natAdd (m + 2) 2)) (z (Fin.natAdd (m + 2) 3))) (unitCube ((m + 2) + 4)))
    (hR_iff : ∀ (x : Fin m → ℝ) (p q p₁ q₁ p₂ q₂ : ℝ),
      0 < q → 0 < q₁ → 0 < q₂ → p₁ = f x * q₁ → p₂ = g x * q₂ →
      (R p q p₁ q₁ p₂ q₂ = 0 ↔ p = h x * q)) :
    IsBoundedSubanalytic (fracGraph h) := by
  let σ₁ : Fin (m + 2) → Fin ((m + 2) + 4) := liftFracIdx (0 : Fin 4) 1
  let σ₂ : Fin (m + 2) → Fin ((m + 2) + 4) := liftFracIdx (2 : Fin 4) 3
  let qI : Fin ((m + 2) + 4) := Fin.castAdd 4 (Fin.natAdd m 1)
  let S : Set (Fin ((m + 2) + 4) → ℝ) :=
    ({z | z ∈ unitCube ((m + 2) + 4) ∧ z ∘ σ₁ ∈ fracGraph f} ∩
      {z | z ∈ unitCube ((m + 2) + 4) ∧ z ∘ σ₂ ∈ fracGraph g}) ∩
    ({z | z ∈ unitCube ((m + 2) + 4) ∧ 0 < z qI} ∩
      {z | z ∈ unitCube ((m + 2) + 4) ∧
        R (z (Fin.castAdd 4 (Fin.natAdd m 0))) (z qI)
          (z (Fin.natAdd (m + 2) 0)) (z (Fin.natAdd (m + 2) 1))
          (z (Fin.natAdd (m + 2) 2)) (z (Fin.natAdd (m + 2) 3)) = 0})
  have hS : IsBoundedSubanalytic S :=
    ((hf.preimage_coord σ₁).inter (hg.preimage_coord σ₂)).inter
      ((IsBoundedSubanalytic.pos (analyticOnNhd_coord qI _)).inter
        (IsBoundedSubanalytic.eq_zero hR_an))
  refine hS.proj_append.of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, mem_fracGraph_iff]
  have hcomp : ∀ w : Fin 4 → ℝ,
      (Fin.append z w ∘ Fin.castAdd 4) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := fun w ↦ by
    ext i; simp
  constructor
  · rintro ⟨w, ⟨⟨hw, hf1⟩, ⟨_, hg1⟩⟩, ⟨_, hq⟩, ⟨_, hR⟩⟩
    rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
      liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right] at hf1 hg1
    simp only [qI, Fin.append_left, Fin.append_right] at hq hR
    exact ⟨(finAppend_mem_unitCube_iff.mp hw).1, hq,
      (hR_iff _ _ _ _ _ _ _ hq hf1.2.1 hg1.2.1 hf1.2.2 hg1.2.2).mp hR⟩
  · rintro ⟨hz, hq, hp⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, heq₁⟩ := exists_fracRep (f (z ∘ Fin.castAdd 2))
    obtain ⟨p₂, q₂, hp₂, hq₂, heq₂⟩ := exists_fracRep (g (z ∘ Fin.castAdd 2))
    let w : Fin 4 → ℝ := ![p₁, q₁, p₂, q₂]
    have hzw : Fin.append z w ∈ unitCube ((m + 2) + 4) :=
      finAppend_mem_unitCube_iff.mpr
        ⟨hz, quad_mem_unitCube hp₁ ⟨by linarith, hq₁.2⟩ hp₂ ⟨by linarith, hq₂.2⟩⟩
    refine ⟨w, ⟨⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩, ⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩
    · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
        liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right]
      exact ⟨mapsTo_comp_coord_unitCube σ₁ hzw, hq₁.1, heq₁⟩
    · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
        liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right]
      exact ⟨mapsTo_comp_coord_unitCube σ₂ hzw, hq₂.1, heq₂⟩
    · simpa only [qI, Fin.append_left] using hq
    · simp only [qI, Fin.append_left, Fin.append_right, w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact (hR_iff _ _ _ _ _ _ _ hq hq₁.1 hq₂.1 heq₁ heq₂).mpr hp

private lemma fracGraph_add {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : IsBoundedSubanalytic (fracGraph f)) (hg : IsBoundedSubanalytic (fracGraph g)) :
    IsBoundedSubanalytic (fracGraph (fun x ↦ f x + g x)) := by
  refine fracGraph_binOp hf hg (fun p q p₁ q₁ p₂ q₂ ↦ p * q₁ * q₂ - (p₁ * q₂ + p₂ * q₁) * q) ?_ ?_
  · exact (((analyticOnNhd_coord _ _).mul (analyticOnNhd_coord _ _)).mul
        (analyticOnNhd_coord _ _)).sub
      ((((analyticOnNhd_coord _ _).mul (analyticOnNhd_coord _ _)).add
        ((analyticOnNhd_coord _ _).mul (analyticOnNhd_coord _ _))).mul (analyticOnNhd_coord _ _))
  · intro x p q p₁ q₁ p₂ q₂ _ hq₁ hq₂ hp₁ hp₂
    have hq12 : 0 < q₁ * q₂ := mul_pos hq₁ hq₂
    rw [hp₁, hp₂]
    constructor
    · intro hR
      have hmul : (p - (f x + g x) * q) * (q₁ * q₂) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq12.ne')
    · intro hp; rw [hp]; ring

private lemma fracGraph_mul {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : IsBoundedSubanalytic (fracGraph f)) (hg : IsBoundedSubanalytic (fracGraph g)) :
    IsBoundedSubanalytic (fracGraph (fun x ↦ f x * g x)) := by
  refine fracGraph_binOp hf hg (fun p q p₁ q₁ p₂ q₂ ↦ p * q₁ * q₂ - p₁ * p₂ * q) ?_ ?_
  · exact (((analyticOnNhd_coord _ _).mul (analyticOnNhd_coord _ _)).mul
        (analyticOnNhd_coord _ _)).sub
      (((analyticOnNhd_coord _ _).mul (analyticOnNhd_coord _ _)).mul (analyticOnNhd_coord _ _))
  · intro x p q p₁ q₁ p₂ q₂ _ hq₁ hq₂ hp₁ hp₂
    have hq12 : 0 < q₁ * q₂ := mul_pos hq₁ hq₂
    rw [hp₁, hp₂]
    constructor
    · intro hR
      have hmul : (p - f x * g x * q) * (q₁ * q₂) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq12.ne')
    · intro hp; rw [hp]; ring

private lemma fracGraph_inv {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : IsBoundedSubanalytic (fracGraph f)) :
    IsBoundedSubanalytic (fracGraph (fun x ↦ (f x)⁻¹)) := by
  let σ : Fin (m + 2) → Fin ((m + 2) + 2) := liftFracIdx (0 : Fin 2) 1
  let pI : Fin ((m + 2) + 2) := Fin.castAdd 2 (Fin.natAdd m 0)
  let qI : Fin ((m + 2) + 2) := Fin.castAdd 2 (Fin.natAdd m 1)
  let p₁I : Fin ((m + 2) + 2) := Fin.natAdd (m + 2) 0
  let q₁I : Fin ((m + 2) + 2) := Fin.natAdd (m + 2) 1
  let Base : Set (Fin ((m + 2) + 2) → ℝ) :=
    {z | z ∈ unitCube ((m + 2) + 2) ∧ z ∘ σ ∈ fracGraph f} ∩
      {z | z ∈ unitCube ((m + 2) + 2) ∧ 0 < z qI}
  let EqInv : Set (Fin ((m + 2) + 2) → ℝ) :=
    {z | z ∈ unitCube ((m + 2) + 2) ∧ z pI * z p₁I - z q₁I * z qI = 0}
  let S0 : Set (Fin ((m + 2) + 2) → ℝ) :=
    Base ∩ ({z | z ∈ unitCube ((m + 2) + 2) ∧ z p₁I = 0} ∩
      {z | z ∈ unitCube ((m + 2) + 2) ∧ z pI = 0})
  let Spos : Set (Fin ((m + 2) + 2) → ℝ) :=
    Base ∩ ({z | z ∈ unitCube ((m + 2) + 2) ∧ 0 < z p₁I} ∩ EqInv)
  let Sneg : Set (Fin ((m + 2) + 2) → ℝ) :=
    Base ∩ ({z | z ∈ unitCube ((m + 2) + 2) ∧ 0 < -z p₁I} ∩ EqInv)
  have hBase : IsBoundedSubanalytic Base :=
    (hf.preimage_coord σ).inter (IsBoundedSubanalytic.pos (analyticOnNhd_coord qI _))
  have hEqInv : IsBoundedSubanalytic EqInv :=
    IsBoundedSubanalytic.eq_zero
      (((analyticOnNhd_coord pI _).mul (analyticOnNhd_coord p₁I _)).sub
        ((analyticOnNhd_coord q₁I _).mul (analyticOnNhd_coord qI _)))
  have hS : IsBoundedSubanalytic ((S0 ∪ Spos) ∪ Sneg) :=
    ((hBase.inter ((IsBoundedSubanalytic.eq_zero (analyticOnNhd_coord p₁I _)).inter
      (IsBoundedSubanalytic.eq_zero (analyticOnNhd_coord pI _)))).union
      (hBase.inter ((IsBoundedSubanalytic.pos (analyticOnNhd_coord p₁I _)).inter hEqInv))).union
      (hBase.inter ((IsBoundedSubanalytic.pos (analyticOnNhd_coord p₁I _).neg).inter hEqInv))
  refine hS.proj_append.of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, mem_fracGraph_iff]
  have hcomp : ∀ w : Fin 2 → ℝ,
      (Fin.append z w ∘ Fin.castAdd 2) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := fun w ↦ by
    ext i; simp
  constructor
  · rintro ⟨w, hmem⟩
    have hsolve : ∀ (hzw : Fin.append z w ∈ unitCube ((m + 2) + 2))
        (hf1 : Fin.append z w ∘ σ ∈ fracGraph f)
        (hq : 0 < z (Fin.natAdd m 1))
        (hcase : (w 0 = 0 ∧ z (Fin.natAdd m 0) = 0) ∨
          (w 0 ≠ 0 ∧ z (Fin.natAdd m 0) * w 0 - w 1 * z (Fin.natAdd m 1) = 0)),
        z ∈ unitCube (m + 2) ∧ 0 < z (Fin.natAdd m 1) ∧
          z (Fin.natAdd m 0) = (f (z ∘ Fin.castAdd 2))⁻¹ * z (Fin.natAdd m 1) := by
      intro hzw hf1 hq hcase
      rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
        liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right] at hf1
      refine ⟨(finAppend_mem_unitCube_iff.mp hzw).1, hq, ?_⟩
      rcases hcase with ⟨hw0, hp0⟩ | ⟨hw0, heq⟩
      · have hfx0 : f (z ∘ Fin.castAdd 2) = 0 :=
          (mul_eq_zero.mp (hw0 ▸ hf1.2.2).symm).resolve_right hf1.2.1.ne'
        simp [hp0, hfx0]
      · have hfx : f (z ∘ Fin.castAdd 2) ≠ 0 := by
          intro h0; exact hw0 (by rw [hf1.2.2, h0, zero_mul])
        rw [hf1.2.2] at heq
        have hsub : (z (Fin.natAdd m 0) * f (z ∘ Fin.castAdd 2) - z (Fin.natAdd m 1)) * w 1 =
            0 := by linarith
        have h2 : z (Fin.natAdd m 0) * f (z ∘ Fin.castAdd 2) = z (Fin.natAdd m 1) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hf1.2.1.ne')
        calc z (Fin.natAdd m 0)
            = (z (Fin.natAdd m 0) * f (z ∘ Fin.castAdd 2)) * (f (z ∘ Fin.castAdd 2))⁻¹ := by
                rw [mul_inv_cancel_right₀ hfx]
          _ = (f (z ∘ Fin.castAdd 2))⁻¹ * z (Fin.natAdd m 1) := by rw [h2, mul_comm]
    rcases hmem with (⟨⟨⟨hzw, hf1⟩, ⟨_, hq⟩⟩, ⟨_, hp1⟩, ⟨_, hp0⟩⟩ |
      ⟨⟨⟨hzw, hf1⟩, ⟨_, hq⟩⟩, ⟨_, hp1⟩, ⟨_, heq⟩⟩) |
      ⟨⟨⟨hzw, hf1⟩, ⟨_, hq⟩⟩, ⟨_, hp1⟩, ⟨_, heq⟩⟩
    · simp only [pI, qI, p₁I, Fin.append_left, Fin.append_right] at hq hp1 hp0
      exact hsolve hzw hf1 hq (Or.inl ⟨hp1, hp0⟩)
    · simp only [pI, qI, p₁I, q₁I, Fin.append_left, Fin.append_right] at hq hp1 heq
      exact hsolve hzw hf1 hq (Or.inr ⟨hp1.ne', heq⟩)
    · simp only [pI, qI, p₁I, q₁I, Fin.append_left, Fin.append_right] at hq hp1 heq
      exact hsolve hzw hf1 hq (Or.inr ⟨by linarith, heq⟩)
  · rintro ⟨hz, hq, hp⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, heq₁⟩ := exists_fracRep (f (z ∘ Fin.castAdd 2))
    let w : Fin 2 → ℝ := ![p₁, q₁]
    have hzw : Fin.append z w ∈ unitCube ((m + 2) + 2) :=
      finAppend_mem_unitCube_iff.mpr ⟨hz, pair_mem_unitCube hp₁.1 hp₁.2 (by linarith) hq₁.2⟩
    have hbase : Fin.append z w ∈ Base := by
      refine ⟨⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩
      · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
          liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right]
        exact ⟨mapsTo_comp_coord_unitCube σ hzw, hq₁.1, heq₁⟩
      · simpa only [qI, Fin.append_left] using hq
    have hnonzero_eq : p₁ ≠ 0 → Fin.append z w ∈ EqInv := fun hp1_ne ↦ by
      have hfx : f (z ∘ Fin.castAdd 2) ≠ 0 := by
        intro h0; exact hp1_ne (by rw [heq₁, h0, zero_mul])
      refine ⟨hzw, ?_⟩
      simp only [pI, qI, p₁I, q₁I, Fin.append_left, Fin.append_right, w,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hp, heq₁]
      have hcancel : (f (z ∘ Fin.castAdd 2))⁻¹ * z (Fin.natAdd m 1) *
          (f (z ∘ Fin.castAdd 2) * q₁) = q₁ * z (Fin.natAdd m 1) := by field_simp [hfx]
      linarith
    refine ⟨w, ?_⟩
    rcases lt_trichotomy p₁ 0 with hp₁_neg | hp₁_zero | hp₁_pos
    · refine Or.inr ⟨hbase, ⟨hzw, ?_⟩, hnonzero_eq hp₁_neg.ne⟩
      simpa only [p₁I, Fin.append_right, w, Matrix.cons_val_zero] using neg_pos.mpr hp₁_neg
    · refine Or.inl (Or.inl ⟨hbase, ⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩)
      · simpa only [p₁I, Fin.append_right, w, Matrix.cons_val_zero] using hp₁_zero
      · have hfx0 : f (z ∘ Fin.castAdd 2) = 0 :=
          (mul_eq_zero.mp (hp₁_zero ▸ heq₁).symm).resolve_right hq₁.1.ne'
        simp only [pI, Fin.append_left, hp, hfx0, inv_zero, zero_mul]
    · refine Or.inl (Or.inr ⟨hbase, ⟨hzw, ?_⟩, hnonzero_eq hp₁_pos.ne'⟩)
      simpa only [p₁I, Fin.append_right, w, Matrix.cons_val_zero] using hp₁_pos

private lemma fracGraph_root (d : ℕ) {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : IsBoundedSubanalytic (fracGraph f)) :
    IsBoundedSubanalytic (fracGraph (fun x ↦ rootUnaryFun d (fun _ ↦ f x))) := by
  let σ : Fin (m + 2) → Fin ((m + 2) + 2) := liftFracIdx (0 : Fin 2) 1
  let pI : Fin ((m + 2) + 2) := Fin.castAdd 2 (Fin.natAdd m 0)
  let qI : Fin ((m + 2) + 2) := Fin.castAdd 2 (Fin.natAdd m 1)
  let p₁I : Fin ((m + 2) + 2) := Fin.natAdd (m + 2) 0
  let q₁I : Fin ((m + 2) + 2) := Fin.natAdd (m + 2) 1
  let Base : Set (Fin ((m + 2) + 2) → ℝ) :=
    {z | z ∈ unitCube ((m + 2) + 2) ∧ z ∘ σ ∈ fracGraph f} ∩
      {z | z ∈ unitCube ((m + 2) + 2) ∧ 0 < z qI}
  let Snonpos : Set (Fin ((m + 2) + 2) → ℝ) :=
    Base ∩ ({z | z ∈ unitCube ((m + 2) + 2) ∧ 0 ≤ -z p₁I} ∩
      {z | z ∈ unitCube ((m + 2) + 2) ∧ z pI = 0})
  let Spos : Set (Fin ((m + 2) + 2) → ℝ) :=
    Base ∩ (({z | z ∈ unitCube ((m + 2) + 2) ∧ 0 < z p₁I} ∩
        {z | z ∈ unitCube ((m + 2) + 2) ∧ 0 < z pI}) ∩
      {z | z ∈ unitCube ((m + 2) + 2) ∧
        (z pI) ^ (d + 1) * z q₁I - z p₁I * (z qI) ^ (d + 1) = 0})
  have hBase : IsBoundedSubanalytic Base :=
    (hf.preimage_coord σ).inter (IsBoundedSubanalytic.pos (analyticOnNhd_coord qI _))
  have hS : IsBoundedSubanalytic (Snonpos ∪ Spos) :=
    (hBase.inter ((IsBoundedSubanalytic.nonneg (analyticOnNhd_coord p₁I _).neg).inter
      (IsBoundedSubanalytic.eq_zero (analyticOnNhd_coord pI _)))).union
      (hBase.inter (((IsBoundedSubanalytic.pos (analyticOnNhd_coord p₁I _)).inter
        (IsBoundedSubanalytic.pos (analyticOnNhd_coord pI _))).inter
        (IsBoundedSubanalytic.eq_zero
          ((((analyticOnNhd_coord pI _).pow (d + 1)).mul (analyticOnNhd_coord q₁I _)).sub
            ((analyticOnNhd_coord p₁I _).mul ((analyticOnNhd_coord qI _).pow (d + 1)))))))
  refine hS.proj_append.of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, mem_fracGraph_iff]
  have hcomp : ∀ w : Fin 2 → ℝ,
      (Fin.append z w ∘ Fin.castAdd 2) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := fun w ↦ by
    ext i; simp
  constructor
  · rintro ⟨w, hmem⟩
    rcases hmem with ⟨⟨⟨hzw, hf1⟩, ⟨_, hq⟩⟩, ⟨_, hp1⟩, ⟨_, hp0⟩⟩ |
      ⟨⟨⟨hzw, hf1⟩, ⟨_, hq⟩⟩, ⟨⟨_, hp1⟩, ⟨_, hp_pos⟩⟩, ⟨_, heq⟩⟩
    · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
        liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right] at hf1
      simp only [pI, qI, p₁I, Fin.append_left, Fin.append_right] at hq hp1 hp0
      have hfx : f (z ∘ Fin.castAdd 2) ≤ 0 :=
        nonpos_of_mul_nonpos_left (by linarith [hf1.2.2]) hf1.2.1
      refine ⟨(finAppend_mem_unitCube_iff.mp hzw).1, hq, ?_⟩
      rw [hp0, rootUnaryFun_of_nonpos d (x := fun _ ↦ f (z ∘ Fin.castAdd 2)) hfx, zero_mul]
    · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
        liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right] at hf1
      simp only [pI, qI, p₁I, q₁I, Fin.append_left, Fin.append_right] at hq hp1 hp_pos heq
      refine ⟨(finAppend_mem_unitCube_iff.mp hzw).1, hq, ?_⟩
      have hdiv_pow : (z (Fin.natAdd m 0) / z (Fin.natAdd m 1)) ^ (d + 1) =
          f (z ∘ Fin.castAdd 2) := by
        rw [div_pow, div_eq_iff (pow_pos hq (d + 1)).ne']
        have hmul : ((z (Fin.natAdd m 0)) ^ (d + 1) -
            f (z ∘ Fin.castAdd 2) * (z (Fin.natAdd m 1)) ^ (d + 1)) * w 1 = 0 := by
          rw [hf1.2.2] at heq; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hf1.2.1.ne')
      exact (div_eq_iff hq.ne').mp
        (eq_rootUnaryFun_of_pos_pow d (div_pos hp_pos hq) hdiv_pow)
  · rintro ⟨hz, hq, hp⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, heq₁⟩ := exists_fracRep (f (z ∘ Fin.castAdd 2))
    let w : Fin 2 → ℝ := ![p₁, q₁]
    have hzw : Fin.append z w ∈ unitCube ((m + 2) + 2) :=
      finAppend_mem_unitCube_iff.mpr ⟨hz, pair_mem_unitCube hp₁.1 hp₁.2 (by linarith) hq₁.2⟩
    have hbase : Fin.append z w ∈ Base := by
      refine ⟨⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩
      · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
          liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right]
        exact ⟨mapsTo_comp_coord_unitCube σ hzw, hq₁.1, heq₁⟩
      · simpa only [qI, Fin.append_left] using hq
    refine ⟨w, ?_⟩
    by_cases hfx : 0 < f (z ∘ Fin.castAdd 2)
    · have hp₁_pos : 0 < p₁ := heq₁ ▸ mul_pos hfx hq₁.1
      have hp_pos : 0 < z (Fin.natAdd m 0) :=
        hp ▸ mul_pos (rootUnaryFun_pos_of_pos d (x := fun _ ↦ f (z ∘ Fin.castAdd 2)) hfx) hq
      refine Or.inr ⟨hbase, ⟨⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩, ⟨hzw, ?_⟩⟩
      · simpa only [p₁I, Fin.append_right, w, Matrix.cons_val_zero] using hp₁_pos
      · simpa only [pI, Fin.append_left] using hp_pos
      · simp only [pI, qI, p₁I, q₁I, Fin.append_left, Fin.append_right, w,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hp, mul_pow, rootUnaryFun_pow_of_pos d (x := fun _ ↦ f (z ∘ Fin.castAdd 2)) hfx, heq₁]
        ring
    · have hfx_le : f (z ∘ Fin.castAdd 2) ≤ 0 := not_lt.mp hfx
      have hp₁_le : p₁ ≤ 0 := heq₁ ▸ mul_nonpos_of_nonpos_of_nonneg hfx_le hq₁.1.le
      refine Or.inl ⟨hbase, ⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩
      · simp only [p₁I, Fin.append_right, w, Matrix.cons_val_zero]; linarith
      · simp only [pI, Fin.append_left, hp,
          rootUnaryFun_of_nonpos d (x := fun _ ↦ f (z ∘ Fin.castAdd 2)) hfx_le, zero_mul]

private lemma fracGraph_restrictedAnalytic {m k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG : G ∈ restrictedAnalyticFamily k) {g : Fin k → (Fin m → ℝ) → ℝ}
    (hg : ∀ j, IsBoundedSubanalytic (fracGraph (g j))) :
    IsBoundedSubanalytic (fracGraph (fun x ↦ G (fun j ↦ g j x))) := by
  rcases hG with ⟨F, hF, rfl⟩
  let pI : Fin ((m + 2) + k) := Fin.castAdd k (Fin.natAdd m 0)
  let qI : Fin ((m + 2) + k) := Fin.castAdd k (Fin.natAdd m 1)
  let φ : Fin k → (Fin ((m + 2) + k) → ℝ) → (Fin (m + 2) → ℝ) := fun j V ↦
    Fin.append ((V ∘ Fin.castAdd k) ∘ Fin.castAdd 2) ![V (Fin.natAdd (m + 2) j), 1]
  have hφ_an : ∀ j, AnalyticOnNhd ℝ (φ j) (unitCube ((m + 2) + k)) := by
    intro j V hV
    refine analyticAt_pi_iff.mpr fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · have heq : (fun W : Fin ((m + 2) + k) → ℝ ↦ φ j W (Fin.castAdd 2 a)) =
          fun W ↦ W (Fin.castAdd k (Fin.castAdd 2 a)) := by ext W; simp [φ]
      rw [heq]; exact analyticOnNhd_coord (Fin.castAdd k (Fin.castAdd 2 a)) _ V hV
    · match b with
      | ⟨0, _⟩ =>
        have heq : (fun W : Fin ((m + 2) + k) → ℝ ↦ φ j W (Fin.natAdd m ⟨0, by omega⟩)) =
            fun W ↦ W (Fin.natAdd (m + 2) j) := by ext W; simp [φ]
        rw [heq]; exact analyticOnNhd_coord (Fin.natAdd (m + 2) j) _ V hV
      | ⟨1, _⟩ =>
        have heq : (fun W : Fin ((m + 2) + k) → ℝ ↦ φ j W (Fin.natAdd m ⟨1, by omega⟩)) =
            fun _ ↦ (1 : ℝ) := by ext W; simp [φ]
        rw [heq]; exact analyticAt_const
  have hφ_maps : ∀ j, Set.MapsTo (φ j) (unitCube ((m + 2) + k)) (unitCube (m + 2)) := by
    intro j V hV
    have hj := mem_unitCube_iff.mp hV (Fin.natAdd (m + 2) j)
    exact finAppend_mem_unitCube_iff.mpr
      ⟨mapsTo_comp_coord_unitCube (Fin.castAdd 2) (mapsTo_comp_coord_unitCube (Fin.castAdd k) hV),
       pair_mem_unitCube hj.1 hj.2 (by norm_num) (by norm_num)⟩
  let Sin_lift : Set (Fin ((m + 2) + k) → ℝ) :=
    (unitCube ((m + 2) + k) ∩ ⋂ j : Fin k,
      {V | V ∈ unitCube ((m + 2) + k) ∧ φ j V ∈ fracGraph (g j)}) ∩
    ({V | V ∈ unitCube ((m + 2) + k) ∧ 0 < V qI} ∩
      {V | V ∈ unitCube ((m + 2) + k) ∧
        V pI - F (V ∘ Fin.natAdd (m + 2)) * V qI = 0})
  have hF_comp : AnalyticOnNhd ℝ (fun V : Fin ((m + 2) + k) → ℝ ↦ F (V ∘ Fin.natAdd (m + 2)))
      (unitCube ((m + 2) + k)) :=
    hF.comp (analyticOnNhd_comp_coord (Fin.natAdd (m + 2)) _)
      (mapsTo_comp_coord_unitCube (Fin.natAdd (m + 2)))
  have hSin : IsBoundedSubanalytic
      {z : Fin (m + 2) → ℝ | ∃ u : Fin k → ℝ, Fin.append z u ∈ Sin_lift} :=
    ((IsBoundedSubanalytic.iInter_fin fun j ↦
        (hg j).preimage_analytic (hφ_an j) (hφ_maps j)).inter
      ((IsBoundedSubanalytic.pos (analyticOnNhd_coord qI _)).inter
        (IsBoundedSubanalytic.eq_zero
          ((analyticOnNhd_coord pI _).sub (hF_comp.mul (analyticOnNhd_coord qI _)))))).proj_append
  let σ : Fin (m + 2) → Fin ((m + 2) + 2) := liftFracIdx (0 : Fin 2) 1
  let pO : Fin ((m + 2) + 2) := Fin.castAdd 2 (Fin.natAdd m 0)
  let qO : Fin ((m + 2) + 2) := Fin.castAdd 2 (Fin.natAdd m 1)
  let p₁O : Fin ((m + 2) + 2) := Fin.natAdd (m + 2) 0
  let q₁O : Fin ((m + 2) + 2) := Fin.natAdd (m + 2) 1
  let Sout_j : Fin k → Set (Fin (m + 2) → ℝ) := fun j ↦
    {z : Fin (m + 2) → ℝ | ∃ w : Fin 2 → ℝ, Fin.append z w ∈
      ({V | V ∈ unitCube ((m + 2) + 2) ∧ V ∘ σ ∈ fracGraph (g j)} ∩
        ({V | V ∈ unitCube ((m + 2) + 2) ∧ 0 < V qO} ∩
          {V | V ∈ unitCube ((m + 2) + 2) ∧ V pO = 0})) ∩
      ({V | V ∈ unitCube ((m + 2) + 2) ∧ 0 < -V q₁O - V p₁O} ∪
        {V | V ∈ unitCube ((m + 2) + 2) ∧ 0 < V p₁O - V q₁O})}
  have hSout : IsBoundedSubanalytic (⋃ j : Fin k, Sout_j j) :=
    IsBoundedSubanalytic.iUnion_fin fun j ↦
      ((((hg j).preimage_coord σ).inter
        ((IsBoundedSubanalytic.pos (analyticOnNhd_coord qO _)).inter
          (IsBoundedSubanalytic.eq_zero (analyticOnNhd_coord pO _)))).inter
        ((IsBoundedSubanalytic.pos
            ((analyticOnNhd_coord q₁O _).neg.sub (analyticOnNhd_coord p₁O _))).union
          (IsBoundedSubanalytic.pos
            ((analyticOnNhd_coord p₁O _).sub (analyticOnNhd_coord q₁O _))))).proj_append
  refine (hSin.union hSout).of_eq ?_
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, mem_fracGraph_iff]
  constructor
  · rintro (⟨u, ⟨hzu, hfg⟩, ⟨_, hq⟩, ⟨_, heq⟩⟩ | ⟨j, w, ⟨⟨hzw, hgj⟩, ⟨_, hq⟩, ⟨_, hp0⟩⟩, hout⟩)
    · have hz : z ∈ unitCube (m + 2) := (finAppend_mem_unitCube_iff.mp hzu).1
      have hu_cube : u ∈ unitCube k := (finAppend_mem_unitCube_iff.mp hzu).2
      have hu_eq : u = fun j ↦ g j (z ∘ Fin.castAdd 2) := by
        ext j
        have hj := (Set.mem_iInter.mp hfg j).2
        rw [mem_fracGraph_iff] at hj
        have hcomp : φ j (Fin.append z u) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := by
          ext i; simp [φ]
        have h0 : φ j (Fin.append z u) (Fin.natAdd m 0) = u j := by simp [φ]
        have h1 : φ j (Fin.append z u) (Fin.natAdd m 1) = 1 := by simp [φ]
        have hj2 := hj.2.2
        rw [h0, h1, hcomp, mul_one] at hj2
        exact hj2
      simp only [pI, qI, Fin.append_left] at hq heq
      have hcomp_u : Fin.append z u ∘ Fin.natAdd (m + 2) = u := funext (Fin.append_right z u)
      rw [hcomp_u] at heq
      refine ⟨hz, hq, ?_⟩
      rw [← hu_eq, Set.indicator_of_mem hu_cube]
      linarith
    · have hz : z ∈ unitCube (m + 2) := (finAppend_mem_unitCube_iff.mp hzw).1
      have hcomp : (Fin.append z w ∘ Fin.castAdd 2) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := by
        ext i; simp
      rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
        liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right] at hgj
      simp only [pO, qO, Fin.append_left] at hq hp0
      have hnotmem : (fun r ↦ g r (z ∘ Fin.castAdd 2)) ∉ unitCube k := by
        intro hmem
        have hj := mem_unitCube_iff.mp hmem j
        rcases hout with ⟨_, hlt⟩ | ⟨_, hlt⟩
        · simp only [p₁O, q₁O, Fin.append_right] at hlt
          have h1 : -w 1 ≤ g j (z ∘ Fin.castAdd 2) * w 1 := by nlinarith [hj.1, hgj.2.1]
          linarith [hgj.2.2]
        · simp only [p₁O, q₁O, Fin.append_right] at hlt
          have h1 : g j (z ∘ Fin.castAdd 2) * w 1 ≤ w 1 := by nlinarith [hj.2, hgj.2.1]
          linarith [hgj.2.2]
      refine ⟨hz, hq, ?_⟩
      rw [hp0, Set.indicator_of_notMem hnotmem, zero_mul]
  · rintro ⟨hz, hq, hp⟩
    by_cases hmem : (fun j ↦ g j (z ∘ Fin.castAdd 2)) ∈ unitCube k
    · left
      let u : Fin k → ℝ := fun j ↦ g j (z ∘ Fin.castAdd 2)
      have hzu : Fin.append z u ∈ unitCube ((m + 2) + k) :=
        finAppend_mem_unitCube_iff.mpr ⟨hz, hmem⟩
      refine ⟨u, ⟨hzu, Set.mem_iInter.mpr fun j ↦ ⟨hzu, ?_⟩⟩, ⟨hzu, ?_⟩, ⟨hzu, ?_⟩⟩
      · rw [mem_fracGraph_iff]
        have hcomp : φ j (Fin.append z u) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := by
          ext i; simp [φ]
        have h0 : φ j (Fin.append z u) (Fin.natAdd m 0) = u j := by simp [φ]
        have h1 : φ j (Fin.append z u) (Fin.natAdd m 1) = 1 := by simp [φ]
        rw [h0, h1, hcomp, mul_one]
        exact ⟨hφ_maps j hzu, zero_lt_one, rfl⟩
      · simpa only [qI, Fin.append_left] using hq
      · simp only [pI, qI, Fin.append_left,
          show Fin.append z u ∘ Fin.natAdd (m + 2) = u from funext (Fin.append_right z u)]
        rw [hp, Set.indicator_of_mem hmem]
        ring
    · right
      rw [mem_unitCube_iff] at hmem
      push Not at hmem
      rcases hmem with ⟨j, hj⟩
      obtain ⟨p₁, q₁, hp₁, hq₁, heq₁⟩ := exists_fracRep (g j (z ∘ Fin.castAdd 2))
      let w : Fin 2 → ℝ := ![p₁, q₁]
      have hzw : Fin.append z w ∈ unitCube ((m + 2) + 2) :=
        finAppend_mem_unitCube_iff.mpr ⟨hz, pair_mem_unitCube hp₁.1 hp₁.2 (by linarith) hq₁.2⟩
      have hcomp : (Fin.append z w ∘ Fin.castAdd 2) ∘ Fin.castAdd 2 = z ∘ Fin.castAdd 2 := by
        ext i; simp
      have hnotmem : (fun r ↦ g r (z ∘ Fin.castAdd 2)) ∉ unitCube k := by
        intro hm; have hmj := mem_unitCube_iff.mp hm j; exact not_lt.mpr hmj.2 (hj hmj.1)
      refine ⟨j, w, ⟨⟨hzw, ?_⟩, ⟨hzw, ?_⟩, ⟨hzw, ?_⟩⟩, ?_⟩
      · rw [mem_fracGraph_iff, liftFracIdx_castAdd, liftFracIdx_natAdd_zero,
          liftFracIdx_natAdd_one, hcomp, Fin.append_right, Fin.append_right]
        exact ⟨mapsTo_comp_coord_unitCube σ hzw, hq₁.1, heq₁⟩
      · simpa only [qO, Fin.append_left] using hq
      · simp only [pO, Fin.append_left, hp, Set.indicator_of_notMem hnotmem, zero_mul]
      · by_cases hlt : g j (z ∘ Fin.castAdd 2) < -1
        · left
          refine ⟨hzw, ?_⟩
          simp only [p₁O, q₁O, Fin.append_right, w, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [heq₁]; nlinarith [hq₁.1]
        · right
          have hgt : 1 < g j (z ∘ Fin.castAdd 2) := hj (not_lt.mp hlt)
          refine ⟨hzw, ?_⟩
          simp only [p₁O, q₁O, Fin.append_right, w, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [heq₁]; nlinarith [hq₁.1]

/-- **Fractional Graph Unnesting**: every `Real.anStarFamily`-term function has a bounded
subanalytic positive-denominator fractional graph on `Real.unitCube m`. -/
theorem isBoundedSubanalytic_fracGraph_of_isTermFun_anStar {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : IsTermFun anStarFamily f) : IsBoundedSubanalytic (fracGraph f) := by
  induction hf with
  | proj i => exact fracGraph_proj i
  | const c => exact fracGraph_const c
  | add _ _ ih₁ ih₂ => exact fracGraph_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact fracGraph_mul ih₁ ih₂
  | @apply k G hG g _ ih =>
    rcases hG with (hG_an | hG_inv) | hG_root
    · exact fracGraph_restrictedAnalytic hG_an ih
    · cases k with
      | zero => exact False.elim hG_inv
      | succ k =>
        cases k with
        | zero =>
          rcases hG_inv with rfl
          exact fracGraph_inv (ih 0)
        | succ _ => exact False.elim hG_inv
    · cases k with
      | zero => exact False.elim hG_root
      | succ k =>
        cases k with
        | zero =>
          rcases hG_root with ⟨d, rfl⟩
          exact fracGraph_root d (ih 0)
        | succ _ => exact False.elim hG_root

private lemma isBoundedSubanalytic_rel_fracGraph {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : IsBoundedSubanalytic (fracGraph f)) (hg : IsBoundedSubanalytic (fracGraph g))
    (P : ℝ → ℝ → Prop) (C : Set (Fin (m + 4) → ℝ)) (hC : IsBoundedSubanalytic C)
    (hPC : ∀ (x : Fin m → ℝ) (w : Fin 4 → ℝ),
      Fin.append x w ∈ unitCube (m + 4) → 0 < w 1 → 0 < w 3 →
      w 0 = f x * w 1 → w 2 = g x * w 3 → (Fin.append x w ∈ C ↔ P (f x) (g x))) :
    IsBoundedSubanalytic {x | P (f x) (g x) ∧ x ∈ unitCube m} := by
  let σ₁ : Fin (m + 2) → Fin (m + 4) := liftPairIdx (0 : Fin 4) 1
  let σ₂ : Fin (m + 2) → Fin (m + 4) := liftPairIdx (2 : Fin 4) 3
  let Base : Set (Fin (m + 4) → ℝ) :=
    ({z | z ∈ unitCube (m + 4) ∧ z ∘ σ₁ ∈ fracGraph f} ∩
      {z | z ∈ unitCube (m + 4) ∧ z ∘ σ₂ ∈ fracGraph g}) ∩ C
  have hBase : IsBoundedSubanalytic Base :=
    ((hf.preimage_coord σ₁).inter (hg.preimage_coord σ₂)).inter hC
  refine hBase.proj_append.of_eq ?_
  ext x
  simp only [Set.mem_ofPred_eq]
  have hcast : ∀ w : Fin 4 → ℝ, Fin.append x w ∘ Fin.castAdd 4 = x := fun w ↦
    funext (Fin.append_left x w)
  constructor
  · rintro ⟨w, ⟨⟨hxw, hf1⟩, ⟨_, hg1⟩⟩, hwC⟩
    rw [mem_fracGraph_iff, liftPairIdx_castAdd, liftPairIdx_natAdd_zero,
      liftPairIdx_natAdd_one, hcast, Fin.append_right, Fin.append_right] at hf1 hg1
    exact ⟨(hPC x w hxw hf1.2.1 hg1.2.1 hf1.2.2 hg1.2.2).mp hwC,
      (finAppend_mem_unitCube_iff.mp hxw).1⟩
  · rintro ⟨hP, hx⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, heq₁⟩ := exists_fracRep (f x)
    obtain ⟨p₂, q₂, hp₂, hq₂, heq₂⟩ := exists_fracRep (g x)
    let w : Fin 4 → ℝ := ![p₁, q₁, p₂, q₂]
    have hxw : Fin.append x w ∈ unitCube (m + 4) :=
      finAppend_mem_unitCube_iff.mpr
        ⟨hx, quad_mem_unitCube hp₁ ⟨by linarith, hq₁.2⟩ hp₂ ⟨by linarith, hq₂.2⟩⟩
    refine ⟨w, ⟨⟨hxw, ?_⟩, ⟨hxw, ?_⟩⟩, (hPC x w hxw hq₁.1 hq₂.1 heq₁ heq₂).mpr hP⟩
    · rw [mem_fracGraph_iff, liftPairIdx_castAdd, liftPairIdx_natAdd_zero,
        liftPairIdx_natAdd_one, hcast, Fin.append_right, Fin.append_right]
      exact ⟨mapsTo_comp_coord_unitCube σ₁ hxw, hq₁.1, heq₁⟩
    · rw [mem_fracGraph_iff, liftPairIdx_castAdd, liftPairIdx_natAdd_zero,
        liftPairIdx_natAdd_one, hcast, Fin.append_right, Fin.append_right]
      exact ⟨mapsTo_comp_coord_unitCube σ₂ hxw, hq₂.1, heq₂⟩

/-- **Fractional Unnesting for QF-Definable Sets**: for every quantifier-free definable subset
`S ⊆ ℝ^m` in `Real.anStarFamily`, both `S ∩ [-1, 1]^m` and `Sᶜ ∩ [-1, 1]^m` are bounded
subanalytic. -/
theorem isBoundedSubanalytic_inter_unitCube_of_isQFDefinableIn_anStar {m : ℕ}
    {S : Set (Fin m → ℝ)} (hS : IsQFDefinableIn anStarFamily S) :
    IsBoundedSubanalytic (S ∩ unitCube m) ∧ IsBoundedSubanalytic (Sᶜ ∩ unitCube m) := by
  induction hS with
  | sublevel hf hg =>
    have hfg := isBoundedSubanalytic_fracGraph_of_isTermFun_anStar hf
    have hgg := isBoundedSubanalytic_fracGraph_of_isTermFun_anStar hg
    let p₁I : Fin (m + 4) := Fin.natAdd m 0
    let q₁I : Fin (m + 4) := Fin.natAdd m 1
    let p₂I : Fin (m + 4) := Fin.natAdd m 2
    let q₂I : Fin (m + 4) := Fin.natAdd m 3
    constructor
    · refine (isBoundedSubanalytic_rel_fracGraph hfg hgg (· ≤ ·)
        {z | z ∈ unitCube (m + 4) ∧ 0 ≤ z p₂I * z q₁I - z p₁I * z q₂I}
        (IsBoundedSubanalytic.nonneg
          (((analyticOnNhd_coord p₂I _).mul (analyticOnNhd_coord q₁I _)).sub
            ((analyticOnNhd_coord p₁I _).mul (analyticOnNhd_coord q₂I _))))
        fun x w hxw hq1 hq2 hp1 hp2 ↦ ?_).of_eq (by ext x; rfl)
      simp only [Set.mem_ofPred_eq, p₁I, q₁I, p₂I, q₂I, Fin.append_right, hxw, true_and, hp1, hp2]
      have hq12 : 0 < w 1 * w 3 := mul_pos hq1 hq2
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · refine (isBoundedSubanalytic_rel_fracGraph hfg hgg (fun a b ↦ b < a)
        {z | z ∈ unitCube (m + 4) ∧ 0 < z p₁I * z q₂I - z p₂I * z q₁I}
        (IsBoundedSubanalytic.pos
          (((analyticOnNhd_coord p₁I _).mul (analyticOnNhd_coord q₂I _)).sub
            ((analyticOnNhd_coord p₂I _).mul (analyticOnNhd_coord q₁I _))))
        fun x w hxw hq1 hq2 hp1 hp2 ↦ ?_).of_eq
          (by ext x; simp [basicSublevelSet_def])
      simp only [Set.mem_ofPred_eq, p₁I, q₁I, p₂I, q₂I, Fin.append_right, hxw, true_and, hp1, hp2]
      have hq12 : 0 < w 1 * w 3 := mul_pos hq1 hq2
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  | empty =>
    exact ⟨(IsBoundedSubanalytic.empty m).of_eq (by ext; simp),
      (IsBoundedSubanalytic.of_unitCube m).of_eq (by ext; simp)⟩
  | univ =>
    exact ⟨(IsBoundedSubanalytic.of_unitCube m).of_eq (by ext; simp),
      (IsBoundedSubanalytic.empty m).of_eq (by ext; simp)⟩
  | compl _ ih => exact ⟨ih.2, ih.1.of_eq (by rw [compl_compl])⟩
  | union _ _ ih₁ ih₂ =>
    exact ⟨(ih₁.1.union ih₂.1).of_eq (by ext; simp; tauto),
      (ih₁.2.inter ih₂.2).of_eq (by ext; simp; tauto)⟩
  | inter _ _ ih₁ ih₂ =>
    exact ⟨(ih₁.1.inter ih₂.1).of_eq (by ext; simp; tauto),
      (ih₁.2.union ih₂.2).of_eq (by ext; simp; tauto)⟩

/-! ### 5. Projection and Piecewise Term-Witness Reductions to Basic Analytic Units -/

/-- Every coordinate-inverted unit-cube slice of a 1-variable projection of a QF-definable set
in `Real.anStarFamily` is bounded subanalytic. -/
theorem isBoundedSubanalytic_coordInv_proj_snoc {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsQFDefinableIn anStarFamily S) (εx : Fin m → Bool) :
    IsBoundedSubanalytic
      ((coordInv εx ⁻¹' {x : Fin m → ℝ | ∃ y : ℝ, Fin.snoc x y ∈ S}) ∩ unitCube m) := by
  let slice : Bool → Set (Fin (m + 1) → ℝ) := fun εy ↦
    (coordInv (Fin.snoc εx εy) ⁻¹' S) ∩ unitCube (m + 1)
  have hslice : ∀ εy : Bool, IsBoundedSubanalytic (slice εy) := fun εy ↦
    (isBoundedSubanalytic_inter_unitCube_of_isQFDefinableIn_anStar
      (hS.preimage_termVec fun i ↦
        (isTermFun_coordInv_anInv (Fin.snoc εx εy) i).mono anInvFamily_subset_anStarFamily)).1
  have hproj : ∀ εy : Bool,
      IsBoundedSubanalytic {x : Fin m → ℝ | ∃ w : Fin 1 → ℝ, Fin.append x w ∈ slice εy} :=
    fun εy ↦ (hslice εy).proj_append
  refine ((hproj false).union (hproj true)).of_eq ?_
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, slice]
  constructor
  · rintro (⟨w, hmem, hcube⟩ | ⟨w, hmem, hcube⟩)
    · have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      have hxw := finAppend_mem_unitCube_iff.mp hcube
      rw [hw, ← finSnoc_eq_finAppend, coordInv_snoc] at hmem
      exact ⟨⟨w 0, by simpa only [Bool.false_eq_true, ↓reduceIte] using hmem⟩, hxw.1⟩
    · have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      have hxw := finAppend_mem_unitCube_iff.mp hcube
      rw [hw, ← finSnoc_eq_finAppend, coordInv_snoc] at hmem
      exact ⟨⟨(w 0)⁻¹, by simpa only [↓reduceIte] using hmem⟩, hxw.1⟩
  · rintro ⟨⟨y, hyS⟩, hx⟩
    by_cases hy : y < -1 ∨ 1 < y
    · right
      refine ⟨![y⁻¹], ?_, ?_⟩
      · rw [← finSnoc_eq_finAppend, coordInv_snoc]
        simpa only [↓reduceIte, inv_inv] using hyS
      · rw [← finSnoc_eq_finAppend, finSnoc_mem_unitCube_iff]
        refine ⟨hx, ?_⟩
        rcases hy with hneg | hpos
        · have hinv : (-y)⁻¹ ≤ 1 := by
            simpa using inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ -y)
          rw [inv_neg] at hinv
          have hyinv : y⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
          exact ⟨by linarith, by linarith⟩
        · have hyinv : 0 < y⁻¹ := inv_pos.mpr (by linarith)
          exact ⟨by linarith, by simpa using inv_anti₀ zero_lt_one hpos.le⟩
    · left
      push Not at hy
      refine ⟨![y], ?_, ?_⟩
      · rw [← finSnoc_eq_finAppend, coordInv_snoc]
        simpa only [Bool.false_eq_true, ↓reduceIte] using hyS
      · rw [← finSnoc_eq_finAppend, finSnoc_mem_unitCube_iff]
        exact ⟨hx, hy.1, hy.2⟩

/-- **Piecewise Term-Witness Reduction**: if every basic analytic unit `B ⊆ unitCube (m + k)`
admits finitely many `Real.anStarFamily`-term tuples selecting a fiber point over `unitCube m`,
then every quantifier-free definable `S ⊆ ℝ^{m+1}` in `Real.anStarFamily` admits finitely many
`Real.anStarFamily`-term functions witnessing `∃ y, Fin.snoc x y ∈ S` globally on `ℝ^m`. -/
theorem exists_isTermFun_witness_of_basicAnalytic
    (hBasic : ∀ (m k : ℕ) (B : Set (Fin (m + k) → ℝ)), IsBasicAnalyticUnit B →
      ∃ (N : ℕ) (τ : Fin N → Fin k → (Fin m → ℝ) → ℝ),
        (∀ i j, IsTermFun anStarFamily (τ i j)) ∧
        ∀ x ∈ unitCube m, (∃ y : Fin k → ℝ, Fin.append x y ∈ B) →
          ∃ i, Fin.append x (fun j ↦ τ i j x) ∈ B)
    {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} (hS : IsQFDefinableIn anStarFamily S) :
    ∃ (N : ℕ) (t : Fin N → (Fin m → ℝ) → ℝ),
      (∀ i, IsTermFun anStarFamily (t i)) ∧
      ∀ x : Fin m → ℝ, (∃ y : ℝ, Fin.snoc x y ∈ S) → ∃ i, Fin.snoc x (t i x) ∈ S := by
  have hSlice : ∀ ε : Fin (m + 1) → Bool,
      ∃ (M : ℕ) (s : Fin M → (Fin m → ℝ) → ℝ),
        (∀ i, IsTermFun anStarFamily (s i)) ∧
        ∀ u ∈ unitCube m,
          (∃ v : ℝ, Fin.snoc u v ∈ (coordInv ε ⁻¹' S) ∩ unitCube (m + 1)) →
            ∃ i, Fin.snoc u (s i u) ∈ (coordInv ε ⁻¹' S) ∩ unitCube (m + 1) := by
    intro ε
    have hSub : IsBoundedSubanalytic ((coordInv ε ⁻¹' S) ∩ unitCube (m + 1)) :=
      (isBoundedSubanalytic_inter_unitCube_of_isQFDefinableIn_anStar
        (hS.preimage_termVec fun i ↦
          (isTermFun_coordInv_anInv ε i).mono anInvFamily_subset_anStarFamily)).1
    rcases hSub with ⟨N₀, k, B, hB, hEq⟩
    let e : Fin ((m + 1) + k) ≃ Fin (m + (1 + k)) := finCongr (Nat.add_assoc m 1 k)
    let B' : Fin N₀ → Set (Fin (m + (1 + k)) → ℝ) := fun i ↦
      {z | z ∈ unitCube (m + (1 + k)) ∧ z ∘ e ∈ B i}
    choose M τ hτ_term hτ_wit using fun i : Fin N₀ ↦
      hBasic m (1 + k) (B' i) ((hB i).preimage_coord e)
    let ι := Σ i : Fin N₀, Fin (M i)
    have hfin : Fintype ι := inferInstance
    let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, fun idx ↦ τ (eqv idx).1 (eqv idx).2 0,
      fun idx ↦ hτ_term (eqv idx).1 (eqv idx).2 0, fun u hu ⟨v, hv⟩ ↦ ?_⟩
    rw [hEq] at hv
    rcases Set.mem_iUnion.mp hv with ⟨i, w, hBw⟩
    have hxy := finAppend_mem_unitCube_iff.mp ((hB i).subset_unitCube hBw)
    have huv := finSnoc_mem_unitCube_iff.mp hxy.1
    let y : Fin (1 + k) → ℝ := Fin.append ![v] w
    have hy_cube : y ∈ unitCube (1 + k) := by
      refine finAppend_mem_unitCube_iff.mpr ⟨?_, hxy.2⟩
      rw [mem_unitCube_iff]; intro a; fin_cases a; exact huv.2
    have hcomp : Fin.append u y ∘ e = Fin.append (Fin.snoc u v) w := by
      ext r
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a
        · have he : e (Fin.castAdd k (Fin.last m)) = Fin.natAdd m (Fin.castAdd k (0 : Fin 1)) := by
            ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left, Fin.append_right, Fin.snoc_last, y,
            Matrix.cons_val_zero]
        · have he : e (Fin.castAdd k c.castSucc) = Fin.castAdd (1 + k) c := by ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left, Fin.snoc_castSucc]
      · have he : e (Fin.natAdd (m + 1) b) = Fin.natAdd m (Fin.natAdd 1 b) := by
          ext; simp [e, Nat.add_assoc]
        simp only [Function.comp_apply, he, Fin.append_right, y]
    obtain ⟨j, hj⟩ := hτ_wit i u hu
      ⟨y, finAppend_mem_unitCube_iff.mpr ⟨hu, hy_cube⟩, hcomp.symm ▸ hBw⟩
    let v' : ℝ := τ i j 0 u
    let w' : Fin k → ℝ := fun r ↦ τ i j (Fin.natAdd 1 r) u
    have hcomp' : Fin.append u (fun r ↦ τ i j r u) ∘ e = Fin.append (Fin.snoc u v') w' := by
      ext r
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a
        · have he : e (Fin.castAdd k (Fin.last m)) = Fin.natAdd m 0 := by ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left, Fin.append_right, Fin.snoc_last, v']
        · have he : e (Fin.castAdd k c.castSucc) = Fin.castAdd (1 + k) c := by ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left, Fin.snoc_castSucc]
      · have he : e (Fin.natAdd (m + 1) b) = Fin.natAdd m (Fin.natAdd 1 b) := by
          ext; simp [e, Nat.add_assoc]
        simp only [Function.comp_apply, he, Fin.append_right, w']
    refine ⟨eqv.symm ⟨i, j⟩, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply, hEq]
    exact Set.mem_iUnion.mpr ⟨i, w', hcomp' ▸ hj.2⟩
  choose M s hs_term hs_wit using hSlice
  let ι := Σ ε : Fin (m + 1) → Bool, Fin (M ε)
  have hfin : Fintype ι := inferInstance
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let t : Fin (Fintype.card ι) → (Fin m → ℝ) → ℝ := fun idx x ↦
    let ε := (eqv idx).1
    let v := s ε (eqv idx).2 (coordInv (fun r ↦ ε r.castSucc) x)
    if ε (Fin.last m) then v⁻¹ else v
  refine ⟨Fintype.card ι, t, fun idx ↦ ?_, fun x ⟨y, hyS⟩ ↦ ?_⟩
  · dsimp only [t]
    have hv : IsTermFun anStarFamily
        (fun x ↦ s (eqv idx).1 (eqv idx).2 (coordInv (fun r ↦ (eqv idx).1 r.castSucc) x)) :=
      (hs_term (eqv idx).1 (eqv idx).2).comp_vec fun r ↦
        (isTermFun_coordInv_anInv (fun a ↦ (eqv idx).1 a.castSucc) r).mono
          anInvFamily_subset_anStarFamily
    cases (eqv idx).1 (Fin.last m)
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hv
    · simpa only [↓reduceIte] using hv.inv_anStar
  · obtain ⟨ε, hε⟩ := exists_mem_coordInvRegion (Fin.snoc x y)
    have hcube := coordInv_mem_unitCube_of_mem_region hε
    let εx : Fin m → Bool := fun r ↦ ε r.castSucc
    let εy : Bool := ε (Fin.last m)
    have hε_eq : ε = Fin.snoc εx εy := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [εx, εy]
    have hinv_snoc : coordInv ε (Fin.snoc x y) =
        Fin.snoc (coordInv εx x) (if εy then y⁻¹ else y) := by
      rw [hε_eq, coordInv_snoc]
    have hu : coordInv εx x ∈ unitCube m := by
      rw [hinv_snoc, finSnoc_mem_unitCube_iff] at hcube; exact hcube.1
    have hmem : Fin.snoc (coordInv εx x) (if εy then y⁻¹ else y) ∈
        (coordInv ε ⁻¹' S) ∩ unitCube (m + 1) := by
      rw [← hinv_snoc]
      exact ⟨by simpa only [Set.mem_preimage, coordInv_involutive] using hyS, hcube⟩
    obtain ⟨j, hj⟩ := hs_wit ε (coordInv εx x) hu ⟨_, hmem⟩
    refine ⟨eqv.symm ⟨ε, j⟩, ?_⟩
    have hjS : coordInv (Fin.snoc εx εy) (Fin.snoc (coordInv εx x) (s ε j (coordInv εx x))) ∈ S :=
      by rw [← hε_eq]; exact hj.1
    rw [coordInv_snoc, coordInv_involutive] at hjS
    have hteq : t (eqv.symm ⟨ε, j⟩) x =
        if εy then (s ε j (coordInv εx x))⁻¹ else s ε j (coordInv εx x) := by
      dsimp only [t]; rw [Equiv.apply_symm_apply]
    rwa [hteq]

end Real

namespace FirstOrder.Language

/-! ### 6. General Quantifier-Elimination Bridge from 1-Variable Projections -/

/-- **Quantifier Elimination from 1-Variable QF Projections**: if quantifier-free definable sets
in a function family `F` are closed under 1-variable projections, then `realExpansionTheory F`
admits full quantifier elimination. -/
theorem hasQuantifierElimination_realExpansionTheory_of_proj_snoc {F : Real.FunctionFamily}
    (hProj : ∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)),
      IsQFDefinableIn F S →
        IsQFDefinableIn F {x : Fin n → ℝ | ∃ y : ℝ, Fin.snoc x y ∈ S}) :
    (realExpansionTheory F).HasQuantifierElimination := by
  have hAll : ∀ {n : ℕ} {S : Set (Fin (n + 1) → ℝ)},
      IsQFDefinableIn F S →
        IsQFDefinableIn F {x : Fin n → ℝ | ∀ y : ℝ, Fin.snoc x y ∈ S} := fun hS ↦
    (hProj _ _ hS.compl).compl.of_eq (by ext x; simp)
  rw [realExpansionTheory_def, ← Structure.hasQuantifierElimination_iff_completeTheory,
    Structure.hasQuantifierElimination_iff_fin]
  intro k n φ
  let φ' : (realExpansion F).BoundedFormula Empty (k + n) :=
    φ.relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k))
  let S : Set (Fin (k + n) → ℝ) := {z | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  have hS_eq : {z : Fin (k + n) → ℝ | φ'.Realize Empty.elim z} = S := by
    ext z
    simp only [Set.mem_ofPred_eq, φ', S, BoundedFormula.realize_relabel]
    rfl
  have hQF : IsQFDefinableIn F S := hS_eq ▸
    of_boundedFormula_realExpansion (fun h ↦ h) (fun h ↦ h.compl)
      (fun h₁ h₂ ↦ h₁.union h₂) (fun h ↦ hAll h) φ'
  obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hQF)
  let g : Fin (k + n) → Fin k ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  let ψ : (realExpansion F).BoundedFormula (Fin k) n :=
    (BoundedFormula.relabel g ψ₀).castLE (Nat.add_zero n).le
  refine ⟨ψ, (BoundedFormula.IsQF.relabel hψ₀ g).castLE, fun v xs ↦ ?_⟩
  have hmem : Fin.append v xs ∈ S ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq (Fin.append v xs)
  have hS_app : Fin.append v xs ∈ S ↔ φ.Realize v xs := by
    change φ.Realize (Fin.append v xs ∘ Fin.castAdd n) (Fin.append v xs ∘ Fin.natAdd k) ↔ _
    rw [show Fin.append v xs ∘ Fin.castAdd n = v from funext (Fin.append_left v xs),
      show Fin.append v xs ∘ Fin.natAdd k = xs from funext (Fin.append_right v xs)]
  have hrel : ψ.Realize v xs ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    dsimp only [ψ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      Formula.Realize, show (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ g) =
        Fin.append v xs from by
          ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [g] ]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  exact hS_app.symm.trans (hmem.trans hrel.symm)

end FirstOrder.Language
