/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RolleFiniteness

import Mathlib.Topology.Separation.Regular

/-!
# Closed Cube, Hausdorff Convergence, Blaschke Selection, and Upper Semicontinuity

This module develops sequential Hausdorff convergence on `Real.closedCube n = [-1, 1]^n`, proves
the Blaschke selection theorem on `closedCube n`, and proves upper semicontinuity of uniform
connected-component bounds (`HasBoundedComponents N`) under Hausdorff convergence to compact sets.

## Main declarations

* `Real.closedCube`: the compact unit cube `[-1, 1]^n ⊆ Fin n → ℝ`.
* `Real.HausdorffLimit`: sequential convergence in Hausdorff distance (with `∅` converging only to
  `∅`).
* `Real.blaschke_selection`: Blaschke selection theorem on `closedCube n`.
* `Real.hasBoundedComponents_of_hausdorffLimit`: upper semicontinuity of `HasBoundedComponents N`
  under Hausdorff convergence to a compact set.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-! ### 1. The Closed Cube `[-1, 1]^n` and Hausdorff Convergence -/

/-- The compact closed unit cube `[-1, 1]^n ⊆ Fin n → ℝ`. -/
def closedCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1

@[simp]
lemma mem_closedCube {n : ℕ} {x : Fin n → ℝ} :
    x ∈ closedCube n ↔ ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1 := by
  simp [closedCube, Pi.le_def, forall_and]

theorem isCompact_closedCube (n : ℕ) : IsCompact (closedCube n) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem isClosed_closedCube (n : ℕ) : IsClosed (closedCube n) :=
  (isCompact_closedCube n).isClosed

theorem unitCube_subset_closedCube (n : ℕ) : OMinimalStructure.unitCube n ⊆ closedCube n := by
  intro x hx
  rw [mem_closedCube]
  intro i
  have hi := hx i (Set.mem_univ i)
  exact ⟨hi.1.le, hi.2.le⟩

theorem squashPi_mem_closedCube {n : ℕ} (x : Fin n → ℝ) :
    OMinimalStructure.squashPi x ∈ closedCube n :=
  unitCube_subset_closedCube n (OMinimalStructure.squashPi_mem_unitCube x)

theorem dist_le_two_of_mem_closedCube {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ closedCube n) (hy : y ∈ closedCube n) : dist x y ≤ 2 := by
  rw [dist_pi_le_iff (by norm_num)]
  intro i
  rw [Real.dist_eq, abs_le]
  have hxi := (mem_closedCube.mp hx) i
  have hyi := (mem_closedCube.mp hy) i
  constructor <;> linarith

theorem isDefinable_closedCube (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinable (closedCube n) := by
  simpa [closedCube] using D.isDefinable_pi_Icc (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ ↦ 1)

theorem dist_splitLeft_le {p q : ℕ} (z₁ z₂ : Fin (p + q) → ℝ) :
    dist (OMinimalStructure.splitLeft (p := p) (n := q) z₁)
      (OMinimalStructure.splitLeft (p := p) (n := q) z₂) ≤ dist z₁ z₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist z₁ z₂ (Fin.castAdd q i)

theorem dist_splitRight_le {p q : ℕ} (z₁ z₂ : Fin (p + q) → ℝ) :
    dist (OMinimalStructure.splitRight (p := p) (n := q) z₁)
      (OMinimalStructure.splitRight (p := p) (n := q) z₂) ≤ dist z₁ z₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist z₁ z₂ (Fin.natAdd p i)

theorem dist_init_le {n : ℕ} (z₁ z₂ : Fin (n + 1) → ℝ) :
    dist (Fin.init z₁) (Fin.init z₂) ≤ dist z₁ z₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist z₁ z₂ i.castSucc

theorem dist_append_le_max {p q : ℕ} (x₁ x₂ : Fin p → ℝ) (y₁ y₂ : Fin q → ℝ) :
    dist (Fin.append x₁ y₁) (Fin.append x₂ y₂) ≤ max (dist x₁ x₂) (dist y₁ y₂) := by
  rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
  intro i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left, Fin.append_left]
    exact (dist_le_pi_dist x₁ x₂ a).trans (le_max_left _ _)
  · rw [Fin.append_right, Fin.append_right]
    exact (dist_le_pi_dist y₁ y₂ b).trans (le_max_right _ _)

theorem dist_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (x y : Fin n → ℝ) :
    dist (x ∘ σ) (y ∘ σ) = dist x y := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro i; exact dist_le_pi_dist x y (σ i)
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    have h := dist_le_pi_dist (x ∘ σ) (y ∘ σ) (σ.symm j)
    simpa [Function.comp_apply] using h

/-- Sequential convergence in Hausdorff distance: for every `ε > 0`, eventually every point of
`K m` is within `< ε` of `A` and every point of `A` is within `< ε` of `K m`. Note that `K m`
converges to `∅` if and only if `K m = ∅` for all sufficiently large `m`. -/
def HausdorffLimit {E : Type*} [PseudoMetricSpace E] (K : ℕ → Set E) (A : Set E) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
    (∀ x ∈ K m, ∃ y ∈ A, dist x y < ε) ∧ (∀ y ∈ A, ∃ x ∈ K m, dist x y < ε)

lemma hausdorffLimit_iff {E : Type*} [PseudoMetricSpace E] {K : ℕ → Set E} {A : Set E} :
    HausdorffLimit K A ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
        (∀ x ∈ K m, ∃ y ∈ A, dist x y < ε) ∧ (∀ y ∈ A, ∃ x ∈ K m, dist x y < ε) := Iff.rfl

theorem HausdorffLimit.const {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    HausdorffLimit (fun _ ↦ A) A := fun ε hε ↦
  ⟨0, fun _ _ ↦ ⟨fun x hx ↦ ⟨x, hx, by simpa using hε⟩, fun y hy ↦ ⟨y, hy, by simpa using hε⟩⟩⟩

theorem HausdorffLimit.const_closure {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    HausdorffLimit (fun _ ↦ A) (closure A) := by
  intro ε hε
  refine ⟨0, fun _ _ ↦ ⟨fun x hx ↦ ⟨x, subset_closure hx, by simpa using hε⟩, fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hxA, hxy⟩ := Metric.mem_closure_iff.mp hy ε hε
  exact ⟨x, hxA, by rwa [dist_comm]⟩

theorem HausdorffLimit.comp_strictMono {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} {A : Set E} {φ : ℕ → ℕ}
    (h : HausdorffLimit K A) (hφ : StrictMono φ) :
    HausdorffLimit (K ∘ φ) A := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun m hm ↦ hN (φ m) (hm.trans (hφ.id_le m))⟩

theorem HausdorffLimit.eventually_eq_empty_iff {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} :
    HausdorffLimit K ∅ ↔ ∃ N : ℕ, ∀ m ≥ N, K m = ∅ := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 1 zero_lt_one
    refine ⟨N, fun m hm ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    obtain ⟨_, hy, _⟩ := (hN m hm).1 x hx
    exact hy
  · rintro ⟨N, hN⟩ ε _
    exact ⟨N, fun m hm ↦ ⟨fun x hx ↦ by rw [hN m hm] at hx; exact hx.elim, fun _ hy ↦ hy.elim⟩⟩

theorem HausdorffLimit.eventually_nonempty {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} {A : Set E} (h : HausdorffLimit K A) (hA : A.Nonempty) :
    ∃ N : ℕ, ∀ m ≥ N, (K m).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  obtain ⟨N, hN⟩ := h 1 zero_lt_one
  exact ⟨N, fun m hm ↦ let ⟨x, hx, _⟩ := (hN m hm).2 y hy; ⟨x, hx⟩⟩

theorem HausdorffLimit.union {E : Type*} [PseudoMetricSpace E]
    {K₁ K₂ : ℕ → Set E} {A₁ A₂ : Set E}
    (h₁ : HausdorffLimit K₁ A₁) (h₂ : HausdorffLimit K₂ A₂) :
    HausdorffLimit (fun m ↦ K₁ m ∪ K₂ m) (A₁ ∪ A₂) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  refine ⟨max N₁ N₂, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro x (hx₁ | hx₂)
    · obtain ⟨y, hy, hd⟩ := (hN₁ m (le_of_max_le_left hm)).1 x hx₁
      exact ⟨y, Or.inl hy, hd⟩
    · obtain ⟨y, hy, hd⟩ := (hN₂ m (le_of_max_le_right hm)).1 x hx₂
      exact ⟨y, Or.inr hy, hd⟩
  · rintro y (hy₁ | hy₂)
    · obtain ⟨x, hx, hd⟩ := (hN₁ m (le_of_max_le_left hm)).2 y hy₁
      exact ⟨x, Or.inl hx, hd⟩
    · obtain ⟨x, hx, hd⟩ := (hN₂ m (le_of_max_le_right hm)).2 y hy₂
      exact ⟨x, Or.inr hx, hd⟩

theorem HausdorffLimit.image_one_lipschitz {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : ℕ → Set E} {A : Set E} {f : E → F}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (h : HausdorffLimit K A) :
    HausdorffLimit (fun m ↦ f '' K m) (f '' A) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := (hN m hm).1 x hx
    exact ⟨f y, ⟨y, hy, rfl⟩, (hf x y).trans_lt hd⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hd⟩ := (hN m hm).2 y hy
    exact ⟨f x, ⟨x, hx, rfl⟩, (hf x y).trans_lt hd⟩

theorem HausdorffLimit.prod_append {n₁ n₂ : ℕ}
    {K₁ : ℕ → Set (Fin n₁ → ℝ)} {K₂ : ℕ → Set (Fin n₂ → ℝ)}
    {A₁ : Set (Fin n₁ → ℝ)} {A₂ : Set (Fin n₂ → ℝ)}
    (h₁ : HausdorffLimit K₁ A₁) (h₂ : HausdorffLimit K₂ A₂) :
    HausdorffLimit
      (fun m ↦ {z : Fin (n₁ + n₂) → ℝ |
        OMinimalStructure.splitLeft z ∈ K₁ m ∧ OMinimalStructure.splitRight z ∈ K₂ m})
      {z : Fin (n₁ + n₂) → ℝ |
        OMinimalStructure.splitLeft z ∈ A₁ ∧ OMinimalStructure.splitRight z ∈ A₂} := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  refine ⟨max N₁ N₂, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro z ⟨hz₁, hz₂⟩
    obtain ⟨y₁, hy₁, hd₁⟩ := (hN₁ m (le_of_max_le_left hm)).1 _ hz₁
    obtain ⟨y₂, hy₂, hd₂⟩ := (hN₂ m (le_of_max_le_right hm)).1 _ hz₂
    refine ⟨Fin.append y₁ y₂, by simp [hy₁, hy₂], ?_⟩
    rw [← OMinimalStructure.append_splitLeft_splitRight z]
    exact (dist_append_le_max _ _ _ _).trans_lt (max_lt hd₁ hd₂)
  · rintro z ⟨hz₁, hz₂⟩
    obtain ⟨x₁, hx₁, hd₁⟩ := (hN₁ m (le_of_max_le_left hm)).2 _ hz₁
    obtain ⟨x₂, hx₂, hd₂⟩ := (hN₂ m (le_of_max_le_right hm)).2 _ hz₂
    refine ⟨Fin.append x₁ x₂, by simp [hx₁, hx₂], ?_⟩
    rw [← OMinimalStructure.append_splitLeft_splitRight z]
    exact (dist_append_le_max _ _ _ _).trans_lt (max_lt hd₁ hd₂)

theorem HausdorffLimit.subset_of_isClosed {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} {A C : Set E} (hC : IsClosed C) (hsub : ∀ m, K m ⊆ C)
    (hlim : HausdorffLimit K A) : A ⊆ C := by
  intro y hy
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  obtain ⟨x, hx, hd⟩ := (hN N le_rfl).2 y hy
  exact ⟨x, hsub N hx, by rwa [dist_comm]⟩

theorem HausdorffLimit.unique {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hlA : HausdorffLimit K A) (hlB : HausdorffLimit K B) : A = B := by
  ext x
  constructor
  · intro hx
    rw [← hB.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlA (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hlB (ε / 2) (half_pos hε)
    let m := max N₁ N₂
    obtain ⟨z, hz, hzx⟩ := (hN₁ m (le_max_left _ _)).2 x hx
    obtain ⟨y, hy, hzy⟩ := (hN₂ m (le_max_right _ _)).1 z hz
    refine ⟨y, hy, ?_⟩
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) hzy
      _ = ε := add_halves ε
  · intro hx
    rw [← hA.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlB (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hlA (ε / 2) (half_pos hε)
    let m := max N₁ N₂
    obtain ⟨z, hz, hzx⟩ := (hN₁ m (le_max_left _ _)).2 x hx
    obtain ⟨y, hy, hzy⟩ := (hN₂ m (le_max_right _ _)).1 z hz
    refine ⟨y, hy, ?_⟩
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) hzy
      _ = ε := add_halves ε

/-! ### 2. Blaschke Selection Theorem on `closedCube n` -/

private lemma exists_diag_subseq_tendsto {f : ℕ → ℕ → ℝ}
    (hbdd : ∀ k, ∃ a b : ℝ, ∀ m, f k m ∈ Set.Icc a b) :
    ∃ (φ : ℕ → ℕ) (l : ℕ → ℝ), StrictMono φ ∧ ∀ k, Tendsto (fun m ↦ f k (φ m)) atTop (𝓝 (l k)) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (c : ℝ), StrictMono τ ∧
        Tendsto (fun m ↦ f k (ψ (τ m))) atTop (𝓝 c) := by
    intro k ψ _
    obtain ⟨a, b, hab⟩ := hbdd k
    obtain ⟨c, -, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun m ↦ hab (ψ m))
    exact ⟨τ, c, hτ, hlim⟩
  choose τ c hτ hlim using hstep
  let S : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      ⟨prev.val ∘ τ k prev.val prev.property, prev.property.comp (hτ k prev.val prev.property)⟩
  let φ : ℕ → ℕ := fun m ↦ (S (m + 1)).val m
  have hS_step : ∀ k, (S (k + 1)).val = (S k).val ∘ τ k (S k).val (S k).property := fun _ ↦ rfl
  have hS_sub : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∃ η : ℕ →
      ℕ, StrictMono η ∧ (S k₂).val = (S k₁).val ∘ η := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨η, hη, hEq⟩ := ih
      refine ⟨η ∘ τ m (S m).val (S m).property, hη.comp (hτ m (S m).val (S m).property), ?_⟩
      funext x
      exact congrFun hEq (τ m (S m).val (S m).property x)
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change (S (m + 1)).val m < (S (m + 1)).val (τ (m + 1) (S (m + 1)).val (S (m +
        1)).property (m + 1))
    exact (S (m + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self m)
      ((hτ (m + 1) (S (m + 1)).val (S (m + 1)).property).id_le (m + 1)))
  refine ⟨φ, fun k ↦ c k (S k).val (S k).property, hφ_strict, fun k ↦ ?_⟩
  have hk_lim : Tendsto (fun m ↦ f k ((S (k +
      1)).val m)) atTop (𝓝 (c k (S k).val (S k).property)) :=
    hlim k (S k).val (S k).property
  have htail : ∀ m ≥ k, ∃ r ≥ m, φ m = (S (k + 1)).val r := by
    intro m hm
    obtain ⟨η, hη, hEq⟩ := hS_sub (Nat.succ_le_succ hm)
    exact ⟨η m, hη.id_le m, congrFun hEq m⟩
  rw [Metric.tendsto_atTop] at hk_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hk_lim ε hε
  refine ⟨max k N, fun m hm ↦ ?_⟩
  obtain ⟨r, hrm, hφm⟩ := htail m (le_of_max_le_left hm)
  rw [hφm]
  exact hN r ((le_of_max_le_right hm).trans hrm)

/-- **Blaschke Selection Theorem** on `closedCube n`: every sequence of subsets of `closedCube n`
has a subsequence converging in Hausdorff distance to a closed subset of `closedCube n`. -/
theorem blaschke_selection {n : ℕ} (K : ℕ → Set (Fin n → ℝ))
    (hsub : ∀ m, K m ⊆ closedCube n) :
    ∃ (φ : ℕ → ℕ) (A : Set (Fin n → ℝ)),
      StrictMono φ ∧ A ⊆ closedCube n ∧ IsClosed A ∧ HausdorffLimit (K ∘ φ) A := by
  by_cases hinf : {m : ℕ | K m = ∅}.Infinite
  · have hnext : ∀ r : ℕ, ∃ m > r, K m = ∅ := fun r ↦ by
      obtain ⟨m, hm, hgt⟩ := hinf.exists_gt r
      exact ⟨m, hgt, hm⟩
    choose nxt hnxt_gt hnxt_eq using hnext
    obtain ⟨m₀, hm₀⟩ := hinf.nonempty
    let φ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ nxt prev
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k)
    have hφ_eq : ∀ k, K (φ k) = ∅ := fun k ↦ by
      cases k with
      | zero => exact hm₀
      | succ k => exact hnxt_eq (φ k)
    refine ⟨φ, ∅, hφ, Set.empty_subset _, isClosed_empty, ?_⟩
    rw [HausdorffLimit.eventually_eq_empty_iff]
    exact ⟨0, fun m _ ↦ hφ_eq m⟩
  · rw [Set.not_infinite] at hinf
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ m ≥ N₀, (K m).Nonempty := by
      by_cases hne : {m : ℕ | K m = ∅}.Nonempty
      · obtain ⟨M, hM⟩ := hinf.bddAbove
        refine ⟨M + 1, fun m hm ↦ Set.ne_empty_iff_nonempty.mp fun h0 ↦ ?_⟩
        have hle := hM h0
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, fun m _ ↦ Set.ne_empty_iff_nonempty.mp fun h0 ↦ ?_⟩
        have : m ∈ ({m : ℕ | K m = ∅} : Set ℕ) := h0
        rw [hne] at this
        exact this
    let K' : ℕ → Set (Fin n → ℝ) := fun m ↦ K (m + N₀)
    have hK'_ne : ∀ m, (K' m).Nonempty := fun m ↦ hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hK'_sub : ∀ m, K' m ⊆ closedCube n := fun m ↦ hsub (m + N₀)
    obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℚ)
    let q : ℕ → Fin n → ℝ := fun k i ↦ (e k i : ℝ)
    have hq_dense : ∀ (x : Fin n → ℝ) (δ : ℝ), 0 < δ → ∃ k : ℕ, dist (q k) x < δ := by
      intro x δ hδ
      have hcoord : ∀ i : Fin n, ∃ r : ℚ, |((r : ℝ) - x i)| < δ := fun i ↦ by
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (sub_lt_self (x i) hδ)
        refine ⟨r, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith
      choose r hr using hcoord
      obtain ⟨k, hk⟩ := he r
      refine ⟨k, (dist_pi_lt_iff hδ).mpr fun i ↦ ?_⟩
      simpa [q, hk, Real.dist_eq] using hr i
    have hbdd : ∀ k : ℕ, ∃ a b : ℝ, ∀ m : ℕ, Metric.infDist (q k) (K' m) ∈ Set.Icc a b := by
      intro k
      refine ⟨0, dist (q k) 0 + 1, fun m ↦ ⟨Metric.infDist_nonneg, ?_⟩⟩
      obtain ⟨y, hy⟩ := hK'_ne m
      have hy0 : dist 0 y ≤ 1 := by
        rw [dist_pi_le_iff zero_le_one]
        intro i
        have hi := (mem_closedCube.mp (hK'_sub m hy)) i
        simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_le]
        exact hi
      exact (Metric.infDist_le_dist_of_mem hy).trans
        ((dist_triangle (q k) 0 y).trans (by linarith))
    obtain ⟨ψ, lq, hψ, hlim_q⟩ := exists_diag_subseq_tendsto hbdd
    have hcauchy : ∀ x : Fin n → ℝ,
        ∃ l : ℝ, Tendsto (fun m ↦ Metric.infDist x (K' (ψ m))) atTop (𝓝 l) := by
      intro x
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨k, hkx⟩ := hq_dense x (ε / 3) (by linarith)
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp (hlim_q k).cauchySeq) (ε / 3) (by linarith)
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
      have h1 := (Metric.lipschitz_infDist_pt (K' (ψ m₁))).dist_le_mul x (q k)
      have h2 := (Metric.lipschitz_infDist_pt (K' (ψ m₂))).dist_le_mul x (q k)
      simp only [NNReal.coe_one, one_mul] at h1 h2
      have h3 := hN m₁ hm₁ m₂ hm₂
      calc dist (Metric.infDist x (K' (ψ m₁))) (Metric.infDist x (K' (ψ m₂)))
          ≤ dist (Metric.infDist x (K' (ψ m₁))) (Metric.infDist (q k) (K' (ψ m₁))) +
            dist (Metric.infDist (q k) (K' (ψ m₁))) (Metric.infDist (q k) (K' (ψ m₂))) +
            dist (Metric.infDist (q k) (K' (ψ m₂))) (Metric.infDist x (K' (ψ m₂))) := by
            linarith [dist_triangle (Metric.infDist x (K' (ψ m₁)))
              (Metric.infDist (q k) (K' (ψ m₁))) (Metric.infDist x (K' (ψ m₂))),
              dist_triangle (Metric.infDist (q k) (K' (ψ m₁)))
                (Metric.infDist (q k) (K' (ψ m₂))) (Metric.infDist x (K' (ψ m₂)))]
        _ < ε / 3 + ε / 3 + ε / 3 := by
            rw [dist_comm (Metric.infDist x (K' (ψ m₂))), dist_comm x (q k)] at h2
            rw [dist_comm x (q k)] at h1
            linarith
        _ = ε := by ring
    choose g hg using hcauchy
    have hg_lip : ∀ x y : Fin n → ℝ, dist (g x) (g y) ≤ dist x y := by
      intro x y
      refine le_of_tendsto_of_tendsto' ((hg x).dist (hg y)) tendsto_const_nhds fun m ↦ ?_
      simpa using (Metric.lipschitz_infDist_pt (K' (ψ m))).dist_le_mul x y
    have hg_cont : Continuous g :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using hg_lip x y).continuous
    have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ closedCube n,
        dist (Metric.infDist x (K' (ψ m))) (g x) < ε := by
      intro ε hε
      have hcov : closedCube n ⊆ ⋃ c ∈ closedCube n, Metric.ball c (ε / 3) :=
        fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by linarith)⟩
      obtain ⟨F, -, hFfin, hFcov⟩ := (isCompact_closedCube n).elim_finite_subcover_image
        (fun c _ ↦ Metric.isOpen_ball) hcov
      have hFlim : ∀ c ∈ F, ∃ N : ℕ, ∀ m ≥ N, dist (Metric.infDist c (K' (ψ m))) (g c) < ε / 3 :=
        fun c _ ↦ Metric.tendsto_atTop.mp (hg c) (ε / 3) (by linarith)
      classical
      let Ffin : Finset (Fin n → ℝ) := hFfin.toFinset
      let N := Ffin.sup fun c ↦ if h : c ∈ F then (hFlim c h).choose else 0
      refine ⟨N, fun m hm x hx ↦ ?_⟩
      obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      have hNc : (hFlim c hcF).choose ≤ N := by
        have hmem : c ∈ Ffin := hFfin.mem_toFinset.mpr hcF
        have hle := Finset.le_sup (f := fun c ↦ if h : c ∈ F then (hFlim c h).choose else 0) hmem
        simpa [hcF] using hle
      have hcm := (hFlim c hcF).choose_spec m (hNc.trans hm)
      have h1 : dist (Metric.infDist x (K' (ψ m))) (Metric.infDist c (K' (ψ m))) ≤ dist x c := by
        simpa using (Metric.lipschitz_infDist_pt (K' (ψ m))).dist_le_mul x c
      have h2 := hg_lip c x
      rw [Metric.mem_ball] at hxc
      calc dist (Metric.infDist x (K' (ψ m))) (g x)
          ≤ dist (Metric.infDist x (K' (ψ m))) (Metric.infDist c (K' (ψ m))) +
            dist (Metric.infDist c (K' (ψ m))) (g c) + dist (g c) (g x) := by
            linarith [dist_triangle (Metric.infDist x (K' (ψ m)))
              (Metric.infDist c (K' (ψ m))) (g x),
              dist_triangle (Metric.infDist c (K' (ψ m))) (g c) (g x)]
        _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_comm c x] at h2; linarith
        _ = ε := by ring
    let A : Set (Fin n → ℝ) := {x ∈ closedCube n | g x = 0}
    have hA_sub : A ⊆ closedCube n := fun _ hx ↦ hx.1
    have hA_closed : IsClosed A :=
      (isClosed_closedCube n).inter (isClosed_eq hg_cont continuous_const)
    let φ : ℕ → ℕ := fun m ↦ ψ m + N₀
    have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N₀
    refine ⟨φ, A, hφ, hA_sub, hA_closed, fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hunif ε hε
    have hdir1 : ∃ N₂ : ℕ, ∀ m ≥ N₂, ∀ x ∈ K' (ψ m), ∃ y ∈ A, dist x y < ε := by
      by_contra hno
      push Not at hno
      have hseq : ∀ r : ℕ, ∃ m ≥ r, ∃ x ∈ K' (ψ m), ∀ y ∈ A, ε ≤ dist x y := fun r ↦ hno r
      choose m_of hm_ge x_of hx_mem hx_far using hseq
      let req : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ m_of prev + 1
      let idx : ℕ → ℕ := fun r ↦ m_of (req r)
      have hidx_strict : StrictMono idx :=
        strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_succ_le (hm_ge (m_of (req r) + 1))
      have hxin : ∀ r, x_of (req r) ∈ closedCube n := fun r ↦ hK'_sub _ (hx_mem (req r))
      obtain ⟨x₀, hx₀_cube, τ, hτ, hlim_x⟩ := (isCompact_closedCube n).tendsto_subseq hxin
      have hinf_zero : Tendsto (fun r ↦ Metric.infDist x₀ (K' (ψ (idx (τ r))))) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim_x δ hδ
        refine ⟨R, fun r hr ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
        calc Metric.infDist x₀ (K' (ψ (idx (τ r))))
            ≤ dist x₀ (x_of (req (τ r))) := Metric.infDist_le_dist_of_mem (hx_mem (req (τ r)))
          _ = dist (x_of (req (τ r))) x₀ := dist_comm _ _
          _ < δ := hR r hr
      have hinf_g : Tendsto (fun r ↦ Metric.infDist x₀ (K' (ψ (idx (τ r))))) atTop (𝓝 (g x₀)) :=
        (hg x₀).comp (hidx_strict.comp hτ).tendsto_atTop
      have hx₀A : x₀ ∈ A := ⟨hx₀_cube, tendsto_nhds_unique hinf_g hinf_zero⟩
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim_x ε hε
      exact not_lt_of_ge (hx_far (req (τ R)) x₀ hx₀A) (hR R le_rfl)
    obtain ⟨N₂, hN₂⟩ := hdir1
    refine ⟨max N₁ N₂, fun m hm ↦ ⟨hN₂ m (le_of_max_le_right hm), fun y hy ↦ ?_⟩⟩
    have hinf_lt : Metric.infDist y (K' (ψ m)) < ε := by
      have hd := hN₁ m (le_of_max_le_left hm) y hy.1
      rw [hy.2, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
      exact hd
    obtain ⟨x, hx, hxy⟩ := (Metric.infDist_lt_iff (hK'_ne (ψ m))).mp hinf_lt
    exact ⟨x, hx, by rwa [dist_comm]⟩

/-! ### 3. Upper Semicontinuity of `HasBoundedComponents` under Hausdorff Limits -/

private lemma exists_fin_succ_distinct_components {E : Type*} [TopologicalSpace E]
    {A : Set E} {N : ℕ} (hnot : ¬ HasBoundedComponents N A) :
    ∃ a : Fin (N + 1) → E,
      (∀ i, a i ∈ A) ∧ ∀ i j, i ≠ j → a j ∉ connectedComponentIn A (a i) := by
  have hbuild : ∀ k : ℕ, k ≤ N + 1 →
      ∃ a : Fin k → E,
        (∀ i, a i ∈ A) ∧ ∀ i j, i ≠ j → a j ∉ connectedComponentIn A (a i) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨a, haA, hdisj⟩ := ih (Nat.le_of_succ_le hk)
      classical
      let s : Finset E := Finset.univ.image a
      have hcard : s.card ≤ N :=
        (Finset.card_image_le.trans (by simp)).trans (Nat.lt_succ_iff.mp hk)
      have hsub : (s : Set E) ⊆ A := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        rcases hy with ⟨i, -, rfl⟩
        exact haA i
      have hex : ∃ x ∈ A, ∀ y ∈ s, y ∉ connectedComponentIn A x := by
        by_contra hall
        push Not at hall
        exact hnot ⟨s, hcard, hsub, hall⟩
      obtain ⟨x, hxA, hx_not⟩ := hex
      refine ⟨Fin.snoc a x,
        fun i ↦ Fin.lastCases (by simpa using hxA) (fun j ↦ by simpa using haA j) i,
        fun i j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun hij ↦ (hij rfl).elim) (fun j' _ ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact hx_not (a j') (Finset.mem_image_of_mem a (Finset.mem_univ j'))
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          intro hmem
          have hrev : a i' ∈ connectedComponentIn A x := by
            rw [← connectedComponentIn_eq hmem]; exact mem_connectedComponentIn (haA i')
          exact hx_not (a i') (Finset.mem_image_of_mem a (Finset.mem_univ i')) hrev
        · simp only [Fin.snoc_castSucc]
          exact hdisj i' j' fun h ↦ hij (congrArg Fin.castSucc h)
  exact hbuild (N + 1) le_rfl

/-- **Upper Semicontinuity of `HasBoundedComponents`**: if `K m` converges in Hausdorff distance
to a compact set `A ⊆ Fin n → ℝ` and every `K m` has at most `N` connected components, then `A`
also has at most `N` connected components. -/
theorem hasBoundedComponents_of_hausdorffLimit {n N : ℕ}
    {K : ℕ → Set (Fin n → ℝ)} {A : Set (Fin n → ℝ)}
    (hA_comp : IsCompact A) (hlim : HausdorffLimit K A)
    (hK : ∀ m, HasBoundedComponents N (K m)) :
    HasBoundedComponents N A := by
  by_contra hnot
  obtain ⟨a, haA, hdisj⟩ := exists_fin_succ_distinct_components hnot
  have _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA_comp
  have hclopen_sep : ∀ i j : Fin (N + 1), i ≠ j →
      ∃ C : Set ↥A, IsClopen C ∧ (⟨a i, haA i⟩ : ↥A) ∈ C ∧ (⟨a j, haA j⟩ : ↥A) ∉ C := by
    intro i j hij
    have hnot_cc : (⟨a j, haA j⟩ : ↥A) ∉ connectedComponent (⟨a i, haA i⟩ : ↥A) := by
      intro hmem
      have hconn : IsPreconnected ((Subtype.val : ↥A → Fin n → ℝ) ''
          connectedComponent (⟨a i, haA i⟩ : ↥A)) :=
        isConnected_connectedComponent.isPreconnected.image _ continuous_subtypeVal.continuousOn
      have hsub : ((Subtype.val : ↥A → Fin n → ℝ) ''
          connectedComponent (⟨a i, haA i⟩ : ↥A)) ⊆ A := by
        rintro _ ⟨z, -, rfl⟩; exact z.property
      have hi_mem : a i ∈ ((Subtype.val : ↥A → Fin n → ℝ) ''
          connectedComponent (⟨a i, haA i⟩ : ↥A)) := ⟨⟨a i, haA i⟩, mem_connectedComponent, rfl⟩
      have hj_mem : a j ∈ ((Subtype.val : ↥A → Fin n → ℝ) ''
          connectedComponent (⟨a i, haA i⟩ : ↥A)) := ⟨⟨a j, haA j⟩, hmem, rfl⟩
      exact hdisj i j hij (hconn.subset_connectedComponentIn hi_mem hsub hj_mem)
    rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter] at hnot_cc
    push Not at hnot_cc
    obtain ⟨⟨C, hCcl, hiC⟩, hjC⟩ := hnot_cc
    exact ⟨C, hCcl, hiC, hjC⟩
  classical
  let Csep : Fin (N + 1) → Fin (N + 1) → Set ↥A :=
    fun i j ↦ if h : i ≠ j then (hclopen_sep i j h).choose else Set.univ
  have hCsep_cl : ∀ i j, IsClopen (Csep i j) := fun i j ↦ by
    dsimp only [Csep]
    split_ifs with h
    · exact (hclopen_sep i j h).choose_spec.1
    · exact isClopen_univ
  have hCsep_self : ∀ i j, (⟨a i, haA i⟩ : ↥A) ∈ Csep i j := fun i j ↦ by
    dsimp only [Csep]
    split_ifs with h
    · exact (hclopen_sep i j h).choose_spec.2.1
    · trivial
  have hCsep_other : ∀ i j, i ≠ j → (⟨a j, haA j⟩ : ↥A) ∉ Csep i j := fun i j h ↦ by
    simpa [Csep, h] using (hclopen_sep i j h).choose_spec.2.2
  let P : Fin (N + 1) → Set ↥A := fun i ↦ ⋂ j : Fin (N + 1), Csep i j
  have hP_cl : ∀ i, IsClopen (P i) := fun i ↦ isClopen_iInter_of_finite (hCsep_cl i)
  have hP_self : ∀ i, (⟨a i, haA i⟩ : ↥A) ∈ P i := fun i ↦
    Set.mem_iInter.mpr (hCsep_self i)
  have hP_other : ∀ i j, i ≠ j → (⟨a j, haA j⟩ : ↥A) ∉ P i := fun i j hij hmem ↦
    hCsep_other i j hij (Set.mem_iInter.mp hmem j)
  let Q : Fin (N + 1) → Set ↥A := fun i ↦ P i \ ⋃ (j : Fin (N + 1)) (_ : j < i), P j
  have hQ_cl : ∀ i, IsClopen (Q i) := fun i ↦
    (hP_cl i).inter (isClopen_iUnion_of_finite fun j ↦
      isClopen_iUnion_of_finite fun _ ↦ hP_cl j).compl
  have hQ_self : ∀ i, (⟨a i, haA i⟩ : ↥A) ∈ Q i := fun i ↦
    ⟨hP_self i, by
      simp only [Set.mem_iUnion, not_exists]
      intro j hji hmem
      exact hP_other j i (ne_of_lt hji) hmem⟩
  have hQ_disj : ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hzi.1⟩)
    · exact hzi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hzj.1⟩)
  let R : Set ↥A := (⋃ i : Fin (N + 1), Q i)ᶜ
  have hR_cl : IsClopen R := (isClopen_iUnion_of_finite hQ_cl).compl
  let V : Fin (N + 1) → Set ↥A := fun i ↦ if i = 0 then Q 0 ∪ R else Q i
  have hV_cl : ∀ i, IsClopen (V i) := fun i ↦ by
    dsimp only [V]
    split_ifs
    · exact (hQ_cl 0).union hR_cl
    · exact hQ_cl i
  have hV_self : ∀ i, (⟨a i, haA i⟩ : ↥A) ∈ V i := fun i ↦ by
    dsimp only [V]
    split_ifs with h0
    · subst h0; exact Or.inl (hQ_self 0)
    · exact hQ_self i
  have hV_cov : ∀ z : ↥A, ∃ i : Fin (N + 1), z ∈ V i := fun z ↦ by
    by_cases hz : z ∈ ⋃ i : Fin (N + 1), Q i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      by_cases h0 : i = 0
      · subst h0; exact ⟨0, Or.inl hi⟩
      · exact ⟨i, by simpa [V, h0] using hi⟩
    · exact ⟨0, Or.inr hz⟩
  have hV_disj : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    dsimp only [V] at hzi hzj
    split_ifs at hzi hzj with hi0 hj0 hj0'
    · exact hij (hi0.trans hj0.symm)
    · rcases hzi with hz0 | hzR
      · exact Set.disjoint_left.mp (hQ_disj 0 j (hi0 ▸ hij)) hz0 hzj
      · exact hzR (Set.mem_iUnion.mpr ⟨j, hzj⟩)
    · rcases hzj with hz0 | hzR
      · exact Set.disjoint_left.mp (hQ_disj i 0 (hj0' ▸ hij)) hzi hz0
      · exact hzR (Set.mem_iUnion.mpr ⟨i, hzi⟩)
    · exact Set.disjoint_left.mp (hQ_disj i j hij) hzi hzj
  let F : Fin (N + 1) → Set (Fin n → ℝ) := fun i ↦ Subtype.val '' V i
  have hF_comp : ∀ i, IsCompact (F i) := fun i ↦
    (hV_cl i).isClosed.isCompact.image continuous_subtypeVal
  have hF_self : ∀ i, a i ∈ F i := fun i ↦ ⟨⟨a i, haA i⟩, hV_self i, rfl⟩
  have hF_cov : A ⊆ ⋃ i : Fin (N + 1), F i := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hV_cov ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩
  have hF_disj : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    exact Set.disjoint_left.mp (hV_disj i j hij) hz₁ (Subtype.ext heq.symm ▸ hz₂)
  have hpair_pos : ∀ i j : Fin (N + 1), i ≠ j →
      ∃ δ > 0, ∀ x ∈ F i, ∀ y ∈ F j, δ ≤ dist x y := by
    intro i j hij
    have hne : (F i ×ˢ F j).Nonempty := ⟨(a i, a j), hF_self i, hF_self j⟩
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      ((hF_comp i).prod (hF_comp j)).exists_isMinOn hne continuous_dist.continuousOn
    have hpos : 0 < dist x₀ y₀ := dist_pos.mpr fun heq ↦
      Set.disjoint_left.mp (hF_disj i j hij) hx₀ (heq ▸ hy₀)
    exact ⟨dist x₀ y₀, hpos, fun x hx y hy ↦ hmin (show (x, y) ∈ F i ×ˢ F j from ⟨hx, hy⟩)⟩
  have hsep_all : ∃ δ > 0, ∀ i j : Fin (N + 1), i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, δ ≤ dist x y := by
    let pairs : Finset (Fin (N + 1) × Fin (N + 1)) :=
      Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let δfun : Fin (N + 1) × Fin (N + 1) → ℝ :=
      fun p ↦ if h : p.1 ≠ p.2 then (hpair_pos p.1 p.2 h).choose else 1
    have hδfun_pos : ∀ p, 0 < δfun p := fun p ↦ by
      dsimp only [δfun]
      split_ifs with h
      · exact (hpair_pos p.1 p.2 h).choose_spec.1
      · exact zero_lt_one
    by_cases hpe : pairs.Nonempty
    · refine ⟨pairs.inf' hpe δfun, (Finset.lt_inf'_iff hpe).mpr fun p _ ↦ hδfun_pos p,
        fun i j hij x hx y hy ↦ ?_⟩
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : pairs.inf' hpe δfun ≤ δfun (i, j) := Finset.inf'_le δfun hmem
      have hspec := (hpair_pos i j hij).choose_spec.2 x hx y hy
      simpa [δfun, hij] using hle.trans (by simpa [δfun, hij] using hspec)
    · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      exact (hpe ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩).elim
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep_all
  let ε : ℝ := δ / 3
  have hε_pos : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := hlim ε hε_pos
  obtain ⟨hM1, hM2⟩ := hM M le_rfl
  choose b hbK hba using fun i : Fin (N + 1) ↦ hM2 (a i) (haA i)
  let O : Fin (N + 1) → Set (Fin n → ℝ) := fun i ↦ ⋃ y ∈ F i, Metric.ball y ε
  have hO_open : ∀ i, IsOpen (O i) := fun i ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨y₁, hy₁, hz₁⟩ := Set.mem_iUnion₂.mp hzi
    obtain ⟨y₂, hy₂, hz₂⟩ := Set.mem_iUnion₂.mp hzj
    rw [Metric.mem_ball] at hz₁ hz₂
    have htri : dist y₁ y₂ < 2 * ε := by
      have := dist_triangle y₁ z y₂
      rw [dist_comm y₁ z] at this
      linarith
    have hge := hδ i j hij y₁ hy₁ y₂ hy₂
    dsimp only [ε] at htri
    linarith
  have hK_cov : K M ⊆ ⋃ i : Fin (N + 1), O i := fun x hx ↦ by
    obtain ⟨y, hyA, hxy⟩ := hM1 x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hF_cov hyA)
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨y, hi, Metric.mem_ball.mpr hxy⟩⟩
  have hb_mem : ∀ i, b i ∈ O i := fun i ↦
    Set.mem_iUnion₂.mpr ⟨a i, hF_self i, Metric.mem_ball.mpr (hba i)⟩
  have hcc_sub : ∀ i, connectedComponentIn (K M) (b i) ⊆ O i := fun i ↦ by
    let Urest : Set (Fin n → ℝ) := ⋃ (j : Fin (N + 1)) (_ : j ≠ i), O j
    have hUrest_open : IsOpen Urest :=
      isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hO_open j
    have hsub_u : connectedComponentIn (K M) (b i) ⊆ O i ∪ Urest := fun x hx ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hK_cov (connectedComponentIn_subset (K M) (b i) hx))
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, hj⟩)
    have hdisj_u : Disjoint (O i) Urest := by
      rw [Set.disjoint_left]
      intro z hzi hzr
      obtain ⟨j, hji, hzj⟩ := Set.mem_iUnion₂.mp hzr
      exact Set.disjoint_left.mp (hO_disj i j hji.symm) hzi hzj
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hO_open i) hUrest_open hdisj_u
      hsub_u ⟨b i, mem_connectedComponentIn (hbK i), hb_mem i⟩
  obtain ⟨s, hscard, -, hscov⟩ := hK M
  choose rep hrep_s hrep_cc using fun i : Fin (N + 1) ↦ hscov (b i) (hbK i)
  have hlt : s.card < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_fin]; omega
  obtain ⟨i, -, j, -, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun i _ ↦ hrep_s i)
  exact Set.disjoint_left.mp (hO_disj i j hij) (hcc_sub i (hrep_cc i))
    (hcc_sub j (heq ▸ hrep_cc j))

end Real
