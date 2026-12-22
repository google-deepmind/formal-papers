/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.FiberLimits

/-!
# Open-Compact Projections `ℰ_n(D)` and Frontier Measure-Zero Transfer

Develops Speissegger's (1999) class `IsProjOpenCompact D` (`ℰ_n(D)`) of coordinate projections
`splitLeft '' (A ∩ U)` of intersections of compact Hausdorff limits `A ∈ ℋ_{n+m}(D)` with open
`D`-definable sets `U`:

* Closure of `IsProjOpenCompact D` under empty, `closedCube`, `IsCompactLimit`, open definable
  intersections, projections (`proj_splitLeft`, `proj_init`), coordinate permutations, products,
  finite unions (via disjoint tagging), intersections, fibers, definable subsets of `closedCube n`
  (via local closedness of smooth cells), and squashed Rolle leaves `squashPi '' L`.
* Monotone compact-limit exhaustion `IsProjOpenCompact.exists_monotone_compactLimit_exhaustion`,
  uniform fiber component bounds `IsProjOpenCompact.uniform_fiber_components`, and the Frontier
  Measure-Zero Theorem `IsProjOpenCompact.exists_frontier_subset_zero_volume`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

private lemma op_splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    OMinimalStructure.splitLeft (p := p) (n := n) z i = z (Fin.castAdd n i) := rfl

private lemma op_splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    OMinimalStructure.splitRight (p := p) (n := n) z j = z (Fin.natAdd p j) := rfl

private lemma op_squashPi_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    OMinimalStructure.squashPi x i = OMinimalStructure.squash (x i) := rfl

/-! ### 2. Open-Compact Projections `ℰ_n(D)` and Closure Properties -/

/-- A subset `X ⊆ Fin n → ℝ` belongs to Speissegger's class `ℰ_n(D)` (`IsProjOpenCompact D X`) if
it is a coordinate projection `splitLeft '' (A ∩ U)` of the intersection of a compact Hausdorff
limit `A ∈ ℋ_{n + m}(D)` with a `D`-definable open set `U ⊆ Fin (n + m) → ℝ`. -/
def IsProjOpenCompact (D : OMinimalStructure) {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (A U : Set (Fin (n + m) → ℝ)),
    IsCompactLimit D A ∧ D.IsDefinable U ∧ IsOpen U ∧
    X = OMinimalStructure.splitLeft (p := n) (n := m) '' (A ∩ U)

namespace IsProjOpenCompact

theorem subset_closedCube {D : OMinimalStructure} {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsProjOpenCompact D X) : X ⊆ closedCube n := by
  obtain ⟨m, A, U, hA, _, _, rfl⟩ := hX
  rintro _ ⟨z, ⟨hzA, _⟩, rfl⟩
  rw [mem_closedCube]
  intro i
  exact (mem_closedCube.mp (hA.subset_closedCube hzA)) (Fin.castAdd m i)

theorem empty (D : OMinimalStructure) (n : ℕ) :
    IsProjOpenCompact D (∅ : Set (Fin n → ℝ)) :=
  ⟨0, ∅, ∅, IsCompactLimit.empty D _, OMinimalStructure.IsDefinable.empty D _, isOpen_empty,
    by simp⟩

theorem of_isCompactLimit {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsCompactLimit D A) : IsProjOpenCompact D A :=
  ⟨0, A, Set.univ, hA, OMinimalStructure.IsDefinable.univ D n, isOpen_univ, by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_univ, and_true]
    exact ⟨fun hx ↦ ⟨x, hx, by ext i; rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have : y = x := by ext i; exact congrFun hyx i
      rwa [← this]⟩⟩

theorem of_closedCube (D : OMinimalStructure) (n : ℕ) :
    IsProjOpenCompact D (closedCube n) :=
  of_isCompactLimit (IsCompactLimit.of_closedCube D n)

theorem inter_open_definable {D : OMinimalStructure} {n : ℕ} {X V : Set (Fin n → ℝ)}
    (hX : IsProjOpenCompact D X) (hV_def : D.IsDefinable V) (hV_open : IsOpen V) :
    IsProjOpenCompact D (X ∩ V) := by
  obtain ⟨m, A, U, hA, hU_def, hU_open, rfl⟩ := hX
  let U' : Set (Fin (n + m) → ℝ) := U ∩ {z | OMinimalStructure.splitLeft (p := n) (n := m) z ∈ V}
  have hU'_def : D.IsDefinable U' := hU_def.inter hV_def.preimage_splitLeft
  have hU'_open : IsOpen U' :=
    hU_open.inter (hV_open.preimage (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)))
  refine ⟨m, A, U', hA, hU'_def, hU'_open, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, U', Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z, ⟨hzA, hzU⟩, rfl⟩, hxV⟩
    exact ⟨z, ⟨hzA, hzU, hxV⟩, rfl⟩
  · rintro ⟨z, ⟨hzA, hzU, hxV⟩, rfl⟩
    exact ⟨⟨z, ⟨hzA, hzU⟩, rfl⟩, hxV⟩

theorem cast_dim {D : OMinimalStructure} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {X : Set (Fin n₁ → ℝ)} (hX : IsProjOpenCompact D X) :
    IsProjOpenCompact D {x : Fin n₂ → ℝ | x ∘ Fin.cast h ∈ X} := by
  subst h
  simpa using hX

theorem proj_splitLeft {D : OMinimalStructure} {p q : ℕ} {X : Set (Fin (p + q) → ℝ)}
    (hX : IsProjOpenCompact D X) :
    IsProjOpenCompact D (OMinimalStructure.splitLeft (p := p) (n := q) '' X) := by
  obtain ⟨m, A, U, hA, hU_def, hU_open, rfl⟩ := hX
  let h : (p + q) + m = p + (q + m) := Nat.add_assoc p q m
  let A' : Set (Fin (p + (q + m)) → ℝ) := {z | z ∘ Fin.cast h ∈ A}
  let U' : Set (Fin (p + (q + m)) → ℝ) := {z | z ∘ Fin.cast h ∈ U}
  have hA' : IsCompactLimit D A' := hA.cast_dim h
  have hU'_def : D.IsDefinable U' := hU_def.preimage_coord (Fin.cast h)
  have hU'_open : IsOpen U' :=
    hU_open.preimage (continuous_pi fun i ↦ continuous_apply (Fin.cast h i))
  refine ⟨q + m, A', U', hA', hU'_def, hU'_open, ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, A', U', Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨z, ⟨hzA, hzU⟩, rfl⟩, rfl⟩
    have hcomp : (z ∘ Fin.cast h.symm) ∘ Fin.cast h = z := by ext i; simp
    refine ⟨z ∘ Fin.cast h.symm, ⟨hcomp.symm ▸ hzA, hcomp.symm ▸ hzU⟩, ?_⟩
    ext i
    have hc : Fin.cast h.symm (Fin.castAdd (q + m) i) = Fin.castAdd m (Fin.castAdd q i) := by
      ext; simp
    simp [op_splitLeft_apply, hc]
  · rintro ⟨z, ⟨hzA, hzU⟩, rfl⟩
    refine ⟨OMinimalStructure.splitLeft (p := p + q) (n := m) (z ∘ Fin.cast h),
      ⟨z ∘ Fin.cast h, ⟨hzA, hzU⟩, rfl⟩, ?_⟩
    ext i
    have hc : Fin.cast h (Fin.castAdd m (Fin.castAdd q i)) = Fin.castAdd (q + m) i := by
      ext; simp
    simp [op_splitLeft_apply, hc]

theorem proj_init {D : OMinimalStructure} {n : ℕ} {X : Set (Fin (n + 1) → ℝ)}
    (hX : IsProjOpenCompact D X) :
    IsProjOpenCompact D (Fin.init '' X) := by
  have hEq : Fin.init '' X = OMinimalStructure.splitLeft (p := n) (n := 1) '' X := by
    congr 1
  rw [hEq]
  exact hX.proj_splitLeft

theorem preimage_equiv {D : OMinimalStructure} {n : ℕ} (σ : Fin n ≃ Fin n)
    {X : Set (Fin n → ℝ)} (hX : IsProjOpenCompact D X) :
    IsProjOpenCompact D {x : Fin n → ℝ | x ∘ σ ∈ X} := by
  obtain ⟨m, A, U, hA, hU_def, hU_open, rfl⟩ := hX
  let σ' : Fin (n + m) ≃ Fin (n + m) :=
    { toFun := Fin.addCases (fun i ↦ Fin.castAdd m (σ i)) (fun j ↦ Fin.natAdd n j)
      invFun := Fin.addCases (fun i ↦ Fin.castAdd m (σ.symm i)) (fun j ↦ Fin.natAdd n j)
      left_inv := Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp)
      right_inv := Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) }
  refine ⟨m, {z | z ∘ σ' ∈ A}, {z | z ∘ σ' ∈ U}, hA.preimage_equiv σ', hU_def.preimage_coord σ',
    hU_open.preimage (continuous_pi fun i ↦ continuous_apply (σ' i)), ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hzA, hzU⟩, hzx⟩
    refine ⟨z ∘ σ'.symm, ⟨by simpa [Function.comp_assoc] using hzA,
      by simpa [Function.comp_assoc] using hzU⟩, ?_⟩
    ext i
    have hi := congrFun hzx (σ.symm i)
    simpa [op_splitLeft_apply, σ'] using hi
  · rintro ⟨z, ⟨hzA, hzU⟩, rfl⟩
    refine ⟨z ∘ σ', ⟨hzA, hzU⟩, ?_⟩
    ext i
    simp [op_splitLeft_apply, σ']

theorem prod_append {D : OMinimalStructure} {n₁ n₂ : ℕ}
    {X₁ : Set (Fin n₁ → ℝ)} {X₂ : Set (Fin n₂ → ℝ)}
    (hX₁ : IsProjOpenCompact D X₁) (hX₂ : IsProjOpenCompact D X₂) :
    IsProjOpenCompact D {z : Fin (n₁ + n₂) → ℝ |
      OMinimalStructure.splitLeft z ∈ X₁ ∧ OMinimalStructure.splitRight z ∈ X₂} := by
  obtain ⟨m₁, A₁, U₁, hA₁, hU₁_def, hU₁_open, rfl⟩ := hX₁
  obtain ⟨m₂, A₂, U₂, hA₂, hU₂_def, hU₂_open, rfl⟩ := hX₂
  let hdim : (n₁ + m₁) + (n₂ + m₂) = (n₁ + n₂) + (m₁ + m₂) := by omega
  let e : Fin ((n₁ + m₁) + (n₂ + m₂)) ≃ Fin ((n₁ + n₂) + (m₁ + m₂)) :=
    { toFun := Fin.addCases
        (Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) (Fin.castAdd n₂ i))
          (fun j ↦ Fin.natAdd (n₁ + n₂) (Fin.castAdd m₂ j)))
        (Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) (Fin.natAdd n₁ i))
          (fun j ↦ Fin.natAdd (n₁ + n₂) (Fin.natAdd m₁ j)))
      invFun := Fin.addCases
        (Fin.addCases (fun i ↦ Fin.castAdd (n₂ + m₂) (Fin.castAdd m₁ i))
          (fun i ↦ Fin.natAdd (n₁ + m₁) (Fin.castAdd m₂ i)))
        (Fin.addCases (fun j ↦ Fin.castAdd (n₂ + m₂) (Fin.natAdd n₁ j))
          (fun j ↦ Fin.natAdd (n₁ + m₁) (Fin.natAdd n₂ j)))
      left_inv := Fin.addCases (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
        (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
      right_inv := Fin.addCases (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
        (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) }
  let Aprod : Set (Fin ((n₁ + m₁) + (n₂ + m₂)) → ℝ) :=
    {z | OMinimalStructure.splitLeft z ∈ A₁ ∧ OMinimalStructure.splitRight z ∈ A₂}
  let Uprod : Set (Fin ((n₁ + m₁) + (n₂ + m₂)) → ℝ) :=
    {z | OMinimalStructure.splitLeft z ∈ U₁ ∧ OMinimalStructure.splitRight z ∈ U₂}
  have hAprod : IsCompactLimit D Aprod := hA₁.prod_append hA₂
  have hUprod_def : D.IsDefinable Uprod :=
    hU₁_def.preimage_splitLeft.inter hU₂_def.preimage_splitRight
  have hUprod_open : IsOpen Uprod :=
    (hU₁_open.preimage (continuous_pi fun i ↦ continuous_apply _)).inter
      (hU₂_open.preimage (continuous_pi fun j ↦ continuous_apply _))
  let σ : Fin ((n₁ + n₂) + (m₁ + m₂)) ≃ Fin ((n₁ + n₂) + (m₁ + m₂)) :=
    (finCongr hdim).symm.trans e
  have hA' : IsCompactLimit D {z : Fin ((n₁ + n₂) + (m₁ + m₂)) → ℝ | z ∘ e ∈ Aprod} := by
    have h1 := (hAprod.cast_dim hdim).preimage_equiv σ
    have hEq : {z | z ∘ σ ∈ {y | y ∘ Fin.cast hdim ∈ Aprod}} = {z | z ∘ e ∈ Aprod} := by
      ext z
      have hfun : (z ∘ σ) ∘ Fin.cast hdim = z ∘ e := by ext i; simp [σ, Function.comp_apply]
      change (z ∘ σ) ∘ Fin.cast hdim ∈ Aprod ↔ z ∘ e ∈ Aprod
      rw [hfun]
    rwa [hEq] at h1
  have hU'_def : D.IsDefinable {z : Fin ((n₁ + n₂) + (m₁ + m₂)) → ℝ | z ∘ e ∈ Uprod} :=
    hUprod_def.preimage_coord e
  have hU'_open : IsOpen {z : Fin ((n₁ + n₂) + (m₁ + m₂)) → ℝ | z ∘ e ∈ Uprod} :=
    hUprod_open.preimage (continuous_pi fun i ↦ continuous_apply (e i))
  refine ⟨m₁ + m₂, {z | z ∘ e ∈ Aprod}, {z | z ∘ e ∈ Uprod}, hA', hU'_def, hU'_open, ?_⟩
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Aprod, Uprod]
  constructor
  · rintro ⟨⟨z₁, ⟨hz₁A, hz₁U⟩, hz₁⟩, ⟨z₂, ⟨hz₂A, hz₂U⟩, hz₂⟩⟩
    let z : Fin ((n₁ + n₂) + (m₁ + m₂)) → ℝ := Fin.append z₁ z₂ ∘ e.symm
    have hze : z ∘ e = Fin.append z₁ z₂ := by ext i; simp [z]
    refine ⟨z, ⟨by rw [hze]; simp [hz₁A, hz₂A], by rw [hze]; simp [hz₁U, hz₂U]⟩, ?_⟩
    ext q
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) q
    · have hi := congrFun hz₁ i
      simpa [z, e, op_splitLeft_apply] using hi
    · have hi := congrFun hz₂ i
      simpa [z, e, op_splitLeft_apply, op_splitRight_apply] using hi
  · rintro ⟨z, ⟨⟨hzA₁, hzA₂⟩, ⟨hzU₁, hzU₂⟩⟩, rfl⟩
    refine ⟨⟨OMinimalStructure.splitLeft (z ∘ e), ⟨hzA₁, hzU₁⟩, ?_⟩,
      ⟨OMinimalStructure.splitRight (z ∘ e), ⟨hzA₂, hzU₂⟩, ?_⟩⟩
    · ext i; simp [op_splitLeft_apply, e]
    · ext i; simp [op_splitLeft_apply, op_splitRight_apply, e]

/-- Disjoint-tag union: `ℰ_n(D)` is closed under binary union. -/
theorem union {D : OMinimalStructure} {n : ℕ} {X₁ X₂ : Set (Fin n → ℝ)}
    (hX₁ : IsProjOpenCompact D X₁) (hX₂ : IsProjOpenCompact D X₂) :
    IsProjOpenCompact D (X₁ ∪ X₂) := by
  obtain ⟨m₁, A₁, U₁, hA₁, hU₁_def, hU₁_open, rfl⟩ := hX₁
  obtain ⟨m₂, A₂, U₂, hA₂, hU₂_def, hU₂_open, rfl⟩ := hX₂
  let M : ℕ := (m₁ + m₂) + 1
  -- Singleton compact limits `{0}` and `{1}` in `Fin 1 → ℝ`, and `{0}` in `Fin m → ℝ`.
  have hzero_cl : ∀ k : ℕ, IsCompactLimit D ({fun _ : Fin k ↦ (0 : ℝ)} : Set (Fin k → ℝ)) := by
    intro k
    refine IsCompactLimit.definable_closed ?_ ?_ isClosed_singleton
    · have hEq : ({fun _ : Fin k ↦ (0 : ℝ)} : Set (Fin k → ℝ)) =
          ⋂ i : Fin k, {y : Fin k → ℝ | y i = 0} := by
        ext y; simp [funext_iff]
      rw [hEq]
      exact OMinimalStructure.IsDefinable.iInter_fin fun i ↦
        OMinimalStructure.IsDefinable.coord_eq_const D i 0
    · rintro _ rfl; rw [mem_closedCube]; intro _; norm_num
  have hone_cl : IsCompactLimit D ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) := by
    refine IsCompactLimit.definable_closed ?_ ?_ isClosed_singleton
    · have hEq : ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) = {y : Fin 1 → ℝ | y 0 = 1} := by
        ext y; simp [funext_iff]
      rw [hEq]
      exact OMinimalStructure.IsDefinable.coord_eq_const D 0 1
    · rintro _ rfl; rw [mem_closedCube]; intro _; norm_num
  -- Embed `A₁ × {0}^{m₂} × {0}` and `A₂ × {0}^{m₁} × {1}` into `Fin (n + M) → ℝ`.
  let h1 : ((n + m₁) + m₂) + 1 = n + M := by omega
  let A₁' : Set (Fin (n + M) → ℝ) :=
    {z | z ∘ Fin.cast h1 ∈ {w |
      OMinimalStructure.splitLeft w ∈ {u |
        OMinimalStructure.splitLeft u ∈ A₁ ∧
        OMinimalStructure.splitRight u ∈ ({fun _ : Fin m₂ ↦ (0 : ℝ)} : Set _)} ∧
      OMinimalStructure.splitRight w ∈ ({fun _ : Fin 1 ↦ (0 : ℝ)} : Set _)}}
  have hA₁' : IsCompactLimit D A₁' :=
    ((hA₁.prod_append (hzero_cl m₂)).prod_append (hzero_cl 1)).cast_dim h1
  let h2 : ((n + m₂) + m₁) + 1 = n + M := by omega
  let e2 : Fin (((n + m₂) + m₁) + 1) ≃ Fin (n + M) :=
    { toFun := Fin.addCases
        (Fin.addCases
          (Fin.addCases (fun i ↦ Fin.castAdd M i)
            (fun j ↦ Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd m₁ j))))
          (fun j ↦ Fin.natAdd n (Fin.castAdd 1 (Fin.castAdd m₂ j))))
        (fun a ↦ Fin.natAdd n (Fin.natAdd (m₁ + m₂) a))
      invFun := Fin.addCases
        (fun i ↦ Fin.castAdd 1 (Fin.castAdd m₁ (Fin.castAdd m₂ i)))
        (Fin.addCases
          (Fin.addCases (fun j ↦ Fin.castAdd 1 (Fin.natAdd (n + m₂) j))
            (fun j ↦ Fin.castAdd 1 (Fin.castAdd m₁ (Fin.natAdd n j))))
          (fun a ↦ Fin.natAdd ((n + m₂) + m₁) a))
      left_inv := Fin.addCases
        (Fin.addCases (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) (fun _ ↦ by simp))
        (fun _ ↦ by simp)
      right_inv := Fin.addCases (fun _ ↦ by simp)
        (Fin.addCases (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) (fun _ ↦ by simp)) }
  let A₂base : Set (Fin (((n + m₂) + m₁) + 1) → ℝ) :=
    {w | OMinimalStructure.splitLeft w ∈ {u |
        OMinimalStructure.splitLeft u ∈ A₂ ∧
        OMinimalStructure.splitRight u ∈ ({fun _ : Fin m₁ ↦ (0 : ℝ)} : Set _)} ∧
      OMinimalStructure.splitRight w ∈ ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set _)}
  let σ2 : Fin (n + M) ≃ Fin (n + M) := (finCongr h2).symm.trans e2
  let A₂' : Set (Fin (n + M) → ℝ) := {z | z ∘ e2 ∈ A₂base}
  have hA₂' : IsCompactLimit D A₂' := by
    have hb : IsCompactLimit D A₂base :=
      (hA₂.prod_append (hzero_cl m₁)).prod_append hone_cl
    have hstep := (hb.cast_dim h2).preimage_equiv σ2
    have hEq : {z | z ∘ σ2 ∈ {y | y ∘ Fin.cast h2 ∈ A₂base}} = A₂' := by
      ext z
      have hfun : (z ∘ σ2) ∘ Fin.cast h2 = z ∘ e2 := by ext i; simp [σ2, Function.comp_apply]
      change (z ∘ σ2) ∘ Fin.cast h2 ∈ A₂base ↔ z ∘ e2 ∈ A₂base
      rw [hfun]
    rwa [hEq] at hstep
  -- Disjoint open definable neighborhoods `U₁'` (tag < 1/2) and `U₂'` (tag > 1/2).
  let p1 : Fin (n + m₁) → Fin (n + M) :=
    Fin.addCases (fun i ↦ Fin.castAdd M i)
      (fun j ↦ Fin.natAdd n (Fin.castAdd 1 (Fin.castAdd m₂ j)))
  let p2 : Fin (n + m₂) → Fin (n + M) :=
    Fin.addCases (fun i ↦ Fin.castAdd M i)
      (fun j ↦ Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd m₁ j)))
  let tagIdx : Fin (n + M) := Fin.natAdd n (Fin.natAdd (m₁ + m₂) (0 : Fin 1))
  let U₁' : Set (Fin (n + M) → ℝ) := {z | z ∘ p1 ∈ U₁} ∩ {z | z tagIdx < (1 / 2 : ℝ)}
  let U₂' : Set (Fin (n + M) → ℝ) := {z | z ∘ p2 ∈ U₂} ∩ {z | (1 / 2 : ℝ) < z tagIdx}
  have hU₁'_def : D.IsDefinable U₁' :=
    (hU₁_def.preimage_coord p1).inter
      (OMinimalStructure.IsDefinable.coord_lt_const D tagIdx (1 / 2))
  have hU₂'_def : D.IsDefinable U₂' :=
    (hU₂_def.preimage_coord p2).inter
      (OMinimalStructure.IsDefinable.const_lt_coord D (1 / 2) tagIdx)
  have hU₁'_open : IsOpen U₁' :=
    (hU₁_open.preimage (continuous_pi fun i ↦ continuous_apply (p1 i))).inter
      (isOpen_Iio.preimage (continuous_apply tagIdx))
  have hU₂'_open : IsOpen U₂' :=
    (hU₂_open.preimage (continuous_pi fun i ↦ continuous_apply (p2 i))).inter
      (isOpen_Ioi.preimage (continuous_apply tagIdx))
  refine ⟨M, A₁' ∪ A₂', U₁' ∪ U₂', hA₁'.union hA₂', hU₁'_def.union hU₂'_def,
    hU₁'_open.union hU₂'_open, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro (⟨y, ⟨hyA, hyU⟩, rfl⟩ | ⟨y, ⟨hyA, hyU⟩, rfl⟩)
    · let z : Fin (n + M) → ℝ :=
        (Fin.append (Fin.append y (fun _ : Fin m₂ ↦ (0 : ℝ))) (fun _ : Fin 1 ↦ (0 : ℝ))) ∘
          Fin.cast h1.symm
      have hzc : z ∘ Fin.cast h1 =
          Fin.append (Fin.append y (fun _ : Fin m₂ ↦ (0 : ℝ))) (fun _ : Fin 1 ↦ (0 : ℝ)) := by
        ext i; simp [z]
      refine ⟨z, ⟨Or.inl ?_, Or.inl ⟨?_, ?_⟩⟩, ?_⟩
      · change OMinimalStructure.splitLeft (z ∘ Fin.cast h1) ∈ _ ∧
            OMinimalStructure.splitRight (z ∘ Fin.cast h1) ∈ _
        rw [hzc]
        simp [hyA]
      · change z ∘ p1 ∈ U₁
        convert hyU using 1
        ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · have hc : Fin.cast h1.symm (Fin.castAdd M a) =
              Fin.castAdd 1 (Fin.castAdd m₂ (Fin.castAdd m₁ a)) := by ext; simp [M]
          simp [z, p1, hc]
        · have hc : Fin.cast h1.symm (Fin.natAdd n (Fin.castAdd 1 (Fin.castAdd m₂ b))) =
              Fin.castAdd 1 (Fin.castAdd m₂ (Fin.natAdd n b)) := by ext; simp [M]
          simp [z, p1, hc]
      · change z tagIdx < 1 / 2
        have ht : Fin.cast h1.symm tagIdx = Fin.natAdd ((n + m₁) + m₂) (0 : Fin 1) := by
          ext; simp [tagIdx, M]; omega
        simp only [z, Function.comp_apply, ht, Fin.append_right]
        norm_num
      · ext i
        have hi : Fin.cast h1.symm (Fin.castAdd M i) =
            Fin.castAdd 1 (Fin.castAdd m₂ (Fin.castAdd m₁ i)) := by ext; simp [M]
        simp [z, op_splitLeft_apply, hi]
    · let z : Fin (n + M) → ℝ :=
        (Fin.append (Fin.append y (fun _ : Fin m₁ ↦ (0 : ℝ))) (fun _ : Fin 1 ↦ (1 : ℝ))) ∘ e2.symm
      have hze : z ∘ e2 =
          Fin.append (Fin.append y (fun _ : Fin m₁ ↦ (0 : ℝ))) (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext i; simp [z]
      refine ⟨z, ⟨Or.inr ?_, Or.inr ⟨?_, ?_⟩⟩, ?_⟩
      · change z ∘ e2 ∈ A₂base
        rw [hze]; simp [A₂base, hyA]
      · change z ∘ p2 ∈ U₂
        convert hyU using 1
        ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [z, p2, e2]
        · simp [z, p2, e2]
      · change 1 / 2 < z tagIdx
        simp only [z, tagIdx, e2, Function.comp_apply, Equiv.coe_fn_symm_mk,
          Fin.addCases_right, Fin.append_right]
        norm_num
      · ext i; simp [z, e2, op_splitLeft_apply]
  · rintro ⟨z, ⟨hzA | hzA, hzU | hzU⟩, rfl⟩
    · refine Or.inl ⟨z ∘ p1, ⟨?_, hzU.1⟩, ?_⟩
      · convert hzA.1.1 using 1
        ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [p1, op_splitLeft_apply]; congr 1
        · simp [p1, op_splitLeft_apply]; congr 1
      · ext i; simp [op_splitLeft_apply, p1]
    · exfalso
      have h0 : z tagIdx = 0 := by
        have h := congrFun hzA.2 (0 : Fin 1)
        have ht : Fin.cast h1 (Fin.natAdd ((n + m₁) + m₂) (0 : Fin 1)) = tagIdx := by
          ext; simp [tagIdx, M]
        simpa [op_splitRight_apply, ht] using h
      have hgt : (1 / 2 : ℝ) < z tagIdx := hzU.2
      linarith
    · exfalso
      have h1_eq : z tagIdx = 1 := by
        have h := congrFun hzA.2 (0 : Fin 1)
        simpa [op_splitRight_apply, e2, tagIdx] using h
      have hlt : z tagIdx < (1 / 2 : ℝ) := hzU.2
      linarith
    · refine Or.inr ⟨z ∘ p2, ⟨?_, hzU.1⟩, ?_⟩
      · convert hzA.1.1 using 1
        ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [p2, e2, op_splitLeft_apply]
        · simp [p2, e2, op_splitLeft_apply]
      · ext i; simp [op_splitLeft_apply, p2]

theorem biUnion_finset {D : OMinimalStructure} {n : ℕ} {ι : Type*}
    (s : Finset ι) {F : ι → Set (Fin n → ℝ)} (hF : ∀ i ∈ s, IsProjOpenCompact D (F i)) :
    IsProjOpenCompact D (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty D n
  | insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x; simp
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem inter {D : OMinimalStructure} {n : ℕ} {X₁ X₂ : Set (Fin n → ℝ)}
    (hX₁ : IsProjOpenCompact D X₁) (hX₂ : IsProjOpenCompact D X₂) :
    IsProjOpenCompact D (X₁ ∩ X₂) := by
  obtain ⟨m₁, A₁, U₁, hA₁, hU₁_def, hU₁_open, rfl⟩ := hX₁
  obtain ⟨m₂, A₂, U₂, hA₂, hU₂_def, hU₂_open, rfl⟩ := hX₂
  let h1 : (n + m₁) + m₂ = n + (m₁ + m₂) := Nat.add_assoc n m₁ m₂
  let A₁' : Set (Fin (n + (m₁ + m₂)) → ℝ) :=
    {z | z ∘ Fin.cast h1 ∈ {w |
      OMinimalStructure.splitLeft w ∈ A₁ ∧ OMinimalStructure.splitRight w ∈ closedCube m₂}}
  have hA₁' : IsCompactLimit D A₁' :=
    (hA₁.prod_append (IsCompactLimit.of_closedCube D m₂)).cast_dim h1
  let h2 : (n + m₂) + m₁ = n + (m₁ + m₂) := by omega
  let e2 : Fin ((n + m₂) + m₁) ≃ Fin (n + (m₁ + m₂)) :=
    { toFun := Fin.addCases
        (Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) i)
          (fun j ↦ Fin.natAdd n (Fin.natAdd m₁ j)))
        (fun j ↦ Fin.natAdd n (Fin.castAdd m₂ j))
      invFun := Fin.addCases
        (fun i ↦ Fin.castAdd m₁ (Fin.castAdd m₂ i))
        (Fin.addCases (fun j ↦ Fin.natAdd (n + m₂) j)
          (fun j ↦ Fin.castAdd m₁ (Fin.natAdd n j)))
      left_inv := Fin.addCases (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
        (fun _ ↦ by simp)
      right_inv := Fin.addCases (fun _ ↦ by simp)
        (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) }
  let A₂base : Set (Fin ((n + m₂) + m₁) → ℝ) :=
    {w | OMinimalStructure.splitLeft w ∈ A₂ ∧ OMinimalStructure.splitRight w ∈ closedCube m₁}
  let σ2 : Fin (n + (m₁ + m₂)) ≃ Fin (n + (m₁ + m₂)) := (finCongr h2).symm.trans e2
  let A₂' : Set (Fin (n + (m₁ + m₂)) → ℝ) := {z | z ∘ e2 ∈ A₂base}
  have hA₂' : IsCompactLimit D A₂' := by
    have hstep := ((hA₂.prod_append (IsCompactLimit.of_closedCube D m₁)).cast_dim h2).preimage_equiv
      σ2
    have hEq : {z | z ∘ σ2 ∈ {y | y ∘ Fin.cast h2 ∈ A₂base}} = A₂' := by
      ext z
      have hfun : (z ∘ σ2) ∘ Fin.cast h2 = z ∘ e2 := by ext i; simp [σ2, Function.comp_apply]
      change (z ∘ σ2) ∘ Fin.cast h2 ∈ A₂base ↔ z ∘ e2 ∈ A₂base
      rw [hfun]
    rwa [hEq] at hstep
  let p1 : Fin (n + m₁) → Fin (n + (m₁ + m₂)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) i) (fun j ↦ Fin.natAdd n (Fin.castAdd m₂ j))
  let p2 : Fin (n + m₂) → Fin (n + (m₁ + m₂)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) i) (fun j ↦ Fin.natAdd n (Fin.natAdd m₁ j))
  let U' : Set (Fin (n + (m₁ + m₂)) → ℝ) := {z | z ∘ p1 ∈ U₁} ∩ {z | z ∘ p2 ∈ U₂}
  have hU'_def : D.IsDefinable U' :=
    (hU₁_def.preimage_coord p1).inter (hU₂_def.preimage_coord p2)
  have hU'_open : IsOpen U' :=
    (hU₁_open.preimage (continuous_pi fun i ↦ continuous_apply (p1 i))).inter
      (hU₂_open.preimage (continuous_pi fun i ↦ continuous_apply (p2 i)))
  refine ⟨m₁ + m₂, A₁' ∩ A₂', U', hA₁'.inter hA₂', hU'_def, hU'_open, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, A₁', A₂', A₂base, U', Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z₁, ⟨hz₁A, hz₁U⟩, hz₁⟩, ⟨z₂, ⟨hz₂A, hz₂U⟩, hz₂⟩⟩
    let z : Fin (n + (m₁ + m₂)) → ℝ :=
      Fin.append x (Fin.append (OMinimalStructure.splitRight z₁) (OMinimalStructure.splitRight z₂))
    have hzp1 : z ∘ p1 = z₁ := by
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have ha := congrFun hz₁ a; simpa [z, p1, op_splitLeft_apply] using ha.symm
      · simp [z, p1, op_splitRight_apply]
    have hzp2 : z ∘ p2 = z₂ := by
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have ha := congrFun hz₂ a; simpa [z, p2, op_splitLeft_apply] using ha.symm
      · simp [z, p2, op_splitRight_apply]
    refine ⟨z, ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hzp1.symm ▸ hz₁U, hzp2.symm ▸ hz₂U⟩, ?_⟩
    · convert hz₁A using 1
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have ha := congrFun hz₁ a
        simp only [op_splitLeft_apply, Function.comp_apply, z]
        have hc : Fin.cast h1 (Fin.castAdd m₂ (Fin.castAdd m₁ a)) = Fin.castAdd (m₁ + m₂) a := rfl
        rw [hc, Fin.append_left]; exact ha.symm
      · simp only [op_splitLeft_apply, Function.comp_apply, z]
        have hc : Fin.cast h1 (Fin.castAdd m₂ (Fin.natAdd n b)) =
            Fin.natAdd n (Fin.castAdd m₂ b) := by ext; simp
        rw [hc, Fin.append_right, Fin.append_left]; rfl
    · rw [mem_closedCube]; intro b
      have hb := (mem_closedCube.mp (hA₂.subset_closedCube hz₂A)) (Fin.natAdd n b)
      have hc : Fin.cast h1 (Fin.natAdd (n + m₁) b) = Fin.natAdd n (Fin.natAdd m₁ b) := by
        ext; simp; omega
      simpa [op_splitRight_apply, z, hc] using hb
    · convert hz₂A using 1
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have ha := congrFun hz₂ a
        simpa [op_splitLeft_apply, e2, z] using ha.symm
      · simp [op_splitLeft_apply, e2, z, op_splitRight_apply]
    · rw [mem_closedCube]; intro b
      have hb := (mem_closedCube.mp (hA₁.subset_closedCube hz₁A)) (Fin.natAdd n b)
      simpa [op_splitRight_apply, e2, z] using hb
    · ext i; simp [z, op_splitLeft_apply]
  · rintro ⟨z, ⟨⟨⟨hzA₁, _⟩, ⟨hzA₂, _⟩⟩, ⟨hzU₁, hzU₂⟩⟩, rfl⟩
    refine ⟨⟨z ∘ p1, ⟨?_, hzU₁⟩, ?_⟩, ⟨z ∘ p2, ⟨?_, hzU₂⟩, ?_⟩⟩
    · convert hzA₁ using 1
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp [p1, op_splitLeft_apply]; rfl
      · simp [p1, op_splitLeft_apply]; congr 1
    · ext i; simp [p1, op_splitLeft_apply]
    · convert hzA₂ using 1
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp [p2, e2, op_splitLeft_apply]
      · simp [p2, e2, op_splitLeft_apply]
    · ext i; simp [p2, op_splitLeft_apply]

/-- Fiber of `X ∈ ℰ_{p + q}(D)` at a fixed left prefix `c : Fin p → ℝ` lies in `ℰ_q(D)`. -/
theorem fiber_left {D : OMinimalStructure} {p q : ℕ} {X : Set (Fin (p + q) → ℝ)}
    (hX : IsProjOpenCompact D X) (c : Fin p → ℝ) :
    IsProjOpenCompact D {y : Fin q → ℝ | Fin.append c y ∈ X} := by
  by_cases hc : c ∈ closedCube p
  · have hc_cl : IsCompactLimit D ({c} : Set (Fin p → ℝ)) := by
      refine IsCompactLimit.definable_closed ?_ (by simpa using hc) isClosed_singleton
      have hEq : ({c} : Set (Fin p → ℝ)) = ⋂ i : Fin p, {w : Fin p → ℝ | w i = c i} := by
        ext w; simp [funext_iff]
      rw [hEq]
      exact OMinimalStructure.IsDefinable.iInter_fin fun i ↦
        OMinimalStructure.IsDefinable.coord_eq_const D i (c i)
    let S : Set (Fin (p + q) → ℝ) :=
      {z | OMinimalStructure.splitLeft z ∈ ({c} : Set _) ∧
        OMinimalStructure.splitRight z ∈ closedCube q}
    have hS : IsProjOpenCompact D S :=
      of_isCompactLimit (hc_cl.prod_append (IsCompactLimit.of_closedCube D q))
    let swap : Fin (q + p) ≃ Fin (p + q) :=
      { toFun := Fin.addCases (fun j ↦ Fin.natAdd p j) (fun i ↦ Fin.castAdd q i)
        invFun := Fin.addCases (fun i ↦ Fin.natAdd q i) (fun j ↦ Fin.castAdd p j)
        left_inv := Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
        right_inv := Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) }
    have hswap : IsProjOpenCompact D {z : Fin (q + p) → ℝ | z ∘ swap.symm ∈ X ∩ S} := by
      have h1 := (hX.inter hS).cast_dim (Nat.add_comm p q)
      let σ : Fin (q + p) ≃ Fin (q + p) := (finCongr (Nat.add_comm p q)).symm.trans swap.symm
      have h2 := h1.preimage_equiv σ
      have hEq : {z | z ∘ σ ∈ {y | y ∘ Fin.cast (Nat.add_comm p q) ∈ X ∩ S}} =
          {z | z ∘ swap.symm ∈ X ∩ S} := by
        ext z
        have hfun : (z ∘ σ) ∘ Fin.cast (Nat.add_comm p q) = z ∘ swap.symm := by
          ext i; simp [σ, Function.comp_apply]
        change (z ∘ σ) ∘ Fin.cast (Nat.add_comm p q) ∈ X ∩ S ↔ z ∘ swap.symm ∈ X ∩ S
        rw [hfun]
      rwa [hEq] at h2
    have hproj := hswap.proj_splitLeft
    have hEq : OMinimalStructure.splitLeft (p := q) (n := p) ''
        {z : Fin (q + p) → ℝ | z ∘ swap.symm ∈ X ∩ S} =
        {y : Fin q → ℝ | Fin.append c y ∈ X} := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, S, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, ⟨hzX, hzL, _⟩, rfl⟩
        have hz_eq : Fin.append c (OMinimalStructure.splitLeft (p := q) (n := p) z) =
            z ∘ swap.symm := by
          ext k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · have hi := congrFun hzL i
            simpa [op_splitLeft_apply, swap] using hi.symm
          · simp [op_splitLeft_apply, swap]
        rwa [hz_eq]
      · intro hy
        refine ⟨Fin.append y c, ⟨?_, ?_, ?_⟩, by ext j; simp [op_splitLeft_apply]⟩
        · convert hy using 1
          ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [swap]
        · ext i; simp [op_splitLeft_apply, swap]
        · rw [mem_closedCube]; intro j
          have hj := (mem_closedCube.mp (hX.subset_closedCube hy)) (Fin.natAdd p j)
          simpa [op_splitRight_apply, swap] using hj
    rwa [hEq] at hproj
  · have hemp : {y : Fin q → ℝ | Fin.append c y ∈ X} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      apply hc
      rw [mem_closedCube]; intro i
      have hi := (mem_closedCube.mp (hX.subset_closedCube hy)) (Fin.castAdd q i)
      simpa using hi
    rw [hemp]
    exact empty D q

private lemma isLocallyClosed_bandLower_aux {n' : ℕ} {B : Set (Fin n' → ℝ)}
    {f : (Fin n' → ℝ) → ℝ} (hB : IsLocallyClosed B) (hf : ContinuousOn f B) :
    IsLocallyClosed {z : Fin (n' + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n')} := by
  have hinit : Continuous (Fin.init : (Fin (n' + 1) → ℝ) → Fin n' → ℝ) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  let P : Set (Fin (n' + 1) → ℝ) := (Fin.init : (Fin (n' + 1) → ℝ) → Fin n' → ℝ) ⁻¹' B
  have hpre : IsLocallyClosed P := hB.preimage hinit
  have hcont : ContinuousOn (fun z : Fin (n' + 1) → ℝ ↦ z (Fin.last n') - f (Fin.init z)) P :=
    (continuous_apply (Fin.last n')).continuousOn.sub (hf.comp hinit.continuousOn fun _ hz ↦ hz)
  have hsub_open : IsOpen ((Subtype.val : P → Fin (n' + 1) → ℝ) ⁻¹'
      {z | f (Fin.init z) < z (Fin.last n')}) := by
    have hEq : (Subtype.val : P → Fin (n' + 1) → ℝ) ⁻¹'
        {z | f (Fin.init z) < z (Fin.last n')} =
        (fun w : P ↦ w.val (Fin.last n') - f (Fin.init w.val)) ⁻¹' Ioi 0 := by
      ext w; simp [sub_pos]
    rw [hEq]
    exact isOpen_Ioi.preimage (hcont.comp_continuous continuous_subtypeVal fun w ↦ w.property)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hsub_open
  have hEq : {z : Fin (n' + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n')} =
      P ∩ U := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzB, hlt⟩
      refine ⟨hzB, ?_⟩
      have : (⟨z, hzB⟩ : P) ∈ Subtype.val ⁻¹' U := by rw [hU_eq]; exact hlt
      exact this
    · rintro ⟨hzB, hzU⟩
      have : (⟨z, hzB⟩ : P) ∈ Subtype.val ⁻¹'
          {w | f (Fin.init w) < w (Fin.last n')} := by rw [← hU_eq]; exact hzU
      exact ⟨hzB, this⟩
  rw [hEq]
  exact hpre.inter hU_open.isLocallyClosed

private lemma isLocallyClosed_bandUpper_aux {n' : ℕ} {B : Set (Fin n' → ℝ)}
    {g : (Fin n' → ℝ) → ℝ} (hB : IsLocallyClosed B) (hg : ContinuousOn g B) :
    IsLocallyClosed {z : Fin (n' + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n') < g (Fin.init z)} := by
  have hinit : Continuous (Fin.init : (Fin (n' + 1) → ℝ) → Fin n' → ℝ) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  let P : Set (Fin (n' + 1) → ℝ) := (Fin.init : (Fin (n' + 1) → ℝ) → Fin n' → ℝ) ⁻¹' B
  have hpre : IsLocallyClosed P := hB.preimage hinit
  have hcont : ContinuousOn (fun z : Fin (n' + 1) → ℝ ↦ g (Fin.init z) - z (Fin.last n')) P :=
    (hg.comp hinit.continuousOn fun _ hz ↦ hz).sub (continuous_apply (Fin.last n')).continuousOn
  have hsub_open : IsOpen ((Subtype.val : P → Fin (n' + 1) → ℝ) ⁻¹'
      {z | z (Fin.last n') < g (Fin.init z)}) := by
    have hEq : (Subtype.val : P → Fin (n' + 1) → ℝ) ⁻¹'
        {z | z (Fin.last n') < g (Fin.init z)} =
        (fun w : P ↦ g (Fin.init w.val) - w.val (Fin.last n')) ⁻¹' Ioi 0 := by
      ext w; simp [sub_pos]
    rw [hEq]
    exact isOpen_Ioi.preimage (hcont.comp_continuous continuous_subtypeVal fun w ↦ w.property)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hsub_open
  have hEq : {z : Fin (n' + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n') < g (Fin.init z)} =
      P ∩ U := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzB, hlt⟩
      refine ⟨hzB, ?_⟩
      have : (⟨z, hzB⟩ : P) ∈ Subtype.val ⁻¹' U := by rw [hU_eq]; exact hlt
      exact this
    · rintro ⟨hzB, hzU⟩
      have : (⟨z, hzB⟩ : P) ∈ Subtype.val ⁻¹'
          {w | w (Fin.last n') < g (Fin.init w)} := by rw [← hU_eq]; exact hzU
      exact ⟨hzB, this⟩
  rw [hEq]
  exact hpre.inter hU_open.isLocallyClosed

/-- Every `C^k` smooth cell is locally closed (`IsLocallyClosed`). -/
theorem isLocallyClosed_of_isSmoothCell {D : OMinimalStructure} {k n : ℕ}
    {τ : OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)} (hC : D.IsSmoothCell k τ C) :
    IsLocallyClosed C := by
  induction hC with
  | nil => exact isOpen_univ.isLocallyClosed
  | graph hB hf ih =>
    rename_i n' τ' B f
    have hinit : Continuous (Fin.init : (Fin (n' + 1) → ℝ) → Fin n' → ℝ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hpre := ih.preimage hinit
    let G : Set (Fin (n' + 1) → ℝ) :=
      {z | Fin.init z ∈ B ∧ z (Fin.last n') = f (Fin.init z)}
    have hEq : G = (Fin.init ⁻¹' B) ∩ closure G := by
      refine Subset.antisymm (fun z hz ↦ ⟨hz.1, subset_closure hz⟩) ?_
      rintro z ⟨hzB, hzcl⟩
      refine ⟨hzB, ?_⟩
      have hcont : ContinuousAt (fun w : Fin (n' + 1) → ℝ ↦ w (Fin.last n')) z :=
        (continuous_apply (Fin.last n')).continuousAt
      have hf_cont : ContinuousWithinAt (fun w : Fin (n' + 1) → ℝ ↦ f (Fin.init w))
          (Fin.init ⁻¹' B) z :=
        (hf.continuousOn (Fin.init z) hzB).comp hinit.continuousWithinAt (fun _ hw ↦ hw)
      have hG_sub : G ⊆ Fin.init ⁻¹' B := fun _ hw ↦ hw.1
      have h1 : Tendsto (fun w : Fin (n' + 1) → ℝ ↦ w (Fin.last n')) (𝓝[G] z)
          (𝓝 (z (Fin.last n'))) := hcont.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun w : Fin (n' + 1) → ℝ ↦ f (Fin.init w)) (𝓝[G] z)
          (𝓝 (f (Fin.init z))) := hf_cont.mono hG_sub
      have heq_ev : (fun w : Fin (n' + 1) → ℝ ↦ w (Fin.last n')) =ᶠ[𝓝[G] z]
          (fun w : Fin (n' + 1) → ℝ ↦ f (Fin.init w)) :=
        eventually_nhdsWithin_of_forall fun _ hw ↦ hw.2
      have hne : (𝓝[G] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzcl
      exact tendsto_nhds_unique (h1.congr' heq_ev) h2
    change IsLocallyClosed G
    rw [hEq]
    exact hpre.inter isClosed_closure.isLocallyClosed
  | @bandOpen n' _ _ _ ih =>
    have hinit : Continuous (Fin.init : (Fin (n' + 1) → ℝ) → Fin n' → ℝ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    exact ih.preimage hinit
  | bandLower _ hf ih => exact isLocallyClosed_bandLower_aux ih hf.continuousOn
  | bandUpper _ hg ih => exact isLocallyClosed_bandUpper_aux ih hg.continuousOn
  | @bandBounded n' τ' B f g _ hf hg _ ih =>
    have h1 := isLocallyClosed_bandLower_aux ih hf.continuousOn
    have h2 := isLocallyClosed_bandUpper_aux ih hg.continuousOn
    have hEq : {z : Fin (n' + 1) → ℝ |
        Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n') ∧ z (Fin.last n') < g (Fin.init z)} =
        {z : Fin (n' + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n')} ∩
        {z : Fin (n' + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n') < g (Fin.init z)} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]
    exact h1.inter h2

/-- Every `D`-definable subset of `closedCube n` belongs to `ℰ_n(D)`. -/
theorem of_definable_subset_closedCube {D : OMinimalStructure} {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX_def : D.IsDefinable X) (hX_sub : X ⊆ closedCube n) :
    IsProjOpenCompact D X := by
  classical
  obtain ⟨𝒟, h𝒟, hcomp⟩ := OMinimalStructure.exists_cellPartition_smooth (D := D) (k := 0)
    (Nat.zero_le 2) {X} (fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact hX_def)
  let 𝒟X : Finset (Set (Fin n → ℝ)) := 𝒟.filter (fun C ↦ C ⊆ X)
  have hX_eq : X = ⋃ C ∈ 𝒟X, C := by
    ext x
    simp only [Set.mem_iUnion, 𝒟X, Finset.mem_filter]
    constructor
    · intro hx
      have huniv : x ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2.symm ▸ Set.mem_univ x
      obtain ⟨C, hC𝒟, hxC⟩ := Set.mem_iUnion₂.mp huniv
      rcases hcomp C hC𝒟 X (Finset.mem_singleton_self X) with hsub | hdisj
      · exact ⟨C, ⟨hC𝒟, hsub⟩, hxC⟩
      · exact (Set.disjoint_left.mp hdisj hxC hx).elim
    · rintro ⟨C, ⟨_, hsub⟩, hxC⟩
      exact hsub hxC
  rw [hX_eq]
  refine biUnion_finset 𝒟X fun C hC ↦ ?_
  obtain ⟨hC𝒟, hC_subX⟩ := Finset.mem_filter.mp hC
  obtain ⟨τ, hC_cell⟩ := h𝒟.1 C hC𝒟
  have hC_lc : IsLocallyClosed C := isLocallyClosed_of_isSmoothCell hC_cell
  have hC_def : D.IsDefinable C := hC_cell.isDefinable
  have hcl_sub : closure C ⊆ closedCube n :=
    closure_minimal (hC_subX.trans hX_sub) (isClosed_closedCube n)
  have hcl_lim : IsCompactLimit D (closure C) :=
    IsCompactLimit.definable_closed hC_def.closure hcl_sub isClosed_closure
  have hU_open : IsOpen (closure C \ C)ᶜ := by
    obtain ⟨U₀, Z₀, hU₀, hZ₀, hC_eq0⟩ := hC_lc
    have hcl_sub_Z : closure C ⊆ Z₀ := closure_minimal (hC_eq0 ▸ Set.inter_subset_right) hZ₀
    have hdiff_eq : closure C \ C = closure C ∩ U₀ᶜ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨hcl, hnot⟩
        exact ⟨hcl, fun hxU ↦ hnot (hC_eq0.symm ▸ ⟨hxU, hcl_sub_Z hcl⟩)⟩
      · rintro ⟨hcl, hnotU⟩
        exact ⟨hcl, fun hxC ↦ hnotU ((hC_eq0 ▸ hxC).1)⟩
    rw [hdiff_eq]
    exact (isClosed_closure.inter hU₀.isClosed_compl).isOpen_compl
  have hU_def : D.IsDefinable (closure C \ C)ᶜ := (hC_def.closure.sdiff hC_def).compl
  have hC_eq : C = closure C ∩ (closure C \ C)ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    exact ⟨fun hx ↦ ⟨subset_closure hx, fun h ↦ h.2 hx⟩, fun ⟨hcl, hnot⟩ ↦ by tauto⟩
  rw [hC_eq]
  exact (of_isCompactLimit hcl_lim).inter_open_definable hU_def hU_open

/-- Every `D`-definable `C¹` nowhere-vanishing Rolle leaf `(U, a, L)` has its squashed image
`OMinimalStructure.squashPi '' L` in `ℰ_n(D)`. -/
theorem of_squashPi_rolleLeaf {D : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → Fin n → ℝ} {L : Set (Fin n → ℝ)}
    (hU_def : D.IsDefinable U) (hU_open : IsOpen U)
    (ha_def : D.IsDefinableMap U a) (ha_cd : ContDiffOn ℝ 1 a U)
    (ha_nz : ∀ y ∈ U, a y ≠ 0) (hL : IsRolleLeaf U a L) :
    IsProjOpenCompact D (OMinimalStructure.squashPi '' L) := by
  have hA : IsCompactLimit D (closure (OMinimalStructure.squashPi '' L)) :=
    IsCompactLimit.closure_squashPi_rolleLeaf hU_def hU_open ha_def ha_cd ha_nz hL
  let V : Set (Fin n → ℝ) :=
    {x ∈ OMinimalStructure.unitCube n | OMinimalStructure.unsquashPi x ∈ U}
  have hV_def : D.IsDefinable V :=
    OMinimalStructure.IsDefinable.preimage_map (OMinimalStructure.IsDefinableMap.unsquashPi D n)
      hU_def
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt OMinimalStructure.unsquashPi x :=
      (OMinimalStructure.contDiffOn_unsquashPi n).continuousOn.continuousAt
        ((OMinimalStructure.isOpen_unitCube n).mem_nhds hx.1)
    exact Filter.inter_mem ((OMinimalStructure.isOpen_unitCube n).mem_nhds hx.1)
      (hcont (hU_open.mem_nhds hx.2))
  have hEq : OMinimalStructure.squashPi '' L =
      closure (OMinimalStructure.squashPi '' L) ∩ V := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, V, Set.mem_sep_iff]
    constructor
    · rintro ⟨y, hyL, rfl⟩
      exact ⟨subset_closure ⟨y, hyL, rfl⟩, OMinimalStructure.squashPi_mem_unitCube y, by
        rw [OMinimalStructure.unsquashPi_squashPi]; exact hL.1 hyL⟩
    · rintro ⟨hx_cl, hx_cube, hxU⟩
      let y : Fin n → ℝ := OMinimalStructure.unsquashPi x
      have hy_cl : y ∈ closure L := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hcont : ContinuousAt OMinimalStructure.unsquashPi x :=
          (OMinimalStructure.contDiffOn_unsquashPi n).continuousOn.continuousAt
            ((OMinimalStructure.isOpen_unitCube n).mem_nhds hx_cube)
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
        obtain ⟨x', ⟨y', hy'L, rfl⟩, hxx'⟩ := Metric.mem_closure_iff.mp hx_cl δ hδ
        refine ⟨y', hy'L, ?_⟩
        have h1 := hδ_ball (dist_comm x (OMinimalStructure.squashPi y') ▸ hxx')
        rw [OMinimalStructure.unsquashPi_squashPi] at h1
        exact dist_comm y' y ▸ h1
      have hyL : y ∈ L := by
        obtain ⟨F, hF_cl, hF_eq⟩ := isClosed_induced_iff.mp hL.2.2.1
        have hLF : L ⊆ F := fun z hz ↦ by
          have hz' : (⟨z, hL.1 hz⟩ : U) ∈ Subtype.val ⁻¹' F := by rw [hF_eq]; exact hz
          exact hz'
        have hyF : y ∈ F := closure_minimal hLF hF_cl hy_cl
        have hy' : (⟨y, hxU⟩ : U) ∈ Subtype.val ⁻¹' L := by rw [← hF_eq]; exact hyF
        exact hy'
      exact ⟨y, hyL, OMinimalStructure.squashPi_unsquashPi hx_cube⟩
  rw [hEq]
  exact (of_isCompactLimit hA).inter_open_definable hV_def hV_open

/-! ### 3. Monotone Exhaustion, Uniform Components, and Frontier Measure-Zero -/

/-- Monotone increasing union of sets with `≤ N` connected components has `≤ N` connected
components. -/
theorem hasBoundedComponents_iUnion_monotone {E : Type*} [TopologicalSpace E] {N : ℕ}
    {F : ℕ → Set E} (hmono : Monotone F) (hbdd : ∀ j, HasBoundedComponents N (F j)) :
    HasBoundedComponents N (⋃ j, F j) := by
  classical
  let U : Set E := ⋃ j, F j
  let P : ℕ → Prop := fun m ↦ ∃ t : Finset E, t.card = m ∧ (t : Set E) ⊆ U ∧
    ∀ a ∈ t, ∀ b ∈ t, a ≠ b → b ∉ connectedComponentIn U a
  have hnot : ¬ P (N + 1) := by
    rintro ⟨t, hcard, htU, hsep⟩
    have hidx : ∀ a : {a // a ∈ t}, ∃ j, a.val ∈ F j := fun a ↦ Set.mem_iUnion.mp (htU a.property)
    choose idx hidx_mem using hidx
    let M : ℕ := t.attach.sup idx
    have htFM : (t : Set E) ⊆ F M := fun a ha ↦
      hmono (Finset.le_sup (f := idx) (Finset.mem_attach t ⟨a, ha⟩)) (hidx_mem ⟨a, ha⟩)
    obtain ⟨s, hscard, _, hscov⟩ := hbdd M
    have hmap_ex : ∀ a : E, ∃ y : E, a ∈ t → y ∈ s ∧ y ∈ connectedComponentIn (F M) a := by
      intro a
      by_cases ha : a ∈ t
      · obtain ⟨y, hys, hyc⟩ := hscov a (htFM ha)
        exact ⟨y, fun _ ↦ ⟨hys, hyc⟩⟩
      · exact ⟨a, fun h ↦ (ha h).elim⟩
    choose f hf using hmap_ex
    have hlt : s.card < t.card := by omega
    obtain ⟨a, ha, b, hb, hab, hfab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (fun a ha ↦ (hf a ha).1)
    have hya : f a ∈ connectedComponentIn (F M) a := (hf a ha).2
    have hyb : f a ∈ connectedComponentIn (F M) b := hfab ▸ (hf b hb).2
    have hca : connectedComponentIn (F M) a = connectedComponentIn (F M) (f a) :=
      connectedComponentIn_eq hya
    have hcb : connectedComponentIn (F M) b = connectedComponentIn (F M) (f a) :=
      connectedComponentIn_eq hyb
    have hba_FM : b ∈ connectedComponentIn (F M) a := by
      rw [hca, ← hcb]; exact mem_connectedComponentIn (htFM hb)
    exact hsep a ha b hb hab (connectedComponentIn_mono a (Set.subset_iUnion F M) hba_FM)
  let m : ℕ := Nat.findGreatest P N
  have hm_le : m ≤ N := Nat.findGreatest_le N
  have hm_P : P m := Nat.findGreatest_spec (Nat.zero_le N)
    ⟨∅, rfl, by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨s, hscard, hsU, hssep⟩ := hm_P
  refine ⟨s, hscard.le.trans hm_le, hsU, fun x hxU ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hx_not_s : x ∉ s := fun hxs ↦ hnone x hxs (mem_connectedComponentIn hxU)
  have hP_succ : P (m + 1) := by
    refine ⟨insert x s, by rw [Finset.card_insert_of_notMem hx_not_s, hscard],
      fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hxU) (hsU ·),
      fun a ha b hb hab hbc ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has
    · rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hab rfl
      · exact hnone b hbs hbc
    · rcases Finset.mem_insert.mp hb with heq | hbs
      · rw [heq] at hbc
        have hsym : a ∈ connectedComponentIn U x := by
          rw [← connectedComponentIn_eq hbc]; exact mem_connectedComponentIn (hsU has)
        exact hnone a has hsym
      · exact hssep a has b hbs hab hbc
  rcases eq_or_lt_of_le hm_le with heq | hlt
  · exact hnot (heq ▸ hP_succ)
  · exact absurd (Nat.le_findGreatest hlt hP_succ) (Nat.not_succ_le_self m)

/-- **Monotone Compact-Limit Exhaustion for `ℰ_n(D)`**: for every `X ∈ ℰ_n(D)`, there exists
`B ∈ ℋ_{1 + n}(D)` such that the fibers `X_j := {x | Fin.append (fun _ ↦ 1 / (j + 2)) x ∈ B}`
are monotonically increasing subsets of `X` with `⋃ j, X_j = X`. -/
theorem exists_monotone_compactLimit_exhaustion {D : OMinimalStructure} {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsProjOpenCompact D X) :
    ∃ B : Set (Fin (1 + n) → ℝ), IsCompactLimit D B ∧
      let X_seq : ℕ → Set (Fin n → ℝ) :=
        fun j ↦ {x | Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) x ∈ B}
      (∀ j, X_seq j ⊆ X) ∧ Monotone X_seq ∧ ⋃ j, X_seq j = X := by
  obtain ⟨m, A, U, hA, hU_def, hU_open, rfl⟩ := hX
  let d : ℕ := n + m
  -- Build the closed definable set `E := {(t, z) ∈ closedCube (1 + d) | 0 ≤ t ∧ B(z, t) ⊆ U}`.
  let E : Set (Fin (1 + d) → ℝ) :=
    {q ∈ closedCube (1 + d) | 0 ≤ q (Fin.castAdd d (0 : Fin 1)) ∧
      ∀ w : Fin d → ℝ,
        dist w (OMinimalStructure.splitRight (p := 1) (n := d) q) <
          q (Fin.castAdd d (0 : Fin 1)) → w ∈ U}
  have hE_def : D.IsDefinable E := by
    let bad : Set (Fin ((1 + d) + d) → ℝ) :=
      {u | dist (OMinimalStructure.splitRight (p := 1 + d) (n := d) u)
          (OMinimalStructure.splitRight (p := 1) (n := d)
            (OMinimalStructure.splitLeft (p := 1 + d) (n := d) u)) <
          u (Fin.castAdd d (Fin.castAdd d (0 : Fin 1))) ∧
        OMinimalStructure.splitRight (p := 1 + d) (n := d) u ∉ U}
    have hbad_def : D.IsDefinable bad := by
      let σd : Fin ((d + d) + 1) → Fin ((1 + d) + d) :=
        Fin.lastCases (Fin.castAdd d (Fin.castAdd d (0 : Fin 1)))
          (Fin.addCases (fun i ↦ Fin.natAdd (1 + d) i)
            (fun i ↦ Fin.castAdd d (Fin.natAdd 1 i)))
      have h1 : D.IsDefinable {u : Fin ((1 + d) + d) → ℝ |
          dist (OMinimalStructure.splitRight (p := 1 + d) (n := d) u)
            (OMinimalStructure.splitRight (p := 1) (n := d)
              (OMinimalStructure.splitLeft (p := 1 + d) (n := d) u)) <
            u (Fin.castAdd d (Fin.castAdd d (0 : Fin 1)))} :=
        ((OMinimalStructure.IsDefinable.dist_lt D d).preimage_coord σd).of_eq (by
          ext u
          simp only [Set.mem_ofPred_eq]
          have hL : OMinimalStructure.splitLeft (Fin.init (u ∘ σd)) =
              OMinimalStructure.splitRight (p := 1 + d) (n := d) u := by
            ext i; simp [op_splitLeft_apply, op_splitRight_apply, Fin.init, σd]
          have hR : OMinimalStructure.splitRight (Fin.init (u ∘ σd)) =
              OMinimalStructure.splitRight (p := 1) (n := d)
                (OMinimalStructure.splitLeft (p := 1 + d) (n := d) u) := by
            ext i
            simp only [op_splitLeft_apply, op_splitRight_apply, Fin.init, Function.comp_apply,
              σd, Fin.lastCases_castSucc, Fin.addCases_right]
          have hlast : (u ∘ σd) (Fin.last (d + d)) =
              u (Fin.castAdd d (Fin.castAdd d (0 : Fin 1))) := by simp [σd]
          rw [hL, hR, hlast])
      have h2 : D.IsDefinable {u : Fin ((1 + d) + d) → ℝ |
          OMinimalStructure.splitRight (p := 1 + d) (n := d) u ∉ U} :=
        hU_def.compl.preimage_splitRight
      exact h1.inter h2
    have hball_def : D.IsDefinable {q : Fin (1 + d) → ℝ | ∀ w : Fin d → ℝ,
        dist w (OMinimalStructure.splitRight (p := 1) (n := d) q) <
          q (Fin.castAdd d (0 : Fin 1)) → w ∈ U} := by
      refine hbad_def.exists_append.compl.of_eq (Set.ext fun q ↦ ?_)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bad, OMinimalStructure.splitLeft_append,
        OMinimalStructure.splitRight_append, Fin.append_left]
      push Not
      rfl
    exact ((isDefinable_closedCube D (1 + d)).inter
      ((OMinimalStructure.IsDefinable.const_le_coord D 0 (Fin.castAdd d (0 : Fin 1))).inter
        hball_def)).of_eq (by ext q; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq])
  have hE_cl : IsClosed E := by
    rw [← isSeqClosed_iff_isClosed]
    intro q_seq q hqE hconv
    refine ⟨(isClosed_closedCube (1 + d)).mem_of_tendsto hconv (Eventually.of_forall fun k ↦
      (hqE k).1), ?_, ?_⟩
    · exact ge_of_tendsto ((continuous_apply (Fin.castAdd d (0 : Fin 1))).continuousAt.tendsto.comp
        hconv) (Eventually.of_forall fun k ↦ (hqE k).2.1)
    · intro w hw
      let η : ℝ := (q (Fin.castAdd d (0 : Fin 1)) -
        dist w (OMinimalStructure.splitRight (p := 1) (n := d) q)) / 2
      have hη : 0 < η := half_pos (sub_pos.mpr hw)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) η hη
      have h1 : |q_seq N (Fin.castAdd d (0 : Fin 1)) - q (Fin.castAdd d (0 : Fin 1))| < η := by
        have h := (dist_le_pi_dist (q_seq N) q (Fin.castAdd d (0 : Fin 1))).trans_lt (hN N le_rfl)
        rwa [Real.dist_eq] at h
      have h2 : dist (OMinimalStructure.splitRight (p := 1) (n := d) (q_seq N))
          (OMinimalStructure.splitRight (p := 1) (n := d) q) < η :=
        (dist_splitRight_le (q_seq N) q).trans_lt (hN N le_rfl)
      have hdw : dist w (OMinimalStructure.splitRight (p := 1) (n := d) (q_seq N)) <
          q_seq N (Fin.castAdd d (0 : Fin 1)) := by
        have htr := dist_triangle w (OMinimalStructure.splitRight (p := 1) (n := d) q)
          (OMinimalStructure.splitRight (p := 1) (n := d) (q_seq N))
        rw [dist_comm (OMinimalStructure.splitRight q) (OMinimalStructure.splitRight (q_seq N))]
          at htr
        have hab := (abs_lt.mp h1).1
        have hη_eq : η = (q (Fin.castAdd d (0 : Fin 1)) -
            dist w (OMinimalStructure.splitRight (p := 1) (n := d) q)) / 2 := rfl
        linarith
      exact (hqE N).2.2 w hdw
  have hE_lim : IsCompactLimit D E :=
    IsCompactLimit.definable_closed hE_def (fun _ h ↦ h.1) hE_cl
  let B_big : Set (Fin (1 + d) → ℝ) :=
    {q | OMinimalStructure.splitLeft q ∈ closedCube 1 ∧
      OMinimalStructure.splitRight q ∈ A} ∩ E
  have hB_big : IsCompactLimit D B_big :=
    ((IsCompactLimit.of_closedCube D 1).prod_append hA).inter hE_lim
  let hdim : 1 + (n + m) = (1 + n) + m := (Nat.add_assoc 1 n m).symm
  let B : Set (Fin (1 + n) → ℝ) :=
    OMinimalStructure.splitLeft (p := 1 + n) (n := m) '' {q | q ∘ Fin.cast hdim ∈ B_big}
  have hB_lim : IsCompactLimit D B := (hB_big.cast_dim hdim).proj_splitLeft
  have hcast0 : Fin.cast hdim (Fin.castAdd d (0 : Fin 1)) =
      Fin.castAdd m (Fin.castAdd n (0 : Fin 1)) := by ext; simp [d]
  have hcasti : ∀ i : Fin n, Fin.cast hdim (Fin.natAdd 1 (Fin.castAdd m i)) =
      Fin.castAdd m (Fin.natAdd 1 i) := fun i ↦ by ext; simp
  refine ⟨B, hB_lim, ?_, ?_, ?_⟩
  · -- `X_seq j ⊆ X`
    intro j x hx
    obtain ⟨q, hq, hqx⟩ := hx
    have hqA : OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim) ∈ A := hq.1.2
    have hqU : OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim) ∈ U := by
      apply hq.2.2.2
      rw [dist_self]
      have ht : (q ∘ Fin.cast hdim) (Fin.castAdd d (0 : Fin 1)) = 1 / ((j : ℝ) + 2) := by
        have h0 := congrFun hqx (Fin.castAdd n (0 : Fin 1))
        simpa [op_splitLeft_apply, hcast0] using h0
      rw [ht]; positivity
    refine ⟨OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim), ⟨hqA, hqU⟩, ?_⟩
    ext i
    have hi := congrFun hqx (Fin.natAdd 1 i)
    simpa [op_splitLeft_apply, op_splitRight_apply, hcasti i] using hi
  · -- `Monotone X_seq`
    intro j₁ j₂ hj x hx
    obtain ⟨q, hq, hqx⟩ := hx
    have hle : (1 : ℝ) / ((j₂ : ℝ) + 2) ≤ 1 / ((j₁ : ℝ) + 2) := by
      gcongr
    let y : Fin d → ℝ := OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim)
    let q' : Fin ((1 + n) + m) → ℝ :=
      Fin.append (fun _ : Fin 1 ↦ 1 / ((j₂ : ℝ) + 2)) y ∘ Fin.cast hdim.symm
    have hq'c : q' ∘ Fin.cast hdim = Fin.append (fun _ : Fin 1 ↦ 1 / ((j₂ : ℝ) + 2)) y := by
      ext i; simp [q']
    have hq_t : (q ∘ Fin.cast hdim) (Fin.castAdd d (0 : Fin 1)) = 1 / ((j₁ : ℝ) + 2) := by
      have h0 := congrFun hqx (Fin.castAdd n (0 : Fin 1))
      simpa [op_splitLeft_apply, hcast0] using h0
    refine ⟨q', ?_, ?_⟩
    · change q' ∘ Fin.cast hdim ∈ B_big
      rw [hq'c]
      have ht_mem : (1 : ℝ) / ((j₂ : ℝ) + 2) ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · have : (0 : ℝ) < 1 / ((j₂ : ℝ) + 2) := by positivity
          linarith
        · rw [div_le_one (by positivity)]; linarith
      refine ⟨⟨by rw [mem_closedCube]; intro _; simpa [op_splitLeft_apply, d] using ht_mem,
        by simpa using hq.1.2⟩,
        ⟨?_, by simp only [Fin.append_left, one_div, inv_nonneg]; positivity, fun w hw ↦ ?_⟩⟩
      · rw [mem_closedCube]; intro k
        refine Fin.addCases (fun _ ↦ by simpa [d] using ht_mem) (fun i ↦ ?_) k
        simpa [y, op_splitRight_apply, d] using
          (mem_closedCube.mp hq.2.1) (Fin.natAdd 1 i)
      · simp only [OMinimalStructure.splitRight_append] at hw
        have h0' : Fin.append (fun _ : Fin 1 ↦ 1 / ((j₂ : ℝ) + 2)) y
            (Fin.castAdd d (0 : Fin 1)) = 1 / ((j₂ : ℝ) + 2) := by simp [d]
        rw [h0'] at hw
        exact hq.2.2.2 w (hw.trans_le (hq_t ▸ hle))
    · ext k
      refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) k
      · have ha0 : a = 0 := Subsingleton.elim a 0
        subst ha0
        have hc : Fin.cast hdim.symm (Fin.castAdd m (Fin.castAdd n (0 : Fin 1))) =
            Fin.castAdd d (0 : Fin 1) := rfl
        simp [q', op_splitLeft_apply, hc, d]
      · have hc : Fin.cast hdim.symm (Fin.castAdd m (Fin.natAdd 1 i)) =
            Fin.natAdd 1 (Fin.castAdd m i) := by ext; simp
        have hi := congrFun hqx (Fin.natAdd 1 i)
        simpa [q', y, op_splitLeft_apply, op_splitRight_apply, hc, hcasti i] using hi
  · -- `⋃ j, X_seq j = X`
    refine Subset.antisymm (Set.iUnion_subset fun j x hx ↦ ?_) ?_
    · obtain ⟨q, hq, hqx⟩ := hx
      have hqU : OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim) ∈ U := by
        apply hq.2.2.2
        rw [dist_self]
        have h0 := congrFun hqx (Fin.castAdd n (0 : Fin 1))
        have ht : (q ∘ Fin.cast hdim) (Fin.castAdd d (0 : Fin 1)) = 1 / ((j : ℝ) + 2) := by
          simpa [op_splitLeft_apply, hcast0] using h0
        rw [ht]; positivity
      refine ⟨OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim), ⟨hq.1.2, hqU⟩, ?_⟩
      ext i
      have hi := congrFun hqx (Fin.natAdd 1 i)
      simpa [op_splitLeft_apply, op_splitRight_apply, hcasti i] using hi
    · rintro _ ⟨y, ⟨hyA, hyU⟩, rfl⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / δ)
      have hj_lt : 1 / ((j : ℝ) + 2) < δ := by
        have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 / δ < (j : ℝ) + 2 := by linarith
        have h2 := (div_lt_iff₀ hδ).mp h1
        linarith
      let q : Fin ((1 + n) + m) → ℝ :=
        Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) y ∘ Fin.cast hdim.symm
      have hqc : q ∘ Fin.cast hdim = Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) y := by
        ext i; simp [q]
      have ht_mem : (1 : ℝ) / ((j : ℝ) + 2) ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
          linarith
        · rw [div_le_one (by positivity)]; linarith
      refine Set.mem_iUnion.mpr ⟨j, q, ?_, ?_⟩
      · change q ∘ Fin.cast hdim ∈ B_big
        rw [hqc]
        have h0' : Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) y
            (Fin.castAdd d (0 : Fin 1)) = 1 / ((j : ℝ) + 2) := by simp [d]
        refine ⟨⟨by rw [mem_closedCube]; intro _; simpa [op_splitLeft_apply, d] using ht_mem,
          by simpa using hyA⟩, ⟨?_, by rw [h0']; positivity, fun w hw ↦ ?_⟩⟩
        · rw [mem_closedCube]; intro k
          refine Fin.addCases (fun _ ↦ by simpa [d] using ht_mem) (fun i ↦ ?_) k
          simpa [d] using (mem_closedCube.mp (hA.subset_closedCube hyA)) i
        · simp only [OMinimalStructure.splitRight_append] at hw
          rw [h0'] at hw
          exact hball (Metric.mem_ball.mpr (hw.trans hj_lt))
      · ext k
        refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) k
        · have ha0 : a = 0 := Subsingleton.elim a 0
          subst ha0
          have hc : Fin.cast hdim.symm (Fin.castAdd m (Fin.castAdd n (0 : Fin 1))) =
              Fin.castAdd d (0 : Fin 1) := rfl
          simp [q, op_splitLeft_apply, hc, d]
        · have hc : Fin.cast hdim.symm (Fin.castAdd m (Fin.natAdd 1 i)) =
              Fin.natAdd 1 (Fin.castAdd m i) := by ext; simp
          simp [q, op_splitLeft_apply, hc]

/-- **Uniform Fiber Component Bound for `ℰ_{p + q}(D)`**: for every `X ∈ ℰ_{p + q}(D)`, there
exists a single `N : ℕ` bounding the number of connected components of every fiber
`{y : Fin q → ℝ | Fin.append x y ∈ X}` uniformly in `x : Fin p → ℝ`. -/
theorem uniform_fiber_components {D : OMinimalStructure} {p q : ℕ}
    {X : Set (Fin (p + q) → ℝ)} (hX : IsProjOpenCompact D X) :
    ∃ N : ℕ, ∀ x : Fin p → ℝ,
      HasBoundedComponents N {y : Fin q → ℝ | Fin.append x y ∈ X} := by
  obtain ⟨B, hB, _, hmono, hiUnion⟩ := hX.exists_monotone_compactLimit_exhaustion
  let hdim : 1 + (p + q) = (1 + p) + q := (Nat.add_assoc 1 p q).symm
  have hB' : IsCompactLimit D {z : Fin ((1 + p) + q) → ℝ | z ∘ Fin.cast hdim ∈ B} :=
    hB.cast_dim hdim
  obtain ⟨N, hN⟩ := hB'.uniform_fiber_components
  refine ⟨N, fun x ↦ ?_⟩
  let F : ℕ → Set (Fin q → ℝ) := fun j ↦
    {y : Fin q → ℝ | Fin.append (Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) x) y ∈
      {z : Fin ((1 + p) + q) → ℝ | z ∘ Fin.cast hdim ∈ B}}
  have hF_eq : ∀ j, F j = {y : Fin q → ℝ |
      Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) (Fin.append x y) ∈ B} := by
    intro j; ext y
    have hfun : Fin.append (Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) x) y ∘ Fin.cast hdim =
        Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) (Fin.append x y) := by
      ext k
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · have hc : Fin.cast hdim (Fin.castAdd (p + q) a) =
            Fin.castAdd q (Fin.castAdd p a) := rfl
        simp [Function.comp_apply, hc]
      · refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) b
        · have hc : Fin.cast hdim (Fin.natAdd 1 (Fin.castAdd q i)) =
              Fin.castAdd q (Fin.natAdd 1 i) := by ext; simp
          simp [Function.comp_apply, hc]
        · have hc : Fin.cast hdim (Fin.natAdd 1 (Fin.natAdd p r)) =
              Fin.natAdd (1 + p) r := by ext; simp; omega
          simp [Function.comp_apply, hc]
    change Fin.append (Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) x) y ∘ Fin.cast hdim ∈ B ↔
      Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) (Fin.append x y) ∈ B
    rw [hfun]
  have hF_mono : Monotone F := fun j₁ j₂ hj y hy ↦ by
    rw [hF_eq] at hy ⊢
    exact hmono hj hy
  have hF_union : ⋃ j, F j = {y : Fin q → ℝ | Fin.append x y ∈ X} := by
    ext y
    rw [← hiUnion]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hF_eq]
  rw [← hF_union]
  exact hasBoundedComponents_iUnion_monotone hF_mono fun j ↦
    hN (Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) x)

/-- Every `X ∈ ℰ_n(D)` has finitely many connected components. -/
theorem hasBoundedComponents {D : OMinimalStructure} {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsProjOpenCompact D X) :
    ∃ N : ℕ, HasBoundedComponents N X := by
  have hX' : IsProjOpenCompact D {z : Fin (0 + n) → ℝ | z ∘ Fin.cast (Nat.zero_add n).symm ∈ X} :=
    hX.cast_dim (Nat.zero_add n).symm
  obtain ⟨N, hN⟩ := hX'.uniform_fiber_components
  refine ⟨N, ?_⟩
  have hEq : {y : Fin n → ℝ | Fin.append (Fin.elim0 : Fin 0 → ℝ) y ∈
      {z : Fin (0 + n) → ℝ | z ∘ Fin.cast (Nat.zero_add n).symm ∈ X}} = X := by
    ext y
    have hfun : Fin.append (Fin.elim0 : Fin 0 → ℝ) y ∘ Fin.cast (Nat.zero_add n).symm = y := by
      ext i; simp
    change Fin.append (Fin.elim0 : Fin 0 → ℝ) y ∘ Fin.cast (Nat.zero_add n).symm ∈ X ↔ y ∈ X
    rw [hfun]
  have h0 := hN Fin.elim0
  rwa [hEq] at h0

/-- **Frontier Measure-Zero Theorem for `ℰ_n(D)`**: every `X ∈ ℰ_n(D)` has its topological
frontier contained in a zero-volume compact Hausdorff limit `Z ∈ ℋ_n(D)`. -/
theorem exists_frontier_subset_zero_volume {D : OMinimalStructure} {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsProjOpenCompact D X) :
    ∃ Z : Set (Fin n → ℝ), IsCompactLimit D Z ∧ frontier X ⊆ Z ∧ volume Z = 0 := by
  obtain ⟨B, hB, hX_sub, hX_mono, hX_iUnion⟩ := hX.exists_monotone_compactLimit_exhaustion
  let X_seq : ℕ → Set (Fin n → ℝ) :=
    fun j ↦ {x | Fin.append (fun _ : Fin 1 ↦ 1 / ((j : ℝ) + 2)) x ∈ B}
  have hX_cl : ∀ j, IsClosed (X_seq j) := fun j ↦ (hB.fiber_left_one _).isClosed
  have hX_lim : HausdorffLimit X_seq (closure X) := by
    rw [← hX_iUnion]
    exact HausdorffLimit.of_monotone_iUnion
      (fun j ↦ (hX_sub j).trans hX.subset_closedCube) hX_mono
  -- ONE fixed Pfaffian family approximating ALL fibers `X_seq j` of `B`.
  obtain ⟨p', r', k', S', U', a', L', hS', hU', hUo', ha', hac', hanz', hL', hfib⟩ :=
    hB.exists_fiber_approx_fixed_data
  let pr := OMinimalStructure.splitLeft (p := n) (n := r') ∘ OMinimalStructure.squashPi
  let F' : (Fin p' → ℝ) → Set (Fin n → ℝ) := fun w ↦
    pr '' {y : Fin (n + r') → ℝ | Fin.append w y ∈ S' ∧ ∀ j : Fin k', y ∈ L' j}
  -- ONE fixed uniform frontier witness `S''` for that family.
  obtain ⟨S'', hS''_def, hK_vol, hF_approx⟩ :=
    exists_uniform_frontier_witness hS' hU' hUo' ha' hac' hanz' hL'
  let K' : (Fin (p' + 1) → ℝ) → Set (Fin n → ℝ) := fun q ↦
    pr '' {y : Fin (n + r') → ℝ | Fin.append q y ∈ S'' ∧ ∀ j : Fin k', y ∈ L' j}
  -- For each `j`, obtain a closed `Z_j ⊇ frontier (X_seq j)` and a parameter `q_j` with
  -- `d_H(K' q_j, Z_j) < 1 / (j + 1)`.
  have hper_j : ∀ j : ℕ, ∃ (Z_j : Set (Fin n → ℝ)) (q_j : Fin (p' + 1) → ℝ),
      frontier (X_seq j) ⊆ Z_j ∧
      (∀ x ∈ K' q_j, ∃ z ∈ Z_j, dist x z < 1 / ((j : ℝ) + 1)) ∧
      (∀ z ∈ Z_j, ∃ x ∈ K' q_j, dist x z < 1 / ((j : ℝ) + 1)) := by
    intro j
    obtain ⟨w_j, hw_j⟩ := hfib (1 / ((j : ℝ) + 2))
    have hdiag : ∀ l : ℕ, ∃ (R_l : ℝ) (A_l : Set (Fin n → ℝ)),
        (∀ x ∈ A_l, ∃ y ∈ closure (F' (w_j l)), dist x y < 1 / ((l : ℝ) + 1)) ∧
        (∀ y ∈ closure (F' (w_j l)), ∃ x ∈ A_l, dist x y < 1 / ((l : ℝ) + 1)) ∧
        frontier A_l ⊆ K' (Fin.snoc (w_j l) R_l) := by
      intro l
      obtain ⟨R_seq, A_seq, _, _, hAlim, hAfr⟩ := hF_approx (w_j l)
      obtain ⟨M, hM⟩ := hAlim (1 / ((l : ℝ) + 1)) (by positivity)
      exact ⟨R_seq M, A_seq M, (hM M le_rfl).1, (hM M le_rfl).2, hAfr M⟩
    choose R_d A_d hAfwd hAbwd hAfr using hdiag
    have hA_lim : HausdorffLimit A_d (X_seq j) := by
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hw_j (ε / 3) (by linarith)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
      refine ⟨max N₁ N₂, fun l hl ↦ ?_⟩
      have hl1 : N₁ ≤ l := le_of_max_le_left hl
      have hl2 : (N₂ : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_of_max_le_right hl
      have hinv : 1 / ((l : ℝ) + 1) < ε / 3 := by
        have hpos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h3 : 3 / ε < (l : ℝ) + 1 := by linarith
        have h4 := (div_lt_iff₀ hε).mp h3
        linarith
      refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨y, hycl, hxy⟩ := hAfwd l x hx
        obtain ⟨y', hy'F, hyy'⟩ := Metric.mem_closure_iff.mp hycl (ε / 3) (by linarith)
        obtain ⟨z, hzX, hy'z⟩ := (hN₁ l hl1).1 y' hy'F
        exact ⟨z, hzX, by
          calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
            _ ≤ dist x y + (dist y y' + dist y' z) := by linarith [dist_triangle y y' z]
            _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
            _ = ε := by ring⟩
      · obtain ⟨y, hyF, hyz⟩ := (hN₁ l hl1).2 z hz
        obtain ⟨x, hxA, hxy⟩ := hAbwd l y (subset_closure hyF)
        exact ⟨x, hxA, by
          calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
            _ < ε / 3 + ε / 3 := by linarith
            _ < ε := by linarith⟩
    let q_seq : ℕ → Fin (p' + 1) → ℝ := fun l ↦ Fin.snoc (w_j l) (R_d l)
    obtain ⟨ψ, Z_j, hψ, hZj_lim, hZj_hl⟩ :=
      exists_subseq_isCompactLimit hS''_def hU' hUo' ha' hac' hanz' hL' q_seq
    have hfr_j : frontier (X_seq j) ⊆ Z_j :=
      HausdorffLimit.frontier_subset_of_frontier_subset (hX_cl j) (hA_lim.comp_strictMono hψ)
        hZj_lim.isClosed hZj_hl (fun l ↦ hAfr (ψ l))
    obtain ⟨L, hL_close⟩ := hZj_hl (1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨Z_j, q_seq (ψ L), hfr_j, (hL_close L le_rfl).1, (hL_close L le_rfl).2⟩
  choose Z_seq q_diag hZ_fr hK_fwd hK_bwd using hper_j
  -- Extract a Blaschke convergent subsequence of `K' (q_diag j)` inside `ℋ_n(D)`.
  obtain ⟨φ, Z, hφ, hZ_lim, hZ_hl⟩ :=
    exists_subseq_isCompactLimit hS''_def hU' hUo' ha' hac' hanz' hL' q_diag
  -- Show `HausdorffLimit (fun j ↦ Z_seq (φ j)) Z`.
  have hZseq_hl : HausdorffLimit (fun j ↦ Z_seq (φ j)) Z := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hZ_hl (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
    have hj1 : N₁ ≤ j := le_of_max_le_left hj
    have hφj : (N₂ : ℝ) ≤ (φ j : ℝ) := by
      exact_mod_cast (le_of_max_le_right hj).trans (hφ.id_le j)
    have hinv : 1 / ((φ j : ℝ) + 1) < ε / 2 := by
      have hpos : (0 : ℝ) < (φ j : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h2 : 2 / ε < (φ j : ℝ) + 1 := by linarith
      have h3 := (div_lt_iff₀ hε).mp h2
      linarith
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨x, hxK, hxz⟩ := hK_bwd (φ j) z hz
      obtain ⟨w, hwZ, hxw⟩ := (hN₁ j hj1).1 x hxK
      exact ⟨w, hwZ, by
        calc dist z w ≤ dist z x + dist x w := dist_triangle z x w
          _ = dist x z + dist x w := by rw [dist_comm z x]
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring⟩
    · obtain ⟨x, hxK, hxz⟩ := (hN₁ j hj1).2 z hz
      obtain ⟨w, hwZj, hxw⟩ := hK_fwd (φ j) x hxK
      exact ⟨w, hwZj, by
        calc dist w z ≤ dist w x + dist x z := dist_triangle w x z
          _ = dist x w + dist x z := by rw [dist_comm w x]
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring⟩
  have hfr_sub : frontier X ⊆ Z :=
    HausdorffLimit.frontier_subset_of_subset_of_frontier_subset
      (fun j ↦ hX_sub (φ j)) (hX_lim.comp_strictMono hφ)
      hZ_lim.isClosed hZseq_hl (fun j ↦ hZ_fr (φ j))
  obtain ⟨N_box, hN_box⟩ := exists_uniform_box_components_proj hS''_def
    hU' hUo' ha' hac' hanz' hL'
  have hZ_int : interior Z = ∅ :=
    interior_eq_empty_of_zero_volume_hausdorffLimit
      (F := fun j ↦ K' (q_diag (φ j)))
      (fun j _ hx ↦ by obtain ⟨y, _, rfl⟩ := hx; exact squashPi_mem_closedCube _)
      hZ_lim.isClosed hZ_hl
      (fun j ↦ by
        have hsnoc : Fin.snoc (Fin.init (q_diag (φ j))) (q_diag (φ j) (Fin.last p')) =
            q_diag (φ j) := Fin.snoc_init_self _
        simpa [K', pr, hsnoc] using hK_vol (Fin.init (q_diag (φ j))) (q_diag (φ j) (Fin.last p')))
      (fun j lo hi ↦ hN_box (q_diag (φ j)) lo hi)
  exact ⟨Z, hZ_lim, hfr_sub, hZ_lim.interior_eq_empty_iff_volume_eq_zero.mp hZ_int⟩

end IsProjOpenCompact

end Real
