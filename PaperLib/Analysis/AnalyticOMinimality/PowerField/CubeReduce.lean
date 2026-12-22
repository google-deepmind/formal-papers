/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticDiv
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Term Unnesting and Compact-Cube Analytic Reduction

Establishes complete term unnesting for `IsTermFun restrictedAnalyticDivFamily` and
`IsQFDefinableIn restrictedAnalyticDivFamily`, separating unique functional auxiliary graphs from
semialgebraic Boolean conditions so complementation is preserved verbatim. Combines this with
three-way coordinate inversion (`|z| ≤ 1`, `z > 1`, `z < -1`) and even-power denominator clearing
(`Real.clearInvPoly`) to reduce arbitrary quantifier-free projections and Puiseux witness
selection in `restrictedAnalyticDivFamily` to compact-cube analytic sign projections
(`Real.CubeAnalyticProj`).

## Main declarations

* `Real.AnalyticEqConstraint`, `Real.UnnestedBranch`, `Real.UnnestedGraph`.
* `Real.exists_unnestedBranches_of_isQFDefinableIn_anDiv`: unnesting for QF-definable sets.
* `Real.clearInvPoly`, `Real.CubeAnalyticProj`.
* `Real.exists_cubeAnalyticProj_cover_of_isQFDefinableIn_anDiv`: finite compact-cube cover with
  explicit rational witness recovery.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

/-! ### 3. Unnesting `restrictedAnalyticDivFamily` Terms and QF Sets -/

/-- A single unnested restricted-analytic graph equation `z out = funVal (z ∘ inp)` coupled with
`z ∘ inp ∈ unitCube arity`. -/
structure AnalyticEqConstraint (N : ℕ) where
  /-- Input arity of the restricted analytic function. -/
  arity : ℕ
  /-- Analytic function defined on a neighborhood of `unitCube arity`. -/
  funVal : (Fin arity → ℝ) → ℝ
  /-- Real-analyticity on a neighborhood of `unitCube arity`. -/
  analytic : AnalyticOnNhd ℝ funVal (unitCube arity)
  /-- Input coordinate selection map. -/
  inp : Fin arity → Fin N
  /-- Output coordinate index. -/
  out : Fin N

/-- Satisfaction of an `AnalyticEqConstraint` at `z : Fin N → ℝ`. -/
def AnalyticEqConstraint.Holds {N : ℕ} (c : AnalyticEqConstraint N) (z : Fin N → ℝ) : Prop :=
  (fun j ↦ z (c.inp j)) ∈ unitCube c.arity ∧ z c.out = c.funVal (fun j ↦ z (c.inp j))

/-- Pullback of an `AnalyticEqConstraint` along a coordinate map `σ : Fin N → Fin M`. -/
def AnalyticEqConstraint.pullback {N M : ℕ} (σ : Fin N → Fin M) (c : AnalyticEqConstraint N) :
    AnalyticEqConstraint M where
  arity := c.arity
  funVal := c.funVal
  analytic := c.analytic
  inp := σ ∘ c.inp
  out := σ c.out

lemma AnalyticEqConstraint.holds_pullback {N M : ℕ} (σ : Fin N → Fin M)
    (c : AnalyticEqConstraint N) (z : Fin M → ℝ) :
    (c.pullback σ).Holds z ↔ c.Holds (z ∘ σ) := Iff.rfl

/-- A conjunctive unnested branch: one semialgebraic set together with finitely many
restricted-analytic graph constraints. -/
structure UnnestedBranch (N : ℕ) where
  /-- Ambient semialgebraic constraint set. -/
  semi : Set (Fin N → ℝ)
  /-- Semialgebraicity of `semi`. -/
  isSemi : TauCeti.IsSemialgebraic semi
  /-- Finite list of restricted-analytic graph equations. -/
  eqs : List (AnalyticEqConstraint N)

/-- Satisfaction of an `UnnestedBranch` at `z : Fin N → ℝ`. -/
def UnnestedBranch.Holds {N : ℕ} (b : UnnestedBranch N) (z : Fin N → ℝ) : Prop :=
  z ∈ b.semi ∧ ∀ c ∈ b.eqs, c.Holds z

/-- Pullback of an `UnnestedBranch` along a coordinate map `σ : Fin N → Fin M`. -/
def UnnestedBranch.pullback {N M : ℕ} (σ : Fin N → Fin M) (b : UnnestedBranch N) :
    UnnestedBranch M where
  semi := (fun z : Fin M → ℝ ↦ z ∘ σ) ⁻¹' b.semi
  isSemi := b.isSemi.preimage_comp σ
  eqs := b.eqs.map (AnalyticEqConstraint.pullback σ)

lemma UnnestedBranch.holds_pullback {N M : ℕ} (σ : Fin N → Fin M)
    (b : UnnestedBranch N) (z : Fin M → ℝ) :
    (b.pullback σ).Holds z ↔ b.Holds (z ∘ σ) := by
  simp [UnnestedBranch.pullback, UnnestedBranch.Holds, AnalyticEqConstraint.holds_pullback]

/-- Conjunction of two `UnnestedBranch`es on the same ambient coordinate space. -/
def UnnestedBranch.inter {N : ℕ} (b₁ b₂ : UnnestedBranch N) : UnnestedBranch N where
  semi := b₁.semi ∩ b₂.semi
  isSemi := b₁.isSemi.inter b₂.isSemi
  eqs := b₁.eqs ++ b₂.eqs

lemma UnnestedBranch.holds_inter {N : ℕ} (b₁ b₂ : UnnestedBranch N) (z : Fin N → ℝ) :
    (b₁.inter b₂).Holds z ↔ b₁.Holds z ∧ b₂.Holds z := by
  simp only [UnnestedBranch.inter, UnnestedBranch.Holds, Set.mem_inter_iff, List.mem_append]
  constructor
  · rintro ⟨⟨h1, h2⟩, heq⟩
    exact ⟨⟨h1, fun c hc ↦ heq c (Or.inl hc)⟩, ⟨h2, fun c hc ↦ heq c (Or.inr hc)⟩⟩
  · rintro ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩
    exact ⟨⟨h1, h2⟩, fun c hc ↦ hc.elim (heq1 c) (heq2 c)⟩

/-- An unnested functional graph for a map `W : (Fin N → ℝ) → (Fin p → ℝ)`:
a finite disjunction of `UnnestedBranch (N + p)` whose union is the graph `{(z, w) | w = W z}`. -/
structure UnnestedGraph (N : ℕ) where
  /-- Number of auxiliary graph coordinates. -/
  aux : ℕ
  /-- The unique witness function defined by the graph. -/
  val : (Fin N → ℝ) → (Fin aux → ℝ)
  /-- Disjunctive list of unnested branches defining the graph. -/
  branches : List (UnnestedBranch (N + aux))
  /-- Exact graph equivalence. -/
  holds_iff : ∀ (z : Fin N → ℝ) (w : Fin aux → ℝ),
    w = val z ↔ ∃ b ∈ branches, b.Holds (Fin.append z w)

private def leftBlock (N p₁ p₂ : ℕ) : Fin (N + p₁) → Fin (N + (p₁ + p₂)) :=
  Fin.addCases (Fin.castAdd (p₁ + p₂)) (fun j ↦ Fin.natAdd N (Fin.castAdd p₂ j))

private def rightBlock (N p₁ p₂ : ℕ) : Fin (N + p₂) → Fin (N + (p₁ + p₂)) :=
  Fin.addCases (Fin.castAdd (p₁ + p₂)) (fun j ↦ Fin.natAdd N (Fin.natAdd p₁ j))

private lemma append_comp_leftBlock {N p₁ p₂ : ℕ} (z : Fin N → ℝ)
    (w₁ : Fin p₁ → ℝ) (w₂ : Fin p₂ → ℝ) :
    Fin.append z (Fin.append w₁ w₂) ∘ leftBlock N p₁ p₂ = Fin.append z w₁ := by
  ext u
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [leftBlock]

private lemma append_comp_rightBlock {N p₁ p₂ : ℕ} (z : Fin N → ℝ)
    (w₁ : Fin p₁ → ℝ) (w₂ : Fin p₂ → ℝ) :
    Fin.append z (Fin.append w₁ w₂) ∘ rightBlock N p₁ p₂ = Fin.append z w₂ := by
  ext u
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [rightBlock]

private lemma finAppend_eq_iff {p₁ p₂ : ℕ} {w : Fin (p₁ + p₂) → ℝ}
    {w₁ : Fin p₁ → ℝ} {w₂ : Fin p₂ → ℝ} :
    w = Fin.append w₁ w₂ ↔
      w ∘ Fin.castAdd p₂ = w₁ ∧ w ∘ Fin.natAdd p₁ = w₂ := by
  constructor
  · rintro rfl
    exact ⟨funext fun i ↦ Fin.append_left w₁ w₂ i,
      funext fun j ↦ Fin.append_right w₁ w₂ j⟩
  · rintro ⟨h1, h2⟩
    ext u
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
    · simpa only [Function.comp_apply, Fin.append_left] using congrFun h1 i
    · simpa only [Function.comp_apply, Fin.append_right] using congrFun h2 j

private lemma finAppend_snoc {N p : ℕ} (z : Fin N → ℝ) (w : Fin p → ℝ) (v : ℝ) :
    Fin.append z (Fin.snoc w v) = Fin.snoc (Fin.append z w) v := by
  ext u
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
  · rw [Fin.append_left]
    have hcs : Fin.castAdd (p + 1) i = (Fin.castAdd p i).castSucc := by ext; rfl
    rw [hcs, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [Fin.snoc_last]
      have hlast : Fin.natAdd N (Fin.last p) = Fin.last (N + p) := by ext; simp
      rw [hlast]
      exact (Fin.snoc_last (α := fun _ ↦ ℝ) v (Fin.append z w)).symm
    · rw [Fin.snoc_castSucc]
      have hcs : Fin.natAdd N j'.castSucc = (Fin.natAdd N j').castSucc := by ext; simp
      rw [hcs, Fin.snoc_castSucc, Fin.append_right]

private abbrev trivialUnnestedGraph (N : ℕ) : UnnestedGraph N where
  aux := 0
  val := fun _ ↦ Fin.elim0
  branches := [⟨Set.univ, TauCeti.isSemialgebraic_univ, []⟩]
  holds_iff := fun z w ↦ by
    simp only [List.mem_singleton, exists_eq_left, UnnestedBranch.Holds, Set.mem_univ,
      List.not_mem_nil, false_implies, implies_true, and_self, iff_true]
    exact funext fun i ↦ i.elim0

private abbrev prodUnnestedGraph {N : ℕ} (G₁ G₂ : UnnestedGraph N) : UnnestedGraph N where
  aux := G₁.aux + G₂.aux
  val := fun z ↦ Fin.append (G₁.val z) (G₂.val z)
  branches := G₁.branches.flatMap fun b₁ ↦
    G₂.branches.map fun b₂ ↦
      (b₁.pullback (leftBlock N G₁.aux G₂.aux)).inter
        (b₂.pullback (rightBlock N G₁.aux G₂.aux))
  holds_iff := fun z w ↦ by
    let w₁ : Fin G₁.aux → ℝ := w ∘ Fin.castAdd G₂.aux
    let w₂ : Fin G₂.aux → ℝ := w ∘ Fin.natAdd G₁.aux
    have hw : w = Fin.append w₁ w₂ := finAppend_eq_iff.mpr ⟨rfl, rfl⟩
    rw [finAppend_eq_iff, G₁.holds_iff z w₁, G₂.holds_iff z w₂]
    conv_rhs => rw [hw]
    constructor
    · rintro ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩
      refine ⟨(b₁.pullback (leftBlock N G₁.aux G₂.aux)).inter
        (b₂.pullback (rightBlock N G₁.aux G₂.aux)), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_map.mpr ⟨b₂, hb₂, rfl⟩⟩
      · rw [UnnestedBranch.holds_inter, UnnestedBranch.holds_pullback,
          UnnestedBranch.holds_pullback, append_comp_leftBlock, append_comp_rightBlock]
        exact ⟨h1, h2⟩
    · rintro ⟨b, hb, hbh⟩
      obtain ⟨b₁, hb₁, hmap⟩ := List.mem_flatMap.mp hb
      obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.mp hmap
      rw [UnnestedBranch.holds_inter, UnnestedBranch.holds_pullback,
        UnnestedBranch.holds_pullback, append_comp_leftBlock, append_comp_rightBlock] at hbh
      exact ⟨⟨b₁, hb₁, hbh.1⟩, ⟨b₂, hb₂, hbh.2⟩⟩

private def extendSemiUnnestedGraph {N : ℕ} (G : UnnestedGraph N)
    (f : (Fin N → ℝ) → ℝ) (S : Set (Fin (N + G.aux + 1) → ℝ))
    (hS : TauCeti.IsSemialgebraic S)
    (hiff : ∀ (z : Fin N → ℝ) (v : ℝ),
      v = f z ↔ Fin.snoc (Fin.append z (G.val z)) v ∈ S) : UnnestedGraph N where
  aux := G.aux + 1
  val := fun z ↦ Fin.snoc (G.val z) (f z)
  branches := G.branches.map fun b ↦ (b.pullback Fin.castSucc).inter ⟨S, hS, []⟩
  holds_iff := fun z w ↦ by
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last G.aux)) := (Fin.snoc_init_self w).symm
    conv_lhs => rw [hw]
    have hsnoc_eq :
        Fin.snoc (Fin.init w) (w (Fin.last G.aux)) = Fin.snoc (G.val z) (f z) ↔
          Fin.init w = G.val z ∧ w (Fin.last G.aux) = f z := by
      constructor
      · intro h
        refine ⟨funext fun i ↦ ?_, ?_⟩
        · have := congrFun h i.castSucc
          simpa only [Fin.snoc_castSucc] using this
        · have := congrFun h (Fin.last G.aux)
          simpa only [Fin.snoc_last] using this
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    rw [hsnoc_eq, G.holds_iff z (Fin.init w), hiff z (w (Fin.last G.aux))]
    simp only [List.mem_map, exists_exists_and_eq_and, UnnestedBranch.holds_inter,
      UnnestedBranch.holds_pullback]
    have hS_holds : ∀ u : Fin (N + (G.aux + 1)) → ℝ,
        (⟨S, hS, []⟩ : UnnestedBranch (N + (G.aux + 1))).Holds u ↔ u ∈ S := fun u ↦ by
      simp [UnnestedBranch.Holds]
    simp only [hS_holds]
    have hval : Fin.append z w =
        Fin.snoc (Fin.append z (Fin.init w)) (w (Fin.last G.aux)) := by
      conv_lhs => rw [hw]
      exact finAppend_snoc z (Fin.init w) (w (Fin.last G.aux))
    have hcomp : Fin.append z w ∘ Fin.castSucc = Fin.append z (Fin.init w) := by
      rw [hval]
      ext i
      simp only [Function.comp_apply, Fin.snoc_castSucc]
    constructor
    · rintro ⟨⟨b, hb, h1⟩, h2⟩
      refine ⟨b, hb, ?_, ?_⟩
      · rwa [hcomp]
      · have hinit : Fin.init w = G.val z := (G.holds_iff z (Fin.init w)).mpr ⟨b, hb, h1⟩
        rwa [hval, hinit]
    · rintro ⟨b, hb, h1, h2⟩
      rw [hcomp] at h1
      have hinit : Fin.init w = G.val z := (G.holds_iff z (Fin.init w)).mpr ⟨b, hb, h1⟩
      rw [hval, hinit] at h2
      exact ⟨⟨b, hb, h1⟩, h2⟩

private lemma extendSemiUnnestedGraph_last {N : ℕ} (G : UnnestedGraph N)
    (f : (Fin N → ℝ) → ℝ) (S : Set (Fin (N + G.aux + 1) → ℝ))
    (hS : TauCeti.IsSemialgebraic S)
    (hiff : ∀ (z : Fin N → ℝ) (v : ℝ),
      v = f z ↔ Fin.snoc (Fin.append z (G.val z)) v ∈ S) (z : Fin N → ℝ) :
    Fin.append z ((extendSemiUnnestedGraph G f S hS hiff).val z) (Fin.last (N + G.aux)) = f z := by
  dsimp only [extendSemiUnnestedGraph]
  rw [finAppend_snoc]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) (f z) (Fin.append z (G.val z))

/-- Every `restrictedAnalyticDivFamily` term function admits an unnested graph whose auxiliary
coordinates evaluate it at a fixed output index. -/
lemma exists_unnestedGraph_of_isTermFun_anDiv {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : IsTermFun restrictedAnalyticDivFamily f) :
    ∃ (G : UnnestedGraph N) (idx : Fin (N + G.aux)),
      ∀ z : Fin N → ℝ, Fin.append z (G.val z) idx = f z := by
  induction hf with
  | proj i =>
    refine ⟨trivialUnnestedGraph N, Fin.castAdd 0 i, fun z ↦ ?_⟩
    simp [trivialUnnestedGraph]
  | const r =>
    let S : Set (Fin (N + 0 + 1) → ℝ) :=
      {u | MvPolynomial.eval u (MvPolynomial.X (Fin.last (N + 0)) - MvPolynomial.C r) = 0}
    have hS : TauCeti.IsSemialgebraic S := TauCeti.isSemialgebraic_eval_eq_zero _
    have hiff : ∀ (z : Fin N → ℝ) (v : ℝ),
        v = r ↔ Fin.snoc (Fin.append z ((trivialUnnestedGraph N).val z)) v ∈ S := fun z v ↦ by
      have hlast : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((trivialUnnestedGraph N).val z)) v (Fin.last (N + 0)) = v :=
        Fin.snoc_last (α := fun _ ↦ ℝ) v _
      simp only [S, Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        sub_eq_zero, hlast]
    exact ⟨extendSemiUnnestedGraph (trivialUnnestedGraph N) (fun _ ↦ r) S hS hiff,
      Fin.last (N + 0), extendSemiUnnestedGraph_last _ _ _ _ _⟩
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨G₁, idx₁, h₁⟩
    rcases ih₂ with ⟨G₂, idx₂, h₂⟩
    let c₁ : Fin (N + (G₁.aux + G₂.aux) + 1) := (leftBlock N G₁.aux G₂.aux idx₁).castSucc
    let c₂ : Fin (N + (G₁.aux + G₂.aux) + 1) := (rightBlock N G₁.aux G₂.aux idx₂).castSucc
    let c₀ : Fin (N + (G₁.aux + G₂.aux) + 1) := Fin.last (N + (G₁.aux + G₂.aux))
    let S : Set (Fin (N + (G₁.aux + G₂.aux) + 1) → ℝ) :=
      {u | MvPolynomial.eval u
        (MvPolynomial.X c₀ - (MvPolynomial.X c₁ + MvPolynomial.X c₂)) = 0}
    have hS : TauCeti.IsSemialgebraic S := TauCeti.isSemialgebraic_eval_eq_zero _
    have hiff : ∀ (z : Fin N → ℝ) (v : ℝ),
        v = f₁ z + f₂ z ↔
          Fin.snoc (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v ∈ S := fun z v ↦ by
      have h1' : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v c₁ = f₁ z := by
        dsimp only [c₁, prodUnnestedGraph]
        rw [Fin.snoc_castSucc]
        exact (congrFun (append_comp_leftBlock z (G₁.val z) (G₂.val z)) idx₁).trans (h₁ z)
      have h2' : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v c₂ = f₂ z := by
        dsimp only [c₂, prodUnnestedGraph]
        rw [Fin.snoc_castSucc]
        exact (congrFun (append_comp_rightBlock z (G₁.val z) (G₂.val z)) idx₂).trans (h₂ z)
      have h0' : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v c₀ = v :=
        Fin.snoc_last (α := fun _ ↦ ℝ) v _
      simp only [S, Set.mem_ofPred_eq, map_sub, map_add, MvPolynomial.eval_X, h0', h1', h2',
        sub_eq_zero]
    exact ⟨extendSemiUnnestedGraph (prodUnnestedGraph G₁ G₂) (fun z ↦ f₁ z + f₂ z) S hS hiff,
      Fin.last (N + (G₁.aux + G₂.aux)), extendSemiUnnestedGraph_last _ _ _ _ _⟩
  | @mul f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨G₁, idx₁, h₁⟩
    rcases ih₂ with ⟨G₂, idx₂, h₂⟩
    let c₁ : Fin (N + (G₁.aux + G₂.aux) + 1) := (leftBlock N G₁.aux G₂.aux idx₁).castSucc
    let c₂ : Fin (N + (G₁.aux + G₂.aux) + 1) := (rightBlock N G₁.aux G₂.aux idx₂).castSucc
    let c₀ : Fin (N + (G₁.aux + G₂.aux) + 1) := Fin.last (N + (G₁.aux + G₂.aux))
    let S : Set (Fin (N + (G₁.aux + G₂.aux) + 1) → ℝ) :=
      {u | MvPolynomial.eval u
        (MvPolynomial.X c₀ - MvPolynomial.X c₁ * MvPolynomial.X c₂) = 0}
    have hS : TauCeti.IsSemialgebraic S := TauCeti.isSemialgebraic_eval_eq_zero _
    have hiff : ∀ (z : Fin N → ℝ) (v : ℝ),
        v = f₁ z * f₂ z ↔
          Fin.snoc (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v ∈ S := fun z v ↦ by
      have h1' : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v c₁ = f₁ z := by
        dsimp only [c₁, prodUnnestedGraph]
        rw [Fin.snoc_castSucc]
        exact (congrFun (append_comp_leftBlock z (G₁.val z) (G₂.val z)) idx₁).trans (h₁ z)
      have h2' : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v c₂ = f₂ z := by
        dsimp only [c₂, prodUnnestedGraph]
        rw [Fin.snoc_castSucc]
        exact (congrFun (append_comp_rightBlock z (G₁.val z) (G₂.val z)) idx₂).trans (h₂ z)
      have h0' : Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.append z ((prodUnnestedGraph G₁ G₂).val z)) v c₀ = v :=
        Fin.snoc_last (α := fun _ ↦ ℝ) v _
      simp only [S, Set.mem_ofPred_eq, map_sub, map_mul, MvPolynomial.eval_X, h0', h1', h2',
        sub_eq_zero]
    exact ⟨extendSemiUnnestedGraph (prodUnnestedGraph G₁ G₂) (fun z ↦ f₁ z * f₂ z) S hS hiff,
      Fin.last (N + (G₁.aux + G₂.aux)), extendSemiUnnestedGraph_last _ _ _ _ _⟩
  | @apply m h hh g _ ih =>
    -- Combine the graphs of all `m` argument terms `g 0, ..., g (m - 1)` by induction on `m`.
    have htuple : ∀ r (gr : Fin r → (Fin N → ℝ) → ℝ),
        (∀ i, ∃ (G : UnnestedGraph N) (idx : Fin (N + G.aux)),
          ∀ z, Fin.append z (G.val z) idx = gr i z) →
        ∃ (G : UnnestedGraph N) (idx : Fin r → Fin (N + G.aux)),
          ∀ z i, Fin.append z (G.val z) (idx i) = gr i z := by
      intro r
      induction r with
      | zero =>
        intro gr _
        exact ⟨trivialUnnestedGraph N, Fin.elim0, fun _ i ↦ i.elim0⟩
      | succ r ihr =>
        intro gr hgr
        obtain ⟨G₁, idx₁, h₁⟩ := ihr (gr ∘ Fin.castSucc) (fun i ↦ hgr i.castSucc)
        obtain ⟨G₂, idx₂, h₂⟩ := hgr (Fin.last r)
        let G := prodUnnestedGraph G₁ G₂
        let idx : Fin (r + 1) → Fin (N + G.aux) :=
          Fin.snoc (leftBlock N G₁.aux G₂.aux ∘ idx₁)
            (rightBlock N G₁.aux G₂.aux idx₂)
        refine ⟨G, idx, fun z i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
        · dsimp only [idx, G, prodUnnestedGraph]
          rw [Fin.snoc_last]
          exact (congrFun (append_comp_rightBlock z (G₁.val z) (G₂.val z)) idx₂).trans
            (h₂ z)
        · dsimp only [idx, G, prodUnnestedGraph]
          rw [Fin.snoc_castSucc, Function.comp_apply]
          exact (congrFun (append_comp_leftBlock z (G₁.val z) (G₂.val z)) (idx₁ j)).trans
            (h₁ z j)
    obtain ⟨G, idx, hG⟩ := htuple m g ih
    rcases hh with ⟨F, hF, rfl⟩ | hdiv
    · -- Restricted real-analytic case: split each branch into `in unitCube` and `out unitCube`.
      let c₀ : Fin (N + G.aux + 1) := Fin.last (N + G.aux)
      let cinp : Fin m → Fin (N + G.aux + 1) := fun i ↦ (idx i).castSucc
      let eqC : AnalyticEqConstraint (N + G.aux + 1) := ⟨m, F, hF, cinp, c₀⟩
      let S_in : Set (Fin (N + G.aux + 1) → ℝ) :=
        ⋂ i : Fin m,
          {u | MvPolynomial.eval u (MvPolynomial.C (-1 : ℝ)) ≤
            MvPolynomial.eval u (MvPolynomial.X (cinp i))} ∩
          {u | MvPolynomial.eval u (MvPolynomial.X (cinp i)) ≤
            MvPolynomial.eval u (MvPolynomial.C (1 : ℝ))}
      have hS_in : TauCeti.IsSemialgebraic S_in :=
        TauCeti.IsSemialgebraic.iInter fun i ↦
          (TauCeti.isSemialgebraic_eval_le _ _).inter (TauCeti.isSemialgebraic_eval_le _ _)
      let S_out : Set (Fin (N + G.aux + 1) → ℝ) :=
        S_inᶜ ∩ {u | MvPolynomial.eval u (MvPolynomial.X c₀) = 0}
      have hS_out : TauCeti.IsSemialgebraic S_out :=
        hS_in.compl.inter (TauCeti.isSemialgebraic_eval_eq_zero _)
      have hmem_in : ∀ u : Fin (N + G.aux + 1) → ℝ,
          u ∈ S_in ↔ (fun i ↦ u (cinp i)) ∈ unitCube m := fun u ↦ by
        simp [S_in, mem_unitCube_iff]
      let br : List (UnnestedBranch (N + (G.aux + 1))) :=
        G.branches.flatMap fun b ↦
          let b' := b.pullback Fin.castSucc
          [⟨b'.semi, b'.isSemi, eqC :: b'.eqs⟩, b'.inter ⟨S_out, hS_out, []⟩]
      let fval : (Fin N → ℝ) → ℝ := fun z ↦ (unitCube m).indicator F (fun i ↦ g i z)
      refine ⟨⟨G.aux + 1, fun z ↦ Fin.snoc (G.val z) (fval z), br, fun z w ↦ ?_⟩,
        Fin.last (N + G.aux), fun z ↦ by
          rw [finAppend_snoc]
          exact Fin.snoc_last (α := fun _ ↦ ℝ) (fval z) (Fin.append z (G.val z))⟩
      have hw : w = Fin.snoc (Fin.init w) (w (Fin.last G.aux)) := (Fin.snoc_init_self w).symm
      have hval : Fin.append z w =
          Fin.snoc (Fin.append z (Fin.init w)) (w (Fin.last G.aux)) := by
        conv_lhs => rw [hw]
        exact finAppend_snoc z (Fin.init w) (w (Fin.last G.aux))
      have hcomp : Fin.append z w ∘ Fin.castSucc = Fin.append z (Fin.init w) := by
        rw [hval]
        ext i; simp only [Function.comp_apply, Fin.snoc_castSucc]
      have hsnoc_eq :
          w = Fin.snoc (G.val z) (fval z) ↔
            Fin.init w = G.val z ∧ w (Fin.last G.aux) = fval z := by
        conv_lhs => rw [hw]
        constructor
        · intro h
          refine ⟨funext fun i ↦ ?_, ?_⟩
          · simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc
          · simpa only [Fin.snoc_last] using congrFun h (Fin.last G.aux)
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      rw [hsnoc_eq, G.holds_iff z (Fin.init w)]
      simp only [br, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨⟨b, hb, hbh⟩, hv⟩
        have hinit : Fin.init w = G.val z := (G.holds_iff z (Fin.init w)).mpr ⟨b, hb, hbh⟩
        have hinp : (fun i ↦ Fin.append z w (cinp i)) = fun i ↦ g i z := by
          ext i
          rw [hval, hinit]
          dsimp only [cinp]
          rw [Fin.snoc_castSucc, hG z i]
        have hout_v : Fin.append z w c₀ = fval z := by
          rw [hval]
          exact (Fin.snoc_last (α := fun _ ↦ ℝ) (w (Fin.last G.aux))
            (Fin.append z (Fin.init w))).trans hv
        by_cases hcube : (fun i ↦ g i z) ∈ unitCube m
        · refine ⟨_, ⟨b, hb, Or.inl rfl⟩, ?_⟩
          refine ⟨?_, ?_⟩
          · change Fin.append z w ∘ Fin.castSucc ∈ b.semi
            rw [hcomp]; exact hbh.1
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · refine ⟨?_, ?_⟩
              · change (fun i ↦ Fin.append z w (cinp i)) ∈ unitCube m
                rwa [hinp]
              · change Fin.append z w c₀ = F (fun i ↦ Fin.append z w (cinp i))
                rw [hout_v, hinp]
                exact Set.indicator_of_mem hcube F
            · obtain ⟨c₀', hc₀', rfl⟩ := List.mem_map.mp hc'
              rw [AnalyticEqConstraint.holds_pullback, hcomp]
              exact hbh.2 c₀' hc₀'
        · refine ⟨_, ⟨b, hb, Or.inr rfl⟩, ?_⟩
          rw [UnnestedBranch.holds_inter, UnnestedBranch.holds_pullback, hcomp]
          refine ⟨hbh, ⟨?_, ?_⟩, fun _ h ↦ (List.not_mem_nil h).elim⟩
          · rw [Set.mem_compl_iff, hmem_in, hinp]
            exact hcube
          · simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, hout_v]
            exact Set.indicator_of_notMem hcube F
      · rintro ⟨_, ⟨b, hb, rfl | rfl⟩, hholds⟩
        · have hbh : b.Holds (Fin.append z (Fin.init w)) := by
            refine ⟨?_, fun c hc ↦ ?_⟩
            · have h1 : Fin.append z w ∘ Fin.castSucc ∈ b.semi := hholds.1
              rwa [hcomp] at h1
            · have hmem : c.pullback Fin.castSucc ∈
                  eqC :: b.eqs.map (AnalyticEqConstraint.pullback Fin.castSucc) :=
                List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
              have hc' := hholds.2 _ hmem
              rwa [AnalyticEqConstraint.holds_pullback, hcomp] at hc'
          have hinit : Fin.init w = G.val z := (G.holds_iff z (Fin.init w)).mpr ⟨b, hb, hbh⟩
          have heqC := hholds.2 eqC (List.mem_cons_self ..)
          have hinp : (fun i ↦ Fin.append z w (cinp i)) = fun i ↦ g i z := by
            ext i; rw [hval, hinit]; dsimp only [cinp]; rw [Fin.snoc_castSucc, hG z i]
          refine ⟨⟨b, hb, hbh⟩, ?_⟩
          have hc1 : (fun i ↦ g i z) ∈ unitCube m := by
            have h1 : (fun j ↦ Fin.append z w (cinp j)) ∈ unitCube m := heqC.1
            rwa [hinp] at h1
          have hsnoc_c0 : Fin.append z w c₀ = w (Fin.last G.aux) := by
            rw [hval]
            exact Fin.snoc_last (α := fun _ ↦ ℝ) (w (Fin.last G.aux))
              (Fin.append z (Fin.init w))
          have hc2 : w (Fin.last G.aux) = F (fun i ↦ g i z) := by
            have h2 : Fin.append z w c₀ = F (fun i ↦ Fin.append z w (cinp i)) := heqC.2
            rwa [hinp, hsnoc_c0] at h2
          dsimp only [fval]
          rw [hc2, Set.indicator_of_mem hc1 F]
        · rw [UnnestedBranch.holds_inter, UnnestedBranch.holds_pullback, hcomp] at hholds
          have hbh : b.Holds (Fin.append z (Fin.init w)) := hholds.1
          have hinit : Fin.init w = G.val z := (G.holds_iff z (Fin.init w)).mpr ⟨b, hb, hbh⟩
          have hinp : (fun i ↦ Fin.append z w (cinp i)) = fun i ↦ g i z := by
            ext i; rw [hval, hinit]; dsimp only [cinp]; rw [Fin.snoc_castSucc, hG z i]
          have hout_mem := hholds.2.1
          have hnot_cube : (fun i ↦ g i z) ∉ unitCube m := by
            have := hout_mem.1
            rwa [Set.mem_compl_iff, hmem_in, hinp] at this
          have hsnoc_c0 : Fin.append z w c₀ = w (Fin.last G.aux) := by
            rw [hval]
            exact Fin.snoc_last (α := fun _ ↦ ℝ) (w (Fin.last G.aux))
              (Fin.append z (Fin.init w))
          have hw0 : w (Fin.last G.aux) = 0 := by
            have h2 := hout_mem.2
            simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X] at h2
            rwa [hsnoc_c0] at h2
          refine ⟨⟨b, hb, hbh⟩, ?_⟩
          dsimp only [fval]
          rw [hw0, Set.indicator_of_notMem hnot_cube F]
    · -- Restricted division case: purely semialgebraic graph condition!
      rcases m with _ | _ | _ | m
      · exact hdiv.elim
      · exact hdiv.elim
      · have hr : h = pfRestrictedDivF := hdiv
        subst hr
        let c₁ : Fin (N + G.aux + 1) := (idx 0).castSucc
        let c₂ : Fin (N + G.aux + 1) := (idx 1).castSucc
        let c₀ : Fin (N + G.aux + 1) := Fin.last (N + G.aux)
        let X₁ : MvPolynomial (Fin (N + G.aux + 1)) ℝ := MvPolynomial.X c₁
        let X₂ : MvPolynomial (Fin (N + G.aux + 1)) ℝ := MvPolynomial.X c₂
        let X₀ : MvPolynomial (Fin (N + G.aux + 1)) ℝ := MvPolynomial.X c₀
        let S : Set (Fin (N + G.aux + 1) → ℝ) :=
          ({u | MvPolynomial.eval u (X₁ * X₁) ≤ MvPolynomial.eval u (X₂ * X₂)} ∩
            {u | MvPolynomial.eval u X₂ ≠ 0} ∩
            {u | MvPolynomial.eval u (X₀ * X₂ - X₁) = 0}) ∪
          (({u | MvPolynomial.eval u (X₂ * X₂) < MvPolynomial.eval u (X₁ * X₁)} ∪
            {u | MvPolynomial.eval u X₂ = 0}) ∩
            {u | MvPolynomial.eval u X₀ = 0})
        have hS : TauCeti.IsSemialgebraic S :=
          (((TauCeti.isSemialgebraic_eval_le _ _).inter
            (TauCeti.isSemialgebraic_eval_ne_zero _)).inter
            (TauCeti.isSemialgebraic_eval_eq_zero _)).union
          (((TauCeti.isSemialgebraic_eval_lt _ _).union
            (TauCeti.isSemialgebraic_eval_eq_zero _)).inter
            (TauCeti.isSemialgebraic_eval_eq_zero _))
        have hiff : ∀ (z : Fin N → ℝ) (v : ℝ),
            v = restrictedDiv (g 0 z) (g 1 z) ↔
              Fin.snoc (Fin.append z (G.val z)) v ∈ S := fun z v ↦ by
          have h1' : Fin.snoc (α := fun _ ↦ ℝ) (Fin.append z (G.val z)) v c₁ = g 0 z := by
            dsimp only [c₁]; rw [Fin.snoc_castSucc]; exact hG z 0
          have h2' : Fin.snoc (α := fun _ ↦ ℝ) (Fin.append z (G.val z)) v c₂ = g 1 z := by
            dsimp only [c₂]; rw [Fin.snoc_castSucc]; exact hG z 1
          have h0' : Fin.snoc (α := fun _ ↦ ℝ) (Fin.append z (G.val z)) v c₀ = v :=
            Fin.snoc_last (α := fun _ ↦ ℝ) v _
          have hsq : |g 0 z| ≤ |g 1 z| ↔ g 0 z * g 0 z ≤ g 1 z * g 1 z := by
            rw [← sq_le_sq]; simp only [sq]
          have hsq_lt : |g 1 z| < |g 0 z| ↔ g 1 z * g 1 z < g 0 z * g 0 z := by
            rw [← sq_lt_sq]; simp only [sq]
          simp only [S, X₀, X₁, X₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
            map_mul, map_sub, MvPolynomial.eval_X, h0', h1', h2', sub_eq_zero, ← hsq,
            ← hsq_lt]
          by_cases hcond : |g 0 z| ≤ |g 1 z| ∧ g 1 z ≠ 0
          · rw [restrictedDiv_of_abs_le hcond.1 hcond.2]
            constructor
            · intro hv
              left
              exact ⟨⟨hcond.1, hcond.2⟩, by rw [hv, div_mul_cancel₀ _ hcond.2]⟩
            · rintro (⟨_, hmul⟩ | ⟨hbad, _⟩)
              · exact eq_div_of_mul_eq hcond.2 hmul
              · rcases hbad with hlt | heq
                · linarith [hcond.1]
                · exact absurd heq hcond.2
          · rw [restrictedDiv_of_not hcond]
            have hbad : |g 1 z| < |g 0 z| ∨ g 1 z = 0 := by
              by_cases h1 : g 1 z = 0
              · exact Or.inr h1
              · exact Or.inl (lt_of_not_ge fun hle ↦ hcond ⟨hle, h1⟩)
            constructor
            · intro hv; exact Or.inr ⟨hbad, hv⟩
            · rintro (⟨hok, _⟩ | ⟨_, hv⟩)
              · exact absurd hok hcond
              · exact hv
        exact ⟨extendSemiUnnestedGraph G (fun z ↦ restrictedDiv (g 0 z) (g 1 z)) S hS hiff,
          Fin.last (N + G.aux), extendSemiUnnestedGraph_last _ _ _ _ _⟩
      · exact hdiv.elim

/-- Every QF-definable set in `restrictedAnalyticDivFamily` is the pullback of a semialgebraic
set along an `UnnestedGraph`. -/
lemma exists_unnestedGraph_of_isQFDefinableIn_anDiv {N : ℕ} {S : Set (Fin N → ℝ)}
    (hS : IsQFDefinableIn restrictedAnalyticDivFamily S) :
    ∃ (G : UnnestedGraph N) (C : Set (Fin (N + G.aux) → ℝ)),
      TauCeti.IsSemialgebraic C ∧
      ∀ z : Fin N → ℝ, z ∈ S ↔ Fin.append z (G.val z) ∈ C := by
  induction hS with
  | @sublevel f₁ f₂ hf₁ hf₂ =>
    obtain ⟨G₁, idx₁, h₁⟩ := exists_unnestedGraph_of_isTermFun_anDiv hf₁
    obtain ⟨G₂, idx₂, h₂⟩ := exists_unnestedGraph_of_isTermFun_anDiv hf₂
    let c₁ := leftBlock N G₁.aux G₂.aux idx₁
    let c₂ := rightBlock N G₁.aux G₂.aux idx₂
    refine ⟨prodUnnestedGraph G₁ G₂,
      {u : Fin (N + (G₁.aux + G₂.aux)) → ℝ |
        MvPolynomial.eval u (MvPolynomial.X c₁) ≤
          MvPolynomial.eval u (MvPolynomial.X c₂)},
      TauCeti.isSemialgebraic_eval_le _ _, fun z ↦ ?_⟩
    have h1' : Fin.append z ((prodUnnestedGraph G₁ G₂).val z) c₁ = f₁ z :=
      (congrFun (append_comp_leftBlock z (G₁.val z) (G₂.val z)) idx₁).trans (h₁ z)
    have h2' : Fin.append z ((prodUnnestedGraph G₁ G₂).val z) c₂ = f₂ z :=
      (congrFun (append_comp_rightBlock z (G₁.val z) (G₂.val z)) idx₂).trans (h₂ z)
    simp only [mem_basicSublevelSet_iff, Set.mem_ofPred_eq, MvPolynomial.eval_X, h1', h2']
  | empty =>
    exact ⟨trivialUnnestedGraph N, ∅, TauCeti.isSemialgebraic_empty, fun _ ↦ by simp⟩
  | univ =>
    exact ⟨trivialUnnestedGraph N, Set.univ, TauCeti.isSemialgebraic_univ, fun _ ↦ by simp⟩
  | compl _ ih =>
    rcases ih with ⟨G, C, hC, hiff⟩
    exact ⟨G, Cᶜ, hC.compl, fun z ↦ by simp [hiff z]⟩
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨G₁, C₁, hC₁, hiff₁⟩
    rcases ih₂ with ⟨G₂, C₂, hC₂, hiff₂⟩
    let C : Set (Fin (N + (G₁.aux + G₂.aux)) → ℝ) :=
      ((fun u ↦ u ∘ leftBlock N G₁.aux G₂.aux) ⁻¹' C₁) ∪
      ((fun u ↦ u ∘ rightBlock N G₁.aux G₂.aux) ⁻¹' C₂)
    refine ⟨prodUnnestedGraph G₁ G₂, C,
      (hC₁.preimage_comp _).union (hC₂.preimage_comp _), fun z ↦ ?_⟩
    dsimp only [C, prodUnnestedGraph]
    rw [Set.mem_union, Set.mem_union, Set.mem_preimage, Set.mem_preimage,
      append_comp_leftBlock, append_comp_rightBlock, hiff₁ z, hiff₂ z]
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨G₁, C₁, hC₁, hiff₁⟩
    rcases ih₂ with ⟨G₂, C₂, hC₂, hiff₂⟩
    let C : Set (Fin (N + (G₁.aux + G₂.aux)) → ℝ) :=
      ((fun u ↦ u ∘ leftBlock N G₁.aux G₂.aux) ⁻¹' C₁) ∩
      ((fun u ↦ u ∘ rightBlock N G₁.aux G₂.aux) ⁻¹' C₂)
    refine ⟨prodUnnestedGraph G₁ G₂, C,
      (hC₁.preimage_comp _).inter (hC₂.preimage_comp _), fun z ↦ ?_⟩
    dsimp only [C, prodUnnestedGraph]
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
      append_comp_leftBlock, append_comp_rightBlock, hiff₁ z, hiff₂ z]

/-- Every QF-definable set in `restrictedAnalyticDivFamily` is the existential projection of a
finite disjunction of `UnnestedBranch`es. -/
lemma exists_unnestedBranches_of_isQFDefinableIn_anDiv {N : ℕ} {S : Set (Fin N → ℝ)}
    (hS : IsQFDefinableIn restrictedAnalyticDivFamily S) :
    ∃ (p : ℕ) (branches : List (UnnestedBranch (N + p))),
      ∀ z : Fin N → ℝ,
        z ∈ S ↔ ∃ w : Fin p → ℝ, ∃ b ∈ branches, b.Holds (Fin.append z w) := by
  obtain ⟨G, C, hC, hiff⟩ := exists_unnestedGraph_of_isQFDefinableIn_anDiv hS
  let br : List (UnnestedBranch (N + G.aux)) := G.branches.map fun b ↦ b.inter ⟨C, hC, []⟩
  refine ⟨G.aux, br, fun z ↦ ?_⟩
  rw [hiff z]
  simp only [br, List.mem_map, exists_exists_and_eq_and, UnnestedBranch.holds_inter]
  have hC_holds : ∀ u : Fin (N + G.aux) → ℝ,
      (⟨C, hC, []⟩ : UnnestedBranch (N + G.aux)).Holds u ↔ u ∈ C := fun u ↦ by
    simp [UnnestedBranch.Holds]
  simp only [hC_holds]
  constructor
  · intro hCmem
    obtain ⟨b, hb, hbh⟩ := (G.holds_iff z (G.val z)).mp rfl
    exact ⟨G.val z, b, hb, hbh, hCmem⟩
  · rintro ⟨w, b, hb, hbh, hCmem⟩
    have hw : w = G.val z := (G.holds_iff z w).mpr ⟨b, hb, hbh⟩
    rwa [hw] at hCmem

/-! ### 4. Even-Power Denominator Clearing and Compact-Cube Analytic Reduction -/

/-- A compact-cube analytic sign projection:
`{x ∈ unitCube n | ∃ y ∈ unitCube k, Φ (fun j ↦ SignType.sign (F j (x, y)))}`. -/
def CubeAnalyticProj {n k M : ℕ}
    (F : Fin M → (Fin n → ℝ) × (Fin k → ℝ) → ℝ)
    (Φ : (Fin M → SignType) → Prop) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ∈ unitCube n ∧
    ∃ y : Fin k → ℝ, y ∈ unitCube k ∧
      Φ fun j ↦ SignType.sign (F j (x, y))}

@[simp] lemma mem_cubeAnalyticProj_iff {n k M : ℕ}
    {F : Fin M → (Fin n → ℝ) × (Fin k → ℝ) → ℝ}
    {Φ : (Fin M → SignType) → Prop} {x : Fin n → ℝ} :
    x ∈ CubeAnalyticProj F Φ ↔
      x ∈ unitCube n ∧ ∃ y : Fin k → ℝ, y ∈ unitCube k ∧
        Φ fun j ↦ SignType.sign (F j (x, y)) := Iff.rfl

/-- Uniform coordinate-degree bound of a multivariate polynomial on `Fin N`. -/
noncomputable def polyDegBound {N : ℕ} (P : MvPolynomial (Fin N) ℝ) : ℕ :=
  P.support.sup fun d ↦ Finset.univ.sup fun i : Fin N ↦ d i

lemma le_polyDegBound {N : ℕ} (P : MvPolynomial (Fin N) ℝ) {d : Fin N →₀ ℕ}
    (hd : d ∈ P.support) (i : Fin N) : d i ≤ polyDegBound P :=
  le_trans (Finset.le_sup (f := fun i : Fin N ↦ d i) (Finset.mem_univ i))
    (Finset.le_sup (f := fun d : Fin N →₀ ℕ ↦ Finset.univ.sup fun i : Fin N ↦ d i) hd)

/-- Coordinate-wise 3-way inversion map: `0 ↦ t`, `1, 2 ↦ t⁻¹`. -/
noncomputable def invCoord (e : Fin 3) (t : ℝ) : ℝ :=
  if e = 0 then t else t⁻¹

/-- Coordinate-wise forward map into `[-1, 1]` using `restrictedDiv`:
`0 ↦ x`, `1, 2 ↦ restrictedDiv 1 x`. -/
noncomputable def fwdCoord (e : Fin 3) (x : ℝ) : ℝ :=
  if e = 0 then x else restrictedDiv 1 x

/-- Domain region for 3-way inversion of a single real coordinate. -/
def inInvRegion (e : Fin 3) (x : ℝ) : Prop :=
  (e = 0 ∧ -1 ≤ x ∧ x ≤ 1) ∨ (e = 1 ∧ 1 < x) ∨ (e = 2 ∧ x < -1)

/-- Image region inside `[-1, 1]` for 3-way inversion of a single real coordinate. -/
def inCubeInvRegion (e : Fin 3) (u : ℝ) : Prop :=
  (e = 0 ∧ -1 ≤ u ∧ u ≤ 1) ∨ (e = 1 ∧ 0 < u ∧ u < 1) ∨ (e = 2 ∧ -1 < u ∧ u < 0)

private lemma exists_inInvRegion (x : ℝ) : ∃ e : Fin 3, inInvRegion e x := by
  by_cases h1 : 1 < x
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
  · by_cases h2 : x < -1
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, h2⟩)⟩
    · exact ⟨0, Or.inl ⟨rfl, not_lt.mp h2, not_lt.mp h1⟩⟩

private lemma inInvRegion_fwdCoord {e : Fin 3} {x : ℝ} (hx : inInvRegion e x) :
    inCubeInvRegion e (fwdCoord e x) ∧ invCoord e (fwdCoord e x) = x := by
  rcases hx with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact ⟨Or.inl ⟨rfl, h1, h2⟩, by simp [fwdCoord, invCoord]⟩
  · have hx0 : x ≠ 0 := by linarith
    have habs : |(1 : ℝ)| ≤ |x| := by rw [abs_one, abs_of_pos (by linarith)]; exact h1.le
    have hfwd : fwdCoord 1 x = x⁻¹ := by
      simp [fwdCoord, restrictedDiv_of_abs_le habs hx0, one_div]
    refine ⟨Or.inr (Or.inl ⟨rfl, ?_, ?_⟩), ?_⟩
    · rw [hfwd]; exact inv_pos.mpr (by linarith)
    · rw [hfwd]; exact inv_lt_one_of_one_lt₀ h1
    · simp [invCoord, hfwd, inv_inv]
  · have hx0 : x ≠ 0 := by linarith
    have habs : |(1 : ℝ)| ≤ |x| := by
      rw [abs_one, abs_of_neg (by linarith)]; linarith
    have hfwd : fwdCoord 2 x = x⁻¹ := by
      simp [fwdCoord, restrictedDiv_of_abs_le habs hx0, one_div]
    refine ⟨Or.inr (Or.inr ⟨rfl, ?_, ?_⟩), ?_⟩
    · rw [hfwd]
      have hpos : 0 < -x := by linarith
      have hlt : (-x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [inv_neg] at hlt
      linarith
    · rw [hfwd]; exact inv_neg_iff.mpr (by linarith)
    · simp [invCoord, hfwd, inv_inv]

private lemma inCubeInvRegion_props {e : Fin 3} {u : ℝ} (hu : inCubeInvRegion e u) :
    (-1 ≤ u ∧ u ≤ 1) ∧ (e ≠ 0 → u ≠ 0) ∧
      inInvRegion e (invCoord e u) ∧ fwdCoord e (invCoord e u) = u := by
  rcases hu with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact ⟨⟨h1, h2⟩, fun h ↦ absurd rfl h, Or.inl ⟨rfl, h1, h2⟩,
      by simp [fwdCoord, invCoord]⟩
  · have hu0 : u ≠ 0 := h1.ne'
    have hinv_gt : 1 < u⁻¹ := one_lt_inv₀ h1 |>.mpr h2
    have hinv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu0
    have habs : |(1 : ℝ)| ≤ |u⁻¹| := by
      rw [abs_one, abs_of_pos (inv_pos.mpr h1)]; exact hinv_gt.le
    refine ⟨⟨by linarith, h2.le⟩, fun _ ↦ hu0, Or.inr (Or.inl ⟨rfl, ?_⟩), ?_⟩
    · simpa [invCoord] using hinv_gt
    · simp [fwdCoord, invCoord, restrictedDiv_of_abs_le habs hinv_ne]
  · have hu0 : u ≠ 0 := h2.ne
    have hnu : 0 < -u ∧ -u < 1 := ⟨by linarith, by linarith⟩
    have hinv_lt : u⁻¹ < -1 := by
      have h1' : 1 < (-u)⁻¹ := one_lt_inv₀ hnu.1 |>.mpr hnu.2
      rw [inv_neg] at h1'
      linarith
    have hinv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu0
    have habs : |(1 : ℝ)| ≤ |u⁻¹| := by
      rw [abs_one, abs_of_neg (by linarith)]; linarith
    refine ⟨⟨h1.le, by linarith⟩, fun _ ↦ hu0, Or.inr (Or.inr ⟨rfl, ?_⟩), ?_⟩
    · simpa [invCoord] using hinv_lt
    · simp [fwdCoord, invCoord, restrictedDiv_of_abs_le habs hinv_ne]

/-- Even-power denominator clearing of `P` under inversion pattern `ε : Fin N → Fin 3`:
multiplying `P (invCoord (ε ·) (u ·))` by `∏_{ε i ≠ 0} (u i)^(2 * polyDegBound P)` yields a
polynomial with the exact same sign whenever `∀ i, ε i ≠ 0 → u i ≠ 0`. -/
noncomputable def clearInvPoly {N : ℕ} (ε : Fin N → Fin 3) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ d ∈ P.support,
    MvPolynomial.C (P.coeff d) *
      ∏ i : Fin N, MvPolynomial.X i ^ (if ε i = 0 then d i else 2 * polyDegBound P - d i)

lemma eval_clearInvPoly {N : ℕ} (ε : Fin N → Fin 3) (P : MvPolynomial (Fin N) ℝ)
    (u : Fin N → ℝ) (hu : ∀ i, ε i ≠ 0 → u i ≠ 0) :
    MvPolynomial.eval u (clearInvPoly ε P) =
      (∏ i : Fin N, if ε i = 0 then (1 : ℝ) else u i ^ (2 * polyDegBound P)) *
        MvPolynomial.eval (fun i ↦ invCoord (ε i) (u i)) P := by
  rw [clearInvPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod, ← mul_assoc, mul_comm (∏ _, _), mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_pow, MvPolynomial.eval_X, invCoord]
  by_cases h0 : ε i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hle : d i ≤ 2 * polyDegBound P := by
      have := le_polyDegBound P hd i
      omega
    have hui : u i ≠ 0 := hu i h0
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hui), ← pow_add,
      Nat.sub_add_cancel hle]

lemma sign_eval_clearInvPoly {N : ℕ} (ε : Fin N → Fin 3) (P : MvPolynomial (Fin N) ℝ)
    (u : Fin N → ℝ) (hu : ∀ i, ε i ≠ 0 → u i ≠ 0) :
    SignType.sign (MvPolynomial.eval u (clearInvPoly ε P)) =
      SignType.sign (MvPolynomial.eval (fun i ↦ invCoord (ε i) (u i)) P) := by
  rw [eval_clearInvPoly ε P u hu]
  have hpos : 0 < ∏ i : Fin N, if ε i = 0 then (1 : ℝ) else u i ^ (2 * polyDegBound P) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    by_cases h0 : ε i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, mul_comm 2, pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero _ (hu i h0))
  rw [sign_mul, sign_pos hpos, one_mul]

private lemma analyticAt_mvPolynomial_eval {N : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) : AnalyticAt ℝ (fun u : Fin N → ℝ ↦ MvPolynomial.eval u P) x := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p q ihp ihq =>
    have hfun : (fun u : Fin N → ℝ ↦ MvPolynomial.eval u (p + q)) =
        (fun u ↦ MvPolynomial.eval u p) + (fun u ↦ MvPolynomial.eval u q) :=
      funext fun u ↦ map_add _ _ _
    rw [hfun]
    exact ihp.add ihq
  | mul_X p i ihp =>
    have hfun : (fun u : Fin N → ℝ ↦ MvPolynomial.eval u (p * MvPolynomial.X i)) =
        (fun u ↦ MvPolynomial.eval u p) *
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) :=
      funext fun u ↦ by simp [map_mul, MvPolynomial.eval_X]
    rw [hfun]
    exact ihp.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).analyticAt x)

private lemma analyticAt_finAppend {n k : ℕ} (p : (Fin n → ℝ) × (Fin k → ℝ)) :
    AnalyticAt ℝ (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ Fin.append q.1 q.2) p := by
  refine analyticAt_pi_iff.2 fun u ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
  · simp only [Fin.append_left]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt _).comp
      analyticAt_fst
  · simp only [Fin.append_right]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).analyticAt _).comp
      analyticAt_snd

private lemma fin3_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  rcases e with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma isQFDefinableIn_inInvRegion {n : ℕ} (ε : Fin n → Fin 3) :
    IsQFDefinableIn restrictedAnalyticDivFamily
      {x : Fin n → ℝ | ∀ i : Fin n, inInvRegion (ε i) (x i)} := by
  have heq : {x : Fin n → ℝ | ∀ i : Fin n, inInvRegion (ε i) (x i)} =
      ⋂ i : Fin n, {x : Fin n → ℝ | inInvRegion (ε i) (x i)} := by ext; simp
  rw [heq]
  refine isQFDefinableIn_iInter fun i ↦ ?_
  rcases fin3_cases (ε i) with h | h | h <;> rw [h]
  · exact ((IsQFDefinableIn.sublevel (IsTermFun.const (-1)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.sublevel (IsTermFun.proj i) (IsTermFun.const 1))).of_eq
      (by ext x; simp [inInvRegion])
  · exact (IsQFDefinableIn.ltLocus (IsTermFun.const 1) (IsTermFun.proj i)).of_eq
      (by ext x; simp [inInvRegion])
  · exact (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.const (-1))).of_eq
      (by ext x; simp [inInvRegion])

private lemma isTermFun_fwdCoord {n : ℕ} (e : Fin 3) (i : Fin n) :
    IsTermFun restrictedAnalyticDivFamily (fun x : Fin n → ℝ ↦ fwdCoord e (x i)) := by
  rcases fin3_cases e with rfl | rfl | rfl
  · simpa [fwdCoord] using IsTermFun.proj (F := restrictedAnalyticDivFamily) i
  · simpa [fwdCoord] using isTermFun_restrictedDiv (IsTermFun.const 1) (IsTermFun.proj i)
  · simpa [fwdCoord] using isTermFun_restrictedDiv (IsTermFun.const 1) (IsTermFun.proj i)

private lemma inCubeInvRegion_iff_signs {e : Fin 3} {u : ℝ} (hu : -1 ≤ u ∧ u ≤ 1) :
    inCubeInvRegion e u ↔
      (e = 0) ∨
      (e = 1 ∧ SignType.sign u = 1 ∧ SignType.sign (1 - u) = 1) ∨
      (e = 2 ∧ SignType.sign u = -1 ∧ SignType.sign (1 + u) = 1) := by
  rcases fin3_cases e with rfl | rfl | rfl
  · simp [inCubeInvRegion, hu]
  · simp [inCubeInvRegion, sign_eq_one_iff, sub_pos]
  · simp only [inCubeInvRegion, Fin.reduceEq, false_and, true_and, false_or,
      sign_eq_neg_one_iff, sign_eq_one_iff]
    constructor <;> intro h <;> constructor <;> linarith

/-- **Compact-Cube Analytic Reduction for `restrictedAnalyticDivFamily`**:
Every projection `{x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S}` of a QF-definable
set in `restrictedAnalyticDivFamily` is covered by finitely many pairs `(G β, T β)`
(with `G β` QF-definable and `T β` a term map) pulling back compact-cube analytic sign
projections `CubeAnalyticProj (F β) (Φ β)` with explicit rational witness recovery. -/
theorem exists_cubeAnalyticProj_cover_of_isQFDefinableIn_anDiv {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} (hS : IsQFDefinableIn restrictedAnalyticDivFamily S) :
    ∃ (B : ℕ) (p : ℕ)
      (G : Fin B → Set (Fin n → ℝ))
      (T : Fin B → Fin n → (Fin n → ℝ) → ℝ)
      (M : Fin B → ℕ)
      (F : ∀ β : Fin B, Fin (M β) → (Fin n → ℝ) × (Fin (m + p) → ℝ) → ℝ)
      (Φ : ∀ β : Fin B, (Fin (M β) → SignType) → Prop)
      (invY : Fin B → Fin m → Bool),
      (∀ β, IsQFDefinableIn restrictedAnalyticDivFamily (G β)) ∧
      (∀ β i, IsTermFun restrictedAnalyticDivFamily (T β i)) ∧
      (∀ β j, AnalyticOnNhd ℝ (F β j) (unitCube n ×ˢ unitCube (m + p))) ∧
      (∀ x : Fin n → ℝ,
        (∃ y : Fin m → ℝ, Fin.append x y ∈ S) ↔
          ∃ β : Fin B, x ∈ G β ∧
            (fun i ↦ T β i x) ∈ CubeAnalyticProj (F β) (Φ β)) ∧
      (∀ (β : Fin B) (x : Fin n → ℝ) (u : Fin (m + p) → ℝ),
        x ∈ G β → u ∈ unitCube (m + p) →
        Φ β (fun j ↦ SignType.sign (F β j (fun i ↦ T β i x, u))) →
        (∀ j : Fin m, invY β j = true → u (Fin.castAdd p j) ≠ 0) ∧
        Fin.append x
          (fun j : Fin m ↦
            if invY β j then (u (Fin.castAdd p j))⁻¹ else u (Fin.castAdd p j))
            ∈ S) := by
  classical
  obtain ⟨p, branches, hbr⟩ := exists_unnestedBranches_of_isQFDefinableIn_anDiv hS
  let k : ℕ := m + p
  let N : ℕ := n + k
  -- Reassociate `Fin ((n + m) + p) ≃ Fin (n + (m + p))`.
  let eAssoc : Fin ((n + m) + p) ≃ Fin N := Fin.castOrderIso (Nat.add_assoc n m p) |>.toEquiv
  have heAssoc_append : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (w : Fin p → ℝ),
      Fin.append (Fin.append x y) w = Fin.append x (Fin.append y w) ∘ eAssoc := by
    intro x y w
    ext u
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) u
    · rw [Fin.append_left, Function.comp_apply]
      refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i₁
      · rw [Fin.append_left]
        have h1 : eAssoc (Fin.castAdd p (Fin.castAdd m i₀)) = Fin.castAdd k i₀ := by ext; rfl
        rw [h1, Fin.append_left]
      · rw [Fin.append_right]
        have h1 : eAssoc (Fin.castAdd p (Fin.natAdd n j₀)) =
            Fin.natAdd n (Fin.castAdd p j₀) := by
          ext; simp [eAssoc]
        rw [h1, Fin.append_right, Fin.append_left]
    · rw [Fin.append_right, Function.comp_apply]
      have h1 : eAssoc (Fin.natAdd (n + m) j) = Fin.natAdd n (Fin.natAdd m j) := by
        ext; simp [eAssoc, Nat.add_assoc]
      rw [h1, Fin.append_right, Fin.append_right]
  -- Pull back each branch to `Fin N`.
  let branchesN : List (UnnestedBranch N) := branches.map fun b ↦ b.pullback eAssoc
  -- Index all admissible pairs `(bIdx, ε)`.
  let Admissible : Set (Fin branchesN.length × (Fin N → Fin 3)) :=
    {p0 | ∀ c ∈ branchesN[p0.1].eqs, ∀ j : Fin c.arity, p0.2 (c.inp j) = 0}
  have hAdmFin : Admissible.Finite := Set.toFinite _
  let AdmType := {p0 : Fin branchesN.length × (Fin N → Fin 3) // p0 ∈ Admissible}
  cases nonempty_fintype AdmType
  let eB : Fin (Fintype.card AdmType) ≃ AdmType := (Fintype.equivFin AdmType).symm
  let B : ℕ := Fintype.card AdmType
  let bOf : Fin B → UnnestedBranch N := fun β ↦ branchesN[(eB β).val.1]
  let εOf : Fin B → Fin N → Fin 3 := fun β ↦ (eB β).val.2
  have hε_adm : ∀ β c, c ∈ (bOf β).eqs → ∀ j, εOf β (c.inp j) = 0 :=
    fun β c hc j ↦ (eB β).property c hc j
  -- Extract polynomial sign-condition normal form for each branch's semialgebraic part.
  choose Msemi Psemi Φsemi hsemi_eq using fun β : Fin B ↦
    (bOf β).isSemi.exists_eq_setOf_sign_eval
  -- For each β, package all analytic functions into one `Fin (M β)` family:
  -- 1) `k` triples for `u_y j`, `1 - u_y j`, `1 + u_y j` (index `Fin k ⊕ Fin k ⊕ Fin k`)
  -- 2) `Msemi β` cleared polynomials `clearInvPoly (εOf β) (Psemi β q)`
  -- 3) `(bOf β).eqs.length` analytic equations `u_out - g(u_inp)` or `1 - u_out * g(u_inp)`
  let Idx (β : Fin B) :=
    ((Fin k ⊕ Fin k) ⊕ Fin k) ⊕ (Fin (Msemi β) ⊕ Fin (bOf β).eqs.length)
  let eIdx (β : Fin B) : Fin (Fintype.card (Idx β)) ≃ Idx β := (Fintype.equivFin (Idx β)).symm
  let M : Fin B → ℕ := fun β ↦ Fintype.card (Idx β)
  let Fraw (β : Fin B) (s : Idx β) (pq : (Fin n → ℝ) × (Fin k → ℝ)) : ℝ :=
    match s with
    | Sum.inl (Sum.inl (Sum.inl j)) => pq.2 j
    | Sum.inl (Sum.inl (Sum.inr j)) => 1 - pq.2 j
    | Sum.inl (Sum.inr j) => 1 + pq.2 j
    | Sum.inr (Sum.inl q) =>
        MvPolynomial.eval (Fin.append pq.1 pq.2) (clearInvPoly (εOf β) (Psemi β q))
    | Sum.inr (Sum.inr l) =>
        let c := (bOf β).eqs[l]
        let u := Fin.append pq.1 pq.2
        if εOf β c.out = 0 then
          u c.out - c.funVal (fun j ↦ u (c.inp j))
        else
          1 - u c.out * c.funVal (fun j ↦ u (c.inp j))
  let F : ∀ β : Fin B, Fin (M β) → (Fin n → ℝ) × (Fin k → ℝ) → ℝ :=
    fun β j pq ↦ Fraw β (eIdx β j) pq
  let Φ : ∀ β : Fin B, (Fin (M β) → SignType) → Prop := fun β sv ↦
    let sv' : Idx β → SignType := fun s ↦ sv ((eIdx β).symm s)
    (∀ j : Fin k,
      let e := εOf β (Fin.natAdd n j)
      (e = 0) ∨
      (e = 1 ∧ sv' (Sum.inl (Sum.inl (Sum.inl j))) = 1 ∧
        sv' (Sum.inl (Sum.inl (Sum.inr j))) = 1) ∨
      (e = 2 ∧ sv' (Sum.inl (Sum.inl (Sum.inl j))) = -1 ∧
        sv' (Sum.inl (Sum.inr j)) = 1)) ∧
    Φsemi β (fun q ↦ sv' (Sum.inr (Sum.inl q))) ∧
    (∀ l : Fin (bOf β).eqs.length, sv' (Sum.inr (Sum.inr l)) = 0)
  let G : Fin B → Set (Fin n → ℝ) :=
    fun β ↦ {x : Fin n → ℝ | ∀ i : Fin n, inInvRegion (εOf β (Fin.castAdd k i)) (x i)}
  let T : Fin B → Fin n → (Fin n → ℝ) → ℝ :=
    fun β i x ↦ fwdCoord (εOf β (Fin.castAdd k i)) (x i)
  let invY : Fin B → Fin m → Bool :=
    fun β j ↦ decide (εOf β (Fin.natAdd n (Fin.castAdd p j)) ≠ 0)
  -- Key equivalence for a fixed `β`, `x ∈ G β`, and `u ∈ unitCube k`.
  have hΦ_iff : ∀ (β : Fin B) (x : Fin n → ℝ) (u : Fin k → ℝ),
      x ∈ G β → u ∈ unitCube k →
      (Φ β (fun j ↦ SignType.sign (F β j (fun i ↦ T β i x, u))) ↔
        (∀ j : Fin k, inCubeInvRegion (εOf β (Fin.natAdd n j)) (u j)) ∧
        (bOf β).Holds (fun r : Fin N ↦
          invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r))) := by
    intro β x u hx hu
    have hux_in : ∀ i : Fin n, inCubeInvRegion (εOf β (Fin.castAdd k i)) (T β i x) :=
      fun i ↦ (inInvRegion_fwdCoord (hx i)).1
    have hΦ_simp : Φ β (fun j ↦ SignType.sign (F β j (fun i ↦ T β i x, u))) ↔
        (∀ j : Fin k, inCubeInvRegion (εOf β (Fin.natAdd n j)) (u j)) ∧
        Φsemi β (fun q ↦ SignType.sign (MvPolynomial.eval
          (Fin.append (fun i ↦ T β i x) u) (clearInvPoly (εOf β) (Psemi β q)))) ∧
        ∀ l : Fin (bOf β).eqs.length,
          SignType.sign (Fraw β (Sum.inr (Sum.inr l)) (fun i ↦ T β i x, u)) = 0 := by
      dsimp only [Φ, F]
      simp only [Equiv.apply_symm_apply]
      refine and_congr (forall_congr' fun j ↦ ?_) Iff.rfl
      exact (inCubeInvRegion_iff_signs (mem_unitCube_iff.mp hu j)).symm
    rw [hΦ_simp]
    refine and_congr_right fun huy_in ↦ ?_
    have hne0 : ∀ r : Fin N, εOf β r ≠ 0 →
        Fin.append (fun i ↦ T β i x) u r ≠ 0 := by
      intro r
      refine Fin.addCases (fun i hr ↦ ?_) (fun j hr ↦ ?_) r
      · rw [Fin.append_left]
        exact (inCubeInvRegion_props (hux_in i)).2.1 hr
      · rw [Fin.append_right]
        exact (inCubeInvRegion_props (huy_in j)).2.1 hr
    have hsemi_iff :
        Φsemi β (fun q ↦ SignType.sign (MvPolynomial.eval
          (Fin.append (fun i ↦ T β i x) u) (clearInvPoly (εOf β) (Psemi β q)))) ↔
        (fun r : Fin N ↦
          invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r)) ∈ (bOf β).semi := by
      rw [hsemi_eq β]
      simp only [Set.mem_ofPred_eq]
      have heq : (fun q ↦ SignType.sign (MvPolynomial.eval
          (Fin.append (fun i ↦ T β i x) u) (clearInvPoly (εOf β) (Psemi β q)))) =
          (fun q ↦ SignType.sign (MvPolynomial.eval
            (fun r ↦ invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r)) (Psemi β q))) :=
        funext fun q ↦ sign_eval_clearInvPoly (εOf β) (Psemi β q) _ hne0
      rw [heq]
    have heqs_iff :
        (∀ l : Fin (bOf β).eqs.length,
          SignType.sign (Fraw β (Sum.inr (Sum.inr l)) (fun i ↦ T β i x, u)) = 0) ↔
        ∀ c ∈ (bOf β).eqs, c.Holds (fun r ↦
          invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r)) := by
      rw [List.forall_mem_iff_getElem]
      constructor
      · intro hl l hlt
        set c := (bOf β).eqs[l]
        have hc_mem : c ∈ (bOf β).eqs := List.getElem_mem hlt
        have hzero : Fraw β (Sum.inr (Sum.inr ⟨l, hlt⟩)) (fun i ↦ T β i x, u) = 0 :=
          sign_eq_zero_iff.mp (hl ⟨l, hlt⟩)
        have hinp_eq : ∀ j : Fin c.arity,
            invCoord (εOf β (c.inp j)) (Fin.append (fun i ↦ T β i x) u (c.inp j)) =
              Fin.append (fun i ↦ T β i x) u (c.inp j) := fun j ↦ by
          simp [invCoord, hε_adm β c hc_mem j]
        have hcube_all : Fin.append (fun i ↦ T β i x) u ∈ unitCube N := by
          rw [mem_unitCube_iff]
          intro r
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
          · rw [Fin.append_left]; exact (inCubeInvRegion_props (hux_in i)).1
          · rw [Fin.append_right]; exact mem_unitCube_iff.mp hu j
        refine ⟨?_, ?_⟩
        · rw [mem_unitCube_iff]
          intro j
          dsimp only
          rw [hinp_eq j]
          exact mem_unitCube_iff.mp hcube_all (c.inp j)
        · dsimp only
          simp_rw [hinp_eq]
          change (if εOf β c.out = 0 then
            Fin.append (fun i ↦ T β i x) u c.out -
              c.funVal (fun j ↦ Fin.append (fun i ↦ T β i x) u (c.inp j))
            else
              1 - Fin.append (fun i ↦ T β i x) u c.out *
                c.funVal (fun j ↦ Fin.append (fun i ↦ T β i x) u (c.inp j))) = 0 at hzero
          by_cases hout0 : εOf β c.out = 0
          · simp only [hout0, ↓reduceIte, sub_eq_zero] at hzero
            simpa [invCoord, hout0] using hzero
          · simp only [hout0, ↓reduceIte, sub_eq_zero] at hzero
            simp only [invCoord, hout0, ↓reduceIte]
            exact inv_eq_of_mul_eq_one_right hzero.symm
      · intro hc ⟨l, hlt⟩
        set c := (bOf β).eqs[l]
        have hc_mem : c ∈ (bOf β).eqs := List.getElem_mem hlt
        have hcl := hc l hlt
        have hinp_eq : ∀ j : Fin c.arity,
            invCoord (εOf β (c.inp j)) (Fin.append (fun i ↦ T β i x) u (c.inp j)) =
              Fin.append (fun i ↦ T β i x) u (c.inp j) := fun j ↦ by
          simp [invCoord, hε_adm β c hc_mem j]
        have heq_c : invCoord (εOf β c.out) (Fin.append (fun i ↦ T β i x) u c.out) =
            c.funVal (fun j ↦ invCoord (εOf β (c.inp j))
              (Fin.append (fun i ↦ T β i x) u (c.inp j))) := hcl.2
        simp_rw [hinp_eq] at heq_c
        rw [sign_eq_zero_iff]
        change (if εOf β c.out = 0 then
          Fin.append (fun i ↦ T β i x) u c.out -
            c.funVal (fun j ↦ Fin.append (fun i ↦ T β i x) u (c.inp j))
          else
            1 - Fin.append (fun i ↦ T β i x) u c.out *
              c.funVal (fun j ↦ Fin.append (fun i ↦ T β i x) u (c.inp j))) = 0
        by_cases hout0 : εOf β c.out = 0
        · simp only [invCoord, hout0, ↓reduceIte] at heq_c
          simp only [hout0, ↓reduceIte, sub_eq_zero]
          exact heq_c
        · simp only [invCoord, hout0, ↓reduceIte] at heq_c
          simp only [hout0, ↓reduceIte, sub_eq_zero]
          rw [← heq_c, mul_inv_cancel₀ (hne0 c.out hout0)]
    rw [hsemi_iff, heqs_iff]
    rfl
  refine ⟨B, p, G, T, M, F, Φ, invY, ?_, ?_, ?_, ?_, ?_⟩
  · intro β
    exact isQFDefinableIn_inInvRegion (fun i ↦ εOf β (Fin.castAdd k i))
  · intro β i
    exact isTermFun_fwdCoord (εOf β (Fin.castAdd k i)) i
  · intro β j pq hpq
    dsimp only [F]
    cases hs : eIdx β j with
    | inl a =>
      rcases a with (a | a) | a
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).analyticAt
          _).comp analyticAt_snd
      · exact analyticAt_const.sub
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).analyticAt _).comp
            analyticAt_snd)
      · exact analyticAt_const.add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).analyticAt _).comp
            analyticAt_snd)
    | inr a =>
      rcases a with q | l
      · exact (analyticAt_mvPolynomial_eval _ _).comp (analyticAt_finAppend pq)
      · let c := (bOf β).eqs[l]
        have hcube_all : Fin.append pq.1 pq.2 ∈ unitCube N := by
          rw [mem_unitCube_iff]
          intro r
          refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) r
          · rw [Fin.append_left]; exact mem_unitCube_iff.mp hpq.1 i
          · rw [Fin.append_right]; exact mem_unitCube_iff.mp hpq.2 j'
        have hinp_an : AnalyticAt ℝ
            (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ fun i : Fin c.arity ↦
              Fin.append q.1 q.2 (c.inp i)) pq :=
          analyticAt_pi_iff.2 fun i ↦
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin N ↦ ℝ) (c.inp i)).analyticAt _).comp
              (analyticAt_finAppend pq)
        have hcomp_an : AnalyticAt ℝ
            (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ c.funVal (fun i ↦
              Fin.append q.1 q.2 (c.inp i))) pq :=
          (c.analytic _ (mem_unitCube_iff.mpr fun i ↦
            mem_unitCube_iff.mp hcube_all (c.inp i))).comp hinp_an
        have hout_an : AnalyticAt ℝ
            (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ Fin.append q.1 q.2 c.out) pq :=
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin N ↦ ℝ) c.out).analyticAt _).comp
            (analyticAt_finAppend pq)
        dsimp only [Fraw]
        split_ifs
        · exact hout_an.sub hcomp_an
        · exact analyticAt_const.sub (hout_an.mul hcomp_an)
  · intro x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, b, hb, hbh⟩ := (hbr (Fin.append x y)).mp hy
      obtain ⟨bIdx, hblt, rfl⟩ := List.mem_iff_getElem.mp hb
      let zN : Fin N → ℝ := Fin.append x (Fin.append y w)
      have hbhN : (branchesN[bIdx]'(by simpa [branchesN] using hblt)).Holds zN := by
        simp only [branchesN, List.getElem_map, UnnestedBranch.holds_pullback]
        rwa [← heAssoc_append]
      choose ε hε using fun r : Fin N ↦ exists_inInvRegion (zN r)
      have hadm : (⟨bIdx, by simpa [branchesN] using hblt⟩, ε) ∈ Admissible := by
        intro c hc j
        have hcj := (hbhN.2 c hc).1
        have hbd : -1 ≤ zN (c.inp j) ∧ zN (c.inp j) ≤ 1 := mem_unitCube_iff.mp hcj j
        rcases hε (c.inp j) with ⟨he0, _, _⟩ | ⟨_, hgt⟩ | ⟨_, hlt⟩
        · exact he0
        · linarith
        · linarith
      let β : Fin B := eB.symm ⟨(⟨bIdx, by simpa [branchesN] using hblt⟩, ε), hadm⟩
      have hεβ : εOf β = ε := by simp [εOf, β]
      have hbβ : bOf β = branchesN[bIdx]'(by simpa [branchesN] using hblt) := by
        simp [bOf, β]
      have hxG : x ∈ G β := fun i ↦ by
        rw [hεβ]
        simpa only [zN, Fin.append_left] using hε (Fin.castAdd k i)
      let u : Fin k → ℝ := fun j ↦ fwdCoord (ε (Fin.natAdd n j)) (Fin.append y w j)
      have hu_in : ∀ j : Fin k, inCubeInvRegion (ε (Fin.natAdd n j)) (u j) := fun j ↦
        (inInvRegion_fwdCoord
          (by simpa only [zN, Fin.append_right] using hε (Fin.natAdd n j))).1
      have hu_cube : u ∈ unitCube k :=
        mem_unitCube_iff.mpr fun j ↦ (inCubeInvRegion_props (hu_in j)).1
      have hux_cube : (fun i ↦ T β i x) ∈ unitCube n :=
        mem_unitCube_iff.mpr fun i ↦ (inCubeInvRegion_props (inInvRegion_fwdCoord (hxG i)).1).1
      refine ⟨β, hxG, hux_cube, u, hu_cube, ?_⟩
      rw [hΦ_iff β x u hxG hu_cube]
      refine ⟨fun j ↦ by rw [hεβ]; exact hu_in j, ?_⟩
      rw [hbβ]
      have hrec : (fun r : Fin N ↦
          invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r)) = zN := by
        ext r
        rw [hεβ]
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · rw [Fin.append_left]
          dsimp only [T]
          rw [hεβ]
          have hi := hε (Fin.castAdd k i)
          simp only [zN, Fin.append_left] at hi ⊢
          exact (inInvRegion_fwdCoord hi).2
        · rw [Fin.append_right]
          have hj := hε (Fin.natAdd n j)
          simp only [zN, Fin.append_right] at hj ⊢
          exact (inInvRegion_fwdCoord hj).2
      rwa [hrec]
    · rintro ⟨β, hxG, _, u, hu_cube, hΦ⟩
      obtain ⟨huy_in, hbh⟩ := (hΦ_iff β x u hxG hu_cube).mp hΦ
      let y : Fin m → ℝ := fun j ↦
        invCoord (εOf β (Fin.natAdd n (Fin.castAdd p j))) (u (Fin.castAdd p j))
      let w : Fin p → ℝ := fun j ↦
        invCoord (εOf β (Fin.natAdd n (Fin.natAdd m j))) (u (Fin.natAdd m j))
      refine ⟨y, (hbr (Fin.append x y)).mpr ⟨w, ?_⟩⟩
      let bIdx := (eB β).val.1
      have hbIdx_lt : bIdx.val < branches.length := by simpa [branchesN] using bIdx.isLt
      refine ⟨branches[bIdx.val]'hbIdx_lt, List.getElem_mem hbIdx_lt, ?_⟩
      have hbh' : (branches[bIdx.val]'hbIdx_lt).Holds
          ((fun r ↦ invCoord (εOf β r)
            (Fin.append (fun i ↦ T β i x) u r)) ∘ eAssoc) := by
        have h1 : (branchesN[bIdx.val]'bIdx.isLt).Holds
            (fun r ↦ invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r)) := hbh
        simpa only [branchesN, List.getElem_map, UnnestedBranch.holds_pullback] using h1
      convert hbh' using 1
      ext r
      rw [heAssoc_append]
      simp only [Function.comp_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (eAssoc r)
      · rw [Fin.append_left, Fin.append_left]
        exact (inInvRegion_fwdCoord (hxG i)).2.symm
      · rw [Fin.append_right, Fin.append_right]
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simp [y]
        · simp [w]
  · intro β x u hxG hu_cube hΦ
    obtain ⟨huy_in, hbh⟩ := (hΦ_iff β x u hxG hu_cube).mp hΦ
    constructor
    · intro j htrue
      have hne : εOf β (Fin.natAdd n (Fin.castAdd p j)) ≠ 0 := by
        simpa [invY] using htrue
      exact (inCubeInvRegion_props (huy_in (Fin.castAdd p j))).2.1 hne
    · let y : Fin m → ℝ := fun j ↦
        if invY β j then (u (Fin.castAdd p j))⁻¹ else u (Fin.castAdd p j)
      let w : Fin p → ℝ := fun j ↦
        invCoord (εOf β (Fin.natAdd n (Fin.natAdd m j))) (u (Fin.natAdd m j))
      refine (hbr (Fin.append x y)).mpr ⟨w, ?_⟩
      let bIdx := (eB β).val.1
      have hbIdx_lt : bIdx.val < branches.length := by simpa [branchesN] using bIdx.isLt
      refine ⟨branches[bIdx.val]'hbIdx_lt, List.getElem_mem hbIdx_lt, ?_⟩
      have hbh' : (branches[bIdx.val]'hbIdx_lt).Holds
          ((fun r ↦ invCoord (εOf β r)
            (Fin.append (fun i ↦ T β i x) u r)) ∘ eAssoc) := by
        have h1 : (branchesN[bIdx.val]'bIdx.isLt).Holds
            (fun r ↦ invCoord (εOf β r) (Fin.append (fun i ↦ T β i x) u r)) := hbh
        simpa only [branchesN, List.getElem_map, UnnestedBranch.holds_pullback] using h1
      convert hbh' using 1
      ext r
      rw [heAssoc_append]
      simp only [Function.comp_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (eAssoc r)
      · rw [Fin.append_left, Fin.append_left]
        exact (inInvRegion_fwdCoord (hxG i)).2.symm
      · rw [Fin.append_right, Fin.append_right]
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [Fin.append_left]
          dsimp only [y, invY, invCoord]
          by_cases h0 : εOf β (Fin.natAdd n (Fin.castAdd p j₁)) = 0 <;> simp [h0]
        · simp [w]

end Real
