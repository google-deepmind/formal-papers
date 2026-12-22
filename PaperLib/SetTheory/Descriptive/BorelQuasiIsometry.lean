module

public import PaperLib.SetTheory.Descriptive.BorelGraph

import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence

/-!
# Full Pseudogroups, Graph Quasi-Isometries, and Canonical Borel Coarse Inverses

Extended path metric neighborhoods, bounded-displacement partial bijections and full pseudogroups
`SimpleGraph.fullPseudogroup` (`⊆ PEquiv X X`), graph quasi-isometries, coarse subgraph embeddings,
Lipschitz equivalence, and canonical Borel coarse inverses `SimpleGraph.borelQuasiIsoInv` for Borel
quasi-isometries between locally finite and bounded-degree Borel graphs on standard Borel spaces.

## Main declarations

- `PEquiv.relGraph`, `SimpleGraph.infEdist`, `SimpleGraph.setMetricBall`,
  `SimpleGraph.IsBoundedPartialBij`, `SimpleGraph.fullPseudogroup`,
  `SimpleGraph.IsBorelPartialBijection.isBoundedPartialBij_toPEquiv`,
  `SimpleGraph.IsBorelPartialBijection.toPEquiv_mem_fullPseudogroup`
- `SimpleGraph.IsQuasiIsometryWith`, `SimpleGraph.IsQuasiIsometry`,
  `SimpleGraph.isQuasiIsometry_iff_exists_nat`, `SimpleGraph.IsQuasiIsometry.quasiIsoInv`,
  `SimpleGraph.IsQuasiIsometry.isQuasiIsometry_quasiIsoInv`,
  `SimpleGraph.IsQuasiIsometry.exists_biLipschitz_of_injective`, `SimpleGraph.IsQuasiIsometry.comp`
- `SimpleGraph.IsCoarselyEmbeddedSubgraph`, `SimpleGraph.AreLipschitzEquivalentWith`,
  `SimpleGraph.AreLipschitzEquivalent`, `SimpleGraph.areLipschitzEquivalent_iff_isQuasiIsometry_id`
- `SimpleGraph.IsNatQuasiIsometryWith`, `SimpleGraph.closestPreimageSet`,
  `SimpleGraph.borelQuasiIsoInv`, `SimpleGraph.IsBorelQuasiIsometry`,
  `SimpleGraph.IsBorelQuasiIsometry.isBorelQuasiIsometry_borelQuasiIsoInv_of_isLocallyFinite`,
  `SimpleGraph.IsBorelQuasiIsometry.isBorelQuasiIsometry_borelQuasiIsoInv`
- `Descriptive.intCollapseZeroOne`, `Descriptive.intPathTwoGraph`,
  `Descriptive.intTriangleThreeGraph`: `[Nontrivial]` witnesses on `ℤ`.

## References

* Kazuki Okamura, *Asymptotic estimates for multiple point ranges of transient random walks on
  graphs*, arXiv:2606.00648 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Descriptive Function MeasureTheory Set

/-- Relational graph `{(y, x) : Y × X | y ∈ φ x}` of a partial equivalence `φ : PEquiv X Y`. -/
def PEquiv.relGraph {X Y : Type*} (φ : PEquiv X Y) : Set (Y × X) := {p : Y × X | p.1 ∈ φ p.2}

theorem PEquiv.relGraph_def {X Y : Type*} (φ : PEquiv X Y) :
    φ.relGraph = {p : Y × X | p.1 ∈ φ p.2} := rfl

@[simp, grind =] theorem PEquiv.mem_relGraph {X Y : Type*} {φ : PEquiv X Y} {y : Y} {x : X} :
    (y, x) ∈ φ.relGraph ↔ y ∈ φ x := Iff.rfl

@[simp, grind =] theorem PEquiv.relGraph_bot {X Y : Type*} : (⊥ : PEquiv X Y).relGraph = ∅ := by
  ext ⟨y, x⟩; simp [PEquiv.relGraph_def]

/-- The relational graph of `φ.symm` is the swapped image of `φ.relGraph`. -/
theorem PEquiv.relGraph_symm {X Y : Type*} (φ : PEquiv X Y) :
    φ.symm.relGraph = Prod.swap '' φ.relGraph := by ext ⟨x, y⟩; simp [PEquiv.mem_iff_mem φ]

/-- Monotonicity of `PEquiv.relGraph` under `PEquiv` order inclusion. -/
theorem PEquiv.relGraph_mono {X Y : Type*} {φ ψ : PEquiv X Y} (h : φ ≤ ψ) :
    φ.relGraph ⊆ ψ.relGraph := fun ⟨y, x⟩ hy ↦ PEquiv.le_def.mp h x y hy

/-- The relational graph of `φ.toPEquiv` is the swapped image of `φ.source.graphOn φ`. -/
theorem PartialEquiv.relGraph_toPEquiv {X Y : Type*} (φ : PartialEquiv X Y) :
    φ.toPEquiv.relGraph = Prod.swap '' φ.source.graphOn φ := by
  ext ⟨y, x⟩
  simp only [PEquiv.mem_relGraph, PartialEquiv.mem_toPEquiv_iff, Set.mem_image, Prod.exists,
    Set.mem_graphOn, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨x, y, ⟨hx, hxy⟩, rfl, rfl⟩,
    fun ⟨_, _, ⟨hx, hxy⟩, rfl, rfl⟩ ↦ ⟨hx, hxy⟩⟩

namespace SimpleGraph
section Pseudogroup
variable {X : Type*} (G : SimpleGraph X)
/-- Extended point-to-set graph distance `sInf (G.edist x '' A)` (`⊤` when `A = ∅`). -/
noncomputable def infEdist (x : X) (A : Set X) : ℕ∞ := sInf (G.edist x '' A)

theorem infEdist_def (x : X) (A : Set X) : G.infEdist x A = sInf (G.edist x '' A) := rfl

@[simp, grind =] theorem infEdist_empty (x : X) : G.infEdist x ∅ = ⊤ := by simp [infEdist_def]

@[simp, grind =] theorem infEdist_singleton (x y : X) : G.infEdist x {y} = G.edist x y := by
  simp [infEdist_def]

/-- Point-to-set distance is bounded above by the distance to any element `y ∈ A`. -/
theorem infEdist_le_edist {x y : X} {A : Set X} (hy : y ∈ A) : G.infEdist x A ≤ G.edist x y :=
  sInf_le (Set.mem_image_of_mem _ hy)

/-- Every element `x ∈ A` has point-to-set distance `0` to `A`. -/
theorem infEdist_eq_zero_of_mem {x : X} {A : Set X} (hx : x ∈ A) : G.infEdist x A = 0 :=
  le_antisymm ((G.infEdist_le_edist hx).trans_eq edist_self) zero_le

/-- Antitonicity of `SimpleGraph.infEdist` in the target set. -/
theorem infEdist_anti {x : X} {A B : Set X} (h : A ⊆ B) : G.infEdist x B ≤ G.infEdist x A :=
  sInf_le_sInf (Set.image_mono h)

/-- Closed `k`-neighborhood `{x : X | G.infEdist x A ≤ k}` around `A : Set X` in `G`. -/
def setMetricBall (k : ℕ) (A : Set X) : Set X := {x : X | G.infEdist x A ≤ k}

theorem setMetricBall_def (k : ℕ) (A : Set X) :
    G.setMetricBall k A = {x : X | G.infEdist x A ≤ k} := rfl

@[simp, grind =] theorem mem_setMetricBall {k : ℕ} {A : Set X} {x : X} :
    x ∈ G.setMetricBall k A ↔ G.infEdist x A ≤ k := Iff.rfl

/-- A partial bijection `φ : PEquiv X X` has **bounded displacement** in `G` if there exists
`k : ℕ` with `G.edist y x ≤ k` whenever `y ∈ φ x`. -/
def IsBoundedPartialBij (φ : PEquiv X X) : Prop := ∃ k : ℕ, ∀ x y : X, y ∈ φ x → G.edist y x ≤ k

theorem isBoundedPartialBij_def (φ : PEquiv X X) :
    G.IsBoundedPartialBij φ = (∃ k : ℕ, ∀ x y : X, y ∈ φ x → G.edist y x ≤ k) := rfl

@[simp, grind =] theorem isBoundedPartialBij_iff {φ : PEquiv X X} :
    G.IsBoundedPartialBij φ ↔ ∃ k : ℕ, ∀ x y : X, y ∈ φ x → G.edist y x ≤ k := Iff.rfl

/-- Characterization of bounded displacement via inclusion of `φ.relGraph` in some `G.distRelSet k`.
-/
theorem isBoundedPartialBij_iff_relGraph_subset_distRelSet {φ : PEquiv X X} :
    G.IsBoundedPartialBij φ ↔ ∃ k : ℕ, φ.relGraph ⊆ G.distRelSet k := by
  simp only [isBoundedPartialBij_iff, Set.subset_def, Prod.forall, PEquiv.mem_relGraph,
    mem_distRelSet]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun y x hyx ↦ hk x y hyx⟩, fun ⟨k, hk⟩ ↦ ⟨k, fun x y hyx ↦ hk y x hyx⟩⟩

/-- Characterization of bounded displacement by finiteness of the supremum displacement over
`φ.relGraph`. -/
theorem isBoundedPartialBij_iff_iSup_lt_top {φ : PEquiv X X} :
    G.IsBoundedPartialBij φ ↔ (⨆ p : φ.relGraph, G.edist p.val.1 p.val.2) < ⊤ := by
  refine ⟨fun ⟨k, hk⟩ ↦
      (iSup_le fun p : φ.relGraph ↦ hk p.val.2 p.val.1 p.property).trans_lt (WithTop.coe_lt_top k),
    fun hlt ↦ ?_⟩
  lift (⨆ p : φ.relGraph, G.edist p.val.1 p.val.2) to ℕ using hlt.ne with k hk
  exact ⟨k, fun x y hy ↦ hk ▸ le_iSup (fun p : φ.relGraph ↦ G.edist p.val.1 p.val.2) ⟨(y, x), hy⟩⟩

/-- The empty partial equivalence `⊥ : PEquiv X X` has bounded displacement in `G`. -/
theorem isBoundedPartialBij_bot : G.IsBoundedPartialBij ⊥ :=
  ⟨0, fun _ _ h ↦ False.elim (Option.not_mem_none _ h)⟩

/-- The identity partial equivalence `PEquiv.refl X` has bounded displacement in `G`. -/
theorem isBoundedPartialBij_refl : G.IsBoundedPartialBij (PEquiv.refl X) :=
  ⟨0, fun x y h ↦ by
    simp only [PEquiv.refl_apply, Option.mem_def, Option.some.injEq] at h; subst h; simp⟩

/-- Every partial identity `PEquiv.ofSet s` has bounded displacement in `G`. -/
theorem isBoundedPartialBij_ofSet (s : Set X) [DecidablePred (· ∈ s)] :
    G.IsBoundedPartialBij (PEquiv.ofSet s) :=
  ⟨0, fun _ _ h ↦ by obtain ⟨rfl, -⟩ := PEquiv.mem_ofSet_iff.mp h; simp⟩
variable {G}
/-- Bounded displacement is downward closed under restriction `ψ ≤ φ`. -/
theorem IsBoundedPartialBij.mono {φ ψ : PEquiv X X} (hle : ψ ≤ φ)
    (hφ : G.IsBoundedPartialBij φ) : G.IsBoundedPartialBij ψ :=
  let ⟨k, hk⟩ := hφ; ⟨k, fun x y hy ↦ hk x y (PEquiv.le_def.mp hle x y hy)⟩

/-- Bounded displacement is preserved under inversion `PEquiv.symm`. -/
theorem IsBoundedPartialBij.symm {φ : PEquiv X X} (hφ : G.IsBoundedPartialBij φ) :
    G.IsBoundedPartialBij φ.symm :=
  let ⟨k, hk⟩ := hφ; ⟨k, fun x y h ↦ edist_comm.trans_le (hk y x ((PEquiv.mem_iff_mem φ).mp h))⟩

/-- Bounded displacement is preserved under composition `PEquiv.trans`. -/
theorem IsBoundedPartialBij.trans {φ ψ : PEquiv X X} (hφ : G.IsBoundedPartialBij φ)
    (hψ : G.IsBoundedPartialBij ψ) : G.IsBoundedPartialBij (φ.trans ψ) := by
  obtain ⟨k₁, hk₁⟩ := hφ; obtain ⟨k₂, hk₂⟩ := hψ; refine ⟨k₂ + k₁, fun x z h ↦ ?_⟩
  obtain ⟨y, hy, hz⟩ := (PEquiv.mem_trans φ ψ x z).mp h
  exact G.edist_triangle.trans ((add_le_add (hk₂ y z hz) (hk₁ x y hy)).trans_eq (by norm_cast))

variable (G) in
/-- The **full pseudogroup** `G.fullPseudogroup : Set (PEquiv X X)` of partial bijections on `X`
having bounded displacement in `G`. -/
def fullPseudogroup : Set (PEquiv X X) := {φ : PEquiv X X | G.IsBoundedPartialBij φ}

theorem fullPseudogroup_def (G : SimpleGraph X) :
    G.fullPseudogroup = {φ : PEquiv X X | G.IsBoundedPartialBij φ} := rfl

@[simp, grind =] theorem mem_fullPseudogroup_iff {φ : PEquiv X X} :
    φ ∈ G.fullPseudogroup ↔ G.IsBoundedPartialBij φ := Iff.rfl

/-- The empty partial equivalence `⊥ : PEquiv X X` belongs to `G.fullPseudogroup`. -/
theorem bot_mem_fullPseudogroup (G : SimpleGraph X) : (⊥ : PEquiv X X) ∈ G.fullPseudogroup :=
  G.isBoundedPartialBij_bot

/-- `PEquiv.refl X` belongs to `G.fullPseudogroup`. -/
theorem refl_mem_fullPseudogroup (G : SimpleGraph X) : PEquiv.refl X ∈ G.fullPseudogroup :=
  G.isBoundedPartialBij_refl

/-- Every partial identity `PEquiv.ofSet s` belongs to `G.fullPseudogroup`. -/
theorem ofSet_mem_fullPseudogroup (G : SimpleGraph X) (s : Set X) [DecidablePred (· ∈ s)] :
    PEquiv.ofSet s ∈ G.fullPseudogroup := G.isBoundedPartialBij_ofSet s

/-- `G.fullPseudogroup` is downward closed under restriction `ψ ≤ φ`. -/
theorem mem_fullPseudogroup_of_le {φ ψ : PEquiv X X} (hle : ψ ≤ φ)
    (hφ : φ ∈ G.fullPseudogroup) : ψ ∈ G.fullPseudogroup := hφ.mono hle

/-- `G.fullPseudogroup` is closed under inversion `PEquiv.symm`. -/
theorem symm_mem_fullPseudogroup {φ : PEquiv X X} (hφ : φ ∈ G.fullPseudogroup) :
    φ.symm ∈ G.fullPseudogroup := hφ.symm

/-- `G.fullPseudogroup` is closed under composition `PEquiv.trans`. -/
theorem trans_mem_fullPseudogroup {φ ψ : PEquiv X X} (hφ : φ ∈ G.fullPseudogroup)
    (hψ : ψ ∈ G.fullPseudogroup) : φ.trans ψ ∈ G.fullPseudogroup := hφ.trans hψ

/-- Every Borel partial bijection `φ : PartialEquiv X X` of `G` has displacement `≤ 1` in `G`. -/
theorem IsBorelPartialBijection.isBoundedPartialBij_toPEquiv [MeasurableSpace X]
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) :
    G.IsBoundedPartialBij φ.toPEquiv :=
  ⟨1, fun _ _ hy ↦ (G.edist_le (Walk.cons (h.adj_of_mem_toPEquiv hy).symm .nil)).trans_eq (by simp)⟩

/-- Every Borel partial bijection `φ : PartialEquiv X X` of `G` satisfies
`φ.toPEquiv ∈ G.fullPseudogroup`. -/
theorem IsBorelPartialBijection.toPEquiv_mem_fullPseudogroup [MeasurableSpace X]
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) :
    φ.toPEquiv ∈ G.fullPseudogroup := h.isBoundedPartialBij_toPEquiv
end Pseudogroup

section QuasiIsometries
variable {X Y Z : Type*} {G H : SimpleGraph X} {G' : SimpleGraph Y} {G'' : SimpleGraph Z}
variable (G G') in
/-- A map `γ : X → Y` is an `(l, c)`-**quasi-isometry** (`G.IsQuasiIsometryWith G' l c γ`) if
`1 ≤ l`, `0 ≤ c`, finite-distance pairs match, `l⁻¹ * d₁ - c ≤ d₂ ≤ l * d₁ + c`, and
`(⨆ y, G'.infEdist y (Set.range γ)) < ⊤`. -/
def IsQuasiIsometryWith (l c : ℝ) (γ : X → Y) : Prop :=
  1 ≤ l ∧ 0 ≤ c ∧ (∀ x₁ x₂ : X, G.edist x₁ x₂ < ⊤ ↔ G'.edist (γ x₁) (γ x₂) < ⊤) ∧
    (∀ (x₁ x₂ : X) (d₁ d₂ : ℕ), G.edist x₁ x₂ = d₁ → G'.edist (γ x₁) (γ x₂) = d₂ →
      l⁻¹ * (d₁ : ℝ) - c ≤ (d₂ : ℝ) ∧ (d₂ : ℝ) ≤ l * (d₁ : ℝ) + c) ∧
    (⨆ y : Y, G'.infEdist y (Set.range γ)) < ⊤

theorem isQuasiIsometryWith_def (G : SimpleGraph X) (G' : SimpleGraph Y) (l c : ℝ) (γ : X → Y) :
    G.IsQuasiIsometryWith G' l c γ =
      (1 ≤ l ∧ 0 ≤ c ∧ (∀ x₁ x₂ : X, G.edist x₁ x₂ < ⊤ ↔ G'.edist (γ x₁) (γ x₂) < ⊤) ∧
        (∀ (x₁ x₂ : X) (d₁ d₂ : ℕ), G.edist x₁ x₂ = d₁ → G'.edist (γ x₁) (γ x₂) = d₂ →
          l⁻¹ * (d₁ : ℝ) - c ≤ (d₂ : ℝ) ∧ (d₂ : ℝ) ≤ l * (d₁ : ℝ) + c) ∧
        (⨆ y : Y, G'.infEdist y (Set.range γ)) < ⊤) := rfl

@[simp, grind =] theorem isQuasiIsometryWith_iff {l c : ℝ} {γ : X → Y} :
    G.IsQuasiIsometryWith G' l c γ ↔
      1 ≤ l ∧ 0 ≤ c ∧ (∀ x₁ x₂ : X, G.edist x₁ x₂ < ⊤ ↔ G'.edist (γ x₁) (γ x₂) < ⊤) ∧
        (∀ (x₁ x₂ : X) (d₁ d₂ : ℕ), G.edist x₁ x₂ = d₁ → G'.edist (γ x₁) (γ x₂) = d₂ →
          l⁻¹ * (d₁ : ℝ) - c ≤ (d₂ : ℝ) ∧ (d₂ : ℝ) ≤ l * (d₁ : ℝ) + c) ∧
        (⨆ y : Y, G'.infEdist y (Set.range γ)) < ⊤ := Iff.rfl

variable (G G') in
/-- A map `γ : X → Y` is a **quasi-isometry** (`G.IsQuasiIsometry G' γ`) if it is an
`(l, c)`-quasi-isometry for some `l, c : ℝ`. -/
def IsQuasiIsometry (γ : X → Y) : Prop := ∃ l c : ℝ, G.IsQuasiIsometryWith G' l c γ

theorem isQuasiIsometry_def (G : SimpleGraph X) (G' : SimpleGraph Y) (γ : X → Y) :
    G.IsQuasiIsometry G' γ = (∃ l c : ℝ, G.IsQuasiIsometryWith G' l c γ) := rfl

@[simp, grind =] theorem isQuasiIsometry_iff {γ : X → Y} :
    G.IsQuasiIsometry G' γ ↔ ∃ l c : ℝ, G.IsQuasiIsometryWith G' l c γ := Iff.rfl

/-- Every quasi-isometry preserves and reflects membership in `SimpleGraph.equivRelSet`. -/
theorem IsQuasiIsometry.mem_equivRelSet_iff {γ : X → Y} (hγ : G.IsQuasiIsometry G' γ)
    {x₁ x₂ : X} : (x₁, x₂) ∈ G.equivRelSet ↔ (γ x₁, γ x₂) ∈ G'.equivRelSet := by
  obtain ⟨_, _, _, _, hfin, _, _⟩ := hγ
  rw [mem_equivRelSet_iff_edist_lt_top, mem_equivRelSet_iff_edist_lt_top]; exact hfin x₁ x₂

/-- Every quasi-isometry preserves and reflects graph reachability. -/
theorem IsQuasiIsometry.reachable_iff {γ : X → Y} (hγ : G.IsQuasiIsometry G' γ) {x₁ x₂ : X} :
    G.Reachable x₁ x₂ ↔ G'.Reachable (γ x₁) (γ x₂) := hγ.mem_equivRelSet_iff

variable (G G') in
/-- Natural-number characterization of `G.IsQuasiIsometry G' γ` in `ℕ∞`. -/
theorem isQuasiIsometry_iff_exists_nat {γ : X → Y} :
    G.IsQuasiIsometry G' γ ↔
      ∃ L C R : ℕ, 1 ≤ L ∧ (∀ x₁ x₂ : X, G.edist x₁ x₂ < ⊤ ↔ G'.edist (γ x₁) (γ x₂) < ⊤) ∧
        (∀ x₁ x₂ : X, G.edist x₁ x₂ ≤ L * G'.edist (γ x₁) (γ x₂) + C) ∧
        (∀ x₁ x₂ : X, G'.edist (γ x₁) (γ x₂) ≤ L * G.edist x₁ x₂ + C) ∧
        (∀ y : Y, ∃ x : X, G'.edist y (γ x) ≤ R) := by
  refine ⟨fun ⟨l, c, hl, hc, hfin, hcoarse, hdensesup⟩ ↦ ?_,
    fun ⟨L, C, R, hL, hfin, hle₁, hle₂, hdense⟩ ↦ ?_⟩
  · let L : ℕ := Nat.ceil l; let K : ℕ := Nat.ceil c; let C : ℕ := L * K
    have hl_pos : 0 < l := by linarith
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hl_pos).ne'
    have hlL : l ≤ (L : ℝ) := Nat.le_ceil l; have hcK : c ≤ (K : ℝ) := Nat.le_ceil c
    lift (⨆ y : Y, G'.infEdist y (Set.range γ)) to ℕ using hdensesup.ne with R hR
    refine ⟨L, C, R, hL1, hfin, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun y ↦ ?_⟩
    · by_cases hx : G.edist x₁ x₂ < ⊤
      · have hy : G'.edist (γ x₁) (γ x₂) < ⊤ := (hfin x₁ x₂).mp hx
        lift G.edist x₁ x₂ to ℕ using hx.ne with d₁ hd₁
        lift G'.edist (γ x₁) (γ x₂) to ℕ using hy.ne with d₂ hd₂
        have h1 := (hcoarse x₁ x₂ d₁ d₂ hd₁.symm hd₂.symm).1
        have hmul : (d₁ : ℝ) - l * c ≤ l * (d₂ : ℝ) := by
          have := mul_le_mul_of_nonneg_left h1 hl_pos.le
          rwa [mul_sub, ← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul] at this
        have hLC : l * c ≤ (C : ℝ) := by
          dsimp [C]; push_cast; exact mul_le_mul hlL hcK hc (by positivity)
        have hLd : l * (d₂ : ℝ) ≤ (L : ℝ) * (d₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hlL (Nat.cast_nonneg d₂)
        exact_mod_cast (by linarith : (d₁ : ℝ) ≤ (L : ℝ) * (d₂ : ℝ) + (C : ℝ))
      · have hy : ¬ G'.edist (γ x₁) (γ x₂) < ⊤ := fun h ↦ hx ((hfin x₁ x₂).mpr h)
        rw [not_lt_top_iff] at hx hy
        rw [hx, hy, ENat.mul_top (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hL1), top_add]
    · by_cases hx : G.edist x₁ x₂ < ⊤
      · have hy : G'.edist (γ x₁) (γ x₂) < ⊤ := (hfin x₁ x₂).mp hx
        lift G.edist x₁ x₂ to ℕ using hx.ne with d₁ hd₁
        lift G'.edist (γ x₁) (γ x₂) to ℕ using hy.ne with d₂ hd₂
        have h2 := (hcoarse x₁ x₂ d₁ d₂ hd₁.symm hd₂.symm).2
        have hLd : l * (d₁ : ℝ) ≤ (L : ℝ) * (d₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hlL (Nat.cast_nonneg d₁)
        have hKC : c ≤ (C : ℝ) := by
          have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          dsimp [C]; push_cast
          exact (one_mul c).symm.le.trans (mul_le_mul h1L hcK hc (by positivity))
        exact_mod_cast (by linarith : (d₂ : ℝ) ≤ (L : ℝ) * (d₁ : ℝ) + (C : ℝ))
      · rw [not_lt_top_iff] at hx
        rw [hx, ENat.mul_top (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hL1), top_add]
        exact le_top
    · have hyR : G'.infEdist y (Set.range γ) ≤ R :=
        hR ▸ le_iSup (fun y' ↦ G'.infEdist y' (Set.range γ)) y
      have hlt : sInf (G'.edist y '' Set.range γ) < ((R + 1 : ℕ) : ℕ∞) :=
        G'.infEdist_def y (Set.range γ) ▸
          hyR.trans_lt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self R))
      obtain ⟨_, ⟨z, ⟨x, rfl⟩, rfl⟩, hx⟩ := sInf_lt_iff.mp hlt
      lift G'.edist y (γ x) to ℕ using (hx.trans (WithTop.coe_lt_top _)).ne with d hd
      exact ⟨x, hd ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hx))⟩
  · refine ⟨(L : ℝ), (C : ℝ), by exact_mod_cast hL, Nat.cast_nonneg C, hfin,
      fun x₁ x₂ d₁ d₂ hd₁ hd₂ ↦ ?_, (iSup_le fun y ↦ ?_).trans_lt (WithTop.coe_lt_top R)⟩
    · have h1 := hd₁ ▸ hd₂ ▸ hle₁ x₁ x₂; have h2 := hd₁ ▸ hd₂ ▸ hle₂ x₁ x₂
      have h1_real : (d₁ : ℝ) ≤ (L : ℝ) * (d₂ : ℝ) + (C : ℝ) := by
        exact_mod_cast (by exact_mod_cast h1 : d₁ ≤ L * d₂ + C)
      have h2_real : (d₂ : ℝ) ≤ (L : ℝ) * (d₁ : ℝ) + (C : ℝ) := by
        exact_mod_cast (by exact_mod_cast h2 : d₂ ≤ L * d₁ + C)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hdiv : (L : ℝ)⁻¹ * (d₁ : ℝ) ≤ (d₂ : ℝ) + (L : ℝ)⁻¹ * (C : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1_real (inv_nonneg.mpr hL_pos.le)
        rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at this
      have hC_le : (L : ℝ)⁻¹ * (C : ℝ) ≤ (C : ℝ) :=
        (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by exact_mod_cast hL))
          (Nat.cast_nonneg C)).trans_eq (one_mul _)
      exact ⟨by linarith, h2_real⟩
    · obtain ⟨x, hx⟩ := hdense y; exact (G'.infEdist_le_edist (Set.mem_range_self x)).trans hx

variable (G) in
/-- The identity map is a `(1, 0)`-quasi-isometry on `G`. -/
theorem isQuasiIsometryWith_id : G.IsQuasiIsometryWith G 1 0 id := by
  refine ⟨le_rfl, le_rfl, fun _ _ ↦ Iff.rfl, fun _ _ d₁ d₂ hd₁ hd₂ ↦ ?_, ?_⟩
  · obtain rfl : d₁ = d₂ := ENat.natCast_inj.mp (hd₁.symm.trans hd₂); simp
  · refine (iSup_le fun y ↦ ?_).trans_lt (WithTop.coe_lt_top 0)
    rw [Set.range_id, G.infEdist_eq_zero_of_mem (Set.mem_univ y)]; exact zero_le

variable (G) in
/-- The identity map is a quasi-isometry on `G`. -/
theorem isQuasiIsometry_id : G.IsQuasiIsometry G id := ⟨1, 0, G.isQuasiIsometryWith_id⟩

/-- Classical coarse inverse `hγ.quasiIsoInv : Y → X` of a quasi-isometry `γ : (X, G) → (Y, G')`. -/
noncomputable def IsQuasiIsometry.quasiIsoInv {γ : X → Y} (hγ : G.IsQuasiIsometry G' γ) (y : Y) :
    X :=
  @dite _ (y ∈ Set.range γ) (Classical.propDecidable _) (fun hy ↦ Classical.choose hy)
    (fun _ ↦ Classical.choose
      (((G.isQuasiIsometry_iff_exists_nat G').mp hγ).choose_spec.choose_spec.choose_spec.2.2.2.2 y))

/-- On `Set.range γ`, `hγ.quasiIsoInv` is a right inverse of `γ`. -/
theorem IsQuasiIsometry.gamma_quasiIsoInv_of_mem_range {γ : X → Y} (hγ : G.IsQuasiIsometry G' γ)
    {y : Y} (hy : y ∈ Set.range γ) : γ (hγ.quasiIsoInv y) = y := by
  dsimp [IsQuasiIsometry.quasiIsoInv]; split_ifs; exact Classical.choose_spec hy

/-- For every `x : X`, `γ (hγ.quasiIsoInv (γ x)) = γ x`. -/
theorem IsQuasiIsometry.gamma_quasiIsoInv_gamma {γ : X → Y} (hγ : G.IsQuasiIsometry G' γ)
    (x : X) : γ (hγ.quasiIsoInv (γ x)) = γ x :=
  hγ.gamma_quasiIsoInv_of_mem_range (Set.mem_range_self x)

/-- For an injective quasi-isometry `γ`, `hγ.quasiIsoInv ∘ γ = id`. -/
theorem IsQuasiIsometry.quasiIsoInv_comp_eq_id_of_injective {γ : X → Y}
    (hγ : G.IsQuasiIsometry G' γ) (hinj : Injective γ) : hγ.quasiIsoInv ∘ γ = id := by
  ext x; exact hinj (hγ.gamma_quasiIsoInv_gamma x)

/-- The composition `γ ∘ hγ.quasiIsoInv` stays within uniformly bounded `G'`-distance of `id`. -/
theorem IsQuasiIsometry.exists_edist_comp_quasiIsoInv_le {γ : X → Y}
    (hγ : G.IsQuasiIsometry G' γ) : ∃ R : ℕ, ∀ y : Y, G'.edist (γ (hγ.quasiIsoInv y)) y ≤ R := by
  let hnat := (G.isQuasiIsometry_iff_exists_nat G').mp hγ
  refine ⟨hnat.choose_spec.choose_spec.choose, fun y ↦ ?_⟩
  dsimp [IsQuasiIsometry.quasiIsoInv]; split_ifs with hy
  · rw [Classical.choose_spec hy, edist_self]; exact zero_le
  · exact edist_comm.trans_le
      (Classical.choose_spec (hnat.choose_spec.choose_spec.choose_spec.2.2.2.2 y))

/-- The supremum displacement of `γ ∘ hγ.quasiIsoInv` from `id` in `G'` is finite. -/
theorem IsQuasiIsometry.iSup_edist_comp_quasiIsoInv_lt_top {γ : X → Y}
    (hγ : G.IsQuasiIsometry G' γ) : (⨆ y : Y, G'.edist (γ (hγ.quasiIsoInv y)) y) < ⊤ :=
  let ⟨R, hR⟩ := hγ.exists_edist_comp_quasiIsoInv_le; (iSup_le hR).trans_lt (WithTop.coe_lt_top R)

/-- The composition `hγ.quasiIsoInv ∘ γ` stays within uniformly bounded `G`-distance of `id`. -/
theorem IsQuasiIsometry.exists_edist_quasiIsoInv_comp_le {γ : X → Y}
    (hγ : G.IsQuasiIsometry G' γ) : ∃ C : ℕ, ∀ x : X, G.edist (hγ.quasiIsoInv (γ x)) x ≤ C := by
  obtain ⟨L, C, _, _, _, hle₁, _, _⟩ := (G.isQuasiIsometry_iff_exists_nat G').mp hγ
  exact ⟨C, fun x ↦ by simpa [hγ.gamma_quasiIsoInv_gamma x] using hle₁ (hγ.quasiIsoInv (γ x)) x⟩

/-- The supremum displacement of `hγ.quasiIsoInv ∘ γ` from `id` in `G` is finite. -/
theorem IsQuasiIsometry.iSup_edist_quasiIsoInv_comp_lt_top {γ : X → Y}
    (hγ : G.IsQuasiIsometry G' γ) : (⨆ x : X, G.edist (hγ.quasiIsoInv (γ x)) x) < ⊤ :=
  let ⟨C, hC⟩ := hγ.exists_edist_quasiIsoInv_comp_le; (iSup_le hC).trans_lt (WithTop.coe_lt_top C)

/-- The chosen coarse inverse `hγ.quasiIsoInv` of a quasi-isometry `γ` is a quasi-isometry. -/
theorem IsQuasiIsometry.isQuasiIsometry_quasiIsoInv {γ : X → Y} (hγ : G.IsQuasiIsometry G' γ) :
    G'.IsQuasiIsometry G hγ.quasiIsoInv := by
  obtain ⟨L, C, _, hL, _, hle₁, hle₂, _⟩ := (G.isQuasiIsometry_iff_exists_nat G').mp hγ
  obtain ⟨R, hR⟩ := hγ.exists_edist_comp_quasiIsoInv_le
  obtain ⟨C₀, hC₀⟩ := hγ.exists_edist_quasiIsoInv_comp_le
  rw [G'.isQuasiIsometry_iff_exists_nat G]
  refine ⟨L, 2 * L * R + C, C₀, hL, fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_,
    fun x ↦ ⟨γ x, edist_comm.trans_le (hC₀ x)⟩⟩
  · have h1 : G'.edist (γ (hγ.quasiIsoInv y₁)) y₁ < ⊤ := (hR y₁).trans_lt (WithTop.coe_lt_top R)
    have h2 : G'.edist (γ (hγ.quasiIsoInv y₂)) y₂ < ⊤ := (hR y₂).trans_lt (WithTop.coe_lt_top R)
    rw [← G'.mem_equivRelSet_iff_edist_lt_top] at h1 h2 ⊢
    rw [← G.mem_equivRelSet_iff_edist_lt_top, hγ.mem_equivRelSet_iff]
    exact ⟨fun hy ↦ h1.trans (hy.trans h2.symm), fun hγy ↦ h1.symm.trans (hγy.trans h2)⟩
  · have hd₁ : G'.edist y₁ (γ (hγ.quasiIsoInv y₁)) ≤ R := edist_comm.trans_le (hR y₁)
    have hRL : (R : ℕ∞) + R ≤ (2 * L * R : ℕ) := by norm_cast; nlinarith
    calc G'.edist y₁ y₂
      _ ≤ G'.edist y₁ (γ (hγ.quasiIsoInv y₁)) +
          (G'.edist (γ (hγ.quasiIsoInv y₁)) (γ (hγ.quasiIsoInv y₂)) +
            G'.edist (γ (hγ.quasiIsoInv y₂)) y₂) :=
        G'.edist_triangle.trans (add_le_add le_rfl G'.edist_triangle)
      _ ≤ (R : ℕ∞) + ((L * G.edist (hγ.quasiIsoInv y₁) (hγ.quasiIsoInv y₂) + C) + R) :=
        add_le_add hd₁ (add_le_add (hle₂ _ _) (hR y₂))
      _ = L * G.edist (hγ.quasiIsoInv y₁) (hγ.quasiIsoInv y₂) + ((R : ℕ∞) + R + C) := by abel
      _ ≤ L * G.edist (hγ.quasiIsoInv y₁) (hγ.quasiIsoInv y₂) + ((2 * L * R : ℕ) + (C : ℕ∞)) :=
        add_le_add le_rfl (add_le_add hRL le_rfl)
      _ = L * G.edist (hγ.quasiIsoInv y₁) (hγ.quasiIsoInv y₂) + ((2 * L * R + C : ℕ) : ℕ∞) := by
        norm_cast
  · have hd₂ : G'.edist y₂ (γ (hγ.quasiIsoInv y₂)) ≤ R := edist_comm.trans_le (hR y₂)
    have htri : G'.edist (γ (hγ.quasiIsoInv y₁)) (γ (hγ.quasiIsoInv y₂)) ≤
        (R : ℕ∞) + (G'.edist y₁ y₂ + R) :=
      (G'.edist_triangle.trans (add_le_add le_rfl G'.edist_triangle)).trans
        (add_le_add (hR y₁) (add_le_add le_rfl hd₂))
    calc G.edist (hγ.quasiIsoInv y₁) (hγ.quasiIsoInv y₂)
      _ ≤ L * G'.edist (γ (hγ.quasiIsoInv y₁)) (γ (hγ.quasiIsoInv y₂)) + C := hle₁ _ _
      _ ≤ L * ((R : ℕ∞) + (G'.edist y₁ y₂ + R)) + C :=
        add_le_add (mul_le_mul_right htri _) le_rfl
      _ = L * G'.edist y₁ y₂ + ((2 * L * R + C : ℕ) : ℕ∞) := by
        rw [left_distrib, left_distrib]
        have halg : (L : ℕ∞) * R + (L * G'.edist y₁ y₂ + L * R) + C =
            L * G'.edist y₁ y₂ + (L * R + L * R + C) := by abel
        rw [halg]; congr 1; norm_cast; ring

/-- Every injective quasi-isometry is `l`-bi-Lipschitz for some `l ≥ 1`. -/
theorem IsQuasiIsometry.exists_biLipschitz_of_injective {γ : X → Y}
    (hγ : G.IsQuasiIsometry G' γ) (hinj : Injective γ) :
    ∃ l : ℕ, 1 ≤ l ∧ (∀ x₁ x₂ : X, G.edist x₁ x₂ ≤ l * G'.edist (γ x₁) (γ x₂)) ∧
      (∀ x₁ x₂ : X, G'.edist (γ x₁) (γ x₂) ≤ l * G.edist x₁ x₂) := by
  obtain ⟨L, C, _, hL, _, hle₁, hle₂, _⟩ := (G.isQuasiIsometry_iff_exists_nat G').mp hγ
  have hstep {a b : ℕ∞} (ha0 : b = 0 → a = 0) (hle : a ≤ L * b + C) :
      a ≤ ((L + C : ℕ) : ℕ∞) * b := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · simp [hb0, ha0 hb0]
    · have hpos : (1 : ℕ∞) ≤ b := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hb0)
      calc a ≤ L * b + C * b :=
            hle.trans (add_le_add le_rfl (by simpa using mul_le_mul_right hpos (C : ℕ∞)))
        _ = ((L + C : ℕ) : ℕ∞) * b := by rw [Nat.cast_add, add_mul]
  exact ⟨L + C, by omega,
    fun x₁ x₂ ↦ hstep (fun h ↦ G.edist_eq_zero_iff.mpr (hinj (G'.edist_eq_zero_iff.mp h)))
      (hle₁ x₁ x₂),
    fun x₁ x₂ ↦ hstep (fun h ↦ G'.edist_eq_zero_iff.mpr (congrArg γ (G.edist_eq_zero_iff.mp h)))
      (hle₂ x₁ x₂)⟩

/-- Composition of graph quasi-isometries. -/
theorem IsQuasiIsometry.comp {γ : X → Y} {δ : Y → Z} (hδ : G'.IsQuasiIsometry G'' δ)
    (hγ : G.IsQuasiIsometry G' γ) : G.IsQuasiIsometry G'' (δ ∘ γ) := by
  obtain ⟨L₁, C₁, R₁, hL₁, hfin₁, hle₁₁, hle₁₂, hdense₁⟩ :=
    (G.isQuasiIsometry_iff_exists_nat G').mp hγ
  obtain ⟨L₂, C₂, R₂, hL₂, hfin₂, hle₂₁, hle₂₂, hdense₂⟩ :=
    (G'.isQuasiIsometry_iff_exists_nat G'').mp hδ
  rw [G.isQuasiIsometry_iff_exists_nat G'']
  refine ⟨L₁ * L₂, L₁ * C₂ + C₁ + (L₂ * C₁ + C₂), R₂ + (L₂ * R₁ + C₂), Nat.mul_pos hL₁ hL₂,
    fun x₁ x₂ ↦ (hfin₁ x₁ x₂).trans (hfin₂ (γ x₁) (γ x₂)),
    fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun z ↦ ?_⟩
  · calc G.edist x₁ x₂ ≤ L₁ * G'.edist (γ x₁) (γ x₂) + C₁ := hle₁₁ x₁ x₂
      _ ≤ L₁ * (L₂ * G''.edist (δ (γ x₁)) (δ (γ x₂)) + C₂) + C₁ :=
        add_le_add (mul_le_mul_right (hle₂₁ (γ x₁) (γ x₂)) _) le_rfl
      _ = ((L₁ * L₂ : ℕ) : ℕ∞) * G''.edist ((δ ∘ γ) x₁) ((δ ∘ γ) x₂) +
          ((L₁ * C₂ + C₁ : ℕ) : ℕ∞) := by
        dsimp [Function.comp]; rw [left_distrib, ← mul_assoc, add_assoc]; norm_cast
      _ ≤ ((L₁ * L₂ : ℕ) : ℕ∞) * G''.edist ((δ ∘ γ) x₁) ((δ ∘ γ) x₂) +
          ((L₁ * C₂ + C₁ + (L₂ * C₁ + C₂) : ℕ) : ℕ∞) :=
        add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _))
  · calc G''.edist ((δ ∘ γ) x₁) ((δ ∘ γ) x₂)
      _ ≤ L₂ * G'.edist (γ x₁) (γ x₂) + C₂ := hle₂₂ (γ x₁) (γ x₂)
      _ ≤ L₂ * (L₁ * G.edist x₁ x₂ + C₁) + C₂ :=
        add_le_add (mul_le_mul_right (hle₁₂ x₁ x₂) _) le_rfl
      _ = ((L₁ * L₂ : ℕ) : ℕ∞) * G.edist x₁ x₂ + ((L₂ * C₁ + C₂ : ℕ) : ℕ∞) := by
        rw [left_distrib, ← mul_assoc, add_assoc]; congr 2; exact_mod_cast Nat.mul_comm L₂ L₁
      _ ≤ ((L₁ * L₂ : ℕ) : ℕ∞) * G.edist x₁ x₂ +
          ((L₁ * C₂ + C₁ + (L₂ * C₁ + C₂) : ℕ) : ℕ∞) :=
        add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_add_left _ _))
  · obtain ⟨y, hy⟩ := hdense₂ z; obtain ⟨x, hx⟩ := hdense₁ y; refine ⟨x, ?_⟩
    calc G''.edist z ((δ ∘ γ) x) ≤ G''.edist z (δ y) + G''.edist (δ y) (δ (γ x)) :=
          G''.edist_triangle
      _ ≤ (R₂ : ℕ∞) + (L₂ * G'.edist y (γ x) + C₂) := add_le_add hy (hle₂₂ y (γ x))
      _ ≤ (R₂ : ℕ∞) + (L₂ * (R₁ : ℕ∞) + C₂) :=
        add_le_add le_rfl (add_le_add (mul_le_mul_right hx _) le_rfl)
      _ = ((R₂ + (L₂ * R₁ + C₂) : ℕ) : ℕ∞) := by norm_cast

variable (G H) in
/-- `H ≤ G` is a **coarsely embedded subgraph** of `G` (`G.IsCoarselyEmbeddedSubgraph H`) if
`∀ k, ∃ l, H.distRelSet k ⊆ G.distRelSet l ∧ G.distRelSet k ∩ H.equivRelSet ⊆ H.distRelSet l`. -/
def IsCoarselyEmbeddedSubgraph : Prop :=
  H ≤ G ∧ ∀ k : ℕ, ∃ l : ℕ,
    H.distRelSet k ⊆ G.distRelSet l ∧ G.distRelSet k ∩ H.equivRelSet ⊆ H.distRelSet l

theorem isCoarselyEmbeddedSubgraph_def (G H : SimpleGraph X) :
    G.IsCoarselyEmbeddedSubgraph H = (H ≤ G ∧ ∀ k : ℕ, ∃ l : ℕ,
      H.distRelSet k ⊆ G.distRelSet l ∧ G.distRelSet k ∩ H.equivRelSet ⊆ H.distRelSet l) := rfl

@[simp, grind =] theorem isCoarselyEmbeddedSubgraph_iff :
    G.IsCoarselyEmbeddedSubgraph H ↔ H ≤ G ∧ ∀ k : ℕ, ∃ l : ℕ,
      H.distRelSet k ⊆ G.distRelSet l ∧ G.distRelSet k ∩ H.equivRelSet ⊆ H.distRelSet l := Iff.rfl

/-- Monotonicity of `SimpleGraph.distRelSet` with respect to subgraph inclusion `H ≤ G`. -/
theorem distRelSet_subset_of_le (hle : H ≤ G) (k : ℕ) : H.distRelSet k ⊆ G.distRelSet k :=
  fun _ hp ↦ (edist_anti hle).trans hp

/-- Simplified characterization of `SimpleGraph.IsCoarselyEmbeddedSubgraph` assuming `H ≤ G`. -/
theorem isCoarselyEmbeddedSubgraph_iff_of_le (hle : H ≤ G) :
    G.IsCoarselyEmbeddedSubgraph H ↔
      ∀ k : ℕ, ∃ l : ℕ, G.distRelSet k ∩ H.equivRelSet ⊆ H.distRelSet l := by
  rw [isCoarselyEmbeddedSubgraph_iff, and_iff_right hle]
  refine ⟨fun h k ↦ let ⟨l, _, h₂⟩ := h k; ⟨l, h₂⟩, fun h k ↦ ?_⟩; obtain ⟨l, hl⟩ := h k
  exact ⟨max k l, (distRelSet_subset_of_le hle k).trans (G.distRelSet_mono (le_max_left k l)),
    hl.trans (H.distRelSet_mono (le_max_right k l))⟩

variable (G) in
/-- Every graph `G` is a coarsely embedded subgraph of itself. -/
theorem isCoarselyEmbeddedSubgraph_refl : G.IsCoarselyEmbeddedSubgraph G :=
  ⟨le_rfl, fun k ↦ ⟨k, Set.Subset.rfl, Set.inter_subset_left⟩⟩

variable (G) in
/-- The empty graph `⊥` is a coarsely embedded subgraph of every graph `G`. -/
theorem isCoarselyEmbeddedSubgraph_bot : G.IsCoarselyEmbeddedSubgraph ⊥ := by
  refine (isCoarselyEmbeddedSubgraph_iff_of_le bot_le).mpr fun _ ↦ ⟨0, ?_⟩
  rintro ⟨x, y⟩ ⟨_, hreach⟩; rw [mem_equivRelSet, reachable_bot] at hreach; subst hreach
  simp [distRelSet_zero]

/-- Transitivity of `SimpleGraph.IsCoarselyEmbeddedSubgraph`. -/
theorem IsCoarselyEmbeddedSubgraph.trans {K : SimpleGraph X}
    (hGH : G.IsCoarselyEmbeddedSubgraph H) (hHK : H.IsCoarselyEmbeddedSubgraph K) :
    G.IsCoarselyEmbeddedSubgraph K := by
  refine (isCoarselyEmbeddedSubgraph_iff_of_le (hHK.1.trans hGH.1)).mpr fun k ↦ ?_
  obtain ⟨l₁, _, h₁⟩ := hGH.2 k; obtain ⟨l₂, _, h₂⟩ := hHK.2 l₁
  exact ⟨l₂, fun _ ⟨hGk, hK⟩ ↦ h₂ ⟨h₁ ⟨hGk, equivRelSet_mono hHK.1 hK⟩, hK⟩⟩

variable (G) in
/-- Graphs `G` and `H` on `X` are **`l`-Lipschitz equivalent** (`G.AreLipschitzEquivalentWith l H`)
if `1 ≤ l`, `H.adjSet ⊆ G.distRelSet l`, and `G.adjSet ⊆ H.distRelSet l`. -/
def AreLipschitzEquivalentWith (l : ℕ) (H : SimpleGraph X) : Prop :=
  1 ≤ l ∧ H.adjSet ⊆ G.distRelSet l ∧ G.adjSet ⊆ H.distRelSet l

theorem areLipschitzEquivalentWith_def (G : SimpleGraph X) (l : ℕ) (H : SimpleGraph X) :
    G.AreLipschitzEquivalentWith l H =
      (1 ≤ l ∧ H.adjSet ⊆ G.distRelSet l ∧ G.adjSet ⊆ H.distRelSet l) := rfl

@[simp, grind =] theorem areLipschitzEquivalentWith_iff {l : ℕ} :
    G.AreLipschitzEquivalentWith l H ↔
      1 ≤ l ∧ H.adjSet ⊆ G.distRelSet l ∧ G.adjSet ⊆ H.distRelSet l := Iff.rfl

variable (G H) in
/-- Graphs `G` and `H` on `X` are **Lipschitz equivalent** (`G.AreLipschitzEquivalent H`) if they
are `l`-Lipschitz equivalent for some `l : ℕ`. -/
def AreLipschitzEquivalent : Prop := ∃ l : ℕ, G.AreLipschitzEquivalentWith l H

theorem areLipschitzEquivalent_def (G H : SimpleGraph X) :
    G.AreLipschitzEquivalent H = (∃ l : ℕ, G.AreLipschitzEquivalentWith l H) := rfl

@[simp, grind =] theorem areLipschitzEquivalent_iff :
    G.AreLipschitzEquivalent H ↔ ∃ l : ℕ, G.AreLipschitzEquivalentWith l H := Iff.rfl

/-- Symmetry of `SimpleGraph.AreLipschitzEquivalentWith`. -/
theorem AreLipschitzEquivalentWith.symm {l : ℕ} (h : G.AreLipschitzEquivalentWith l H) :
    H.AreLipschitzEquivalentWith l G := ⟨h.1, h.2.2, h.2.1⟩

/-- Symmetry of `SimpleGraph.AreLipschitzEquivalent`. -/
theorem AreLipschitzEquivalent.symm (h : G.AreLipschitzEquivalent H) :
    H.AreLipschitzEquivalent G := let ⟨l, hl⟩ := h; ⟨l, hl.symm⟩

variable (G) in
/-- Every graph `G` is `1`-Lipschitz equivalent to itself. -/
theorem areLipschitzEquivalentWith_one_refl : G.AreLipschitzEquivalentWith 1 G := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> (rw [distRelSet_one]; exact Set.subset_union_right)

variable (G) in
/-- Reflexivity of `SimpleGraph.AreLipschitzEquivalent`. -/
theorem areLipschitzEquivalent_refl : G.AreLipschitzEquivalent G :=
  ⟨1, G.areLipschitzEquivalentWith_one_refl⟩

/-- If every `H`-edge has `G`-distance at most `l` (`1 ≤ l`), then `G.edist x y ≤ l * H.edist x y`
for all `x, y : X`. -/
theorem edist_le_mul_of_adjSet_subset_distRelSet {l : ℕ} (hl : 1 ≤ l)
    (h : H.adjSet ⊆ G.distRelSet l) (x y : X) : G.edist x y ≤ l * H.edist x y := by
  by_cases hxy : H.edist x y = ⊤
  · rw [hxy, ENat.mul_top (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hl)]; exact le_top
  · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hxy; rw [← hp]; clear hp hxy
    induction p with
    | nil => simp
    | @cons u v w hadj q ih =>
      calc G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
        _ ≤ l + l * (q.length : ℕ∞) := add_le_add (mem_distRelSet.mp (h (mem_adjSet.mpr hadj))) ih
        _ = l * (Walk.cons hadj q).length := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- `G` and `H` are Lipschitz equivalent iff `id : (X, H) → (X, G)` is a quasi-isometry. -/
theorem areLipschitzEquivalent_iff_isQuasiIsometry_id :
    G.AreLipschitzEquivalent H ↔ H.IsQuasiIsometry G id := by
  refine ⟨fun ⟨l, hl, hHG, hGH⟩ ↦ ?_, fun hqi ↦ ?_⟩
  · rw [H.isQuasiIsometry_iff_exists_nat G]
    have h1 := edist_le_mul_of_adjSet_subset_distRelSet hl hHG
    have h2 := edist_le_mul_of_adjSet_subset_distRelSet hl hGH
    exact ⟨l, 0, 0, hl, fun x₁ x₂ ↦ ⟨fun h ↦ (h1 x₁ x₂).trans_lt
      (WithTop.mul_lt_top (WithTop.coe_lt_top l) h), fun h ↦ (h2 x₁ x₂).trans_lt
      (WithTop.mul_lt_top (WithTop.coe_lt_top l) h)⟩,
      fun x₁ x₂ ↦ by simpa using h2 x₁ x₂, fun x₁ x₂ ↦ by simpa using h1 x₁ x₂,
      fun y ↦ ⟨y, by simp⟩⟩
  · obtain ⟨l, hl, hle₁, hle₂⟩ := hqi.exists_biLipschitz_of_injective injective_id
    refine ⟨l, hl, ?_, ?_⟩
    · rintro ⟨x, y⟩ hadj; rw [mem_distRelSet]; simpa [edist_eq_one_iff_adj.mpr hadj] using hle₂ x y
    · rintro ⟨x, y⟩ hadj; rw [mem_distRelSet]; simpa [edist_eq_one_iff_adj.mpr hadj] using hle₁ x y

/-- Transitivity of `SimpleGraph.AreLipschitzEquivalent`. -/
theorem AreLipschitzEquivalent.trans {K : SimpleGraph X}
    (hGH : G.AreLipschitzEquivalent H) (hHK : H.AreLipschitzEquivalent K) :
    G.AreLipschitzEquivalent K := by
  rw [areLipschitzEquivalent_iff_isQuasiIsometry_id] at hGH hHK ⊢; exact hGH.comp hHK
end QuasiIsometries

section BorelCoarseInverse
variable {X Y : Type*} (G : SimpleGraph X) (G' : SimpleGraph Y)
/-- A map `γ : X → Y` is a natural-number `(l, c, r)`-**quasi-isometry**
(`G.IsNatQuasiIsometryWith G' l c r γ`) if `1 ≤ l`, `γ` is an `(l, c)`-coarse embedding, and every
`y : Y` lies within `G'`-distance `r` of `γ(X)`. -/
def IsNatQuasiIsometryWith (l c r : ℕ) (γ : X → Y) : Prop :=
  1 ≤ l ∧ (∀ x₁ x₂ : X, G.edist x₁ x₂ ≤ (l : ℕ∞) * G'.edist (γ x₁) (γ x₂) + (c : ℕ∞)) ∧
    (∀ x₁ x₂ : X, G'.edist (γ x₁) (γ x₂) ≤ (l : ℕ∞) * G.edist x₁ x₂ + (c : ℕ∞)) ∧
    (∀ y : Y, ∃ x : X, G'.edist y (γ x) ≤ (r : ℕ∞))

theorem isNatQuasiIsometryWith_def (l c r : ℕ) (γ : X → Y) :
    G.IsNatQuasiIsometryWith G' l c r γ = (1 ≤ l ∧
      (∀ x₁ x₂ : X, G.edist x₁ x₂ ≤ (l : ℕ∞) * G'.edist (γ x₁) (γ x₂) + (c : ℕ∞)) ∧
      (∀ x₁ x₂ : X, G'.edist (γ x₁) (γ x₂) ≤ (l : ℕ∞) * G.edist x₁ x₂ + (c : ℕ∞)) ∧
      (∀ y : Y, ∃ x : X, G'.edist y (γ x) ≤ (r : ℕ∞))) := rfl

@[simp, grind =] theorem isNatQuasiIsometryWith_iff {l c r : ℕ} {γ : X → Y} :
    G.IsNatQuasiIsometryWith G' l c r γ ↔ 1 ≤ l ∧
      (∀ x₁ x₂ : X, G.edist x₁ x₂ ≤ (l : ℕ∞) * G'.edist (γ x₁) (γ x₂) + (c : ℕ∞)) ∧
      (∀ x₁ x₂ : X, G'.edist (γ x₁) (γ x₂) ≤ (l : ℕ∞) * G.edist x₁ x₂ + (c : ℕ∞)) ∧
      (∀ y : Y, ∃ x : X, G'.edist y (γ x) ≤ (r : ℕ∞)) := Iff.rfl

/-- Closest-preimage set `{x : X | G'.edist y (γ x) = ⨅ z : X, G'.edist y (γ z)}` of `y : Y`. -/
def closestPreimageSet (γ : X → Y) (y : Y) : Set X :=
  {x : X | G'.edist y (γ x) = ⨅ z : X, G'.edist y (γ z)}

theorem closestPreimageSet_def (γ : X → Y) (y : Y) :
    G'.closestPreimageSet γ y = {x : X | G'.edist y (γ x) = ⨅ z : X, G'.edist y (γ z)} := rfl
variable {G G'}
@[simp, grind =] theorem mem_closestPreimageSet_iff {γ : X → Y} {y : Y} {x : X} :
    x ∈ G'.closestPreimageSet γ y ↔ G'.edist y (γ x) = ⨅ z : X, G'.edist y (γ z) := Iff.rfl

/-- The multiplicative stretch constant of an `(l, c, r)`-quasi-isometry satisfies `1 ≤ l`. -/
theorem IsNatQuasiIsometryWith.one_le {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) : 1 ≤ l := hγ.1

/-- Lower coarse distance bound for a natural-number `(l, c, r)`-quasi-isometry. -/
theorem IsNatQuasiIsometryWith.edist_le {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x₁ x₂ : X) :
    G.edist x₁ x₂ ≤ (l : ℕ∞) * G'.edist (γ x₁) (γ x₂) + (c : ℕ∞) := hγ.2.1 x₁ x₂

/-- Upper coarse distance bound for a natural-number `(l, c, r)`-quasi-isometry. -/
theorem IsNatQuasiIsometryWith.edist_apply_le {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x₁ x₂ : X) :
    G'.edist (γ x₁) (γ x₂) ≤ (l : ℕ∞) * G.edist x₁ x₂ + (c : ℕ∞) := hγ.2.2.1 x₁ x₂

/-- Coarse surjectivity witness for a natural-number `(l, c, r)`-quasi-isometry. -/
theorem IsNatQuasiIsometryWith.exists_edist_le {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (y : Y) :
    ∃ x : X, G'.edist y (γ x) ≤ (r : ℕ∞) := hγ.2.2.2 y

/-- A natural-number `(l, c, r)`-quasi-isometry preserves and reflects finite graph distances. -/
theorem IsNatQuasiIsometryWith.edist_lt_top_iff {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x₁ x₂ : X) :
    G.edist x₁ x₂ < ⊤ ↔ G'.edist (γ x₁) (γ x₂) < ⊤ :=
  ⟨fun hx ↦ (hγ.edist_apply_le x₁ x₂).trans_lt (WithTop.add_lt_top.mpr
      ⟨WithTop.mul_lt_top (WithTop.coe_lt_top l) hx, WithTop.coe_lt_top c⟩),
    fun hy ↦ (hγ.edist_le x₁ x₂).trans_lt (WithTop.add_lt_top.mpr
      ⟨WithTop.mul_lt_top (WithTop.coe_lt_top l) hy, WithTop.coe_lt_top c⟩)⟩

variable (G G') in
/-- `G.IsQuasiIsometry G' γ` iff `G.IsNatQuasiIsometryWith G' l c r γ` for some `l, c, r : ℕ`. -/
theorem isQuasiIsometry_iff_exists_isNatQuasiIsometryWith {γ : X → Y} :
    G.IsQuasiIsometry G' γ ↔ ∃ l c r : ℕ, G.IsNatQuasiIsometryWith G' l c r γ := by
  rw [G.isQuasiIsometry_iff_exists_nat]
  exact ⟨fun ⟨l, c, r, hl, _, hle₁, hle₂, hdense⟩ ↦ ⟨l, c, r, hl, hle₁, hle₂, hdense⟩,
    fun ⟨l, c, r, hγ⟩ ↦ ⟨l, c, r, hγ.one_le, hγ.edist_lt_top_iff, hγ.edist_le,
      hγ.edist_apply_le, hγ.exists_edist_le⟩⟩

/-- Every natural-number `(l, c, r)`-quasi-isometry is a `SimpleGraph.IsQuasiIsometry`. -/
theorem IsNatQuasiIsometryWith.isQuasiIsometry {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) : G.IsQuasiIsometry G' γ :=
  (G.isQuasiIsometry_iff_exists_isNatQuasiIsometryWith G').mpr ⟨l, c, r, hγ⟩

/-- If some `x : X` satisfies `G'.edist y (γ x) ≤ r`, then `G'.closestPreimageSet γ y` is nonempty.
-/
theorem nonempty_closestPreimageSet_of_edist_le {γ : X → Y} {y : Y} {r : ℕ}
    (h : ∃ x : X, G'.edist y (γ x) ≤ (r : ℕ∞)) : (G'.closestPreimageSet γ y).Nonempty := by
  classical
  have hex : ∃ k : ℕ, ∃ x : X, G'.edist y (γ x) = (k : ℕ∞) := by
    rcases h with ⟨x₀, hx₀⟩; generalize hd : G'.edist y (γ x₀) = e at hx₀; cases e with
    | top => exact False.elim (ENat.top_ne_natCast r (top_le_iff.mp hx₀).symm)
    | coe k => exact ⟨k, x₀, hd⟩
  obtain ⟨x₀, hx₀⟩ := Nat.find_spec hex
  have hmin : ∀ z : X, ((Nat.find hex : ℕ) : ℕ∞) ≤ G'.edist y (γ z) := fun z ↦ by
    generalize hd : G'.edist y (γ z) = e; cases e with
    | top => exact le_top
    | coe m => rw [ENat.natCast_le_natCast]; exact Nat.find_min' hex ⟨z, hd⟩
  have hiInf : (⨅ z : X, G'.edist y (γ z)) = ((Nat.find hex : ℕ) : ℕ∞) :=
    le_antisymm (hx₀ ▸ iInf_le (fun z : X ↦ G'.edist y (γ z)) x₀) (le_iInf hmin)
  exact ⟨x₀, by simp [closestPreimageSet_def, hx₀, hiInf]⟩

/-- Existence of `x` with `G'.edist y (γ x) ≤ r` bounds the infimum distance by `r`. -/
theorem iInf_edist_le_of_exists_edist_le {γ : X → Y} {y : Y} {r : ℕ}
    (h : ∃ x : X, G'.edist y (γ x) ≤ (r : ℕ∞)) : (⨅ z : X, G'.edist y (γ z)) ≤ (r : ℕ∞) :=
  let ⟨x₁, hx₁⟩ := h; (iInf_le (fun z : X ↦ G'.edist y (γ z)) x₁).trans hx₁

/-- `G'.closestPreimageSet γ y` is nonempty for every `(l, c, r)`-quasi-isometry `γ`. -/
theorem IsNatQuasiIsometryWith.nonempty_closestPreimageSet {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (y : Y) : (G'.closestPreimageSet γ y).Nonempty :=
  nonempty_closestPreimageSet_of_edist_le (hγ.exists_edist_le y)

/-- For an `(l, c, r)`-quasi-isometry `γ`, `⨅ z, G'.edist y (γ z) ≤ r` for every `y : Y`. -/
theorem IsNatQuasiIsometryWith.iInf_edist_le {l c r : ℕ} {γ : X → Y}
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (y : Y) : (⨅ z : X, G'.edist y (γ z)) ≤ (r : ℕ∞) :=
  iInf_edist_le_of_exists_edist_le (hγ.exists_edist_le y)

private lemma edist_le_of_edist_apply_le {l c k : ℕ} {γ : X → Y}
    (h : ∀ x₁ x₂ : X, G.edist x₁ x₂ ≤ (l : ℕ∞) * G'.edist (γ x₁) (γ x₂) + (c : ℕ∞))
    {y : Y} {x₀ x : X} (hx₀ : G'.edist y (γ x₀) ≤ (k : ℕ∞)) (hx : G'.edist y (γ x) ≤ (k : ℕ∞)) :
    G.edist x₀ x ≤ ((2 * l * k + c : ℕ) : ℕ∞) := by
  have htri : G'.edist (γ x₀) (γ x) ≤ ((2 * k : ℕ) : ℕ∞) := by
    calc G'.edist (γ x₀) (γ x) ≤ G'.edist y (γ x₀) + G'.edist y (γ x) := by
          rw [G'.edist_comm (u := y)]; exact G'.edist_triangle
      _ ≤ (k : ℕ∞) + (k : ℕ∞) := add_le_add hx₀ hx
      _ = ((2 * k : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
  calc G.edist x₀ x ≤ (l : ℕ∞) * G'.edist (γ x₀) (γ x) + (c : ℕ∞) := h x₀ x
    _ ≤ (l : ℕ∞) * ((2 * k : ℕ) : ℕ∞) + (c : ℕ∞) :=
      add_le_add_left (mul_le_mul_right htri (l : ℕ∞)) (c : ℕ∞)
    _ = ((2 * l * k + c : ℕ) : ℕ∞) := by norm_cast; ring

/-- In a locally finite graph `G`, every `k`-ball preimage `{x | G'.edist y (γ x) ≤ k}` under an
`(l, c, r)`-quasi-isometry is finite. -/
theorem IsNatQuasiIsometryWith.finite_edist_preimage {l c r : ℕ} {γ : X → Y}
    (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hγ : G.IsNatQuasiIsometryWith G' l c r γ)
    (k : ℕ) (y : Y) : {x : X | G'.edist y (γ x) ≤ (k : ℕ∞)}.Finite := by
  by_cases hne : {x : X | G'.edist y (γ x) ≤ (k : ℕ∞)}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact (finite_edist_le_of_finite_neighborSet hfinX (2 * l * k + c) x₀).subset fun _ hx ↦
      edist_le_of_edist_apply_le hγ.edist_le hx₀ hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- In any locally finite graph `G`, `G'.closestPreimageSet γ y` is finite for every `y : Y`. -/
theorem IsNatQuasiIsometryWith.finite_closestPreimageSet {l c r : ℕ} {γ : X → Y}
    (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hγ : G.IsNatQuasiIsometryWith G' l c r γ)
    (y : Y) : (G'.closestPreimageSet γ y).Finite :=
  (hγ.finite_edist_preimage hfinX r y).subset fun _ hx ↦
    (mem_closestPreimageSet_iff.mp hx).trans_le (hγ.iInf_edist_le y)

/-- Degree-`d_X` cardinality bound on `{x | G'.edist y (γ x) ≤ k}` for an
`(l, c, r)`-quasi-isometry. -/
theorem IsNatQuasiIsometryWith.encard_edist_preimage_le {d_X l c r : ℕ} {γ : X → Y}
    (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hγ : G.IsNatQuasiIsometryWith G' l c r γ)
    (k : ℕ) (y : Y) :
    {x : X | G'.edist y (γ x) ≤ (k : ℕ∞)}.encard ≤ ((d_X + 1) ^ (2 * l * k + c + 1) : ℕ) := by
  by_cases hne : {x : X | G'.edist y (γ x) ≤ (k : ℕ∞)}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine (Set.encard_le_encard fun _ hx ↦ ?_).trans
      (G.encard_verticalSection_edist_le hdX (2 * l * k + c) x₀)
    rw [mem_verticalSection]; exact edist_le_of_edist_apply_le hγ.edist_le hx₀ hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.encard_empty]; exact zero_le

/-- Degree-`d_X` bound `(G'.closestPreimageSet γ y).encard ≤ (d_X + 1) ^ (2 * l * r + c + 1)`. -/
theorem IsNatQuasiIsometryWith.encard_closestPreimageSet_le {d_X l c r : ℕ} {γ : X → Y}
    (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hγ : G.IsNatQuasiIsometryWith G' l c r γ)
    (y : Y) : (G'.closestPreimageSet γ y).encard ≤ ((d_X + 1) ^ (2 * l * r + c + 1) : ℕ) :=
  (Set.encard_le_encard fun _ hx ↦
    (mem_closestPreimageSet_iff.mp hx).trans_le (hγ.iInf_edist_le y)).trans
    (hγ.encard_edist_preimage_le hdX r y)
variable [MeasurableSpace X]
variable (G') in
/-- Canonical **Borel coarse inverse** `G'.borelQuasiIsoInv γ : Y → X` sending each `y : Y` to the
`BorelLE`-least element `borelMin (G'.closestPreimageSet γ y)`. -/
noncomputable def borelQuasiIsoInv [StandardBorelSpace X] [Nonempty X] (γ : X → Y) (y : Y) : X :=
  borelMin (G'.closestPreimageSet γ y)

theorem borelQuasiIsoInv_def [StandardBorelSpace X] [Nonempty X] (G' : SimpleGraph Y) (γ : X → Y)
    (y : Y) : G'.borelQuasiIsoInv γ y = borelMin (G'.closestPreimageSet γ y) := rfl

/-- In a locally finite graph `G`, `G'.borelQuasiIsoInv γ y` belongs to
`G'.closestPreimageSet γ y`. -/
theorem IsNatQuasiIsometryWith.borelQuasiIsoInv_mem_closestPreimageSet_of_finite
    [StandardBorelSpace X] [Nonempty X] {l c r : ℕ} {γ : X → Y}
    (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hγ : G.IsNatQuasiIsometryWith G' l c r γ)
    (y : Y) : G'.borelQuasiIsoInv γ y ∈ G'.closestPreimageSet γ y :=
  borelMin_mem (hγ.nonempty_closestPreimageSet y) (hγ.finite_closestPreimageSet hfinX y)

/-- Bounded-degree form of `borelQuasiIsoInv_mem_closestPreimageSet_of_finite`. -/
theorem IsNatQuasiIsometryWith.borelQuasiIsoInv_mem_closestPreimageSet [StandardBorelSpace X]
    [Nonempty X] {d_X l c r : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (y : Y) :
    G'.borelQuasiIsoInv γ y ∈ G'.closestPreimageSet γ y :=
  hγ.borelQuasiIsoInv_mem_closestPreimageSet_of_finite
    (fun x ↦ Set.finite_of_encard_le_coe (hdX x)) y

/-- In any locally finite graph `G`, `G'.edist y (γ (G'.borelQuasiIsoInv γ y)) ≤ r`. -/
theorem IsNatQuasiIsometryWith.edist_apply_borelQuasiIsoInv_le_of_finite [StandardBorelSpace X]
    [Nonempty X] {l c r : ℕ} {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (y : Y) :
    G'.edist y (γ (G'.borelQuasiIsoInv γ y)) ≤ (r : ℕ∞) := by
  rw [mem_closestPreimageSet_iff.mp
    (hγ.borelQuasiIsoInv_mem_closestPreimageSet_of_finite hfinX y)]
  exact hγ.iInf_edist_le y

/-- Bounded-degree form of `edist_apply_borelQuasiIsoInv_le_of_finite`. -/
theorem IsNatQuasiIsometryWith.edist_apply_borelQuasiIsoInv_le [StandardBorelSpace X] [Nonempty X]
    {d_X l c r : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (y : Y) :
    G'.edist y (γ (G'.borelQuasiIsoInv γ y)) ≤ (r : ℕ∞) :=
  hγ.edist_apply_borelQuasiIsoInv_le_of_finite (fun x ↦ Set.finite_of_encard_le_coe (hdX x)) y

/-- In a locally finite graph `G`, `G'.borelQuasiIsoInv γ y` is `BorelLE`-minimal in
`G'.closestPreimageSet γ y`. -/
theorem IsNatQuasiIsometryWith.borelLE_borelQuasiIsoInv_of_finite [StandardBorelSpace X]
    [Nonempty X] {l c r : ℕ} {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) {y : Y} {x : X}
    (hx : x ∈ G'.closestPreimageSet γ y) : BorelLE (G'.borelQuasiIsoInv γ y) x :=
  borelLE_borelMin (hγ.nonempty_closestPreimageSet y) (hγ.finite_closestPreimageSet hfinX y) hx

/-- Bounded-degree form of `borelLE_borelQuasiIsoInv_of_finite`. -/
theorem IsNatQuasiIsometryWith.borelLE_borelQuasiIsoInv [StandardBorelSpace X] [Nonempty X]
    {d_X l c r : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) {y : Y} {x : X}
    (hx : x ∈ G'.closestPreimageSet γ y) : BorelLE (G'.borelQuasiIsoInv γ y) x :=
  hγ.borelLE_borelQuasiIsoInv_of_finite (fun z ↦ Set.finite_of_encard_le_coe (hdX z)) hx

/-- In a locally finite graph `G`, `γ (G'.borelQuasiIsoInv γ (γ x)) = γ x` for every `x : X`. -/
theorem IsNatQuasiIsometryWith.apply_borelQuasiIsoInv_apply_of_finite [StandardBorelSpace X]
    [Nonempty X] {l c r : ℕ} {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x : X) : γ (G'.borelQuasiIsoInv γ (γ x)) = γ x := by
  have hmem := mem_closestPreimageSet_iff.mp
    (hγ.borelQuasiIsoInv_mem_closestPreimageSet_of_finite hfinX (γ x))
  have hle : G'.edist (γ x) (γ (G'.borelQuasiIsoInv γ (γ x))) ≤ 0 := by
    rw [hmem]; exact (iInf_le (fun z : X ↦ G'.edist (γ x) (γ z)) x).trans (by simp)
  exact (G'.edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle)).symm

/-- Bounded-degree form of `apply_borelQuasiIsoInv_apply_of_finite`. -/
theorem IsNatQuasiIsometryWith.apply_borelQuasiIsoInv_apply [StandardBorelSpace X] [Nonempty X]
    {d_X l c r : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x : X) : γ (G'.borelQuasiIsoInv γ (γ x)) = γ x :=
  hγ.apply_borelQuasiIsoInv_apply_of_finite (fun z ↦ Set.finite_of_encard_le_coe (hdX z)) x

/-- In any locally finite graph `G`, `G.edist (G'.borelQuasiIsoInv γ (γ x)) x ≤ c`. -/
theorem IsNatQuasiIsometryWith.edist_borelQuasiIsoInv_apply_le_of_finite [StandardBorelSpace X]
    [Nonempty X] {l c r : ℕ} {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x : X) :
    G.edist (G'.borelQuasiIsoInv γ (γ x)) x ≤ (c : ℕ∞) := by
  simpa [hγ.apply_borelQuasiIsoInv_apply_of_finite hfinX x] using
    hγ.edist_le (G'.borelQuasiIsoInv γ (γ x)) x

/-- Bounded-degree form of `edist_borelQuasiIsoInv_apply_le_of_finite`. -/
theorem IsNatQuasiIsometryWith.edist_borelQuasiIsoInv_apply_le [StandardBorelSpace X] [Nonempty X]
    {d_X l c r : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (x : X) :
    G.edist (G'.borelQuasiIsoInv γ (γ x)) x ≤ (c : ℕ∞) :=
  hγ.edist_borelQuasiIsoInv_apply_le_of_finite (fun z ↦ Set.finite_of_encard_le_coe (hdX z)) x

/-- For injective `γ` on a locally finite graph `G`, `G'.borelQuasiIsoInv γ ∘ γ = id`. -/
theorem borelQuasiIsoInv_comp_self_of_injective_of_finite [StandardBorelSpace X] [Nonempty X]
    {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hγ : G.IsQuasiIsometry G' γ)
    (hinj : Injective γ) : G'.borelQuasiIsoInv γ ∘ γ = id := by
  rcases (G.isQuasiIsometry_iff_exists_isNatQuasiIsometryWith G').mp hγ with ⟨l, c, r, hγ⟩
  ext x; exact hinj (hγ.apply_borelQuasiIsoInv_apply_of_finite hfinX x)

/-- Bounded-degree form of `borelQuasiIsoInv_comp_self_of_injective_of_finite`. -/
theorem borelQuasiIsoInv_comp_self_of_injective [StandardBorelSpace X] [Nonempty X] {d_X : ℕ}
    {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hγ : G.IsQuasiIsometry G' γ)
    (hinj : Injective γ) : G'.borelQuasiIsoInv γ ∘ γ = id :=
  borelQuasiIsoInv_comp_self_of_injective_of_finite
    (fun z ↦ Set.finite_of_encard_le_coe (hdX z)) hγ hinj

/-- In any locally finite graph `G`, `G'.borelQuasiIsoInv γ` is an
`(l, 2 * l * r + c + 2 * r, c)`-quasi-isometry `(Y, G') → (X, G)`. -/
theorem IsNatQuasiIsometryWith.isNatQuasiIsometryWith_borelQuasiIsoInv_of_finite
    [StandardBorelSpace X] [Nonempty X] {l c r : ℕ} {γ : X → Y}
    (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hγ : G.IsNatQuasiIsometryWith G' l c r γ) :
    G'.IsNatQuasiIsometryWith G l (2 * l * r + c + 2 * r) c (G'.borelQuasiIsoInv γ) := by
  let inv := G'.borelQuasiIsoInv γ
  refine ⟨hγ.one_le, fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_, fun x ↦ ?_⟩
  · have h₁ := hγ.edist_apply_borelQuasiIsoInv_le_of_finite hfinX y₁
    have h₂ := hγ.edist_apply_borelQuasiIsoInv_le_of_finite hfinX y₂
    calc G'.edist y₁ y₂ ≤ G'.edist y₁ (γ (inv y₁)) +
          (G'.edist (γ (inv y₁)) (γ (inv y₂)) + G'.edist (γ (inv y₂)) y₂) :=
          G'.edist_triangle.trans (add_le_add_right G'.edist_triangle _)
      _ = G'.edist (γ (inv y₁)) (γ (inv y₂)) +
          (G'.edist y₁ (γ (inv y₁)) + G'.edist y₂ (γ (inv y₂))) := by
        rw [G'.edist_comm (u := γ (inv y₂))]; abel
      _ ≤ ((l : ℕ∞) * G.edist (inv y₁) (inv y₂) + (c : ℕ∞)) + ((r : ℕ∞) + (r : ℕ∞)) :=
        add_le_add (hγ.edist_apply_le _ _) (add_le_add h₁ h₂)
      _ ≤ (l : ℕ∞) * G.edist (inv y₁) (inv y₂) + ((2 * l * r + c + 2 * r : ℕ) : ℕ∞) := by
        rw [add_assoc]; refine add_le_add_right ?_ _; norm_cast; omega
  · have h₁ := hγ.edist_apply_borelQuasiIsoInv_le_of_finite hfinX y₁
    have h₂ := hγ.edist_apply_borelQuasiIsoInv_le_of_finite hfinX y₂
    have htri : G'.edist (γ (inv y₁)) (γ (inv y₂)) ≤ G'.edist y₁ y₂ + ((2 * r : ℕ) : ℕ∞) := by
      calc G'.edist (γ (inv y₁)) (γ (inv y₂)) ≤
            G'.edist (γ (inv y₁)) y₁ + (G'.edist y₁ y₂ + G'.edist y₂ (γ (inv y₂))) :=
            G'.edist_triangle.trans (add_le_add_right G'.edist_triangle _)
        _ = G'.edist y₁ y₂ + (G'.edist y₁ (γ (inv y₁)) + G'.edist y₂ (γ (inv y₂))) := by
          rw [G'.edist_comm (u := γ (inv y₁))]; abel
        _ ≤ G'.edist y₁ y₂ + ((r : ℕ∞) + (r : ℕ∞)) := add_le_add_right (add_le_add h₁ h₂) _
        _ = G'.edist y₁ y₂ + ((2 * r : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
    calc G.edist (inv y₁) (inv y₂) ≤ (l : ℕ∞) * G'.edist (γ (inv y₁)) (γ (inv y₂)) + (c : ℕ∞) :=
          hγ.edist_le _ _
      _ ≤ (l : ℕ∞) * (G'.edist y₁ y₂ + ((2 * r : ℕ) : ℕ∞)) + (c : ℕ∞) :=
        add_le_add_left (mul_le_mul_right htri (l : ℕ∞)) (c : ℕ∞)
      _ = (l : ℕ∞) * G'.edist y₁ y₂ + ((2 * l * r + c : ℕ) : ℕ∞) := by
        rw [mul_add, add_assoc]; congr 1; norm_cast; ring
      _ ≤ (l : ℕ∞) * G'.edist y₁ y₂ + ((2 * l * r + c + 2 * r : ℕ) : ℕ∞) :=
        add_le_add_right (ENat.natCast_le_natCast.mpr (by omega)) _
  · exact ⟨γ x, G.edist_comm.trans_le (hγ.edist_borelQuasiIsoInv_apply_le_of_finite hfinX x)⟩

/-- Bounded-degree form of `isNatQuasiIsometryWith_borelQuasiIsoInv_of_finite`. -/
theorem IsNatQuasiIsometryWith.isNatQuasiIsometryWith_borelQuasiIsoInv [StandardBorelSpace X]
    [Nonempty X] {d_X l c r : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) :
    G'.IsNatQuasiIsometryWith G l (2 * l * r + c + 2 * r) c (G'.borelQuasiIsoInv γ) :=
  hγ.isNatQuasiIsometryWith_borelQuasiIsoInv_of_finite
    fun z ↦ Set.finite_of_encard_le_coe (hdX z)

/-- In a locally finite graph `G`, `G'.borelQuasiIsoInv γ` is a quasi-isometry `(Y, G') → (X, G)`.
-/
theorem IsQuasiIsometry.isQuasiIsometry_borelQuasiIsoInv_of_finite [StandardBorelSpace X]
    [Nonempty X] {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite)
    (hγ : G.IsQuasiIsometry G' γ) : G'.IsQuasiIsometry G (G'.borelQuasiIsoInv γ) := by
  rcases (G.isQuasiIsometry_iff_exists_isNatQuasiIsometryWith G').mp hγ with ⟨l, c, r, hγ_qi⟩
  exact (hγ_qi.isNatQuasiIsometryWith_borelQuasiIsoInv_of_finite hfinX).isQuasiIsometry

/-- Bounded-degree form of `isQuasiIsometry_borelQuasiIsoInv_of_finite`. -/
theorem IsQuasiIsometry.isQuasiIsometry_borelQuasiIsoInv [StandardBorelSpace X] [Nonempty X]
    {d_X : ℕ} {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X)
    (hγ : G.IsQuasiIsometry G' γ) : G'.IsQuasiIsometry G (G'.borelQuasiIsoInv γ) :=
  hγ.isQuasiIsometry_borelQuasiIsoInv_of_finite fun z ↦ Set.finite_of_encard_le_coe (hdX z)
variable [MeasurableSpace Y]
variable (G G') in
/-- A map `γ : X → Y` between measurable graphs is a **Borel quasi-isometry**
(`G.IsBorelQuasiIsometry G' γ`) if `γ` is measurable and a quasi-isometry. -/
def IsBorelQuasiIsometry (γ : X → Y) : Prop := Measurable γ ∧ G.IsQuasiIsometry G' γ

theorem isBorelQuasiIsometry_def (G : SimpleGraph X) (G' : SimpleGraph Y) (γ : X → Y) :
    G.IsBorelQuasiIsometry G' γ = (Measurable γ ∧ G.IsQuasiIsometry G' γ) := rfl

@[simp, grind =] theorem isBorelQuasiIsometry_iff {γ : X → Y} :
    G.IsBorelQuasiIsometry G' γ ↔ Measurable γ ∧ G.IsQuasiIsometry G' γ := Iff.rfl

/-- Every Borel quasi-isometry is measurable. -/
theorem IsBorelQuasiIsometry.measurable {γ : X → Y} (h : G.IsBorelQuasiIsometry G' γ) :
    Measurable γ := h.1

/-- Every Borel quasi-isometry is a graph quasi-isometry. -/
theorem IsBorelQuasiIsometry.isQuasiIsometry {γ : X → Y} (h : G.IsBorelQuasiIsometry G' γ) :
    G.IsQuasiIsometry G' γ := h.2

/-- Composition of Borel quasi-isometries is a Borel quasi-isometry. -/
theorem IsBorelQuasiIsometry.comp {Z : Type*} [MeasurableSpace Z] {G'' : SimpleGraph Z}
    {γ : X → Y} {δ : Y → Z} (hδ : G'.IsBorelQuasiIsometry G'' δ)
    (hγ : G.IsBorelQuasiIsometry G' γ) : G.IsBorelQuasiIsometry G'' (δ ∘ γ) :=
  ⟨hδ.measurable.comp hγ.measurable, hδ.isQuasiIsometry.comp hγ.isQuasiIsometry⟩
variable [StandardBorelSpace X] [StandardBorelSpace Y]
/-- Sublevel sets `{y | ⨅ z, G'.edist y (γ z) ≤ k}` are measurable for locally finite `G` and
locally finite Borel `G'`. -/
theorem IsNatQuasiIsometryWith.measurableSet_iInf_edist_le_of_isLocallyFinite {l c r : ℕ}
    {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hG' : G'.IsLocallyFiniteBorelGraph)
    (hγ_meas : Measurable γ) (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (k : ℕ) :
    MeasurableSet {y : Y | (⨅ z : X, G'.edist y (γ z)) ≤ (k : ℕ∞)} := by
  let Q : Set (Y × X) := {p : Y × X | G'.edist p.1 (γ p.2) ≤ (k : ℕ∞)}
  have hQ_meas : MeasurableSet Q :=
    (measurable_fst.prodMk (hγ_meas.comp measurable_snd)) (hG'.measurableSet_edist_le_nat k)
  have hQ_cnt : ∀ y : Y, (verticalSection Q y).Countable :=
    fun y ↦ (hγ.finite_edist_preimage hfinX k y).countable
  have heq : {y : Y | (⨅ z : X, G'.edist y (γ z)) ≤ (k : ℕ∞)} = Prod.fst '' Q := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Q, exists_and_right, exists_eq_right]
    refine ⟨fun hle ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ (iInf_le (fun z : X ↦ G'.edist y (γ z)) x₀).trans hx₀⟩
    obtain ⟨x₀, hx₀⟩ := nonempty_closestPreimageSet_of_edist_le (hγ.exists_edist_le y)
    exact ⟨x₀, (mem_closestPreimageSet_iff.mp hx₀).trans_le hle⟩
  rw [heq]; exact hQ_meas.fst_image_of_countable_verticalSection hQ_cnt

/-- Level sets `{y | ⨅ z, G'.edist y (γ z) = k}` are measurable for locally finite `G` and locally
finite Borel `G'`. -/
theorem IsNatQuasiIsometryWith.measurableSet_iInf_edist_eq_coe_of_isLocallyFinite {l c r : ℕ}
    {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hG' : G'.IsLocallyFiniteBorelGraph)
    (hγ_meas : Measurable γ) (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (k : ℕ) :
    MeasurableSet {y : Y | (⨅ z : X, G'.edist y (γ z)) = (k : ℕ∞)} := by
  cases k with
  | zero =>
    have heq : {y : Y | (⨅ z : X, G'.edist y (γ z)) = (0 : ℕ)} =
        {y : Y | (⨅ z : X, G'.edist y (γ z)) ≤ (0 : ℕ)} := by ext y; simp
    rw [heq]; exact hγ.measurableSet_iInf_edist_le_of_isLocallyFinite hfinX hG' hγ_meas 0
  | succ k =>
    have heq : {y : Y | (⨅ z : X, G'.edist y (γ z)) = ((k + 1 : ℕ) : ℕ∞)} =
        {y : Y | (⨅ z : X, G'.edist y (γ z)) ≤ ((k + 1 : ℕ) : ℕ∞)} \
          {y : Y | (⨅ z : X, G'.edist y (γ z)) ≤ (k : ℕ∞)} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      generalize (⨅ z : X, G'.edist y (γ z)) = e
      cases e with
      | top =>
        exact iff_of_false (ENat.top_ne_natCast _)
          fun h ↦ ENat.top_ne_natCast _ (top_le_iff.mp h.1).symm
      | coe m => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega
    rw [heq]
    exact (hγ.measurableSet_iInf_edist_le_of_isLocallyFinite hfinX hG' hγ_meas (k + 1)).diff
      (hγ.measurableSet_iInf_edist_le_of_isLocallyFinite hfinX hG' hγ_meas k)

/-- For locally finite `G` and locally finite Borel `G'`,
`{p : Y × X | p.2 ∈ G'.closestPreimageSet γ p.1}` is measurable in `Y × X`. -/
theorem IsBorelQuasiIsometry.measurableSet_closestPreimageSet_uncurry_of_isLocallyFinite
    {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hG' : G'.IsLocallyFiniteBorelGraph)
    (hγ : G.IsBorelQuasiIsometry G' γ) :
    MeasurableSet {p : Y × X | p.2 ∈ G'.closestPreimageSet γ p.1} := by
  have hγ_meas := hγ.measurable
  rcases (G.isQuasiIsometry_iff_exists_isNatQuasiIsometryWith G').mp hγ.isQuasiIsometry with
    ⟨l, c, r, hγ_qi⟩
  have heq : {p : Y × X | p.2 ∈ G'.closestPreimageSet γ p.1} = ⋃ k : Fin (r + 1),
      ({p : Y × X | (⨅ z : X, G'.edist p.1 (γ z)) = (k.val : ℕ∞)} ∩
        {p : Y × X | G'.edist p.1 (γ p.2) = (k.val : ℕ∞)}) := by
    ext ⟨y, x⟩
    simp only [Set.mem_ofPred_eq, mem_closestPreimageSet_iff, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun heq_min ↦ ?_, fun ⟨_, hk₁, hk₂⟩ ↦ hk₂.trans hk₁.symm⟩
    have hle : (⨅ z : X, G'.edist y (γ z)) ≤ (r : ℕ∞) := hγ_qi.iInf_edist_le y
    generalize (⨅ z : X, G'.edist y (γ z)) = e at hle heq_min
    cases e with
    | top => exact False.elim (ENat.top_ne_natCast r (top_le_iff.mp hle).symm)
    | coe k =>
      rw [ENat.natCast_le_natCast] at hle; exact ⟨⟨k, Nat.lt_succ_of_le hle⟩, rfl, heq_min⟩
  rw [heq]; refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
  · exact measurable_fst
      (hγ_qi.measurableSet_iInf_edist_eq_coe_of_isLocallyFinite hfinX hG' hγ_meas k.val)
  · exact (measurable_fst.prodMk (hγ_meas.comp measurable_snd)) (hG'.measurableSet_edist_eq k.val)

/-- **Measurability of `borelQuasiIsoInv` for locally finite Borel graphs**: `G'.borelQuasiIsoInv γ`
is measurable when `G` is locally finite, `G'` is locally finite Borel, and `X` is nonempty. -/
theorem IsBorelQuasiIsometry.measurable_borelQuasiIsoInv_of_isLocallyFinite [Nonempty X]
    {γ : X → Y} (hfinX : ∀ x : X, (G.neighborSet x).Finite) (hG' : G'.IsLocallyFiniteBorelGraph)
    (hγ : G.IsBorelQuasiIsometry G' γ) : Measurable (G'.borelQuasiIsoInv γ) := by
  let R : Set (Y × X) := {p : Y × X | p.2 ∈ G'.closestPreimageSet γ p.1}
  have hRm : MeasurableSet R :=
    hγ.measurableSet_closestPreimageSet_uncurry_of_isLocallyFinite hfinX hG'
  rcases (G.isQuasiIsometry_iff_exists_isNatQuasiIsometryWith G').mp hγ.isQuasiIsometry with
    ⟨l, c, r, hγ_qi⟩
  have hRcnt : ∀ y : Y, (verticalSection R y).Countable :=
    fun y ↦ (hγ_qi.finite_closestPreimageSet hfinX y).countable
  let S : Set ((Y × X) × X) :=
    {q : (Y × X) × X | q.1 ∈ R ∧ (q.1.1, q.2) ∈ R ∧ BorelLT q.2 q.1.2}
  have hSm : MeasurableSet S := (measurable_fst hRm).inter
    ((((measurable_fst.comp measurable_fst).prodMk measurable_snd) hRm).inter
      (Measurable.measurableSet_borelLT measurable_snd (measurable_snd.comp measurable_fst)))
  have hScnt : ∀ p : Y × X, (verticalSection S p).Countable :=
    fun p ↦ (hRcnt p.1).mono fun _ hz ↦ (mem_verticalSection.mp hz).2.1
  let M : Set (Y × X) := R \ (Prod.fst '' S)
  have hMm : MeasurableSet M := hRm.diff (hSm.fst_image_of_countable_verticalSection hScnt)
  have hMsec : ∀ y : Y, (verticalSection M y).encard ≤ (1 : ℕ) := fun y ↦ by
    rw [Nat.cast_one, Set.encard_le_one_iff_subsingleton]; rintro x₁ hx₁ x₂ hx₂
    rw [mem_verticalSection] at hx₁ hx₂
    have h1 : ¬ BorelLT x₂ x₁ := fun hlt ↦ hx₁.2 ⟨((y, x₁), x₂), ⟨hx₁.1, hx₂.1, hlt⟩, rfl⟩
    have h2 : ¬ BorelLT x₁ x₂ := fun hlt ↦ hx₂.2 ⟨((y, x₂), x₁), ⟨hx₂.1, hx₁.1, hlt⟩, rfl⟩
    exact borelLE_antisymm (not_borelLT.mp h1) (not_borelLT.mp h2)
  have heq : G'.borelQuasiIsoInv γ = borelSectionSelector M := by
    ext y
    have hmin_M : G'.borelQuasiIsoInv γ y ∈ verticalSection M y := by
      refine ⟨hγ_qi.borelQuasiIsoInv_mem_closestPreimageSet_of_finite hfinX y, ?_⟩
      rintro ⟨⟨⟨_, _⟩, x'⟩, ⟨-, hx'R, hlt⟩, hpair⟩; cases hpair
      exact (borelLT_iff_borelLE_and_not_borelLE.mp hlt).2
        (hγ_qi.borelLE_borelQuasiIsoInv_of_finite hfinX hx'R)
    rw [borelSectionSelector_def]
    exact (borelMin_eq_of_mem_of_forall_borelLE hmin_M fun x' hx' ↦ by
      have hsub := Set.encard_le_one_iff_subsingleton.mp (by simpa using hMsec y)
      rw [hsub hmin_M hx']; exact borelLE_refl _).symm
  rw [heq]; exact hMm.measurable_borelSectionSelector hMsec

/-- **Canonical Borel Coarse Inverse Theorem** (locally finite graphs): `G'.borelQuasiIsoInv γ`
is a Borel quasi-isometry `(Y, G') → (X, G)` whenever `G` and `G'` are locally finite Borel graphs
on standard Borel spaces with `[Nonempty X]`. -/
theorem IsBorelQuasiIsometry.isBorelQuasiIsometry_borelQuasiIsoInv_of_isLocallyFinite [Nonempty X]
    {γ : X → Y} (hG : G.IsLocallyFiniteBorelGraph) (hG' : G'.IsLocallyFiniteBorelGraph)
    (hγ : G.IsBorelQuasiIsometry G' γ) : G'.IsBorelQuasiIsometry G (G'.borelQuasiIsoInv γ) :=
  ⟨hγ.measurable_borelQuasiIsoInv_of_isLocallyFinite hG.finite_neighborSet hG',
    hγ.isQuasiIsometry.isQuasiIsometry_borelQuasiIsoInv_of_finite hG.finite_neighborSet⟩

/-- Bounded-degree form of `measurableSet_iInf_edist_le_of_isLocallyFinite`. -/
theorem IsNatQuasiIsometryWith.measurableSet_iInf_edist_le {d_X d_Y l c r : ℕ} {γ : X → Y}
    (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hG' : G'.IsBorelGraph)
    (hdY : ∀ y : Y, (G'.neighborSet y).encard ≤ d_Y) (hγ_meas : Measurable γ)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (k : ℕ) :
    MeasurableSet {y : Y | (⨅ z : X, G'.edist y (γ z)) ≤ (k : ℕ∞)} :=
  hγ.measurableSet_iInf_edist_le_of_isLocallyFinite
    (fun x ↦ Set.finite_of_encard_le_coe (hdX x))
    (hG'.isLocallyFiniteBorelGraph_of_hasBoundedDegree (hasBoundedDegree_iff.mpr hdY)) hγ_meas k

/-- Bounded-degree form of `measurableSet_iInf_edist_eq_coe_of_isLocallyFinite`. -/
theorem IsNatQuasiIsometryWith.measurableSet_iInf_edist_eq_coe {d_X d_Y l c r : ℕ} {γ : X → Y}
    (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hG' : G'.IsBorelGraph)
    (hdY : ∀ y : Y, (G'.neighborSet y).encard ≤ d_Y) (hγ_meas : Measurable γ)
    (hγ : G.IsNatQuasiIsometryWith G' l c r γ) (k : ℕ) :
    MeasurableSet {y : Y | (⨅ z : X, G'.edist y (γ z)) = (k : ℕ∞)} :=
  hγ.measurableSet_iInf_edist_eq_coe_of_isLocallyFinite
    (fun x ↦ Set.finite_of_encard_le_coe (hdX x))
    (hG'.isLocallyFiniteBorelGraph_of_hasBoundedDegree (hasBoundedDegree_iff.mpr hdY)) hγ_meas k

/-- Bounded-degree form of `measurableSet_closestPreimageSet_uncurry_of_isLocallyFinite`. -/
theorem IsBorelQuasiIsometry.measurableSet_closestPreimageSet_uncurry {d_X d_Y : ℕ} {γ : X → Y}
    (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hG' : G'.IsBorelGraph)
    (hdY : ∀ y : Y, (G'.neighborSet y).encard ≤ d_Y) (hγ : G.IsBorelQuasiIsometry G' γ) :
    MeasurableSet {p : Y × X | p.2 ∈ G'.closestPreimageSet γ p.1} :=
  hγ.measurableSet_closestPreimageSet_uncurry_of_isLocallyFinite
    (fun x ↦ Set.finite_of_encard_le_coe (hdX x))
    (hG'.isLocallyFiniteBorelGraph_of_hasBoundedDegree (hasBoundedDegree_iff.mpr hdY))

/-- Bounded-degree specialization of `measurable_borelQuasiIsoInv_of_isLocallyFinite`. -/
theorem IsBorelQuasiIsometry.measurable_borelQuasiIsoInv [Nonempty X] {d_X d_Y : ℕ} {γ : X → Y}
    (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hG' : G'.IsBorelGraph)
    (hdY : ∀ y : Y, (G'.neighborSet y).encard ≤ d_Y) (hγ : G.IsBorelQuasiIsometry G' γ) :
    Measurable (G'.borelQuasiIsoInv γ) :=
  hγ.measurable_borelQuasiIsoInv_of_isLocallyFinite
    (fun x ↦ Set.finite_of_encard_le_coe (hdX x))
    (hG'.isLocallyFiniteBorelGraph_of_hasBoundedDegree (hasBoundedDegree_iff.mpr hdY))

/-- **Canonical Borel Coarse Inverse Theorem** (bounded-degree specialization):
`G'.borelQuasiIsoInv γ` is a Borel quasi-isometry `(Y, G') → (X, G)`. -/
theorem IsBorelQuasiIsometry.isBorelQuasiIsometry_borelQuasiIsoInv [Nonempty X] {d_X d_Y : ℕ}
    {γ : X → Y} (hdX : ∀ x : X, (G.neighborSet x).encard ≤ d_X) (hG' : G'.IsBorelGraph)
    (hdY : ∀ y : Y, (G'.neighborSet y).encard ≤ d_Y) (hγ : G.IsBorelQuasiIsometry G' γ) :
    G'.IsBorelQuasiIsometry G (G'.borelQuasiIsoInv γ) :=
  ⟨hγ.measurable_borelQuasiIsoInv hdX hG' hdY,
    hγ.isQuasiIsometry.isQuasiIsometry_borelQuasiIsoInv hdX⟩
end BorelCoarseInverse
end SimpleGraph

namespace Descriptive
open SimpleGraph
/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsBoundedPartialBij` on `ℤ`. -/
theorem isBoundedPartialBij_swap_intSingleEdgeGraph :
    intSingleEdgeGraph.IsBoundedPartialBij (Equiv.swap (0 : ℤ) 1).toPEquiv := by
  have hadj : intSingleEdgeGraph.Adj 0 1 := intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨1, fun x y hy ↦ ?_⟩
  obtain rfl : y = Equiv.swap (0 : ℤ) 1 x := (Option.some.inj (Option.mem_def.mp hy)).symm
  by_cases hx0 : x = 0
  · subst hx0; exact (intSingleEdgeGraph.edist_le (Walk.cons hadj.symm .nil)).trans_eq (by simp)
  · by_cases hx1 : x = 1
    · subst hx1; exact (intSingleEdgeGraph.edist_le (Walk.cons hadj .nil)).trans_eq (by simp)
    · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1, edist_self]; exact zero_le

/-- Negative `[Nontrivial]` witness for `SimpleGraph.IsBoundedPartialBij` on `ℤ`. -/
theorem not_isBoundedPartialBij_swap_zero_two_intSingleEdgeGraph :
    ¬ intSingleEdgeGraph.IsBoundedPartialBij (Equiv.swap (0 : ℤ) 2).toPEquiv := by
  rintro ⟨k, hk⟩; have hle := hk 0 2 (by simp)
  have hnr : ¬ intSingleEdgeGraph.Reachable 2 0 := by
    rw [reachable_intSingleEdgeGraph_iff, intSingleEdgeGraph_adj]
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
  rw [SimpleGraph.edist_eq_top_of_not_reachable hnr] at hle
  exact ENat.top_ne_natCast k (top_le_iff.mp hle).symm

/-- Non-injective Borel map on `ℤ` collapsing `{0, 1}` to `0` and fixing all other integers. -/
def intCollapseZeroOne (x : ℤ) : ℤ := if x = 1 then 0 else x

@[simp, grind =] theorem intCollapseZeroOne_apply (x : ℤ) :
    intCollapseZeroOne x = if x = 1 then 0 else x := rfl

/-- `Descriptive.intCollapseZeroOne` does not fix `1`. -/
theorem intCollapseZeroOne_one_ne : intCollapseZeroOne 1 ≠ 1 := by decide

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsNatQuasiIsometryWith` on `ℤ`. -/
theorem isNatQuasiIsometryWith_intCollapseZeroOne :
    intSingleEdgeGraph.IsNatQuasiIsometryWith intSingleEdgeGraph 1 1 1 intCollapseZeroOne := by
  have hadj01 : intSingleEdgeGraph.Adj 0 1 := intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨le_rfl, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun y ↦ ?_⟩
  · by_cases heq : intCollapseZeroOne x₁ = intCollapseZeroOne x₂
    · have h01 : x₁ = x₂ ∨ intSingleEdgeGraph.Adj x₁ x₂ := by
        dsimp [intCollapseZeroOne] at heq; split_ifs at heq <;> subst_vars <;>
          simp [intSingleEdgeGraph_adj]
      rcases h01 with rfl | hadj
      · simp
      · exact (intSingleEdgeGraph.edist_le (Walk.cons hadj .nil)).trans (by simp)
    · have hnr : ¬ intSingleEdgeGraph.Reachable (intCollapseZeroOne x₁)
          (intCollapseZeroOne x₂) := by
        rw [reachable_intSingleEdgeGraph_iff, intSingleEdgeGraph_adj]
        rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact heq h
        · dsimp [intCollapseZeroOne] at h2; split_ifs at h2 <;> omega
        · dsimp [intCollapseZeroOne] at h1; split_ifs at h1 <;> omega
      rw [SimpleGraph.edist_eq_top_of_not_reachable hnr]; simp
  · by_cases hr : intSingleEdgeGraph.Reachable x₁ x₂
    · have heq : intCollapseZeroOne x₁ = intCollapseZeroOne x₂ := by
        rw [reachable_intSingleEdgeGraph_iff, intSingleEdgeGraph_adj] at hr
        rcases hr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [heq, edist_self]; simp
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]; simp
  · by_cases hy : y = 1
    · subst hy
      exact ⟨0, (intSingleEdgeGraph.edist_le (Walk.cons hadj01.symm .nil)).trans_eq (by simp)⟩
    · refine ⟨y, ?_⟩; simp [intCollapseZeroOne, hy]

/-- `Descriptive.intCollapseZeroOne` is a quasi-isometry of `intSingleEdgeGraph`. -/
theorem isQuasiIsometry_intCollapseZeroOne :
    intSingleEdgeGraph.IsQuasiIsometry intSingleEdgeGraph intCollapseZeroOne :=
  isNatQuasiIsometryWith_intCollapseZeroOne.isQuasiIsometry

/-- Positive `[Nontrivial]` witness for `IsBorelQuasiIsometry` and `borelQuasiIsoInv` on `ℤ`. -/
theorem isBorelQuasiIsometry_intCollapseZeroOne :
    intSingleEdgeGraph.IsBorelQuasiIsometry intSingleEdgeGraph intCollapseZeroOne ∧
      intSingleEdgeGraph.IsBorelQuasiIsometry intSingleEdgeGraph
        (intSingleEdgeGraph.borelQuasiIsoInv intCollapseZeroOne) := by
  have hqi : intSingleEdgeGraph.IsBorelQuasiIsometry intSingleEdgeGraph intCollapseZeroOne :=
    ⟨measurable_of_countable _, isQuasiIsometry_intCollapseZeroOne⟩
  have hlf : intSingleEdgeGraph.IsLocallyFiniteBorelGraph :=
    isBorelGraph_intSingleEdgeGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree
      hasBoundedDegree_intSingleEdgeGraph
  exact ⟨hqi, hqi.isBorelQuasiIsometry_borelQuasiIsoInv_of_isLocallyFinite hlf hlf⟩

/-- Negative `[Nontrivial]` witness for `SimpleGraph.IsBorelQuasiIsometry` on `ℤ`. -/
theorem not_isBorelQuasiIsometry_const_bot_int :
    ¬ (⊥ : SimpleGraph ℤ).IsBorelQuasiIsometry (⊥ : SimpleGraph ℤ) (fun _ ↦ 0) := fun h ↦ by
  rcases ((⊥ : SimpleGraph ℤ).isQuasiIsometry_iff_exists_isNatQuasiIsometryWith ⊥).mp
    h.isQuasiIsometry with ⟨_, _, r, -, -, -, hsurj⟩
  obtain ⟨_, hx⟩ := hsurj 1; rw [SimpleGraph.edist_eq_top_of_not_reachable (by simp)] at hx
  exact ENat.top_ne_natCast r (top_le_iff.mp hx).symm

/-- Two-edge path graph on `ℤ` with edges `{0, 1}` and `{1, 2}`. -/
def intPathTwoGraph : SimpleGraph ℤ where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro x (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> omega⟩

theorem intPathTwoGraph_def (x y : ℤ) : intPathTwoGraph.Adj x y =
    ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) := rfl

@[simp, grind =] theorem intPathTwoGraph_adj_iff {x y : ℤ} : intPathTwoGraph.Adj x y ↔
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := Iff.rfl

/-- Three-vertex triangle graph on `ℤ` with clique `{0, 1, 2}` and isolated vertices elsewhere. -/
def intTriangleThreeGraph : SimpleGraph ℤ where
  Adj x y := x ≠ y ∧ (x = 0 ∨ x = 1 ∨ x = 2) ∧ (y = 0 ∨ y = 1 ∨ y = 2)
  symm := ⟨fun _ _ ⟨hne, hx, hy⟩ ↦ ⟨hne.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem intTriangleThreeGraph_def (x y : ℤ) : intTriangleThreeGraph.Adj x y =
    (x ≠ y ∧ (x = 0 ∨ x = 1 ∨ x = 2) ∧ (y = 0 ∨ y = 1 ∨ y = 2)) := rfl

@[simp, grind =] theorem intTriangleThreeGraph_adj_iff {x y : ℤ} :
    intTriangleThreeGraph.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ x = 1 ∨ x = 2) ∧ (y = 0 ∨ y = 1 ∨ y = 2) :=
  Iff.rfl

/-- `Descriptive.intPathTwoGraph` and `Descriptive.intTriangleThreeGraph` are distinct graphs. -/
theorem intPathTwoGraph_ne_intTriangleThreeGraph : intPathTwoGraph ≠ intTriangleThreeGraph := by
  intro h; have hadj : intTriangleThreeGraph.Adj 0 2 := by simp
  rw [← h] at hadj; rcases hadj with ⟨_, h0⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega

/-- Positive proper-subgraph witness for `SimpleGraph.IsCoarselyEmbeddedSubgraph` on `ℤ`. -/
theorem isCoarselyEmbeddedSubgraph_intSingleEdgeGraph_intTriangleThreeGraph :
    intTriangleThreeGraph.IsCoarselyEmbeddedSubgraph intSingleEdgeGraph := by
  have hle : intSingleEdgeGraph ≤ intTriangleThreeGraph := fun x y h ↦ by
    rcases intSingleEdgeGraph_adj.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine (SimpleGraph.isCoarselyEmbeddedSubgraph_iff_of_le hle).mpr fun _ ↦ ⟨1, ?_⟩
  rintro ⟨x, y⟩ ⟨_, hr⟩; rw [SimpleGraph.mem_equivRelSet, reachable_intSingleEdgeGraph_iff] at hr
  rcases hr with rfl | hadj
  · simp
  · exact (intSingleEdgeGraph.edist_le (Walk.cons hadj .nil)).trans_eq (by simp)

/-- Negative `[Nontrivial]` witness for `SimpleGraph.IsCoarselyEmbeddedSubgraph` on `ℤ`. -/
theorem not_isCoarselyEmbeddedSubgraph_bot_intSingleEdgeGraph :
    ¬ (⊥ : SimpleGraph ℤ).IsCoarselyEmbeddedSubgraph intSingleEdgeGraph :=
  fun h ↦ h.1 (intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩))

/-- Positive non-equal witness for `SimpleGraph.AreLipschitzEquivalentWith` on `ℤ`. -/
theorem areLipschitzEquivalentWith_intPathTwoGraph_intTriangleThreeGraph :
    intPathTwoGraph.AreLipschitzEquivalentWith 2 intTriangleThreeGraph := by
  refine ⟨by omega, ?_, ?_⟩
  · have hstep {a b : ℤ} (h : intPathTwoGraph.Adj a b) : intPathTwoGraph.edist a b ≤ 2 :=
      (intPathTwoGraph.edist_le (Walk.cons h .nil)).trans (Nat.cast_le.mpr (by simp))
    have htwo {a c : ℤ} (h1 : intPathTwoGraph.Adj a 1) (h2 : intPathTwoGraph.Adj 1 c) :
        intPathTwoGraph.edist a c ≤ 2 :=
      (intPathTwoGraph.edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)
    rintro ⟨x, y⟩ ⟨hne, hx, hy⟩; rw [SimpleGraph.mem_distRelSet]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [absurd rfl hne, hstep (by simp), htwo (by simp) (by simp), hstep (by simp),
      absurd rfl hne, hstep (by simp), htwo (by simp) (by simp), hstep (by simp), absurd rfl hne]
  · rintro ⟨x, y⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact (intTriangleThreeGraph.edist_le (Walk.cons (by simp) .nil)).trans (by simp)

/-- Positive non-equal witness for `SimpleGraph.AreLipschitzEquivalent` on `ℤ`. -/
theorem areLipschitzEquivalent_intPathTwoGraph_intTriangleThreeGraph :
    intPathTwoGraph.AreLipschitzEquivalent intTriangleThreeGraph :=
  ⟨2, areLipschitzEquivalentWith_intPathTwoGraph_intTriangleThreeGraph⟩

/-- Negative `[Nontrivial]` witness for `SimpleGraph.AreLipschitzEquivalent` on `ℤ`. -/
theorem not_areLipschitzEquivalent_bot_intSingleEdgeGraph :
    ¬ (⊥ : SimpleGraph ℤ).AreLipschitzEquivalent intSingleEdgeGraph := fun ⟨l, hl⟩ ↦ by
  have hsub := (SimpleGraph.areLipschitzEquivalentWith_iff.mp hl).2.1
  have hle := mem_distRelSet.mp
    (hsub (mem_adjSet.mpr (intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩))))
  rw [SimpleGraph.edist_eq_top_of_not_reachable (by simp)] at hle
  exact ENat.top_ne_natCast l (top_le_iff.mp hle).symm
end Descriptive
