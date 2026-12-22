/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import PaperLib.Combinatorics.SurfaceEmbedding.Iso
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Gain Graphs, Switching Isomorphisms, `G`-Cospectrality, and WQH Block Invariance

Foundations for `G`-gain graphs over simple graphs, vertex-potential switching, switching
isomorphisms, group-algebra adjacency matrices, conjugacy-class spectral moments
(`G`-cospectrality), and the Wang–Qiu–Hu (WQH) reflection block invariance lemma:

1. **Gain graphs and potential switching (`SimpleGraph.GainGraph`)**:
   - `SimpleGraph.GainGraph`: simple graph `graph : SimpleGraph V` together with a dart labelling
     `gain : graph.Dart → G` satisfying `gain d.symm = (gain d)⁻¹`, bridging to
     `TauCeti.SerreGraph.IsGainAssignment` (`GainGraph.isGainAssignment`) and reusing
     `SimpleGraph.Iso.mapDart` from `PaperLib.Combinatorics.SurfaceEmbedding.Iso`.
   - `GainGraph.switch` and `GainGraph.AreSwitchingIso`: vertex-potential switching via
     `TauCeti.SerreGraph.switchGain`, equivalence-relation laws (`refl`, `symm`, `trans`), and
     equivalence with `TauCeti.SerreGraph.IsSwitchingEquiv`.
2. **Walk gains and `R[G]`-valued adjacency matrices (`GainGraph.walkGain`,
   `GainGraph.adjMatrix`)**:
   - Multiplicative walk-gain calculus (`walkGain_nil`, `walkGain_cons`, `walkGain_append`,
     `walkGain_reverse`, `walkGain_switch`).
   - Hermitian adjacency matrix `Γ.adjMatrix R : Matrix V V (MonoidAlgebra R G)` under
     `open scoped GroupStarAlgebra` (`isHermitian_adjMatrix`), switching conjugation
     (`adjMatrix_switch`), matrix characterization of switching isomorphism
     (`areSwitchingIso_iff_exists_perm_diag`), and walk-gain expansion of matrix powers
     (`adjMatrix_pow_apply`).
3. **`G`-cospectrality and conjugacy-class trace invariance (`Matrix.AreGCospectral`,
   `GainGraph.AreGCospectral`)**:
   - Conjugation invariance of `classTraceLinearMap R G (Matrix.trace ·)`
     (`Matrix.classTraceLinearMap_trace_mul_comm`) and `Matrix.areGCospectral_of_conj` /
     `GainGraph.areGCospectral_of_conj` ([CDS2022, Lemma 2.6]), implying that
     switching-isomorphic gain graphs are `G`-cospectral (`AreSwitchingIso.areGCospectral`).
4. **WQH reflection block matrices (`Matrix.wqhBlock`)**:
   - Symmetric involutive reflection block `wqhBlock ι α` on `ι ⊕ ι` over any ring `α` with
     `Module ℚ α` (`wqhBlock_transpose`, `isHermitian_wqhBlock`, `wqhBlock_mul_self`,
     `map_wqhBlock`), rectangular boundary formulas, and `wqhBlock_mul_conj_eq`.
5. **Non-vacuity and separation witnesses**:
   - Non-trivial switching-isomorphic and non-`G`-cospectral gain-graph witnesses over
     `Equiv.Perm (Fin 3)`, and a non-trivial WQH block invariance witness over `ℂ`.

## Main declarations

* `SimpleGraph.GainGraph`, `SimpleGraph.GainGraph.isGainAssignment`,
  `SimpleGraph.GainGraph.ofIsGainAssignment`, `SimpleGraph.GainGraph.trivial`,
  `SimpleGraph.GainGraph.switch`, `SimpleGraph.GainGraph.AreSwitchingIso`,
  `SimpleGraph.GainGraph.areSwitchingIso_iff_isSwitchingEquiv`.
* `SimpleGraph.GainGraph.walkGain`, `SimpleGraph.GainGraph.adjMatrix`,
  `SimpleGraph.GainGraph.isHermitian_adjMatrix`, `SimpleGraph.GainGraph.adjMatrix_trivial`,
  `SimpleGraph.GainGraph.adjMatrix_switch`,
  `SimpleGraph.GainGraph.areSwitchingIso_iff_exists_perm_diag`,
  `SimpleGraph.GainGraph.adjMatrix_pow_apply`,
  `SimpleGraph.GainGraph.classTraceLinearMap_trace_adjMatrix_pow`.
* `Matrix.AreGCospectral`, `Matrix.classTraceLinearMap_trace_mul_comm`,
  `Matrix.areGCospectral_of_conj`, `SimpleGraph.GainGraph.AreGCospectral`,
  `SimpleGraph.GainGraph.areGCospectral_of_conj`,
  `SimpleGraph.GainGraph.AreSwitchingIso.areGCospectral`,
  `SimpleGraph.GainGraph.areGCospectral_iff_walkGain`,
  `SimpleGraph.GainGraph.areGCospectral_iff_areGCospectral_ring`.
* `Matrix.wqhBlock`, `Matrix.isHermitian_wqhBlock`, `Matrix.wqhBlock_mul_self`,
  `Matrix.map_wqhBlock`, `Matrix.wqhBlock_mul_conj_eq`.
* `SimpleGraph.GainGraph.switchingIso_witness_fin_three`,
  `SimpleGraph.GainGraph.not_areGCospectral_fin_three`,
  `Matrix.wqhBlock_mul_conj_eq_witness`.

## References

* Aida Abiad, Francesco Belardo, Antonina P. Khramova, *A switching method for constructing
  cospectral gain graphs*, arXiv:2304.03555 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix GroupStarAlgebra

universe u v w

/-! ### 1. Gain Graphs, Vertex-Potential Switching, and Switching Isomorphisms -/

namespace SimpleGraph

/-- A `G`-gain graph on a vertex type `V`: an underlying simple graph `graph : SimpleGraph V`
equipped with a dart labelling `gain : graph.Dart → G` satisfying `gain d.symm = (gain d)⁻¹`. -/
structure GainGraph (V : Type u) (G : Type w) [Group G] where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Group gain assigned to each oriented edge (dart) of `graph`. -/
  gain : graph.Dart → G
  /-- Reversing a dart inverts its gain. -/
  gain_symm : ∀ d : graph.Dart, gain d.symm = (gain d)⁻¹

namespace GainGraph

section Switching

variable {V : Type u} {V₁ : Type u} {V₂ : Type v} {V₃ : Type*} {G : Type w} [Group G]

/-- Reversing a dart inverts its gain. -/
@[simp, grind =]
theorem gain_symm_apply (Γ : GainGraph V G) (d : Γ.graph.Dart) :
    Γ.gain d.symm = (Γ.gain d)⁻¹ :=
  Γ.gain_symm d

/-- The product of the gain of a dart and its reverse is `1`. -/
theorem mul_gain_symm (Γ : GainGraph V G) (d : Γ.graph.Dart) :
    Γ.gain d * Γ.gain d.symm = 1 := by
  rw [gain_symm_apply, mul_inv_cancel]

/-- The product of the gain of the reverse of a dart and the dart itself is `1`. -/
theorem gain_symm_mul (Γ : GainGraph V G) (d : Γ.graph.Dart) :
    Γ.gain d.symm * Γ.gain d = 1 := by
  rw [gain_symm_apply, inv_mul_cancel]

/-- Extensionality for `SimpleGraph.GainGraph` with possibly distinct syntactic graphs. -/
@[ext (iff := false)]
theorem ext {Γ₁ Γ₂ : GainGraph V G} (hgraph : Γ₁.graph = Γ₂.graph)
    (hgain : ∀ d : Γ₁.graph.Dart, Γ₁.gain d = Γ₂.gain ⟨d.toProd, hgraph ▸ d.adj⟩) : Γ₁ = Γ₂ := by
  cases Γ₁; cases Γ₂; dsimp at hgraph; subst hgraph; congr; funext d; exact hgain d

/-- Extensionality for `SimpleGraph.GainGraph` against a common ambient simple graph `H`. -/
theorem ext_of_graph_eq {Γ₁ Γ₂ : GainGraph V G} {H : SimpleGraph V}
    (h₁ : Γ₁.graph = H) (h₂ : Γ₂.graph = H)
    (hgain : ∀ d : H.Dart, Γ₁.gain ⟨d.toProd, h₁ ▸ d.adj⟩ = Γ₂.gain ⟨d.toProd, h₂ ▸ d.adj⟩) :
    Γ₁ = Γ₂ := by
  refine ext (h₁.trans h₂.symm) fun d ↦ ?_
  simpa using hgain ⟨d.toProd, h₁ ▸ d.adj⟩

private lemma gain_eq_of_eq {Γ₁ Γ₂ : GainGraph V G} (h : Γ₁ = Γ₂) (d : Γ₁.graph.Dart) :
    Γ₁.gain d = Γ₂.gain ⟨d.toProd, h ▸ d.adj⟩ := by
  subst h; rfl

/-- Bridge to `TauCeti.SerreGraph.IsGainAssignment` on `Γ.graph.toSerreGraph`. -/
theorem isGainAssignment (Γ : GainGraph V G) :
    Γ.graph.toSerreGraph.IsGainAssignment Γ.gain :=
  (Γ.graph.toSerreGraph.isGainAssignment_iff Γ.gain).mpr Γ.gain_symm

/-- Construct a `GainGraph V G` from a `TauCeti.SerreGraph.IsGainAssignment` on `H.toSerreGraph`. -/
def ofIsGainAssignment (H : SimpleGraph V) (ψ : H.Dart → G)
    (hψ : H.toSerreGraph.IsGainAssignment ψ) : GainGraph V G where
  graph := H
  gain := ψ
  gain_symm := hψ.apply_rev

/-- Underlying graph of `ofIsGainAssignment H ψ hψ` is `H`. -/
@[simp, grind =]
theorem ofIsGainAssignment_graph (H : SimpleGraph V) (ψ : H.Dart → G)
    (hψ : H.toSerreGraph.IsGainAssignment ψ) : (ofIsGainAssignment H ψ hψ).graph = H := rfl

/-- Decidability of adjacency for `ofIsGainAssignment H ψ hψ`. -/
instance instDecidableRelOfIsGainAssignmentAdj (H : SimpleGraph V) (ψ : H.Dart → G)
    (hψ : H.toSerreGraph.IsGainAssignment ψ) [DecidableRel H.Adj] :
    DecidableRel (ofIsGainAssignment H ψ hψ).graph.Adj :=
  inferInstanceAs (DecidableRel H.Adj)

/-- Gain function of `ofIsGainAssignment H ψ hψ` is `ψ`. -/
@[simp, grind =]
theorem ofIsGainAssignment_gain (H : SimpleGraph V) (ψ : H.Dart → G)
    (hψ : H.toSerreGraph.IsGainAssignment ψ) (d : H.Dart) :
    (ofIsGainAssignment H ψ hψ).gain d = ψ d := rfl

/-- The trivial `G`-gain graph on a simple graph `H`, assigning `1 : G` to every dart. -/
def trivial (H : SimpleGraph V) : GainGraph V G where
  graph := H
  gain _ := 1
  gain_symm _ := inv_one.symm

/-- Underlying graph of `GainGraph.trivial H` is `H`. -/
@[simp, grind =]
theorem trivial_graph (H : SimpleGraph V) : (trivial H (G := G)).graph = H := rfl

/-- Decidability of adjacency for `GainGraph.trivial H`. -/
instance instDecidableRelTrivialAdj (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (trivial H (G := G)).graph.Adj :=
  inferInstanceAs (DecidableRel H.Adj)

/-- Every dart of `GainGraph.trivial H` has gain `1`. -/
@[simp, grind =]
theorem trivial_gain (H : SimpleGraph V) (d : H.Dart) :
    (trivial H (G := G)).gain d = 1 := rfl

/-- Vertex-potential switching of a `G`-gain graph `Γ` by `f : V → G`, preserving `Γ.graph` and
replacing `Γ.gain d` with `(f d.fst)⁻¹ * Γ.gain d * f d.snd` via
`TauCeti.SerreGraph.switchGain`. -/
def switch (Γ : GainGraph V G) (f : V → G) : GainGraph V G where
  graph := Γ.graph
  gain := Γ.graph.toSerreGraph.switchGain Γ.gain f
  gain_symm := (Γ.isGainAssignment.switchGain f).apply_rev

/-- Definitional unfolding of `SimpleGraph.GainGraph.switch`. -/
theorem switch_def (Γ : GainGraph V G) (f : V → G) :
    Γ.switch f =
      ⟨Γ.graph, Γ.graph.toSerreGraph.switchGain Γ.gain f,
        (Γ.isGainAssignment.switchGain f).apply_rev⟩ := rfl

/-- Switching preserves the underlying simple graph. -/
@[simp, grind =]
theorem switch_graph (Γ : GainGraph V G) (f : V → G) : (Γ.switch f).graph = Γ.graph := rfl

/-- Decidability of adjacency for `Γ.switch f`. -/
instance instDecidableRelSwitchAdj (Γ : GainGraph V G) (f : V → G) [DecidableRel Γ.graph.Adj] :
    DecidableRel (Γ.switch f).graph.Adj :=
  inferInstanceAs (DecidableRel Γ.graph.Adj)

/-- Evaluation of the switched gain `(Γ.switch f).gain d`. -/
@[simp, grind =]
theorem switch_gain (Γ : GainGraph V G) (f : V → G) (d : Γ.graph.Dart) :
    (Γ.switch f).gain d = (f d.fst)⁻¹ * Γ.gain d * f d.snd :=
  Γ.graph.toSerreGraph.switchGain_apply Γ.gain f d

/-- Switching by the trivial potential `1` leaves `Γ` unchanged. -/
@[simp, grind =]
theorem switch_one (Γ : GainGraph V G) : Γ.switch 1 = Γ := by
  refine ext rfl fun d ↦ ?_
  rcases d with ⟨⟨u, v⟩, huv⟩
  have h := Γ.switch_gain 1 ⟨(u, v), huv⟩
  simp at h ⊢

/-- Switching by the constant potential `fun _ ↦ 1` leaves `Γ` unchanged. -/
@[simp, grind =]
theorem switch_const_one (Γ : GainGraph V G) : Γ.switch (fun _ ↦ (1 : G)) = Γ :=
  Γ.switch_one

/-- Iterated switching satisfies `(Γ.switch f₁).switch f₂ = Γ.switch (f₁ * f₂)`. -/
@[simp, grind =]
theorem switch_switch (Γ : GainGraph V G) (f₁ f₂ : V → G) :
    (Γ.switch f₁).switch f₂ = Γ.switch (f₁ * f₂) := by
  refine ext rfl fun d ↦ ?_
  calc
    ((Γ.switch f₁).switch f₂).gain d
        = (f₂ d.fst)⁻¹ * (Γ.switch f₁).gain d * f₂ d.snd := (Γ.switch f₁).switch_gain f₂ d
    _ = (f₂ d.fst)⁻¹ * ((f₁ d.fst)⁻¹ * Γ.gain d * f₁ d.snd) * f₂ d.snd := by
          rw [Γ.switch_gain f₁ d]
    _ = ((f₁ * f₂) d.fst)⁻¹ * Γ.gain d * (f₁ * f₂) d.snd := by
          simp [mul_inv_rev, mul_assoc]
    _ = (Γ.switch (f₁ * f₂)).gain d := (Γ.switch_gain (f₁ * f₂) d).symm

/-- Two `G`-gain graphs `Γ₁` and `Γ₂` on possibly different vertex types are
**switching isomorphic** if there exist `e : Γ₁.graph ≃g Γ₂.graph` and `f : V₁ → G` such that
`Γ₂.gain (e.mapDart d) = (f d.fst)⁻¹ * Γ₁.gain d * f d.snd` for every dart `d`. -/
def AreSwitchingIso (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) : Prop :=
  ∃ (e : Γ₁.graph ≃g Γ₂.graph) (f : V₁ → G),
    ∀ d : Γ₁.graph.Dart, Γ₂.gain (e.mapDart d) = (f d.fst)⁻¹ * Γ₁.gain d * f d.snd

/-- Definitional characterization of `SimpleGraph.GainGraph.AreSwitchingIso`. -/
theorem areSwitchingIso_def (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) :
    Γ₁.AreSwitchingIso Γ₂ ↔
      ∃ (e : Γ₁.graph ≃g Γ₂.graph) (f : V₁ → G),
        ∀ d : Γ₁.graph.Dart, Γ₂.gain (e.mapDart d) = (f d.fst)⁻¹ * Γ₁.gain d * f d.snd :=
  Iff.rfl

/-- Equivalence between `SimpleGraph.GainGraph.AreSwitchingIso` and
`TauCeti.SerreGraph.IsSwitchingEquiv` composed with `SimpleGraph.Iso.mapDart`. -/
theorem areSwitchingIso_iff_isSwitchingEquiv (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) :
    Γ₁.AreSwitchingIso Γ₂ ↔
      ∃ e : Γ₁.graph ≃g Γ₂.graph,
        Γ₁.graph.toSerreGraph.IsSwitchingEquiv Γ₁.gain (Γ₂.gain ∘ e.mapDart) := by
  constructor
  · rintro ⟨e, f, hf⟩
    refine ⟨e, (Γ₁.graph.toSerreGraph.isSwitchingEquiv_iff _ _).mpr ⟨f, funext fun d ↦ ?_⟩⟩
    exact (hf d).trans (Γ₁.graph.toSerreGraph.switchGain_apply Γ₁.gain f d).symm
  · rintro ⟨e, hsw⟩
    obtain ⟨f, hf⟩ := (Γ₁.graph.toSerreGraph.isSwitchingEquiv_iff _ _).mp hsw
    exact ⟨e, f, fun d ↦ (congrFun hf d).trans (Γ₁.graph.toSerreGraph.switchGain_apply _ f d)⟩

/-- Reflexivity of switching isomorphism. -/
theorem AreSwitchingIso.refl (Γ : GainGraph V G) : Γ.AreSwitchingIso Γ :=
  ⟨Iso.refl, 1, fun d ↦ by simp⟩

/-- Switching isomorphism is symmetric. -/
@[symm]
theorem AreSwitchingIso.symm {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    (h : Γ₁.AreSwitchingIso Γ₂) : Γ₂.AreSwitchingIso Γ₁ := by
  obtain ⟨e, f, hf⟩ := h
  refine ⟨e.symm, fun v ↦ (f (e.symm v))⁻¹, fun d ↦ ?_⟩
  have hd := hf (e.symm.mapDart d)
  have hmap : e.mapDart (e.symm.mapDart d) = d := by
    rw [← e.mapDart_symm]; exact e.mapDart.apply_symm_apply d
  rw [hmap, e.symm.mapDart_fst, e.symm.mapDart_snd] at hd
  rw [hd]; group

/-- Switching isomorphism is transitive. -/
@[trans]
theorem AreSwitchingIso.trans {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G} {Γ₃ : GainGraph V₃ G}
    (h₁₂ : Γ₁.AreSwitchingIso Γ₂) (h₂₃ : Γ₂.AreSwitchingIso Γ₃) : Γ₁.AreSwitchingIso Γ₃ := by
  obtain ⟨e₁₂, f₁, hf₁⟩ := h₁₂
  obtain ⟨e₂₃, f₂, hf₂⟩ := h₂₃
  refine ⟨e₁₂.trans e₂₃, fun v ↦ f₁ v * f₂ (e₁₂ v), fun d ↦ ?_⟩
  rw [Iso.mapDart_trans, Equiv.trans_apply, hf₂ (e₁₂.mapDart d), hf₁ d, e₁₂.mapDart_fst,
    e₁₂.mapDart_snd]
  group

/-- Every gain graph is switching isomorphic to any potential switch of itself. -/
theorem areSwitchingIso_switch (Γ : GainGraph V G) (f : V → G) :
    Γ.AreSwitchingIso (Γ.switch f) :=
  ⟨Iso.refl, f, fun d ↦ (Γ.switch_gain f d).symm⟩

/-- Switching on the left does not change switching-isomorphism class. -/
@[simp]
theorem areSwitchingIso_switch_left_iff (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    (f : V₁ → G) : (Γ₁.switch f).AreSwitchingIso Γ₂ ↔ Γ₁.AreSwitchingIso Γ₂ :=
  ⟨fun h ↦ (Γ₁.areSwitchingIso_switch f).trans h,
    fun h ↦ (Γ₁.areSwitchingIso_switch f).symm.trans h⟩

/-- Switching on the right does not change switching-isomorphism class. -/
@[simp]
theorem areSwitchingIso_switch_right_iff (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    (f : V₂ → G) : Γ₁.AreSwitchingIso (Γ₂.switch f) ↔ Γ₁.AreSwitchingIso Γ₂ :=
  ⟨fun h ↦ h.trans (Γ₂.areSwitchingIso_switch f).symm,
    fun h ↦ h.trans (Γ₂.areSwitchingIso_switch f)⟩

/-- Switching-isomorphic finite gain graphs have equal vertex cardinalities. -/
theorem AreSwitchingIso.card_eq [Fintype V₁] [Fintype V₂] {Γ₁ : GainGraph V₁ G}
    {Γ₂ : GainGraph V₂ G} (h : Γ₁.AreSwitchingIso Γ₂) : Fintype.card V₁ = Fintype.card V₂ := by
  obtain ⟨e, -, -⟩ := h; exact e.card_eq

end Switching

/-! ### 2. Walk Gains and Group-Algebra Adjacency Matrices -/

section WalkGainAndMatrix

variable {V : Type u} {V₁ : Type u} {V₂ : Type v} {G : Type w} [Group G]

/-- Ordered product of gains along the darts of a walk `p : Γ.graph.Walk u v`. -/
def walkGain (Γ : GainGraph V G) {u v : V} (p : Γ.graph.Walk u v) : G :=
  (p.darts.map Γ.gain).prod

/-- Definitional unfolding of `SimpleGraph.GainGraph.walkGain`. -/
theorem walkGain_def (Γ : GainGraph V G) {u v : V} (p : Γ.graph.Walk u v) :
    Γ.walkGain p = (p.darts.map Γ.gain).prod := rfl

/-- The empty walk has gain `1`. -/
@[simp, grind =]
theorem walkGain_nil (Γ : GainGraph V G) (u : V) :
    Γ.walkGain (Walk.nil : Γ.graph.Walk u u) = 1 := rfl

/-- Prepending a dart `h : Γ.graph.Adj u v` to a walk `p` multiplies its gain on the left. -/
@[simp, grind =]
theorem walkGain_cons (Γ : GainGraph V G) {u v w : V} (h : Γ.graph.Adj u v)
    (p : Γ.graph.Walk v w) :
    Γ.walkGain (Walk.cons h p) = Γ.gain ⟨(u, v), h⟩ * Γ.walkGain p := by
  simp [walkGain_def]

/-- Single-edge walk gain equals the gain of its dart. -/
theorem walkGain_toWalk (Γ : GainGraph V G) {u v : V} (h : Γ.graph.Adj u v) :
    Γ.walkGain h.toWalk = Γ.gain ⟨(u, v), h⟩ := by
  simp [Adj.toWalk]

/-- Walk gain is multiplicative under walk concatenation. -/
@[simp, grind =]
theorem walkGain_append (Γ : GainGraph V G) {u v w : V} (p : Γ.graph.Walk u v)
    (q : Γ.graph.Walk v w) :
    Γ.walkGain (p.append q) = Γ.walkGain p * Γ.walkGain q := by
  simp [walkGain_def]

/-- Reversing a walk inverts its walk gain. -/
@[simp, grind =]
theorem walkGain_reverse (Γ : GainGraph V G) {u v : V} (p : Γ.graph.Walk u v) :
    Γ.walkGain p.reverse = (Γ.walkGain p)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkGain_append, ih, walkGain_cons, walkGain_cons, walkGain_nil,
      mul_one]
    have hsymm : (⟨(_, _), h.symm⟩ : Γ.graph.Dart) = (⟨(_, _), h⟩ : Γ.graph.Dart).symm := rfl
    rw [hsymm, gain_symm_apply, mul_inv_rev]

/-- Copying endpoints preserves walk gain. -/
@[simp, grind =]
theorem walkGain_copy (Γ : GainGraph V G) {u v u' v' : V} (p : Γ.graph.Walk u v)
    (hu : u = u') (hv : v = v') :
    Γ.walkGain (p.copy hu hv) = Γ.walkGain p := by
  subst hu hv; rfl

/-- Under vertex-potential switching by `f`, the gain of a walk from `u` to `v` conjugates as
`(Γ.switch f).walkGain p = (f u)⁻¹ * Γ.walkGain p * f v`. -/
@[simp, grind =]
theorem walkGain_switch (Γ : GainGraph V G) (f : V → G) {u v : V} (p : Γ.graph.Walk u v) :
    (Γ.switch f).walkGain p = (f u)⁻¹ * Γ.walkGain p * f v := by
  induction p with
  | nil => exact (walkGain_nil (Γ.switch f) _).trans (by simp)
  | @cons a b c h q ih =>
    have hg : (Γ.switch f).gain ⟨(a, b), h⟩ = (f a)⁻¹ * Γ.gain ⟨(a, b), h⟩ * f b :=
      Γ.switch_gain f ⟨(a, b), h⟩
    calc
      (Γ.switch f).walkGain (Walk.cons h q)
          = (Γ.switch f).gain ⟨(a, b), h⟩ * (Γ.switch f).walkGain q :=
            walkGain_cons (Γ.switch f) h q
      _ = ((f a)⁻¹ * Γ.gain ⟨(a, b), h⟩ * f b) * ((f b)⁻¹ * Γ.walkGain q * f c) := by
            rw [hg, ih]
      _ = (f a)⁻¹ * Γ.walkGain (Walk.cons h q) * f c := by rw [walkGain_cons]; group

/-- Every walk in a trivial gain graph has gain `1`. -/
@[simp, grind =]
theorem walkGain_trivial (H : SimpleGraph V) {u v : V} (p : H.Walk u v) :
    (trivial H (G := G)).walkGain p = 1 := by
  induction p with
  | nil => exact walkGain_nil (trivial H (G := G)) _
  | @cons a b c h q ih =>
    have ht : (trivial H (G := G)).gain ⟨(a, b), h⟩ = 1 := rfl
    exact (walkGain_cons (trivial H (G := G)) h q).trans (by rw [ht, ih, one_mul])

/-- Pushing a walk across a switching isomorphism conjugates its gain by the potential at its
endpoints. -/
theorem walkGain_map_of_switching {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    (e : Γ₁.graph ≃g Γ₂.graph) (f : V₁ → G)
    (hf : ∀ d : Γ₁.graph.Dart, Γ₂.gain (e.mapDart d) = (f d.fst)⁻¹ * Γ₁.gain d * f d.snd)
    {u v : V₁} (p : Γ₁.graph.Walk u v) :
    Γ₂.walkGain (p.map e.toHom) = (f u)⁻¹ * Γ₁.walkGain p * f v := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [Walk.map_cons, walkGain_cons, walkGain_cons, ih]
    have hd : (⟨(e.toHom a, e.toHom b), e.toHom.map_adj h⟩ : Γ₂.graph.Dart) =
        e.mapDart ⟨(a, b), h⟩ := rfl
    rw [hd, hf]
    simp [mul_assoc]

/-- The `MonoidAlgebra R G`-valued adjacency matrix of a `G`-gain graph `Γ`, whose `(u, v)` entry
is `MonoidAlgebra.single (Γ.gain ⟨(u, v), h⟩) 1` when `h : Γ.graph.Adj u v` and `0` otherwise. -/
noncomputable def adjMatrix (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] : Matrix V V (MonoidAlgebra R G) :=
  Matrix.of fun u v ↦
    if h : Γ.graph.Adj u v then MonoidAlgebra.single (Γ.gain ⟨(u, v), h⟩) (1 : R) else 0

/-- Definitional unfolding of `SimpleGraph.GainGraph.adjMatrix`. -/
theorem adjMatrix_def (R : Type*) [Semiring R] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] :
    Γ.adjMatrix R = Matrix.of fun u v ↦
      if h : Γ.graph.Adj u v then MonoidAlgebra.single (Γ.gain ⟨(u, v), h⟩) (1 : R) else 0 :=
  rfl

/-- Entrywise formula for `SimpleGraph.GainGraph.adjMatrix`. -/
theorem adjMatrix_apply (R : Type*) [Semiring R] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (u v : V) :
    Γ.adjMatrix R u v =
      if h : Γ.graph.Adj u v then MonoidAlgebra.single (Γ.gain ⟨(u, v), h⟩) (1 : R) else 0 :=
  rfl

/-- Evaluating `Γ.adjMatrix R` at an adjacent pair `(u, v)`. -/
@[simp]
theorem adjMatrix_apply_of_adj (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {u v : V} (h : Γ.graph.Adj u v) :
    Γ.adjMatrix R u v = MonoidAlgebra.single (Γ.gain ⟨(u, v), h⟩) (1 : R) := by
  simp [adjMatrix_apply, h]

/-- Evaluating `Γ.adjMatrix R` at a non-adjacent pair `(u, v)`. -/
@[simp]
theorem adjMatrix_apply_of_not_adj (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {u v : V} (h : ¬ Γ.graph.Adj u v) :
    Γ.adjMatrix R u v = 0 := by
  simp [adjMatrix_apply, h]

/-- Diagonal entries of `Γ.adjMatrix R` vanish. -/
theorem adjMatrix_apply_diag (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (u : V) :
    Γ.adjMatrix R u u = 0 :=
  Γ.adjMatrix_apply_of_not_adj R (Γ.graph.loopless.irrefl u)

/-- Mapping coefficients of `Γ.adjMatrix R` along a ring homomorphism `f : R →+* S` yields
`Γ.adjMatrix S`. -/
theorem map_adjMatrix_ringHom {R S : Type*} [Semiring R] [Semiring S] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (f : R →+* S) :
    (Γ.adjMatrix R).map (MonoidAlgebra.mapRingHom G f) = Γ.adjMatrix S := by
  refine Matrix.ext fun u v ↦ ?_
  by_cases h : Γ.graph.Adj u v <;> simp [h]

/-- Under `open scoped GroupStarAlgebra`, the adjacency matrix `Γ.adjMatrix R` is Hermitian. -/
theorem isHermitian_adjMatrix (R : Type*) [Semiring R] [StarRing R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] :
    (Γ.adjMatrix R).IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v ↦ ?_
  by_cases h : Γ.graph.Adj u v
  · have h' : Γ.graph.Adj v u := h.symm
    have hsymm : (⟨(v, u), h'⟩ : Γ.graph.Dart) = (⟨(u, v), h⟩ : Γ.graph.Dart).symm := rfl
    rw [adjMatrix_apply_of_adj R Γ h, adjMatrix_apply_of_adj R Γ h',
      hsymm, gain_symm_apply, MonoidAlgebra.star_single_of_group, star_one, inv_inv]
  · have h' : ¬ Γ.graph.Adj v u := fun hvu ↦ h hvu.symm
    rw [adjMatrix_apply_of_not_adj R Γ h, adjMatrix_apply_of_not_adj R Γ h', star_zero]

/-- The `G`-gain adjacency matrix of the trivial gain graph on `H` equals `H.adjMatrix R` lifted
via `MonoidAlgebra.singleOneRingHom`. -/
theorem adjMatrix_trivial (R : Type*) [Semiring R] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (trivial H (G := G)).adjMatrix R = (H.adjMatrix R).map MonoidAlgebra.singleOneRingHom := by
  refine Matrix.ext fun u v ↦ ?_
  by_cases h : H.Adj u v <;>
    simp [adjMatrix_apply, SimpleGraph.adjMatrix_apply, h, MonoidAlgebra.singleOneRingHom_apply]

/-- Diagonal-conjugation formula for `GainGraph.switch` without requiring `StarRing R`. -/
theorem adjMatrix_switch_eq_diag_mul [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (f : V → G) :
    (Γ.switch f).adjMatrix R =
      Matrix.diagonal (fun v ↦ MonoidAlgebra.single (f v)⁻¹ (1 : R)) *
        Γ.adjMatrix R *
        Matrix.diagonal (fun v ↦ MonoidAlgebra.single (f v) (1 : R)) := by
  refine Matrix.ext fun u v ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Γ.graph.Adj u v
  · have hs : (Γ.switch f).graph.Adj u v := h
    have hg : (Γ.switch f).gain ⟨(u, v), hs⟩ = (f u)⁻¹ * Γ.gain ⟨(u, v), h⟩ * f v :=
      Γ.switch_gain f ⟨(u, v), h⟩
    rw [adjMatrix_apply_of_adj R (Γ.switch f) hs, adjMatrix_apply_of_adj R Γ h,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one, hg]
  · have hs : ¬ (Γ.switch f).graph.Adj u v := h
    rw [adjMatrix_apply_of_not_adj R (Γ.switch f) hs, adjMatrix_apply_of_not_adj R Γ h,
      mul_zero, zero_mul]

/-- Switching conjugation identity for `GainGraph.adjMatrix` ([CDS2022, Remark 2.4]). -/
theorem adjMatrix_switch [Fintype V] [DecidableEq V] (R : Type*) [Semiring R] [StarRing R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (f : V → G) :
    (Γ.switch f).adjMatrix R =
      star (Matrix.diagonal fun v ↦ MonoidAlgebra.single (f v) (1 : R)) *
        Γ.adjMatrix R *
        Matrix.diagonal fun v ↦ MonoidAlgebra.single (f v) (1 : R) := by
  have hstar :
      star (Matrix.diagonal fun v ↦ MonoidAlgebra.single (f v) (1 : R)) =
        Matrix.diagonal fun v ↦ MonoidAlgebra.single (f v)⁻¹ (1 : R) := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [Matrix.diagonal, huv, eq_comm]
  rw [hstar, adjMatrix_switch_eq_diag_mul]

private lemma perm_toMatrix_conjTranspose [DecidableEq V₁] [DecidableEq V₂]
    (R : Type*) [Semiring R] [StarRing R] (σ : V₁ ≃ V₂) :
    (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G))ᴴ =
      σ.symm.toPEquiv.toMatrix := by
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : σ v = u
  · subst h; simp
  · have hs : σ.symm u ≠ v := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
    simp [h, hs]

private lemma perm_diag_conj_apply [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (R : Type*) [Semiring R] [StarRing R] (M : Matrix V₁ V₁ (MonoidAlgebra R G))
    (σ : V₁ ≃ V₂) (g : V₂ → G) (u v : V₂) :
    (((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G)) *
          Matrix.diagonal fun x ↦ MonoidAlgebra.single (g x) (1 : R))ᴴ * M *
        ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G)) *
          Matrix.diagonal fun x ↦ MonoidAlgebra.single (g x) (1 : R))) u v =
      MonoidAlgebra.single (g u)⁻¹ (1 : R) * M (σ.symm u) (σ.symm v) *
        MonoidAlgebra.single (g v) (1 : R) := by
  classical
  have hP : ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G))ᴴ * M *
      (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G))) u v = M (σ.symm u) (σ.symm v) := by
    rw [perm_toMatrix_conjTranspose, Matrix.mul_apply]
    simp only [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (σ.symm v)
      (fun y _ hy ↦ by
        have hy' : σ y ≠ v := fun h ↦ hy (by rw [← h, Equiv.symm_apply_apply])
        simp [hy'])
      (by simp)]
    rw [Finset.sum_eq_single (σ.symm u) (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    simp
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul, Pi.star_apply,
    MonoidAlgebra.star_single_of_group, star_one]
  rw [← Matrix.mul_assoc M _ (Matrix.diagonal _),
    ← Matrix.mul_assoc _ (M * _) (Matrix.diagonal _), Matrix.mul_diagonal,
    ← Matrix.mul_assoc _ M, hP, mul_assoc]

/-- Characterization of switching isomorphism via monomial permutation–diagonal conjugation
([CDS2022, Remark 2.4]). -/
theorem areSwitchingIso_iff_exists_perm_diag [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] (R : Type*) [Semiring R] [StarRing R] [Nontrivial R]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] :
    Γ₁.AreSwitchingIso Γ₂ ↔
      ∃ (σ : V₁ ≃ V₂) (g : V₂ → G),
        Γ₂.adjMatrix R =
          ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G)) *
              Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : R))ᴴ *
            Γ₁.adjMatrix R *
            ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra R G)) *
              Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : R)) := by
  classical
  constructor
  · rintro ⟨e, f, hf⟩
    refine ⟨e.toEquiv, f ∘ e.symm, Matrix.ext fun u v ↦ ?_⟩
    rw [perm_diag_conj_apply R (Γ₁.adjMatrix R) e.toEquiv (f ∘ e.symm) u v]
    change _ = MonoidAlgebra.single (f (e.symm u))⁻¹ 1 *
      Γ₁.adjMatrix R (e.symm u) (e.symm v) * MonoidAlgebra.single (f (e.symm v)) 1
    by_cases h₂ : Γ₂.graph.Adj u v
    · have h₁ : Γ₁.graph.Adj (e.symm u) (e.symm v) := e.symm.map_adj_iff.mpr h₂
      have hd : e.mapDart ⟨(e.symm u, e.symm v), h₁⟩ = ⟨(u, v), h₂⟩ := by ext <;> simp
      rw [adjMatrix_apply_of_adj R Γ₂ h₂, adjMatrix_apply_of_adj R Γ₁ h₁,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
        ← hd, hf]
    · have h₁ : ¬ Γ₁.graph.Adj (e.symm u) (e.symm v) := fun h ↦ h₂ (e.symm.map_adj_iff.mp h)
      rw [adjMatrix_apply_of_not_adj R Γ₂ h₂, adjMatrix_apply_of_not_adj R Γ₁ h₁,
        mul_zero, zero_mul]
  · rintro ⟨σ, g, hmat⟩
    have hadj : ∀ u v : V₁, Γ₂.graph.Adj (σ u) (σ v) ↔ Γ₁.graph.Adj u v := by
      intro u v
      have hent := congrArg (fun M : Matrix V₂ V₂ (MonoidAlgebra R G) ↦ M (σ u) (σ v)) hmat
      rw [perm_diag_conj_apply R (Γ₁.adjMatrix R) σ g (σ u) (σ v),
        σ.symm_apply_apply, σ.symm_apply_apply] at hent
      constructor
      · intro h₂; by_contra h₁
        rw [adjMatrix_apply_of_adj R Γ₂ h₂, adjMatrix_apply_of_not_adj R Γ₁ h₁,
          mul_zero, zero_mul] at hent
        exact one_ne_zero (MonoidAlgebra.single_eq_zero.mp hent)
      · intro h₁; by_contra h₂
        rw [adjMatrix_apply_of_not_adj R Γ₂ h₂, adjMatrix_apply_of_adj R Γ₁ h₁,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          one_mul, mul_one] at hent
        exact one_ne_zero (MonoidAlgebra.single_eq_zero.mp hent.symm)
    let e : Γ₁.graph ≃g Γ₂.graph := ⟨σ, fun {u v} ↦ hadj u v⟩
    refine ⟨e, g ∘ σ, fun d ↦ ?_⟩
    rcases d with ⟨⟨u, v⟩, huv⟩
    have hent := congrArg (fun M : Matrix V₂ V₂ (MonoidAlgebra R G) ↦ M (σ u) (σ v)) hmat
    rw [perm_diag_conj_apply R (Γ₁.adjMatrix R) σ g (σ u) (σ v),
      σ.symm_apply_apply, σ.symm_apply_apply] at hent
    have h₂ : Γ₂.graph.Adj (σ u) (σ v) := (hadj u v).mpr huv
    have hd : e.mapDart ⟨(u, v), huv⟩ = ⟨(σ u, σ v), h₂⟩ := rfl
    rw [adjMatrix_apply_of_adj R Γ₂ h₂, adjMatrix_apply_of_adj R Γ₁ huv,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one] at hent
    rw [hd]
    exact (MonoidAlgebra.single_left_inj (one_ne_zero (α := R))).mp hent

/-- Walk-gain expansion of powers of `Γ.adjMatrix R`: the `(u, v)` entry of `(Γ.adjMatrix R)^h`
sums `MonoidAlgebra.single (Γ.walkGain p) 1` over all length-`h` walks `p` from `u` to `v`. -/
theorem adjMatrix_pow_apply [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (h : ℕ) (u v : V) :
    (Γ.adjMatrix R ^ h) u v =
      ∑ p ∈ Γ.graph.finsetWalkLength h u v, MonoidAlgebra.single (Γ.walkGain p) (1 : R) := by
  induction h generalizing u v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, finsetWalkLength]
    split_ifs with huv
    · subst huv; simp [MonoidAlgebra.one_def]
    · simp
  | succ h ih =>
    rw [pow_succ', Matrix.mul_apply, finsetWalkLength]
    have hsum :
        (∑ w : V, Γ.adjMatrix R u w * (Γ.adjMatrix R ^ h) w v) =
          ∑ w ∈ Γ.graph.neighborFinset u, Γ.adjMatrix R u w * (Γ.adjMatrix R ^ h) w v := by
      rw [← Finset.sum_subset (Finset.subset_univ (Γ.graph.neighborFinset u))]
      intro w _ hw
      rw [mem_neighborFinset] at hw
      rw [adjMatrix_apply_of_not_adj R Γ hw, zero_mul]
    rw [hsum, Finset.sum_biUnion]
    · rw [← (Γ.graph.neighborFinset u).sum_coe_sort]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ mem_neighborFinset Γ.graph u w) _ _
        fun w ↦ ?_
      rw [ih w.val v, adjMatrix_apply_of_adj R Γ
          ((mem_neighborFinset Γ.graph u w.val).mp w.property),
        Finset.mul_sum, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single, one_mul]
      rfl
    · rintro ⟨x, hx⟩ - ⟨y, hy⟩ - hxy
      rw [Function.onFun, Finset.disjoint_iff_ne]
      rintro p hp q hq rfl
      simp only [Finset.mem_map] at hp hq
      obtain ⟨px, _, rfl⟩ := hp
      obtain ⟨py, _, hpe⟩ := hq
      cases hpe
      exact hxy rfl

/-- Trace of `(Γ.adjMatrix R)^h` summed over all closed walks of length `h`. -/
theorem trace_adjMatrix_pow [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (h : ℕ) :
    Matrix.trace (Γ.adjMatrix R ^ h) =
      ∑ u : V, ∑ p ∈ Γ.graph.finsetWalkLength h u u,
        MonoidAlgebra.single (Γ.walkGain p) (1 : R) := by
  simp [Matrix.trace, adjMatrix_pow_apply]

/-- Universal conjugacy-class trace of `Matrix.trace (Γ.adjMatrix R ^ h)` in
`ConjClasses G →₀ R`. -/
theorem classTraceLinearMap_trace_adjMatrix_pow [Fintype V] [DecidableEq V] (R : Type*)
    [CommSemiring R] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (h : ℕ) :
    MonoidAlgebra.classTraceLinearMap R G (Matrix.trace (Γ.adjMatrix R ^ h)) =
      ∑ u : V, ∑ p ∈ Γ.graph.finsetWalkLength h u u,
        Finsupp.single (ConjClasses.mk (Γ.walkGain p)) (1 : R) := by
  rw [trace_adjMatrix_pow]
  simp only [map_sum, MonoidAlgebra.classTraceLinearMap_single]

end WalkGainAndMatrix

end GainGraph

end SimpleGraph

/-! ### 3. `G`-Cospectrality and Conjugation Invariance (`[CDS2022, Lemma 2.6]`) -/

namespace Matrix

section GCospectral

variable {V : Type*} {V₁ : Type*} {V₂ : Type*} {V₃ : Type*} {R : Type*} {G : Type*}

/-- Cyclic trace invariance after projecting to conjugacy classes via `classTraceLinearMap R G`. -/
theorem classTraceLinearMap_trace_mul_comm [CommSemiring R] [Group G] [Fintype V₁] [Fintype V₂]
    (A : Matrix V₁ V₂ (MonoidAlgebra R G)) (B : Matrix V₂ V₁ (MonoidAlgebra R G)) :
    MonoidAlgebra.classTraceLinearMap R G (trace (A * B)) =
      MonoidAlgebra.classTraceLinearMap R G (trace (B * A)) := by
  simp only [trace, diag_apply, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    MonoidAlgebra.classTraceLinearMap_mul_comm (A i j) (B j i)

/-- Direct `R[G]`-valued trace invariance when the right conjugating matrix `R'` has entries in
`R · 1_G` (`Set.range MonoidAlgebra.singleOneRingHom`), matching the direct trace step of
[CDS2022, Lemma 2.6]. -/
theorem trace_conj_eq_of_mem_range_singleOneRingHom [CommSemiring R] [Group G]
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (Q : Matrix V₂ V₁ (MonoidAlgebra R G)) (R' : Matrix V₁ V₂ (MonoidAlgebra R G))
    (M : Matrix V₁ V₁ (MonoidAlgebra R G)) (hRQ : R' * Q = 1)
    (hscalar : ∀ i j, R' i j ∈ Set.range (MonoidAlgebra.singleOneRingHom (R := R) (M := G))) :
    trace (Q * M * R') = trace M := by
  have hcomm : ∀ i k (x : MonoidAlgebra R G), x * R' i k = R' i k * x := by
    intro i k x; obtain ⟨c, hc⟩ := hscalar i k
    rw [← hc, MonoidAlgebra.singleOneRingHom_apply]; exact (MonoidAlgebra.single_one_comm c x).symm
  simp only [trace, diag_apply, Matrix.mul_apply]
  calc
    ∑ k : V₂, ∑ j : V₁, (∑ i : V₁, Q k i * M i j) * R' j k
        = ∑ k : V₂, ∑ j : V₁, ∑ i : V₁, Q k i * M i j * R' j k :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul ..
    _ = ∑ k : V₂, ∑ j : V₁, ∑ i : V₁, R' j k * (Q k i * M i j) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ hcomm j k (Q k i * M i j)
    _ = ∑ j : V₁, ∑ i : V₁, (∑ k : V₂, R' j k * Q k i) * M i j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ j : V₁, ∑ i : V₁, (1 : Matrix V₁ V₁ (MonoidAlgebra R G)) j i * M i j := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Matrix.mul_apply (M := R') (N := Q), hRQ]
    _ = ∑ i : V₁, M i i := Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply]

/-- Two square matrices `A` and `B` over `MonoidAlgebra R G` are **`G`-cospectral** if they have
equal dimensions and their powers `A^h` and `B^h` have equal conjugacy-class traces for all
`h ≥ 1`. -/
def AreGCospectral [CommSemiring R] [Group G] [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (A : Matrix V₁ V₁ (MonoidAlgebra R G))
    (B : Matrix V₂ V₂ (MonoidAlgebra R G)) : Prop :=
  Fintype.card V₁ = Fintype.card V₂ ∧
    ∀ h : ℕ, 1 ≤ h →
      MonoidAlgebra.classTraceLinearMap R G (trace (A ^ h)) =
        MonoidAlgebra.classTraceLinearMap R G (trace (B ^ h))

/-- Definitional characterization of `Matrix.AreGCospectral`. -/
theorem areGCospectral_def [CommSemiring R] [Group G] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (A : Matrix V₁ V₁ (MonoidAlgebra R G))
    (B : Matrix V₂ V₂ (MonoidAlgebra R G)) :
    A.AreGCospectral B ↔
      Fintype.card V₁ = Fintype.card V₂ ∧
        ∀ h : ℕ, 1 ≤ h →
          MonoidAlgebra.classTraceLinearMap R G (trace (A ^ h)) =
            MonoidAlgebra.classTraceLinearMap R G (trace (B ^ h)) :=
  Iff.rfl

/-- Reflexivity of matrix `G`-cospectrality. -/
theorem AreGCospectral.refl [CommSemiring R] [Group G] [Fintype V] [DecidableEq V]
    (A : Matrix V V (MonoidAlgebra R G)) : A.AreGCospectral A :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of matrix `G`-cospectrality. -/
@[symm]
theorem AreGCospectral.symm [CommSemiring R] [Group G] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {A : Matrix V₁ V₁ (MonoidAlgebra R G)}
    {B : Matrix V₂ V₂ (MonoidAlgebra R G)} (h : A.AreGCospectral B) : B.AreGCospectral A :=
  ⟨h.1.symm, fun k hk ↦ (h.2 k hk).symm⟩

/-- Transitivity of matrix `G`-cospectrality. -/
@[trans]
theorem AreGCospectral.trans [CommSemiring R] [Group G] [Fintype V₁] [Fintype V₂]
    [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {A : Matrix V₁ V₁ (MonoidAlgebra R G)} {B : Matrix V₂ V₂ (MonoidAlgebra R G)}
    {C : Matrix V₃ V₃ (MonoidAlgebra R G)} (hAB : A.AreGCospectral B)
    (hBC : B.AreGCospectral C) : A.AreGCospectral C :=
  ⟨hAB.1.trans hBC.1, fun k hk ↦ (hAB.2 k hk).trans (hBC.2 k hk)⟩

/-- `G`-cospectral matrices have equal index cardinalities. -/
theorem AreGCospectral.card_eq [CommSemiring R] [Group G] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {A : Matrix V₁ V₁ (MonoidAlgebra R G)}
    {B : Matrix V₂ V₂ (MonoidAlgebra R G)} (h : A.AreGCospectral B) :
    Fintype.card V₁ = Fintype.card V₂ :=
  h.1

/-- `G`-cospectral matrices have equal conjugacy-class power traces for all `h ≥ 1`. -/
theorem AreGCospectral.classTrace_trace_pow_eq [CommSemiring R] [Group G] [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] {A : Matrix V₁ V₁ (MonoidAlgebra R G)}
    {B : Matrix V₂ V₂ (MonoidAlgebra R G)} (h : A.AreGCospectral B) {k : ℕ} (hk : 1 ≤ k) :
    MonoidAlgebra.classTraceLinearMap R G (trace (A ^ k)) =
      MonoidAlgebra.classTraceLinearMap R G (trace (B ^ k)) :=
  h.2 k hk

/-- Over a characteristic-zero commutative semiring `R`, matrix `G`-cospectrality is equivalent to
equality of conjugacy-class traces `classTraceLinearMap R G (trace (· ^ h))` for all `h : ℕ`. -/
theorem areGCospectral_iff_forall_nat [CommSemiring R] [CharZero R] [Group G] [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (A : Matrix V₁ V₁ (MonoidAlgebra R G))
    (B : Matrix V₂ V₂ (MonoidAlgebra R G)) :
    A.AreGCospectral B ↔
      ∀ h : ℕ,
        MonoidAlgebra.classTraceLinearMap R G (trace (A ^ h)) =
          MonoidAlgebra.classTraceLinearMap R G (trace (B ^ h)) := by
  constructor
  · rintro ⟨hcard, hpos⟩ h
    rcases h with _ | k
    · simp only [pow_zero, trace_one, ← nsmul_one, map_nsmul, MonoidAlgebra.one_def,
        MonoidAlgebra.classTraceLinearMap_single, hcard]
    · exact hpos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  · intro hall
    refine ⟨?_, fun h _ ↦ hall h⟩
    have h0 := hall 0
    simp only [pow_zero, trace_one, ← nsmul_one, map_nsmul, MonoidAlgebra.one_def,
      MonoidAlgebra.classTraceLinearMap_single, Finsupp.smul_single] at h0
    have hval := congrArg (fun f : ConjClasses G →₀ R ↦ f (ConjClasses.mk 1)) h0
    simp only [Finsupp.single_eq_same, nsmul_eq_mul, mul_one] at hval
    exact Nat.cast_injective hval

private lemma pow_conj_eq_of_inv [Semiring R] [Group G] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (Q : Matrix V₂ V₁ (MonoidAlgebra R G)) (R' : Matrix V₁ V₂ (MonoidAlgebra R G))
    (A : Matrix V₁ V₁ (MonoidAlgebra R G)) (B : Matrix V₂ V₂ (MonoidAlgebra R G))
    (hRQ : R' * Q = 1) (hB : B = Q * A * R') {k : ℕ} (hk : 1 ≤ k) :
    B ^ k = Q * A ^ k * R' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp [hB]
  | succ m ih =>
    rw [Nat.add_right_comm, pow_succ, ih (by omega), hB]
    calc
      (Q * A ^ (m + 1) * R') * (Q * A * R')
          = (Q * A ^ (m + 1)) * (R' * Q) * (A * R') := by simp only [Matrix.mul_assoc]
      _ = (Q * A ^ (m + 1)) * (1 : Matrix V₁ V₁ (MonoidAlgebra R G)) * (A * R') := by rw [hRQ]
      _ = Q * (A ^ (m + 1) * A) * R' := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * A ^ (m + 1 + 1) * R' := by rw [← pow_succ]

/-- Same-dimension conjugation invariance of `G`-cospectrality over any commutative semiring `R`. -/
theorem areGCospectral_of_conj_same [CommSemiring R] [Group G] [Fintype V] [DecidableEq V]
    (A B Q R' : Matrix V V (MonoidAlgebra R G)) (hRQ : R' * Q = 1) (hB : B = Q * A * R') :
    A.AreGCospectral B := by
  refine ⟨rfl, fun h hh ↦ ?_⟩
  rw [pow_conj_eq_of_inv Q R' A B hRQ hB hh, Matrix.mul_assoc Q (A ^ h) R',
    classTraceLinearMap_trace_mul_comm Q (A ^ h * R'),
    Matrix.mul_assoc (A ^ h) R' Q, hRQ, Matrix.mul_one]

/-- General conjugation invariance of `G`-cospectrality across possibly distinct index types
([CDS2022, Lemma 2.6]): if `Q * R' = 1`, `R' * Q = 1`, and `B = Q * A * R'`, then `A` and `B`
are `G`-cospectral. -/
theorem areGCospectral_of_conj [CommSemiring R] [CharZero R] [Group G] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (A : Matrix V₁ V₁ (MonoidAlgebra R G)) (B : Matrix V₂ V₂ (MonoidAlgebra R G))
    (Q : Matrix V₂ V₁ (MonoidAlgebra R G)) (R' : Matrix V₁ V₂ (MonoidAlgebra R G))
    (hQR : Q * R' = 1) (hRQ : R' * Q = 1) (hB : B = Q * A * R') :
    A.AreGCospectral B := by
  refine (areGCospectral_iff_forall_nat A B).mpr fun h ↦ ?_
  rcases h with _ | k
  · simp only [pow_zero]
    rw [← hQR, classTraceLinearMap_trace_mul_comm Q R', hRQ]
  · have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [pow_conj_eq_of_inv Q R' A B hRQ hB hk, Matrix.mul_assoc Q (A ^ (k + 1)) R',
      classTraceLinearMap_trace_mul_comm Q (A ^ (k + 1) * R'),
      Matrix.mul_assoc (A ^ (k + 1)) R' Q, hRQ, Matrix.mul_one]

end GCospectral

end Matrix

namespace SimpleGraph

namespace GainGraph

section GCospectral

variable {V : Type u} {V₁ : Type u} {V₂ : Type v} {V₃ : Type*} {G : Type w} [Group G]

/-- Two finite `G`-gain graphs `Γ₁` and `Γ₂` are **`G`-cospectral** if their complex group-algebra
adjacency matrices `Γ₁.adjMatrix ℂ` and `Γ₂.adjMatrix ℂ` are `G`-cospectral. -/
def AreGCospectral (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] :
    Prop :=
  (Γ₁.adjMatrix ℂ).AreGCospectral (Γ₂.adjMatrix ℂ)

/-- Definitional characterization of `SimpleGraph.GainGraph.AreGCospectral`. -/
theorem areGCospectral_def (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] :
    Γ₁.AreGCospectral Γ₂ ↔ (Γ₁.adjMatrix ℂ).AreGCospectral (Γ₂.adjMatrix ℂ) := Iff.rfl

/-- Reflexivity of gain-graph `G`-cospectrality. -/
theorem AreGCospectral.refl (Γ : GainGraph V G) [Fintype V] [DecidableEq V]
    [DecidableRel Γ.graph.Adj] : Γ.AreGCospectral Γ := Matrix.AreGCospectral.refl _

/-- Symmetry of gain-graph `G`-cospectrality. -/
@[symm] theorem AreGCospectral.symm {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (h : Γ₁.AreGCospectral Γ₂) : Γ₂.AreGCospectral Γ₁ := Matrix.AreGCospectral.symm h

/-- Transitivity of gain-graph `G`-cospectrality. -/
@[trans] theorem AreGCospectral.trans {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    {Γ₃ : GainGraph V₃ G} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₃] [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    [DecidableRel Γ₃.graph.Adj] (h₁₂ : Γ₁.AreGCospectral Γ₂) (h₂₃ : Γ₂.AreGCospectral Γ₃) :
    Γ₁.AreGCospectral Γ₃ := Matrix.AreGCospectral.trans h₁₂ h₂₃

/-- `G`-cospectral gain graphs have the same number of vertices. -/
theorem AreGCospectral.card_eq {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel Γ₁.graph.Adj]
    [DecidableRel Γ₂.graph.Adj] (h : Γ₁.AreGCospectral Γ₂) :
    Fintype.card V₁ = Fintype.card V₂ := Matrix.AreGCospectral.card_eq h

/-- Characterization of `G`-cospectrality via equality of conjugacy-class power traces for all
`h : ℕ`. -/
theorem areGCospectral_iff_forall_nat (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel Γ₁.graph.Adj]
    [DecidableRel Γ₂.graph.Adj] :
    Γ₁.AreGCospectral Γ₂ ↔
      ∀ h : ℕ,
        MonoidAlgebra.classTraceLinearMap ℂ G (Matrix.trace (Γ₁.adjMatrix ℂ ^ h)) =
          MonoidAlgebra.classTraceLinearMap ℂ G (Matrix.trace (Γ₂.adjMatrix ℂ ^ h)) :=
  Matrix.areGCospectral_iff_forall_nat (Γ₁.adjMatrix ℂ) (Γ₂.adjMatrix ℂ)

private noncomputable def closedWalkClassCounts [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (h : ℕ) : ConjClasses G →₀ ℕ :=
  ∑ u : V, ∑ p ∈ Γ.graph.finsetWalkLength h u u,
    Finsupp.single (ConjClasses.mk (Γ.walkGain p)) 1

private lemma mapRange_closedWalkClassCounts {R : Type*} [CommSemiring R] [Fintype V]
    [DecidableEq V] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (h : ℕ) :
    Finsupp.mapRange (Nat.cast : ℕ → R) Nat.cast_zero (closedWalkClassCounts Γ h) =
      MonoidAlgebra.classTraceLinearMap R G (Matrix.trace (Γ.adjMatrix R ^ h)) := by
  rw [classTraceLinearMap_trace_adjMatrix_pow, closedWalkClassCounts]
  let φ : (ConjClasses G →₀ ℕ) →+ (ConjClasses G →₀ R) :=
    Finsupp.mapRange.addMonoidHom (Nat.castRingHom R).toAddMonoidHom
  change φ _ = _
  simp only [map_sum, φ, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_one]

/-- Over any characteristic-zero commutative semiring `R` (such as `ℕ`, `ℤ`, `ℚ`, `ℝ`, or `ℂ`),
`(Γ₁.adjMatrix R).AreGCospectral (Γ₂.adjMatrix R)` is equivalent to `Γ₁.AreGCospectral Γ₂`. -/
theorem areGCospectral_iff_areGCospectral_ring (R : Type*) [CommSemiring R] [CharZero R]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] :
    (Γ₁.adjMatrix R).AreGCospectral (Γ₂.adjMatrix R) ↔ Γ₁.AreGCospectral Γ₂ := by
  have hinjR := Finsupp.mapRange_injective (α := ConjClasses G)
    (Nat.cast : ℕ → R) Nat.cast_zero Nat.cast_injective
  have hinjC := Finsupp.mapRange_injective (α := ConjClasses G)
    (Nat.cast : ℕ → ℂ) Nat.cast_zero Nat.cast_injective
  rw [Matrix.areGCospectral_def, areGCospectral_def, Matrix.areGCospectral_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun h _ ↦ ?_
  rw [← mapRange_closedWalkClassCounts (R := R) Γ₁ h,
    ← mapRange_closedWalkClassCounts (R := R) Γ₂ h,
    ← mapRange_closedWalkClassCounts (R := ℂ) Γ₁ h,
    ← mapRange_closedWalkClassCounts (R := ℂ) Γ₂ h]
  exact hinjR.eq_iff.trans hinjC.eq_iff.symm

/-- Combinatorial walk-gain characterization of `G`-cospectrality: equal vertex counts and equal
closed-walk conjugacy-class multiplicities for every walk length `h ≥ 1`. -/
theorem areGCospectral_iff_walkGain (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G) [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel Γ₁.graph.Adj]
    [DecidableRel Γ₂.graph.Adj] :
    Γ₁.AreGCospectral Γ₂ ↔
      Fintype.card V₁ = Fintype.card V₂ ∧
        ∀ h : ℕ, 1 ≤ h →
          (∑ u : V₁, ∑ p ∈ Γ₁.graph.finsetWalkLength h u u,
            Finsupp.single (ConjClasses.mk (Γ₁.walkGain p)) (1 : ℕ)) =
          (∑ u : V₂, ∑ p ∈ Γ₂.graph.finsetWalkLength h u u,
            Finsupp.single (ConjClasses.mk (Γ₂.walkGain p)) (1 : ℕ)) := by
  rw [← areGCospectral_iff_areGCospectral_ring ℕ Γ₁ Γ₂, Matrix.areGCospectral_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun h _ ↦ ?_
  rw [classTraceLinearMap_trace_adjMatrix_pow, classTraceLinearMap_trace_adjMatrix_pow]

/-- Conjugation criterion for `G`-cospectrality of gain graphs ([CDS2022, Lemma 2.6]): if
`Q * R' = 1`, `R' * Q = 1`, and `Γ₂.adjMatrix ℂ = Q * Γ₁.adjMatrix ℂ * R'`, then `Γ₁` and `Γ₂`
are `G`-cospectral. -/
theorem areGCospectral_of_conj [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (Q : Matrix V₂ V₁ (MonoidAlgebra ℂ G)) (R' : Matrix V₁ V₂ (MonoidAlgebra ℂ G))
    (hQR : Q * R' = 1) (hRQ : R' * Q = 1)
    (hconj : Γ₂.adjMatrix ℂ = Q * Γ₁.adjMatrix ℂ * R') :
    Γ₁.AreGCospectral Γ₂ :=
  Matrix.areGCospectral_of_conj (Γ₁.adjMatrix ℂ) (Γ₂.adjMatrix ℂ) Q R' hQR hRQ hconj

private lemma perm_diag_left_mul_right [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (σ : V₁ ≃ V₂) (g : V₂ → G) :
    ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G)) *
        Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ))ᴴ *
      ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G)) *
        Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ)) = 1 ∧
    ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G)) *
        Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ)) *
      ((σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G)) *
        Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ))ᴴ = 1 := by
  classical
  have hPP : (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G)) *
      (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G))ᴴ = 1 := by
    rw [perm_toMatrix_conjTranspose ℂ σ]
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ u) (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  have hP'P : (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G))ᴴ *
      (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G)) = 1 := by
    rw [perm_toMatrix_conjTranspose ℂ σ]
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm u) (fun x _ hx ↦ by
      have h' : σ.symm u ≠ x := hx.symm
      simp [h']) (by simp)]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  have hDD : (Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ))ᴴ *
      (Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ)) = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [Matrix.diagonal, MonoidAlgebra.one_def]
    · simp [Matrix.diagonal, huv]
  have hDD' : (Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ)) *
      (Matrix.diagonal fun v ↦ MonoidAlgebra.single (g v) (1 : ℂ))ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [Matrix.diagonal, MonoidAlgebra.one_def]
    · simp [Matrix.diagonal, huv]
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (σ.toPEquiv.toMatrix : Matrix V₁ V₂ (MonoidAlgebra ℂ G))ᴴ,
      hP'P, Matrix.one_mul, hDD]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), hDD', Matrix.one_mul, hPP]

/-- Switching-isomorphic finite `G`-gain graphs are `G`-cospectral. -/
theorem AreSwitchingIso.areGCospectral [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {Γ₁ : GainGraph V₁ G} {Γ₂ : GainGraph V₂ G}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (h : Γ₁.AreSwitchingIso Γ₂) : Γ₁.AreGCospectral Γ₂ := by
  obtain ⟨σ, g, hmat⟩ := (areSwitchingIso_iff_exists_perm_diag ℂ Γ₁ Γ₂).mp h
  obtain ⟨hQ, hR⟩ := perm_diag_left_mul_right σ g
  exact areGCospectral_of_conj Γ₁ Γ₂ _ _ hQ hR hmat

/-- Vertex-potential switching preserves `G`-cospectrality. -/
theorem areGCospectral_switch [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (f : V → G) :
    Γ.AreGCospectral (Γ.switch f) :=
  (Γ.areSwitchingIso_switch f).areGCospectral

end GCospectral

end GainGraph

end SimpleGraph

/-! ### 4. WQH Reflection Block Matrices and Block Invariance -/

namespace Matrix

section WQHBlock

/-- The WQH reflection block matrix
`[[I - (1 / |ι|) J, (1 / |ι|) J], [(1 / |ι|) J, I - (1 / |ι|) J]]`
on `ι ⊕ ι` over any ring `α` equipped with a `ℚ`-module structure. -/
def wqhBlock (ι : Type*) (α : Type*) [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) α :=
  let c : ℚ := (Fintype.card ι : ℚ)⁻¹
  let B : Matrix ι ι α := c • Matrix.of fun _ _ ↦ (1 : α)
  fromBlocks (1 - B) B B (1 - B)

/-- Definitional formula for `Matrix.wqhBlock`. -/
theorem wqhBlock_def (ι : Type*) (α : Type*) [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α] :
    wqhBlock ι α =
      fromBlocks (1 - (Fintype.card ι : ℚ)⁻¹ • Matrix.of fun _ _ ↦ (1 : α))
        ((Fintype.card ι : ℚ)⁻¹ • Matrix.of fun _ _ ↦ (1 : α))
        ((Fintype.card ι : ℚ)⁻¹ • Matrix.of fun _ _ ↦ (1 : α))
        (1 - (Fintype.card ι : ℚ)⁻¹ • Matrix.of fun _ _ ↦ (1 : α)) := rfl

/-- Top-left block of `wqhBlock ι α`. -/
@[simp] theorem wqhBlock_toBlocks₁₁ (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] : (wqhBlock ι α).toBlocks₁₁ = 1 - (Fintype.card ι : ℚ)⁻¹ • Matrix.of 1 := rfl

/-- Top-right block of `wqhBlock ι α`. -/
@[simp] theorem wqhBlock_toBlocks₁₂ (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] : (wqhBlock ι α).toBlocks₁₂ = (Fintype.card ι : ℚ)⁻¹ • Matrix.of 1 := rfl

/-- Bottom-left block of `wqhBlock ι α`. -/
@[simp] theorem wqhBlock_toBlocks₂₁ (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] : (wqhBlock ι α).toBlocks₂₁ = (Fintype.card ι : ℚ)⁻¹ • Matrix.of 1 := rfl

/-- Bottom-right block of `wqhBlock ι α`. -/
@[simp] theorem wqhBlock_toBlocks₂₂ (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] : (wqhBlock ι α).toBlocks₂₂ = 1 - (Fintype.card ι : ℚ)⁻¹ • Matrix.of 1 := rfl

/-- Top-left entrywise evaluation of `Matrix.wqhBlock`. -/
@[simp] theorem wqhBlock_apply_inl_inl (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] (i j : ι) : wqhBlock ι α (Sum.inl i) (Sum.inl j) =
      (if i = j then (1 : α) else 0) - (Fintype.card ι : ℚ)⁻¹ • (1 : α) := by
  simp [wqhBlock_def, Matrix.one_apply]

/-- Top-right entrywise evaluation of `Matrix.wqhBlock`. -/
@[simp] theorem wqhBlock_apply_inl_inr (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] (i j : ι) :
    wqhBlock ι α (Sum.inl i) (Sum.inr j) = (Fintype.card ι : ℚ)⁻¹ • (1 : α) := by
  simp [wqhBlock_def]

/-- Bottom-left entrywise evaluation of `Matrix.wqhBlock`. -/
@[simp] theorem wqhBlock_apply_inr_inl (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] (i j : ι) :
    wqhBlock ι α (Sum.inr i) (Sum.inl j) = (Fintype.card ι : ℚ)⁻¹ • (1 : α) := by
  simp [wqhBlock_def]

/-- Bottom-right entrywise evaluation of `Matrix.wqhBlock`. -/
@[simp] theorem wqhBlock_apply_inr_inr (ι α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] (i j : ι) : wqhBlock ι α (Sum.inr i) (Sum.inr j) =
      (if i = j then (1 : α) else 0) - (Fintype.card ι : ℚ)⁻¹ • (1 : α) := by
  simp [wqhBlock_def, Matrix.one_apply]

/-- `wqhBlock ι α` is symmetric. -/
@[simp]
theorem wqhBlock_transpose (ι : Type*) (α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] :
    (wqhBlock ι α)ᵀ = wqhBlock ι α := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> simp [eq_comm]

/-- `wqhBlock ι α` is self-adjoint under conjugate transpose over any `StarRing α`. -/
@[simp]
theorem wqhBlock_conjTranspose (ι : Type*) (α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] [StarRing α] :
    (wqhBlock ι α)ᴴ = wqhBlock ι α := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j <;> simp [hij, eq_comm]
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij, eq_comm]

/-- `wqhBlock ι α` is Hermitian over any `StarRing α`. -/
theorem isHermitian_wqhBlock (ι : Type*) (α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] [StarRing α] :
    (wqhBlock ι α).IsHermitian :=
  wqhBlock_conjTranspose ι α

/-- Every entry of `wqhBlock ι (MonoidAlgebra R G)` is a scalar multiple of `1_G`. -/
theorem wqhBlock_mem_range_singleOneRingHom (ι : Type*) (R : Type*) (G : Type*)
    [Fintype ι] [DecidableEq ι] [Ring R] [Module ℚ R] [Group G] (i j : ι ⊕ ι) :
    wqhBlock ι (MonoidAlgebra R G) i j ∈
      Set.range (MonoidAlgebra.singleOneRingHom (R := R) (M := G)) := by
  have hc : (Fintype.card ι : ℚ)⁻¹ • (1 : MonoidAlgebra R G) =
      MonoidAlgebra.single (1 : G) ((Fintype.card ι : ℚ)⁻¹ • (1 : R)) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j
    · exact ⟨(1 : R) - (Fintype.card ι : ℚ)⁻¹ • (1 : R), by simp [hij, MonoidAlgebra.one_def]⟩
    · exact ⟨-((Fintype.card ι : ℚ)⁻¹ • (1 : R)), by simp [hij, hc]⟩
  · exact ⟨(Fintype.card ι : ℚ)⁻¹ • (1 : R), by simp [hc]⟩
  · exact ⟨(Fintype.card ι : ℚ)⁻¹ • (1 : R), by simp [hc]⟩
  · by_cases hij : i = j
    · exact ⟨(1 : R) - (Fintype.card ι : ℚ)⁻¹ • (1 : R), by simp [hij, MonoidAlgebra.one_def]⟩
    · exact ⟨-((Fintype.card ι : ℚ)⁻¹ • (1 : R)), by simp [hij, hc]⟩

/-- `wqhBlock ι α` is preserved by any ring homomorphism between `ℚ`-module rings. -/
theorem map_wqhBlock {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α]
    [Ring β] [Module ℚ β] (f : α →+* β) :
    (wqhBlock ι α).map f = wqhBlock ι β := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · simp only [map_apply, wqhBlock_apply_inl_inl, map_sub, map_rat_smul, map_one]
    split_ifs <;> simp
  · simp only [map_apply, wqhBlock_apply_inl_inr, map_rat_smul, map_one]
  · simp only [map_apply, wqhBlock_apply_inr_inl, map_rat_smul, map_one]
  · simp only [map_apply, wqhBlock_apply_inr_inr, map_sub, map_rat_smul, map_one]
    split_ifs <;> simp

/-- `wqhBlock ι α` is an involution: `wqhBlock ι α * wqhBlock ι α = 1`. -/
@[simp]
theorem wqhBlock_mul_self (ι : Type*) (α : Type*) [Fintype ι] [DecidableEq ι] [Ring α]
    [Module ℚ α] :
    wqhBlock ι α * wqhBlock ι α = 1 := by
  by_cases hne : Nonempty ι
  · have hcard : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let c : ℚ := (Fintype.card ι : ℚ)⁻¹
    let J : Matrix ι ι α := Matrix.of fun _ _ ↦ (1 : α)
    let B : Matrix ι ι α := c • J
    have hJJ : J * J = (Fintype.card ι : ℚ) • J := by
      refine Matrix.ext fun i k ↦ ?_
      simp [J, Matrix.mul_apply, Nat.cast_smul_eq_nsmul]
    have hBB : B * B = B := by
      dsimp only [B]
      rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
      congr 1; dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hcard, mul_one]
    change fromBlocks (1 - B) B B (1 - B) * fromBlocks (1 - B) B B (1 - B) = 1
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp only [sub_mul, mul_sub, one_mul, mul_one, hBB]; abel
    · simp only [sub_mul, mul_sub, one_mul, mul_one, hBB]; abel
    · simp only [sub_mul, mul_sub, one_mul, mul_one, hBB]; abel
    · simp only [sub_mul, mul_sub, one_mul, mul_one, hBB]; abel
  · exact Matrix.ext fun i _ ↦ by rcases i with i | i <;> exact (hne ⟨i⟩).elim

/-- Entrywise formula for right multiplication by `wqhBlock ι α` on the left half `Sum.inl w`. -/
theorem mul_wqhBlock_apply_inl {V₀ ι α : Type*} [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α]
    (M : Matrix V₀ (ι ⊕ ι) α) (v : V₀) (w : ι) :
    (M * wqhBlock ι α) v (Sum.inl w) =
      M v (Sum.inl w) - (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, M v (Sum.inl u)) +
        (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, M v (Sum.inr u)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [wqhBlock_apply_inl_inl, wqhBlock_apply_inr_inl, mul_sub, mul_ite, mul_one, mul_zero,
    mul_smul_comm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum]

/-- Entrywise formula for right multiplication by `wqhBlock ι α` on the right half `Sum.inr w`. -/
theorem mul_wqhBlock_apply_inr {V₀ ι α : Type*} [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α]
    (M : Matrix V₀ (ι ⊕ ι) α) (v : V₀) (w : ι) :
    (M * wqhBlock ι α) v (Sum.inr w) =
      M v (Sum.inr w) + (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, M v (Sum.inl u)) -
        (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, M v (Sum.inr u)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [wqhBlock_apply_inl_inr, wqhBlock_apply_inr_inr, mul_sub, mul_ite, mul_one, mul_zero,
    mul_smul_comm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum]
  abel

/-- Entrywise formula for left multiplication by `wqhBlock ι α` on the top half `Sum.inl v`. -/
theorem wqhBlock_mul_apply_inl {ι V₀ α : Type*} [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α]
    (N : Matrix (ι ⊕ ι) V₀ α) (v : ι) (w : V₀) :
    (wqhBlock ι α * N) (Sum.inl v) w =
      N (Sum.inl v) w - (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, N (Sum.inl u) w) +
        (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, N (Sum.inr u) w) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [wqhBlock_apply_inl_inl, wqhBlock_apply_inl_inr, sub_mul, ite_mul, one_mul, zero_mul,
    smul_mul_assoc, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum]

/-- Entrywise formula for left multiplication by `wqhBlock ι α` on the bottom half `Sum.inr v`. -/
theorem wqhBlock_mul_apply_inr {ι V₀ α : Type*} [Fintype ι] [DecidableEq ι] [Ring α] [Module ℚ α]
    (N : Matrix (ι ⊕ ι) V₀ α) (v : ι) (w : V₀) :
    (wqhBlock ι α * N) (Sum.inr v) w =
      N (Sum.inr v) w + (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, N (Sum.inl u) w) -
        (Fintype.card ι : ℚ)⁻¹ • (∑ u : ι, N (Sum.inr u) w) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [wqhBlock_apply_inr_inl, wqhBlock_apply_inr_inr, sub_mul, ite_mul, one_mul, zero_mul,
    smul_mul_assoc, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum]
  abel

private lemma wqhBlock_const_block_eq {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [Ring α] [Module ℚ α] (hne₁ : Nonempty ι₁) (hne₂ : Nonempty ι₂)
    (M : Matrix ι₁ ι₂ α) (r c : α)
    (hr : ∀ i : ι₁, (∑ j : ι₂, M i j) = r)
    (hc : ∀ j : ι₂, (∑ i : ι₁, M i j) = c) :
    let B₁ : Matrix ι₁ ι₁ α := (Fintype.card ι₁ : ℚ)⁻¹ • Matrix.of fun _ _ ↦ (1 : α)
    let B₂ : Matrix ι₂ ι₂ α := (Fintype.card ι₂ : ℚ)⁻¹ • Matrix.of fun _ _ ↦ (1 : α)
    let C : Matrix ι₁ ι₂ α := Matrix.of fun _ _ ↦ (Fintype.card ι₁ : ℚ)⁻¹ • c
    B₁ * M = C ∧ M * B₂ = C ∧ C * B₂ = C := by
  dsimp only
  have hcard₁ : (Fintype.card ι₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard₂ : (Fintype.card ι₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrc : (Fintype.card ι₁ : ℚ)⁻¹ • c = (Fintype.card ι₂ : ℚ)⁻¹ • r := by
    have htot : (Fintype.card ι₁ : ℚ) • r = (Fintype.card ι₂ : ℚ) • c := by
      calc
        (Fintype.card ι₁ : ℚ) • r
            = (Fintype.card ι₁ : ℕ) • r := Nat.cast_smul_eq_nsmul ℚ (Fintype.card ι₁) r
        _ = ∑ _i : ι₁, r := by rw [Finset.sum_const, Finset.card_univ]
        _ = ∑ i : ι₁, ∑ j : ι₂, M i j := Finset.sum_congr rfl fun i _ ↦ (hr i).symm
        _ = ∑ j : ι₂, ∑ i : ι₁, M i j := Finset.sum_comm
        _ = ∑ _j : ι₂, c := Finset.sum_congr rfl fun j _ ↦ hc j
        _ = (Fintype.card ι₂ : ℕ) • c := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card ι₂ : ℚ) • c := (Nat.cast_smul_eq_nsmul ℚ (Fintype.card ι₂) c).symm
    calc
      (Fintype.card ι₁ : ℚ)⁻¹ • c
          = ((Fintype.card ι₁ : ℚ)⁻¹ * (Fintype.card ι₂ : ℚ)⁻¹) • ((Fintype.card ι₂ : ℚ) • c) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcard₂, mul_one]
      _ = ((Fintype.card ι₂ : ℚ)⁻¹ * (Fintype.card ι₁ : ℚ)⁻¹) • ((Fintype.card ι₁ : ℚ) • r) := by
            rw [← htot, mul_comm (Fintype.card ι₁ : ℚ)⁻¹]
      _ = (Fintype.card ι₂ : ℚ)⁻¹ • r := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcard₁, mul_one]
  have hBM : ((Fintype.card ι₁ : ℚ)⁻¹ • Matrix.of fun _ _ : ι₁ ↦ (1 : α)) * M =
      Matrix.of fun _ _ ↦ (Fintype.card ι₁ : ℚ)⁻¹ • c := by
    refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply, ← Finset.smul_sum, hc j]
  have hMB : M * ((Fintype.card ι₂ : ℚ)⁻¹ • Matrix.of fun _ _ : ι₂ ↦ (1 : α)) =
      Matrix.of fun _ _ ↦ (Fintype.card ι₁ : ℚ)⁻¹ • c := by
    refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply, ← Finset.smul_sum, hr i, hrc]
  refine ⟨hBM, hMB, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, mul_smul_comm,
    mul_one, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [smul_smul, mul_inv_cancel₀ hcard₂, one_smul]

/-- **WQH block invariance lemma**: if `A₁₁, A₂₂ : Matrix ι₁ ι₂ α` share a constant row sum `r₁`
and constant column sum `c₁`, and `A₁₂, A₂₁` share a constant row sum `r₂` and constant column
sum `c₂`, then
`wqhBlock ι₁ α * fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * wqhBlock ι₂ α = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`. -/
theorem wqhBlock_mul_fromBlocks_mul_wqhBlock
    {ι₁ ι₂ α : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Ring α] [Module ℚ α] (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι₁ ι₂ α) (r₁ c₁ r₂ c₂ : α)
    (hr₁₁ : ∀ i : ι₁, (∑ j : ι₂, A₁₁ i j) = r₁) (hr₂₂ : ∀ i : ι₁, (∑ j : ι₂, A₂₂ i j) = r₁)
    (hc₁₁ : ∀ j : ι₂, (∑ i : ι₁, A₁₁ i j) = c₁) (hc₂₂ : ∀ j : ι₂, (∑ i : ι₁, A₂₂ i j) = c₁)
    (hr₁₂ : ∀ i : ι₁, (∑ j : ι₂, A₁₂ i j) = r₂) (hr₂₁ : ∀ i : ι₁, (∑ j : ι₂, A₂₁ i j) = r₂)
    (hc₁₂ : ∀ j : ι₂, (∑ i : ι₁, A₁₂ i j) = c₂) (hc₂₁ : ∀ j : ι₂, (∑ i : ι₁, A₂₁ i j) = c₂) :
    wqhBlock ι₁ α * fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * wqhBlock ι₂ α =
      fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  by_cases hne₁ : Nonempty ι₁
  · by_cases hne₂ : Nonempty ι₂
    · obtain ⟨h11L, h11R, h11C⟩ := wqhBlock_const_block_eq hne₁ hne₂ A₁₁ r₁ c₁ hr₁₁ hc₁₁
      obtain ⟨h22L, h22R, _⟩ := wqhBlock_const_block_eq hne₁ hne₂ A₂₂ r₁ c₁ hr₂₂ hc₂₂
      obtain ⟨h12L, h12R, h12C⟩ := wqhBlock_const_block_eq hne₁ hne₂ A₁₂ r₂ c₂ hr₁₂ hc₁₂
      obtain ⟨h21L, h21R, _⟩ := wqhBlock_const_block_eq hne₁ hne₂ A₂₁ r₂ c₂ hr₂₁ hc₂₁
      rw [wqhBlock_def, wqhBlock_def, fromBlocks_multiply, fromBlocks_multiply]
      congr 1 <;>
        · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
            Matrix.one_mul, Matrix.mul_one,
            h11L, h11R, h11C, h22L, h22R, h12L, h12R, h12C, h21L, h21R]; abel
    · exact Matrix.ext fun _ j ↦ by rcases j with j | j <;> exact (hne₂ ⟨j⟩).elim
  · exact Matrix.ext fun i _ ↦ by rcases i with i | i <;> exact (hne₁ ⟨i⟩).elim

/-- **WQH block invariance lemma** formulated for an arbitrary block matrix
`A : Matrix (ι₁ ⊕ ι₁) (ι₂ ⊕ ι₂) α` in terms of `toBlocks₁₁`, `toBlocks₁₂`, `toBlocks₂₁`,
and `toBlocks₂₂`. -/
theorem wqhBlock_mul_conj_eq
    {ι₁ ι₂ α : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Ring α] [Module ℚ α] (A : Matrix (ι₁ ⊕ ι₁) (ι₂ ⊕ ι₂) α) (r₁ c₁ r₂ c₂ : α)
    (hr₁₁ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₁₁ i j) = r₁)
    (hr₂₂ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₂₂ i j) = r₁)
    (hc₁₁ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₁₁ i j) = c₁)
    (hc₂₂ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₂₂ i j) = c₁)
    (hr₁₂ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₁₂ i j) = r₂)
    (hr₂₁ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₂₁ i j) = r₂)
    (hc₁₂ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₁₂ i j) = c₂)
    (hc₂₁ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₂₁ i j) = c₂) :
    wqhBlock ι₁ α * A * wqhBlock ι₂ α = A := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [wqhBlock_mul_fromBlocks_mul_wqhBlock A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
    r₁ c₁ r₂ c₂ hr₁₁ hr₂₂ hc₁₁ hc₂₂ hr₁₂ hr₂₁ hc₁₂ hc₂₁, fromBlocks_toBlocks]

end WQHBlock

end Matrix

/-! ### 5. Non-Vacuity and Separation Witnesses -/

namespace SimpleGraph

namespace GainGraph

section Witnesses

/-- Non-trivial switching-isomorphic witness on `K₃` with nonabelian group `Equiv.Perm (Fin 3)`:
switching the trivial gain graph by `f = ![1, Equiv.swap 0 1, Equiv.swap 1 2]` produces a
strictly distinct gain graph `Γ₂ ≠ Γ₁` that is switching isomorphic and hence `G`-cospectral to
`Γ₁`. -/
theorem switchingIso_witness_fin_three :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let Γ₁ : GainGraph (Fin 3) (Equiv.Perm (Fin 3)) := trivial K₃
    let f : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, Equiv.swap 1 2]
    let Γ₂ : GainGraph (Fin 3) (Equiv.Perm (Fin 3)) := Γ₁.switch f
    Γ₂ ≠ Γ₁ ∧ Γ₁.AreSwitchingIso Γ₂ ∧ Γ₁.AreGCospectral Γ₂ := by
  classical
  intro K₃ Γ₁ f Γ₂
  refine ⟨?_, Γ₁.areSwitchingIso_switch f, Γ₁.areGCospectral_switch f⟩
  intro heq
  have hadj : K₃.Adj 0 1 := by decide
  have hgain : (Γ₁.switch f).gain ⟨(0, 1), hadj⟩ = Γ₁.gain ⟨(0, 1), hadj⟩ :=
    gain_eq_of_eq heq ⟨(0, 1), hadj⟩
  have hsg : (Γ₁.switch f).gain ⟨(0, 1), (hadj : (Γ₁.switch f).graph.Adj 0 1)⟩ =
      (f 0)⁻¹ * Γ₁.gain ⟨(0, 1), hadj⟩ * f 1 :=
    Γ₁.switch_gain f ⟨(0, 1), hadj⟩
  have ht : Γ₁.gain ⟨(0, 1), hadj⟩ = 1 := rfl
  rw [hsg, ht] at hgain
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, mul_one] at hgain
  have h0 := Equiv.Perm.ext_iff.mp hgain 0
  simp at h0

/-- Gain-inversion check for the transposition witness on `K₃`. -/
theorem swap01_gain_symm (d : (⊤ : SimpleGraph (Fin 3)).Dart) :
    (if (d.symm.fst = 0 ∧ d.symm.snd = 1) ∨ (d.symm.fst = 1 ∧ d.symm.snd = 0)
      then Equiv.swap (0 : Fin 3) 1 else 1) =
    (if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 0)
      then Equiv.swap (0 : Fin 3) 1 else 1)⁻¹ := by
  have hsymm : ((d.symm.fst = 0 ∧ d.symm.snd = 1) ∨ (d.symm.fst = 1 ∧ d.symm.snd = 0)) ↔
      ((d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 0)) := by
    simp [and_comm, or_comm]
  simp only [hsymm]
  split_ifs <;> simp [Equiv.swap_inv]

/-- Separation witness on `K₃` with `Equiv.Perm (Fin 3)`: assigning `Equiv.swap 0 1` to edge
`{0, 1}` and `1` to `{0, 2}, {1, 2}` yields a gain graph `Γ'` on the same underlying graph `K₃`
that is not `G`-cospectral (and hence not switching isomorphic) to `GainGraph.trivial K₃`. -/
theorem not_areGCospectral_fin_three :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let Γ₁ : GainGraph (Fin 3) (Equiv.Perm (Fin 3)) := trivial K₃
    let Γ' : GainGraph (Fin 3) (Equiv.Perm (Fin 3)) :=
      ⟨K₃, fun d ↦ if (d.fst = 0 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 0)
        then Equiv.swap (0 : Fin 3) 1 else 1, swap01_gain_symm⟩
    ¬ Γ₁.AreGCospectral Γ' ∧ ¬ Γ₁.AreSwitchingIso Γ' := by
  classical
  intro K₃ Γ₁ Γ'
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hnc : ¬ Γ₁.AreGCospectral Γ' := by
    intro hgc
    have h3 := (areGCospectral_iff_walkGain Γ₁ Γ').mp hgc |>.2 3 (by decide)
    let ev : (ConjClasses (Equiv.Perm (Fin 3)) →₀ ℕ) →+ ℕ :=
      ⟨⟨fun f ↦ f (ConjClasses.mk σ), rfl⟩, fun _ _ ↦ rfl⟩
    have hcoeff := congrArg ev h3
    have h01 : Γ'.graph.Adj 0 1 := show (0 : Fin 3) ≠ 1 by simp
    have h12 : Γ'.graph.Adj 1 2 := show (1 : Fin 3) ≠ 2 by simp
    have h20 : Γ'.graph.Adj 2 0 := show (2 : Fin 3) ≠ 0 by simp
    let w : Γ'.graph.Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
    have hw_mem : w ∈ Γ'.graph.finsetWalkLength 3 0 0 := mem_finsetWalkLength_iff.mpr rfl
    have hw_gain : Γ'.walkGain w = σ := by
      have hd1 : Γ'.gain ⟨(0, 1), h01⟩ = σ := by simp [Γ', σ]
      have hd2 : Γ'.gain ⟨(1, 2), h12⟩ = 1 := by simp [Γ']
      have hd3 : Γ'.gain ⟨(2, 0), h20⟩ = 1 := by simp [Γ']
      change Γ'.gain ⟨(0, 1), h01⟩ *
          (Γ'.gain ⟨(1, 2), h12⟩ * (Γ'.gain ⟨(2, 0), h20⟩ * 1)) = σ
      rw [hd1, hd2, hd3, mul_one, mul_one, mul_one]
    have hpos : 0 < ev (∑ u : Fin 3, ∑ p ∈ Γ'.graph.finsetWalkLength 3 u u,
        Finsupp.single (ConjClasses.mk (Γ'.walkGain p)) (1 : ℕ)) := by
      simp only [map_sum]
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ 0, ?_⟩
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, hw_mem, ?_⟩
      change 0 < (Finsupp.single (ConjClasses.mk (Γ'.walkGain w)) (1 : ℕ)) (ConjClasses.mk σ)
      simp [hw_gain]
    have hzero : ev (∑ u : Fin 3, ∑ p ∈ Γ₁.graph.finsetWalkLength 3 u u,
        Finsupp.single (ConjClasses.mk (Γ₁.walkGain p)) (1 : ℕ)) = 0 := by
      simp only [map_sum]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      have ht : Γ₁.walkGain p = 1 := walkGain_trivial K₃ p
      change (Finsupp.single (ConjClasses.mk (Γ₁.walkGain p)) (1 : ℕ)) (ConjClasses.mk σ) = 0
      rw [ht, Finsupp.single_apply, ite_eq_right_iff.mpr]
      intro hmk
      have h1 : σ = 1 := isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
      have h0 := Equiv.Perm.ext_iff.mp h1 0
      simp [σ] at h0
    rw [hzero] at hcoeff
    omega
  exact ⟨hnc, fun hsw ↦ hnc hsw.areGCospectral⟩

end Witnesses

end GainGraph

end SimpleGraph

namespace Matrix

/-- Non-vacuity witness for `Matrix.wqhBlock_mul_conj_eq`: explicit non-identity WQH block
`wqhBlock (Fin 2) ℂ ≠ 1` and explicit non-trivial `4 × 4` complex block matrix
`A = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` with `A₁₁ ≠ A₂₂`, `A₁₂ ≠ A₂₁`, `A₁₂ ≠ 0`, and
`wqhBlock (Fin 2) ℂ * A * wqhBlock (Fin 2) ℂ = A`. -/
theorem wqhBlock_mul_conj_eq_witness :
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 1]
    let A₂₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let A₁₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 2; 2, 1]
    let A₂₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), 1; 1, 2]
    let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
    wqhBlock (Fin 2) ℂ ≠ 1 ∧ A₁₁ ≠ A₂₂ ∧ A₁₂ ≠ A₂₁ ∧ A₁₂ ≠ 0 ∧
      wqhBlock (Fin 2) ℂ * A * wqhBlock (Fin 2) ℂ = A := by
  intro A₁₁ A₂₂ A₁₂ A₂₁ A
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    have h00 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ ↦
      M (Sum.inl 0) (Sum.inr 0)) h1
    simp only [wqhBlock_apply_inl_inr, Fintype.card_fin, Nat.cast_ofNat,
      one_apply_ne Sum.inl_ne_inr] at h00
    norm_num at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    norm_num [A₁₁, A₂₂] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    norm_num [A₁₂, A₂₁] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    norm_num [A₁₂] at h00
  · refine wqhBlock_mul_fromBlocks_mul_wqhBlock A₁₁ A₁₂ A₂₁ A₂₂ 1 1 3 3
      (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
      (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    all_goals first
      | (fin_cases i <;> simp [A₁₁, A₂₂, A₁₂, A₂₁] <;> norm_num)
      | (fin_cases j <;> simp [A₁₁, A₂₂, A₁₂, A₂₁] <;> norm_num)

end Matrix
