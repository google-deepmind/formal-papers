module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.HypergraphRegularity.RobustExpanderAbsorb
import PaperLib.Combinatorics.HypergraphRegularity.DiracTightCycle
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tight Hypergraph Hamiltonicity and Robust Out-Expander Hamiltonicity

This module formalizes tight Hamilton cycles/paths in `k`-uniform hypergraphs, robust
out-expanders and directed Hamilton cycles/paths in finite digraphs, the Rödl–Ruciński–Szemerédi
Dirac Tight Hamiltonicity Theorem (proved under standard Lean axioms via `DiracTightCycle`), the
Kühn–Osthus–Treglown Robust Out-Expander Hamiltonicity Theorem (pure-proof in Lean with standard
axioms via
absorbing and directed regularity) in the true parameter hierarchy `1 / N₁ ≪ ν ≤ τ ≪ η`,
their standard consequences, and base cases under standard Lean axioms and sharpness
counterexamples.

## Main declarations

* `TauCeti.UniformHypergraph.HasTightHamiltonCycle`, `HasTightHamiltonPath`,
  `Iso.hasTightHamiltonCycle_iff`, `HasTightHamiltonCycle.hasTightHamiltonPath`
* `TauCeti.UniformHypergraph.dirac_tight_hamilton_cycle`: Rödl–Ruciński–Szemerédi Dirac Tight
  Hamiltonicity Theorem (under standard Lean axioms).
* `TauCeti.UniformHypergraph.dirac_tight_hamilton_cycle_three`, `dirac_tight_hamilton_path`:
  `k = 3` pair-codegree and tight-path corollaries (under standard Lean axioms).
* `TauCeti.UniformHypergraph.hasTightHamiltonCycle_complete`, `hasTightHamiltonCycle_two_of_dirac`,
  `exists_nontrivial_hasTightHamiltonCycle_and_not`,
  `exists_nontrivial_hasTightHamiltonPath_and_not`, `not_dirac_tight_hamilton_cycle_below_half`:
  base cases under standard Lean axioms, witnesses, and parity-split sharpness.
* `Digraph.robustOutNeighborhood`, `Digraph.IsRobustOutExpander`,
  `Digraph.not_isRobustOutExpander_of_lt`, `Digraph.HasDirectedHamiltonCycle`,
  `Digraph.HasDirectedHamiltonPath`, `Digraph.HasDirectedHamiltonCycle.isStronglyConnected`
* `Digraph.robust_out_expander_hamilton_cycle`: Kühn–Osthus–Treglown Robust Out-Expander
  Hamiltonicity Theorem (theorem under standard Lean axioms).
* `Digraph.robust_out_expander_hamilton_path`, `Digraph.robust_out_expander_strongly_connected`:
  Hamilton-path and strong-connectivity corollaries (theorems under standard Lean axioms).
* `Digraph.isRobustOutExpander_top_loopless`, `Digraph.hasDirectedHamiltonCycle_top_loopless`,
  `Digraph.hasDirectedHamiltonPath_top_loopless_fin4`,
  `Digraph.not_hasDirectedHamiltonPath_bot_fin4`, `Digraph.directedCycle`,
  `Digraph.hasDirectedHamiltonCycle_cycle`, `Digraph.not_hamilton_of_disjoint_cliques`,
  `Digraph.not_hamilton_of_zero_inDegree`, `Digraph.not_hamilton_of_tau_gt_eta`: proved in Lean with
  standard axioms, base
  cases, witnesses, and sharpness counterexamples.
-/

public section

open Finset

private lemma card_pos_of_zmod_equiv {V : Type*} [Fintype V]
    (ψ : ZMod (Fintype.card V) ≃ V) : 0 < Fintype.card V := by
  by_contra h
  have hfin : Finite (ZMod (Fintype.card V)) := Finite.of_equiv V ψ.symm
  rw [show Fintype.card V = 0 by omega] at hfin
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfin

private lemma val_finEquiv {n : ℕ} [NeZero n] (x : Fin n) : (ZMod.finEquiv n x).val = x.val := by
  cases n with | zero => exact (NeZero.ne 0 rfl).elim | succ _ => rfl

private lemma val_finEquiv_symm {n : ℕ} [NeZero n] (t : ZMod n) :
    ((ZMod.finEquiv n).symm t).val = t.val := by
  cases n with | zero => exact (NeZero.ne 0 rfl).elim | succ _ => rfl

private lemma card_filter_val_lt {n m : ℕ} (hmn : m ≤ n) :
    #(univ.filter fun x : Fin n ↦ x.val < m) = m := by
  have hbij : #(univ.filter fun x : Fin n ↦ x.val < m) = #(univ : Finset (Fin m)) :=
    card_bij (fun x hx ↦ ⟨x.val, (mem_filter.mp hx).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun y _ ↦ ⟨⟨y.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, y.isLt⟩, rfl⟩)
  rw [hbij, card_univ, Fintype.card_fin]

private lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (S : Finset α) (v : α) :
    #S ≤ #(S.erase v) + 1 := by
  by_cases hv : v ∈ S <;> [rw [card_erase_of_mem hv]; rw [erase_eq_of_notMem hv]] <;> omega

private lemma cast_card_le_erase_add_one {α : Type*} [DecidableEq α] (S : Finset α) (v : α) :
    (#S : ℝ) ≤ (#(S.erase v) : ℝ) + 1 := by exact_mod_cast card_le_card_erase_add_one S v

private lemma card_sub_le_card_sdiff {α : Type*} [DecidableEq α] (S T : Finset α) :
    #S - #T ≤ #(S \ T) := by
  have := card_sdiff_add_card_inter S T
  have := card_le_card (inter_subset_right (s₁ := S) (s₂ := T)); omega

namespace TauCeti.UniformHypergraph

/-! ### Section 1: Tight Hamilton Cycles and Paths in Uniform Hypergraphs -/

section TightHamilton

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A `k`-uniform hypergraph `H` on a finite vertex type `V` contains a **tight Hamilton cycle** if
there exists a cyclic ordering `ψ : ZMod (Fintype.card V) ≃ V` such that every `k` consecutive
vertices `{ψ t, ψ (t + 1), ..., ψ (t + k - 1)}` form an edge of `H`. -/
def HasTightHamiltonCycle (H : UniformHypergraph k V) : Prop :=
  ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V),
    (univ : Finset (Fin k)).image (fun j : Fin k ↦ ψ (t + (j.val : ZMod (Fintype.card V))))
      ∈ H.edges

/-- Definitional unfolding of `TauCeti.UniformHypergraph.HasTightHamiltonCycle`. -/
lemma hasTightHamiltonCycle_def (H : UniformHypergraph k V) :
    H.HasTightHamiltonCycle =
      ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V),
        (univ : Finset (Fin k)).image (fun j : Fin k ↦ ψ (t + (j.val : ZMod (Fintype.card V))))
          ∈ H.edges := by rfl

/-- Characterization of `TauCeti.UniformHypergraph.HasTightHamiltonCycle`. -/
@[simp, grind =] theorem hasTightHamiltonCycle_iff {H : UniformHypergraph k V} :
    H.HasTightHamiltonCycle ↔
      ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V),
        (univ : Finset (Fin k)).image (fun j : Fin k ↦ ψ (t + (j.val : ZMod (Fintype.card V))))
          ∈ H.edges := Iff.rfl

/-- A `k`-uniform hypergraph `H` on a finite vertex type `V` contains a **tight Hamilton path** if
`k ≤ Fintype.card V` and there exists a linear ordering `ψ : Fin (Fintype.card V) ≃ V` such that
every `k` consecutive vertices form an edge of `H`. -/
def HasTightHamiltonPath (H : UniformHypergraph k V) : Prop :=
  k ≤ Fintype.card V ∧ ∃ ψ : Fin (Fintype.card V) ≃ V,
    ∀ (i : ℕ) (hi : i + k ≤ Fintype.card V),
      (univ : Finset (Fin k)).image
        (fun j : Fin k ↦ ψ ⟨i + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi⟩)
        ∈ H.edges

/-- Definitional unfolding of `TauCeti.UniformHypergraph.HasTightHamiltonPath`. -/
lemma hasTightHamiltonPath_def (H : UniformHypergraph k V) :
    H.HasTightHamiltonPath =
      (k ≤ Fintype.card V ∧ ∃ ψ : Fin (Fintype.card V) ≃ V,
        ∀ (i : ℕ) (hi : i + k ≤ Fintype.card V),
          (univ : Finset (Fin k)).image
            (fun j : Fin k ↦ ψ ⟨i + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi⟩)
            ∈ H.edges) := by rfl

/-- Characterization of `TauCeti.UniformHypergraph.HasTightHamiltonPath`. -/
@[simp, grind =] theorem hasTightHamiltonPath_iff {H : UniformHypergraph k V} :
    H.HasTightHamiltonPath ↔
      k ≤ Fintype.card V ∧ ∃ ψ : Fin (Fintype.card V) ≃ V,
        ∀ (i : ℕ) (hi : i + k ≤ Fintype.card V),
          (univ : Finset (Fin k)).image
            (fun j : Fin k ↦ ψ ⟨i + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi⟩)
            ∈ H.edges := Iff.rfl

/-- Tight Hamiltonicity is monotone under adding hyperedges. -/
theorem HasTightHamiltonCycle.mono {H₁ H₂ : UniformHypergraph k V}
    (hsub : H₁.edges ⊆ H₂.edges) (h : H₁.HasTightHamiltonCycle) :
    H₂.HasTightHamiltonCycle := let ⟨ψ, hψ⟩ := h; ⟨ψ, fun t ↦ hsub (hψ t)⟩

/-- Any `k`-uniform hypergraph containing a tight Hamilton cycle satisfies `k ≤ Fintype.card V`. -/
theorem HasTightHamiltonCycle.le_card {H : UniformHypergraph k V}
    (h : H.HasTightHamiltonCycle) : k ≤ Fintype.card V := by
  obtain ⟨ψ, hψ⟩ := h
  exact (H.edge_card _ (hψ 0)).symm.trans_le ((card_le_univ _).trans_eq card_univ)

/-- Every `k`-uniform hypergraph containing a tight Hamilton cycle contains a tight Hamilton
path. -/
theorem HasTightHamiltonCycle.hasTightHamiltonPath {H : UniformHypergraph k V}
    (h : H.HasTightHamiltonCycle) : H.HasTightHamiltonPath := by
  refine ⟨h.le_card, ?_⟩
  obtain ⟨ψ, hψ⟩ := h
  have : NeZero (Fintype.card V) := ⟨(card_pos_of_zmod_equiv ψ).ne'⟩
  let φ : Fin (Fintype.card V) ≃ V := (ZMod.finEquiv (Fintype.card V)).toEquiv.trans ψ
  refine ⟨φ, fun i hi ↦ ?_⟩
  have hfun :
      (fun j : Fin k ↦ φ ⟨i + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi⟩) =
        (fun j : Fin k ↦ ψ ((i : ZMod (Fintype.card V)) + (j.val : ZMod (Fintype.card V)))) := by
    funext j; simp only [φ, Equiv.trans_apply]; congr 1; apply ZMod.val_injective
    have hlt : i + j.val < Fintype.card V := lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi
    change (ZMod.finEquiv (Fintype.card V) ⟨i + j.val, hlt⟩).val = _
    rw [val_finEquiv, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
  rw [hfun]; exact hψ (i : ZMod (Fintype.card V))

private lemma hasTightHamiltonCycle_of_iso {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H)
    (hF : F.HasTightHamiltonCycle) : H.HasTightHamiltonCycle := by
  obtain ⟨ψ, hψ⟩ := hF
  have aux : ∀ (n m : ℕ), n = m → ∀ (e : ZMod n ≃ U),
      (∀ t : ZMod n,
        (univ : Finset (Fin k)).image (fun j : Fin k ↦ e (t + (j.val : ZMod n))) ∈ F.edges) →
      ∃ e' : ZMod m ≃ V, ∀ t : ZMod m,
        (univ : Finset (Fin k)).image (fun j : Fin k ↦ e' (t + (j.val : ZMod m))) ∈ H.edges := by
    rintro n _ rfl e he; refine ⟨e.trans φ.toEquiv, fun t ↦ ?_⟩
    rw [show (univ : Finset (Fin k)).image
          (fun j : Fin k ↦ (e.trans φ.toEquiv) (t + (j.val : ZMod n))) =
        ((univ : Finset (Fin k)).image (fun j : Fin k ↦ e (t + (j.val : ZMod n)))).image φ from
      by rw [image_image]; rfl]
    exact (φ.mem_edges_image_iff (F.edge_card _ (he t))).mp (he t)
  exact aux (Fintype.card U) (Fintype.card V) (Fintype.card_congr φ.toEquiv) ψ hψ

/-- Hypergraph isomorphisms preserve and reflect the existence of a tight Hamilton cycle. -/
theorem Iso.hasTightHamiltonCycle_iff {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    F.HasTightHamiltonCycle ↔ H.HasTightHamiltonCycle :=
  ⟨hasTightHamiltonCycle_of_iso φ, hasTightHamiltonCycle_of_iso φ.symm⟩

end TightHamilton

/-! ### Section 2: Rödl–Ruciński–Szemerédi Dirac Tight Hamiltonicity -/

/-- **Rödl–Ruciński–Szemerédi Dirac Tight Hamiltonicity Theorem** (J. Combin. Theory Ser. A 113
(2006), 1245–1267; Adv. Math. 219 (2008), 1126–1154; J. Combin. Theory Ser. A 118 (2011),
1007–1025): for every uniformity `k ≥ 3` and excess `γ > 0`, there exists `N₀ ≥ k` such that every
`k`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ Fintype.card V` whose every
`(k - 1)`-element subset `σ` satisfies `(1 / 2 + γ) * Fintype.card V ≤ H.codegree σ` contains a
tight Hamilton cycle. -/
theorem dirac_tight_hamilton_cycle.{u} {k : ℕ} (hk : 3 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, k ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ σ : Finset V, #σ = k - 1 →
          (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) →
        H.HasTightHamiltonCycle :=
  exists_tight_hamilton_cycle_of_dirac.{u} hk hγ

/-- Specialization of the Rödl–Ruciński–Szemerédi Dirac Tight Hamiltonicity Theorem to `3`-uniform
hypergraphs in pair-codegree form: for every `γ > 0`, there exists `N₀ ≥ 3` such that every
`3`-uniform hypergraph on `|V| ≥ N₀` vertices with `H.codegree {u, v} ≥ (1 / 2 + γ) * |V|` for all
distinct `u ≠ v` contains a tight Hamilton cycle. -/
theorem dirac_tight_hamilton_cycle_three.{u} {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
        N₀ ≤ Fintype.card V →
        (∀ u v : V, u ≠ v →
          (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree {u, v} : ℝ)) →
        H.HasTightHamiltonCycle := by
  obtain ⟨N₀, hN₀, hrrs⟩ := dirac_tight_hamilton_cycle.{u} (k := 3) (by omega) hγ
  refine ⟨N₀, hN₀, fun {V} _ _ H hcard hpair ↦ hrrs H hcard fun σ hσ ↦ ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hσ
  exact hpair u v huv

/-- Tight Hamilton path corollary of the Rödl–Ruciński–Szemerédi Dirac Tight Hamiltonicity Theorem:
under the same minimum `(k - 1)`-codegree threshold `(1 / 2 + γ) * |V|`, `H` contains a tight
Hamilton path. -/
theorem dirac_tight_hamilton_path.{u} {k : ℕ} (hk : 3 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, k ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ σ : Finset V, #σ = k - 1 →
          (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) →
        H.HasTightHamiltonPath := by
  obtain ⟨N₀, hN₀, hrrs⟩ := dirac_tight_hamilton_cycle.{u} hk hγ
  exact ⟨N₀, hN₀, fun H hcard hdeg ↦ (hrrs H hcard hdeg).hasTightHamiltonPath⟩

/-! ### Section 3: standard Lean axioms Tight Hamiltonicity Base Cases and Sharpness -/

section TightHamiltonBaseAndSharpness

/-- Every complete `k`-uniform hypergraph on a nonempty finite vertex type `V` with
`k ≤ Fintype.card V` contains a tight Hamilton cycle. -/
theorem hasTightHamiltonCycle_complete {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hpos : 0 < Fintype.card V) (hkV : k ≤ Fintype.card V) :
    (complete k V).HasTightHamiltonCycle := by
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  let ψ : ZMod (Fintype.card V) ≃ V :=
    (ZMod.finEquiv (Fintype.card V)).symm.toEquiv.trans (Fintype.equivFin V).symm
  refine ⟨ψ, fun t ↦ mem_edges_complete.mpr ?_⟩
  rw [card_image_of_injective _ ?_, card_univ, Fintype.card_fin]
  intro a b hab
  have hval := congrArg ZMod.val (add_left_cancel (ψ.injective hab))
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.isLt hkV),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt hkV)] at hval
  exact Fin.ext hval

/-- **Dirac base case (`k = 2`)**: every `2`-uniform hypergraph `H` on a finite vertex type `V`
with `3 ≤ Fintype.card V` whose every singleton has codegree at least `(1 / 2) * Fintype.card V`
contains a tight Hamilton cycle (proved unconditionally under standard Lean axioms via
`SimpleGraph.isHamiltonian_of_dirac`). -/
theorem hasTightHamiltonCycle_two_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ σ : Finset V, #σ = 1 → (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) :
    H.HasTightHamiltonCycle := by
  classical
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ {u, v} ∈ H.edges
      symm := ⟨fun _ _ h ↦ by rwa [pair_comm]⟩
      loopless := ⟨fun u h ↦ by have hc := H.edge_card {u, u} h; simp at hc⟩ }
  have hdeg_eq : ∀ v : V, G.degree v = H.codegree {v} := fun v ↦ by
    rw [SimpleGraph.degree, codegree_def]
    refine card_bij (fun w _ ↦ ({v, w} : Finset V))
      (fun w hw ↦ mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mp hw,
        singleton_subset_iff.mpr (mem_insert_self v {w})⟩)
      (fun w₁ hw₁ w₂ _ hEq ↦ by
        have hne₁ : v ≠ w₁ := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w₁).mp hw₁)
        have hmem : w₁ ∈ ({v, w₂} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self w₁)
        exact mem_singleton.mp ((mem_insert.mp hmem).resolve_left hne₁.symm))
      fun e he ↦ by
        rcases mem_filter.mp he with ⟨heH, hvsub⟩
        have hv : v ∈ e := singleton_subset_iff.mp hvsub
        obtain ⟨w, hw⟩ := card_eq_one.mp (by rw [card_erase_of_mem hv, H.edge_card e heH])
        have he_eq : e = {v, w} := by rw [← insert_erase hv, hw]
        refine ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr ?_, he_eq.symm⟩
        change {v, w} ∈ H.edges; exact he_eq ▸ heH
  have hG_ham : G.IsHamiltonian := SimpleGraph.isHamiltonian_of_dirac hn fun v ↦ by
    have h1 := hdeg {v} (card_singleton v); rw [← hdeg_eq v] at h1
    exact_mod_cast (show (Fintype.card V : ℝ) ≤ (2 * G.degree v : ℕ) by push_cast; linarith)
  obtain ⟨f⟩ := (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn).mp hG_ham
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let eZ : ZMod (Fintype.card V) ≃+* Fin (Fintype.card V) := (ZMod.finEquiv (Fintype.card V)).symm
  let ψ : ZMod (Fintype.card V) ≃ V := eZ.toEquiv.trans (Equiv.ofBijective f hbij)
  refine ⟨ψ, fun t ↦ ?_⟩
  have hadj_cyc : (SimpleGraph.cycleGraph (Fintype.card V)).Adj (eZ t) (eZ (t + 1)) := by
    rw [SimpleGraph.cycleGraph_adj']; right
    rw [map_add, map_one, add_sub_cancel_left]
    have h1 : (1 : Fin (Fintype.card V)).val = (1 : ZMod (Fintype.card V)).val := by
      rw [← val_finEquiv (1 : Fin (Fintype.card V)), map_one]
    rw [h1, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have himg :
      (univ : Finset (Fin 2)).image (fun j : Fin 2 ↦ ψ (t + (j.val : ZMod (Fintype.card V)))) =
        {ψ t, ψ (t + 1)} := by ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [himg]; exact f.toHom.map_rel hadj_cyc

/-- Non-vacuity and non-tautology witness on `Fin 4`: `complete 3 (Fin 4)` admits a tight Hamilton
cycle, whereas `empty 3 (Fin 4)` does not. -/
theorem exists_nontrivial_hasTightHamiltonCycle_and_not :
    ∃ H₁ H₂ : UniformHypergraph 3 (Fin 4),
      H₁.HasTightHamiltonCycle ∧ ¬ H₂.HasTightHamiltonCycle := by
  refine ⟨complete 3 (Fin 4), empty 3 (Fin 4),
    hasTightHamiltonCycle_complete (by simp) (by simp), ?_⟩
  rintro ⟨ψ, hψ⟩; have h0 := hψ 0; simp at h0

/-- Non-vacuity and non-tautology witness on `Fin 4`: `complete 3 (Fin 4)` admits a tight Hamilton
path, whereas `empty 3 (Fin 4)` does not. -/
theorem exists_nontrivial_hasTightHamiltonPath_and_not :
    ∃ H₁ H₂ : UniformHypergraph 3 (Fin 4),
      H₁.HasTightHamiltonPath ∧ ¬ H₂.HasTightHamiltonPath := by
  refine ⟨complete 3 (Fin 4), empty 3 (Fin 4),
    (hasTightHamiltonCycle_complete (by simp) (by simp)).hasTightHamiltonPath, ?_⟩
  rintro ⟨_, ψ, hψ⟩; have h0 := hψ 0 (by simp); simp at h0

private lemma card_le_codegree_of_insert_mem {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {S σ : Finset V}
    (hmem : ∀ x ∈ S \ σ, insert x σ ∈ H.edges) : #(S \ σ) ≤ H.codegree σ := by
  rw [codegree_def]
  refine card_le_card_of_injOn (fun x ↦ insert x σ)
    (fun x hx ↦ mem_coe.mpr (mem_filter.mpr ⟨hmem x (mem_coe.mp hx), subset_insert x σ⟩))
    fun x₁ hx₁ x₂ _ hEq ↦ ?_
  dsimp only at hEq
  exact (mem_insert.mp (hEq ▸ mem_insert_self x₁ σ)).resolve_right (mem_sdiff.mp (mem_coe.mp hx₁)).2

/-- **Parity-split sharpness of the `1 / 2` codegree threshold**: for every `k ≥ 1`, every
threshold `c < 1 / 2`, and every lower bound `N₀ : ℕ`, there exist `n ≥ N₀` (with `k ≤ n`) and a
`k`-uniform hypergraph `H` on `Fin n` whose every `(k - 1)`-element subset has codegree at least
`c * n`, yet `H` contains no tight Hamilton cycle. -/
theorem not_dirac_tight_hamilton_cycle_below_half {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : c < 1 / 2) (N₀ : ℕ) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      N₀ ≤ n ∧ k ≤ n ∧
      (∀ σ : Finset (Fin n), #σ = k - 1 → c * (n : ℝ) ≤ (H.codegree σ : ℝ)) ∧
      ¬ H.HasTightHamiltonCycle := by
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((k + |c| + 1) / (1 / 2 - c))
  let q : ℕ := max q₀ (max N₀ k)
  have hq_ge : (k + |c| + 1) / (1 / 2 - c) < (q : ℝ) :=
    hq₀.trans_le (by exact_mod_cast le_max_left q₀ (max N₀ k))
  have hq_N₀ : N₀ ≤ q := (le_max_left N₀ k).trans (le_max_right q₀ (max N₀ k))
  have hq_k : k ≤ q := (le_max_right N₀ k).trans (le_max_right q₀ (max N₀ k))
  let n : ℕ := 4 * q + 1
  let A : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < 2 * q
  let B : Finset (Fin n) := univ \ A
  have hcardA : #A = 2 * q := card_filter_val_lt (by omega)
  have hcardB : #B = 2 * q + 1 := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hcardA]; omega
  let H : UniformHypergraph k (Fin n) :=
    { edges := (univ.powersetCard k).filter fun e ↦ #(e ∩ A) % 2 = 1
      edge_card := fun e he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }
  refine ⟨n, H, by omega, by omega, ?_, ?_⟩
  · intro σ hσ
    have hcod_lb : 2 * q - (k - 1) ≤ H.codegree σ := by
      by_cases hpar : #(σ ∩ A) % 2 = 0
      · refine ((by have := card_sub_le_card_sdiff A σ; omega) :
            2 * q - (k - 1) ≤ #(A \ σ)).trans (card_le_codegree_of_insert_mem fun x hx ↦ ?_)
        rcases mem_sdiff.mp hx with ⟨hxA, hxσ⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, by rw [card_insert_of_notMem hxσ, hσ]; omega⟩, ?_⟩
        rw [insert_inter_of_mem hxA, card_insert_of_notMem (fun hm ↦ hxσ (mem_inter.mp hm).1)]
        omega
      · refine ((by have := card_sub_le_card_sdiff B σ; omega) :
            2 * q - (k - 1) ≤ #(B \ σ)).trans (card_le_codegree_of_insert_mem fun x hx ↦ ?_)
        rcases mem_sdiff.mp hx with ⟨hxB, hxσ⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, by rw [card_insert_of_notMem hxσ, hσ]; omega⟩, ?_⟩
        rw [insert_inter_of_notMem (mem_sdiff.mp hxB).2]; omega
    have hcod_r : ((2 * q - (k - 1) : ℕ) : ℝ) ≤ (H.codegree σ : ℝ) := by exact_mod_cast hcod_lb
    rw [Nat.cast_sub (by omega)] at hcod_r
    have hgap : (k : ℝ) + |c| + 1 < (q : ℝ) * (1 / 2 - c) := (div_lt_iff₀ (by linarith)).mp hq_ge
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hn_r : (n : ℝ) = 4 * (q : ℝ) + 1 := by simp only [n]; push_cast; ring
    push_cast at hcod_r; nlinarith [le_abs_self c, Nat.cast_nonneg (α := ℝ) q]
  · rintro ⟨ψ, hψ⟩
    have hn_card : Fintype.card (Fin n) = n := Fintype.card_fin n
    have : NeZero (Fintype.card (Fin n)) := ⟨by rw [hn_card]; omega⟩
    let W : ZMod (Fintype.card (Fin n)) → Finset (Fin n) := fun t ↦
      (univ : Finset (Fin k)).image (fun j : Fin k ↦ ψ (t + (j.val : ZMod (Fintype.card (Fin n)))))
    have hW_inter : ∀ t, #(W t ∩ A) =
        ∑ j : Fin k, if ψ (t + (j.val : ZMod (Fintype.card (Fin n)))) ∈ A then 1 else 0 := by
      intro t; rw [← sum_filter, ← card_eq_sum_ones]; symm
      have hinjOn := card_image_iff.mp ((by simp : #(univ : Finset (Fin k)) = k).symm ▸
        H.edge_card (W t) (hψ t))
      refine card_bij (fun j _ ↦ ψ (t + (j.val : ZMod (Fintype.card (Fin n)))))
        (fun j hj ↦ mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j), (mem_filter.mp hj).2⟩)
        (fun a _ b _ hab ↦ hinjOn (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab)
        fun x hx ↦ ?_
      rcases mem_inter.mp hx with ⟨hxW, hxA⟩; rcases mem_image.mp hxW with ⟨j, _, rfl⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, hxA⟩, rfl⟩
    have hsum_even : (∑ t : ZMod (Fintype.card (Fin n)), #(W t ∩ A)) % 2 = 0 := by
      have hsum_eq : (∑ t : ZMod (Fintype.card (Fin n)), #(W t ∩ A)) = k * (2 * q) := by
        simp_rw [hW_inter]; rw [sum_comm]
        have hinner : ∀ j : Fin k,
            (∑ t : ZMod (Fintype.card (Fin n)),
              if ψ (t + (j.val : ZMod (Fintype.card (Fin n)))) ∈ A then 1 else 0) = 2 * q := by
          intro j
          let e := (Equiv.addRight (j.val : ZMod (Fintype.card (Fin n)))).trans ψ
          change (∑ t, if e t ∈ A then 1 else 0) = 2 * q
          rw [Equiv.sum_comp e (fun v : Fin n ↦ if v ∈ A then 1 else 0),
            ← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, hcardA]
        rw [sum_congr rfl fun j _ ↦ hinner j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsum_eq, ← mul_assoc, mul_comm k 2, mul_assoc, Nat.mul_mod_right]
    have hsum_odd : (∑ t : ZMod (Fintype.card (Fin n)), #(W t ∩ A)) % 2 = 1 := by
      rw [Finset.sum_nat_mod, sum_congr rfl fun t _ ↦ (mem_filter.mp (hψ t)).2,
        sum_const, card_univ, ZMod.card, hn_card, smul_eq_mul, mul_one]; omega
    omega

end TightHamiltonBaseAndSharpness

end TauCeti.UniformHypergraph

namespace Digraph

/-! ### Section 4: Robust Out-Expanders and Directed Hamiltonicity -/

section RobustOutExpander

variable {V : Type*} [Fintype V]

/-- The `ν`-**robust out-neighborhood** `RN^+_{ν, D}(S) = {v : V | |N^-_D(v) ∩ S| ≥ ν * |V|}` of
a vertex subset `S : Finset V` in a finite directed graph `D` on `V`. -/
noncomputable def robustOutNeighborhood (D : Digraph V) (ν : ℝ) (S : Finset V) : Finset V :=
  (Set.toFinite
    {v : V | ν * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)}).toFinset

/-- Definitional unfolding of `Digraph.robustOutNeighborhood`. -/
lemma robustOutNeighborhood_def (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.robustOutNeighborhood ν S =
      (Set.toFinite {v : V | ν * (Fintype.card V : ℝ) ≤
        ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)}).toFinset := by rfl

/-- Membership characterization for `Digraph.robustOutNeighborhood`. -/
@[simp, grind =] theorem mem_robustOutNeighborhood_iff {D : Digraph V} {ν : ℝ}
    {S : Finset V} {v : V} :
    v ∈ D.robustOutNeighborhood ν S ↔
      ν * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) :=
  Set.Finite.mem_toFinset _

/-- A finite directed graph `D` on `V` is a **robust `(ν, τ)`-out-expander** if every vertex subset
`S : Finset V` with `τ * |V| ≤ |S| ≤ (1 - τ) * |V|` satisfies
`|RN^+_{ν, D}(S)| ≥ |S| + ν * |V|`. -/
def IsRobustOutExpander (D : Digraph V) (ν τ : ℝ) : Prop :=
  ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
    (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ)

/-- Definitional unfolding of `Digraph.IsRobustOutExpander`. -/
lemma isRobustOutExpander_def (D : Digraph V) (ν τ : ℝ) :
    D.IsRobustOutExpander ν τ =
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := by rfl

/-- Characterization of `Digraph.IsRobustOutExpander`. -/
@[simp, grind =] theorem isRobustOutExpander_iff {D : Digraph V} {ν τ : ℝ} :
    D.IsRobustOutExpander ν τ ↔
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := Iff.rfl

/-- Robust out-expansion is monotone in the digraph `D` and the threshold `τ`, and antitone in the
expansion parameter `ν`. -/
theorem IsRobustOutExpander.mono {D₁ D₂ : Digraph V} {ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : D₁.IsRobustOutExpander ν₁ τ₁) (hD : D₁ ≤ D₂) (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    D₂.IsRobustOutExpander ν₂ τ₂ := by
  intro S hlow hhigh
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hexp := h S ((mul_le_mul_of_nonneg_right hτ hn_nn).trans hlow)
    (hhigh.trans (mul_le_mul_of_nonneg_right (by linarith) hn_nn))
  have hsub : D₁.robustOutNeighborhood ν₁ S ⊆ D₂.robustOutNeighborhood ν₂ S := fun v hv ↦ by
    rw [mem_robustOutNeighborhood_iff] at hv ⊢
    have hnc0 : (D₁.inNeighborSet v ∩ (S : Set V)).ncard ≤
        (D₂.inNeighborSet v ∩ (S : Set V)).ncard :=
      Set.ncard_le_ncard (fun _ hu ↦ ⟨hD hu.1, hu.2⟩) (Set.toFinite _)
    exact ((mul_le_mul_of_nonneg_right hν hn_nn).trans hv).trans (by exact_mod_cast hnc0)
  have hcard_le :
      (#(D₁.robustOutNeighborhood ν₁ S) : ℝ) ≤ (#(D₂.robustOutNeighborhood ν₂ S) : ℝ) := by
    exact_mod_cast card_le_card hsub
  nlinarith

/-- **Vacuity obstruction when `τ < ν`**: if `0 < τ` and `|V|` satisfies `1 ≤ (ν - τ) * |V|`
(forcing `τ < ν`) and `1 ≤ (1 - 2 * τ) * |V|`, then **no** digraph `D` on `V` is a robust
`(ν, τ)`-out-expander (explaining why the Kühn–Osthus–Treglown hierarchy requires `ν ≤ τ`). -/
theorem not_isRobustOutExpander_of_lt (D : Digraph V) {ν τ : ℝ} (hτ : 0 < τ)
    (hgap : 1 ≤ (ν - τ) * (Fintype.card V : ℝ))
    (hmid : 1 ≤ (1 - 2 * τ) * (Fintype.card V : ℝ)) :
    ¬ D.IsRobustOutExpander ν τ := by
  intro hexp
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    by_contra h
    rw [le_antisymm (not_lt.mp h) (Nat.cast_nonneg _), mul_zero] at hgap; linarith
  let s : ℕ := Nat.ceil (τ * (Fintype.card V : ℝ))
  have hs_low : τ * (Fintype.card V : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt_add : (s : ℝ) < τ * (Fintype.card V : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hτ.le hn_pos.le)
  have hs_le_card : s ≤ Fintype.card V := by
    exact_mod_cast (show (s : ℝ) ≤ (Fintype.card V : ℝ) by nlinarith)
  obtain ⟨S, _, hScard⟩ :=
    exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hs_le_card)
  have hemp : D.robustOutNeighborhood ν S = ∅ := by
    ext v; simp only [mem_robustOutNeighborhood_iff, notMem_empty, iff_false, not_le]
    have hncard : (D.inNeighborSet v ∩ (S : Set V)).ncard ≤ s :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
        ((Set.ncard_coe_finset S).trans hScard)
    have hncard_r : ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hncard
    nlinarith
  have hbound := hexp S (by rw [hScard]; exact hs_low) (by rw [hScard]; nlinarith)
  rw [hemp, card_empty, Nat.cast_zero] at hbound
  nlinarith [Nat.cast_nonneg (α := ℝ) #S]

private lemma isRobustOutExpander_of_iso {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {ν τ : ℝ} (hD : D.IsRobustOutExpander ν τ) : E.IsRobustOutExpander ν τ := by
  intro S hlow hhigh
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let S' : Finset V := S.map φ.symm.toEquiv.toEmbedding
  have hS'_card : #S' = #S := card_map _
  have hexp := hD S' (by rw [hS'_card, hcard]; exact hlow) (by rw [hS'_card, hcard]; exact hhigh)
  have hnc_eq : ∀ v : V,
      (D.inNeighborSet v ∩ (S' : Set V)).ncard = (E.inNeighborSet (φ v) ∩ (S : Set W)).ncard := by
    intro v; rw [← Set.ncard_image_of_injective _ φ.injective]; congr 1; ext y
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inNeighborSet_iff, mem_coe, S', mem_map]
    refine ⟨?_, fun ⟨hy, hyS⟩ ↦
      ⟨φ.symm y, ⟨φ.map_rel_iff.mp (by simpa using hy), ⟨y, hyS, rfl⟩⟩, φ.apply_symm_apply y⟩⟩
    rintro ⟨u, ⟨huv, ⟨b, hbS, hbu⟩⟩, rfl⟩
    have heu : φ u = b := by have h1 : φ.symm b = u := hbu; rw [← h1, φ.apply_symm_apply]
    exact ⟨φ.map_rel_iff.mpr huv, heu ▸ hbS⟩
  have hRN : (D.robustOutNeighborhood ν S').map φ.toEquiv.toEmbedding =
      E.robustOutNeighborhood ν S := by
    ext w; simp only [mem_map, mem_robustOutNeighborhood_iff, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
    · rintro ⟨v, hv, rfl⟩
      change ν * (Fintype.card W : ℝ) ≤ ((E.inNeighborSet (φ v) ∩ (S : Set W)).ncard : ℝ)
      rw [← hcard, ← hnc_eq v]; exact hv
    · rw [hcard, hnc_eq (φ.symm w), φ.apply_symm_apply w]; exact hw
  rwa [show #(D.robustOutNeighborhood ν S') = #(E.robustOutNeighborhood ν S) by
    rw [← hRN, card_map], hS'_card, hcard] at hexp

/-- Digraph isomorphisms preserve and reflect robust `(ν, τ)`-out-expansion. -/
theorem Iso.isRobustOutExpander_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {ν τ : ℝ} : D.IsRobustOutExpander ν τ ↔ E.IsRobustOutExpander ν τ :=
  ⟨isRobustOutExpander_of_iso φ, isRobustOutExpander_of_iso φ.symm⟩

/-- A finite directed graph `D` on `V` has a **directed Hamilton cycle** if there exists a cyclic
bijection `ψ : ZMod (Fintype.card V) ≃ V` such that `D.Adj (ψ t) (ψ (t + 1))` for all
`t : ZMod (Fintype.card V)`. -/
def HasDirectedHamiltonCycle (D : Digraph V) : Prop :=
  ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V), D.Adj (ψ t) (ψ (t + 1))

/-- Definitional unfolding of `Digraph.HasDirectedHamiltonCycle`. -/
lemma hasDirectedHamiltonCycle_def (D : Digraph V) :
    D.HasDirectedHamiltonCycle =
      ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V), D.Adj (ψ t) (ψ (t + 1)) := by
  rfl

/-- Characterization of `Digraph.HasDirectedHamiltonCycle`. -/
@[simp, grind =] theorem hasDirectedHamiltonCycle_iff {D : Digraph V} :
    D.HasDirectedHamiltonCycle ↔
      ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V), D.Adj (ψ t) (ψ (t + 1)) :=
  Iff.rfl

/-- A finite directed graph `D` on `V` has a **directed Hamilton path** if `V` is nonempty and
there exists a bijection `ψ : Fin (Fintype.card V) ≃ V` such that
`D.Adj (ψ ⟨i, _⟩) (ψ ⟨i + 1, _⟩)` for every `i + 1 < Fintype.card V`. -/
def HasDirectedHamiltonPath (D : Digraph V) : Prop :=
  Nonempty V ∧ ∃ ψ : Fin (Fintype.card V) ≃ V,
    ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      D.Adj (ψ ⟨i, Nat.lt_of_succ_lt hi⟩) (ψ ⟨i + 1, hi⟩)

/-- Definitional unfolding of `Digraph.HasDirectedHamiltonPath`. -/
lemma hasDirectedHamiltonPath_def (D : Digraph V) :
    D.HasDirectedHamiltonPath =
      (Nonempty V ∧ ∃ ψ : Fin (Fintype.card V) ≃ V,
        ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
          D.Adj (ψ ⟨i, Nat.lt_of_succ_lt hi⟩) (ψ ⟨i + 1, hi⟩)) := by rfl

/-- Characterization of `Digraph.HasDirectedHamiltonPath`. -/
@[simp, grind =] theorem hasDirectedHamiltonPath_iff {D : Digraph V} :
    D.HasDirectedHamiltonPath ↔
      Nonempty V ∧ ∃ ψ : Fin (Fintype.card V) ≃ V,
        ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
          D.Adj (ψ ⟨i, Nat.lt_of_succ_lt hi⟩) (ψ ⟨i + 1, hi⟩) := Iff.rfl

/-- Directed Hamiltonicity is monotone under spanning subdigraph inclusion. -/
theorem HasDirectedHamiltonCycle.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.HasDirectedHamiltonCycle) : D₂.HasDirectedHamiltonCycle :=
  let ⟨ψ, hψ⟩ := h; ⟨ψ, fun t ↦ hle (hψ t)⟩

/-- Every finite directed graph with a directed Hamilton cycle has a directed Hamilton path. -/
theorem HasDirectedHamiltonCycle.hasDirectedHamiltonPath {D : Digraph V}
    (h : D.HasDirectedHamiltonCycle) : D.HasDirectedHamiltonPath := by
  obtain ⟨ψ, hψ⟩ := h
  have hpos : 0 < Fintype.card V := card_pos_of_zmod_equiv ψ
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  refine ⟨Fintype.card_pos_iff.mp hpos, (ZMod.finEquiv (Fintype.card V)).toEquiv.trans ψ,
    fun i hi ↦ ?_⟩
  have hcast : ∀ {m : ℕ} (hm : m < Fintype.card V),
      ZMod.finEquiv (Fintype.card V) ⟨m, hm⟩ = (m : ZMod (Fintype.card V)) := fun hm ↦
    ZMod.val_injective _ (by rw [val_finEquiv, ZMod.val_natCast_of_lt hm])
  change D.Adj (ψ (ZMod.finEquiv (Fintype.card V) ⟨i, Nat.lt_of_succ_lt hi⟩))
    (ψ (ZMod.finEquiv (Fintype.card V) ⟨i + 1, hi⟩))
  rw [hcast (Nat.lt_of_succ_lt hi), hcast hi, Nat.cast_succ]
  exact hψ (i : ZMod (Fintype.card V))

/-- Every finite directed graph with a directed Hamilton cycle is strongly connected. -/
theorem HasDirectedHamiltonCycle.isStronglyConnected {D : Digraph V}
    (h : D.HasDirectedHamiltonCycle) : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff]
  obtain ⟨ψ, hψ⟩ := h
  have : NeZero (Fintype.card V) := ⟨(card_pos_of_zmod_equiv ψ).ne'⟩
  have hwalk : ∀ (a : ZMod (Fintype.card V)) (m : ℕ),
      Relation.ReflTransGen D.Adj (ψ a) (ψ (a + (m : ZMod (Fintype.card V)))) := fun a m ↦ by
    induction m with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact Relation.ReflTransGen.tail ih (hψ (a + (m : ZMod (Fintype.card V))))
  intro u v
  have hreach := hwalk (ψ.symm u) (ψ.symm v - ψ.symm u).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at hreach
  simpa using hreach

private lemma hasDirectedHamiltonCycle_of_iso {W : Type*} [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (hD : D.HasDirectedHamiltonCycle) :
    E.HasDirectedHamiltonCycle := by
  obtain ⟨ψ, hψ⟩ := hD
  have aux : ∀ (n m : ℕ), n = m → ∀ (g : ZMod n ≃ V),
      (∀ t : ZMod n, D.Adj (g t) (g (t + 1))) →
      ∃ g' : ZMod m ≃ W, ∀ t : ZMod m, E.Adj (g' t) (g' (t + 1)) := by
    rintro n _ rfl g hg; exact ⟨g.trans φ.toEquiv, fun t ↦ φ.map_rel_iff.mpr (hg t)⟩
  exact aux (Fintype.card V) (Fintype.card W) (Fintype.card_congr φ.toEquiv) ψ hψ

/-- Digraph isomorphisms preserve and reflect the existence of a directed Hamilton cycle. -/
theorem Iso.hasDirectedHamiltonCycle_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.HasDirectedHamiltonCycle ↔ E.HasDirectedHamiltonCycle :=
  ⟨hasDirectedHamiltonCycle_of_iso φ, hasDirectedHamiltonCycle_of_iso φ.symm⟩

end RobustOutExpander

/-! ### Section 5: Kühn–Osthus–Treglown Robust Out-Expander Hamiltonicity -/

/-- **Kühn–Osthus–Treglown Robust Out-Expander Hamiltonicity Theorem** (J. Combin. Theory Ser. B
100 (2010), 473–495): in the true parameter hierarchy `1 / N₁ ≪ ν ≤ τ ≪ η`, for every
`η > 0` there exists `τ > 0` such that for every `0 < ν ≤ τ` there exists `N₁ ≥ 3` such that every
loopless robust `(ν, τ)`-out-expander `D` on `|V| ≥ N₁` vertices with minimum out-degree and
in-degree at least `η * |V|` contains a directed Hamilton cycle. -/
theorem robust_out_expander_hamilton_cycle.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ N₁ : ℕ, 3 ≤ N₁ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsLoopless → N₁ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            (∀ v : V, η * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
              η * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
            D.HasDirectedHamiltonCycle := by
  obtain ⟨τ, hτ, hmain⟩ := exists_hamilton_cycle_of_robust_out_expander.{u} hη
  refine ⟨τ, hτ, fun {ν} hν hντ ↦ ?_⟩
  obtain ⟨N₁, hN₁, hham⟩ := hmain hν hντ
  refine ⟨N₁, hN₁, fun {V} _ D hloop hcard hexp hdeg ↦ hham D hloop hcard (fun S h1 h2 ↦ ?_) hdeg⟩
  have hcard_eq : #(D.robustOutNeighborhood ν S) =
      {v : V | ν * (Fintype.card V : ℝ) ≤
        ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext v
    simp only [mem_coe, mem_robustOutNeighborhood_iff, Set.mem_ofPred]
  rw [← hcard_eq]
  exact hexp S h1 h2

/-- Directed Hamilton path corollary of the Kühn–Osthus–Treglown theorem: under the same parameter
hierarchy `1 / N₁ ≪ ν ≤ τ ≪ η`, every sufficiently large loopless robust `(ν, τ)`-out-expander
with linear minimum semidegree contains a directed Hamilton path. -/
theorem robust_out_expander_hamilton_path.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ N₁ : ℕ, 3 ≤ N₁ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsLoopless → N₁ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            (∀ v : V, η * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
              η * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
            D.HasDirectedHamiltonPath := by
  obtain ⟨τ, hτ, hkot⟩ := robust_out_expander_hamilton_cycle.{u} hη
  refine ⟨τ, hτ, fun hν hντ ↦ ?_⟩
  obtain ⟨N₁, hN₁, hham⟩ := hkot hν hντ
  exact ⟨N₁, hN₁, fun D hl hc he hd ↦ (hham D hl hc he hd).hasDirectedHamiltonPath⟩

/-- Strong-connectivity corollary of the Kühn–Osthus–Treglown theorem: under the same parameter
hierarchy `1 / N₁ ≪ ν ≤ τ ≪ η`, every sufficiently large loopless robust `(ν, τ)`-out-expander
with linear minimum semidegree is strongly connected. -/
theorem robust_out_expander_strongly_connected.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ N₁ : ℕ, 3 ≤ N₁ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsLoopless → N₁ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            (∀ v : V, η * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
              η * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
            @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ := by
  obtain ⟨τ, hτ, hkot⟩ := robust_out_expander_hamilton_cycle.{u} hη
  refine ⟨τ, hτ, fun hν hντ ↦ ?_⟩
  obtain ⟨N₁, hN₁, hham⟩ := hkot hν hντ
  exact ⟨N₁, hN₁, fun D hl hc he hd ↦ (hham D hl hc he hd).isStronglyConnected⟩

/-! ### Section 6: standard Lean axioms Directed Hamiltonicity Base Cases and Sharpness -/

section KotBaseCases

/-- The complete loopless directed graph `(⊤ : Digraph V).loopless` is a robust
`(ν, τ)`-out-expander whenever `ν * |V| + 1 ≤ τ * |V|`. -/
theorem isRobustOutExpander_top_loopless {V : Type*} [Fintype V] {ν τ : ℝ}
    (hgap : ν * (Fintype.card V : ℝ) + 1 ≤ τ * (Fintype.card V : ℝ)) :
    (⊤ : Digraph V).loopless.IsRobustOutExpander ν τ := by
  classical
  intro S hlow hhigh
  have hRN : (⊤ : Digraph V).loopless.robustOutNeighborhood ν S = univ := by
    ext v; simp only [mem_robustOutNeighborhood_iff, mem_univ, iff_true]
    have hset : (⊤ : Digraph V).loopless.inNeighborSet v ∩ (S : Set V) = (S.erase v : Set V) := by
      ext u; simp [and_comm]
    rw [hset, Set.ncard_coe_finset]; linarith [cast_card_le_erase_add_one S v]
  rw [hRN, card_univ]; linarith

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` is a robust
`(1 / 4, 1 / 2)`-out-expander. -/
theorem isRobustOutExpander_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsRobustOutExpander (1 / 4) (1 / 2) :=
  isRobustOutExpander_top_loopless (by norm_num)

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` is not a robust
`(1 / 4, 1 / 4)`-out-expander. -/
theorem not_isRobustOutExpander_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).IsRobustOutExpander (1 / 4) (1 / 4) := by
  intro hexp
  have h := hexp ({0, 1} : Finset (Fin 4)) (by norm_num) (by norm_num)
  have hemp :
      (⊥ : Digraph (Fin 4)).robustOutNeighborhood (1 / 4) ({0, 1} : Finset (Fin 4)) = ∅ := by
    ext v; simp only [mem_robustOutNeighborhood_iff, notMem_empty, iff_false, not_le,
      inNeighborSet_bot, Set.empty_inter, Set.ncard_empty, Nat.cast_zero]; norm_num
  rw [hemp, card_empty] at h; norm_num at h

/-- Every complete loopless directed graph on `2 ≤ Fintype.card V` vertices contains a directed
Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_top_loopless {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) : (⊤ : Digraph V).loopless.HasDirectedHamiltonCycle := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let ψ : ZMod (Fintype.card V) ≃ V :=
    (ZMod.finEquiv (Fintype.card V)).symm.toEquiv.trans (Fintype.equivFin V).symm
  refine ⟨ψ, fun t ↦ ⟨trivial, fun hEq ↦ ?_⟩⟩
  have h10 : (1 : ZMod (Fintype.card V)) = 0 := by
    simpa using sub_eq_zero.mpr (ψ.injective hEq).symm
  have hval := congrArg ZMod.val h10
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` contains a directed
Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.HasDirectedHamiltonCycle :=
  hasDirectedHamiltonCycle_top_loopless (by decide)

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` contains no directed Hamilton
cycle. -/
theorem not_hasDirectedHamiltonCycle_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).HasDirectedHamiltonCycle := fun ⟨_, hψ⟩ ↦ hψ 0

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` contains a directed
Hamilton path. -/
theorem hasDirectedHamiltonPath_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.HasDirectedHamiltonPath :=
  hasDirectedHamiltonCycle_top_loopless_fin4.hasDirectedHamiltonPath

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` contains no directed Hamilton
path. -/
theorem not_hasDirectedHamiltonPath_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).HasDirectedHamiltonPath := by
  rintro ⟨_, _, hψ⟩; exact hψ 0 (by decide)

/-- The directed cycle `C_n` on `Fin n`, with a directed arc from `i` to `j` whenever
`(i.val + 1) % n = j.val`. -/
def directedCycle (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i.val + 1) % n = j.val

/-- Definitional unfolding of `Digraph.directedCycle`. -/
lemma directedCycle_def (n : ℕ) :
    directedCycle n = ⟨fun i j ↦ (i.val + 1) % n = j.val⟩ := by rfl

/-- Adjacency characterization in `Digraph.directedCycle`. -/
@[simp, grind =] theorem directedCycle_adj {n : ℕ} (i j : Fin n) :
    (directedCycle n).Adj i j ↔ (i.val + 1) % n = j.val := Iff.rfl

/-- For `2 ≤ n`, the directed cycle `directedCycle n` is loopless. -/
theorem isLoopless_directedCycle {n : ℕ} (hn : 2 ≤ n) : (directedCycle n).IsLoopless := by
  intro i hi; rw [directedCycle_adj] at hi
  by_cases hlast : i.val + 1 = n <;>
    [rw [hlast, Nat.mod_self] at hi; rw [Nat.mod_eq_of_lt (by omega)] at hi] <;> omega

/-- Every directed cycle `directedCycle n` with `1 ≤ n` contains a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_cycle {n : ℕ} (hn : 1 ≤ n) :
    (directedCycle n).HasDirectedHamiltonCycle := by
  have : NeZero n := ⟨by omega⟩
  have aux : ∀ (m : ℕ), n = m →
      ∃ ψ : ZMod m ≃ Fin n, ∀ t : ZMod m, (directedCycle n).Adj (ψ t) (ψ (t + 1)) := by
    rintro _ rfl; refine ⟨(ZMod.finEquiv n).symm.toEquiv, fun t ↦ ?_⟩
    change (((ZMod.finEquiv n).symm t).val + 1) % n = ((ZMod.finEquiv n).symm (t + 1)).val
    rw [val_finEquiv_symm, val_finEquiv_symm, ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod]
  exact aux (Fintype.card (Fin n)) (Fintype.card_fin n).symm

end KotBaseCases

section KotSharpness

private def disjointCliquesDigraph (n m : ℕ) : Digraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < m ↔ v.val < m)

private lemma disjointCliquesDigraph_adj {n m : ℕ} (u v : Fin n) :
    (disjointCliquesDigraph n m).Adj u v ↔ u ≠ v ∧ (u.val < m ↔ v.val < m) := Iff.rfl

private lemma disjointCliquesDigraph_isLoopless (n m : ℕ) :
    (disjointCliquesDigraph n m).IsLoopless := fun _ h ↦ h.1 rfl

private lemma disjointCliquesDigraph_not_hasDirectedHamiltonCycle {n m : ℕ}
    (hm0 : 0 < m) (hmn : m < n) : ¬ (disjointCliquesDigraph n m).HasDirectedHamiltonCycle := by
  intro hham
  have hsc := (Digraph.isStronglyConnected_iff.mp hham.isStronglyConnected) ⟨0, by omega⟩ ⟨m, hmn⟩
  have hpres : ∀ {u v : Fin n},
      Relation.ReflTransGen (disjointCliquesDigraph n m).Adj u v → u.val < m → v.val < m :=
    fun hr hu ↦ hr.rec hu fun _ hxy ih ↦ hxy.2.mp ih
  exact Nat.lt_irrefl m (hpres hsc hm0)

private lemma disjointCliquesDigraph_outDegree_eq {n m : ℕ} (hmn : m ≤ n) (v : Fin n) :
    (disjointCliquesDigraph n m).outDegree v = if v.val < m then m - 1 else n - m - 1 := by
  classical
  rw [outDegree_eq_card_filter]; split_ifs with hv
  · have hfilt : (univ.filter fun w : Fin n ↦ (disjointCliquesDigraph n m).Adj v w) =
        (univ.filter fun w : Fin n ↦ w.val < m).erase v := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, disjointCliquesDigraph_adj]
      exact ⟨fun ⟨h, hiff⟩ ↦ ⟨h.symm, hiff.mp hv⟩, fun ⟨h, hw⟩ ↦ ⟨h.symm, iff_of_true hv hw⟩⟩
    rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hv⟩), card_filter_val_lt hmn]
  · have hfilt : (univ.filter fun w : Fin n ↦ (disjointCliquesDigraph n m).Adj v w) =
        (univ \ (univ.filter fun w : Fin n ↦ w.val < m)).erase v := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_sdiff,
        disjointCliquesDigraph_adj]
      exact ⟨fun ⟨h, hiff⟩ ↦ ⟨h.symm, fun hw ↦ hv (hiff.mpr hw)⟩,
        fun ⟨h, hw⟩ ↦ ⟨h.symm, iff_of_false hv hw⟩⟩
    rw [hfilt, card_erase_of_mem (by simp [hv]), card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_filter_val_lt hmn]

private lemma disjointCliquesDigraph_inDegree_eq {n m : ℕ} (v : Fin n) :
    (disjointCliquesDigraph n m).inDegree v = (disjointCliquesDigraph n m).outDegree v := by
  have hrev : (disjointCliquesDigraph n m).reverse = disjointCliquesDigraph n m := by
    ext u w; simp only [reverse_adj, disjointCliquesDigraph_adj, ne_comm, iff_comm]
  rw [← outDegree_reverse, hrev]

/-- **Sharpness against dropping robust out-expansion**: for every `η < 1 / 2` and every lower
bound `N₁ : ℕ`, there exist `n ≥ N₁` and a loopless digraph `D` on `Fin n` (two disjoint cliques
`K_m ⊔ K_m`) with minimum out-degree and in-degree at least `η * n` that contains no directed
Hamilton cycle. -/
theorem not_hamilton_of_disjoint_cliques {η : ℝ} (hη : η < 1 / 2) (N₁ : ℕ) :
    ∃ (n : ℕ) (D : Digraph (Fin n)),
      N₁ ≤ n ∧ D.IsLoopless ∧
      (∀ v : Fin n, η * (n : ℝ) ≤ (D.outDegree v : ℝ) ∧ η * (n : ℝ) ≤ (D.inDegree v : ℝ)) ∧
      ¬ D.HasDirectedHamiltonCycle := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (1 - 2 * η))
  let m : ℕ := max m₀ (max N₁ 1)
  have hm_ge : 1 / (1 - 2 * η) < (m : ℝ) :=
    hm₀.trans_le (by exact_mod_cast le_max_left m₀ (max N₁ 1))
  have hm_N₁ : N₁ ≤ m := (le_max_left N₁ 1).trans (le_max_right m₀ (max N₁ 1))
  have hm_pos : 1 ≤ m := (le_max_right N₁ 1).trans (le_max_right m₀ (max N₁ 1))
  refine ⟨2 * m, disjointCliquesDigraph (2 * m) m, by omega,
    disjointCliquesDigraph_isLoopless (2 * m) m, ?_,
    disjointCliquesDigraph_not_hasDirectedHamiltonCycle (by omega) (by omega)⟩
  intro v
  have hdeg : (disjointCliquesDigraph (2 * m) m).outDegree v = m - 1 := by
    rw [disjointCliquesDigraph_outDegree_eq (by omega)]; split_ifs <;> omega
  have hlb : η * ((2 * m : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have hmul : 1 < (m : ℝ) * (1 - 2 * η) := (div_lt_iff₀ (by linarith)).mp hm_ge
    rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; linarith
  rw [disjointCliquesDigraph_inDegree_eq, hdeg]; exact ⟨hlb, hlb⟩

/-- **Sharpness against dropping the minimum in-degree hypothesis**: for every `ν < τ`, `η < 1`,
and lower bound `N₁ : ℕ`, there exist `n ≥ N₁` (`3 ≤ n`) and a loopless robust `(ν, τ)`-out-expander
`D` on `Fin n` with `D.outDegree v ≥ η * n` for all `v`, yet `D.inDegree ⟨0, _⟩ = 0` and
`¬ D.HasDirectedHamiltonCycle`. -/
theorem not_hamilton_of_zero_inDegree {ν τ η : ℝ} (hντ : ν < τ) (hη : η < 1) (N₁ : ℕ) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (D : Digraph (Fin n)),
      N₁ ≤ n ∧ D.IsLoopless ∧ D.IsRobustOutExpander ν τ ∧
      (∀ v : Fin n, η * (n : ℝ) ≤ (D.outDegree v : ℝ)) ∧
      D.inDegree ⟨0, by omega⟩ = 0 ∧
      ¬ D.HasDirectedHamiltonCycle := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (1 / (τ - ν)) (2 / (1 - η)))
  let n : ℕ := max n₀ (max N₁ 3)
  have hn3 : 3 ≤ n := (le_max_right N₁ 3).trans (le_max_right n₀ (max N₁ 3))
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ 3).trans (le_max_right n₀ (max N₁ 3))
  have h1_gap : 1 ≤ (n : ℝ) * (τ - ν) := ((div_lt_iff₀ (by linarith)).mp
    (((le_max_left _ _).trans_lt hn₀).trans_le (by exact_mod_cast le_max_left n₀ (max N₁ 3)))).le
  have h2_eta : 2 ≤ (n : ℝ) * (1 - η) := ((div_lt_iff₀ (by linarith)).mp
    (((le_max_right _ _).trans_lt hn₀).trans_le (by exact_mod_cast le_max_left n₀ (max N₁ 3)))).le
  let z : Fin n := ⟨0, by omega⟩
  let D : Digraph (Fin n) := { Adj := fun u v ↦ u ≠ v ∧ v ≠ z }
  refine ⟨n, hn3, D, hnN₁, fun _ h ↦ h.1 rfl, ?_, ?_, ?_, ?_⟩
  · intro S hlow hhigh
    rw [Fintype.card_fin] at hlow hhigh ⊢
    have hsub : univ.erase z ⊆ D.robustOutNeighborhood ν S := fun v hv ↦ by
      have hvz : v ≠ z := (mem_erase.mp hv).1
      rw [mem_robustOutNeighborhood_iff, Fintype.card_fin]
      have hset : D.inNeighborSet v ∩ (S : Set (Fin n)) = (S.erase v : Set (Fin n)) := by
        ext u; simp only [Set.mem_inter_iff, mem_inNeighborSet_iff, mem_coe, mem_erase, D]
        exact ⟨fun ⟨⟨huv, _⟩, huS⟩ ↦ ⟨huv, huS⟩, fun ⟨huv, huS⟩ ↦ ⟨⟨huv, hvz⟩, huS⟩⟩
      rw [hset, Set.ncard_coe_finset]; linarith [cast_card_le_erase_add_one S v]
    have hRN_r : ((n - 1 : ℕ) : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := by
      exact_mod_cast (by rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin] :
        n - 1 = #(univ.erase z)) ▸ card_le_card hsub
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hRN_r; linarith
  · intro v; classical rw [outDegree_eq_card_filter]
    have hsub : (univ.erase z).erase v ⊆ univ.filter fun w : Fin n ↦ D.Adj v w := fun w hw ↦ by
      rw [mem_erase, mem_erase] at hw
      exact mem_filter.mpr ⟨mem_univ w, hw.1.symm, hw.2.1⟩
    have hcard_r : ((n - 2 : ℕ) : ℝ) ≤ (#(univ.filter fun w : Fin n ↦ D.Adj v w) : ℝ) := by
      have : #(univ.erase z) = n - 1 := by
        rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
      have := card_le_card_erase_add_one (univ.erase z) v; have := card_le_card hsub
      exact_mod_cast (show n - 2 ≤ #(univ.filter fun w : Fin n ↦ D.Adj v w) by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hcard_r; linarith
  · rw [inDegree_eq_zero_iff]; exact fun _ hu ↦ hu.2 rfl
  · rintro ⟨ψ, hψ⟩; exact (hψ (ψ.symm z - 1)).2 (by simp)

/-- **Sharpness of the `τ ≪ η` dependence**: for every `0 < η < 1 / 2`, every `ν < τ - η` (in
particular for any `τ > η` and `0 < ν < τ - η`), and every lower bound `N₁ : ℕ`, there exist
`n ≥ N₁` and a loopless robust `(ν, τ)`-out-expander `D = K_m ⊔ K_{n - m}` on `Fin n` with minimum
out-degree and in-degree at least `η * n`, yet `¬ D.HasDirectedHamiltonCycle`. This proves `τ` must
depend on `η` (in fact `τ ≤ η`) in the Kühn–Osthus–Treglown theorem. -/
theorem not_hamilton_of_tau_gt_eta {η τ ν : ℝ} (hη0 : 0 < η) (hηhalf : η < 1 / 2)
    (hν : ν < τ - η) (N₁ : ℕ) :
    ∃ (n : ℕ) (D : Digraph (Fin n)),
      N₁ ≤ n ∧ D.IsLoopless ∧ D.IsRobustOutExpander ν τ ∧
      (∀ v : Fin n, η * (n : ℝ) ≤ (D.outDegree v : ℝ) ∧ η * (n : ℝ) ≤ (D.inDegree v : ℝ)) ∧
      ¬ D.HasDirectedHamiltonCycle := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (3 / (τ - η - ν)) (3 / (1 - 2 * η)))
  let n : ℕ := max n₀ (max N₁ 4)
  have hn4 : 4 ≤ n := (le_max_right N₁ 4).trans (le_max_right n₀ (max N₁ 4))
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ 4).trans (le_max_right n₀ (max N₁ 4))
  have h3_gap : 3 ≤ (n : ℝ) * (τ - η - ν) := ((div_lt_iff₀ (by linarith)).mp
    (((le_max_left _ _).trans_lt hn₀).trans_le (by exact_mod_cast le_max_left n₀ (max N₁ 4)))).le
  have h3_half : 3 ≤ (n : ℝ) * (1 - 2 * η) := ((div_lt_iff₀ (by linarith)).mp
    (((le_max_right _ _).trans_lt hn₀).trans_le (by exact_mod_cast le_max_left n₀ (max N₁ 4)))).le
  let m : ℕ := Nat.ceil (η * (n : ℝ)) + 1
  have hm_ge : η * (n : ℝ) + 1 ≤ (m : ℝ) := by
    simp only [m]; push_cast; linarith [Nat.le_ceil (η * (n : ℝ))]
  have hm_lt : (m : ℝ) < η * (n : ℝ) + 2 := by
    simp only [m]; push_cast
    linarith [Nat.ceil_lt_add_one (mul_nonneg hη0.le (Nat.cast_nonneg (α := ℝ) n))]
  have hm_lt_n : m < n := by exact_mod_cast (show (m : ℝ) < (n : ℝ) by nlinarith)
  refine ⟨n, disjointCliquesDigraph n m, hnN₁, disjointCliquesDigraph_isLoopless n m, ?_, ?_,
    disjointCliquesDigraph_not_hasDirectedHamiltonCycle (by omega) hm_lt_n⟩
  · intro S hlow hhigh
    rw [Fintype.card_fin] at hlow hhigh ⊢
    let V₁ : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < m
    let V₂ : Finset (Fin n) := univ \ V₁
    have hcardV₁ : #V₁ = m := card_filter_val_lt hm_lt_n.le
    have hcardV₂ : #V₂ = n - m := by
      rw [card_sdiff_of_subset (subset_univ V₁), card_univ, Fintype.card_fin, hcardV₁]
    have hSV₂_r : τ * (n : ℝ) - (m : ℝ) ≤ (#(S \ V₁) : ℝ) := by
      have h1 : (#(S \ V₁) : ℝ) + (#(S ∩ V₁) : ℝ) = (#S : ℝ) := by
        exact_mod_cast card_sdiff_add_card_inter S V₁
      have h2 : (#(S ∩ V₁) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (card_le_card inter_subset_right).trans_eq hcardV₁
      linarith
    have hV₂_sub : V₂ ⊆ (disjointCliquesDigraph n m).robustOutNeighborhood ν S := fun v hv ↦ by
      have hv_not : ¬ v.val < m := fun hlt ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, hlt⟩)
      rw [mem_robustOutNeighborhood_iff, Fintype.card_fin]
      have hset : ((S \ V₁).erase v : Set (Fin n)) ⊆
          (disjointCliquesDigraph n m).inNeighborSet v ∩ (S : Set (Fin n)) := fun u hu ↦ by
        rcases mem_erase.mp (mem_coe.mp hu) with ⟨huv, huSV⟩
        rcases mem_sdiff.mp huSV with ⟨huS, huV₁⟩
        exact ⟨⟨huv, iff_of_false (fun hlt ↦ huV₁ (mem_filter.mpr ⟨mem_univ u, hlt⟩)) hv_not⟩, huS⟩
      have hnc : (#((S \ V₁).erase v) : ℝ) ≤
          (((disjointCliquesDigraph n m).inNeighborSet v ∩ (S : Set (Fin n))).ncard : ℝ) := by
        exact_mod_cast
          (Set.ncard_coe_finset _).symm.trans_le (Set.ncard_le_ncard hset (Set.toFinite _))
      linarith [cast_card_le_erase_add_one (S \ V₁) v]
    have hRN_ge : ((n - m : ℕ) : ℝ) ≤
        (#((disjointCliquesDigraph n m).robustOutNeighborhood ν S) : ℝ) :=
      Nat.cast_le.mpr (hcardV₂ ▸ card_le_card hV₂_sub)
    rw [Nat.cast_sub hm_lt_n.le] at hRN_ge; linarith
  · intro v
    rw [disjointCliquesDigraph_inDegree_eq, disjointCliquesDigraph_outDegree_eq hm_lt_n.le]
    suffices h : η * (n : ℝ) ≤ ((if v.val < m then m - 1 else n - m - 1 : ℕ) : ℝ) from ⟨h, h⟩
    split_ifs
    · rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    · rw [Nat.cast_sub (by omega), Nat.cast_sub hm_lt_n.le, Nat.cast_one]; linarith

end KotSharpness

end Digraph
