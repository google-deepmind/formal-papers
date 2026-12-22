module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.EReal.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.NeighborChoice
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Graph Toughness, Cyclic Arcs, Connectivity, and Independence Bounds

This module develops Chvátal's graph toughness predicate `SimpleGraph.IsTough` and numerical
toughness `SimpleGraph.toughness` on finite `SimpleGraph` carriers under standard Lean axioms,
states `SimpleGraph.ChvatalToughnessConjecture`, builds reusable modular cycle-arc and cyclic
successor APIs (`SimpleGraph.Walk.IsCycle.arc`, `SimpleGraph.Walk.cycleSucc`), proves necessity of
`1`-toughness for Hamiltonian graphs, and establishes Chvátal's sharp vertex-connectivity lower
bound `⌈2 * t⌉₊ ≤ G.vertexConnectivity` together with the independent-set order bound
`(t + 1) * |I| ≤ |V|`.

## Main declarations

* `SimpleGraph.IsTough`, `SimpleGraph.toughness`: the `t`-toughness predicate and `EReal`-valued
  toughness supremum on finite simple graphs, with monotonicity, complete-graph and connectedness
  characterizations, cut-ratio attainment, and isomorphism invariance.
* `SimpleGraph.ChvatalToughnessConjecture`: Chvátal's conjecture (1973) asserting a universal
  toughness threshold implying Hamiltonicity on at least three vertices.
* `SimpleGraph.Walk.IsCycle.arc`, `SimpleGraph.Walk.cycleSucc`: modular forward arcs along a cycle
  and the cyclic successor permutation on `V`.
* `SimpleGraph.Walk.IsHamiltonianCycle.isTough_one`, `SimpleGraph.IsHamiltonian.isTough_one`:
  necessity of `1`-toughness for Hamiltonian graphs.
* `SimpleGraph.IsTough.isVertexConnected_ceil_two_mul`,
  `SimpleGraph.IsTough.ceil_two_mul_le_vertexConnectivity`,
  `SimpleGraph.IsTough.isVertexConnected_two_mul`,
  `SimpleGraph.IsTough.mul_ncard_le_natCard_of_isIndepSet`,
  `SimpleGraph.IsTough.mul_card_le_card_of_isIndepSet`,
  `SimpleGraph.IsTough.mul_indepNum_le_natCard`: sharp vertex-connectivity and independent-set
  cardinality bounds for `t`-tough graphs.

## References

* Lingjuan Shi, Songling Shan, *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free
  graphs*, arXiv:2202.06192 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Toughness Predicate and Numerical Invariant -/

section ToughnessBasic

private lemma isIndepSet_pair {V : Type*} {G : SimpleGraph V} {u v : V} (hnot : ¬ G.Adj u v) :
    G.IsIndepSet ({u, v} : Set V) := by
  rintro x (rfl | rfl) y (rfl | rfl) hxy
  · exact (hxy rfl).elim
  · exact hnot
  · exact fun h ↦ hnot h.symm
  · exact (hxy rfl).elim

/-- The induced subgraph on an independent set `I` has `Nat.card` of connected components equal to
`I.ncard`. -/
theorem natCard_connectedComponent_induce_of_isIndepSet {V : Type*}
    {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    Nat.card (G.induce I).ConnectedComponent = I.ncard := by
  have hbot : G.induce I = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simpa using fun hadj : G.Adj x y ↦ hI hx hy hadj.ne hadj
  have hbij : Function.Bijective (G.induce I).connectedComponentMk :=
    ⟨fun _ _ hxy ↦ by simpa [hbot, reachable_bot] using ConnectedComponent.exact hxy,
      Quot.mk_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_coe_set_eq]

private lemma exists_cut_two_of_ne_top {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ S : Set V, S.ncard + 2 = Nat.card V ∧ Nat.card (G.induce Sᶜ).ConnectedComponent = 2 := by
  obtain ⟨u, v, huv, hnot⟩ := ne_top_iff_exists_not_adj.mp hG
  refine ⟨({u, v} : Set V)ᶜ, ?_, ?_⟩
  · have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
    have hsum := Set.ncard_add_ncard_compl ({u, v} : Set V)
    omega
  · rw [compl_compl, natCard_connectedComponent_induce_of_isIndepSet (isIndepSet_pair hnot),
      Set.ncard_pair huv]

private def induceComplEmptyIso {V : Type*} (G : SimpleGraph V) :
    G.induce (∅ : Set V)ᶜ ≃g G where
  toEquiv := ⟨fun x ↦ x.val, fun x ↦ ⟨x, Set.notMem_empty x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

private def induceComplIsoOfIso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (S : Set V) : G.induce Sᶜ ≃g G'.induce (e '' S)ᶜ where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, fun ⟨_y, hyS, hye⟩ ↦ x.property (e.injective hye ▸ hyS)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun hyS ↦ y.property ⟨e.symm y.val, hyS,
        e.apply_symm_apply y.val⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  map_rel_iff' := e.map_rel_iff

/-- A simple graph `G` on `V` (intended for finite vertex types `[Finite V]`) is `t`-tough
(`t : ℝ`) if every vertex subset `S ⊆ V` whose deletion leaves `2 ≤ Nat.card` connected components
in `G.induce Sᶜ` satisfies `t * c(G - S) ≤ |S|`. -/
def IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
    t * (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) ≤ (S.ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.IsTough`. -/
theorem isTough_def {V : Type*} (G : SimpleGraph V) (t : ℝ) :
    G.IsTough t = ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      t * (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) ≤ (S.ncard : ℝ) := by rfl

/-- Characterization of `SimpleGraph.IsTough`. -/
@[simp, grind =]
theorem isTough_iff {V : Type*} {G : SimpleGraph V} {t : ℝ} :
    G.IsTough t ↔ ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      t * (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) ≤ (S.ncard : ℝ) := by rfl

/-- Finset characterization of `SimpleGraph.IsTough` on a finite vertex type. -/
theorem isTough_iff_finset {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℝ} :
    G.IsTough t ↔ ∀ S : Finset V,
      2 ≤ Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent →
        t * (Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent : ℝ) ≤ (S.card : ℝ) := by
  classical
  cases nonempty_fintype V
  rw [isTough_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · simpa [Set.ncard_coe_finset] using h (S : Set V) hS
  · have hcoe : (S.toFinset : Set V) = S := Set.coe_toFinset S
    have hcard : S.ncard = S.toFinset.card := by
      simpa only [hcoe] using Set.ncard_coe_finset S.toFinset
    rw [← hcoe] at hS ⊢
    simpa [hcoe, hcard] using h S.toFinset hS

/-- Threshold antitonicity: if `t₁ ≤ t₂` and `G` is `t₂`-tough, then `G` is `t₁`-tough. -/
theorem IsTough.anti {V : Type*} {G : SimpleGraph V} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (h : G.IsTough t₂) : G.IsTough t₁ := fun S hS ↦
  (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (h S hS)

/-- Every simple graph is `0`-tough. -/
theorem isTough_zero {V : Type*} (G : SimpleGraph V) : G.IsTough 0 := fun _ _ ↦ by simp

/-- Every simple graph is `t`-tough for any nonpositive threshold `t ≤ 0`. -/
theorem isTough_of_nonpos {V : Type*} {G : SimpleGraph V} {t : ℝ} (ht : t ≤ 0) : G.IsTough t :=
  (isTough_zero G).anti ht

section BasicProps
variable {V : Type*} [Finite V] {G H : SimpleGraph V} {t : ℝ}

/-- Spanning-supergraph monotonicity: for `0 ≤ t`, adding edges preserves `t`-toughness. -/
theorem IsTough.mono (ht : 0 ≤ t) (hGH : G ≤ H) (h : G.IsTough t) : H.IsTough t := fun S hS ↦ by
  have hle := ConnectedComponent.card_le_card_of_le
    (comap_monotone (Embedding.subtype (· ∈ Sᶜ)) hGH)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) ht).trans (h S (hS.trans hle))

private lemma card_connectedComponent_top_compl_le_one (S : Set V) :
    Nat.card ((⊤ : SimpleGraph V).induce Sᶜ).ConnectedComponent ≤ 1 := by
  classical
  have hpre : ((⊤ : SimpleGraph V).induce Sᶜ).Preconnected := fun x y ↦
    if hxy : x = y then hxy ▸ Reachable.rfl
    else Adj.reachable ((top_adj x.val y.val).mpr (Subtype.coe_ne_coe.mpr hxy))
  exact Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent

/-- The complete graph on a finite vertex type is `t`-tough for every real `t`. -/
theorem isTough_top (t : ℝ) : (⊤ : SimpleGraph V).IsTough t := fun S hS ↦ by
  have := card_connectedComponent_top_compl_le_one S; omega

/-- A finite simple graph admits no disconnecting vertex cut `S` with `c(G - S) ≥ 2` if and only
if `G = ⊤`. -/
theorem not_exists_cut_iff_eq_top :
    (∀ S : Set V, Nat.card (G.induce Sᶜ).ConnectedComponent < 2) ↔ G = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h S ↦ by
    subst h; have := card_connectedComponent_top_compl_le_one S; omega⟩
  obtain ⟨S, -, hc⟩ := exists_cut_two_of_ne_top hne; exact absurd (h S) (by omega)

/-- Every induced subgraph `G - S` has at most one connected component if and only if `G = ⊤`. -/
theorem isTough_iff_eq_top_of_subsingleton :
    (∀ S : Set V, Subsingleton (G.induce Sᶜ).ConnectedComponent) ↔ G = ⊤ := by
  rw [← not_exists_cut_iff_eq_top]
  exact forall_congr' fun _ ↦ by rw [← Finite.card_le_one_iff_subsingleton]; omega

/-- A finite simple graph is `t`-tough for all real `t` if and only if it is complete. -/
theorem forall_isTough_iff_eq_top : (∀ t : ℝ, G.IsTough t) ↔ G = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h t ↦ h ▸ isTough_top t⟩
  obtain ⟨S, -, hc⟩ := exists_cut_two_of_ne_top hne
  have hS := h ((S.ncard : ℝ) + 1) S (by omega)
  rw [hc] at hS; push_cast at hS; linarith [Nat.cast_nonneg (α := ℝ) S.ncard]

/-- Any `t`-tough graph with `t > 0` on a nonempty finite vertex type is connected. -/
theorem IsTough.connected [Nonempty V] (ht : 0 < t) (hG : G.IsTough t) : G.Connected := by
  by_contra hnc
  have hne_one : Nat.card G.ConnectedComponent ≠ 1 := mt card_connectedComponent_eq_one_iff.mp hnc
  have hpos : 0 < Nat.card G.ConnectedComponent := Finite.card_pos
  have heq : Nat.card (G.induce (∅ : Set V)ᶜ).ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr (induceComplEmptyIso G).connectedComponentEquiv
  have hc2 : 2 ≤ Nat.card (G.induce (∅ : Set V)ᶜ).ConnectedComponent := by omega
  have hle := hG ∅ hc2
  rw [Set.ncard_empty, Nat.cast_zero] at hle
  have hpos_c : (0 : ℝ) < Nat.card (G.induce (∅ : Set V)ᶜ).ConnectedComponent := by
    exact_mod_cast (show 0 < Nat.card (G.induce (∅ : Set V)ᶜ).ConnectedComponent by omega)
  linarith [mul_pos ht hpos_c]

end BasicProps

private lemma Iso.isTough_imp {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') {t : ℝ} (h : G.IsTough t) : G'.IsTough t := by
  intro S' hS'
  let S : Set V := φ.symm '' S'
  have himg : φ '' S = S' := Set.ext fun y ↦ ⟨fun ⟨_, ⟨z, hz, hzx⟩, hxy⟩ ↦ by
    rwa [← hxy, ← hzx, φ.apply_symm_apply],
    fun hy ↦ ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩
  have hcomp : Nat.card (G.induce Sᶜ).ConnectedComponent =
      Nat.card (G'.induce S'ᶜ).ConnectedComponent := by
    rw [← himg]; exact Nat.card_congr (induceComplIsoOfIso φ S).connectedComponentEquiv
  have hle := h S (by omega)
  rwa [hcomp, Set.ncard_image_of_injective S' φ.symm.injective] at hle

/-- Graph isomorphisms preserve `t`-toughness. -/
theorem Iso.isTough_iff {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {t : ℝ} : G.IsTough t ↔ G'.IsTough t :=
  ⟨e.isTough_imp, e.symm.isTough_imp⟩

/-- The **toughness** `τ(G) ∈ EReal` of a simple graph `G` (intended for `[Finite V]`) is the
extended-real supremum of all real thresholds `t` for which `G` is `t`-tough. -/
noncomputable def toughness {V : Type*} (G : SimpleGraph V) : EReal :=
  sSup (Real.toEReal '' {t : ℝ | G.IsTough t})

/-- Definitional expansion of `SimpleGraph.toughness`. -/
theorem toughness_def {V : Type*} (G : SimpleGraph V) :
    G.toughness = sSup (Real.toEReal '' {t : ℝ | G.IsTough t}) := by rfl

/-- Toughness of every simple graph is nonnegative. -/
theorem zero_le_toughness {V : Type*} (G : SimpleGraph V) : (0 : EReal) ≤ G.toughness := by
  rw [toughness_def, ← EReal.coe_zero]; exact le_sSup ⟨0, isTough_zero G, rfl⟩

/-- If `S ⊆ V` leaves `2 ≤ Nat.card` components and `|S| ≤ t * c(G - S)`, then `G.toughness ≤ t`. -/
theorem toughness_le_of_cut {V : Type*} {G : SimpleGraph V} {t : ℝ} {S : Set V}
    (hS : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent)
    (hle : (S.ncard : ℝ) ≤ t * (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ)) :
    G.toughness ≤ (t : EReal) := by
  rw [toughness_def]; refine sSup_le fun _ ⟨r, hr, heq⟩ ↦ heq ▸ EReal.coe_le_coe_iff.mpr ?_
  have hc_pos : (0 : ℝ) < Nat.card (G.induce Sᶜ).ConnectedComponent := by
    exact_mod_cast (show 0 < Nat.card (G.induce Sᶜ).ConnectedComponent by omega)
  exact le_of_mul_le_mul_right ((hr S hS).trans hle) hc_pos

/-- A real threshold `t` lies at or below `G.toughness` if and only if `G` is `t`-tough. -/
@[simp]
theorem coe_le_toughness_iff {V : Type*} {G : SimpleGraph V} {t : ℝ} :
    (t : EReal) ≤ G.toughness ↔ G.IsTough t := by
  refine ⟨fun h S hS ↦ ?_, fun h ↦ le_sSup ⟨t, h, rfl⟩⟩
  have hc_pos : (0 : ℝ) < Nat.card (G.induce Sᶜ).ConnectedComponent := by
    exact_mod_cast (show 0 < Nat.card (G.induce Sᶜ).ConnectedComponent by omega)
  let q : ℝ := (S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ)
  have hle_q : G.toughness ≤ (q : EReal) :=
    toughness_le_of_cut hS (div_mul_cancel₀ _ hc_pos.ne').symm.le
  exact (le_div_iff₀ hc_pos).mp (EReal.coe_le_coe_iff.mp (h.trans hle_q))

section NumericalProps
variable {V : Type*} [Finite V] {G H : SimpleGraph V}

/-- The toughness of `G` equals `⊤` if and only if `G` is complete. -/
@[simp]
theorem toughness_eq_top_iff : G.toughness = ⊤ ↔ G = ⊤ := by
  refine ⟨fun h ↦ forall_isTough_iff_eq_top.mp fun r ↦ ?_, fun h ↦ ?_⟩
  · rw [← coe_le_toughness_iff, h]; exact le_top
  · subst h; exact (EReal.eq_top_iff_forall_lt _).mpr fun y ↦
      (EReal.coe_lt_coe_iff.mpr (by linarith : y < y + 1)).trans_le
        (coe_le_toughness_iff.mpr (isTough_top (y + 1)))

/-- For any non-complete finite simple graph `G`, `G.toughness` is attained by `|S| / c(G - S)` for
some cutset `S ⊆ V` with `c(G - S) ≥ 2`. -/
theorem exists_cut_toughness_eq_div (hne : G ≠ ⊤) :
    ∃ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent ∧
      G.toughness =
        (((S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) : ℝ) : EReal) := by
  let Cuts : Set (Set V) := {S : Set V | 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent}
  obtain ⟨S₀, -, hc₀⟩ := exists_cut_two_of_ne_top hne
  let ratio : Set V → ℝ := fun S ↦
    (S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ)
  obtain ⟨r, ⟨S, hSC, rfl⟩, hmin⟩ :=
    ((Set.toFinite Cuts).image ratio).exists_minimal (Set.Nonempty.image ratio ⟨S₀, hc₀.ge⟩)
  have hSC2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := hSC
  refine ⟨S, hSC2, le_antisymm ?_ ?_⟩
  · have hc_pos : (0 : ℝ) < Nat.card (G.induce Sᶜ).ConnectedComponent := by
      exact_mod_cast (show 0 < Nat.card (G.induce Sᶜ).ConnectedComponent by omega)
    exact toughness_le_of_cut hSC2 (div_mul_cancel₀ (S.ncard : ℝ) hc_pos.ne').symm.le
  · rw [coe_le_toughness_iff]; intro T hT
    have hcT_pos : (0 : ℝ) < Nat.card (G.induce Tᶜ).ConnectedComponent := by
      exact_mod_cast (show 0 < Nat.card (G.induce Tᶜ).ConnectedComponent by omega)
    have hr_le : ratio S ≤ ratio T :=
      (le_total (ratio S) (ratio T)).elim id fun hge ↦ hmin ⟨T, hT, rfl⟩ hge
    exact (le_div_iff₀ hcT_pos).mp hr_le

/-- A disconnected graph on a nonempty finite vertex type has toughness `0`. -/
theorem toughness_eq_zero_of_not_connected [Nonempty V] (hnc : ¬ G.Connected) : G.toughness = 0 :=
  le_antisymm (sSup_le fun _ ⟨_t, ht, heq⟩ ↦ heq ▸ EReal.coe_nonpos.mpr
    (by_contra fun hpos ↦ hnc (ht.connected (lt_of_not_ge hpos)))) (zero_le_toughness G)

/-- Toughness is monotone with respect to spanning supergraphs. -/
theorem toughness_mono (hGH : G ≤ H) : G.toughness ≤ H.toughness := by
  rw [toughness_def]; refine sSup_le fun _ ⟨t, ht, heq⟩ ↦ heq ▸ ?_
  exact (le_or_gt 0 t).elim (fun h0 ↦ coe_le_toughness_iff.mpr (ht.mono h0 hGH))
    fun hneg ↦ (EReal.coe_nonpos.mpr hneg.le).trans (zero_le_toughness H)

end NumericalProps

/-- Graph isomorphisms preserve numerical toughness. -/
theorem Iso.toughness_eq {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') : G.toughness = G'.toughness := by
  simp only [toughness_def, e.isTough_iff]

end ToughnessBasic

/-! ### 2. Chvátal's Toughness Conjecture -/

section ChvatalConjecture

private lemma Iso.isHamiltonian_imp {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (h : G.IsHamiltonian) :
    H.IsHamiltonian := fun hcard ↦ by
  obtain ⟨a, p, hp⟩ := h (by rwa [Fintype.card_congr φ.toEquiv])
  exact ⟨φ a, p.map φ.toHom, hp.map φ.bijective⟩

private lemma Iso.isHamiltonian_iff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHamiltonian ↔ H.IsHamiltonian :=
  ⟨e.isHamiltonian_imp, e.symm.isHamiltonian_imp⟩

/-- **Chvátal's Toughness Conjecture** (V. Chvátal, *Tough graphs and Hamiltonian circuits*,
Discrete Math. 5 (1973), 215–228): there exists a real constant `t₀` such that every `t₀`-tough
finite simple graph on `n ≥ 3` vertices is Hamiltonian. -/
def ChvatalToughnessConjecture : Prop :=
  ∃ t₀ : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.IsTough t₀ → G.IsHamiltonian

/-- Definitional expansion of `SimpleGraph.ChvatalToughnessConjecture`. -/
theorem chvatalToughnessConjecture_def :
    ChvatalToughnessConjecture =
      ∃ t₀ : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.IsTough t₀ → G.IsHamiltonian := by
  rfl

/-- Equivalence of `SimpleGraph.ChvatalToughnessConjecture` with quantification over all finite
vertex types `V : Type` of cardinality at least `3`. -/
theorem chvatalToughnessConjecture_iff_forall_fintype :
    ChvatalToughnessConjecture ↔
      ∃ t₀ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        3 ≤ Fintype.card V → G.IsTough t₀ → G.IsHamiltonian := by
  refine ⟨fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun V _ _ G hn hG ↦ ?_⟩,
    fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun n G hn hG ↦ ht₀ (Fin n) G (by simpa using hn) hG⟩⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G.comap e.symm ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  exact φ.isHamiltonian_iff.mp (ht₀ (Fintype.card V) (G.comap e.symm) hn (φ.isTough_iff.mpr hG))

end ChvatalConjecture

/-! ### 3. Modular Cycle Arcs, Cyclic Successor Map, and Necessity of `1`-Toughness -/

section CycleSuccessorsAndHamiltonian

namespace Walk

/-- Adjacent modular vertices `c.getVert (i % c.length)` and `c.getVert ((i + 1) % c.length)` along
a cycle `c`. -/
theorem IsCycle.adj_getVert_mod {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (i : ℕ) :
    G.Adj (c.getVert (i % c.length)) (c.getVert ((i + 1) % c.length)) := by
  have hlen := hc.three_le_length
  have hlt : i % c.length < c.length := Nat.mod_lt i (by omega)
  have hadj := c.adj_getVert_succ hlt
  by_cases hlast : i % c.length = c.length - 1
  · have hnext : (i + 1) % c.length = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length),
        show i % c.length + 1 = c.length by omega, Nat.mod_self]
    rw [hnext, Walk.getVert_zero]
    rwa [show i % c.length + 1 = c.length by omega, Walk.getVert_length] at hadj
  · rw [show (i + 1) % c.length = i % c.length + 1 by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length),
        Nat.mod_eq_of_lt (by omega : i % c.length + 1 < c.length)]]
    exact hadj

/-- The forward modular walk of length `m` along a cycle `c` starting at modular index `a`. -/
def IsCycle.arc {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (a : ℕ) : (m : ℕ) → G.Walk (c.getVert (a % c.length)) (c.getVert ((a + m) % c.length))
  | 0 => Walk.nil
  | m + 1 =>
    (Walk.cons (hc.adj_getVert_mod a) (hc.arc (a + 1) m)).copy rfl
      (by rw [Nat.add_assoc, Nat.add_comm 1 m])

/-- Length of `SimpleGraph.Walk.IsCycle.arc`. -/
@[simp]
theorem IsCycle.arc_length {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (a m : ℕ) : (hc.arc a m).length = m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [IsCycle.arc, Walk.length_copy, Walk.length_cons, ih (a + 1)]

/-- Support list of `SimpleGraph.Walk.IsCycle.arc`. -/
theorem IsCycle.arc_support {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (a m : ℕ) :
    (hc.arc a m).support =
      (List.range (m + 1)).map (fun j ↦ c.getVert ((a + j) % c.length)) := by
  induction m generalizing a with
  | zero => simp [IsCycle.arc]
  | succ m ih =>
    simp only [IsCycle.arc, Walk.support_copy, Walk.support_cons, ih (a + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2
    exact List.map_congr_left fun j _ ↦ by rw [show a + 1 + (j + 1) = a + (j + 1 + 1) by omega]

/-- Membership in `(hc.arc a m).support`. -/
theorem IsCycle.mem_arc_support {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {a m : ℕ} {x : V} :
    x ∈ (hc.arc a m).support ↔ ∃ j ≤ m, x = c.getVert ((a + j) % c.length) := by
  rw [hc.arc_support, List.mem_map]; simp [List.mem_range, eq_comm]

/-- Every modular arc of length `m < c.length` along a cycle `c` is a simple path. -/
theorem IsCycle.arc_isPath {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (a m : ℕ) (hm : m < c.length) : (hc.arc a m).IsPath := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have hmod_lt : ∀ x, x % c.length < c.length :=
    fun x ↦ Nat.mod_lt x (by omega)
  have h_ord : ∀ i j, i ≤ j → j < m + 1 → (a + i) % c.length = (a + j) % c.length → i = j := by
    intro i j hij hj hmod
    have hdvd : c.length ∣ (j - i) := by
      simpa [show a + j - (a + i) = j - i by omega] using
        (Nat.modEq_iff_dvd' (by omega : a + i ≤ a + j)).mp hmod
    by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  refine Walk.IsPath.mk' ?_
  rw [hc.arc_support]; refine List.nodup_range.map_on fun i hi j hj heq ↦ ?_
  rw [List.mem_range] at hi hj
  have hmod := hc.getVert_injOn' (hmod_lt _) (hmod_lt _) heq
  rcases le_total i j with hle | hle
  · exact h_ord i j hle hj hmod
  · exact (h_ord j i hle hi hmod.symm).symm

/-- The cyclic successor map `σ : V → V` associated to a closed walk `c : G.Walk u u`: sends
`c.getVert i` (`i < c.length`) to `c.getVert ((i + 1) % c.length)` and fixes vertices outside
`{x | ∃ i < c.length, c.getVert i = x}`. -/
noncomputable def cycleSucc {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u) (x : V) :
    V := by
  classical
  exact if h : ∃ i < c.length, c.getVert i = x then c.getVert ((h.choose + 1) % c.length) else x

/-- Definitional expansion of `SimpleGraph.Walk.cycleSucc`. -/
theorem cycleSucc_def {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u) (x : V) :
    c.cycleSucc x = (by
      classical
      exact if h : ∃ i < c.length, c.getVert i = x then c.getVert ((h.choose + 1) % c.length)
        else x) := by rfl

/-- Vertices outside `c.support` are fixed by `c.cycleSucc`. -/
theorem cycleSucc_of_notMem {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u} {x : V}
    (hx : x ∉ c.support) : c.cycleSucc x = x := by
  classical
  rw [cycleSucc_def]; split_ifs with h
  · obtain ⟨i, _, rfl⟩ := h; exact (hx (c.getVert_mem_support i)).elim
  · rfl

section CycleSuccProps
variable {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}

/-- Along a cycle `c`, `c.cycleSucc` shifts modular vertex indices by `+ 1`. -/
theorem IsCycle.cycleSucc_getVert_mod (hc : c.IsCycle) (i : ℕ) :
    c.cycleSucc (c.getVert (i % c.length)) = c.getVert ((i + 1) % c.length) := by
  classical
  have hlen := hc.three_le_length
  have hlt : i % c.length < c.length := Nat.mod_lt i (by omega)
  rw [cycleSucc_def]; split_ifs with h
  · obtain ⟨hj_lt, hj_eq⟩ := h.choose_spec
    have hjeq : h.choose = i % c.length :=
      hc.getVert_injOn' hj_lt hlt hj_eq
    rw [hjeq, Nat.mod_add_mod]
  · exact (h ⟨i % c.length, hlt, rfl⟩).elim

/-- Along a cycle `c`, `c.cycleSucc (c.getVert i) = c.getVert ((i + 1) % c.length)` for
`i < c.length`. -/
theorem IsCycle.cycleSucc_getVert (hc : c.IsCycle) {i : ℕ} (hi : i < c.length) :
    c.cycleSucc (c.getVert i) = c.getVert ((i + 1) % c.length) := by
  simpa [Nat.mod_eq_of_lt hi] using hc.cycleSucc_getVert_mod i

/-- Membership in `c.support` is preserved by `c.cycleSucc`. -/
theorem IsCycle.mem_support_cycleSucc_iff (hc : c.IsCycle) {x : V} :
    c.cycleSucc x ∈ c.support ↔ x ∈ c.support := by
  refine ⟨fun h ↦ by_contra fun hx ↦ hx ((cycleSucc_of_notMem hx) ▸ h), fun hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := hc.exists_getVert_eq hx
  rw [hc.cycleSucc_getVert hi]; exact c.getVert_mem_support _

/-- Every vertex of a cycle `c` is adjacent in `G` to its cyclic successor `c.cycleSucc x`. -/
theorem IsCycle.adj_cycleSucc (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    G.Adj x (c.cycleSucc x) := by
  obtain ⟨i, hi, rfl⟩ := hc.exists_getVert_eq hx
  rw [hc.cycleSucc_getVert hi]; simpa [Nat.mod_eq_of_lt hi] using hc.adj_getVert_mod i

/-- No vertex on a cycle equals its own cyclic successor. -/
theorem IsCycle.cycleSucc_ne_self (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    c.cycleSucc x ≠ x :=
  (hc.adj_cycleSucc hx).ne'

/-- On any cycle `c`, `c.cycleSucc` is injective on `V`. -/
theorem IsCycle.cycleSucc_injective (hc : c.IsCycle) : Function.Injective c.cycleSucc := by
  have hlen := hc.three_le_length
  intro x y hxy
  by_cases hx : x ∈ c.support
  · have hy : y ∈ c.support :=
      (hc.mem_support_cycleSucc_iff).mp (hxy ▸ (hc.mem_support_cycleSucc_iff).mpr hx)
    obtain ⟨i, hi, rfl⟩ := hc.exists_getVert_eq hx
    obtain ⟨j, hj, rfl⟩ := hc.exists_getVert_eq hy
    rw [hc.cycleSucc_getVert hi, hc.cycleSucc_getVert hj] at hxy
    have hmod : (i + 1) % c.length = (j + 1) % c.length :=
      hc.getVert_injOn' (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hxy
    have hstep : ∀ k < c.length, (k + 1) % c.length = if k + 1 = c.length then 0 else k + 1 := by
      intro k hk; split_ifs with h; · simp [h]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hstep i hi, hstep j hj] at hmod
    have hij : i = j := by split_ifs at hmod <;> omega
    rw [hij]
  · have hy : y ∉ c.support := fun hy ↦
      hx ((hc.mem_support_cycleSucc_iff).mp (hxy.symm ▸ (hc.mem_support_cycleSucc_iff).mpr hy))
    rwa [cycleSucc_of_notMem hx, cycleSucc_of_notMem hy] at hxy

/-- On any cycle `c`, `c.cycleSucc` is bijective on `V`. -/
theorem IsCycle.cycleSucc_bijective (hc : c.IsCycle) : Function.Bijective c.cycleSucc := by
  have hlen := hc.three_le_length
  refine ⟨hc.cycleSucc_injective, fun y ↦ ?_⟩
  by_cases hy : y ∈ c.support
  · obtain ⟨j, hj, rfl⟩ := hc.exists_getVert_eq hy
    refine ⟨c.getVert ((j + c.length - 1) % c.length), ?_⟩
    rw [hc.cycleSucc_getVert_mod, show (j + c.length - 1) + 1 = j + c.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · exact ⟨y, cycleSucc_of_notMem hy⟩

/-- `c.cycleSucc` restricts to a bijection from `{x | x ∈ c.support}` onto itself. -/
theorem IsCycle.bijOn_cycleSucc (hc : c.IsCycle) :
    Set.BijOn c.cycleSucc {x | x ∈ c.support} {x | x ∈ c.support} :=
  ⟨fun _ hx ↦ (hc.mem_support_cycleSucc_iff).mpr hx, hc.cycleSucc_injective.injOn, fun y hy ↦ by
    obtain ⟨x, rfl⟩ := hc.cycleSucc_bijective.surjective y
    exact ⟨x, (hc.mem_support_cycleSucc_iff).mp hy, rfl⟩⟩

end CycleSuccProps

/-- Any graph admitting a Hamiltonian cycle is `1`-tough. -/
theorem IsHamiltonianCycle.isTough_one {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsHamiltonianCycle) : G.IsTough 1 := by
  classical
  intro S hcomp; rw [one_mul]
  have hlen := hc.isCycle.three_le_length
  have hS_ne : S.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; rintro rfl
    have hconn : (G.induce (∅ : Set V)ᶜ).Connected :=
      (induceComplEmptyIso G).symm.connected_iff.mp hc.connected
    have h1 := card_connectedComponent_eq_one_iff.mpr hconn; omega
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨j₀, hj₀, rfl⟩ := hc.isCycle.exists_getVert_eq (hc.mem_support s₀)
  have hex_exit : ∀ K : (G.induce Sᶜ).ConnectedComponent,
      ∃ (w : ↑Sᶜ) (s : ↑S), (G.induce Sᶜ).connectedComponentMk w = K ∧
        c.cycleSucc w.val = s.val := by
    intro K
    obtain ⟨uK, huK⟩ := K.exists_rep
    obtain ⟨iK, hiK, hiK_eq⟩ := hc.isCycle.exists_getVert_eq (hc.mem_support uK.val)
    have hex_m : ∃ m, 1 ≤ m ∧ c.getVert ((iK + m) % c.length) ∈ S := by
      let m₀ := (j₀ + c.length - iK) % c.length
      have hm₀_mod : (iK + m₀) % c.length = j₀ := by
        have h1 : (iK + (j₀ + c.length - iK)) % c.length = j₀ := by
          rw [show iK + (j₀ + c.length - iK) = j₀ + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj₀]
        simpa [m₀, Nat.add_mod] using h1
      have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
        rw [h0, Nat.add_zero,
          Nat.mod_eq_of_lt hiK] at hm₀_mod; exact uK.property (hiK_eq ▸ hm₀_mod ▸ hs₀)
      exact ⟨m₀, by omega, hm₀_mod ▸ hs₀⟩
    let mK := Nat.find hex_m
    obtain ⟨hmK1, hsK⟩ := Nat.find_spec hex_m
    have hall_compl : ∀ r ≤ mK - 1, c.getVert ((iK + r) % c.length) ∈ Sᶜ := fun r hr ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [Nat.mod_eq_of_lt hiK, hiK_eq]
      · exact fun hmem ↦ Nat.find_min hex_m (by omega : r < mK) ⟨hrpos, hmem⟩
    let arc := hc.isCycle.arc iK (mK - 1)
    have harc_S : ∀ z ∈ arc.support, z ∈ Sᶜ := fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := (hc.isCycle.mem_arc_support).mp hz; exact hall_compl r hr
    let w_val := c.getVert ((iK + (mK - 1)) % c.length)
    have hw_mem : w_val ∈ Sᶜ := hall_compl (mK - 1) le_rfl
    have hreach : (G.induce Sᶜ).Reachable ⟨c.getVert (iK % c.length), hall_compl 0 (by omega)⟩
        ⟨w_val, hw_mem⟩ := ⟨arc.induce Sᶜ harc_S⟩
    have hu_eq : (⟨c.getVert (iK % c.length), hall_compl 0 (by omega)⟩ : ↑Sᶜ) = uK :=
      Subtype.ext (by simp [Nat.mod_eq_of_lt hiK, hiK_eq])
    rw [hu_eq] at hreach
    refine ⟨⟨w_val, hw_mem⟩, ⟨c.getVert ((iK + mK) % c.length), hsK⟩,
      huK ▸ ConnectedComponent.sound hreach.symm, ?_⟩
    dsimp [w_val]; rw [hc.isCycle.cycleSucc_getVert_mod]; congr 2; omega
  choose wF sF hmkF hsuccF using hex_exit
  have hinj : Function.Injective sF := fun K₁ K₂ hEq ↦ by
    have hw_eq : (wF K₁).val = (wF K₂).val :=
      hc.isCycle.cycleSucc_injective (by rw [hsuccF K₁, hsuccF K₂, congrArg Subtype.val hEq])
    rw [← hmkF K₁, ← hmkF K₂, Subtype.ext hw_eq]
  have hle_nat : Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard := by
    rw [← Nat.card_coe_set_eq S]; exact Nat.card_le_card_of_injective sF hinj
  exact_mod_cast hle_nat

end Walk

/-- **Necessity of `1`-toughness for Hamiltonian graphs**: every finite Hamiltonian simple graph
is `1`-tough. -/
theorem IsHamiltonian.isTough_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : G.IsHamiltonian) : G.IsTough 1 := by
  by_cases hcard1 : Fintype.card V = 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    intro S hS
    have hle := Finite.card_le_one_iff_subsingleton.mpr
      (inferInstance : Subsingleton (G.induce Sᶜ).ConnectedComponent)
    omega
  · obtain ⟨_, _, hc⟩ := h hcard1; exact hc.isTough_one

end CycleSuccessorsAndHamiltonian

/-! ### 4. Vertex Connectivity and Independence Number Bounds -/

section ConnectivityAndIndep
variable {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℝ}

/-- A non-complete `t`-tough finite simple graph has at least `⌈2 * t⌉₊ + 2` vertices. -/
theorem IsTough.ceil_two_mul_add_two_le_natCard (ht : G.IsTough t) (hne : G ≠ ⊤) :
    ⌈2 * t⌉₊ + 2 ≤ Nat.card V := by
  obtain ⟨S, hS_card, hc⟩ := exists_cut_two_of_ne_top hne
  have hle := ht S (by omega)
  rw [hc] at hle; push_cast at hle
  have hceil : ⌈2 * t⌉₊ ≤ S.ncard := Nat.ceil_le.mpr (by linarith)
  omega

/-- A non-complete `t`-tough finite simple graph has at least `⌈2 * t⌉₊ + 1` vertices. -/
theorem IsTough.ceil_two_mul_add_one_le_natCard (ht : G.IsTough t) (hne : G ≠ ⊤) :
    ⌈2 * t⌉₊ + 1 ≤ Nat.card V := by
  have := ht.ceil_two_mul_add_two_le_natCard hne; omega

/-- **Chvátal's vertex-connectivity bound** (predicate form): every non-complete `t`-tough finite
simple graph is `⌈2 * t⌉₊`-vertex-connected. -/
theorem IsTough.isVertexConnected_ceil_two_mul (ht : G.IsTough t) (hne : G ≠ ⊤) :
    G.IsVertexConnected ⌈2 * t⌉₊ := by
  have hcard := ht.ceil_two_mul_add_two_le_natCard hne
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard]; exact_mod_cast (show ⌈2 * t⌉₊ + 1 ≤ Nat.card V by omega)
  · rw [← Set.coe_ncard_eq_encard, Nat.cast_lt] at hs
    have ht_pos : 0 < t := by have := Nat.ceil_pos.mp (by omega : 0 < ⌈2 * t⌉₊); linarith
    have hs_lt : (s.ncard : ℝ) < 2 * t := Nat.lt_ceil.mp hs
    have hcompl_pos : 0 < sᶜ.ncard := by have := Set.ncard_add_ncard_compl s; omega
    have : Nonempty ↑sᶜ := Set.nonempty_coe_sort.mpr (Set.nonempty_of_ncard_ne_zero (by omega))
    by_contra hnot_pre
    have hne1 : Nat.card (G.induce sᶜ).ConnectedComponent ≠ 1 :=
      mt card_connectedComponent_eq_one_iff.mp (fun hc ↦ hnot_pre hc.preconnected)
    have hpos_c : 0 < Nat.card (G.induce sᶜ).ConnectedComponent := Finite.card_pos
    have hc2 : 2 ≤ Nat.card (G.induce sᶜ).ConnectedComponent := by omega
    have hle := ht s hc2
    have hc2_real : (2 : ℝ) ≤ Nat.card (G.induce sᶜ).ConnectedComponent := by exact_mod_cast hc2
    nlinarith

/-- **Chvátal's vertex-connectivity bound** (numerical form): for any non-complete `t`-tough finite
simple graph `G`, `(⌈2 * t⌉₊ : ℕ∞) ≤ G.vertexConnectivity`. -/
theorem IsTough.ceil_two_mul_le_vertexConnectivity (ht : G.IsTough t) (hne : G ≠ ⊤) :
    (⌈2 * t⌉₊ : ℕ∞) ≤ G.vertexConnectivity := by
  have hcard := ht.ceil_two_mul_add_two_le_natCard hne
  have : Nonempty V := Finite.card_pos_iff.mp (by omega)
  exact (isVertexConnected_iff_le_vertexConnectivity ⌈2 * t⌉₊).mp
    (ht.isVertexConnected_ceil_two_mul hne)

/-- Every non-complete `k`-tough finite simple graph (`k : ℕ`) is `(2 * k)`-vertex-connected. -/
theorem IsTough.isVertexConnected_two_mul {k : ℕ} (ht : G.IsTough k) (hne : G ≠ ⊤) :
    G.IsVertexConnected (2 * k) := by
  have hceil : ⌈2 * (k : ℝ)⌉₊ = 2 * k := by
    rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  simpa [hceil] using ht.isVertexConnected_ceil_two_mul hne

/-- **Independent-set order bound** (`Set` form): if `G` is `t`-tough and `I ⊆ V` is an independent
set with `2 ≤ I.ncard`, then `(t + 1) * |I| ≤ |V|`. -/
theorem IsTough.mul_ncard_le_natCard_of_isIndepSet {I : Set V} (ht : G.IsTough t)
    (hI : G.IsIndepSet I) (hcard : 2 ≤ I.ncard) :
    (t + 1) * (I.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
  have hc : Nat.card (G.induce Iᶜᶜ).ConnectedComponent = I.ncard := by
    rw [compl_compl, natCard_connectedComponent_induce_of_isIndepSet hI]
  have hle := ht Iᶜ (by omega); rw [hc] at hle
  have hsum : (I.ncard : ℝ) + (Iᶜ.ncard : ℝ) = (Nat.card V : ℝ) := by
    exact_mod_cast Set.ncard_add_ncard_compl I
  linarith

/-- **Independent-set order bound** (`Finset` form): if `G` is `t`-tough and `I : Finset W` is an
independent set with `2 ≤ I.card`, then `(t + 1) * |I| ≤ |W|`. -/
theorem IsTough.mul_card_le_card_of_isIndepSet {W : Type*} [Fintype W] {G' : SimpleGraph W}
    {I : Finset W} (ht : G'.IsTough t) (hI : G'.IsIndepSet (I : Set W)) (hcard : 2 ≤ I.card) :
    (t + 1) * (I.card : ℝ) ≤ (Fintype.card W : ℝ) := by
  simpa [Set.ncard_coe_finset, Nat.card_eq_fintype_card] using
    ht.mul_ncard_le_natCard_of_isIndepSet hI (by simpa [Set.ncard_coe_finset] using hcard)

/-- If `G` is `t`-tough and `2 ≤ G.indepNum`, then `(t + 1) * α(G) ≤ |V|`. -/
theorem IsTough.mul_indepNum_le_natCard (ht : G.IsTough t) (hα : 2 ≤ G.indepNum) :
    (t + 1) * (G.indepNum : ℝ) ≤ (Nat.card V : ℝ) := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hcard : (s : Set V).ncard = G.indepNum := by rw [Set.ncard_coe_finset, hs.card_eq]
  rw [← hcard]; exact ht.mul_ncard_le_natCard_of_isIndepSet hs.isIndepSet (by omega)

/-- If `G` is `t`-tough with `-1 < t` and `2 ≤ G.indepNum`, then `α(G) ≤ |V| / (t + 1)`. -/
theorem IsTough.indepNum_le_div (ht : G.IsTough t) (ht1 : -1 < t) (hα : 2 ≤ G.indepNum) :
    (G.indepNum : ℝ) ≤ (Nat.card V : ℝ) / (t + 1) := by
  rw [le_div_iff₀ (by linarith)]; simpa [mul_comm] using ht.mul_indepNum_le_natCard hα

end ConnectivityAndIndep

end SimpleGraph
