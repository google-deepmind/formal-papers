module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BukhConlon
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.ThetaGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteCycleLayer
import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faudree–Simonovits Upper Bound and Bukh–Conlon Order-of-Magnitude for Theta Graphs

This module establishes the Faudree–Simonovits extremal upper bound and the matching
Bukh–Conlon lower bound for uniform theta graphs $\theta_{\ell, t}$
(`PaperLib.SimpleGraph.thetaGraph (fun _ : Fin t ↦ ℓ)`), yielding the tight order of magnitude
$\mathrm{ex}(n, \theta_{\ell, t}) = \Theta(n^{1 + 1/\ell})$ for every $\ell \ge 2$ and
sufficiently large $t$, proved entirely under standard Lean axioms.

1. **Path endpoints rooted graph and theta-graph realization**:
   `SimpleGraph.pathGraphEndpoints ℓ := {0, ℓ}` in `pathGraph (ℓ + 1)` has rooted density
   $\ell / (\ell - 1)$, is balanced (`SimpleGraph.IsBalancedRooted`), is independent for
   $\ell \ge 2$, and its $t$-th rooted power is isomorphic to `thetaGraph (fun _ : Fin t ↦ ℓ)`
   for $\ell \ge 2$ (and also for $\ell = 1, t \ge 1$; an explicit empty-homomorphism witness
   shows $\ell = 1, t = 0$ is excluded). We also prove bipartiteness of `thetaGraph (fun _ ↦ ℓ)`
   for all $\ell, t \in \mathbb{N}$.
2. **Faudree–Simonovits theorem (direct BFS proof)**:
   In a finite bipartite $\theta_{\ell, t}$-free graph ($\ell \ge 2$, $t \ge 1$), adjacent BFS
   layers satisfy $e(L_j, L_{j+1}) \le (M + 1)^j (|L_j| + |L_{j+1}|)$ for $1 \le j \le \ell - 1$
   with $M = t(\ell + 2) + 2$, via ancestor coloring and a pruned one-representative-per-color
   bipartite subgraph $K^*$. Max-cut bipartition, minimum-degree peeling, and BFS expansion give
   $\mathrm{ex}(n, \theta_{\ell, t}) \le 10 (M + 1)^\ell n^{1 + 1/\ell}$.
3. **Bukh–Conlon $\Theta(n^{1 + 1/\ell})$ theorem and witnesses**:
   Combining the Faudree–Simonovits upper bound with
   `SimpleGraph.exists_le_extremalNumber_rootedPower` gives
   $\mathrm{ex}(n, \theta_{\ell, t}) = \Theta(n^{1 + 1/\ell})$ for all $\ell \ge 2$ and
   $t \ge t_0(\ell)$, together with concrete witnesses via $\theta_{2,2} \simeq C_4$.

## Main declarations

* `SimpleGraph.pathGraphEndpoints`, `SimpleGraph.pathGraphEndpoints_def`,
  `SimpleGraph.mem_pathGraphEndpoints_iff`, `SimpleGraph.card_pathGraphEndpoints`,
  `SimpleGraph.card_univ_sdiff_pathGraphEndpoints`,
  `SimpleGraph.rootedDensity_pathGraphEndpoints`,
  `SimpleGraph.isBalancedRooted_pathGraphEndpoints`, `SimpleGraph.isIndepSet_pathGraphEndpoints`.
* `SimpleGraph.thetaGraphIsoRootedPowerPathGraph`,
  `SimpleGraph.thetaGraphIsoRootedPowerPathGraphOfPos`,
  `SimpleGraph.isEmpty_thetaGraph_iso_rootedPower_one_zero`,
  `SimpleGraph.thetaGraphConstColoring`, `SimpleGraph.isBipartite_thetaGraph_const`.
* `SimpleGraph.card_edgeFinset_induce_bfsLayers_le_of_free_thetaGraph`,
  `SimpleGraph.card_edgeFinset_le_of_free_thetaGraph`,
  `SimpleGraph.exists_card_edgeFinset_le_of_free_thetaGraph`,
  `SimpleGraph.extremalNumber_thetaGraph_le`,
  `SimpleGraph.exists_extremalNumber_thetaGraph_le`,
  `SimpleGraph.exists_extremalNumber_thetaGraph_theta`.
* `SimpleGraph.thetaGraphTwoTwoIsoCycleFour`,
  `SimpleGraph.free_thetaGraph_two_two_completeBipartiteGraph_one_three`,
  `SimpleGraph.not_free_thetaGraph_two_two_completeBipartiteGraph_two_two`.

## References

- R. J. Faudree and M. Simonovits, *On a class of degenerate extremal graph problems*,
  Combinatorica **3** (1983), 83–93.
- B. Bukh and D. Conlon, *Rational exponents in extremal graph theory*, J. Eur. Math. Soc.
  (JEMS) **20** (2018), 1747–1757.
* David Conlon, Oliver Janzer, *Rational exponents near two*, arXiv:2203.03375 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset PaperLib.SimpleGraph

namespace SimpleGraph

/-! ### 1. Path Endpoints Rooted Graph and Theta-Graph Isomorphism -/

section PathEndpointsRooted

/-- The two-endpoint root set `{0, ℓ}` of `pathGraph (ℓ + 1)`. -/
def pathGraphEndpoints (ℓ : ℕ) : Finset (Fin (ℓ + 1)) :=
  {0, ⟨ℓ, Nat.lt_succ_self ℓ⟩}

/-- Definitional expansion of `SimpleGraph.pathGraphEndpoints`. -/
lemma pathGraphEndpoints_def (ℓ : ℕ) :
    pathGraphEndpoints ℓ = {0, ⟨ℓ, Nat.lt_succ_self ℓ⟩} := by rfl

/-- Membership characterization for `SimpleGraph.pathGraphEndpoints`. -/
@[simp, grind =]
lemma mem_pathGraphEndpoints_iff (ℓ : ℕ) (v : Fin (ℓ + 1)) :
    v ∈ pathGraphEndpoints ℓ ↔ v = 0 ∨ v = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
  rw [pathGraphEndpoints_def, Finset.mem_insert, Finset.mem_singleton]

/-- When `1 ≤ ℓ`, `pathGraphEndpoints ℓ` has cardinality `2`. -/
theorem card_pathGraphEndpoints {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : #(pathGraphEndpoints ℓ) = 2 := by
  have hne : (0 : Fin (ℓ + 1)) ≠ ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  rw [pathGraphEndpoints_def, Finset.card_pair hne]

/-- When `1 ≤ ℓ`, there are `ℓ - 1` internal vertices outside `pathGraphEndpoints ℓ`. -/
theorem card_univ_sdiff_pathGraphEndpoints {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    #(Finset.univ \ pathGraphEndpoints ℓ) = ℓ - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_pathGraphEndpoints hℓ]
  omega

private lemma incidentEdgeFinset_pathGraph_univ_sdiff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (pathGraph (ℓ + 1)).incidentEdgeFinset (Finset.univ \ pathGraphEndpoints ℓ) =
      (pathGraph (ℓ + 1)).edgeFinset := by
  ext e
  refine ⟨fun he ↦ (mem_incidentEdgeFinset.mp he).1, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hadj : (pathGraph (ℓ + 1)).Adj a b := mem_edgeFinset.mp he
  rw [pathGraph_adj] at hadj
  refine mem_incidentEdgeFinset.mpr ⟨he, ?_⟩
  by_cases ha : a ∈ pathGraphEndpoints ℓ
  · refine ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hb ↦ ?_⟩, Sym2.mem_mk_right a b⟩
    rw [mem_pathGraphEndpoints_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hadj with h | h
    all_goals simp only [Fin.val_zero] at h
    all_goals omega
  · exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, Sym2.mem_mk_left a b⟩

private lemma card_edgeFinset_pathGraph (ℓ : ℕ) : #(pathGraph (ℓ + 1)).edgeFinset = ℓ := by
  refine (Finset.card_bij (fun (i : Fin ℓ) _ ↦
      s((⟨i.val, by omega⟩ : Fin (ℓ + 1)), ⟨i.val + 1, by omega⟩))
    (fun i _ ↦ by rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; exact Or.inl rfl)
    (fun i _ j _ hij ↦ ?_) (fun e he ↦ ?_)).symm.trans (Finset.card_fin ℓ)
  · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa only using congrArg Fin.val h1)
    · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
      simp only at hv1 hv2; omega
  · induction e using Sym2.ind with | _ a b =>
    rcases pathGraph_adj.mp (mem_edgeFinset.mp he) with hab | hba
    · dsimp only at hab
      exact ⟨⟨a.val, by have := b.isLt; omega⟩, mem_univ _,
        Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext hab⟩)⟩
    · dsimp only at hba
      exact ⟨⟨b.val, by have := a.isLt; omega⟩, mem_univ _,
        Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext hba⟩)⟩

/-- For `2 ≤ ℓ`, the rooted density of `pathGraph (ℓ + 1)` at `pathGraphEndpoints ℓ` equals
`ℓ / (ℓ - 1)`. -/
theorem rootedDensity_pathGraphEndpoints {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) = (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by
  rw [rootedDensity_def, rootedDensityOn_def, incidentEdgeFinset_pathGraph_univ_sdiff hℓ,
    card_edgeFinset_pathGraph, card_univ_sdiff_pathGraphEndpoints (by omega),
    Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]

/-- For `2 ≤ ℓ`, `(pathGraph (ℓ + 1), pathGraphEndpoints ℓ)` is a balanced rooted graph. -/
theorem isBalancedRooted_pathGraphEndpoints {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (pathGraph (ℓ + 1)).IsBalancedRooted (pathGraphEndpoints ℓ) := by
  rw [isBalancedRooted_iff_mul_le]
  let U : Finset (Fin (ℓ + 1)) := Finset.univ \ pathGraphEndpoints ℓ
  refine ⟨⟨0, by simp⟩, ⟨⟨1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    rw [mem_pathGraphEndpoints_iff]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;> simp at hv; omega⟩⟩, fun S hSU ↦ ?_⟩
  by_cases hSne : S.Nonempty
  · have hS_le : #S ≤ ℓ - 1 :=
      (Finset.card_le_card hSU).trans_eq (card_univ_sdiff_pathGraphEndpoints (by omega))
    have hmem_range : ∀ v ∈ S, 1 ≤ v.val ∧ v.val ≤ ℓ - 1 := fun v hv ↦ by
      have hvU := Finset.mem_sdiff.mp (hSU hv)
      rw [mem_pathGraphEndpoints_iff, not_or] at hvU
      have hv0 : v.val ≠ 0 := fun h ↦ hvU.2.1 (Fin.ext h)
      have hvℓ : v.val ≠ ℓ := fun h ↦ hvU.2.2 (Fin.ext h)
      have hvlt := v.isLt; omega
    let m : Fin (ℓ + 1) := S.min' hSne
    have hm_mem : m ∈ S := Finset.min'_mem S hSne
    have hm_range := hmem_range m hm_mem
    let rightEdge : Fin (ℓ + 1) → Sym2 (Fin (ℓ + 1)) := fun v ↦
      s(v, (⟨(v.val + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ)⟩ : Fin (ℓ + 1)))
    have hright_mod : ∀ v ∈ S, (v.val + 1) % (ℓ + 1) = v.val + 1 := fun v hv ↦
      Nat.mod_eq_of_lt (by have := hmem_range v hv; omega)
    have hright_mem : ∀ v ∈ S, rightEdge v ∈ (pathGraph (ℓ + 1)).incidentEdgeFinset S :=
      fun v hv ↦ mem_incidentEdgeFinset.mpr
        ⟨mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl (by simp [hright_mod v hv]))),
          v, hv, Sym2.mem_mk_left _ _⟩
    have hright_inj : Set.InjOn rightEdge S := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hval1 := congrArg Fin.val h1; have hval2 := congrArg Fin.val h2
        simp only [hright_mod v₁ hv₁, hright_mod v₂ hv₂] at hval1 hval2; omega
    let leftEdge : Sym2 (Fin (ℓ + 1)) := s((⟨m.val - 1, by omega⟩ : Fin (ℓ + 1)), m)
    have hleft_mem : leftEdge ∈ (pathGraph (ℓ + 1)).incidentEdgeFinset S :=
      mem_incidentEdgeFinset.mpr
        ⟨mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl (by change (m.val - 1) + 1 = m.val; omega))),
          m, hm_mem, Sym2.mem_mk_right _ _⟩
    have hleft_not : leftEdge ∉ S.image rightEdge := fun hmem ↦ by
      obtain ⟨v, hvS, heq⟩ := Finset.mem_image.mp hmem
      have hmv : m.val ≤ v.val := Finset.min'_le S v hvS
      have hrm := hright_mod v hvS
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hv2 := congrArg Fin.val h2; simp only [hrm] at hv2; omega
      · have hv2 := congrArg Fin.val h2; simp only [hrm] at hv2
        change v.val + 1 = m.val - 1 at hv2; omega
    have hcard_inc : #S + 1 ≤ #((pathGraph (ℓ + 1)).incidentEdgeFinset S) := by
      rw [← Finset.card_image_of_injOn hright_inj, ← Finset.card_insert_of_notMem hleft_not]
      exact Finset.card_le_card fun e he ↦ (Finset.mem_insert.mp he).elim
        (fun h ↦ h ▸ hleft_mem)
        (fun h ↦ by obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp h; exact hright_mem v hvS)
    rw [incidentEdgeFinset_pathGraph_univ_sdiff hℓ, card_edgeFinset_pathGraph,
      card_univ_sdiff_pathGraphEndpoints (by omega)]
    calc ℓ * #S = (ℓ - 1) * #S + #S := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left #S (by omega))]
      _ ≤ (ℓ - 1) * #S + (ℓ - 1) := Nat.add_le_add_left hS_le _
      _ = (#S + 1) * (ℓ - 1) := by ring
      _ ≤ #((pathGraph (ℓ + 1)).incidentEdgeFinset S) * (ℓ - 1) :=
          Nat.mul_le_mul_right (ℓ - 1) hcard_inc
  · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]

/-- For `2 ≤ ℓ`, `pathGraphEndpoints ℓ` is an independent set in `pathGraph (ℓ + 1)`. -/
theorem isIndepSet_pathGraphEndpoints {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (pathGraph (ℓ + 1)).IsIndepSet (pathGraphEndpoints ℓ : Set (Fin (ℓ + 1))) := by
  intro u hu v hv huv hadj
  rw [Finset.mem_coe, mem_pathGraphEndpoints_iff] at hu hv; rw [pathGraph_adj] at hadj
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact huv rfl
  · rcases hadj with h | h <;> simp only [Fin.val_zero] at h <;> omega
  · rcases hadj with h | h <;> simp only [Fin.val_zero] at h <;> omega
  · exact huv rfl

private def thetaToRooted (ℓ t : ℕ) :
    (Fin 2 ⊕ Σ _ : Fin t, Fin (ℓ - 1)) → RootedPowerVertex (pathGraphEndpoints ℓ) t
  | .inl 0 => .inl ⟨0, by simp⟩
  | .inl 1 => .inl ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, by simp⟩
  | .inr ⟨e, i⟩ => .inr (e, ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by
      rw [mem_pathGraphEndpoints_iff, not_or]; have hi := i.isLt
      exact ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv,
        fun h ↦ by have hv := congrArg Fin.val h; simp only at hv; omega⟩⟩)

private def rootedToTheta (ℓ t : ℕ) :
    RootedPowerVertex (pathGraphEndpoints ℓ) t → (Fin 2 ⊕ Σ _ : Fin t, Fin (ℓ - 1))
  | .inl ⟨v, _⟩ => if v = 0 then .inl 0 else .inl 1
  | .inr (e, ⟨v, hv⟩) => .inr ⟨e, ⟨v.val - 1, by
      rw [mem_pathGraphEndpoints_iff, not_or] at hv
      have hv0 : v.val ≠ 0 := fun h ↦ hv.1 (Fin.ext h)
      have hvℓ : v.val ≠ ℓ := fun h ↦ hv.2 (Fin.ext h)
      have hvlt := v.isLt; omega⟩⟩

private def thetaGraphIsoRootedPowerPathGraphAux {ℓ t : ℕ} (hℓ : 1 ≤ ℓ)
    (hguard : 1 ≤ t ∨ 2 ≤ ℓ) :
    thetaGraph (fun _ : Fin t ↦ ℓ) ≃g
      (pathGraph (ℓ + 1)).rootedPower (pathGraphEndpoints ℓ) t where
  toFun := thetaToRooted ℓ t
  invFun := rootedToTheta ℓ t
  left_inv x := by
    have h0 : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rcases x with b | ⟨e, i⟩
    · fin_cases b <;> simp [thetaToRooted, rootedToTheta, h0]
    · simp [thetaToRooted, rootedToTheta]
  right_inv y := by
    have h0 : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rcases y with ⟨v, hv⟩ | ⟨e, ⟨v, hv⟩⟩
    · rcases (mem_pathGraphEndpoints_iff ℓ v).mp hv with rfl | rfl <;>
        simp [thetaToRooted, rootedToTheta, h0]
    · have hv' := (mem_pathGraphEndpoints_iff ℓ v).not.mp hv; push Not at hv'
      have hv0 : v.val ≠ 0 := fun h ↦ hv'.1 (Fin.ext h)
      simp only [rootedToTheta, thetaToRooted, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact Subtype.ext (Fin.ext (by simp only; omega))
  map_rel_iff' {x y} := by
    change ((pathGraph (ℓ + 1)).rootedPower (pathGraphEndpoints ℓ) t).Adj
        (thetaToRooted ℓ t x) (thetaToRooted ℓ t y) ↔
      (thetaGraph (fun _ : Fin t ↦ ℓ)).Adj x y
    rcases x with a | ⟨e₁, i₁⟩ <;> rcases y with b | ⟨e₂, i₂⟩
    · rw [thetaGraph_adj_inl_inl]
      have hpos : (∃ _ : Fin t, ℓ = 1) ↔ ℓ = 1 :=
        ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ hguard.elim (fun ht ↦ ⟨⟨0, ht⟩, h⟩) (fun h2 ↦ by omega)⟩
      fin_cases a <;> fin_cases b <;>
        simp [thetaToRooted, rootedPower_adj_inl_inl, pathGraph_adj, hpos, eq_comm]
    · rw [thetaGraph_adj_inl_inr]; have hi₂ := i₂.isLt
      fin_cases a <;> simp [thetaToRooted, rootedPower_adj_inl_inr, pathGraph_adj]; omega
    · rw [thetaGraph_adj_inr_inl]; have hi₁ := i₁.isLt
      fin_cases b <;> simp [thetaToRooted, rootedPower_adj_inr_inl, pathGraph_adj]; omega
    · rw [thetaGraph_adj_inr_inr]
      simp [thetaToRooted, rootedPower_adj_inr_inr, pathGraph_adj]

/-- For `2 ≤ ℓ` and any `t : ℕ`, `thetaGraph (fun _ : Fin t ↦ ℓ)` is isomorphic to the `t`-th
rooted power of `pathGraph (ℓ + 1)` at `pathGraphEndpoints ℓ`. -/
def thetaGraphIsoRootedPowerPathGraph {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) :
    thetaGraph (fun _ : Fin t ↦ ℓ) ≃g (pathGraph (ℓ + 1)).rootedPower (pathGraphEndpoints ℓ) t :=
  thetaGraphIsoRootedPowerPathGraphAux (by omega) (Or.inr hℓ)

@[simp]
lemma thetaGraphIsoRootedPowerPathGraph_apply_inl_zero {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) :
    thetaGraphIsoRootedPowerPathGraph (t := t) hℓ (.inl 0) = .inl ⟨0, by simp⟩ := by rfl

@[simp]
lemma thetaGraphIsoRootedPowerPathGraph_apply_inl_one {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) :
    thetaGraphIsoRootedPowerPathGraph (t := t) hℓ (.inl 1) =
      .inl ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, by simp⟩ := by rfl

@[simp]
lemma thetaGraphIsoRootedPowerPathGraph_apply_inr {ℓ t : ℕ} (hℓ : 2 ≤ ℓ)
    (e : Fin t) (i : Fin (ℓ - 1)) :
    (thetaGraphIsoRootedPowerPathGraph (t := t) hℓ (.inr ⟨e, i⟩)).isRight = true := by rfl

/-- For `1 ≤ ℓ` and `1 ≤ t`, `thetaGraph (fun _ : Fin t ↦ ℓ)` is isomorphic to the `t`-th rooted
power of `pathGraph (ℓ + 1)` at `pathGraphEndpoints ℓ`. -/
def thetaGraphIsoRootedPowerPathGraphOfPos {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) :
    thetaGraph (fun _ : Fin t ↦ ℓ) ≃g (pathGraph (ℓ + 1)).rootedPower (pathGraphEndpoints ℓ) t :=
  thetaGraphIsoRootedPowerPathGraphAux hℓ (Or.inl ht)

/-- Boundary witness: when `ℓ = 1` and `t = 0`, `thetaGraph (fun _ : Fin 0 ↦ 1)` has no edges
while `(pathGraph 2).rootedPower (pathGraphEndpoints 1) 0` has an edge between the two roots, so
no graph isomorphism exists between them. -/
theorem isEmpty_thetaGraph_iso_rootedPower_one_zero :
    IsEmpty (thetaGraph (fun _ : Fin 0 ↦ 1) ≃g
      (pathGraph 2).rootedPower (pathGraphEndpoints 1) 0) := by
  refine ⟨fun φ ↦ ?_⟩
  have hback : (thetaGraph (fun _ : Fin 0 ↦ 1)).Adj
      (φ.symm (.inl ⟨0, by simp⟩)) (φ.symm (.inl ⟨1, by simp⟩)) :=
    φ.symm.map_rel_iff.mpr (by rw [rootedPower_adj_inl_inl, pathGraph_adj]; decide)
  rcases hx : φ.symm (.inl ⟨0, by simp⟩) with a | ⟨e, _⟩
  · rcases hy : φ.symm (.inl ⟨1, by simp⟩) with b | ⟨e', _⟩
    · rw [hx, hy, thetaGraph_adj_inl_inl] at hback; exact Fin.elim0 hback.2.choose
    · exact Fin.elim0 e'
  · exact Fin.elim0 e

private def thetaConstColorFn (ℓ t : ℕ) :
    (Fin 2 ⊕ Σ _ : Fin t, Fin (ℓ - 1)) → Fin 2
  | .inl 0 => 0
  | .inl 1 => ⟨ℓ % 2, Nat.mod_lt _ zero_lt_two⟩
  | .inr ⟨_, i⟩ => ⟨(i.val + 1) % 2, Nat.mod_lt _ zero_lt_two⟩

/-- Explicit proper `2`-coloring of `thetaGraph (fun _ : Fin t ↦ ℓ)` for all `ℓ, t : ℕ`. -/
def thetaGraphConstColoring (ℓ t : ℕ) :
    (thetaGraph (fun _ : Fin t ↦ ℓ)).Coloring (Fin 2) :=
  Coloring.mk (thetaConstColorFn ℓ t) (fun {x y} hadj hcol ↦ by
    have fin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases x with a | ⟨e₁, i₁⟩ <;> rcases y with b | ⟨e₂, i₂⟩
    · rw [thetaGraph_adj_inl_inl] at hadj; obtain ⟨hab, _, hℓ1⟩ := hadj
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
      · exact absurd rfl hab
      · have hv := congrArg Fin.val hcol; simp [thetaConstColorFn, hℓ1] at hv
      · have hv := congrArg Fin.val hcol; simp [thetaConstColorFn, hℓ1] at hv
      · exact absurd rfl hab
    · rw [thetaGraph_adj_inl_inr] at hadj; have hi₂ := i₂.isLt
      rcases fin2_cases a with rfl | rfl <;> rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hv := congrArg Fin.val hcol; simp [thetaConstColorFn] at hv; dsimp only at h1; omega
      · simp at h0
      · simp at h0
      · have hv := congrArg Fin.val hcol; simp [thetaConstColorFn] at hv; dsimp only at h1; omega
    · rw [thetaGraph_adj_inr_inl] at hadj; have hi₁ := i₁.isLt
      rcases fin2_cases b with rfl | rfl <;> rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hv := congrArg Fin.val hcol; simp [thetaConstColorFn] at hv; dsimp only at h1; omega
      · simp at h0
      · simp at h0
      · have hv := congrArg Fin.val hcol; simp [thetaConstColorFn] at hv; dsimp only at h1; omega
    · rw [thetaGraph_adj_inr_inr] at hadj
      have hv := congrArg Fin.val hcol; simp [thetaConstColorFn] at hv
      dsimp only at hadj; rcases hadj.2 with h1 | h2 <;> omega)

@[simp]
lemma thetaGraphConstColoring_apply_inl_zero (ℓ t : ℕ) :
    thetaGraphConstColoring ℓ t (.inl 0) = 0 := by rfl

@[simp]
lemma thetaGraphConstColoring_apply_inl_one (ℓ t : ℕ) :
    thetaGraphConstColoring ℓ t (.inl 1) = ⟨ℓ % 2, Nat.mod_lt _ zero_lt_two⟩ := by rfl

@[simp]
lemma thetaGraphConstColoring_apply_inr (ℓ t : ℕ) (e : Fin t) (i : Fin (ℓ - 1)) :
    thetaGraphConstColoring ℓ t (.inr ⟨e, i⟩) =
      ⟨(i.val + 1) % 2, Nat.mod_lt _ zero_lt_two⟩ := by rfl

/-- For all `ℓ, t : ℕ`, `thetaGraph (fun _ : Fin t ↦ ℓ)` is bipartite. -/
theorem isBipartite_thetaGraph_const (ℓ t : ℕ) :
    (thetaGraph (fun _ : Fin t ↦ ℓ)).IsBipartite :=
  ⟨thetaGraphConstColoring ℓ t⟩

end PathEndpointsRooted

/-! ### 2. Faudree–Simonovits Theorem (Direct BFS Proof) -/

section FaudreeSimonovits

variable {V : Type*}

private lemma coloring_fin_two_walk {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    c v = if p.length % 2 = 0 then c u else c u + 1 := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    have hstep : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
    have hadd : ∀ a : Fin 2, (a + 1) + 1 = a := by decide
    rw [ih, hstep _ _ (c.valid hadj), Walk.length_cons]
    by_cases hpar : q.length % 2 = 0
    · have h1 : (q.length + 1) % 2 ≠ 0 := by omega
      simp [hpar, h1]
    · have h1 : (q.length + 1) % 2 = 0 := by omega
      simp [hpar, h1, hadd]

private lemma not_adj_of_edist_eq {G : SimpleGraph V} (hbip : G.IsBipartite)
    {v₀ u v : V} {r : ℕ} (hu : G.edist v₀ u = (r : ℕ∞)) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ¬ G.Adj u v := by
  obtain ⟨c⟩ := hbip
  obtain ⟨pu, hpu⟩ := exists_walk_of_edist_eq_coe hu
  obtain ⟨pv, hpv⟩ := exists_walk_of_edist_eq_coe hv
  intro hadj
  have hcu := coloring_fin_two_walk c pu; have hcv := coloring_fin_two_walk c pv
  rw [hpu] at hcu; rw [hpv] at hcv
  exact c.valid hadj (hcu.trans hcv.symm)

private lemma edist_neighbor_cases {G : SimpleGraph V} (hbip : G.IsBipartite)
    {v₀ u v : V} {r : ℕ} (hr : 1 ≤ r) (hu : G.edist v₀ u = (r : ℕ∞)) (hadj : G.Adj u v) :
    G.edist v₀ v = ((r - 1 : ℕ) : ℕ∞) ∨ G.edist v₀ v = ((r + 1 : ℕ) : ℕ∞) := by
  have hle1 : G.edist v₀ v ≤ (r : ℕ∞) + 1 :=
    G.edist_triangle.trans_eq (by rw [hu, edist_eq_one_iff_adj.mpr hadj])
  have hne_top : G.edist v₀ v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist v₀ v = (s : ℕ∞) :=
    ⟨(G.edist v₀ v).toNat, (ENat.natCast_toNat hne_top).symm⟩
  have hle2 : (r : ℕ∞) ≤ (s : ℕ∞) + 1 :=
    hu.symm.trans_le (G.edist_triangle.trans_eq (by rw [hs, edist_eq_one_iff_adj.mpr hadj.symm]))
  have hs1 : s ≤ r + 1 := by rw [hs] at hle1; exact_mod_cast hle1
  have hs2 : r ≤ s + 1 := by exact_mod_cast hle2
  have hsne : s ≠ r := fun hsr ↦ not_adj_of_edist_eq hbip hu (hs.trans (by rw [hsr])) hadj
  rcases (by omega : s = r - 1 ∨ s = r + 1) with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

private lemma degree_induce_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ = (S.filter (G.Adj v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ mem_filter.mpr ⟨w.property, (mem_neighborFinset (G.induce
        (S : Set V)) ⟨v, hv⟩ w).mp hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_filter.mp hw).1⟩,
      (mem_neighborFinset (G.induce (S : Set V)) ⟨v, hv⟩ _).mpr (mem_filter.mp hw).2, rfl⟩)

private lemma card_edgeFinset_induce_union_eq_sum [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      ∑ v ∈ A, (B.filter (G.Adj v)).card := by
  classical
  let H : SimpleGraph (A ∪ B : Finset V) := G.induce ((A ∪ B : Finset V) : Set V)
  let A' : Finset (A ∪ B : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ A
  let B' : Finset (A ∪ B : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ B
  have hbip : H.IsBipartiteWith (A' : Set (A ∪ B : Finset V)) (B' : Set (A ∪ B : Finset V)) := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
    · simp only [A', B', mem_coe, mem_filter, mem_univ, true_and] at hxA hxB
      exact Finset.disjoint_left.mp hdisj hxA hxB
    · rcases mem_union.mp x.property with hxA | hxB <;> rcases mem_union.mp y.property with hyA |
        hyB
      · exact False.elim (hA x.val hxA y.val hyA hadj)
      · exact Or.inl ⟨by simp [A', hxA], by simp [B', hyB]⟩
      · exact Or.inr ⟨by simp [B', hxB], by simp [A', hyA]⟩
      · exact False.elim (hB x.val hxB y.val hyB hadj)
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x hx ↦ by simpa [A'] using hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, mem_union_left B hv⟩, by simp [A', hv], rfl⟩) (fun ⟨v, hv⟩ hx ↦ ?_)
  have hvA : v ∈ A := by simpa [A'] using hx
  change (G.induce ((A ∪ B : Finset V) : Set V)).degree ⟨v, hv⟩ = _
  rw [degree_induce_eq_card_filter G (A ∪ B) hv]
  congr 1; ext w; simp only [mem_filter, mem_union]
  exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left fun hwA ↦ hA v hvA w hwA hadj, hadj⟩,
    fun ⟨hw, hadj⟩ ↦ ⟨Or.inr hw, hadj⟩⟩

private lemma exists_parent_of_edist_eq {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∃ p : V, G.Adj v p ∧ G.edist v₀ p = ((r - 1 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hv
  have hwnil : ¬ w.Nil := fun hnil ↦ by have := hnil.length_eq_zero; omega
  refine ⟨w.penultimate, (w.adj_penultimate hwnil).symm, le_antisymm ?_ ?_⟩
  · simpa [Walk.length_dropLast, hw] using (w.dropLast.edist_le : G.edist v₀ w.penultimate ≤ _)
  · have htri : (r : ℕ∞) ≤ G.edist v₀ w.penultimate + 1 :=
      hv.symm.trans_le
        (G.edist_triangle.trans_eq (by rw [edist_eq_one_iff_adj.mpr (w.adj_penultimate hwnil)]))
    cases h : G.edist v₀ w.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri; have : r ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : r - 1 ≤ s)

private noncomputable def bfsParent (G : SimpleGraph V) (v₀ v : V) : V := by
  classical
  exact if h : ∃ r : ℕ, 1 ≤ r ∧ G.edist v₀ v = (r : ℕ∞) then
    Classical.choose (exists_parent_of_edist_eq h.choose_spec.1 h.choose_spec.2)
  else v₀

private lemma bfsParent_spec {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    G.Adj v (bfsParent G v₀ v) ∧ G.edist v₀ (bfsParent G v₀ v) = ((r - 1 : ℕ) : ℕ∞) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ G.edist v₀ v = (m : ℕ∞) := ⟨r, hr, hv⟩
  have hdef : bfsParent G v₀ v =
      Classical.choose (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2) := by
    dsimp only [bfsParent]; split_ifs; rfl
  have heq : hex.choose = r := Nat.cast_injective (hex.choose_spec.2.symm.trans hv)
  rw [hdef]
  have hspec :=
    Classical.choose_spec (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2)
  exact ⟨hspec.1, hspec.2.trans (by rw [heq])⟩

private lemma iterate_bfsParent_edist {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ t : ℕ, t ≤ r → G.edist v₀ ((bfsParent G v₀)^[t] v) = ((r - t : ℕ) : ℕ∞)
  | 0, _ => by simpa using hv
  | t + 1, ht => by
    rw [Function.iterate_succ_apply']
    simpa [show r - t - 1 = r - (t + 1) by omega] using
      (bfsParent_spec (by omega : 1 ≤ r - t) (iterate_bfsParent_edist hv t (by omega))).2

private lemma iterate_bfsParent_adj {G : SimpleGraph V} {v₀ v : V} {r t : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) (ht : t < r) :
    G.Adj ((bfsParent G v₀)^[t] v) ((bfsParent G v₀)^[t + 1] v) := by
  rw [Function.iterate_succ_apply']
  exact (bfsParent_spec (by omega : 1 ≤ r - t) (iterate_bfsParent_edist hv t (by omega))).1

private noncomputable def bfsTreeWalk {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ), t ≤ r → G.Walk ((bfsParent G v₀)^[t] v) v
  | 0, _ => .nil
  | t + 1, ht =>
    .cons (iterate_bfsParent_adj hv (by omega)).symm (bfsTreeWalk hv t (by omega))

private lemma bfsTreeWalk_length {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by rw [bfsTreeWalk, Walk.length_cons, bfsTreeWalk_length hv t (by omega)]

private lemma mem_bfsTreeWalk_support_iff {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r) (z : V),
      z ∈ (bfsTreeWalk hv t ht).support ↔ ∃ s ≤ t, z = (bfsParent G v₀)^[s] v
  | 0, _, z => by simp [bfsTreeWalk]
  | t + 1, ht, z => by
    simp only [bfsTreeWalk, Walk.support_cons, List.mem_cons,
      mem_bfsTreeWalk_support_iff hv t (by omega)]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨t + 1, le_rfl, h1⟩)
        (fun ⟨s, hs, h2⟩ ↦ ⟨s, by omega, h2⟩),
      fun ⟨s, hs, h1⟩ ↦ (eq_or_lt_of_le hs).elim (fun h2 ↦ Or.inl (h2 ▸ h1))
        (fun hlt ↦ Or.inr ⟨s, by omega, h1⟩)⟩

private lemma bfsTreeWalk_isPath {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).IsPath
  | 0, _ => .nil
  | t + 1, ht =>
    (bfsTreeWalk_isPath hv t (by omega)).cons fun hmem ↦ by
      obtain ⟨s, hs, heq⟩ := (mem_bfsTreeWalk_support_iff hv t (by omega) _).mp hmem
      have h1 := iterate_bfsParent_edist hv (t + 1) ht
      have h2 := iterate_bfsParent_edist hv s (by omega)
      rw [heq] at h1
      have : r - (t + 1) = r - s := Nat.cast_injective (h1.symm.trans h2)
      omega

private lemma mem_tail_support_concat_iff {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (h : G.Adj v w) (z : V) :
    z ∈ (p.concat h).support.tail ↔ z ∈ p.support.tail ∨ z = w := by
  rw [Walk.support_concat, List.tail_append_singleton_of_ne_nil p.support_ne_nil,
    List.mem_append, List.mem_singleton]

private lemma exists_prefix_walk_in_bipartite [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {A' B' Used : Finset V} {M m : ℕ} (hm1 : 1 ≤ m)
    (hdegA : ∀ a ∈ A', M + 1 ≤ (B'.filter (K.Adj a)).card)
    (hdegB : ∀ b ∈ B', M + 1 ≤ (A'.filter (K.Adj b)).card)
    (hUsed : Used.card + m ≤ M) {w₀ : V} (hw₀ : (Even m → w₀ ∈ A') ∧ (Odd m → w₀ ∈ B')) :
    ∀ s : ℕ, s ≤ m - 1 →
      ∃ (v : V) (p : K.Walk w₀ v), p.IsPath ∧ p.length = s ∧
        (∀ z ∈ p.support, z ∈ A' ∪ B') ∧ (∀ z ∈ p.support.tail, z ∉ Used) ∧
        (Even (m - s) → v ∈ A') ∧ (Odd (m - s) → v ∈ B')
  | 0, _ => by
    refine ⟨w₀, .nil, .nil, rfl, fun z hz ↦ ?_, fun z hz ↦ by simp at hz,
      fun hev ↦ hw₀.1 (by simpa using hev), fun hodd ↦ hw₀.2 (by simpa using hodd)⟩
    rw [Walk.mem_support_nil_iff.mp hz]
    exact if hm_ev : Even m then mem_union_left _ (hw₀.1 hm_ev)
      else mem_union_right _ (hw₀.2 (Nat.not_even_iff_odd.mp hm_ev))
  | s + 1, hs => by
    classical
    obtain ⟨v, p, hp, hplen, hpAB, hpUsed, hEv, hOd⟩ :=
      exists_prefix_walk_in_bipartite K hm1 hdegA hdegB hUsed hw₀ s (by omega)
    let F : Finset V := Used ∪ p.support.toFinset
    have hF_card : F.card ≤ Used.card + (s + 1) := by
      have h1 : F.card ≤ Used.card + p.support.toFinset.card := card_union_le _ _
      have h2 := List.toFinset_card_le p.support
      have h3 : p.support.length = s + 1 := by rw [Walk.length_support, hplen]
      omega
    by_cases hms_ev : Even (m - s)
    · obtain ⟨v', hv'⟩ : ((B'.filter (K.Adj v)) \ F).Nonempty := by
        rw [← card_pos]; have := hdegA v (hEv hms_ev)
        have := Finset.le_card_sdiff F (B'.filter (K.Adj v)); omega
      obtain ⟨⟨hv'B, hadj⟩, hv'F⟩ := (Finset.mem_sdiff.mp hv').imp_left mem_filter.mp
      have hv'U : v' ∉ Used := fun hm ↦ hv'F (mem_union_left _ hm)
      have hv'p : v' ∉ p.support := fun hm ↦ hv'F (mem_union_right _ (List.mem_toFinset.mpr hm))
      refine ⟨v', p.concat hadj, hp.concat hv'p hadj, by simp [Walk.length_concat, hplen],
        fun z hz ↦ ?_, fun z hz ↦ ((mem_tail_support_concat_iff hadj z).mp hz).elim
          (hpUsed z) (fun h ↦ h ▸ hv'U), fun hev' ↦ ?_, fun _ ↦ hv'B⟩
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (hpAB z) (fun h ↦ h ▸ mem_union_right _ hv'B)
      · obtain ⟨q, hq⟩ := hms_ev
        exact absurd hev' (Nat.not_even_iff_odd.mpr ⟨q - 1, by omega⟩)
    · have hms_odd : Odd (m - s) := Nat.not_even_iff_odd.mp hms_ev
      obtain ⟨v', hv'⟩ : ((A'.filter (K.Adj v)) \ F).Nonempty := by
        rw [← card_pos]; have := hdegB v (hOd hms_odd)
        have := Finset.le_card_sdiff F (A'.filter (K.Adj v)); omega
      obtain ⟨⟨hv'A, hadj⟩, hv'F⟩ := (Finset.mem_sdiff.mp hv').imp_left mem_filter.mp
      have hv'U : v' ∉ Used := fun hm ↦ hv'F (mem_union_left _ hm)
      have hv'p : v' ∉ p.support := fun hm ↦ hv'F (mem_union_right _ (List.mem_toFinset.mpr hm))
      refine ⟨v', p.concat hadj, hp.concat hv'p hadj, by simp [Walk.length_concat, hplen],
        fun z hz ↦ ?_, fun z hz ↦ ((mem_tail_support_concat_iff hadj z).mp hz).elim
          (hpUsed z) (fun h ↦ h ▸ hv'U), fun _ ↦ hv'A, fun hodd' ↦ ?_⟩
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (hpAB z) (fun h ↦ h ▸ mem_union_left _ hv'A)
      · obtain ⟨q, hq⟩ := hms_odd
        exact absurd hodd' (Nat.not_odd_iff_even.mpr ⟨q, by omega⟩)

private lemma exists_one_walk_in_pruned [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {A' B' Used UsedCol : Finset V}
    {col : V → V} {M m : ℕ} (hm1 : 1 ≤ m)
    (hcol_inj : ∀ b ∈ B', ∀ a₁ ∈ A', ∀ a₂ ∈ A', K.Adj b a₁ → K.Adj b a₂ →
      col a₁ = col a₂ → a₁ = a₂)
    (hdegA : ∀ a ∈ A', M + 1 ≤ (B'.filter (K.Adj a)).card)
    (hdegB : ∀ b ∈ B', M + 1 ≤ (A'.filter (K.Adj b)).card)
    (hBound : Used.card + m + UsedCol.card ≤ M) {w₀ : V}
    (hw₀ : (Even m → w₀ ∈ A') ∧ (Odd m → w₀ ∈ B')) :
    ∃ (a : V) (p : K.Walk w₀ a), a ∈ A' ∧ p.IsPath ∧ p.length = m ∧
      (∀ z ∈ p.support, z ∈ A' ∪ B') ∧ (∀ z ∈ p.support.tail, z ∉ Used) ∧ col a ∉ UsedCol := by
  classical
  have hUsed_le : Used.card + m ≤ M := by omega
  obtain ⟨b, p, hp, hplen, hpAB, hpUsed, _, hOd⟩ :=
    exists_prefix_walk_in_bipartite K hm1 hdegA hdegB hUsed_le hw₀ (m - 1) le_rfl
  have hbB : b ∈ B' := hOd ⟨0, by omega⟩
  let BadCol : Finset V := A'.filter fun a ↦ K.Adj b a ∧ col a ∈ UsedCol
  have hBadCol_card : BadCol.card ≤ UsedCol.card :=
    Finset.card_le_card_of_injOn col (fun a ha ↦ (mem_filter.mp ha).2.2) fun a₁ ha₁ a₂ ha₂ heq ↦
      hcol_inj b hbB a₁ (mem_filter.mp ha₁).1 a₂ (mem_filter.mp ha₂).1
        (mem_filter.mp ha₁).2.1 (mem_filter.mp ha₂).2.1 heq
  let F : Finset V := Used ∪ p.support.toFinset ∪ BadCol
  have hF_card : F.card ≤ M := by
    have h1 : F.card ≤ (Used ∪ p.support.toFinset).card + BadCol.card := card_union_le _ _
    have h2 : (Used ∪ p.support.toFinset).card ≤ Used.card + p.support.toFinset.card :=
      card_union_le _ _
    have h3 := List.toFinset_card_le p.support
    have h4 : p.support.length = (m - 1) + 1 := by rw [Walk.length_support, hplen]
    omega
  obtain ⟨a, ha⟩ : ((A'.filter (K.Adj b)) \ F).Nonempty := by
    rw [← card_pos]; have := hdegB b hbB
    have := Finset.le_card_sdiff F (A'.filter (K.Adj b)); omega
  obtain ⟨⟨haA, hadj⟩, haF⟩ := (Finset.mem_sdiff.mp ha).imp_left mem_filter.mp
  have haU : a ∉ Used := fun hm ↦ haF (mem_union_left _ (mem_union_left _ hm))
  have hap : a ∉ p.support := fun hm ↦
    haF (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hm)))
  have haCol : col a ∉ UsedCol := fun hm ↦
    haF (mem_union_right _ (mem_filter.mpr ⟨haA, hadj, hm⟩))
  refine ⟨a, p.concat hadj, haA, hp.concat hap hadj, by rw [Walk.length_concat, hplen]; omega,
    fun z hz ↦ ?_, fun z hz ↦ ((mem_tail_support_concat_iff hadj z).mp hz).elim
      (hpUsed z) (fun h ↦ h ▸ haU), haCol⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  exact hz.elim (hpAB z) (fun h ↦ h ▸ mem_union_left _ haA)

private lemma exists_family_walks_in_pruned [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {A' B' : Finset V} {col : V → V}
    {M m : ℕ} (hm1 : 1 ≤ m)
    (hcol_inj : ∀ b ∈ B', ∀ a₁ ∈ A', ∀ a₂ ∈ A', K.Adj b a₁ → K.Adj b a₂ →
      col a₁ = col a₂ → a₁ = a₂)
    (hdegA : ∀ a ∈ A', M + 1 ≤ (B'.filter (K.Adj a)).card)
    (hdegB : ∀ b ∈ B', M + 1 ≤ (A'.filter (K.Adj b)).card)
    {w₀ : V} (hw₀ : (Even m → w₀ ∈ A') ∧ (Odd m → w₀ ∈ B')) :
    ∀ k : ℕ, 1 + k * (m + 2) ≤ M + 2 →
      ∃ (a : Fin k → V) (P : ∀ r : Fin k, K.Walk w₀ (a r)),
        (∀ r, a r ∈ A') ∧ (∀ r, (P r).IsPath) ∧ (∀ r, (P r).length = m) ∧
        (∀ r, ∀ z ∈ (P r).support, z ∈ A' ∪ B') ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → col (a r₁) ≠ col (a r₂)) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → List.Disjoint (P r₁).support.tail (P r₂).support.tail)
  | 0, _ =>
    ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | k + 1, hk => by
    classical
    have hk_prev : 1 + k * (m + 2) ≤ M + 2 := by
      have : k * (m + 2) ≤ (k + 1) * (m + 2) := Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega
    obtain ⟨a₀, P₀, ha₀A, hP₀_path, hP₀_len, hP₀_AB, hP₀_col, hP₀_disj⟩ :=
      exists_family_walks_in_pruned K hm1 hcol_inj hdegA hdegB hw₀ k hk_prev
    let Used : Finset V := insert w₀ (Finset.univ.biUnion fun r : Fin k ↦ (P₀ r).support.toFinset)
    let UsedCol : Finset V := Finset.univ.image fun r : Fin k ↦ col (a₀ r)
    have hUsed_card : Used.card ≤ 1 + k * (m + 1) := by
      have h1 : Used.card ≤ (Finset.univ.biUnion fun r : Fin k ↦
          (P₀ r).support.toFinset).card + 1 := card_insert_le _ _
      have h2 : (Finset.univ.biUnion fun r : Fin k ↦ (P₀ r).support.toFinset).card ≤
          ∑ r : Fin k, ((P₀ r).support.toFinset).card := card_biUnion_le
      have h3 : ∑ r : Fin k, ((P₀ r).support.toFinset).card ≤ ∑ _r : Fin k, (m + 1) :=
        Finset.sum_le_sum fun r _ ↦ (List.toFinset_card_le _).trans
          (by rw [Walk.length_support, hP₀_len])
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3; omega
    have hUsedCol_card : UsedCol.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_fin k)
    have hBound : Used.card + m + UsedCol.card ≤ M := by
      have : (k + 1) * (m + 2) = k * (m + 1) + k + m + 2 := by ring
      omega
    obtain ⟨a_new, P_new, ha_newA, hP_new_path, hP_new_len, hP_new_AB, hP_new_av, hcol_new⟩ :=
      exists_one_walk_in_pruned K hm1 hcol_inj hdegA hdegB hBound hw₀
    let a : Fin (k + 1) → V := fun r ↦ if hr : r.val < k then a₀ ⟨r.val, hr⟩ else a_new
    let P : ∀ r : Fin (k + 1), K.Walk w₀ (a r) := fun r ↦
      if hr : r.val < k then (P₀ ⟨r.val, hr⟩).copy rfl (by simp [a, hr])
      else P_new.copy rfl (by simp [a, hr])
    refine ⟨a, P, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r z hz ↦ ?_,
      fun r₁ r₂ hne ↦ ?_, fun r₁ r₂ hne z hz₁ hz₂ ↦ ?_⟩
    · dsimp only [a]; split_ifs with hr
      · exact ha₀A ⟨r.val, hr⟩
      · exact ha_newA
    · dsimp only [P]; split_ifs
      · exact (Walk.isPath_copy _ _ _).mpr (hP₀_path _)
      · exact (Walk.isPath_copy _ _ _).mpr hP_new_path
    · dsimp only [P]; split_ifs <;> rw [Walk.length_copy]
      · exact hP₀_len _
      · exact hP_new_len
    · dsimp only [P] at hz; split_ifs at hz <;> rw [Walk.support_copy] at hz
      · exact hP₀_AB _ z hz
      · exact hP_new_AB z hz
    · have := r₁.isLt; have := r₂.isLt
      by_cases hr₁ : r₁.val < k <;> by_cases hr₂ : r₂.val < k
      · simp only [a, hr₁, hr₂, ↓reduceDIte]
        exact hP₀_col ⟨r₁.val, hr₁⟩ ⟨r₂.val, hr₂⟩ fun h ↦ hne (Fin.ext (by simpa using h))
      · simp only [a, hr₁, hr₂, ↓reduceDIte]
        exact fun heq ↦
          hcol_new (heq ▸ Finset.mem_image.mpr ⟨⟨r₁.val, hr₁⟩, Finset.mem_univ _, rfl⟩)
      · simp only [a, hr₁, hr₂, ↓reduceDIte]
        exact fun heq ↦
          hcol_new (heq.symm ▸ Finset.mem_image.mpr ⟨⟨r₂.val, hr₂⟩, Finset.mem_univ _, rfl⟩)
      · exact False.elim (hne (Fin.ext (by omega)))
    · have := r₁.isLt; have := r₂.isLt
      have hsupp : ∀ r : Fin (k + 1), (P r).support =
          if hr : r.val < k then (P₀ ⟨r.val, hr⟩).support else P_new.support := fun r ↦ by
        dsimp only [P]; split_ifs <;> exact Walk.support_copy _ _ _
      rw [hsupp r₁] at hz₁; rw [hsupp r₂] at hz₂
      by_cases hr₁ : r₁.val < k <;> by_cases hr₂ : r₂.val < k
      · simp only [hr₁, hr₂, ↓reduceDIte] at hz₁ hz₂
        exact hP₀_disj ⟨r₁.val, hr₁⟩ ⟨r₂.val, hr₂⟩
          (fun h ↦ hne (Fin.ext (by simpa using h))) hz₁ hz₂
      · simp only [hr₁, hr₂, ↓reduceDIte] at hz₁ hz₂
        exact hP_new_av z hz₂ (mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨⟨r₁.val, hr₁⟩, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_of_mem_tail hz₁)⟩))
      · simp only [hr₁, hr₂, ↓reduceDIte] at hz₁ hz₂
        exact hP_new_av z hz₁ (mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨⟨r₂.val, hr₂⟩, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_of_mem_tail hz₂)⟩))
      · exact False.elim (hne (Fin.ext (by omega)))

private lemma thetaGraph_isContained_of_paths {G : SimpleGraph V} {ℓ t : ℕ} (hℓ : 2 ≤ ℓ)
    {u₀ u₁ : V} (hne : u₀ ≠ u₁) (W : Fin t → G.Walk u₀ u₁)
    (hW_path : ∀ e, (W e).IsPath) (hW_len : ∀ e, (W e).length = ℓ)
    (hW_disj : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ z, z ∈ (W e₁).support → z ∈ (W e₂).support →
      z = u₀ ∨ z = u₁) :
    thetaGraph (fun _ : Fin t ↦ ℓ) ⊑ G := by
  let f : (Fin 2 ⊕ Σ _ : Fin t, Fin (ℓ - 1)) → V
    | .inl 0 => u₀
    | .inl 1 => u₁
    | .inr ⟨e, i⟩ => (W e).getVert (i.val + 1)
  have fin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hf_int_ne : ∀ (e : Fin t) (i : Fin (ℓ - 1)),
      (W e).getVert (i.val + 1) ≠ u₀ ∧ (W e).getVert (i.val + 1) ≠ u₁ := fun e i ↦ by
    have hi := i.isLt; have hinj := (hW_path e).getVert_injOn
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have := hinj (show i.val + 1 ≤ (W e).length by rw [hW_len]; omega) (Nat.zero_le _)
        (h0.trans (W e).getVert_zero.symm)
      omega
    · have := hinj (show i.val + 1 ≤ (W e).length by rw [hW_len]; omega)
        (show (W e).length ≤ (W e).length from le_rfl) (h1.trans (W e).getVert_length.symm)
      rw [hW_len] at this; omega
  have hf_adj : ∀ {x y}, (thetaGraph (fun _ : Fin t ↦ ℓ)).Adj x y → G.Adj (f x) (f y) := by
    intro x y hadj; rcases x with a | ⟨e₁, i₁⟩ <;> rcases y with b | ⟨e₂, i₂⟩
    · rw [thetaGraph_adj_inl_inl] at hadj; obtain ⟨_, _, h1⟩ := hadj; omega
    · rw [thetaGraph_adj_inl_inr] at hadj
      rcases fin2_cases a with rfl | rfl <;> rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · dsimp only [f] at h1 ⊢
        have hadj0 := (W e₂).adj_getVert_succ (by rw [hW_len]; omega : 0 < (W e₂).length)
        rw [h1]; rwa [(W e₂).getVert_zero] at hadj0
      · simp at h0
      · simp at h0
      · dsimp only [f] at h1 ⊢
        have hlen : i₂.val + 1 + 1 = (W e₂).length := by rw [hW_len]; have := i₂.isLt; omega
        have hadj' := (W e₂).adj_getVert_succ (by omega : i₂.val + 1 < (W e₂).length)
        rw [hlen, (W e₂).getVert_length] at hadj'; exact hadj'.symm
    · rw [thetaGraph_adj_inr_inl] at hadj
      rcases fin2_cases b with rfl | rfl <;> rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · dsimp only [f] at h1 ⊢
        have hadj0 := (W e₁).adj_getVert_succ (by rw [hW_len]; omega : 0 < (W e₁).length)
        rw [h1]; rw [(W e₁).getVert_zero] at hadj0; exact hadj0.symm
      · simp at h0
      · simp at h0
      · dsimp only [f] at h1 ⊢
        have hlen : i₁.val + 1 + 1 = (W e₁).length := by rw [hW_len]; have := i₁.isLt; omega
        have hadj' := (W e₁).adj_getVert_succ (by omega : i₁.val + 1 < (W e₁).length)
        rw [hlen, (W e₁).getVert_length] at hadj'; exact hadj'
    · rw [thetaGraph_adj_inr_inr] at hadj; obtain ⟨he, hstep⟩ := hadj
      dsimp only at he hstep; subst he; dsimp only [f]
      rcases hstep with h12 | h21
      · rw [show i₂.val + 1 = (i₁.val + 1) + 1 by omega]
        exact (W e₁).adj_getVert_succ (by rw [hW_len]; have := i₂.isLt; omega)
      · rw [show i₁.val + 1 = (i₂.val + 1) + 1 by omega]
        exact ((W e₁).adj_getVert_succ (by rw [hW_len]; have := i₁.isLt; omega)).symm
  have hf_inj : Function.Injective f := by
    intro x y hxy; rcases x with a | ⟨e₁, i₁⟩ <;> rcases y with b | ⟨e₂, i₂⟩
    · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
      · rfl
      · exact False.elim (hne hxy)
      · exact False.elim (hne hxy.symm)
      · rfl
    · rcases fin2_cases a with rfl | rfl
      · exact False.elim ((hf_int_ne e₂ i₂).1 hxy.symm)
      · exact False.elim ((hf_int_ne e₂ i₂).2 hxy.symm)
    · rcases fin2_cases b with rfl | rfl
      · exact False.elim ((hf_int_ne e₁ i₁).1 hxy)
      · exact False.elim ((hf_int_ne e₁ i₁).2 hxy)
    · by_cases he : e₁ = e₂
      · subst he
        have hidx : i₁.val + 1 = i₂.val + 1 := (hW_path e₁).getVert_injOn
          (show i₁.val + 1 ≤ (W e₁).length by rw [hW_len]; have := i₁.isLt; omega)
          (show i₂.val + 1 ≤ (W e₁).length by rw [hW_len]; have := i₂.isLt; omega) hxy
        rw [show i₁ = i₂ from Fin.ext (by omega)]
      · exfalso
        have hz1 : (W e₁).getVert (i₁.val + 1) ∈ (W e₁).support := (W e₁).getVert_mem_support _
        have hz2 : (W e₁).getVert (i₁.val + 1) ∈ (W e₂).support := by
          dsimp only [f] at hxy; rw [hxy]; exact (W e₂).getVert_mem_support _
        exact (hW_disj e₁ e₂ he _ hz1 hz2).elim (hf_int_ne e₁ i₁).1 (hf_int_ne e₁ i₁).2
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

private lemma exists_thetaGraph_of_pruned_minDegree
    {G K : SimpleGraph V} [DecidableRel K.Adj] (hKG : K ≤ G)
    {v₀ rstar : V} {ℓ t j dstar : ℕ} (hℓ : 2 ≤ ℓ)
    (hdstar1 : 1 ≤ dstar) (hdstar_le : dstar ≤ j) (hjℓ : j ≤ ℓ - 1)
    {A' B' : Finset V} (hA'ne : A'.Nonempty) (hB'ne : B'.Nonempty)
    (hA'_ed : ∀ a ∈ A', G.edist v₀ a = (j : ℕ∞))
    (hB'_ed : ∀ b ∈ B', G.edist v₀ b = ((j + 1 : ℕ) : ℕ∞))
    (hrstar : ∀ a ∈ A', (bfsParent G v₀)^[dstar] a = rstar)
    (hcol_inj : ∀ b ∈ B', ∀ a₁ ∈ A', ∀ a₂ ∈ A', K.Adj b a₁ → K.Adj b a₂ →
      (bfsParent G v₀)^[dstar - 1] a₁ = (bfsParent G v₀)^[dstar - 1] a₂ → a₁ = a₂)
    (hdegA : ∀ a ∈ A', (t * (ℓ + 2) + 2) + 1 ≤ (B'.filter (K.Adj a)).card)
    (hdegB : ∀ b ∈ B', (t * (ℓ + 2) + 2) + 1 ≤ (A'.filter (K.Adj b)).card) :
    thetaGraph (fun _ : Fin t ↦ ℓ) ⊑ G := by
  classical
  let M : ℕ := t * (ℓ + 2) + 2
  let m : ℕ := ℓ - dstar
  let col : V → V := fun a ↦ (bfsParent G v₀)^[dstar - 1] a
  obtain ⟨w₀, hw₀AB, hw₀_par⟩ :
      ∃ w₀ ∈ A' ∪ B', (Even m → w₀ ∈ A') ∧ (Odd m → w₀ ∈ B') := by
    by_cases hm_ev : Even m
    · obtain ⟨a₀, ha₀⟩ := hA'ne
      exact ⟨a₀, mem_union_left _ ha₀, fun _ ↦ ha₀,
        fun hodd ↦ False.elim (Nat.not_even_iff_odd.mpr hodd hm_ev)⟩
    · obtain ⟨b₀, hb₀⟩ := hB'ne
      exact ⟨b₀, mem_union_right _ hb₀, fun hev ↦ False.elim (hm_ev hev), fun _ ↦ hb₀⟩
  have hM_bound : 1 + t * (m + 2) ≤ M + 2 := by
    have hmul : t * (m + 2) ≤ t * (ℓ + 2) := Nat.mul_le_mul_left t (by omega)
    dsimp only [M]; omega
  obtain ⟨a, P, haA, hP_path, hP_len, hP_AB, hP_col, hP_disj⟩ :=
    exists_family_walks_in_pruned K (by omega : 1 ≤ m) hcol_inj hdegA hdegB hw₀_par t hM_bound
  have hrstar_ed : G.edist v₀ rstar = ((j - dstar : ℕ) : ℕ∞) := by
    obtain ⟨a₀, ha₀⟩ := hA'ne; rw [← hrstar a₀ ha₀]
    exact iterate_bfsParent_edist (hA'_ed a₀ ha₀) dstar hdstar_le
  have hw₀_ne_rstar : w₀ ≠ rstar := fun heq ↦ by
    subst heq
    rcases mem_union.mp hw₀AB with hwA | hwB
    · have : j = j - dstar := Nat.cast_injective ((hA'_ed w₀ hwA).symm.trans hrstar_ed); omega
    · have : j + 1 = j - dstar := Nat.cast_injective ((hB'_ed w₀ hwB).symm.trans hrstar_ed); omega
  let PG : ∀ r : Fin t, G.Walk w₀ (a r) := fun r ↦ (P r).map (Hom.ofLE hKG)
  let QG : ∀ r : Fin t, G.Walk (a r) rstar := fun r ↦
    (bfsTreeWalk (hA'_ed (a r) (haA r)) dstar hdstar_le).reverse.copy rfl (hrstar (a r) (haA r))
  let W : ∀ r : Fin t, G.Walk w₀ rstar := fun r ↦ (PG r).append (QG r)
  have hPG_supp : ∀ r, (PG r).support = (P r).support := fun r ↦ by
    dsimp only [PG]; rw [Walk.support_map]; exact List.map_id _
  have hQG_supp : ∀ r z, z ∈ (QG r).support ↔ ∃ s ≤ dstar, z = (bfsParent G v₀)^[s] (a r) := by
    intro r z; dsimp only [QG]; rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse]
    exact mem_bfsTreeWalk_support_iff (hA'_ed (a r) (haA r)) dstar hdstar_le z
  have hmeet : ∀ (r₁ r₂ : Fin t) {z : V}, z ∈ (PG r₁).support → z ∈ (QG r₂).support →
      z = a r₂ := by
    intro r₁ r₂ z hzP hzQ; rw [hPG_supp] at hzP
    obtain ⟨s, hs, rfl⟩ := (hQG_supp r₂ z).mp hzQ
    have hed := iterate_bfsParent_edist (hA'_ed (a r₂) (haA r₂)) s (by omega)
    rcases mem_union.mp (hP_AB r₁ _ hzP) with hzA | hzB
    · have : j - s = j := Nat.cast_injective (hed.symm.trans (hA'_ed _ hzA))
      simp [show s = 0 by omega]
    · have : j - s = j + 1 := Nat.cast_injective (hed.symm.trans (hB'_ed _ hzB)); omega
  have hQG_path : ∀ r, (QG r).IsPath := fun r ↦
    (Walk.isPath_copy _ _ _).mpr
      (bfsTreeWalk_isPath (hA'_ed (a r) (haA r)) dstar hdstar_le).reverse
  have hW_path : ∀ r, (W r).IsPath := fun r ↦ by
    dsimp only [W]; rw [Walk.isPath_append]
    refine ⟨(hP_path r).map (fun _ _ h ↦ h), (hQG_path r).tail, fun z hzP hzQtail ↦ ?_⟩
    have hza : z = a r := hmeet r r hzP (List.mem_of_mem_tail hzQtail)
    subst hza; exact (hQG_path r).start_notMem_tail_support hzQtail
  have hW_len : ∀ r, (W r).length = ℓ := fun r ↦ by
    dsimp only [W, PG, QG]
    rw [Walk.length_append, Walk.length_map, hP_len r, Walk.length_copy, Walk.length_reverse,
      bfsTreeWalk_length]
    omega
  have hQ_inter : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ z, z ∈ (QG r₁).support → z ∈ (QG r₂).support →
      z = rstar := by
    intro r₁ r₂ hne z hz₁ hz₂
    obtain ⟨s₁, hs₁, rfl⟩ := (hQG_supp r₁ z).mp hz₁
    obtain ⟨s₂, hs₂, heq⟩ := (hQG_supp r₂ _).mp hz₂
    have hed1 := iterate_bfsParent_edist (hA'_ed (a r₁) (haA r₁)) s₁ (by omega)
    have hed2 := iterate_bfsParent_edist (hA'_ed (a r₂) (haA r₂)) s₂ (by omega)
    have hs_eq : s₁ = s₂ := by
      have : j - s₁ = j - s₂ := Nat.cast_injective (hed1.symm.trans (heq ▸ hed2)); omega
    subst hs_eq
    rcases eq_or_lt_of_le hs₁ with rfl | hlt
    · exact hrstar (a r₁) (haA r₁)
    · exfalso
      have hcol_eq : col (a r₁) = col (a r₂) := by
        dsimp only [col]
        rw [show dstar - 1 = (dstar - 1 - s₁) + s₁ by omega, Function.iterate_add_apply,
          Function.iterate_add_apply]
        exact congrArg ((bfsParent G v₀)^[dstar - 1 - s₁]) heq
      exact hP_col r₁ r₂ hne hcol_eq
  have hW_disj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ z, z ∈ (W r₁).support → z ∈ (W r₂).support →
      z = w₀ ∨ z = rstar := by
    intro r₁ r₂ hne z hz₁ hz₂
    have hsplit : ∀ r, z ∈ (W r).support → z ∈ (PG r).support ∨ z ∈ (QG r).support.tail := by
      intro r hzr
      rcases ((PG r).append (QG r)).mem_support_iff.mp hzr with rfl | htail
      · exact Or.inl (PG r).start_mem_support
      · rw [Walk.mem_tail_support_append_iff] at htail
        exact htail.elim (fun h ↦ Or.inl (List.mem_of_mem_tail h)) Or.inr
    have hP_inter : ∀ x, x ∈ (PG r₁).support → x ∈ (PG r₂).support → x = w₀ := by
      intro x hx₁ hx₂; rw [hPG_supp] at hx₁ hx₂
      rcases (P r₁).mem_support_iff.mp hx₁ with rfl | ht₁
      · rfl
      · exact ((P r₂).mem_support_iff.mp hx₂).elim id fun ht₂ ↦
          False.elim (hP_disj r₁ r₂ hne ht₁ ht₂)
    rcases hsplit r₁ hz₁ with hp₁ | hq₁ <;> rcases hsplit r₂ hz₂ with hp₂ | hq₂
    · exact Or.inl (hP_inter z hp₁ hp₂)
    · exact False.elim ((hQG_path r₂).start_notMem_tail_support
        (hmeet r₁ r₂ hp₁ (List.mem_of_mem_tail hq₂) ▸ hq₂))
    · exact False.elim ((hQG_path r₁).start_notMem_tail_support
        (hmeet r₂ r₁ hp₂ (List.mem_of_mem_tail hq₁) ▸ hq₁))
    · exact Or.inr (hQ_inter r₁ r₂ hne z (List.mem_of_mem_tail hq₁) (List.mem_of_mem_tail hq₂))
  exact thetaGraph_isContained_of_paths hℓ hw₀_ne_rstar W hW_path hW_len hW_disj

private lemma card_edgeFinset_induce_subset_bfsLayers_le [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ t j : ℕ} (hℓ : 2 ≤ ℓ) (hjℓ : j ≤ ℓ - 1)
    (v₀ : V) (hfree : (thetaGraph (fun _ : Fin t ↦ ℓ)).Free G) :
    ∀ dstar : ℕ, 1 ≤ dstar → dstar ≤ j →
      ∀ (rstar : V) (A B : Finset V),
        (∀ a ∈ A, G.edist v₀ a = (j : ℕ∞)) →
        (∀ b ∈ B, G.edist v₀ b = ((j + 1 : ℕ) : ℕ∞)) →
        (∀ a ∈ A, (bfsParent G v₀)^[dstar] a = rstar) →
        ∑ a ∈ A, (B.filter (G.Adj a)).card ≤
          (t * (ℓ + 2) + 3) ^ dstar * (A.card + B.card) := by
  classical
  cases nonempty_fintype V
  let M : ℕ := t * (ℓ + 2) + 2
  have hsum_comm : ∀ (X Y : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj],
      ∑ x ∈ X, (Y.filter (H.Adj x)).card = ∑ y ∈ Y, (X.filter (H.Adj y)).card := by
    intro X Y H _
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by simp [H.adj_comm]
  intro dstar hdstar1
  induction dstar with
  | zero => omega
  | succ d ih =>
    intro hd_le rstar A B hA_ed hB_ed hrstar
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
      have : j = j + 1 := Nat.cast_injective ((hA_ed x hxA).symm.trans (hB_ed x hxB)); omega
    let col : V → V := fun a ↦ (bfsParent G v₀)^[d] a
    let hasRep : V → V → Prop := fun b c ↦ ∃ a ∈ A, G.Adj b a ∧ col a = c
    let rep : V → V → V := fun b c ↦ if h : hasRep b c then Classical.choose h else v₀
    have rep_spec : ∀ {b c}, hasRep b c →
        rep b c ∈ A ∧ G.Adj b (rep b c) ∧ col (rep b c) = c := fun h ↦ by
      dsimp only [rep]; split_ifs; exact Classical.choose_spec h
    let K : SimpleGraph V :=
      { Adj := fun x y ↦
          (x ∈ B ∧ y ∈ A ∧ hasRep x (col y) ∧ y = rep x (col y)) ∨
          (y ∈ B ∧ x ∈ A ∧ hasRep y (col x) ∧ x = rep y (col x))
        symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨hB, hA, _⟩ ↦ Finset.disjoint_left.mp hdisjAB hA hB)
          (fun ⟨hB, hA, _⟩ ↦ Finset.disjoint_left.mp hdisjAB hA hB)⟩ }
    have hKG : K ≤ G := fun _ _ hadj ↦ hadj.elim
      (fun ⟨_, _, hrep, hy⟩ ↦ hy ▸ (rep_spec hrep).2.1)
      (fun ⟨_, _, hrep, hx⟩ ↦ hx ▸ (rep_spec hrep).2.1.symm)
    have hK_bip : K.IsBipartiteWith (A : Set V) (B : Set V) :=
      ⟨disjoint_coe.mpr hdisjAB, fun _ _ hadj ↦ hadj.elim
        (fun ⟨hxB, hyA, _⟩ ↦ Or.inr ⟨hxB, hyA⟩) (fun ⟨hyB, hxA, _⟩ ↦ Or.inl ⟨hxA, hyB⟩)⟩
    have hcol_inj : ∀ b ∈ B, ∀ a₁ ∈ A, ∀ a₂ ∈ A, K.Adj b a₁ → K.Adj b a₂ →
        col a₁ = col a₂ → a₁ = a₂ := fun b hb a₁ _ a₂ _ h1 h2 heq ↦ by
      have ha1 := h1.elim (fun ⟨_, _, _, h⟩ ↦ h)
        (fun ⟨_, hbA, _⟩ ↦ False.elim (Finset.disjoint_left.mp hdisjAB hbA hb))
      have ha2 := h2.elim (fun ⟨_, _, _, h⟩ ↦ h)
        (fun ⟨_, hbA, _⟩ ↦ False.elim (Finset.disjoint_left.mp hdisjAB hbA hb))
      rw [ha1, ha2, heq]
    have hK_edges_le : K.edgeFinset.card ≤ M * (A.card + B.card) := by
      by_contra hgt; push Not at hgt
      have hgt' : M * A.card + M * B.card < K.edgeFinset.card := by linarith
      obtain ⟨A', hA'A, B', hB'B, hA'ne, hB'ne, hdegA', hdegB'⟩ :=
        exists_subset_bipartite_minDegree_ge hK_bip hgt'
      exact hfree (exists_thetaGraph_of_pruned_minDegree hKG hℓ (Nat.succ_pos d) hd_le hjℓ
        hA'ne hB'ne (fun a ha ↦ hA_ed a (hA'A ha)) (fun b hb ↦ hB_ed b (hB'B hb))
        (fun a ha ↦ hrstar a (hA'A ha))
        (fun b hb a₁ ha₁ a₂ ha₂ h1 h2 hc ↦
          hcol_inj b (hB'B hb) a₁ (hA'A ha₁) a₂ (hA'A ha₂) h1 h2 (by simpa [col] using hc))
        hdegA' hdegB')
    have hK_sum : ∑ b ∈ B, (A.filter (K.Adj b)).card = K.edgeFinset.card := by
      have hnoA : ∀ x ∈ A, ∀ y ∈ A, ¬ K.Adj x y := fun x hx y hy hadj ↦
        (hK_bip.mem_of_adj hadj).elim (fun ⟨_, hyB⟩ ↦ Finset.disjoint_left.mp hdisjAB hy hyB)
          (fun ⟨hxB, _⟩ ↦ Finset.disjoint_left.mp hdisjAB hx hxB)
      have hnoB : ∀ x ∈ B, ∀ y ∈ B, ¬ K.Adj x y := fun x hx y hy hadj ↦
        (hK_bip.mem_of_adj hadj).elim (fun ⟨hxA, _⟩ ↦ Finset.disjoint_left.mp hdisjAB hxA hx)
          (fun ⟨_, hyA⟩ ↦ Finset.disjoint_left.mp hdisjAB hyA hy)
      rw [← hsum_comm A B K, ← card_edgeFinset_induce_union_eq_sum K hdisjAB hnoA hnoB]
      refine card_bij (fun e _ ↦ Sym2.map Subtype.val e)
        (fun e he ↦ by
          induction e using Sym2.ind with | _ x y =>
          have hxy : K.Adj x.val y.val := mem_edgeFinset.mp he
          exact mem_edgeFinset.mpr hxy)
        (fun e₁ _ e₂ _ h ↦ by
          induction e₁ using Sym2.ind with | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with | _ x₂ y₂ => simpa [Sym2.eq_iff] using h)
        (fun e he ↦ ?_)
      obtain ⟨u, hu, w, hw, rfl⟩ := (isBipartiteWith_coe_iff_edgeFinset.mp hK_bip).2 e he
      have hadj_uw : K.Adj u w := mem_edgeFinset.mp he
      exact ⟨s(⟨u, mem_union_left B hu⟩, ⟨w, mem_union_right A hw⟩),
        mem_edgeFinset.mpr hadj_uw, rfl⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hsum_eq : ∑ a ∈ A, (B.filter (G.Adj a)).card = K.edgeFinset.card := by
        rw [hsum_comm A B G, ← hK_sum]
        refine Finset.sum_congr rfl fun b hb ↦ congrArg Finset.card (Finset.ext fun a ↦ ?_)
        simp only [mem_filter]
        refine ⟨fun ⟨haA, hadj⟩ ↦ ⟨haA, Or.inl ⟨hb, haA, ⟨a, haA, hadj, rfl⟩, ?_⟩⟩,
          fun ⟨haA, hadj⟩ ↦ ⟨haA, hKG hadj⟩⟩
        exact (rep_spec (b := b) (c := col a) ⟨a, haA, hadj, rfl⟩).2.2.symm
      rw [hsum_eq, pow_one]
      exact hK_edges_le.trans (Nat.mul_le_mul_right _ (by dsimp only [M]; omega))
    · let C : Finset V := A.image col
      let Ac : V → Finset V := fun c ↦ A.filter fun a ↦ col a = c
      let Bc : V → Finset V := fun c ↦ B.filter fun b ↦ ∃ a ∈ Ac c, G.Adj b a
      have hA_part : ∑ c ∈ C, (Ac c).card = A.card :=
        (Finset.card_eq_sum_card_fiberwise (fun a ha ↦ mem_image_of_mem col ha)).symm
      have hBc_le_K : ∀ b ∈ B, (C.filter fun c ↦ b ∈ Bc c).card ≤ (A.filter (K.Adj b)).card := by
        intro b hb
        refine Finset.card_le_card_of_injOn (fun c ↦ rep b c) (fun c hc ↦ ?_)
          (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
        · obtain ⟨_, a, haAc, hadj⟩ := mem_filter.mp (mem_filter.mp hc).2
          have hrep : hasRep b c := ⟨a, (mem_filter.mp haAc).1, hadj, (mem_filter.mp haAc).2⟩
          have hspec := rep_spec hrep
          exact mem_filter.mpr ⟨hspec.1, Or.inl ⟨hb, hspec.1, hspec.2.2.symm ▸ hrep,
            by rw [hspec.2.2]⟩⟩
        · obtain ⟨_, a₁, haAc₁, hadj₁⟩ := mem_filter.mp (mem_filter.mp hc₁).2
          obtain ⟨_, a₂, haAc₂, hadj₂⟩ := mem_filter.mp (mem_filter.mp hc₂).2
          have hs₁ := (rep_spec ⟨a₁, (mem_filter.mp haAc₁).1, hadj₁, (mem_filter.mp haAc₁).2⟩).2.2
          have hs₂ := (rep_spec ⟨a₂, (mem_filter.mp haAc₂).1, hadj₂, (mem_filter.mp haAc₂).2⟩).2.2
          exact hs₁.symm.trans ((congrArg col heq).trans hs₂)
      have hB_sum_le : ∑ c ∈ C, (Bc c).card ≤ K.edgeFinset.card := by
        have h1 : ∀ c ∈ C, (Bc c).card = ∑ b ∈ B, if b ∈ Bc c then 1 else 0 := fun c _ ↦ by
          rw [← Finset.card_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ B)]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← hK_sum]
        exact Finset.sum_le_sum fun b hb ↦ by rw [← Finset.card_filter]; exact hBc_le_K b hb
      have hed_split : ∑ a ∈ A, (B.filter (G.Adj a)).card =
          ∑ c ∈ C, ∑ a ∈ Ac c, ((Bc c).filter (G.Adj a)).card := by
        have hfib : A = C.biUnion Ac := by
          ext a; simp only [C, Ac, mem_biUnion, mem_image, mem_filter]
          exact ⟨fun ha ↦ ⟨col a, ⟨a, ha, rfl⟩, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
        have hdisj_Ac : (C : Set V).PairwiseDisjoint Ac := fun c₁ _ c₂ _ hne ↦
          Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
            hne ((mem_filter.mp ha₁).2.symm.trans (mem_filter.mp ha₂).2)
        conv_lhs => rw [hfib]
        rw [Finset.sum_biUnion hdisj_Ac]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
        congr 1; ext b; simp only [Bc, mem_filter]
        exact ⟨fun ⟨hbB, hadj⟩ ↦ ⟨⟨hbB, a, ha, hadj.symm⟩, hadj⟩,
          fun ⟨⟨hbB, _⟩, hadj⟩ ↦ ⟨hbB, hadj⟩⟩
      rw [hed_split]
      calc ∑ c ∈ C, ∑ a ∈ Ac c, ((Bc c).filter (G.Adj a)).card
          ≤ ∑ c ∈ C, (t * (ℓ + 2) + 3) ^ d * ((Ac c).card + (Bc c).card) :=
            Finset.sum_le_sum fun c _ ↦ ih (by omega) (by omega) c (Ac c) (Bc c)
              (fun a ha ↦ hA_ed a (mem_filter.mp ha).1)
              (fun b hb ↦ hB_ed b (mem_filter.mp hb).1) (fun a ha ↦ (mem_filter.mp ha).2)
        _ = (t * (ℓ + 2) + 3) ^ d * (∑ c ∈ C, (Ac c).card + ∑ c ∈ C, (Bc c).card) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (t * (ℓ + 2) + 3) ^ d * (A.card + M * (A.card + B.card)) := by
            rw [hA_part]; exact Nat.mul_le_mul_left _
              (Nat.add_le_add_left (hB_sum_le.trans hK_edges_le) _)
        _ ≤ (t * (ℓ + 2) + 3) ^ d * ((M + 1) * (A.card + B.card)) :=
            Nat.mul_le_mul_left _ (by linarith)
        _ = (t * (ℓ + 2) + 3) ^ (d + 1) * (A.card + B.card) := by
            change (t * (ℓ + 2) + 3) ^ d * ((t * (ℓ + 2) + 3) * (A.card + B.card)) = _
            rw [pow_succ, mul_assoc]

/-- **Faudree–Simonovits adjacent BFS layer bound**: in a finite bipartite `θ_{ℓ, t}`-free simple
graph `G` (`2 ≤ ℓ`), for any `t : ℕ`, any root `v₀`, and any `1 ≤ j ≤ ℓ - 1`, the BFS layers
`L r = {v | G.edist v₀ v = r}` satisfy
`e(L_j, L_{j+1}) ≤ (t * (ℓ + 2) + 3) ^ j * (|L_j| + |L_{j+1}|)`. -/
theorem card_edgeFinset_induce_bfsLayers_le_of_free_thetaGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {ℓ t j : ℕ} (hℓ : 2 ≤ ℓ) (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ - 1)
    (v₀ : V) (hfree : (thetaGraph (fun _ : Fin t ↦ ℓ)).Free G) :
    let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (r : ℕ∞)
    (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card ≤
      (t * (ℓ + 2) + 3) ^ j * ((L j).card + (L (j + 1)).card) := by
  classical
  intro L
  have hLdisj : Disjoint (L j) (L (j + 1)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv1 hv2
      exact (by omega : j ≠ j + 1) (Nat.cast_injective (hv1.symm.trans hv2))
  have hnoLj : ∀ u ∈ L j, ∀ v ∈ L j, ¬ G.Adj u v := fun u hu v hv ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have hnoLj1 : ∀ u ∈ L (j + 1), ∀ v ∈ L (j + 1), ¬ G.Adj u v := fun u hu v hv ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hu).2 (mem_filter.mp hv).2
  rw [card_edgeFinset_induce_union_eq_sum G hLdisj hnoLj hnoLj1]
  exact card_edgeFinset_induce_subset_bfsLayers_le G hℓ hjℓ v₀ hfree j hj1 le_rfl
    v₀ (L j) (L (j + 1))
    (fun a ha ↦ (mem_filter.mp ha).2) (fun b hb ↦ (mem_filter.mp hb).2)
    (fun a ha ↦ by
      have hed := iterate_bfsParent_edist (mem_filter.mp ha).2 j le_rfl
      simp only [Nat.sub_self, Nat.cast_zero, edist_eq_zero_iff] at hed
      exact hed.symm)

private lemma exists_dense_adjacent_layers_theta [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {ℓ B d : ℕ} (hℓ : 2 ≤ ℓ) (hB : 3 ≤ B) (hd : 4 * B ≤ d) (hmin : ∀ v : V, d + 1 ≤ G.degree v)
    (v₀ : V) (hvol : (Fintype.card V : ℝ) < ((d : ℝ) / (4 * (B : ℝ))) ^ (ℓ - 1) * (d : ℝ)) :
    let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (r : ℕ∞)
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ ℓ - 1 ∧
      B * ((L j).card + (L (j + 1)).card) <
        (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card := by
  classical
  intro L
  have hLdisj : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → Disjoint (L r₁) (L r₂) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne (Nat.cast_injective ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2))
  have hL0 : L 0 = {v₀} := by
    ext v; simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
      edist_eq_zero_iff]
    exact eq_comm
  have hL1_card : d + 1 ≤ (L 1).card := by
    have hL1 : L 1 = G.neighborFinset v₀ := by ext v; simp [L, mem_neighborFinset]
    rw [hL1, card_neighborFinset_eq_degree]; exact hmin v₀
  have hno_inner : ∀ r : ℕ, ∀ x ∈ L r, ∀ y ∈ L r, ¬ G.Adj x y := fun _ _ hx _ hy ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hx).2 (mem_filter.mp hy).2
  let α : ℝ := (d : ℝ) / (4 * (B : ℝ))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hα_ge : 1 ≤ α := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (B : ℝ)), one_mul]; exact_mod_cast hd
  have hexists : ∃ i : ℕ, 1 ≤ i ∧ i ≤ ℓ - 1 ∧ ((L (i + 1)).card : ℝ) < α * ((L i).card : ℝ) := by
    by_contra hall; push Not at hall
    have hgrow : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → α ^ (m - 1) * ((L 1).card : ℝ) ≤ ((L m).card : ℝ) := by
      intro m hm1 hmℓ; induction m with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0; simp
        · calc α ^ (s + 1 - 1) * ((L 1).card : ℝ)
              = α * (α ^ (s - 1) * ((L 1).card : ℝ)) := by
                rw [show s + 1 - 1 = (s - 1) + 1 by omega, pow_succ]; ring
            _ ≤ α * ((L s).card : ℝ) :=
                mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (by linarith)
            _ ≤ ((L (s + 1)).card : ℝ) := hall s (by omega) (by omega)
    have hLℓ := hgrow ℓ (by omega) le_rfl
    have hLℓ_le : ((L ℓ).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (card_le_univ (L ℓ))
    have hL1_gt : (d : ℝ) < ((L 1).card : ℝ) := by
      have : ((d + 1 : ℕ) : ℝ) ≤ ((L 1).card : ℝ) := by exact_mod_cast hL1_card
      push_cast at this; linarith
    have hlt := mul_lt_mul_of_pos_left hL1_gt (by positivity : (0 : ℝ) < α ^ (ℓ - 1))
    linarith
  let i : ℕ := Nat.find hexists
  obtain ⟨hi1, hiℓ, hi_drop⟩ := Nat.find_spec hexists
  have hi_drop' : ((L (i + 1)).card : ℝ) < α * ((L i).card : ℝ) := hi_drop
  have hnondec : ∀ s : ℕ, 1 ≤ s → s < i → ((L s).card : ℝ) ≤ ((L (s + 1)).card : ℝ) := by
    intro s hs1 hsi
    have hle : α * ((L s).card : ℝ) ≤ ((L (s + 1)).card : ℝ) := by
      by_contra hlt; push Not at hlt; exact Nat.find_min hexists hsi ⟨hs1, by omega, hlt⟩
    have : (0 : ℝ) ≤ ((L s).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hLi_pos : 0 < (L i).card := by
    have hmono : ∀ s : ℕ, 1 ≤ s → s ≤ i → ((L 1).card : ℝ) ≤ ((L s).card : ℝ) := by
      intro s hs1 hsi; induction s with
      | zero => omega
      | succ u ih =>
        exact if hu0 : u = 0 then by subst hu0; exact le_rfl
          else (ih (by omega) (by omega)).trans (hnondec u (by omega) (by omega))
    have h2 : (0 : ℝ) < ((L 1).card : ℝ) := by exact_mod_cast (by omega : 0 < (L 1).card)
    exact_mod_cast (lt_of_lt_of_le h2 (hmono i hi1 le_rfl))
  let ePrev : ℕ := ∑ v ∈ L i, ((L (i - 1)).filter (G.Adj v)).card
  let eNext : ℕ := ∑ v ∈ L i, ((L (i + 1)).filter (G.Adj v)).card
  have hsum_deg : ePrev + eNext = ∑ v ∈ L i, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hd_sub : Disjoint ((L (i - 1)).filter (G.Adj v)) ((L (i + 1)).filter (G.Adj v)) :=
      (hLdisj (i - 1) (i + 1) (by omega)).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint hd_sub, ← card_neighborFinset_eq_degree]
    congr 1; ext w; simp only [mem_union, mem_filter, mem_neighborFinset]
    exact ⟨fun h ↦ h.elim And.right And.right, fun hadj ↦
      (edist_neighbor_cases hbip hi1 (mem_filter.mp hv).2 hadj).elim
        (fun hw ↦ Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hadj⟩)
        (fun hw ↦ Or.inr ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hadj⟩)⟩
  have hsum_strict : (d : ℝ) * ((L i).card : ℝ) < (ePrev : ℝ) + (eNext : ℝ) := by
    have hlb : (d + 1) * (L i).card ≤ ePrev + eNext := by
      rw [hsum_deg]
      calc (d + 1) * (L i).card = ∑ _v ∈ L i, (d + 1) := by simp [mul_comm]
        _ ≤ ∑ v ∈ L i, G.degree v := Finset.sum_le_sum fun v _ ↦ hmin v
    have h1 : ((d + 1 : ℕ) : ℝ) * ((L i).card : ℝ) ≤ (ePrev : ℝ) + (eNext : ℝ) := by
      exact_mod_cast hlb
    have h2 : (0 : ℝ) < ((L i).card : ℝ) := by exact_mod_cast hLi_pos
    push_cast at h1; nlinarith
  have hePrev_eq :
      (G.induce ((L (i - 1) ∪ L i : Finset V) : Set V)).edgeFinset.card = ePrev := by
    rw [union_comm]
    exact card_edgeFinset_induce_union_eq_sum G (hLdisj i (i - 1) (by omega))
      (hno_inner i) (hno_inner (i - 1))
  have heNext_eq :
      (G.induce ((L i ∪ L (i + 1) : Finset V) : Set V)).edgeFinset.card = eNext :=
    card_edgeFinset_induce_union_eq_sum G (hLdisj i (i + 1) (by omega))
      (hno_inner i) (hno_inner (i + 1))
  by_cases hcase : (d : ℝ) / 2 * ((L i).card : ℝ) < (ePrev : ℝ)
  · have hi2 : 2 ≤ i := by
      by_contra hlt; have hi_eq : i = 1 := by omega
      have hbound : ePrev ≤ (L i).card := by
        calc ePrev ≤ ∑ _v ∈ L i, (L (i - 1)).card :=
              Finset.sum_le_sum fun _ _ ↦ card_le_card (filter_subset _ _)
          _ = (L i).card := by simp [hi_eq, hL0]
      have hboundR : (ePrev : ℝ) ≤ ((L i).card : ℝ) := by exact_mod_cast hbound
      have hd12 : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 12 ≤ d)
      have hposR : (0 : ℝ) < ((L i).card : ℝ) := by exact_mod_cast hLi_pos
      nlinarith
    have hprev_le : ((L (i - 1)).card : ℝ) ≤ ((L i).card : ℝ) := by
      simpa [show i - 1 + 1 = i by omega] using hnondec (i - 1) (by omega) (by omega)
    refine ⟨i - 1, by omega, by omega, ?_⟩
    rw [show i - 1 + 1 = i by omega, hePrev_eq]
    have hltR : ((B * ((L (i - 1)).card + (L i).card) : ℕ) : ℝ) < (ePrev : ℝ) := by
      have hdR : 4 * (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      push_cast; nlinarith
    exact_mod_cast hltR
  · have hnext_gt : (d : ℝ) / 2 * ((L i).card : ℝ) < (eNext : ℝ) := by linarith
    refine ⟨i, hi1, hiℓ, ?_⟩
    rw [heNext_eq]
    have hltR : ((B * ((L i).card + (L (i + 1)).card) : ℕ) : ℝ) < (eNext : ℝ) := by
      have hposR : (0 : ℝ) < ((L i).card : ℝ) := by exact_mod_cast hLi_pos
      have hcard_u : ((L i).card : ℝ) + ((L (i + 1)).card : ℝ) < 2 * α * ((L i).card : ℝ) := by
        nlinarith
      have hcancel : (B : ℝ) * (2 * α * ((L i).card : ℝ)) = (d : ℝ) / 2 * ((L i).card : ℝ) := by
        dsimp only [α]; field_simp [hB_pos.ne']; ring
      push_cast; nlinarith
    exact_mod_cast hltR

private lemma ncard_edgeSet_le_of_free_thetaGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ t : ℕ} (hℓ : 2 ≤ ℓ)
    (hG : (thetaGraph (fun _ : Fin t ↦ ℓ)).Free G) :
    (G.edgeSet.ncard : ℝ) ≤
      10 * ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  classical
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]
  change (G.edgeFinset.card : ℝ) ≤ _
  let B : ℕ := (t * (ℓ + 2) + 3) ^ ℓ
  have hB3 : 3 ≤ B :=
    (le_self_pow₀ (by omega) (by omega)).trans (Nat.pow_le_pow_left (by omega) ℓ)
  have hB_cast : (B : ℝ) = ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ := by simp [B]
  rw [← hB_cast]
  by_cases hn0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hE : G.edgeFinset = ∅ := by ext e; rcases e with ⟨a, _⟩; exact isEmptyElim a
    rw [hE, card_empty, hn0, Nat.cast_zero, Real.zero_rpow (by positivity), mul_zero]
  set n : ℕ := Fintype.card V
  by_contra hgt; push Not at hgt
  let d : ℕ := ⌈4 * (B : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊
  have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hrpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (ℓ : ℝ)) := Real.one_le_rpow hnR_ge (by positivity)
  have hd_lb_real : 4 * (B : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_ge_4B : 4 * B ≤ d := by
    have hBR : (0 : ℝ) ≤ (B : ℝ) := by positivity
    have : 4 * (B : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hd_lt_5B : (d : ℝ) < 5 * (B : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (B : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ)))
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
    nlinarith
  have h2dn_lt : 2 * d * n < G.edgeFinset.card := by
    have hltR : ((2 * d * n : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
      have hsplit : (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) = (n : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
        rw [Real.rpow_add hnR_pos, Real.rpow_one]
      push_cast; rw [hsplit] at hgt; nlinarith
    exact_mod_cast hltR
  obtain ⟨G₁, inst₁, hG₁le, hG₁bip, hG₁card⟩ := exists_isBipartite_le_two_mul_card_edgeFinset_ge G
  have hG₁_edges : d * n < G₁.edgeFinset.card := by
    have : 2 * d * n = 2 * (d * n) := by ring
    omega
  obtain ⟨S, ⟨v₀, hv₀⟩, hSmin⟩ := exists_induce_minDegree_ge_of_card_edgeFinset_gt hG₁_edges
  let G₂ : SimpleGraph S := G₁.induce (S : Set V)
  have hG₂bip : G₂.IsBipartite :=
    let ⟨c⟩ := hG₁bip; ⟨c.comp (Embedding.induce (S : Set V)).toHom⟩
  have hG₂min : ∀ v : S, d + 1 ≤ G₂.degree v := fun v ↦ hSmin.trans (G₂.minDegree_le_degree v)
  have hvol : (Fintype.card S : ℝ) < ((d : ℝ) / (4 * (B : ℝ))) ^ (ℓ - 1) * (d : ℝ) := by
    have hpow_lb : (4 * (B : ℝ)) ^ ℓ * (n : ℝ) ≤ (d : ℝ) ^ ℓ := by
      have hp := pow_le_pow_left₀ (by positivity) hd_lb_real ℓ
      rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (ℓ : ℝ))) ℓ,
        ← Real.rpow_mul hnR_pos.le, one_div_mul_cancel hℓR_pos.ne', Real.rpow_one] at hp
    have hdiv_eq : ((d : ℝ) / (4 * (B : ℝ))) ^ (ℓ - 1) * (d : ℝ) =
        (d : ℝ) ^ ℓ / (4 * (B : ℝ)) ^ (ℓ - 1) := by
      rw [div_pow, div_mul_eq_mul_div, ← pow_succ, show ℓ - 1 + 1 = ℓ by omega]
    have hbig : 4 * (B : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ ℓ / (4 * (B : ℝ)) ^ (ℓ - 1) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 * (B : ℝ)) ^ (ℓ - 1))]
      calc 4 * (B : ℝ) * (n : ℝ) * (4 * (B : ℝ)) ^ (ℓ - 1)
          = (4 * (B : ℝ)) ^ ℓ * (n : ℝ) := by
            rw [mul_right_comm, ← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
        _ ≤ (d : ℝ) ^ ℓ := hpow_lb
    have hS_le : (Fintype.card S : ℝ) ≤ (n : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast (card_le_univ S)
    have hB3R : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB3
    rw [hdiv_eq]; nlinarith
  obtain ⟨j, hj1, hjℓ, hdense⟩ :=
    exists_dense_adjacent_layers_theta G₂ hG₂bip hℓ hB3 hd_ge_4B hG₂min ⟨v₀, hv₀⟩ hvol
  have hG₂_free : (thetaGraph (fun _ : Fin t ↦ ℓ)).Free G₂ := fun hcopy₂ ↦
    hG ((hcopy₂.trans ⟨Copy.induce G₁ (S : Set V)⟩).trans (IsContained.of_le hG₁le))
  have hlayer_le := card_edgeFinset_induce_bfsLayers_le_of_free_thetaGraph G₂ hG₂bip hℓ hj1 hjℓ
    ⟨v₀, hv₀⟩ hG₂_free
  have hmul_le := Nat.mul_le_mul_right
    (((Finset.univ.filter fun v : S ↦ G₂.edist ⟨v₀, hv₀⟩ v = (j : ℕ∞)).card) +
      ((Finset.univ.filter fun v : S ↦ G₂.edist ⟨v₀, hv₀⟩ v = ((j + 1 : ℕ) : ℕ∞)).card))
    (Nat.pow_le_pow_right (by omega) (by omega) : (t * (ℓ + 2) + 3) ^ j ≤ B)
  exact absurd (hlayer_le.trans hmul_le) (not_le.mpr hdense)

/-- **Faudree–Simonovits theta-graph Turán theorem** (explicit constant form): for `2 ≤ ℓ` and any
`t : ℕ`, every finite `thetaGraph (fun _ : Fin t ↦ ℓ)`-free simple graph `G` satisfies
`|E(G)| ≤ 10 * (t * (ℓ + 2) + 3) ^ ℓ * |V(G)| ^ (1 + 1 / ℓ)`. -/
theorem card_edgeFinset_le_of_free_thetaGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ t : ℕ} (hℓ : 2 ≤ ℓ)
    (hG : (thetaGraph (fun _ : Fin t ↦ ℓ)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      10 * ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  have hncard : #G.edgeFinset = G.edgeSet.ncard := by
    classical rw [Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
  rw [hncard]; exact ncard_edgeSet_le_of_free_thetaGraph hℓ hG

/-- **Faudree–Simonovits theta-graph Turán theorem** (existential constant form): for `2 ≤ ℓ` and
`1 ≤ t`, there exists `C > 0` such that every finite `thetaGraph (fun _ : Fin t ↦ ℓ)`-free simple
graph `G` satisfies `|E(G)| ≤ C * |V(G)| ^ (1 + 1 / ℓ)`. -/
theorem exists_card_edgeFinset_le_of_free_thetaGraph.{u} {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (_ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
        (thetaGraph (fun _ : Fin t ↦ ℓ)).Free G →
        (#G.edgeFinset : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) :=
  ⟨10 * ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ, by positivity,
    fun _ _ hG ↦ card_edgeFinset_le_of_free_thetaGraph hℓ hG⟩

/-- **Faudree–Simonovits upper bound on the extremal number**: for `2 ≤ ℓ`, `t : ℕ`, and `n : ℕ`,
`ex(n; θ_{ℓ, t}) ≤ 10 * (t * (ℓ + 2) + 3) ^ ℓ * n ^ (1 + 1 / ℓ)`. -/
theorem extremalNumber_thetaGraph_le {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (extremalNumber n (thetaGraph (fun _ : Fin t ↦ ℓ)) : ℝ) ≤
      10 * ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  have hm : (0 : ℝ) ≤
      10 * ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg (V := Fin n) (thetaGraph (fun _ : Fin t ↦ ℓ)) hm]
  intro G _ hG
  simpa only [Fintype.card_fin] using card_edgeFinset_le_of_free_thetaGraph hℓ hG

/-- **Faudree–Simonovits extremal-number bound** (existential constant form): for `2 ≤ ℓ` and
`1 ≤ t`, there exists `C > 0` such that `ex(n; θ_{ℓ, t}) ≤ C * n ^ (1 + 1 / ℓ)` for all `n`. -/
theorem exists_extremalNumber_thetaGraph_le {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (_ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (extremalNumber n (thetaGraph (fun _ : Fin t ↦ ℓ)) : ℝ) ≤
        C * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) :=
  ⟨10 * ((t * (ℓ + 2) + 3 : ℕ) : ℝ) ^ ℓ, by positivity, extremalNumber_thetaGraph_le hℓ⟩

end FaudreeSimonovits

/-! ### 3. Bukh–Conlon Order-of-Magnitude Theorem and Concrete Witnesses -/

section BukhConlonTheta

/-- **Tight order of magnitude for uniform theta graphs** (Faudree–Simonovits 1983; Bukh–Conlon
2018): for every `ℓ ≥ 2`, there exists `t₀ ≥ 1` such that for every `t ≥ t₀`, there exist
`c₁ > 0`, `c₂ > 0`, and `N₀ : ℕ` with
`c₁ * n ^ (1 + 1 / ℓ) ≤ ex(n; θ_{ℓ, t}) ≤ c₂ * n ^ (1 + 1 / ℓ)` for all `n ≥ N₀`. -/
theorem exists_extremalNumber_thetaGraph_theta {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c₁ * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
        (extremalNumber n (thetaGraph (fun _ : Fin t ↦ ℓ)) : ℝ) ∧
      (extremalNumber n (thetaGraph (fun _ : Fin t ↦ ℓ)) : ℝ) ≤
        c₂ * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  have hℓ_sub : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hρ_ge : 1 ≤ (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) := by
    rw [rootedDensity_pathGraphEndpoints hℓ, le_div_iff₀ hℓ_sub]; linarith
  have hexp : 2 - 1 / (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) =
      1 + 1 / (ℓ : ℝ) := by
    rw [rootedDensity_pathGraphEndpoints hℓ, one_div_div]; field_simp [hℓ_pos.ne']; ring
  obtain ⟨t₀, ht₀, hlower⟩ := exists_le_extremalNumber_rootedPower
    (isBalancedRooted_pathGraphEndpoints hℓ) hρ_ge
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨c₁, hc₁, N₀, hN₀⟩ := hlower t ht
  obtain ⟨c₂, hc₂, hupper⟩ := exists_extremalNumber_thetaGraph_le (t := t) hℓ (ht₀.trans ht)
  refine ⟨c₁, hc₁, c₂, hc₂, N₀, fun n hn ↦ ⟨?_, hupper n⟩⟩
  rw [extremalNumber_congr_right (thetaGraphIsoRootedPowerPathGraph hℓ), ← hexp]
  exact hN₀ n hn

private def thetaTwoTwoToCycle : (Fin 2 ⊕ Σ _ : Fin 2, Fin (2 - 1)) → Fin 4
  | .inl 0 => 0
  | .inl 1 => 2
  | .inr ⟨0, _⟩ => 1
  | .inr ⟨1, _⟩ => 3

private def cycleToThetaTwoTwo : Fin 4 → (Fin 2 ⊕ Σ _ : Fin 2, Fin (2 - 1))
  | 0 => .inl 0
  | 1 => .inr ⟨0, 0⟩
  | 2 => .inl 1
  | 3 => .inr ⟨1, 0⟩

/-- Explicit graph isomorphism `θ_{2, 2} ≃g C_4` between `thetaGraph (fun _ : Fin 2 ↦ 2)` and
`cycleGraph 4`. -/
def thetaGraphTwoTwoIsoCycleFour : thetaGraph (fun _ : Fin 2 ↦ 2) ≃g cycleGraph 4 where
  toFun := thetaTwoTwoToCycle
  invFun := cycleToThetaTwoTwo
  left_inv x := by
    rcases x with a | ⟨e, i⟩
    · fin_cases a <;> rfl
    · fin_cases e <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by revert x y; decide

/-- Positive witness: the star `K_{1, 3}` is nontrivial (`≠ ⊥`) and `θ_{2, 2}`-free. -/
theorem free_thetaGraph_two_two_completeBipartiteGraph_one_three :
    (thetaGraph (fun _ : Fin 2 ↦ 2)).Free (completeBipartiteGraph (Fin 1) (Fin 3)) ∧
      completeBipartiteGraph (Fin 1) (Fin 3) ≠ ⊥ := by
  obtain ⟨hfree, hne⟩ := free_cycleGraph_four_completeBipartiteGraph_one_three
  exact ⟨fun hcopy ↦ hfree (thetaGraphTwoTwoIsoCycleFour.symm.isContained.trans hcopy), hne⟩

/-- Negative witness: `K_{2, 2}` contains a copy of `θ_{2, 2}`. -/
theorem not_free_thetaGraph_two_two_completeBipartiteGraph_two_two :
    ¬ (thetaGraph (fun _ : Fin 2 ↦ 2)).Free (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  fun hfree ↦ not_free_cycleGraph_four_completeBipartiteGraph_two_two
    (fun hcopy ↦ hfree (thetaGraphTwoTwoIsoCycleFour.isContained.trans hcopy))

end BukhConlonTheta

end SimpleGraph
