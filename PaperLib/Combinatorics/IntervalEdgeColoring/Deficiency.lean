module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deficiency of Finite Simple Graphs for Interval Edge-Colorings

This module develops the deficiency invariant `SimpleGraph.deficiency` of finite simple graphs
(Giaro–Kubale–Małafiejski) directly on top of `PaperLib.Combinatorics.IntervalEdgeColoring.Basic`
(`SimpleGraph.EdgeLabeling.incidentColorSet`, `SimpleGraph.IsIntervalEdgeColoring`, and
`SimpleGraph.IsIntervalColorable`).

## Main declarations

- `SimpleGraph.setDeficiency`: the deficiency `sSup S - sInf S + 1 - S.ncard` of a finite nonempty
  set `S : Set ℕ` (and `0` otherwise), with `setDeficiency_empty`, `setDeficiency_Icc`,
  `setDeficiency_eq_zero_iff_ordConnected`, `setDeficiency_image_add`,
  `setDeficiency_union_Icc_above`, and `setDeficiency_Icc_union_Icc`.
- `SimpleGraph.EdgeLabeling.vertexDeficiency`, `SimpleGraph.EdgeLabeling.coloringDeficiency`, and
  `SimpleGraph.deficiency`: vertex deficiency, proper-coloring deficiency, and minimum graph
  deficiency `def(G)`, with `deficiency_le_coloringDeficiency`,
  `exists_isProperEdgeColoring_coloringDeficiency_eq`, `deficiency_congr`, and the
  zero-deficiency characterization `deficiency_eq_zero_iff_bot_or_isIntervalColorable` /
  `deficiency_eq_zero_iff_isIntervalColorable_of_ne_bot`.
- `SimpleGraph.not_isIntervalColorable_of_dvd_degree_not_dvd_edgeCard`: the divisibility
  obstruction (Casselgren–Khachatrian–Petrosyan): if `d ∣ G.degree v` for all `v` and
  `¬ d ∣ G.edgeFinset.card`, then `¬ G.IsIntervalColorable`.
- `SimpleGraph.odd_card_deficiency_lower_bound`: the odd-order lower bound
  (Borowiecka-Olszewska–Drgas-Burchardt–Hałuszczak): if `Odd (Fintype.card V)`, then
  `2 * G.edgeFinset.card ≤ (Fintype.card V - 1) * G.maxDegree + 2 * G.deficiency`.
- Concrete non-vacuity and sharpness witnesses on `K₂`, `K₃`, and `K₂,₂`:
  `deficiency_completeGraph_fin_two`, `deficiency_completeGraph_fin_three`, and
  `deficiency_completeEquipartiteGraph_two_two`.

## References

* Armen R. Davtyan, Gevorg M. Minasyan, Petros A. Petrosyan, *On the deficiency of complete
  multipartite graphs*, arXiv:1912.01546 (2019) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Finite-set deficiency on `Set ℕ` -/

section SetDeficiency

/-- The *deficiency* `def(S)` of a set `S : Set ℕ` is the number of integers between `sInf S`
and `sSup S` missing from `S`, namely `sSup S - sInf S + 1 - S.ncard` when `S` is finite and
nonempty, and `0` otherwise. -/
noncomputable def setDeficiency (S : Set ℕ) : ℕ := by
  classical
  exact if S.Nonempty ∧ S.Finite then sSup S - sInf S + 1 - S.ncard else 0

/-- Formula for `setDeficiency` on a finite nonempty set. -/
theorem setDeficiency_of_nonempty_finite {S : Set ℕ} (hne : S.Nonempty) (hfin : S.Finite) :
    setDeficiency S = sSup S - sInf S + 1 - S.ncard := by
  unfold setDeficiency
  classical
  simp [hne, hfin]

/-- Formula for `setDeficiency` when `S` is empty or infinite. -/
theorem setDeficiency_of_not_nonempty_and_finite {S : Set ℕ} (h : ¬ (S.Nonempty ∧ S.Finite)) :
    setDeficiency S = 0 := by
  unfold setDeficiency
  classical
  simp [h]

/-- The deficiency of the empty set is `0`. -/
@[simp]
theorem setDeficiency_empty : setDeficiency (∅ : Set ℕ) = 0 :=
  setDeficiency_of_not_nonempty_and_finite (by simp)

/-- For a finite nonempty set `S : Set ℕ`, `sInf S ∈ S`. -/
private theorem sInf_mem_of_nonempty {S : Set ℕ} (hne : S.Nonempty) : sInf S ∈ S :=
  Nat.sInf_mem hne

/-- For a finite nonempty set `S : Set ℕ`, `sSup S ∈ S`. -/
private theorem sSup_mem_of_nonempty_finite {S : Set ℕ} (hne : S.Nonempty) (hfin : S.Finite) :
    sSup S ∈ S :=
  Nat.sSup_mem hne hfin.bddAbove

/-- Every finite nonempty `S : Set ℕ` satisfies `S.ncard ≤ sSup S - sInf S + 1`. -/
theorem ncard_le_sSup_sub_sInf_add_one {S : Set ℕ} (hne : S.Nonempty) (hfin : S.Finite) :
    S.ncard ≤ sSup S - sInf S + 1 := by
  have hsub : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx ↦
    ⟨Nat.sInf_le hx, le_csSup hfin.bddAbove hx⟩
  have hle : sInf S ≤ sSup S := Nat.sInf_le (sSup_mem_of_nonempty_finite hne hfin)
  have hc : S.ncard ≤ (Set.Icc (sInf S) (sSup S)).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
  have hIcc : (Set.Icc (sInf S) (sSup S)).ncard = sSup S + 1 - sInf S := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The deficiency of any closed interval `Set.Icc a b` is `0`. -/
@[simp]
theorem setDeficiency_Icc (a b : ℕ) : setDeficiency (Set.Icc a b) = 0 := by
  by_cases hab : a ≤ b
  · have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    have hfin : (Set.Icc a b).Finite := Set.finite_Icc a b
    rw [setDeficiency_of_nonempty_finite hne hfin]
    have hinf : sInf (Set.Icc a b) = a := le_antisymm
      (Nat.sInf_le (Set.left_mem_Icc.mpr hab))
      (le_csInf hne fun _ hx ↦ hx.1)
    have hsup : sSup (Set.Icc a b) = b := le_antisymm
      (csSup_le hne fun _ hx ↦ hx.2)
      (le_csSup hfin.bddAbove (Set.right_mem_Icc.mpr hab))
    have hcard : (Set.Icc a b).ncard = b + 1 - a := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    rw [hinf, hsup, hcard]; omega
  · rw [Set.Icc_eq_empty hab, setDeficiency_empty]

/-- A finite set `S : Set ℕ` has `setDeficiency S = 0` if and only if `Set.OrdConnected S`. -/
theorem setDeficiency_eq_zero_iff_ordConnected {S : Set ℕ} (hfin : S.Finite) :
    setDeficiency S = 0 ↔ Set.OrdConnected S := by
  by_cases hne : S.Nonempty
  · rw [setDeficiency_of_nonempty_finite hne hfin]
    have hsub : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx ↦
      ⟨Nat.sInf_le hx, le_csSup hfin.bddAbove hx⟩
    have hle : sInf S ≤ sSup S := Nat.sInf_le (sSup_mem_of_nonempty_finite hne hfin)
    have hIcc_card : (Set.Icc (sInf S) (sSup S)).ncard = sSup S - sInf S + 1 := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have hcard_le := ncard_le_sSup_sub_sInf_add_one hne hfin
    constructor
    · intro h0
      have heq : S = Set.Icc (sInf S) (sSup S) :=
        Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.finite_Icc _ _)
      rw [heq]; exact Set.ordConnected_Icc
    · intro hord
      have hsup_sub : Set.Icc (sInf S) (sSup S) ⊆ S :=
        hord.out (sInf_mem_of_nonempty hne) (sSup_mem_of_nonempty_finite hne hfin)
      have heq : S = Set.Icc (sInf S) (sSup S) := Set.Subset.antisymm hsub hsup_sub
      have hcard_eq : S.ncard = (Set.Icc (sInf S) (sSup S)).ncard := congrArg Set.ncard heq
      omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, setDeficiency_empty]
    exact ⟨fun _ ↦ Set.ordConnected_empty, fun _ ↦ rfl⟩

/-- Translating a finite set `S : Set ℕ` upward by `p` preserves `setDeficiency`. -/
theorem setDeficiency_image_add {S : Set ℕ} (hfin : S.Finite) (p : ℕ) :
    setDeficiency ((· + p) '' S) = setDeficiency S := by
  by_cases hne : S.Nonempty
  · have hne' : ((· + p) '' S).Nonempty := hne.image _
    have hfin' : ((· + p) '' S).Finite := hfin.image _
    rw [setDeficiency_of_nonempty_finite hne hfin, setDeficiency_of_nonempty_finite hne' hfin']
    have hinj : Function.Injective (fun x : ℕ ↦ x + p) := fun _ _ h ↦ Nat.add_right_cancel h
    have hcard : ((· + p) '' S).ncard = S.ncard := Set.ncard_image_of_injective S hinj
    have hinf : sInf ((· + p) '' S) = sInf S + p := le_antisymm
      (Nat.sInf_le ⟨sInf S, sInf_mem_of_nonempty hne, rfl⟩)
      (le_csInf hne' fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact Nat.add_le_add_right (Nat.sInf_le hx) p)
    have hsup : sSup ((· + p) '' S) = sSup S + p := le_antisymm
      (csSup_le hne' fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact Nat.add_le_add_right (le_csSup hfin.bddAbove hx) p)
      (le_csSup hfin'.bddAbove ⟨sSup S, sSup_mem_of_nonempty_finite hne hfin, rfl⟩)
    rw [hinf, hsup, hcard]; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Appending an immediately adjacent interval `Set.Icc (sSup S + 1) b` to a finite nonempty
set `S : Set ℕ` preserves its deficiency. -/
theorem setDeficiency_union_Icc_above {S : Set ℕ} (hne : S.Nonempty) (hfin : S.Finite)
    {b : ℕ} (hb : sSup S + 1 ≤ b) :
    setDeficiency (S ∪ Set.Icc (sSup S + 1) b) = setDeficiency S := by
  set I := Set.Icc (sSup S + 1) b
  have hU_ne : (S ∪ I).Nonempty := hne.mono Set.subset_union_left
  have hU_fin : (S ∪ I).Finite := hfin.union (Set.finite_Icc _ _)
  have hdisj : Disjoint S I := Set.disjoint_left.mpr fun x hxS hxI ↦ by
    have := le_csSup hfin.bddAbove hxS; have := hxI.1; omega
  have hinf : sInf (S ∪ I) = sInf S := le_antisymm
    (Nat.sInf_le (Or.inl (sInf_mem_of_nonempty hne)))
    (le_csInf hU_ne fun x hx ↦ by
      rcases hx with hxS | hxI
      · exact Nat.sInf_le hxS
      · have := Nat.sInf_le (sSup_mem_of_nonempty_finite hne hfin); have := hxI.1; omega)
  have hsup : sSup (S ∪ I) = b := le_antisymm
    (csSup_le hU_ne fun x hx ↦ by
      rcases hx with hxS | hxI
      · have := le_csSup hfin.bddAbove hxS; omega
      · exact hxI.2)
    (le_csSup hU_fin.bddAbove (Or.inr (Set.right_mem_Icc.mpr hb)))
  have hcard : (S ∪ I).ncard = S.ncard + (b - sSup S) := by
    rw [Set.ncard_union_eq hdisj hfin (Set.finite_Icc _ _)]
    have hI : I.ncard = b + 1 - (sSup S + 1) := by
      change (Set.Icc (sSup S + 1) b).ncard = _
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [setDeficiency_of_nonempty_finite hU_ne hU_fin, setDeficiency_of_nonempty_finite hne hfin,
    hinf, hsup, hcard]
  have := Nat.sInf_le (sSup_mem_of_nonempty_finite hne hfin)
  have := ncard_le_sSup_sub_sInf_add_one hne hfin
  omega

/-- The deficiency of the union of two nonempty intervals `Set.Icc a b` and `Set.Icc c d`
separated by a gap (`b < c`) equals `c - b - 1`. -/
theorem setDeficiency_Icc_union_Icc {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hbc : b < c) :
    setDeficiency (Set.Icc a b ∪ Set.Icc c d) = c - b - 1 := by
  have hU_ne : (Set.Icc a b ∪ Set.Icc c d).Nonempty :=
    (Set.nonempty_Icc.mpr hab).mono Set.subset_union_left
  have hU_fin : (Set.Icc a b ∪ Set.Icc c d).Finite :=
    (Set.finite_Icc a b).union (Set.finite_Icc c d)
  have hdisj : Disjoint (Set.Icc a b) (Set.Icc c d) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    have := h1.2; have := h2.1; omega
  have hinf : sInf (Set.Icc a b ∪ Set.Icc c d) = a := le_antisymm
    (Nat.sInf_le (Or.inl (Set.left_mem_Icc.mpr hab)))
    (le_csInf hU_ne fun x hx ↦ by
      rcases hx with h1 | h2
      · exact h1.1
      · have := h2.1; omega)
  have hsup : sSup (Set.Icc a b ∪ Set.Icc c d) = d := le_antisymm
    (csSup_le hU_ne fun x hx ↦ by
      rcases hx with h1 | h2
      · have := h1.2; omega
      · exact h2.2)
    (le_csSup hU_fin.bddAbove (Or.inr (Set.right_mem_Icc.mpr hcd)))
  have hcard : (Set.Icc a b ∪ Set.Icc c d).ncard = (b + 1 - a) + (d + 1 - c) := by
    rw [Set.ncard_union_eq hdisj (Set.finite_Icc a b) (Set.finite_Icc c d),
      ← Finset.coe_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Nat.card_Icc, Nat.card_Icc]
  rw [setDeficiency_of_nonempty_finite hU_ne hU_fin, hinf, hsup, hcard]; omega

end SetDeficiency

/-! ### Graph deficiency and equivalence with interval colorability -/

section GraphDeficiency

variable {V W : Type*}

/-- The deficiency `def(v, C)` of an edge labeling `C : G.EdgeLabeling ℕ` at a vertex `v`. -/
noncomputable def EdgeLabeling.vertexDeficiency {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (v : V) : ℕ :=
  setDeficiency (C.incidentColorSet v)

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.vertexDeficiency`. -/
theorem EdgeLabeling.vertexDeficiency_def {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (v : V) :
    C.vertexDeficiency v = setDeficiency (C.incidentColorSet v) := by
  unfold EdgeLabeling.vertexDeficiency; rfl

/-- When `v` has finite neighborhood, `C.vertexDeficiency v = 0` if and only if
`Set.OrdConnected (C.incidentColorSet v)`. -/
theorem EdgeLabeling.vertexDeficiency_eq_zero_iff {G : SimpleGraph V} [Finite V]
    (C : G.EdgeLabeling ℕ) (v : V) :
    C.vertexDeficiency v = 0 ↔ Set.OrdConnected (C.incidentColorSet v) := by
  rw [EdgeLabeling.vertexDeficiency_def]
  have hfin : (C.incidentColorSet v).Finite := by
    have hsub : C.incidentColorSet v ⊆ Set.range C := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
      exact ⟨⟨s(v, w), hw⟩, rfl⟩
    have : Finite G.edgeSet := Subtype.finite
    exact (Set.finite_range C).subset hsub
  exact setDeficiency_eq_zero_iff_ordConnected hfin

/-- The deficiency `def(G, C) = ∑ v, def(v, C)` of an edge labeling `C` of a finite graph `G`. -/
noncomputable def EdgeLabeling.coloringDeficiency {G : SimpleGraph V} [Fintype V]
    (C : G.EdgeLabeling ℕ) : ℕ :=
  ∑ v : V, C.vertexDeficiency v

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.coloringDeficiency`. -/
theorem EdgeLabeling.coloringDeficiency_def {G : SimpleGraph V} [Fintype V]
    (C : G.EdgeLabeling ℕ) :
    C.coloringDeficiency = ∑ v : V, C.vertexDeficiency v := by
  unfold EdgeLabeling.coloringDeficiency; rfl

/-- Every finite simple graph admits a proper `ℕ`-valued edge coloring. -/
theorem exists_isProperEdgeColoring_nat (G : SimpleGraph V) [Finite V] :
    ∃ C : G.EdgeLabeling ℕ, G.IsProperEdgeColoring C := by
  have : Finite G.edgeSet := Subtype.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  exact ⟨fun x ↦ (e x).val, fun e₁ e₂ hadj heq ↦ hadj.ne (e.injective (Fin.ext heq))⟩

/-- The *deficiency* `def(G)` of a finite simple graph `G`, defined as the minimum of
`def(G, C)` over all proper `ℕ`-valued edge colorings `C` of `G`. -/
noncomputable def deficiency (G : SimpleGraph V) [Fintype V] : ℕ :=
  sInf {d : ℕ | ∃ C : G.EdgeLabeling ℕ, G.IsProperEdgeColoring C ∧ C.coloringDeficiency = d}

/-- Definitional expansion of `SimpleGraph.deficiency`. -/
theorem deficiency_def (G : SimpleGraph V) [Fintype V] :
    G.deficiency =
      sInf {d : ℕ | ∃ C : G.EdgeLabeling ℕ,
        G.IsProperEdgeColoring C ∧ C.coloringDeficiency = d} := by
  unfold deficiency; rfl

/-- Any proper edge coloring `C` of `G` witnesses `def(G) ≤ def(G, C)`. -/
theorem deficiency_le_coloringDeficiency {G : SimpleGraph V} [Fintype V]
    {C : G.EdgeLabeling ℕ} (hC : G.IsProperEdgeColoring C) :
    G.deficiency ≤ C.coloringDeficiency := by
  rw [deficiency_def]; exact Nat.sInf_le ⟨C, hC, rfl⟩

/-- There exists a proper edge coloring of `G` attaining `def(G)`. -/
theorem exists_isProperEdgeColoring_coloringDeficiency_eq (G : SimpleGraph V) [Fintype V] :
    ∃ C : G.EdgeLabeling ℕ, G.IsProperEdgeColoring C ∧ C.coloringDeficiency = G.deficiency := by
  obtain ⟨C₀, hC₀⟩ := exists_isProperEdgeColoring_nat G
  have hmem : G.deficiency ∈
      {d : ℕ | ∃ C : G.EdgeLabeling ℕ, G.IsProperEdgeColoring C ∧ C.coloringDeficiency = d} := by
    rw [deficiency_def]
    exact Nat.sInf_mem ⟨C₀.coloringDeficiency, C₀, hC₀, rfl⟩
  exact hmem

/-- Pulling back an edge labeling along a graph isomorphism preserves its deficiency. -/
theorem EdgeLabeling.coloringDeficiency_pullback_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    [Fintype V] [Fintype W] (C : G.EdgeLabeling ℕ) (e : G' ≃g G) :
    (C.pullback e.toHom).coloringDeficiency = C.coloringDeficiency := by
  rw [EdgeLabeling.coloringDeficiency_def, EdgeLabeling.coloringDeficiency_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  rw [EdgeLabeling.vertexDeficiency_def, EdgeLabeling.vertexDeficiency_def,
    C.incidentColorSet_pullback_iso e v]
  rfl

/-- Graph deficiency is invariant under graph isomorphism. -/
theorem deficiency_congr {G : SimpleGraph V} {G' : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G' ≃g G) :
    G'.deficiency = G.deficiency := by
  apply le_antisymm
  · obtain ⟨C, hC, hdef⟩ := exists_isProperEdgeColoring_coloringDeficiency_eq G
    calc
      G'.deficiency ≤ (C.pullback e.toHom).coloringDeficiency :=
        deficiency_le_coloringDeficiency (hC.pullback_of_injective e.toHom e.injective)
      _ = C.coloringDeficiency := C.coloringDeficiency_pullback_iso e
      _ = G.deficiency := hdef
  · obtain ⟨C', hC', hdef'⟩ := exists_isProperEdgeColoring_coloringDeficiency_eq G'
    calc
      G.deficiency ≤ (C'.pullback e.symm.toHom).coloringDeficiency :=
        deficiency_le_coloringDeficiency (hC'.pullback_of_injective e.symm.toHom e.symm.injective)
      _ = C'.coloringDeficiency := C'.coloringDeficiency_pullback_iso e.symm
      _ = G'.deficiency := hdef'

/-- Every edgeless graph `⊥` has deficiency `0`. -/
@[simp]
theorem deficiency_bot [Fintype V] : (⊥ : SimpleGraph V).deficiency = 0 := by
  let C : (⊥ : SimpleGraph V).EdgeLabeling ℕ := fun e ↦ False.elim (by simpa using e.property)
  have hC : (⊥ : SimpleGraph V).IsProperEdgeColoring C := isProperEdgeColoring_bot C
  have h0 : C.coloringDeficiency = 0 := by
    rw [EdgeLabeling.coloringDeficiency_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [EdgeLabeling.vertexDeficiency_def]
    have hemp : C.incidentColorSet v = ∅ :=
      (C.incidentColorSet_eq_empty_iff v).mpr fun w h ↦ h
    rw [hemp, setDeficiency_empty]
  exact Nat.eq_zero_of_le_zero (h0 ▸ deficiency_le_coloringDeficiency hC)

/-- Along any walk in a graph whose vertex spectra are all order-connected, every integer between
a color at the start vertex and a color at the end vertex appears in the spectrum of some vertex
reachable from the start. -/
private theorem exists_mem_incidentColorSet_along_walk {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} (hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v))
    {u v : V} (p : G.Walk u v) :
    ∀ ⦃x y k : ℕ⦄, x ∈ C.incidentColorSet u → y ∈ C.incidentColorSet v →
      min x y ≤ k → k ≤ max x y →
      ∃ w : V, G.Reachable u w ∧ k ∈ C.incidentColorSet w := by
  induction p with
  | nil =>
    intro x y k hx hy hlo hhi
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy] at hlo; rw [max_eq_right hxy] at hhi
      exact ⟨_, Reachable.refl _, (hord _).out hx hy ⟨hlo, hhi⟩⟩
    · rw [min_eq_right hyx] at hlo; rw [max_eq_left hyx] at hhi
      exact ⟨_, Reachable.refl _, (hord _).out hy hx ⟨hlo, hhi⟩⟩
  | @cons a b d hab p ih =>
    intro x y k hx hy hlo hhi
    set m := C.get a b hab
    have hma : m ∈ C.incidentColorSet a := C.mem_incidentColorSet_of_adj hab
    have hmb : m ∈ C.incidentColorSet b := by
      have hsym : C.get b a hab.symm = m := by
        change C ⟨s(b, a), hab.symm⟩ = C ⟨s(a, b), hab⟩
        congr 1; apply Subtype.ext; exact Sym2.eq_swap
      rw [← hsym]
      exact C.mem_incidentColorSet_of_adj hab.symm
    by_cases hkm : min x m ≤ k ∧ k ≤ max x m
    · rcases le_total x m with hxm | hmx
      · rw [min_eq_left hxm, max_eq_right hxm] at hkm
        exact ⟨a, Reachable.refl a, (hord a).out hx hma hkm⟩
      · rw [min_eq_right hmx, max_eq_left hmx] at hkm
        exact ⟨a, Reachable.refl a, (hord a).out hma hx hkm⟩
    · have hmy : min m y ≤ k ∧ k ≤ max m y := by omega
      obtain ⟨w, hbw, hkw⟩ := ih (k := k) hmb hy hmy.1 hmy.2
      exact ⟨w, hab.reachable.trans hbw, hkw⟩

/-- A finite simple graph `G` has `G.deficiency = 0` if and only if `G = ⊥` or `G` is interval
colorable (in the canonical sense of `PaperLib.Combinatorics.IntervalEdgeColoring.Basic`, where
`IsIntervalColorable` requires at least one color `t > 0`). -/
theorem deficiency_eq_zero_iff_bot_or_isIntervalColorable (G : SimpleGraph V) [Fintype V] :
    G.deficiency = 0 ↔ G = ⊥ ∨ G.IsIntervalColorable := by
  classical
  constructor
  · intro hdef
    by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨C, hC, hCd⟩ := exists_isProperEdgeColoring_coloringDeficiency_eq G
      rw [hdef, EdgeLabeling.coloringDeficiency_def, Finset.sum_eq_zero_iff] at hCd
      have hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v) := fun v ↦
        (C.vertexDeficiency_eq_zero_iff v).mp (hCd v (Finset.mem_univ v))
      let compColors (K : G.ConnectedComponent) : Set ℕ :=
        ⋃ (v : V) (_ : G.connectedComponentMk v = K), C.incidentColorSet v
      have hcomp_ord : ∀ K : G.ConnectedComponent, Set.OrdConnected (compColors K) := by
        intro K
        refine ⟨fun a ha b hb k hk ↦ ?_⟩
        simp only [compColors, Set.mem_iUnion] at ha hb ⊢
        obtain ⟨u, huK, hau⟩ := ha
        obtain ⟨v, hvK, hbv⟩ := hb
        obtain ⟨p⟩ := ConnectedComponent.exact (huK.trans hvK.symm)
        obtain ⟨w, huw, hkw⟩ := exists_mem_incidentColorSet_along_walk hord p (k := k) hau hbv
          (by rw [min_eq_left (le_trans hk.1 hk.2)]; exact hk.1)
          (by rw [max_eq_right (le_trans hk.1 hk.2)]; exact hk.2)
        exact ⟨w, (ConnectedComponent.sound huw).symm.trans huK, hkw⟩
      let compMin (K : G.ConnectedComponent) : ℕ := sInf (compColors K)
      have hle_compMin : ∀ {u w : V} (h : G.Adj u w),
          compMin (G.connectedComponentMk u) ≤ C.get u w h := fun h ↦
        Nat.sInf_le (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨rfl,
          C.mem_incidentColorSet_of_adj h⟩⟩)
      let C' : G.EdgeLabeling ℕ := EdgeLabeling.mk
        (fun u w h ↦ C.get u w h - compMin (G.connectedComponentMk u) + 1)
        (by
          intro u w h
          have hcomp : G.connectedComponentMk u = G.connectedComponentMk w :=
            ConnectedComponent.sound h.reachable
          have hsym : C.get u w h = C.get w u h.symm := by
            rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
            congr 1; apply Subtype.ext; exact Sym2.eq_swap
          rw [hcomp, hsym])
      have hC'_prop : G.IsProperEdgeColoring C' := by
        rw [isProperEdgeColoring_iff_forall_adj]
        intro v w₁ w₂ h₁ h₂ heq
        have hm1 := hle_compMin h₁; have hm2 := hle_compMin h₂
        have heq' : C.get v w₁ h₁ = C.get v w₂ h₂ := by
          change C.get v w₁ h₁ - compMin (G.connectedComponentMk v) + 1 =
            C.get v w₂ h₂ - compMin (G.connectedComponentMk v) + 1 at heq
          omega
        exact (isProperEdgeColoring_iff_forall_adj.mp hC) v w₁ w₂ h₁ h₂ heq'
      have hC'_inc : ∀ v : V,
          C'.incidentColorSet v =
            (fun x ↦ x - compMin (G.connectedComponentMk v) + 1) '' C.incidentColorSet v := by
        intro v; ext a
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
        constructor
        · rintro ⟨w, h, rfl⟩; exact ⟨C.get v w h, ⟨w, h, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, h, rfl⟩, rfl⟩; exact ⟨w, h, rfl⟩
      have hC'_ord : ∀ v : V, Set.OrdConnected (C'.incidentColorSet v) := by
        intro v; rw [hC'_inc v]
        refine ⟨fun a ha b hb k hk ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
        obtain ⟨wx, hwx, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hx
        obtain ⟨wy, hwy, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hy
        have hmx := hle_compMin hwx; have hmy := hle_compMin hwy
        rcases hk with ⟨hk1, hk2⟩
        dsimp only at hk1 hk2
        refine ⟨k + compMin (G.connectedComponentMk v) - 1, ?_, by dsimp only; omega⟩
        exact (hord v).out hx hy ⟨by omega, by omega⟩
      have hne_edge : G.edgeSet.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hbot
        ext u w
        simp only [bot_adj, iff_false]
        intro h
        exact Set.notMem_empty s(u, w) (hemp ▸ h)
      have hne_range : (Set.range C').Nonempty := by
        obtain ⟨e, he⟩ := hne_edge; exact ⟨C' ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩⟩
      have : Finite G.edgeSet := Subtype.finite
      have hfin_range : (Set.range C').Finite := Set.finite_range C'
      set t := sSup (Set.range C')
      have ht_pos : 0 < t := by
        obtain ⟨x, ⟨⟨e, he⟩, rfl⟩⟩ := hne_range
        have hx1 : 1 ≤ C' ⟨e, he⟩ := by
          induction e using Sym2.ind with
          | _ u w =>
            change 1 ≤ C.get u w he - compMin (G.connectedComponentMk u) + 1; omega
        exact lt_of_lt_of_le Nat.one_pos (le_trans hx1 (le_csSup hfin_range.bddAbove ⟨_, rfl⟩))
      have hrange : Set.range C' = Set.Ico 1 (1 + t) := by
        ext j
        rw [Set.mem_Ico]
        constructor
        · rintro ⟨⟨e, he⟩, rfl⟩
          have hle_t : C' ⟨e, he⟩ ≤ t := le_csSup hfin_range.bddAbove ⟨⟨e, he⟩, rfl⟩
          refine ⟨?_, by omega⟩
          induction e using Sym2.ind with
          | _ u w =>
            change 1 ≤ C.get u w he - compMin (G.connectedComponentMk u) + 1; omega
        · rintro ⟨hj1, hjt⟩
          have ht_mem : t ∈ Set.range C' := sSup_mem_of_nonempty_finite hne_range hfin_range
          obtain ⟨⟨e, he⟩, ht_eq⟩ := ht_mem
          induction e using Sym2.ind with
          | _ u w =>
            set K := G.connectedComponentMk u
            have hval : C.get u w he - compMin K + 1 = t := ht_eq
            have hmem_k : C.get u w he ∈ compColors K :=
              Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨rfl, C.mem_incidentColorSet_of_adj he⟩⟩
            have hmin_mem : compMin K ∈ compColors K := Nat.sInf_mem ⟨_, hmem_k⟩
            have hle : compMin K ≤ C.get u w he := hle_compMin he
            have htarget : compMin K + j - 1 ∈ compColors K :=
              (hcomp_ord K).out hmin_mem hmem_k ⟨by omega, by omega⟩
            simp only [compColors, Set.mem_iUnion] at htarget
            obtain ⟨u', hu'K, hu'c⟩ := htarget
            obtain ⟨w', hw', hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hu'c
            refine ⟨⟨s(u', w'), hw'⟩, ?_⟩
            change C.get u' w' hw' - compMin (G.connectedComponentMk u') + 1 = j
            rw [hu'K, hcol]; omega
      exact isIntervalColorable_iff.mpr ⟨t, ht_pos, C',
        isIntervalEdgeColoring_iff.mpr ⟨hC'_prop, ⟨1, hrange⟩, hC'_ord⟩⟩
  · rintro (rfl | hIC)
    · exact deficiency_bot
    · obtain ⟨t, _, C, hC⟩ := isIntervalColorable_iff.mp hIC
      have h0 : C.coloringDeficiency = 0 := by
        rw [EdgeLabeling.coloringDeficiency_def]
        exact Finset.sum_eq_zero fun v _ ↦
          (C.vertexDeficiency_eq_zero_iff v).mpr (hC.ordConnected_incidentColorSet v)
      exact Nat.eq_zero_of_le_zero (h0 ▸ deficiency_le_coloringDeficiency hC.isProperEdgeColoring)

/-- For any finite simple graph `G` with at least one edge (`G ≠ ⊥`), `G.deficiency = 0` if and
only if `G.IsIntervalColorable`. -/
theorem deficiency_eq_zero_iff_isIntervalColorable_of_ne_bot {G : SimpleGraph V} [Fintype V]
    (hG : G ≠ ⊥) : G.deficiency = 0 ↔ G.IsIntervalColorable := by
  rw [deficiency_eq_zero_iff_bot_or_isIntervalColorable, or_iff_right hG]

end GraphDeficiency

/-! ### Divisibility obstruction and odd-order deficiency lower bound -/

section Bounds

variable {V : Type*}

/-- `Finset.Ico a (a + q * d)` contains exactly `q` elements with `x % d = r` for every `r < d`
(`d > 0`). -/
private theorem card_filter_mod_Ico_mul (a q : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    ((Finset.Ico a (a + q * d)).filter fun x ↦ x % d = r).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico a (a + (q + 1) * d) =
        Finset.Ico a (a + q * d) ∪ Finset.Ico (a + q * d) (a + q * d + d) := by
      have hadd : a + (q + 1) * d = a + q * d + d := by ring
      rw [hadd]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (q * d))
        (Nat.le_add_right _ d)).symm
    have hdisj : Disjoint (Finset.Ico a (a + q * d))
        (Finset.Ico (a + q * d) (a + q * d + d)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + q * d) (a + q * d + d)
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
    suffices h1 : ((Finset.Ico (a + q * d) (a + q * d + d)).filter fun x ↦ x % d = r).card = 1 by
      omega
    set m := a + q * d
    let x₀ : ℕ := if m % d ≤ r then m + (r - m % d) else m + d + r - m % d
    have hx₀_mem : x₀ ∈ (Finset.Ico m (m + d)).filter fun x ↦ x % d = r := by
      have hmd : m % d < d := Nat.mod_lt m hd
      have hdiv := Nat.div_add_mod m d
      rw [Finset.mem_filter, Finset.mem_Ico]
      dsimp only [x₀]
      split_ifs with hle
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have h1 : m + (r - m % d) = d * (m / d) + r := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have h1 : m + d + r - m % d = d * (m / d + 1) + r := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [Finset.card_eq_one]
    refine ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀_mem, fun y hy ↦ ?_⟩⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hy hx₀_mem
    have h1 := Nat.div_add_mod y d
    have h2 := Nat.div_add_mod x₀ d
    have hq : y / d = x₀ / d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hq] at h1
    omega

/-- Divisibility obstruction for interval colorability (Casselgren–Khachatrian–Petrosyan):
if `d` divides `G.degree v` for every vertex `v`, and `d` does not divide `|E(G)|`, then `G`
is not interval colorable. -/
theorem not_isIntervalColorable_of_dvd_degree_not_dvd_edgeCard
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (d : ℕ)
    (hd : ∀ v : V, d ∣ G.degree v) (hE : ¬ d ∣ G.edgeFinset.card) :
    ¬ G.IsIntervalColorable := by
  classical
  intro hIC
  obtain ⟨t, _, C, hC⟩ := isIntervalColorable_iff.mp hIC
  have hprop := hC.isProperEdgeColoring
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ zero_dvd_iff.mp (hd v)
    have hsum := G.sum_degrees_eq_twice_card_edges
    have h0 : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ ↦ hdeg0 v
    have hE0 : G.edgeFinset.card = 0 := by omega
    exact hE (by simp [hE0])
  · let H (r : Fin d) : SimpleGraph V :=
      { Adj := fun u w ↦ ∃ h : G.Adj u w, C.get u w h % d = r.val
        symm := ⟨fun u w ⟨h, hcol⟩ ↦ ⟨h.symm, by
          have hsym : C.get w u h.symm = C.get u w h := by
            rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
            congr 1; apply Subtype.ext; exact Sym2.eq_swap
          rw [hsym]; exact hcol⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
    have hH_deg : ∀ (r : Fin d) (v : V), (H r).degree v = G.degree v / d := by
      intro r v
      by_cases hiso : G.IsIsolated v
      · have hdeg0 : G.degree v = 0 := by
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hiso w ((G.mem_neighborFinset v w).mp hw)
        have hHdeg0 : (H r).degree v = 0 := by
          rw [← (H r).card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hiso w (((H r).mem_neighborFinset v w).mp hw).1
        rw [hdeg0, hHdeg0]; simp
      · obtain ⟨q, hq⟩ := hd v
        have hinc : C.incidentColorSet v = Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v) :=
          hC.incidentColorSet_eq_Icc hiso
        have hspan : C.maxIncidentColor v + 1 = C.minIncidentColor v + q * d := by
          have h := hC.maxIncidentColor_add_one_eq hiso
          rw [hq, mul_comm] at h
          exact h
        have hcard_eq : ((H r).neighborFinset v).card =
            ((Finset.Ico (C.minIncidentColor v) (C.minIncidentColor v + q * d)).filter
              fun x ↦ x % d = r.val).card := by
          refine Finset.card_bij (fun w hw ↦
            C.get v w (((H r).mem_neighborFinset v w).mp hw).1) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hadj, hmod⟩ := ((H r).mem_neighborFinset v w).mp hw
            have hmem : C.get v w hadj ∈ Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v) :=
              hinc ▸ C.mem_incidentColorSet_of_adj hadj
            have hmem2 : C.get v w hadj ≤ C.maxIncidentColor v := hmem.2
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hmem.1, by omega⟩, hmod⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            obtain ⟨h₁, _⟩ := ((H r).mem_neighborFinset v w₁).mp hw₁
            obtain ⟨h₂, _⟩ := ((H r).mem_neighborFinset v w₂).mp hw₂
            exact (isProperEdgeColoring_iff_forall_adj.mp hprop) v w₁ w₂ h₁ h₂ heq
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_Ico] at hx
            have hmem : x ∈ C.incidentColorSet v := by
              rw [hinc]; exact ⟨hx.1.1, by omega⟩
            obtain ⟨w, hadj, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
            exact ⟨w, ((H r).mem_neighborFinset v w).mpr ⟨hadj, hcol.symm ▸ hx.2⟩, hcol⟩
        rw [← (H r).card_neighborFinset_eq_degree, hcard_eq,
          card_filter_mod_Ico_mul _ q hdpos r.isLt, hq, Nat.mul_div_right q hdpos]
    have hH_edges_eq : ∀ r : Fin d, (H r).edgeFinset.card = (H ⟨0, hdpos⟩).edgeFinset.card := by
      intro r
      have h1 := (H r).sum_degrees_eq_twice_card_edges
      have h2 := (H ⟨0, hdpos⟩).sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, (H r).degree v = ∑ v : V, (H ⟨0, hdpos⟩).degree v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hH_deg r v, hH_deg ⟨0, hdpos⟩ v]
      omega
    have hpart : G.edgeFinset.card = ∑ r : Fin d, (H r).edgeFinset.card := by
      have hunion : G.edgeFinset = Finset.univ.biUnion (fun r : Fin d ↦ (H r).edgeFinset) := by
        ext e
        simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        induction e using Sym2.ind with
        | _ u w =>
          simp only [mem_edgeSet]
          exact ⟨fun h ↦ ⟨⟨C.get u w h % d, Nat.mod_lt _ hdpos⟩, h, rfl⟩,
            fun ⟨_, h, _⟩ ↦ h⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)))
          (fun r : Fin d ↦ (H r).edgeFinset) := by
        intro r₁ _ r₂ _ hne
        change Disjoint (H r₁).edgeFinset (H r₂).edgeFinset
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rw [mem_edgeFinset] at he₁ he₂
        induction e using Sym2.ind with
        | _ u w =>
          obtain ⟨_, hm₁⟩ := he₁; obtain ⟨_, hm₂⟩ := he₂
          exact hne (Fin.ext (hm₁.symm.trans hm₂))
      rw [hunion, Finset.card_biUnion hdisj]
    rw [hpart] at hE
    have hsum : ∑ r : Fin d, (H r).edgeFinset.card = d * (H ⟨0, hdpos⟩).edgeFinset.card := by
      calc
        ∑ r : Fin d, (H r).edgeFinset.card
          = ∑ _r : Fin d, (H ⟨0, hdpos⟩).edgeFinset.card :=
              Finset.sum_congr rfl fun r _ ↦ hH_edges_eq r
        _ = d * (H ⟨0, hdpos⟩).edgeFinset.card := by simp
    rw [hsum] at hE
    exact hE (dvd_mul_right d _)

/-- Helper arithmetic inequality: if `n` is odd and `∑ v : V, x v` is even, then
`∑ v : V, x v ≤ (n - 1) + 2 * ∑ v : V, (x v - 1)`. -/
private theorem sum_le_card_sub_one_add_twice_excess {V : Type*} [Fintype V]
    (hodd : Odd (Fintype.card V)) (x : V → ℕ) (heven : Even (∑ v : V, x v)) :
    ∑ v : V, x v ≤ (Fintype.card V - 1) + 2 * ∑ v : V, (x v - 1) := by
  classical
  by_cases hz : ∃ v : V, x v = 0
  · obtain ⟨v₀, hv₀⟩ := hz
    have hsum : ∑ v : V, x v ≤ ∑ v ∈ Finset.univ.erase v₀, (1 + (x v - 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hv₀, zero_add]
      exact Finset.sum_le_sum fun v _ ↦ by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, smul_eq_mul, mul_one] at hsum
    have hsub : ∑ v ∈ Finset.univ.erase v₀, (x v - 1) ≤ ∑ v : V, (x v - 1) :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset v₀ Finset.univ)
    omega
  · push Not at hz
    have hdecomp : ∑ v : V, x v = Fintype.card V + ∑ v : V, (x v - 1) := by
      calc
        ∑ v : V, x v = ∑ v : V, (1 + (x v - 1)) :=
          Finset.sum_congr rfl fun v _ ↦ by have := Nat.pos_of_ne_zero (hz v); omega
        _ = Fintype.card V + ∑ v : V, (x v - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hex_pos : 1 ≤ ∑ v : V, (x v - 1) := by
      by_contra h0
      have hzero : ∑ v : V, (x v - 1) = 0 := by omega
      rw [hzero, add_zero] at hdecomp
      exact (Nat.not_even_iff_odd.mpr hodd) (hdecomp ▸ heven)
    obtain ⟨k, hk⟩ := hodd
    omega

/-- For any finite set `S : Finset ℕ` and positive modulus `Δ ≥ S.card`, the number of
residue-mod-`Δ` collisions `S.card - (S.image (· % Δ)).card` is at most
`setDeficiency (S : Set ℕ)`. -/
private theorem card_sub_card_image_mod_le_setDeficiency (S : Finset ℕ) {Δ : ℕ}
    (hΔ : 0 < Δ) (hcard : S.card ≤ Δ) :
    S.card - (S.image (· % Δ)).card ≤ setDeficiency (S : Set ℕ) := by
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hne)
    have hneS : (S : Set ℕ).Nonempty := hne
    have hfinS : (S : Set ℕ).Finite := S.finite_toSet
    have hinf : sInf (S : Set ℕ) = a := le_antisymm
      (Nat.sInf_le (Finset.min'_mem S hne))
      (le_csInf hneS fun x hx ↦ Finset.min'_le S x hx)
    have hsup : sSup (S : Set ℕ) = b := le_antisymm
      (csSup_le hneS fun x hx ↦ Finset.le_max' S x hx)
      (le_csSup hfinS.bddAbove (Finset.max'_mem S hne))
    rw [setDeficiency_of_nonempty_finite hneS hfinS, hinf, hsup, Set.ncard_coe_finset]
    by_cases hlen : b - a + 1 ≤ Δ
    · have hinj : Set.InjOn (· % Δ) (S : Set ℕ) := by
        intro x hx y hy hmod
        dsimp only at hmod
        have hx1 : a ≤ x := Finset.min'_le S x hx
        have hx2 : x ≤ b := Finset.le_max' S x hx
        have hy1 : a ≤ y := Finset.min'_le S y hy
        have hy2 : y ≤ b := Finset.le_max' S y hy
        have hdx := Nat.div_add_mod x Δ
        have hdy := Nat.div_add_mod y Δ
        have hq : x / Δ = y / Δ := by
          by_contra hqne
          rcases lt_or_gt_of_ne hqne with hlt | hgt
          · have h1 : Δ * (x / Δ) + Δ ≤ Δ * (y / Δ) := by
              calc Δ * (x / Δ) + Δ = Δ * (x / Δ + 1) := by ring
                _ ≤ Δ * (y / Δ) := Nat.mul_le_mul_left Δ hlt
            omega
          · have h1 : Δ * (y / Δ) + Δ ≤ Δ * (x / Δ) := by
              calc Δ * (y / Δ) + Δ = Δ * (y / Δ + 1) := by ring
                _ ≤ Δ * (x / Δ) := Nat.mul_le_mul_left Δ hgt
            omega
        rw [hq] at hdx
        omega
      rw [Finset.card_image_of_injOn hinj]; omega
    · set I := Finset.Icc a b
      have hsub : S ⊆ I := fun x hx ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
      have hI_card : I.card = b - a + 1 := by rw [Nat.card_Icc]; omega
      have hmiss : (Finset.range Δ \ S.image (· % Δ)).card ≤ (I \ S).card := by
        have hinj_rep : ∀ r ∈ Finset.range Δ \ S.image (· % Δ),
            ∃ x ∈ I \ S, x % Δ = r := by
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_range] at hr
          have h1 := card_filter_mod_Ico_mul a 1 hΔ hr.1
          have hpos : 0 < ((Finset.Ico a (a + 1 * Δ)).filter fun x ↦ x % Δ = r).card := by
            rw [h1]; exact Nat.one_pos
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_filter, Finset.mem_Ico] at hx
          refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx.1.1, by omega⟩, ?_⟩, hx.2⟩
          intro hxS
          exact hr.2 (Finset.mem_image.mpr ⟨x, hxS, hx.2⟩)
        choose f hf_mem hf_mod using hinj_rep
        refine Finset.card_le_card_of_injOn
          (fun r ↦ if h : r ∈ Finset.range Δ \ S.image (· % Δ) then f r h else 0) ?_ ?_
        · intro r hr
          simp only [Finset.mem_coe] at hr ⊢
          rw [dite_eq_left_of_eq_true (eq_true hr)]
          exact hf_mem r hr
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe] at hr₁ hr₂
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true hr₁),
            dite_eq_left_of_eq_true (eq_true hr₂)] at heq
          have h1 := hf_mod r₁ hr₁; have h2 := hf_mod r₂ hr₂
          rw [heq] at h1; exact h1.symm.trans h2
      have himg_sub : S.image (· % Δ) ⊆ Finset.range Δ := fun r hr ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (Nat.mod_lt x hΔ)
      have hsdiff1 : (Finset.range Δ \ S.image (· % Δ)).card = Δ - (S.image (· % Δ)).card := by
        rw [Finset.card_sdiff_of_subset himg_sub, Finset.card_range]
      have hsdiff2 : (I \ S).card = b - a + 1 - S.card := by
        rw [Finset.card_sdiff_of_subset hsub, hI_card]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Odd-order deficiency lower bound (Borowiecka-Olszewska–Drgas-Burchardt–Hałuszczak):
for every finite simple graph `G` with an odd number of vertices,
`2 * |E(G)| ≤ (|V(G)| - 1) * Δ(G) + 2 * def(G)`. -/
theorem odd_card_deficiency_lower_bound (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V)) :
    2 * G.edgeFinset.card ≤ (Fintype.card V - 1) * G.maxDegree + 2 * G.deficiency := by
  classical
  set Δ := G.maxDegree
  rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
  · have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦
      Nat.eq_zero_of_le_zero (hΔ0 ▸ G.degree_le_maxDegree v)
    have hsum := G.sum_degrees_eq_twice_card_edges
    have h0 : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ ↦ hdeg0 v
    omega
  · obtain ⟨C, hC, hdef⟩ := exists_isProperEdgeColoring_coloringDeficiency_eq G
    let H (r : Fin Δ) : SimpleGraph V :=
      { Adj := fun u w ↦ ∃ h : G.Adj u w, C.get u w h % Δ = r.val
        symm := ⟨fun u w ⟨h, hcol⟩ ↦ ⟨h.symm, by
          have hsym : C.get w u h.symm = C.get u w h := by
            rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
            congr 1; apply Subtype.ext; exact Sym2.eq_swap
          rw [hsym]; exact hcol⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
    have hres : ∀ r : Fin Δ,
        ∑ v : V, (H r).degree v ≤
          (Fintype.card V - 1) + 2 * ∑ v : V, ((H r).degree v - 1) := fun r ↦
      sum_le_card_sub_one_add_twice_excess hodd _
        ((H r).sum_degrees_eq_twice_card_edges ▸ even_two_mul _)
    have hsum_res :
        ∑ r : Fin Δ, ∑ v : V, (H r).degree v ≤
          (Fintype.card V - 1) * Δ + 2 * ∑ v : V, ∑ r : Fin Δ, ((H r).degree v - 1) := by
      calc
        ∑ r : Fin Δ, ∑ v : V, (H r).degree v
          ≤ ∑ r : Fin Δ, ((Fintype.card V - 1) + 2 * ∑ v : V, ((H r).degree v - 1)) :=
              Finset.sum_le_sum fun r _ ↦ hres r
        _ = (Fintype.card V - 1) * Δ + 2 * ∑ r : Fin Δ, ∑ v : V, ((H r).degree v - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_comm Δ, ← Finset.mul_sum]
        _ = (Fintype.card V - 1) * Δ + 2 * ∑ v : V, ∑ r : Fin Δ, ((H r).degree v - 1) := by
              rw [Finset.sum_comm]
    -- Finite spectrum at each vertex `v` as a `Finset ℕ`.
    let specFin (v : V) : Finset ℕ :=
      (G.neighborFinset v).attach.image fun w ↦
        C.get v w.val ((G.mem_neighborFinset v w.val).mp w.property)
    have hspec_coe : ∀ v : V, (specFin v : Set ℕ) = C.incidentColorSet v := by
      intro v; ext a
      simp only [specFin, Finset.mem_coe, Finset.mem_image, EdgeLabeling.mem_incidentColorSet_iff]
      constructor
      · rintro ⟨⟨w, hw⟩, _, rfl⟩; exact ⟨w, (G.mem_neighborFinset v w).mp hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, (G.mem_neighborFinset v w).mpr hw⟩, Finset.mem_attach _ _, rfl⟩
    have hspec_card : ∀ v : V, (specFin v).card = G.degree v := by
      intro v
      rw [← Set.ncard_coe_finset, hspec_coe v]
      exact hC.ncard_incidentColorSet_eq_degree v
    have hdeg_fiber : ∀ (r : Fin Δ) (v : V),
        (H r).degree v = ((specFin v).filter fun x ↦ x % Δ = r.val).card := by
      intro r v
      rw [← (H r).card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw ↦
        C.get v w (((H r).mem_neighborFinset v w).mp hw).1) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hadj, hmod⟩ := ((H r).mem_neighborFinset v w).mp hw
        refine Finset.mem_filter.mpr ⟨?_, hmod⟩
        rw [← Finset.mem_coe, hspec_coe v]
        exact C.mem_incidentColorSet_of_adj hadj
      · intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨h₁, _⟩ := ((H r).mem_neighborFinset v w₁).mp hw₁
        obtain ⟨h₂, _⟩ := ((H r).mem_neighborFinset v w₂).mp hw₂
        exact (isProperEdgeColoring_iff_forall_adj.mp hC) v w₁ w₂ h₁ h₂ heq
      · intro x hx
        rw [Finset.mem_filter, ← Finset.mem_coe, hspec_coe v] at hx
        obtain ⟨w, hadj, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hx.1
        exact ⟨w, ((H r).mem_neighborFinset v w).mpr ⟨hadj, hx.2⟩, rfl⟩
    have hsum_deg_v : ∀ v : V, ∑ r : Fin Δ, (H r).degree v = G.degree v := by
      intro v
      rw [← hspec_card v, Finset.card_eq_sum_card_fiberwise
        (s := specFin v) (t := Finset.univ)
        (f := fun x : ℕ ↦ (⟨x % Δ, Nat.mod_lt x hΔpos⟩ : Fin Δ))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hdeg_fiber r v]
      refine congrArg Finset.card ?_
      ext x; simp [Fin.ext_iff]
    have hexcess_v : ∀ v : V, ∑ r : Fin Δ, ((H r).degree v - 1) ≤ C.vertexDeficiency v := by
      intro v
      set S := specFin v
      have hS_card : S.card ≤ Δ := by rw [hspec_card v]; exact G.degree_le_maxDegree v
      have hnonempty_count :
          (Finset.univ.filter fun r : Fin Δ ↦ 0 < (H r).degree v).card =
            (S.image (· % Δ)).card := by
        refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter, hdeg_fiber r v] at hr
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hr.2
          rw [Finset.mem_filter] at hx
          exact Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩
        · intro _ _ _ _ heq; exact Fin.ext heq
        · intro y hy
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
          refine ⟨⟨x % Δ, Nat.mod_lt x hΔpos⟩, ?_, rfl⟩
          rw [Finset.mem_filter, hdeg_fiber]
          exact ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, rfl⟩⟩⟩
      have hsum_excess :
          ∑ r : Fin Δ, ((H r).degree v - 1) + (S.image (· % Δ)).card = S.card := by
        have hS_eq : S.card = ∑ r : Fin Δ, (H r).degree v := by
          rw [hsum_deg_v v, hspec_card v]
        rw [← hnonempty_count, hS_eq]
        have hpart_r : ∑ r : Fin Δ, (H r).degree v =
            ∑ r ∈ Finset.univ.filter (fun r : Fin Δ ↦ 0 < (H r).degree v),
              ((H r).degree v - 1 + 1) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun r : Fin Δ ↦ 0 < (H r).degree v)]
          have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin Δ ↦ ¬ 0 < (H r).degree v),
              (H r).degree v = 0 := Finset.sum_eq_zero fun r hr ↦ by
            have := (Finset.mem_filter.mp hr).2; omega
          rw [hzero, add_zero]
          exact Finset.sum_congr rfl fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; omega
        have hpart_ex : ∑ r : Fin Δ, ((H r).degree v - 1) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin Δ ↦ 0 < (H r).degree v),
              ((H r).degree v - 1) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun r : Fin Δ ↦ 0 < (H r).degree v)]
          have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin Δ ↦ ¬ 0 < (H r).degree v),
              ((H r).degree v - 1) = 0 := Finset.sum_eq_zero fun r hr ↦ by
            have := (Finset.mem_filter.mp hr).2; omega
          rw [hzero, add_zero]
        rw [hpart_r, hpart_ex, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub_le := card_sub_card_image_mod_le_setDeficiency S hΔpos hS_card
      rw [EdgeLabeling.vertexDeficiency_def, ← hspec_coe v]
      change ∑ r : Fin Δ, ((H r).degree v - 1) ≤ setDeficiency (S : Set ℕ)
      omega
    have hlhs : ∑ r : Fin Δ, ∑ v : V, (H r).degree v = 2 * G.edgeFinset.card := by
      rw [Finset.sum_comm]
      calc
        ∑ v : V, ∑ r : Fin Δ, (H r).degree v = ∑ v : V, G.degree v :=
          Finset.sum_congr rfl fun v _ ↦ hsum_deg_v v
        _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hsum_ex_le : ∑ v : V, ∑ r : Fin Δ, ((H r).degree v - 1) ≤ G.deficiency := by
      rw [← hdef, EdgeLabeling.coloringDeficiency_def]
      exact Finset.sum_le_sum fun v _ ↦ hexcess_v v
    omega

end Bounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- `K₂` has deficiency `0`. -/
theorem deficiency_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).deficiency = 0 := by
  rw [deficiency_eq_zero_iff_bot_or_isIntervalColorable]
  exact Or.inr isIntervalColorable_top_fin_two

/-- `K₃` has deficiency `1`, witnessing sharpness of `odd_card_deficiency_lower_bound`. -/
theorem deficiency_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).deficiency = 1 := by
  apply le_antisymm
  · let C : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling ℕ :=
      EdgeLabeling.mk (fun i j _ ↦ i.val + j.val) (fun i j _ ↦ Nat.add_comm j.val i.val)
    have hC : (⊤ : SimpleGraph (Fin 3)).IsProperEdgeColoring C := by
      rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ heq
      change v.val + w₁.val = v.val + w₂.val at heq
      exact Fin.ext (by omega)
    have hdef : C.coloringDeficiency = 1 := by
      rw [EdgeLabeling.coloringDeficiency_def, Fin.sum_univ_three]
      have h0 : C.incidentColorSet 0 = Set.Icc 1 2 := by
        ext a; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨w, h, rfl⟩; rw [top_adj] at h; change 1 ≤ 0 + w.val ∧ 0 + w.val ≤ 2; omega
        · rintro ⟨h1, h2⟩
          refine ⟨⟨a, by omega⟩, ?_, by change 0 + a = a; omega⟩
          rw [top_adj]; intro h; simp [Fin.ext_iff] at h; omega
      have h1 : C.incidentColorSet 1 = Set.Icc 1 1 ∪ Set.Icc 3 3 := by
        ext a; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
        constructor
        · rintro ⟨w, h, rfl⟩
          rw [top_adj] at h
          change (1 ≤ 1 + w.val ∧ 1 + w.val ≤ 1) ∨ (3 ≤ 1 + w.val ∧ 1 + w.val ≤ 3)
          omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨0, by decide, by change 1 + 0 = a; omega⟩
          · exact ⟨2, by decide, by change 1 + 2 = a; omega⟩
      have h2 : C.incidentColorSet 2 = Set.Icc 2 3 := by
        ext a; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨w, h, rfl⟩; rw [top_adj] at h; change 2 ≤ 2 + w.val ∧ 2 + w.val ≤ 3; omega
        · rintro ⟨h1, h2⟩
          refine ⟨⟨a - 2, by omega⟩, ?_, by change 2 + (a - 2) = a; omega⟩
          rw [top_adj]; intro h; simp [Fin.ext_iff] at h; omega
      have hd0 : C.vertexDeficiency 0 = 0 := by
        rw [EdgeLabeling.vertexDeficiency_def, h0, setDeficiency_Icc]
      have hd1 : C.vertexDeficiency 1 = 1 := by
        rw [EdgeLabeling.vertexDeficiency_def, h1,
          setDeficiency_Icc_union_Icc (by omega) (by omega) (by omega)]
      have hd2 : C.vertexDeficiency 2 = 0 := by
        rw [EdgeLabeling.vertexDeficiency_def, h2, setDeficiency_Icc]
      omega
    exact hdef ▸ deficiency_le_coloringDeficiency hC
  · have hlb := odd_card_deficiency_lower_bound (⊤ : SimpleGraph (Fin 3)) (by decide)
    have hE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    have hΔ : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by decide
    rw [hE, hΔ, Fintype.card_fin] at hlb
    omega

/-- `K₂,₂` (`completeEquipartiteGraph 2 2`) has deficiency `0`. -/
theorem deficiency_completeEquipartiteGraph_two_two :
    (completeEquipartiteGraph 2 2).deficiency = 0 := by
  let C : (completeEquipartiteGraph 2 2).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun u v _ ↦ (u.2.val + v.2.val) % 2 + 1)
      (fun u v _ ↦ by rw [Nat.add_comm v.2.val u.2.val])
  have hC : (completeEquipartiteGraph 2 2).IsProperEdgeColoring C := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    rw [completeEquipartiteGraph_adj] at h₁ h₂
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    have hw11 := w₁.1.isLt; have hw12 := w₁.2.isLt
    have hw21 := w₂.1.isLt; have hw22 := w₂.2.isLt
    have hne1 : v.1.val ≠ w₁.1.val := fun h ↦ h₁ (Fin.ext h)
    have hne2 : v.1.val ≠ w₂.1.val := fun h ↦ h₂ (Fin.ext h)
    change (v.2.val + w₁.2.val) % 2 + 1 = (v.2.val + w₂.2.val) % 2 + 1 at heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hdef : C.coloringDeficiency = 0 := by
    rw [EdgeLabeling.coloringDeficiency_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [EdgeLabeling.vertexDeficiency_def]
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    have hspec : C.incidentColorSet v = Set.Icc 1 2 := by
      ext a
      rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨w, _, rfl⟩
        change 1 ≤ (v.2.val + w.2.val) % 2 + 1 ∧ (v.2.val + w.2.val) % 2 + 1 ≤ 2; omega
      · rintro ⟨h1, h2⟩
        refine ⟨(⟨1 - v.1.val, by omega⟩, ⟨(a - 1 + v.2.val) % 2, Nat.mod_lt _ (by decide)⟩),
          ?_, ?_⟩
        · rw [completeEquipartiteGraph_adj]; intro h; simp [Fin.ext_iff] at h; omega
        · change (v.2.val + (a - 1 + v.2.val) % 2) % 2 + 1 = a; omega
    rw [hspec, setDeficiency_Icc]
  exact Nat.eq_zero_of_le_zero (hdef ▸ deficiency_le_coloringDeficiency hC)

end Witnesses

end SimpleGraph
