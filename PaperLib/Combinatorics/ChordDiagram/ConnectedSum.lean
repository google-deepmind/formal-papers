/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.Basic
public import PaperLib.Combinatorics.RibbonGraph.GenusPolynomial
public import PaperLib.KnotTheory.GaussCode.LinearOrbit

/-!
# Cyclic Equivalence, One-Vertex Ribbon Graphs, and Connected Sum of Chord Diagrams

This module develops cyclic equivalence classes of unoriented chord diagrams
(`Combinatorics.ChordDiagram`), their one-vertex orientable ribbon graphs
(`TauCeti.PerfectMatching.toRibbonGraph`), the descent of the partial-dual genus polynomial
(`Combinatorics.ChordDiagram.partialDualGenusPoly`), and the linear connected sum
(`TauCeti.PerfectMatching.connectedSum`) together with its ribbon-join isomorphism and
multiplicativity of `partialDualGenusPoly`.

## Main declarations

* `TauCeti.PerfectMatching.CyclicEquiv`, `TauCeti.PerfectMatching.cyclicSetoid`:
  cyclic rotation equivalence on `PerfectMatching (Fin (2 * k))`.
* `TauCeti.PerfectMatching.toRibbonGraph`, `TauCeti.PerfectMatching.toRibbonGraph_vertexCount`,
  `TauCeti.PerfectMatching.toRibbonGraph_edgeCount`,
  `TauCeti.PerfectMatching.toRibbonGraph_isConnected`,
  `TauCeti.PerfectMatching.toRibbonGraphIsoOfCyclicEquiv`,
  `TauCeti.PerfectMatching.partialDualGenusPoly_toRibbonGraph_eq_of_cyclicEquiv`:
  one-vertex ribbon graph of a perfect matching and its cyclic invariance.
* `TauCeti.PerfectMatching.connectedSum`, `TauCeti.PerfectMatching.connectedSum_val_lt`,
  `TauCeti.PerfectMatching.connectedSum_val_ge`,
  `TauCeti.PerfectMatching.toRibbonGraphConnectedSumIso`,
  `TauCeti.PerfectMatching.partialDualGenusPoly_connectedSum`:
  linear connected sum of matchings, vertex-gluing ribbon-join isomorphism, and multiplicativity
  of `partialDualGenusPoly`.
* `Combinatorics.ChordDiagram`, `Combinatorics.ChordDiagram.mk`,
  `Combinatorics.ChordDiagram.mk_cyclicShift`, `Combinatorics.ChordDiagram.partialDualGenusPoly`,
  `Combinatorics.ChordDiagram.partialDualGenusPoly_zero`,
  `Combinatorics.ChordDiagram.eval_one_partialDualGenusPoly`:
  unoriented chord diagrams of order `k` and the induced partial-dual genus polynomial.

## References

* Sergei Chmutov, *Partial-dual genus polynomial as a weight system*, arXiv:2307.15211 (2023)
  (source licensed under CC0 1.0).
-/

public section

open PaperLib
open Equiv Equiv.Perm Finset Polynomial TauCeti

/-! ### 1. Cyclic equivalence and one-vertex ribbon graphs of matchings -/

namespace TauCeti.PerfectMatching

/-- Two perfect matchings on `Fin (2 * k)` are **cyclically equivalent** when one lies in the
cyclic-shift orbit of the other. -/
@[expose] def CyclicEquiv (k : ℕ) (p q : PerfectMatching (Fin (2 * k))) : Prop :=
  q ∈ p.cyclicShiftOrbit

/-- Defining characterization of `PerfectMatching.CyclicEquiv`. -/
theorem cyclicEquiv_def (k : ℕ) (p q : PerfectMatching (Fin (2 * k))) :
    CyclicEquiv k p q ↔ q ∈ p.cyclicShiftOrbit := Iff.rfl

/-- Cyclic equivalence holds iff `q` is an iterated cyclic shift of `p`. -/
theorem cyclicEquiv_iff (k : ℕ) (p q : PerfectMatching (Fin (2 * k))) :
    CyclicEquiv k p q ↔ ∃ i : ℕ, (cyclicShift^[i]) p = q :=
  mem_cyclicShiftOrbit_iff p q

/-- Computable decidability of `PerfectMatching.CyclicEquiv`. -/
instance instDecidableRelCyclicEquiv (k : ℕ) : DecidableRel (CyclicEquiv k) :=
  fun p q ↦ inferInstanceAs (Decidable (q ∈ p.cyclicShiftOrbit))

/-- Cyclic equivalence is an equivalence relation on `PerfectMatching (Fin (2 * k))`. -/
theorem equivalence_cyclicEquiv (k : ℕ) : _root_.Equivalence (CyclicEquiv k) where
  refl p := p.self_mem_cyclicShiftOrbit
  symm h := mem_cyclicShiftOrbit_comm.mp h
  trans := by
    intro p q r h₁ h₂
    change q ∈ p.cyclicShiftOrbit at h₁
    change r ∈ q.cyclicShiftOrbit at h₂
    change r ∈ p.cyclicShiftOrbit
    rw [← cyclicShiftOrbit_eq_of_mem h₁]
    exact h₂

/-- The setoid of cyclic equivalence on `PerfectMatching (Fin (2 * k))`. -/
@[expose] def cyclicSetoid (k : ℕ) : Setoid (PerfectMatching (Fin (2 * k))) where
  r := CyclicEquiv k
  iseqv := equivalence_cyclicEquiv k

instance instDecidableRelCyclicSetoid (k : ℕ) :
    DecidableRel (fun p q : PerfectMatching (Fin (2 * k)) ↦ (cyclicSetoid k).r p q) :=
  instDecidableRelCyclicEquiv k

/-- The one-vertex orientable ribbon graph `G_p` associated to a perfect matching
`p : PerfectMatching (Fin (2 * k))`, with dart set `Fin (2 * k)`, vertex rotation
`finRotate (2 * k)`, and edge reversal `p.val`. -/
@[expose] def toRibbonGraph {k : ℕ} (p : PerfectMatching (Fin (2 * k))) : RibbonGraph.{0} where
  D := Fin (2 * k)
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := finRotate (2 * k)
  edgeRev := p.val
  isPerfectMatching_edgeRev := p.prop

/-- The dart set of `p.toRibbonGraph` is `Fin (2 * k)`. -/
@[simp]
theorem toRibbonGraph_D {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.D = Fin (2 * k) := (rfl)

/-- The vertex rotation of `p.toRibbonGraph` is `finRotate (2 * k)`. -/
@[simp]
theorem toRibbonGraph_rot {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.rot = finRotate (2 * k) := (rfl)

/-- The edge reversal of `p.toRibbonGraph` is `p.val`. -/
@[simp]
theorem toRibbonGraph_edgeRev {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.edgeRev = p.val := (rfl)

/-- For `k > 0`, `p.toRibbonGraph` has a single vertex (`vertexCount = 1`). -/
@[simp]
theorem toRibbonGraph_vertexCount {k : ℕ} (hk : 0 < k) (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.vertexCount = 1 := by
  rw [p.toRibbonGraph.vertexCount_eq_orbitCount]
  change orbitCount (finRotate (2 * k)) = 1
  rw [orbitCount_finRotate]
  simp [show 2 * k ≠ 0 by omega]

/-- For `k = 0`, `p.toRibbonGraph` has `0` vertices. -/
@[simp]
theorem toRibbonGraph_vertexCount_zero (p : PerfectMatching (Fin (2 * 0))) :
    p.toRibbonGraph.vertexCount = 0 := by
  rw [p.toRibbonGraph.vertexCount_eq_orbitCount]
  change orbitCount (finRotate (2 * 0)) = 0
  rw [orbitCount_finRotate]
  simp

/-- `p.toRibbonGraph` has `k` edges. -/
@[simp]
theorem toRibbonGraph_edgeCount {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.edgeCount = k := by
  have h := p.toRibbonGraph.two_mul_edgeCount
  change 2 * p.toRibbonGraph.edgeCount = Fintype.card (Fin (2 * k)) at h
  rw [Fintype.card_fin] at h
  omega

/-- For `k > 0`, `p.toRibbonGraph` is connected. -/
theorem toRibbonGraph_isConnected {k : ℕ} (hk : 0 < k) (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.IsConnected := by
  rw [p.toRibbonGraph.isConnected_iff, p.toRibbonGraph.monodromyGroup_def]
  refine ⟨⟨⟨0, by omega⟩⟩, ?_⟩
  change _root_.MulAction.IsPretransitive
    (Subgroup.closure ({finRotate (2 * k), p.val} : Set (Perm (Fin (2 * k))))) (Fin (2 * k))
  rw [_root_.MulAction.isPretransitive_iff_base (⟨0, by omega⟩ : Fin (2 * k))]
  intro y
  have hsc : (finRotate (2 * k)).SameCycle ⟨0, by omega⟩ y := by
    refine ⟨(y : ℕ), Fin.ext ?_⟩
    rw [zpow_natCast, Fin.coe_finRotate_pow, Nat.zero_add, Nat.mod_eq_of_lt y.isLt]
  obtain ⟨z, hz⟩ := hsc
  exact ⟨⟨(finRotate (2 * k)) ^ z,
    Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) z⟩, hz⟩

/-- Cyclic shift induces a canonical ribbon-graph isomorphism
`p.toRibbonGraph ≃ p.cyclicShift.toRibbonGraph`. -/
def toRibbonGraphIsoCyclicShift {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.Iso p.cyclicShift.toRibbonGraph where
  dart := (finRotate (2 * k)).symm
  map_rot d := by
    let d' : Fin (2 * k) := d
    change (finRotate (2 * k)).symm (finRotate (2 * k) d') =
      finRotate (2 * k) ((finRotate (2 * k)).symm d')
    rw [(finRotate (2 * k)).symm_apply_apply d', (finRotate (2 * k)).apply_symm_apply d']
  map_edgeRev d := by
    let d' : Fin (2 * k) := d
    change (finRotate (2 * k)).symm (p.val d') = p.cyclicShift.val ((finRotate (2 * k)).symm d')
    rw [p.cyclicShift_val_apply ((finRotate (2 * k)).symm d'),
      (finRotate (2 * k)).apply_symm_apply d']

/-- Iterated cyclic shift induces a ribbon-graph isomorphism. -/
def toRibbonGraphIsoIterateCyclicShift {k : ℕ} (i : ℕ)
    (p : PerfectMatching (Fin (2 * k))) :
    p.toRibbonGraph.Iso ((cyclicShift^[i]) p).toRibbonGraph := by
  induction i with
  | zero => exact RibbonGraph.Iso.refl p.toRibbonGraph
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (toRibbonGraphIsoCyclicShift ((cyclicShift^[i]) p))

/-- Cyclically equivalent perfect matchings induce isomorphic ribbon graphs. -/
noncomputable def toRibbonGraphIsoOfCyclicEquiv {k : ℕ}
    {p q : PerfectMatching (Fin (2 * k))} (h : p.CyclicEquiv k q) :
    p.toRibbonGraph.Iso q.toRibbonGraph := by
  classical
  let i := Nat.find ((p.cyclicEquiv_iff k q).mp h)
  have hi : (cyclicShift^[i]) p = q := Nat.find_spec ((p.cyclicEquiv_iff k q).mp h)
  exact hi ▸ toRibbonGraphIsoIterateCyclicShift i p

/-- Cyclically equivalent perfect matchings have equal partial-dual genus polynomials. -/
theorem partialDualGenusPoly_toRibbonGraph_eq_of_cyclicEquiv {k : ℕ}
    {p q : PerfectMatching (Fin (2 * k))} (h : p.CyclicEquiv k q) :
    p.toRibbonGraph.partialDualGenusPoly = q.toRibbonGraph.partialDualGenusPoly :=
  (toRibbonGraphIsoOfCyclicEquiv h).partialDualGenusPoly_eq

/-! ### 2. Linear connected sum of perfect matchings -/

private def sumFinTwoEquiv (m n : ℕ) : Fin (2 * m) ⊕ Fin (2 * n) ≃ Fin (2 * (m + n)) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp]
private theorem sumFinTwoEquiv_inl {m n : ℕ} (i : Fin (2 * m)) :
    (sumFinTwoEquiv m n (Sum.inl i) : ℕ) = i.val := by
  simp [sumFinTwoEquiv]

@[simp]
private theorem sumFinTwoEquiv_inr {m n : ℕ} (j : Fin (2 * n)) :
    (sumFinTwoEquiv m n (Sum.inr j) : ℕ) = 2 * m + j.val := by
  simp [sumFinTwoEquiv]

/-- The **linear connected sum** `p.connectedSum q` of perfect matchings
`p : PerfectMatching (Fin (2 * m))` and `q : PerfectMatching (Fin (2 * n))`, acting as `p` on
`{0, ..., 2 * m - 1}` and as `2 * m + q(x - 2 * m)` on `{2 * m, ..., 2 * (m + n) - 1}`. -/
def connectedSum {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) : PerfectMatching (Fin (2 * (m + n))) :=
  congr (sumFinTwoEquiv m n)
    (ofInvolutive
      (f := Sum.map p.val q.val)
      (fun x ↦ by rcases x with i | j <;> simp)
      (fun x ↦ by
        rcases x with i | j
        · exact Sum.inl.inj_iff.ne.mpr (p.apply_ne i)
        · exact Sum.inr.inj_iff.ne.mpr (q.apply_ne j)))

private theorem connectedSum_val_inl {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (i : Fin (2 * m)) :
    (p.connectedSum q).val (sumFinTwoEquiv m n (Sum.inl i)) =
      sumFinTwoEquiv m n (Sum.inl (p.val i)) := by
  rw [connectedSum, congr_val_apply, Equiv.symm_apply_apply]
  exact congrArg (sumFinTwoEquiv m n) (ofInvolutive_apply _ _ (Sum.inl i))

private theorem connectedSum_val_inr {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (j : Fin (2 * n)) :
    (p.connectedSum q).val (sumFinTwoEquiv m n (Sum.inr j)) =
      sumFinTwoEquiv m n (Sum.inr (q.val j)) := by
  rw [connectedSum, congr_val_apply, Equiv.symm_apply_apply]
  exact congrArg (sumFinTwoEquiv m n) (ofInvolutive_apply _ _ (Sum.inr j))

/-- Evaluation of `p.connectedSum q` on the left block `i.1 < 2 * m`. -/
@[simp]
theorem connectedSum_val_lt {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (i : Fin (2 * (m + n))) (hi : i.val < 2 * m) :
    ((p.connectedSum q).val i).val = (p.val ⟨i.val, hi⟩).val := by
  have hi' : sumFinTwoEquiv m n (Sum.inl ⟨i.val, hi⟩) = i := Fin.ext (sumFinTwoEquiv_inl _)
  have h := connectedSum_val_inl p q ⟨i.val, hi⟩
  rw [hi'] at h
  rw [h, sumFinTwoEquiv_inl]

/-- Evaluation of `p.connectedSum q` on the right block `2 * m ≤ i.1`. -/
@[simp]
theorem connectedSum_val_ge {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (i : Fin (2 * (m + n))) (hi : 2 * m ≤ i.val) :
    ((p.connectedSum q).val i).val = 2 * m + (q.val ⟨i.val - 2 * m, by omega⟩).val := by
  have hi' : sumFinTwoEquiv m n (Sum.inr ⟨i.val - 2 * m, by omega⟩) = i := by
    apply Fin.ext
    rw [sumFinTwoEquiv_inr]
    dsimp only
    omega
  have h := connectedSum_val_inr p q ⟨i.val - 2 * m, by omega⟩
  rw [hi'] at h
  rw [h, sumFinTwoEquiv_inr]

private theorem val_finRotate' {m : ℕ} (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  rw [finRotate_apply, Fin.val_add]
  simp

/-- For `m, n > 0`, the ribbon graph of `p.connectedSum q` is canonically isomorphic to the
vertex-gluing ribbon join `p.toRibbonGraph.ribbonJoin q.toRibbonGraph 0 0`. -/
def toRibbonGraphConnectedSumIso {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    (p.connectedSum q).toRibbonGraph.Iso
      (p.toRibbonGraph.ribbonJoin q.toRibbonGraph ⟨0, by omega⟩ ⟨0, by omega⟩) where
  dart := (sumFinTwoEquiv m n).symm
  map_rot d := by
    have : NeZero (2 * m) := ⟨by omega⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    have : NeZero (2 * (m + n)) := ⟨by omega⟩
    let d₁ : Fin (2 * m) := ⟨0, by omega⟩
    let d₂ : Fin (2 * n) := ⟨0, by omega⟩
    obtain ⟨x, hx⟩ := (sumFinTwoEquiv m n).surjective (d : Fin (2 * (m + n)))
    change (sumFinTwoEquiv m n).symm ((p.connectedSum q).toRibbonGraph.rot d) =
      (Equiv.swap (Sum.inl d₁) (Sum.inr d₂) *
        Perm.sumCongr (finRotate (2 * m)) (finRotate (2 * n))) ((sumFinTwoEquiv m n).symm d)
    rw [← hx, (sumFinTwoEquiv m n).symm_apply_apply]
    rcases x with i | j
    · by_cases hi : i.val + 1 < 2 * m
      · have hid₁ : finRotate (2 * m) i ≠ d₁ := by
          intro h
          have hv := congrArg Fin.val h
          rw [val_finRotate', Nat.mod_eq_of_lt hi] at hv
          dsimp [d₁] at hv
          omega
        have hrot : finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inl i)) =
            sumFinTwoEquiv m n (Sum.inl (finRotate (2 * m) i)) := by
          apply Fin.ext
          rw [val_finRotate', sumFinTwoEquiv_inl, sumFinTwoEquiv_inl, val_finRotate',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi]
        change (sumFinTwoEquiv m n).symm
            (finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inl i))) =
          Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inl (finRotate (2 * m) i))
        rw [hrot, (sumFinTwoEquiv m n).symm_apply_apply,
          Equiv.swap_apply_of_ne_of_ne (Sum.inl.inj_iff.ne.mpr hid₁) Sum.inl_ne_inr]
      · have hrot : finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inl i)) =
            sumFinTwoEquiv m n (Sum.inr d₂) := by
          apply Fin.ext
          rw [val_finRotate', sumFinTwoEquiv_inl, sumFinTwoEquiv_inr,
            Nat.mod_eq_of_lt (by omega)]
          dsimp [d₂]
          omega
        have hfr₁ : finRotate (2 * m) i = d₁ := by
          apply Fin.ext
          rw [val_finRotate', show i.val + 1 = 2 * m by omega, Nat.mod_self]
        change (sumFinTwoEquiv m n).symm
            (finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inl i))) =
          Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inl (finRotate (2 * m) i))
        rw [hrot, (sumFinTwoEquiv m n).symm_apply_apply, hfr₁, Equiv.swap_apply_left]
    · by_cases hj : j.val + 1 < 2 * n
      · have hjd₂ : finRotate (2 * n) j ≠ d₂ := by
          intro h
          have hv := congrArg Fin.val h
          rw [val_finRotate', Nat.mod_eq_of_lt hj] at hv
          dsimp [d₂] at hv
          omega
        have hrot : finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inr j)) =
            sumFinTwoEquiv m n (Sum.inr (finRotate (2 * n) j)) := by
          apply Fin.ext
          rw [val_finRotate', sumFinTwoEquiv_inr, sumFinTwoEquiv_inr, val_finRotate',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj]
          omega
        change (sumFinTwoEquiv m n).symm
            (finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inr j))) =
          Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inr (finRotate (2 * n) j))
        rw [hrot, (sumFinTwoEquiv m n).symm_apply_apply,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr.inj_iff.ne.mpr hjd₂)]
      · have hrot : finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inr j)) =
            sumFinTwoEquiv m n (Sum.inl d₁) := by
          apply Fin.ext
          rw [val_finRotate', sumFinTwoEquiv_inr,
            show 2 * m + j.val + 1 = 2 * (m + n) by omega, Nat.mod_self, sumFinTwoEquiv_inl]
        have hfr₂ : finRotate (2 * n) j = d₂ := by
          apply Fin.ext
          rw [val_finRotate', show j.val + 1 = 2 * n by omega, Nat.mod_self]
        change (sumFinTwoEquiv m n).symm
            (finRotate (2 * (m + n)) (sumFinTwoEquiv m n (Sum.inr j))) =
          Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inr (finRotate (2 * n) j))
        rw [hrot, (sumFinTwoEquiv m n).symm_apply_apply, hfr₂, Equiv.swap_apply_right]
  map_edgeRev d := by
    obtain ⟨x, hx⟩ := (sumFinTwoEquiv m n).surjective (d : Fin (2 * (m + n)))
    change (sumFinTwoEquiv m n).symm ((p.connectedSum q).val d) =
      Perm.sumCongr p.val q.val ((sumFinTwoEquiv m n).symm d)
    rw [← hx, (sumFinTwoEquiv m n).symm_apply_apply]
    rcases x with i | j
    · rw [connectedSum_val_inl, (sumFinTwoEquiv m n).symm_apply_apply]
      rfl
    · rw [connectedSum_val_inr, (sumFinTwoEquiv m n).symm_apply_apply]
      rfl

private def connectedSumZeroLeft {n : ℕ} (p : PerfectMatching (Fin (2 * 0)))
    (q : PerfectMatching (Fin (2 * n))) :
    (p.connectedSum q).toRibbonGraph.Iso q.toRibbonGraph where
  dart := (sumFinTwoEquiv 0 n).symm.trans (Equiv.emptySum (Fin 0) (Fin (2 * n)))
  map_rot d := by
    obtain ⟨x, hx⟩ := (sumFinTwoEquiv 0 n).surjective (d : Fin (2 * (0 + n)))
    rcases x with i | j
    · exact Fin.elim0 i
    · have hrot : finRotate (2 * (0 + n)) (sumFinTwoEquiv 0 n (Sum.inr j)) =
          sumFinTwoEquiv 0 n (Sum.inr (finRotate (2 * n) j)) := by
        apply Fin.ext
        rw [val_finRotate', sumFinTwoEquiv_inr, sumFinTwoEquiv_inr, val_finRotate']
        simp
      change (Equiv.emptySum (Fin 0) (Fin (2 * n)))
          ((sumFinTwoEquiv 0 n).symm (finRotate (2 * (0 + n)) d)) =
        finRotate (2 * n)
          ((Equiv.emptySum (Fin 0) (Fin (2 * n))) ((sumFinTwoEquiv 0 n).symm d))
      rw [← hx, hrot, (sumFinTwoEquiv 0 n).symm_apply_apply, (sumFinTwoEquiv 0 n).symm_apply_apply]
      rfl
  map_edgeRev d := by
    obtain ⟨x, hx⟩ := (sumFinTwoEquiv 0 n).surjective (d : Fin (2 * (0 + n)))
    rcases x with i | j
    · exact Fin.elim0 i
    · change (Equiv.emptySum (Fin 0) (Fin (2 * n)))
          ((sumFinTwoEquiv 0 n).symm ((p.connectedSum q).val d)) =
        q.val ((Equiv.emptySum (Fin 0) (Fin (2 * n))) ((sumFinTwoEquiv 0 n).symm d))
      rw [← hx, connectedSum_val_inr, (sumFinTwoEquiv 0 n).symm_apply_apply,
        (sumFinTwoEquiv 0 n).symm_apply_apply]
      rfl

private def connectedSumZeroRight {m : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * 0))) :
    (p.connectedSum q).toRibbonGraph.Iso p.toRibbonGraph where
  dart := (sumFinTwoEquiv m 0).symm.trans (Equiv.sumEmpty (Fin (2 * m)) (Fin 0))
  map_rot d := by
    obtain ⟨x, hx⟩ := (sumFinTwoEquiv m 0).surjective (d : Fin (2 * (m + 0)))
    rcases x with i | j
    · have hrot : finRotate (2 * (m + 0)) (sumFinTwoEquiv m 0 (Sum.inl i)) =
          sumFinTwoEquiv m 0 (Sum.inl (finRotate (2 * m) i)) := by
        apply Fin.ext
        rw [val_finRotate', sumFinTwoEquiv_inl, sumFinTwoEquiv_inl, val_finRotate']
        simp
      change (Equiv.sumEmpty (Fin (2 * m)) (Fin 0))
          ((sumFinTwoEquiv m 0).symm (finRotate (2 * (m + 0)) d)) =
        finRotate (2 * m)
          ((Equiv.sumEmpty (Fin (2 * m)) (Fin 0)) ((sumFinTwoEquiv m 0).symm d))
      rw [← hx, hrot, (sumFinTwoEquiv m 0).symm_apply_apply, (sumFinTwoEquiv m 0).symm_apply_apply]
      rfl
    · exact Fin.elim0 j
  map_edgeRev d := by
    obtain ⟨x, hx⟩ := (sumFinTwoEquiv m 0).surjective (d : Fin (2 * (m + 0)))
    rcases x with i | j
    · change (Equiv.sumEmpty (Fin (2 * m)) (Fin 0))
          ((sumFinTwoEquiv m 0).symm ((p.connectedSum q).val d)) =
        p.val ((Equiv.sumEmpty (Fin (2 * m)) (Fin 0)) ((sumFinTwoEquiv m 0).symm d))
      rw [← hx, connectedSum_val_inl, (sumFinTwoEquiv m 0).symm_apply_apply,
        (sumFinTwoEquiv m 0).symm_apply_apply]
      rfl
    · exact Fin.elim0 j

/-- The partial-dual genus polynomial is multiplicative under linear connected sum of chord
diagrams for all `m, n : ℕ`. -/
@[simp]
theorem partialDualGenusPoly_connectedSum {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) :
    (p.connectedSum q).toRibbonGraph.partialDualGenusPoly =
      p.toRibbonGraph.partialDualGenusPoly * q.toRibbonGraph.partialDualGenusPoly := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty p.toRibbonGraph.D := ⟨fun d ↦ Fin.elim0 d⟩
    have hp1 : p.toRibbonGraph.partialDualGenusPoly = 1 :=
      RibbonGraph.partialDualGenusPoly_of_isEmpty p.toRibbonGraph
    rw [hp1, one_mul]
    exact (connectedSumZeroLeft p q).partialDualGenusPoly_eq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty q.toRibbonGraph.D := ⟨fun d ↦ Fin.elim0 d⟩
      have hq1 : q.toRibbonGraph.partialDualGenusPoly = 1 :=
        RibbonGraph.partialDualGenusPoly_of_isEmpty q.toRibbonGraph
      rw [hq1, mul_one]
      exact (connectedSumZeroRight p q).partialDualGenusPoly_eq
    · exact (toRibbonGraphConnectedSumIso hm hn p q).partialDualGenusPoly_eq.trans
        (p.toRibbonGraph.partialDualGenusPoly_ribbonJoin q.toRibbonGraph
          ⟨0, by omega⟩ ⟨0, by omega⟩)

end TauCeti.PerfectMatching

/-! ### 3. Unoriented chord diagrams and their partial-dual genus polynomial -/

namespace Combinatorics

/-- An unoriented **chord diagram** of order `k`: a cyclic equivalence class of perfect matchings
on `Fin (2 * k)`. -/
@[expose] def ChordDiagram (k : ℕ) : Type :=
  Quotient (PerfectMatching.cyclicSetoid k)

namespace ChordDiagram

instance instFintype (k : ℕ) : Fintype (ChordDiagram k) :=
  @Quotient.fintype _ _ (PerfectMatching.cyclicSetoid k)
    (PerfectMatching.instDecidableRelCyclicSetoid k)

instance instDecidableEq (k : ℕ) : DecidableEq (ChordDiagram k) :=
  @Quotient.decidableEq _ (PerfectMatching.cyclicSetoid k)
    (PerfectMatching.instDecidableRelCyclicSetoid k)

/-- The cyclic equivalence class of a perfect matching `p : PerfectMatching (Fin (2 * k))`. -/
@[expose] def mk {k : ℕ} (p : PerfectMatching (Fin (2 * k))) : ChordDiagram k :=
  Quotient.mk (PerfectMatching.cyclicSetoid k) p

/-- Defining equation for `ChordDiagram.mk`. -/
theorem mk_def {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    mk p = Quotient.mk (PerfectMatching.cyclicSetoid k) p := (rfl)

/-- Surjectivity of `ChordDiagram.mk`. -/
theorem mk_surjective (k : ℕ) : Function.Surjective (@mk k) :=
  Quotient.mk_surjective

/-- Equality of cyclic classes from `PerfectMatching.CyclicEquiv`. -/
theorem sound {k : ℕ} {p q : PerfectMatching (Fin (2 * k))} (h : p.CyclicEquiv k q) :
    mk p = mk q :=
  Quotient.sound h

/-- Exactness of `ChordDiagram.mk`: equal classes iff `CyclicEquiv`. -/
theorem mk_eq_iff {k : ℕ} {p q : PerfectMatching (Fin (2 * k))} :
    mk p = mk q ↔ p.CyclicEquiv k q :=
  Quotient.eq

/-- Cyclically shifting a matching preserves its chord-diagram class. -/
@[simp]
theorem mk_cyclicShift {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    mk p.cyclicShift = mk p :=
  (sound ((p.cyclicEquiv_iff k p.cyclicShift).mpr ⟨1, rfl⟩)).symm

/-- The **partial-dual genus polynomial** of an unoriented chord diagram `d : ChordDiagram k`,
obtained by descending `p.toRibbonGraph.partialDualGenusPoly` across cyclic equivalence. -/
noncomputable def partialDualGenusPoly {k : ℕ} : ChordDiagram k → Polynomial ℤ :=
  Quotient.lift (fun p : PerfectMatching (Fin (2 * k)) ↦ p.toRibbonGraph.partialDualGenusPoly)
    fun _ _ h ↦ PerfectMatching.partialDualGenusPoly_toRibbonGraph_eq_of_cyclicEquiv h

/-- Evaluation of `ChordDiagram.partialDualGenusPoly` on a representative `mk p`. -/
@[simp]
theorem partialDualGenusPoly_mk {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    (mk p).partialDualGenusPoly = p.toRibbonGraph.partialDualGenusPoly := (rfl)

/-- On the unique chord diagram of order `0`, the partial-dual genus polynomial is `1`. -/
@[simp]
theorem partialDualGenusPoly_zero (d : ChordDiagram 0) : d.partialDualGenusPoly = 1 := by
  induction d using Quotient.inductionOn with | _ p =>
  have : IsEmpty p.toRibbonGraph.D := ⟨fun x ↦ Fin.elim0 x⟩
  rw [← mk_def, partialDualGenusPoly_mk]
  exact RibbonGraph.partialDualGenusPoly_of_isEmpty p.toRibbonGraph

/-- Evaluating `d.partialDualGenusPoly` at `1` equals `2 ^ k`. -/
@[simp]
theorem eval_one_partialDualGenusPoly {k : ℕ} (d : ChordDiagram k) :
    d.partialDualGenusPoly.eval 1 = (2 : ℤ) ^ k := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← mk_def, partialDualGenusPoly_mk, p.toRibbonGraph.eval_one_partialDualGenusPoly,
    p.toRibbonGraph_edgeCount]

end ChordDiagram

end Combinatorics
