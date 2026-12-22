module

public import PaperLib.Dynamics.IteratedFunctionSystem.TopologicalFractal
public import PaperLib.Topology.Connected.TopologicalArc
public import Mathlib.Topology.Connected.PathConnected

import PaperLib.Topology.Path.ArcConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# The Moore–Mazurkiewicz Theorem and Arcwise Connectedness of Peano Continua

This module establishes the Moore–Mazurkiewicz theorem: every open connected subset of a complete,
locally connected metric space is path-connected
(`LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected_of_complete`), and hence every open
connected subset of a compact, locally connected metrizable space is path-connected
(`LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected`) and arcwise connected
(`LocallyConnectedSpace.exists_isArcBetween_of_isOpen_isConnected`).

Applying this to Peano continua (`TopologicalSpace.IsPeanoContinuum` from
`PaperLib.Dynamics.IteratedFunctionSystem.TopologicalFractal`) yields path-connectedness of
every Peano continuum (`TopologicalSpace.IsPeanoContinuum.pathConnectedSpace`) and of every open
connected subset thereof
(`TopologicalSpace.IsPeanoContinuum.isPathConnected_of_isOpen_isConnected`), as well as embedded
arc existence (`TopologicalSpace.IsArcBetween` from
`PaperLib.Topology.Connected.TopologicalArc`) between any two distinct points in an open
connected subset (`TopologicalSpace.IsPeanoContinuum.exists_isArcBetween_of_isOpen_isConnected`)
and globally (`TopologicalSpace.IsPeanoContinuum.exists_isArcBetween`).

## Main declarations

- `LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected_of_complete`: open connected subsets
  of complete locally connected metric spaces are path-connected (Moore's theorem).
- `LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected`: open connected subsets of compact
  locally connected metrizable spaces are path-connected.
- `LocallyConnectedSpace.exists_isArcBetween_of_isOpen_isConnected`: any two distinct points in an
  open connected subset of a compact locally connected metrizable space are joined by an embedded
  arc inside that subset.
- `TopologicalSpace.IsPeanoContinuum.pathConnectedSpace`: every Peano continuum is
  path-connected.
- `TopologicalSpace.IsPeanoContinuum.isPathConnected_of_isOpen_isConnected`: every open connected
  subset of a Peano continuum is path-connected.
- `TopologicalSpace.IsPeanoContinuum.exists_isArcBetween_of_isOpen_isConnected`: any two distinct
  points in an open connected subset of a Peano continuum are joined by an embedded arc inside
  that subset.
- `TopologicalSpace.IsPeanoContinuum.exists_isArcBetween`: any two distinct points of a Peano
  continuum are joined by an embedded arc.
- Positive and sharpness witnesses on `Circle`, `Set.Ioo (0 : ℝ) 1`, disconnected open subsets of
  `ℝ`, and the closed topologist's sine curve.

## Source correspondence

- `sec:peano-continuum`: module overview.
- `thm:moore-open-connected-path`:
  `LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected_of_complete`,
  `LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected`,
  `LocallyConnectedSpace.exists_isArcBetween_of_isOpen_isConnected`.
- `thm:peano-continuum-arcwise`: `TopologicalSpace.IsPeanoContinuum.pathConnectedSpace`,
  `TopologicalSpace.IsPeanoContinuum.isPathConnected_of_isOpen_isConnected`,
  `TopologicalSpace.IsPeanoContinuum.exists_isArcBetween_of_isOpen_isConnected`,
  `TopologicalSpace.IsPeanoContinuum.exists_isArcBetween`.
- `prop:peano-continuum-witnesses`: `TopologicalSpace.isPathConnected_Ioo_real`,
  `TopologicalSpace.exists_isArcBetween_circle`,
  `TopologicalSpace.not_isPathConnected_Iio_union_Ioi_real`,
  `TopologicalSpace.exists_compact_connected_metrizable_not_pathConnected`.

## References

* Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza, *The hyperspace ω(f)
  when f is a transitive dendrite mapping*, arXiv:2502.02778 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Set Topology

section MooreTheorem

namespace LocallyConnectedSpace

private lemma exists_isOpen_isConnected_closure_subset {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X] {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W)
    {a b : X} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ a ∈ U ∧ b ∈ U ∧ closure U ⊆ W := by
  let S : Set X := {z ∈ W | ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ a ∈ U ∧ z ∈ U ∧ closure U ⊆ W}
  have hnbhd : ∀ z ∈ W, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ z ∈ V ∧ closure V ⊆ W := by
    intro z hzW
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo z hzW
    have hmem : Metric.ball z (ε / 2) ∈ nhds z := Metric.ball_mem_nhds z (half_pos hε)
    obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hmem
    refine ⟨V, hVo, hVc, hzV, (closure_mono hVsub).trans ?_⟩
    exact Metric.closure_ball_subset_closedBall.trans fun x hx ↦
      hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hε))
  have haS : a ∈ S := by
    obtain ⟨V, hVo, hVc, haV, hVW⟩ := hnbhd a ha
    exact ⟨ha, V, hVo, hVc, haV, haV, hVW⟩
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzW, U, hUo, hUc, haU, hzU, hUW⟩
    obtain ⟨V, hVo, hVc, hzV, hVW⟩ := hnbhd z hzW
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVW (subset_closure hwV), U ∪ V,
      hUo.union hVo, hUc.union ⟨z, hzU, hzV⟩ hVc, Or.inl haU, Or.inr hwV, ?_⟩, hVo, hzV⟩
    rw [closure_union]
    exact union_subset hUW hVW
  have hWSo : IsOpen (W \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzW, hzS⟩
    obtain ⟨V, hVo, hVc, hzV, hVW⟩ := hnbhd z hzW
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVW (subset_closure hwV), fun hwS ↦ ?_⟩, hVo, hzV⟩
    obtain ⟨_, U, hUo, hUc, haU, hwU, hUW⟩ := hwS
    refine hzS ⟨hzW, U ∪ V, hUo.union hVo, hUc.union ⟨w, hwU, hwV⟩ hVc, Or.inl haU,
      Or.inr hzV, ?_⟩
    rw [closure_union]
    exact union_subset hUW hVW
  have hWsub : W ⊆ S := by
    intro w hwW
    by_contra hwS
    have hsep := hWc.isPreconnected S (W \ S) hSo hWSo
      (fun x hx ↦ by by_cases hxS : x ∈ S <;> [exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩])
      ⟨a, ha, haS⟩ ⟨w, hwW, hwW, hwS⟩
    obtain ⟨x, _, hxS, _, hxnS⟩ := hsep
    exact hxnS hxS
  obtain ⟨_, U, hUo, hUc, haU, hbU, hUW⟩ := hWsub hb
  exact ⟨U, hUo, hUc, haU, hbU, hUW⟩

private lemma exists_open_connected_mesh_chain {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U)
    {r : ℝ} (hr : 0 < r) {a b : X} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ (m : ℕ) (_ : 0 < m) (q : Fin (m + 1) → X) (W : Fin m → Set X),
      q 0 = a ∧ q (Fin.last m) = b ∧
      ∀ i : Fin m, IsOpen (W i) ∧ IsConnected (W i) ∧ W i ⊆ U ∧
        (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ r) ∧
        q i.castSucc ∈ W i ∧ q i.succ ∈ W i := by
  let Step : X → X → Prop := fun x y ↦
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧
      (∀ u ∈ V, ∀ v ∈ V, dist u v ≤ r) ∧ x ∈ V ∧ y ∈ V
  have hnbhd : ∀ z ∈ U, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧
      (∀ u ∈ V, ∀ v ∈ V, dist u v ≤ r) ∧ z ∈ V := by
    intro z hzU
    have hmem : U ∩ Metric.ball z (r / 2) ∈ nhds z :=
      Filter.inter_mem (hUo.mem_nhds hzU) (Metric.ball_mem_nhds z (half_pos hr))
    obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hmem
    refine ⟨V, hVo, hVc, hVsub.trans inter_subset_left, fun u hu v hv ↦ ?_, hzV⟩
    have hu_lt : dist u z < r / 2 := Metric.mem_ball.mp (hVsub hu).2
    have hv_lt : dist v z < r / 2 := Metric.mem_ball.mp (hVsub hv).2
    calc dist u v ≤ dist u z + dist z v := dist_triangle u z v
      _ = dist u z + dist v z := by rw [dist_comm z v]
      _ ≤ r / 2 + r / 2 := add_le_add hu_lt.le hv_lt.le
      _ = r := add_halves r
  let S : Set X := {z ∈ U | Relation.TransGen Step a z}
  have haS : a ∈ S := by
    obtain ⟨V, hVo, hVc, hVU, hdiam, haV⟩ := hnbhd a ha
    exact ⟨ha, Relation.TransGen.single ⟨V, hVo, hVc, hVU, hdiam, haV, haV⟩⟩
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzT⟩
    obtain ⟨V, hVo, hVc, hVU, hdiam, hzV⟩ := hnbhd z hzU
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVU hwV, ?_⟩, hVo, hzV⟩
    exact Relation.TransGen.tail hzT ⟨V, hVo, hVc, hVU, hdiam, hzV, hwV⟩
  have hUSo : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzS⟩
    obtain ⟨V, hVo, hVc, hVU, hdiam, hzV⟩ := hnbhd z hzU
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ⟨hVU hwV, fun hwS ↦ ?_⟩, hVo, hzV⟩
    exact hzS ⟨hzU, Relation.TransGen.tail hwS.2 ⟨V, hVo, hVc, hVU, hdiam, hwV, hzV⟩⟩
  have hUsub : U ⊆ S := by
    intro w hwU
    by_contra hwS
    have hsep := hUc.isPreconnected S (U \ S) hSo hUSo
      (fun x hx ↦ by by_cases hxS : x ∈ S <;> [exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩])
      ⟨a, ha, haS⟩ ⟨w, hwU, hwU, hwS⟩
    obtain ⟨x, _, hxS, _, hxnS⟩ := hsep
    exact hxnS hxS
  have hTrans : Relation.TransGen Step a b := (hUsub hb).2
  have hbuild : ∀ {x y : X}, Relation.TransGen Step x y →
      ∃ (m : ℕ) (_ : 0 < m) (q : Fin (m + 1) → X) (W : Fin m → Set X),
        q 0 = x ∧ q (Fin.last m) = y ∧
        ∀ i : Fin m, IsOpen (W i) ∧ IsConnected (W i) ∧ W i ⊆ U ∧
          (∀ u ∈ W i, ∀ v ∈ W i, dist u v ≤ r) ∧
          q i.castSucc ∈ W i ∧ q i.succ ∈ W i := by
    intro x y hxy
    induction hxy with
    | @single b₀ hstep =>
      obtain ⟨V, hVo, hVc, hVU, hdiam, hxV, hyV⟩ := hstep
      refine ⟨1, zero_lt_one, ![x, b₀], fun _ ↦ V, rfl, by simp, fun i ↦ ?_⟩
      fin_cases i
      exact ⟨hVo, hVc, hVU, hdiam, hxV, hyV⟩
    | @tail y₀ z₀ _ hstep ih =>
      obtain ⟨m, _hm, q, W, hq0, hqm, hW⟩ := ih
      obtain ⟨V', hV'o, hV'c, hV'U, hV'diam, hyV', hzV'⟩ := hstep
      refine ⟨m + 1, Nat.succ_pos m, Fin.snoc q z₀, Fin.snoc W V', ?_, ?_, fun i ↦ ?_⟩
      · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc, hq0]
      · exact Fin.snoc_last (α := fun _ ↦ X) z₀ q
      · induction i using Fin.lastCases with
        | last =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Fin.snoc_last]; exact hV'o
          · rw [Fin.snoc_last]; exact hV'c
          · rw [Fin.snoc_last]; exact hV'U
          · rw [Fin.snoc_last]; exact hV'diam
          · rw [Fin.snoc_last, Fin.snoc_castSucc, hqm]; exact hyV'
          · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
            rw [Fin.snoc_last, hlast, Fin.snoc_last]; exact hzV'
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hW j
  exact hbuild hTrans

private lemma pad_mesh_chain {X : Type*} [MetricSpace X] {U : Set X} {r : ℝ} {a b : X}
    {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M)
    (q : Fin (m + 1) → X) (W : Fin m → Set X)
    (hq0 : q 0 = a) (hqm : q (Fin.last m) = b)
    (hW : ∀ i : Fin m, IsOpen (W i) ∧ IsConnected (W i) ∧ W i ⊆ U ∧
      (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ r) ∧ q i.castSucc ∈ W i ∧ q i.succ ∈ W i) :
    ∃ (q' : Fin (M + 1) → X) (W' : Fin M → Set X),
      q' 0 = a ∧ q' (Fin.last M) = b ∧
      ∀ i : Fin M, IsOpen (W' i) ∧ IsConnected (W' i) ∧ W' i ⊆ U ∧
        (∀ x ∈ W' i, ∀ y ∈ W' i, dist x y ≤ r) ∧ q' i.castSucc ∈ W' i ∧ q' i.succ ∈ W' i := by
  let q' : Fin (M + 1) → X := fun i ↦ if hi : i.val ≤ m then q ⟨i.val, Nat.lt_succ_of_le hi⟩ else b
  let W' : Fin M → Set X :=
    fun i ↦ if hi : i.val < m then W ⟨i.val, hi⟩ else W ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  refine ⟨q', W', ?_, ?_, fun i ↦ ?_⟩
  · simp only [q', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hq0
  · dsimp only [q', Fin.last]
    split_ifs with h
    · have hEq : M = m := Nat.le_antisymm h hmM
      subst hEq
      exact hqm
    · rfl
  · by_cases hi : i.val < m
    · have hW'i : W' i = W ⟨i.val, hi⟩ := dite_eq_left hi
      have hcast : q' i.castSucc = q (Fin.castSucc ⟨i.val, hi⟩) := by
        dsimp only [q']
        simp only [Fin.val_castSucc]
        rw [dite_eq_left hi.le]
        rfl
      have hsucc : q' i.succ = q (Fin.succ ⟨i.val, hi⟩) := by
        dsimp only [q']
        simp only [Fin.val_succ]
        rw [dite_eq_left (by omega : i.val + 1 ≤ m)]
        rfl
      rw [hW'i, hcast, hsucc]
      exact hW ⟨i.val, hi⟩
    · have hW'i : W' i = W ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := dite_eq_right hi
      have hm_le : m ≤ i.val := Nat.not_lt.mp hi
      have hnot_succ : ¬ i.val + 1 ≤ m := by omega
      have hlast_eq : q (Fin.succ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = b := by
        rw [← hqm]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      have hcast : q' i.castSucc = b := by
        dsimp only [q']
        simp only [Fin.val_castSucc]
        split_ifs with h
        · have heq : i.val = m := Nat.le_antisymm h hm_le
          rw [← hqm]
          congr 1
          ext
          exact heq
        · rfl
      have hsucc : q' i.succ = b := by
        dsimp only [q']
        simp only [Fin.val_succ]
        exact dite_eq_right hnot_succ
      rw [hW'i, hcast, hsucc, ← hlast_eq]
      refine ⟨(hW _).1, (hW _).2.1, (hW _).2.2.1, (hW _).2.2.2.1, (hW _).2.2.2.2.2,
        (hW _).2.2.2.2.2⟩

private structure MeshStage (X : Type*) [MetricSpace X] (U₀ : Set X) (a b : X) (r : ℝ) where
  N : ℕ
  hN : 0 < N
  p : Fin (N + 1) → X
  V : Fin N → Set X
  hp0 : p 0 = a
  hpN : p (Fin.last N) = b
  hV : ∀ j : Fin N, IsOpen (V j) ∧ IsConnected (V j) ∧ V j ⊆ U₀ ∧
    (∀ x ∈ V j, ∀ y ∈ V j, dist x y ≤ r) ∧ p j.castSucc ∈ V j ∧ p j.succ ∈ V j

private structure RefinedMeshStage (X : Type*) [MetricSpace X] (U₀ : Set X) (a b : X)
    {r : ℝ} (s : MeshStage X U₀ a b r) (r' : ℝ) where
  M : ℕ
  hM : 0 < M
  next : MeshStage X U₀ a b r'
  hN_eq : next.N = s.N * M
  hV_sub : ∀ i : Fin next.N,
    next.V i ⊆ s.V ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hN_eq ▸ i.isLt)⟩

private noncomputable def initialMeshStage {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U₀ : Set X} (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀)
    {a b : X} (ha : a ∈ U₀) (hb : b ∈ U₀) {r : ℝ} (hr : 0 < r) :
    MeshStage X U₀ a b r :=
  let h := exists_open_connected_mesh_chain hU₀o hU₀c hr ha hb
  { N := h.choose
    hN := h.choose_spec.choose
    p := h.choose_spec.choose_spec.choose
    V := h.choose_spec.choose_spec.choose_spec.choose
    hp0 := h.choose_spec.choose_spec.choose_spec.choose_spec.1
    hpN := h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hV := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2 }

private noncomputable def refineMeshStage {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U₀ : Set X} {a b : X} {r r' : ℝ} (s : MeshStage X U₀ a b r) (hr' : 0 < r') :
    RefinedMeshStage X U₀ a b s r' := by
  classical
  let raw : ∀ j : Fin s.N, Σ' (m : ℕ) (hm : 0 < m) (q : Fin (m + 1) → X) (W : Fin m → Set X),
      q 0 = s.p j.castSucc ∧ q (Fin.last m) = s.p j.succ ∧
      ∀ k : Fin m, IsOpen (W k) ∧ IsConnected (W k) ∧ W k ⊆ s.V j ∧
        (∀ x ∈ W k, ∀ y ∈ W k, dist x y ≤ r') ∧ q k.castSucc ∈ W k ∧ q k.succ ∈ W k :=
    fun j ↦
      let h := exists_open_connected_mesh_chain (s.hV j).1 (s.hV j).2.1 hr'
        (s.hV j).2.2.2.2.1 (s.hV j).2.2.2.2.2
      ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let m : Fin s.N → ℕ := fun j ↦ (raw j).1
  let M : ℕ := Finset.univ.sup m
  let j₀ : Fin s.N := ⟨0, s.hN⟩
  have hM : 0 < M := lt_of_lt_of_le (raw j₀).2.1 (Finset.le_sup (f := m) (Finset.mem_univ j₀))
  let padded : ∀ j : Fin s.N, Σ' (q' : Fin (M + 1) → X) (W' : Fin M → Set X),
      q' 0 = s.p j.castSucc ∧ q' (Fin.last M) = s.p j.succ ∧
      ∀ k : Fin M, IsOpen (W' k) ∧ IsConnected (W' k) ∧ W' k ⊆ s.V j ∧
        (∀ x ∈ W' k, ∀ y ∈ W' k, dist x y ≤ r') ∧ q' k.castSucc ∈ W' k ∧ q' k.succ ∈ W' k :=
    fun j ↦
      let rj := raw j
      let hpad := pad_mesh_chain rj.2.1 (Finset.le_sup (f := m) (Finset.mem_univ j))
        rj.2.2.1 rj.2.2.2.1 rj.2.2.2.2.1 rj.2.2.2.2.2.1 rj.2.2.2.2.2.2
      ⟨hpad.choose, hpad.choose_spec.choose, hpad.choose_spec.choose_spec⟩
  let N' : ℕ := s.N * M
  have hN' : 0 < N' := Nat.mul_pos s.hN hM
  let p' : Fin (N' + 1) → X := fun i ↦
    if hi : i.val < N' then
      (padded ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hi)⟩).1
        ⟨i.val % M, Nat.lt_succ_of_lt (Nat.mod_lt i.val hM)⟩
    else b
  let V' : Fin N' → Set X := fun i ↦
    (padded ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ i.isLt)⟩).2.1
      ⟨i.val % M, Nat.mod_lt i.val hM⟩
  have hp'0 : p' 0 = a := by
    dsimp only [p']
    split_ifs with h0
    · have hq := (padded ⟨0 / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hN')⟩).2.2.1
      simpa [Nat.zero_div, Nat.zero_mod, s.hp0] using hq
    · exact absurd hN' (by simpa using h0)
  have hp'N : p' (Fin.last N') = b := by
    dsimp only [p', Fin.last]
    split_ifs with hN
    · exact absurd hN (lt_irrefl N')
    · rfl
  have hV' : ∀ i : Fin N', IsOpen (V' i) ∧ IsConnected (V' i) ∧ V' i ⊆ U₀ ∧
      (∀ x ∈ V' i, ∀ y ∈ V' i, dist x y ≤ r') ∧ p' i.castSucc ∈ V' i ∧ p' i.succ ∈ V' i := by
    intro i
    let j : Fin s.N := ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ i.isLt)⟩
    let k : Fin M := ⟨i.val % M, Nat.mod_lt i.val hM⟩
    have hjk := (padded j).2.2.2.2 k
    refine ⟨hjk.1, hjk.2.1, hjk.2.2.1.trans (s.hV j).2.2.1, hjk.2.2.2.1, ?_, ?_⟩
    · have hcast : p' i.castSucc = (padded j).1 k.castSucc := by
        dsimp only [p']
        split_ifs with hi
        · rfl
        · exact absurd i.isLt hi
      rw [hcast]
      exact hjk.2.2.2.2.1
    · have hsucc : p' i.succ = (padded j).1 k.succ := by
        have hi_lt : i.val < s.N * M := i.isLt
        have hmod_lt : i.val % M < M := Nat.mod_lt i.val hM
        by_cases hk : i.val % M + 1 < M
        · have hi1_lt : i.val + 1 < N' := by
            have hdiv : i.val = M * (i.val / M) + i.val % M := (Nat.div_add_mod i.val M).symm
            have hj_lt : i.val / M + 1 ≤ s.N :=
              Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hi_lt)
            change i.val + 1 < s.N * M
            nlinarith
          have hdiv1 : (i.val + 1) / M = i.val / M := by
            have hdiv : i.val = M * (i.val / M) + i.val % M := (Nat.div_add_mod i.val M).symm
            calc (i.val + 1) / M = (M * (i.val / M) + (i.val % M + 1)) / M := by
                  congr 1; omega
              _ = i.val / M := by
                  rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hk, add_zero]
          have hmod1 : (i.val + 1) % M = i.val % M + 1 := by
            have hdiv : i.val = M * (i.val / M) + i.val % M := (Nat.div_add_mod i.val M).symm
            calc (i.val + 1) % M = (M * (i.val / M) + (i.val % M + 1)) % M := by
                  congr 1; omega
              _ = (i.val % M + 1) % M := Nat.mul_add_mod_self_left _ _ _
              _ = i.val % M + 1 := Nat.mod_eq_of_lt hk
          dsimp only [p']
          split_ifs with hi1
          · have hj_eq : (⟨(i.succ).val / M, Nat.div_lt_of_lt_mul
                (mul_comm s.N M ▸ hi1)⟩ : Fin s.N) = j := by
              ext; simpa [Fin.val_succ] using hdiv1
            have hk_eq : (⟨(i.succ).val % M, Nat.lt_succ_of_lt
                (Nat.mod_lt (i.succ).val hM)⟩ : Fin (M + 1)) = k.succ := by
              ext; simpa [Fin.val_succ] using hmod1
            rw [hj_eq, hk_eq]
          · exact absurd (by simpa [Fin.val_succ] using hi1_lt) hi1
        · have hk_eq : i.val % M + 1 = M := by omega
          have hlast_val : k.succ = Fin.last M := Fin.ext hk_eq
          rw [hlast_val, (padded j).2.2.2.1]
          have hi1_eq : i.val + 1 = (i.val / M + 1) * M := by
            have hdiv : i.val = (i.val / M) * M + i.val % M := by
              rw [mul_comm]; exact (Nat.div_add_mod i.val M).symm
            nlinarith
          by_cases htop : i.val + 1 = N'
          · have hjsucc : j.succ = Fin.last s.N := by
              ext
              dsimp [j, Fin.succ, Fin.last]
              have : (i.val / M + 1) * M = s.N * M := hi1_eq.symm.trans htop
              exact Nat.mul_right_cancel hM this
            dsimp only [p']
            split_ifs with hi1
            · exfalso
              have hval : (i.succ).val = i.val + 1 := Fin.val_succ i
              omega
            · rw [hjsucc, s.hpN]
          · have hi1_lt : i.val + 1 < N' := by
              have hdiv : i.val = (i.val / M) * M + i.val % M := by
                rw [mul_comm]; exact (Nat.div_add_mod i.val M).symm
              have hj_lt : i.val / M + 1 ≤ s.N :=
                Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ hi_lt)
              have hle : i.val + 1 ≤ s.N * M := by nlinarith
              exact lt_of_le_of_ne hle htop
            have hdiv1 : (i.val + 1) / M = i.val / M + 1 := by
              rw [hi1_eq, Nat.mul_div_cancel _ hM]
            have hmod1 : (i.val + 1) % M = 0 := by
              rw [hi1_eq, Nat.mul_mod_left]
            dsimp only [p']
            split_ifs with hi1
            · have h0 : (⟨(i.succ).val % M, Nat.lt_succ_of_lt
                  (Nat.mod_lt (i.succ).val hM)⟩ : Fin (M + 1)) = 0 := by
                ext; simpa [Fin.val_succ] using hmod1
              rw [h0, (padded _).2.2.1]
              have hj_eq : (⟨(i.succ).val / M, Nat.div_lt_of_lt_mul
                  (mul_comm s.N M ▸ hi1)⟩ : Fin s.N).castSucc = j.succ := by
                ext; simpa [Fin.val_succ] using hdiv1
              rw [hj_eq]
            · exact absurd (by simpa [Fin.val_succ] using hi1_lt) hi1
      rw [hsucc]
      exact hjk.2.2.2.2.2
  exact
    { M := M
      hM := hM
      next := ⟨N', hN', p', V', hp'0, hp'N, hV'⟩
      hN_eq := rfl
      hV_sub := fun i ↦ (padded ⟨i.val / M, Nat.div_lt_of_lt_mul (mul_comm s.N M ▸ i.isLt)⟩).2.2.2.2
        ⟨i.val % M, Nat.mod_lt i.val hM⟩ |>.2.2.1 }

private lemma half_pow_pos (k : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity

private noncomputable def stageSeq {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U₀ : Set X} (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀)
    {a b : X} (ha : a ∈ U₀) (hb : b ∈ U₀) :
    (k : ℕ) → MeshStage X U₀ a b ((1 / 2 : ℝ) ^ (k + 1))
  | 0 => initialMeshStage hU₀o hU₀c ha hb (half_pow_pos 0)
  | k + 1 => (refineMeshStage (stageSeq hU₀o hU₀c ha hb k) (half_pow_pos (k + 1))).next

private noncomputable def unitIdx (N : ℕ) (hN : 0 < N) (t : unitInterval) : Fin N :=
  ⟨min (N - 1) ⌊(N : ℝ) * t⌋₊, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩

private lemma unitIdx_zero {N : ℕ} (hN : 0 < N) : unitIdx N hN 0 = ⟨0, hN⟩ := by
  ext
  simp [unitIdx]

private lemma unitIdx_one {N : ℕ} (hN : 0 < N) :
    unitIdx N hN 1 = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  ext
  simp [unitIdx]

private lemma unitIdx_mul_div {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (t : unitInterval) :
    (unitIdx (N * M) (Nat.mul_pos hN hM) t).val / M = (unitIdx N hN t).val := by
  rcases lt_or_eq_of_le t.property.2 with ht1 | ht1
  · have hfloor1 : ⌊(N : ℝ) * t⌋₊ < N := by
      refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) t.property.1)).mpr ?_
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      nlinarith
    have hNM_pos : 0 < N * M := Nat.mul_pos hN hM
    have hfloor2 : ⌊((N * M : ℕ) : ℝ) * t⌋₊ < N * M := by
      refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (N * M)) t.property.1)).mpr ?_
      have hpos : (0 : ℝ) < (N * M : ℕ) := Nat.cast_pos.mpr hNM_pos
      nlinarith
    have h1 : (unitIdx N hN t).val = ⌊(N : ℝ) * t⌋₊ := min_eq_right (by omega)
    have h2 : (unitIdx (N * M) hNM_pos t).val = ⌊((N * M : ℕ) : ℝ) * t⌋₊ :=
      min_eq_right (by omega)
    rw [h1, h2]
    set a := ⌊(N : ℝ) * t⌋₊
    set b := ⌊((N * M : ℕ) : ℝ) * t⌋₊
    have ha_le : (a : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.property.1)
    have hlt_a1 : (N : ℝ) * t < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlo_R : ((a * M : ℕ) : ℝ) ≤ ((N * M : ℕ) : ℝ) * t := by
      push_cast
      nlinarith
    have hhi_R : ((N * M : ℕ) : ℝ) * t < ((a * M + M : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlo : a * M ≤ b := Nat.le_floor hlo_R
    have hhi : b < a * M + M :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (N * M)) t.property.1)).mpr hhi_R
    have hb_eq : b = M * a + (b - a * M) := by rw [mul_comm]; omega
    rw [hb_eq, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), add_zero]
  · have ht_one : t = 1 := Subtype.ext ht1
    subst ht_one
    rw [unitIdx_one, unitIdx_one]
    rcases N with _ | n
    · exact absurd hN (lt_irrefl 0)
    rcases M with _ | m
    · exact absurd hM (lt_irrefl 0)
    change ((n + 1) * (m + 1) - 1) / (m + 1) = n
    have hrew : (n + 1) * (m + 1) - 1 = (m + 1) * n + m := by
      calc (n + 1) * (m + 1) - 1 = (n * (m + 1) + (m + 1)) - 1 := by ring_nf
        _ = (m + 1) * n + m := by rw [mul_comm n (m + 1)]; omega
    rw [hrew, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (Nat.lt_succ_self m), add_zero]

private lemma unitIdx_adj {N : ℕ} (hN : 0 < N) {s t : unitInterval} (hst : (s : ℝ) ≤ (t : ℝ))
    (hdiff : (t : ℝ) - (s : ℝ) < 1 / (N : ℝ)) :
    (unitIdx N hN s).val ≤ (unitIdx N hN t).val ∧
        (unitIdx N hN t).val ≤ (unitIdx N hN s).val + 1 := by
  refine ⟨?_, ?_⟩
  · refine min_le_min le_rfl (Nat.floor_mono ?_)
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N)
  · by_cases hs : (unitIdx N hN s).val = N - 1
    · rw [hs]
      exact le_trans (min_le_left _ _) (Nat.le_succ _)
    · have hfl_lt : ⌊(N : ℝ) * s⌋₊ < N - 1 := by
        dsimp only [unitIdx] at hs
        have hle := min_le_left (N - 1) ⌊(N : ℝ) * s⌋₊
        have hlt : min (N - 1) ⌊(N : ℝ) * s⌋₊ < N - 1 := lt_of_le_of_ne hle hs
        rcases min_cases (N - 1) ⌊(N : ℝ) * s⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · omega
      have hs_eq : (unitIdx N hN s).val = ⌊(N : ℝ) * s⌋₊ := min_eq_right hfl_lt.le
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hNt_lt : (N : ℝ) * t < (⌊(N : ℝ) * s⌋₊ : ℝ) + 2 := by
        have h1 : (N : ℝ) * s < (⌊(N : ℝ) * s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (N : ℝ) * ((t : ℝ) - (s : ℝ)) < 1 := by
          calc (N : ℝ) * ((t : ℝ) - (s : ℝ)) < (N : ℝ) * (1 / (N : ℝ)) :=
                mul_lt_mul_of_pos_left hdiff hNpos
            _ = 1 := mul_one_div_cancel hNpos.ne'
        linarith
      have hfl_t : ⌊(N : ℝ) * t⌋₊ < ⌊(N : ℝ) * s⌋₊ + 2 := by
        refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) t.property.1)).mpr ?_
        push_cast
        exact hNt_lt
      calc (unitIdx N hN t).val ≤ ⌊(N : ℝ) * t⌋₊ := min_le_right _ _
        _ ≤ ⌊(N : ℝ) * s⌋₊ + 1 := by omega
        _ = (unitIdx N hN s).val + 1 := by rw [hs_eq]

/-- **Moore's Theorem**: every open connected subset of a complete, locally connected metric space
is path-connected. -/
theorem isPathConnected_of_isOpen_isConnected_of_complete
    {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyConnectedSpace X]
    {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W) : IsPathConnected W := by
  obtain ⟨a, haW⟩ := hWc.nonempty
  refine ⟨a, haW, fun b hbW ↦ ?_⟩
  obtain ⟨U₀, hU₀o, hU₀c, haU₀, hbU₀, hU₀cl⟩ :=
    exists_isOpen_isConnected_closure_subset hWo hWc haW hbW
  let stage := stageSeq hU₀o hU₀c haU₀ hbU₀
  let idx : (k : ℕ) → unitInterval → Fin (stage k).N :=
    fun k t ↦ unitIdx (stage k).N (stage k).hN t
  let f : ℕ → unitInterval → X := fun k t ↦ (stage k).p (idx k t).castSucc
  have hf_mem : ∀ k t, f k t ∈ (stage k).V (idx k t) :=
    fun k t ↦ ((stage k).hV (idx k t)).2.2.2.2.1
  have hnest_step : ∀ k t, (stage (k + 1)).V (idx (k + 1) t) ⊆ (stage k).V (idx k t) := by
    intro k t
    let step := refineMeshStage (stage k) (half_pow_pos (k + 1))
    have hsub := step.hV_sub (idx (k + 1) t)
    have hdiv : (idx (k + 1) t).val / step.M = (idx k t).val := by
      dsimp only [idx]
      have hNeq : (stage (k + 1)).N = (stage k).N * step.M := step.hN_eq
      have hidx_eq : (unitIdx (stage (k + 1)).N (stage (k + 1)).hN t).val =
          (unitIdx ((stage k).N * step.M) (Nat.mul_pos (stage k).hN step.hM) t).val := by
        simp only [unitIdx, hNeq]
      rw [hidx_eq]
      exact unitIdx_mul_div (stage k).hN step.hM t
    have hfin : (⟨(idx (k + 1) t).val / step.M,
        Nat.div_lt_of_lt_mul (mul_comm (stage k).N step.M ▸ step.hN_eq ▸ (idx (k + 1) t).isLt)⟩ :
        Fin (stage k).N) = idx k t :=
      Fin.ext hdiv
    rw [hfin] at hsub
    exact hsub
  have hnest : ∀ k m t, k ≤ m → f m t ∈ (stage k).V (idx k t) := by
    intro k m t hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    have hVsub : (stage (k + d)).V (idx (k + d) t) ⊆ (stage k).V (idx k t) := by
      induction d with
      | zero => exact Subset.rfl
      | succ d ih => exact (hnest_step (k + d) t).trans ih
    exact hVsub (hf_mem (k + d) t)
  have hconv : ∀ t : unitInterval,
      ∃ x : X, Filter.Tendsto (fun k ↦ f k t) Filter.atTop (nhds x) := by
    intro t
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hmV := hnest K m t hm
    have hnV := hnest K n t hn
    exact lt_of_le_of_lt (((stage K).hV (idx K t)).2.2.2.1 _ hmV _ hnV)
      (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K)) hK)
  let γFun : unitInterval → X := fun t ↦ Classical.choose (hconv t)
  have hlim : ∀ t : unitInterval, Filter.Tendsto (fun k ↦ f k t) Filter.atTop (nhds (γFun t)) :=
    fun t ↦ Classical.choose_spec (hconv t)
  have h0 : γFun 0 = a := by
    have hf0 : ∀ k, f k 0 = a := fun k ↦ by
      dsimp only [f, idx]
      have h0_cast : (⟨0, (stage k).hN⟩ : Fin (stage k).N).castSucc = 0 := rfl
      rw [unitIdx_zero, h0_cast, (stage k).hp0]
    exact tendsto_nhds_unique (hlim 0) (by simp [hf0])
  have h1 : γFun 1 = b := by
    have hdist1 : ∀ k, dist (f k 1) b ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      have hk1 : f k 1 ∈ (stage k).V (idx k 1) := hf_mem k 1
      have hidx1 : idx k 1 = ⟨(stage k).N - 1, Nat.sub_lt (stage k).hN zero_lt_one⟩ :=
        unitIdx_one (stage k).hN
      have hbV : b ∈ (stage k).V (idx k 1) := by
        have hsucc : (⟨(stage k).N - 1, Nat.sub_lt (stage k).hN zero_lt_one⟩ :
            Fin (stage k).N).succ = Fin.last (stage k).N := by
          ext
          simp only [Fin.val_succ, Fin.val_last]
          have := (stage k).hN
          omega
        have hp_mem : (stage k).p (Fin.last (stage k).N) ∈ (stage k).V (idx k 1) := by
          rw [hidx1, ← hsucc]
          exact ((stage k).hV _).2.2.2.2.2
        rwa [(stage k).hpN] at hp_mem
      exact ((stage k).hV (idx k 1)).2.2.2.1 _ hk1 _ hbV
    have htend0 : Filter.Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have htendb : Filter.Tendsto (fun k ↦ f k 1) Filter.atTop (nhds b) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) hdist1 htend0)
    exact tendsto_nhds_unique (hlim 1) htendb
  have hmemW : ∀ t : unitInterval, γFun t ∈ W := fun t ↦
    hU₀cl (mem_closure_of_tendsto (hlim t) (Filter.Eventually.of_forall fun k ↦
      ((stage k).hV (idx k t)).2.2.1 (hf_mem k t)))
  have hcont : Continuous γFun := by
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let δ : ℝ := 1 / ((stage k).N : ℝ)
    have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr (stage k).hN)
    refine ⟨δ, hδ, fun t hts ↦ ?_⟩
    have hdist_le : ∀ m ≥ k, dist (f m t) (f m s) ≤ (1 / 2 : ℝ) ^ k := by
      intro m hm
      have hadj : ∀ u v : unitInterval, (u : ℝ) ≤ (v : ℝ) → (v : ℝ) - (u : ℝ) < δ →
          dist (f m u) (f m v) ≤ (1 / 2) ^ k := by
        intro u v huv hvud
        obtain ⟨hle, hadj1⟩ := unitIdx_adj (stage k).hN huv hvud
        change (idx k u).val ≤ (idx k v).val at hle
        change (idx k v).val ≤ (idx k u).val + 1 at hadj1
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hidx_eq : idx k u = idx k v := Fin.ext heq
          have huV := hnest k m u hm
          have hvV := hnest k m v hm
          rw [hidx_eq] at huV
          calc dist (f m u) (f m v) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
                ((stage k).hV (idx k v)).2.2.2.1 _ huV _ hvV
            _ ≤ (1 / 2 : ℝ) ^ k :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
        · have hlt_val : (idx k u).val < (idx k v).val := hlt
          have hsucc_eq : (idx k v).val = (idx k u).val + 1 := by omega
          let z : X := (stage k).p (idx k u).succ
          have hz_u : z ∈ (stage k).V (idx k u) := ((stage k).hV (idx k u)).2.2.2.2.2
          have hz_v : z ∈ (stage k).V (idx k v) := by
            have hcast : (idx k u).succ = (idx k v).castSucc := Fin.ext hsucc_eq.symm
            dsimp only [z]
            rw [hcast]
            exact ((stage k).hV (idx k v)).2.2.2.2.1
          have huV := hnest k m u hm
          have hvV := hnest k m v hm
          calc dist (f m u) (f m v) ≤ dist (f m u) z + dist z (f m v) := dist_triangle _ _ _
            _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) :=
                add_le_add (((stage k).hV (idx k u)).2.2.2.1 _ huV _ hz_u)
                  (((stage k).hV (idx k v)).2.2.2.1 _ hz_v _ hvV)
            _ = (1 / 2 : ℝ) ^ k := by ring
      rcases le_total (s : ℝ) (t : ℝ) with hst | hts_le
      · rw [dist_comm]
        have hsub : (t : ℝ) - (s : ℝ) < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hts
          exact hts
        exact hadj s t hst hsub
      · have hsub : (s : ℝ) - (t : ℝ) < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts_le)]
            at hts
          exact hts
        exact hadj t s hts_le hsub
    have hlim_dist : Filter.Tendsto (fun m ↦ dist (f m t) (f m s)) Filter.atTop
        (nhds (dist (γFun t) (γFun s))) := (hlim t).dist (hlim s)
    have hle_lim : dist (γFun t) (γFun s) ≤ (1 / 2 : ℝ) ^ k :=
      le_of_tendsto hlim_dist (Filter.eventually_atTop.mpr ⟨k, hdist_le⟩)
    exact lt_of_le_of_lt hle_lim hk
  exact ⟨⟨⟨γFun, hcont⟩, h0, h1⟩, hmemW⟩

/-- **Moore–Mazurkiewicz Theorem** (compact metrizable form): every open connected subset of a
compact, locally connected metrizable space is path-connected. -/
theorem isPathConnected_of_isOpen_isConnected
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [LocallyConnectedSpace X] {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W) :
    IsPathConnected W := by
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : CompleteSpace X := @complete_of_compact X m.toUniformSpace ‹CompactSpace X›
  exact @isPathConnected_of_isOpen_isConnected_of_complete X m
    (@complete_of_compact X m.toUniformSpace ‹CompactSpace X›)
    ‹LocallyConnectedSpace X› W hWo hWc

/-- **Moore–Mazurkiewicz Theorem** (embedded arc form): any two distinct points in an open
connected subset of a compact, locally connected metrizable space are joined by an embedded arc
contained in that subset. -/
theorem exists_isArcBetween_of_isOpen_isConnected
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [LocallyConnectedSpace X] {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ A ⊆ W, TopologicalSpace.IsArcBetween A x y := by
  have hWpc := isPathConnected_of_isOpen_isConnected hWo hWc
  obtain ⟨α, hα_inj, hα_sub⟩ := hWpc.exists_injective_path hx hy hxy
  exact ⟨range α, hα_sub, α, (α.continuous.isClosedEmbedding hα_inj).isEmbedding,
    rfl, α.source, α.target⟩

end LocallyConnectedSpace

end MooreTheorem

section PeanoContinuumTheorems

namespace TopologicalSpace

/-- Every Peano continuum is path-connected. -/
theorem IsPeanoContinuum.pathConnectedSpace {X : Type*} [TopologicalSpace X]
    (hX : IsPeanoContinuum X) : PathConnectedSpace X := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.locallyConnectedSpace
  have := hX.metrizableSpace
  exact pathConnectedSpace_iff_univ.mpr
    (LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected isOpen_univ isConnected_univ)

/-- Every open connected subset of a Peano continuum is path-connected. -/
theorem IsPeanoContinuum.isPathConnected_of_isOpen_isConnected {X : Type*} [TopologicalSpace X]
    (hX : IsPeanoContinuum X) {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W) :
    IsPathConnected W := by
  have := hX.compactSpace
  have := hX.locallyConnectedSpace
  have := hX.metrizableSpace
  exact LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected hWo hWc

/-- Any two distinct points in an open connected subset of a Peano continuum are joined by an
embedded arc contained in that subset. -/
theorem IsPeanoContinuum.exists_isArcBetween_of_isOpen_isConnected
    {X : Type*} [TopologicalSpace X] (hX : IsPeanoContinuum X)
    {W : Set X} (hWo : IsOpen W) (hWc : IsConnected W)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ A ⊆ W, IsArcBetween A x y := by
  have := hX.compactSpace
  have := hX.locallyConnectedSpace
  have := hX.metrizableSpace
  exact LocallyConnectedSpace.exists_isArcBetween_of_isOpen_isConnected hWo hWc hx hy hxy

/-- Any two distinct points of a Peano continuum are joined by an embedded arc. -/
theorem IsPeanoContinuum.exists_isArcBetween
    {X : Type*} [TopologicalSpace X] (hX : IsPeanoContinuum X)
    {x y : X} (hxy : x ≠ y) :
    ∃ A : Set X, IsArcBetween A x y := by
  have := hX.connectedSpace
  obtain ⟨A, -, hA⟩ := hX.exists_isArcBetween_of_isOpen_isConnected
    isOpen_univ isConnected_univ (mem_univ x) (mem_univ y) hxy
  exact ⟨A, hA⟩

end TopologicalSpace

end PeanoContinuumTheorems

section Witnesses

namespace TopologicalSpace

/-- Positive witness: the open interval $(0, 1) \subseteq \mathbb{R}$ is path-connected via
Moore's theorem in the complete locally connected metric space $\mathbb{R}$. -/
theorem isPathConnected_Ioo_real : IsPathConnected (Ioo (0 : ℝ) 1) :=
  LocallyConnectedSpace.isPathConnected_of_isOpen_isConnected_of_complete
    isOpen_Ioo (isConnected_Ioo zero_lt_one)

/-- Positive witness: the distinct points $1$ and $-1$ on $S^1$ are joined by an embedded arc. -/
theorem exists_isArcBetween_circle :
    ∃ A : Set Circle, IsArcBetween A (1 : Circle) (-1 : Circle) := by
  refine isPeanoContinuum_circle.exists_isArcBetween fun h ↦ ?_
  have hre : ((1 : Circle) : ℂ).re = ((-1 : Circle) : ℂ).re :=
    congrArg (fun z : Circle ↦ (z : ℂ).re) h
  norm_num at hre

/-- Sharpness witness: the disconnected open subset $(-\infty, 0) \cup (0, \infty) \subseteq
\mathbb{R}$ is not path-connected, showing connectedness cannot be dropped in Moore's theorem. -/
theorem not_isPathConnected_Iio_union_Ioi_real :
    ¬ IsPathConnected (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) := by
  intro hpc
  have hconn : IsConnected (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) := hpc.isConnected
  have hsep := hconn.isPreconnected (Iio (0 : ℝ)) (Ioi (0 : ℝ)) isOpen_Iio isOpen_Ioi
    (fun _ hx ↦ hx) ⟨-1, Or.inl (by norm_num), by norm_num⟩
    ⟨1, Or.inr (by norm_num), by norm_num⟩
  obtain ⟨x, _, hx1, hx2⟩ := hsep
  linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]

private def topologistSineSet : Set (ℝ × ℝ) :=
  {p | (p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1) ∨
    (p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (Real.pi / p.1))}

private lemma topologistSine_limit_mem_closure :
    {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1} ⊆
      closure {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (Real.pi / p.1)} := by
  rintro ⟨x, y⟩ ⟨rfl, hy1, hy2⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  set θ : ℝ := Real.arcsin y
  have hθ_lo : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin y
  have hpi : 0 < Real.pi := Real.pi_pos
  set d : ℝ := 2 * ((N : ℝ) + 1) + θ / Real.pi
  have h1 : -(1 / 2 : ℝ) ≤ θ / Real.pi := by rw [le_div_iff₀ hpi]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd_gt1 : 1 < d := by linarith
  have hd_gt_inv : 1 / ε < d := by linarith
  have hd_pos : 0 < d := by linarith
  refine ⟨(1 / d, Real.sin (Real.pi / (1 / d))),
    ⟨⟨by positivity, (div_le_one hd_pos).mpr hd_gt1.le⟩, rfl⟩, ?_⟩
  have hsin : Real.sin (Real.pi / (1 / d)) = y := by
    have harg : Real.pi / (1 / d) = θ + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [one_div, div_inv_eq_mul]
      push_cast
      have hpi_ne : Real.pi ≠ 0 := hpi.ne'
      dsimp only [d]
      field_simp [hpi_ne]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy1 hy2]
  rw [hsin, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos (one_div_pos.mpr hd_pos)]
  exact (div_lt_iff₀ hd_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd_gt_inv)

private lemma isCompact_topologistSineSet : IsCompact topologistSineSet := by
  have hbox : topologistSineSet ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨⟨hx0, hx1⟩, hsin⟩)
    · exact ⟨⟨le_rfl, zero_le_one⟩, hy⟩
    · dsimp at hx0 hx1 hsin
      rw [hsin]
      exact ⟨⟨hx0.le, hx1⟩, Real.neg_one_le_sin _, Real.sin_le_one _⟩
  refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_ hbox
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, y⟩ hxy
  have hxyBox : (x, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr hbox hxy
  rcases eq_or_lt_of_le hxyBox.1.1 with rfl | hx_pos
  · exact Or.inl ⟨rfl, hxyBox.2⟩
  · refine Or.inr ⟨⟨hx_pos, hxyBox.1.2⟩, ?_⟩
    have hSinCont : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 - Real.sin (Real.pi / p.1)) (x, y) :=
      continuousAt_snd.sub
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_fst hx_pos.ne'))
    have hMemSine : (x, y) ∈ closure {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ∧
        p.2 = Real.sin (Real.pi / p.1)} := by
      rw [mem_closure_iff] at hxy ⊢
      intro U hU hxyU
      have hU' : IsOpen (U ∩ (Ioi (0 : ℝ) ×ˢ univ)) := hU.inter (isOpen_Ioi.prod isOpen_univ)
      obtain ⟨q, ⟨hqU, hq0, _⟩, hq⟩ := hxy _ hU' ⟨hxyU, hx_pos, trivial⟩
      rcases hq with ⟨hq0', _⟩ | hqS
      · exact absurd hq0' (ne_of_gt hq0)
      · exact ⟨q, hqU, hqS⟩
    have hZero : y - Real.sin (Real.pi / x) = 0 := by
      by_contra hne
      have hmem : (fun p : ℝ × ℝ ↦ p.2 - Real.sin (Real.pi / p.1)) ⁻¹' {0}ᶜ ∈ nhds (x, y) :=
        hSinCont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne)
      obtain ⟨q, hq_ne, _, hq_sin⟩ := mem_closure_iff_nhds.mp hMemSine _ hmem
      exact hq_ne (sub_eq_zero.mpr hq_sin)
    exact sub_eq_zero.mp hZero

private lemma isConnected_topologistSineSet : IsConnected topologistSineSet := by
  let sinePart : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (Real.pi / p.1)}
  have hImg : (fun x : ℝ ↦ (x, Real.sin (Real.pi / x))) '' Ioc (0 : ℝ) 1 = sinePart := by
    ext ⟨x, y⟩
    simp only [sinePart, mem_image, mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun ⟨t, ht, htx, hty⟩ ↦ ⟨htx ▸ ht, hty.symm.trans (by rw [htx])⟩,
      fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, hy.symm⟩⟩
  have hCont : ContinuousOn (fun x : ℝ ↦ (x, Real.sin (Real.pi / x))) (Ioc (0 : ℝ) 1) :=
    continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx.1))
  have hSineConn : IsConnected sinePart := by
    rw [← hImg]
    exact (isConnected_Ioc zero_lt_one).image _ hCont
  have hsub : sinePart ⊆ topologistSineSet := fun _ hp ↦ Or.inr hp
  have hsub_cl : topologistSineSet ⊆ closure sinePart := by
    rintro p (hp | hp)
    · exact topologistSine_limit_mem_closure hp
    · exact subset_closure hp
  exact hSineConn.subset_closure hsub hsub_cl

/-- Sharpness witness: the closed topologist's sine curve is compact, connected, and metrizable,
yet not path-connected, showing `LocallyConnectedSpace` cannot be dropped in Moore–Mazurkiewicz.
-/
theorem exists_compact_connected_metrizable_not_pathConnected :
    ∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ MetrizableSpace X ∧ ¬ PathConnectedSpace X := by
  refine ⟨topologistSineSet, inferInstance,
    isCompact_iff_compactSpace.mp isCompact_topologistSineSet,
    isConnected_iff_connectedSpace.mp isConnected_topologistSineSet, inferInstance, fun hpc ↦ ?_⟩
  let p₀ : topologistSineSet := ⟨(0, 0), Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩
  let p₁ : topologistSineSet := ⟨(1, 0), Or.inr ⟨⟨zero_lt_one, le_rfl⟩, by simp [Real.sin_pi]⟩⟩
  obtain ⟨γ⟩ := hpc.joined p₀ p₁
  let f : unitInterval → ℝ := fun t ↦ (γ t).val.1
  let g : unitInterval → ℝ := fun t ↦ (γ t).val.2
  have hf_cont : Continuous f :=
    continuous_fst.comp (continuous_subtypeVal.comp γ.continuous)
  have hg_cont : Continuous g :=
    continuous_snd.comp (continuous_subtypeVal.comp γ.continuous)
  let K : Set unitInterval := f ⁻¹' {0}
  have hK_closed : IsClosed K := isClosed_singleton.preimage hf_cont
  have hK_ne : K.Nonempty := ⟨0, show f 0 = 0 by simp [f, p₀]⟩
  obtain ⟨t₀, ht₀K, ht₀_max⟩ := hK_closed.isCompact.exists_isGreatest hK_ne
  have ht₀_val : f t₀ = 0 := ht₀K
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne t₀.property.2 fun h1 ↦ by
    have h1K : (1 : unitInterval) ∈ K := h1 ▸ ht₀K
    have hf1 : f 1 = 1 := by simp [f, p₁]
    have h01 : (1 : ℝ) = 0 := hf1.symm.trans h1K
    norm_num at h01
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hg_cont t₀ (1 / 2) (by norm_num)
  let m : ℝ := min 1 ((t₀ : ℝ) + δ / 2)
  have hm_gt : (t₀ : ℝ) < m := lt_min ht₀_lt_one (by linarith)
  have hm_mem : m ∈ unitInterval := ⟨t₀.property.1.trans hm_gt.le, min_le_left _ _⟩
  let t₁ : unitInterval := ⟨m, hm_mem⟩
  have ht₀_lt_t₁ : t₀ < t₁ := hm_gt
  have hft₁_pos : 0 < f t₁ := by
    rcases (γ t₁).property with ⟨h0, _⟩ | ⟨⟨hpos, _⟩, _⟩
    · exact absurd (ht₀_max h0) ht₀_lt_t₁.not_ge
    · exact hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / f t₁)
  let x₁ : ℝ := 1 / (2 * (n : ℝ) + 1 / 2)
  let x₂ : ℝ := 1 / (2 * (n : ℝ) + 3 / 2)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd₁_pos : 0 < 2 * (n : ℝ) + 1 / 2 := by linarith
  have hd₂_pos : 0 < 2 * (n : ℝ) + 3 / 2 := by linarith
  have hx₁_pos : 0 < x₁ := one_div_pos.mpr hd₁_pos
  have hx₂_pos : 0 < x₂ := one_div_pos.mpr hd₂_pos
  have hn2 : 1 / f t₁ < 2 * (n : ℝ) + 1 / 2 := by linarith
  have hx₁_lt : x₁ < f t₁ := (div_lt_iff₀ hd₁_pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hft₁_pos).mp hn2)
  have hx₂_lt : x₂ < f t₁ := lt_trans (one_div_lt_one_div_of_lt hd₁_pos (by linarith)) hx₁_lt
  have hIVT₁ := intermediate_value_Icc ht₀_lt_t₁.le hf_cont.continuousOn
    ⟨ht₀_val.symm ▸ hx₁_pos.le, hx₁_lt.le⟩
  have hIVT₂ := intermediate_value_Icc ht₀_lt_t₁.le hf_cont.continuousOn
    ⟨ht₀_val.symm ▸ hx₂_pos.le, hx₂_lt.le⟩
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := hIVT₁
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := hIVT₂
  have hgs_near : ∀ s ∈ Icc t₀ t₁, |g s - g t₀| < 1 / 2 := by
    intro s hs
    have hdist_st₀ : dist s t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (t₀ : ℝ) ≤ s from hs.1))]
      have hst₁ : (s : ℝ) ≤ t₁ := hs.2
      have ht₁_le : (t₁ : ℝ) ≤ (t₀ : ℝ) + δ / 2 := min_le_right _ _
      linarith
    simpa [Real.dist_eq] using hδ s hdist_st₀
  have hg₁ : g s₁ = 1 := by
    rcases (γ s₁).property with ⟨h0, _⟩ | ⟨_, hsin⟩
    · have : f s₁ = 0 := h0
      linarith [hs₁_eq, hx₁_pos]
    · have hfx : (γ s₁).val.1 = x₁ := hs₁_eq
      change g s₁ = Real.sin (Real.pi / (γ s₁).val.1) at hsin
      rw [hsin, hfx]
      have harg : Real.pi / x₁ = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
        dsimp only [x₁]
        rw [one_div, div_inv_eq_mul]
        ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hg₂ : g s₂ = -1 := by
    rcases (γ s₂).property with ⟨h0, _⟩ | ⟨_, hsin⟩
    · have : f s₂ = 0 := h0
      linarith [hs₂_eq, hx₂_pos]
    · have hfx : (γ s₂).val.1 = x₂ := hs₂_eq
      change g s₂ = Real.sin (Real.pi / (γ s₂).val.1) at hsin
      rw [hsin, hfx]
      have harg : Real.pi / x₂ = (3 * Real.pi / 2) + (n : ℝ) * (2 * Real.pi) := by
        dsimp only [x₂]
        rw [one_div, div_inv_eq_mul]
        ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
      have h32 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h32, Real.sin_add_pi, Real.sin_pi_div_two]
  have h1 := hgs_near s₁ hs₁_mem
  have h2 := hgs_near s₂ hs₂_mem
  rw [hg₁] at h1
  rw [hg₂] at h2
  have htri : (2 : ℝ) ≤ |(1 : ℝ) - g t₀| + |(-1 : ℝ) - g t₀| := by
    have h2eq : (2 : ℝ) = |((1 : ℝ) - g t₀) - ((-1 : ℝ) - g t₀)| := by
      have hsub : ((1 : ℝ) - g t₀) - ((-1 : ℝ) - g t₀) = 2 := by ring
      rw [hsub, abs_of_pos zero_lt_two]
    rw [h2eq]
    exact abs_sub _ _
  linarith

end TopologicalSpace

end Witnesses
