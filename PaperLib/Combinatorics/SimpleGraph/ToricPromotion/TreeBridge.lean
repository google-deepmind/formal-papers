module

public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.Basic
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Toric Promotion on Trees and Tree-Bridged Graphs

This module proves Seekamp's tree-bridge return lemma, the Adams--Defant--Striker tree-edge
return lemma, and Defant's tree theorem for toric promotion on finite trees:

1. **Tree-bridge return (`SimpleGraph.toricPromotion_bridgeJoin_tree_return`)**: on a bridge join
   `bridgeJoin S T s₀ p₀` where `T` is a finite tree of order `m` and `S` has order `ν`
   (`N = ν + m`), if the coin moves from `.inl s₀` to `.inr p₀` at time `t`, then it returns
   across the bridge from `.inr p₀` to `.inl s₀` for the first time at `t + m * (N - 1)`, stays
   in `Sum.inr` throughout `[t + 1, t + m * (N - 1)]`, visits every ordered pair `(.inr w, y)`
   (`w : V_T`, `y ≠ .inr w`) uniquely during `[t + 1, t + m * (N - 1)]`, and arrives at time
   `t + m * (N - 1) + 1` at `ToricState.cyc^[ν]` (equivalently inverse `cyc^[m]`, recorded in
   `SimpleGraph.toricPromotion_bridgeJoin_tree_return_cyc_card`) of the swapped-and-advanced state.
2. **Tree-edge return (`SimpleGraph.IsTree.toricPromotion_edge_return`)**: for any edge `u ~ v` of
   a finite tree `T` of order `m`, when the coin moves from `u` to `v` at time `t`, it first
   crosses back `v → u` at `t + η * (m - 1)` where `η = (T.edgeSide v u).card`, stays on
   `T.edgeSide v u`, visits every pair `(a, b)` with `a ∈ T.edgeSide v u` and `a ≠ b` uniquely,
   and finishes one step later at `ToricState.cyc^[(T.edgeSide u v).card]` of the swapped-and-
   advanced state (and its `cyc^[η]` companion `IsTree.toricPromotion_edge_return_cyc_card`).
3. **Defant's tree theorem (`SimpleGraph.IsTree.toricOrbitLength_eq`)**: on any finite tree `T`,
   every toric state has minimal period `1` when `Fintype.card V = 1` and
   `Fintype.card V * (Fintype.card V - 1)` when `2 ≤ Fintype.card V`
   (`SimpleGraph.IsTree.toricOrbitLength_eq_of_two_le`).

## Main declarations

- `SimpleGraph.toricPromotion_bridgeJoin_tree_return`
- `SimpleGraph.toricPromotion_bridgeJoin_tree_return_cyc_card`
- `SimpleGraph.IsTree.toricPromotion_edge_return`
- `SimpleGraph.IsTree.toricPromotion_edge_return_cyc_card`
- `SimpleGraph.IsTree.toricOrbitLength_eq`
- `SimpleGraph.IsTree.toricOrbitLength_eq_of_two_le`

## References

* Kerry Seekamp, *Orbits of toric promotion on bridge sums*, arXiv:2512.00692 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Private Transport, Rotation, and Final-State Helpers -/

section Helpers

private lemma fin_val_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ((1 : Fin N) : ℕ) = 1 :=
  Nat.mod_eq_of_lt hN

private lemma iso_toricPromotion_iterate {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (s : ToricState V) (k : ℕ) :
    H.toricPromotion^[k] (s.mapEquiv e.toEquiv) = (G.toricPromotion^[k] s).mapEquiv e.toEquiv := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e.toricPromotion_mapEquiv, ih]

private lemma movesTo_mapEquiv_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : ToricState V) (u v : V) :
    (s.mapEquiv e.toEquiv).MovesTo H (e u) (e v) ↔ s.MovesTo G u v := by
  simp [ToricState.movesTo_iff, e.map_rel_iff]

private lemma mapEquiv_advanceLabel {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (s : ToricState V) : s.advanceLabel.mapEquiv e = (s.mapEquiv e).advanceLabel := by
  apply ToricState.ext
  · ext w; rfl
  · rw [ToricState.mapEquiv_label, ToricState.advanceLabel_label, ToricState.advanceLabel_label,
      ← ToricState.cyc_label, ← ToricState.cyc_label, ← ToricState.mapEquiv_label,
      ToricState.mapEquiv_cyc]

private lemma mapEquiv_cyc_iterate {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (s : ToricState V) (d : ℕ) :
    (ToricState.cyc^[d] s).mapEquiv e = ToricState.cyc^[d] (s.mapEquiv e) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ToricState.mapEquiv_cyc]

private lemma swapVertices_nextLabel {V : Type*} [Fintype V] (s : ToricState V) (u v : V) :
    (s.swapVertices u v).nextLabel = s.nextLabel := by
  have := s.neZeroCard
  rw [ToricState.nextLabel_eq_add_one, ToricState.nextLabel_eq_add_one,
    ToricState.swapVertices_label]

private lemma swapVertices_advanceLabel {V : Type*} [Fintype V] (s : ToricState V) (u v : V) :
    (s.swapVertices u v).advanceLabel = s.advanceLabel.swapVertices u v := by
  apply ToricState.ext
  · simp [ToricState.advanceLabel_def, ToricState.swapVertices_def]
  · simp [ToricState.advanceLabel_label, ToricState.swapVertices_label, swapVertices_nextLabel]

private lemma cyc_swapVertices {V : Type*} [Fintype V] (s : ToricState V) (u v : V) :
    (s.swapVertices u v).cyc = s.cyc.swapVertices u v := by
  have := s.neZeroCard; apply ToricState.ext
  · ext w; by_cases hwu : w = u
    · rw [hwu]; simp
    · by_cases hwv : w = v
      · rw [hwv]; simp
      · simp [ToricState.swapVertices_labeling_apply_of_ne _ hwu hwv]
  · simp

private lemma cyc_iterate_swapVertices {V : Type*} [Fintype V]
    (s : ToricState V) (u v : V) (d : ℕ) :
    (ToricState.cyc^[d] s).swapVertices u v = ToricState.cyc^[d] (s.swapVertices u v) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, cyc_swapVertices]

private lemma toricPromotion_iterate_label {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : ToricState V) (k : ℕ) :
    (G.toricPromotion^[k] s).label = (finRotate (Fintype.card V))^[k] s.label := by
  induction k generalizing s with
  | zero => rfl | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih, toricPromotion_label, ← s.finRotate_label]

private lemma finRotate_iterate_val {N : ℕ} [NeZero N] (i : Fin N) (k : ℕ) :
    ((finRotate N)^[k] i).val = (i.val + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_apply]
    rcases eq_or_ne N 1 with rfl | hne
    · have hi0 : i.val = 0 := by omega
      have hlt := ((finRotate 1)^[k] i + 1).isLt; omega
    · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
      rw [Fin.val_add, ih, fin_val_one hN2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma finRotate_iterate_eq_add {N : ℕ} [NeZero N] (i : Fin N) (k : ℕ) :
    (finRotate N)^[k] i = i + ⟨k % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  Fin.ext (by rw [finRotate_iterate_val, Fin.val_add, Nat.add_mod_mod])

private lemma finRotate_symm_iterate_zero {M : ℕ} [NeZero M] (j : ℕ) (hj : j < M) :
    ((finRotate M).symm)^[j] ⟨j, hj⟩ = 0 := by
  have hj_eq : (⟨j, hj⟩ : Fin M) = (finRotate M)^[j] 0 :=
    Fin.ext (by simpa [Nat.mod_eq_of_lt hj] using (finRotate_iterate_val (0 : Fin M) j).symm)
  rw [hj_eq]; clear hj_eq
  induction j with
  | zero => rfl
  | succ d ihd => rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      Equiv.symm_apply_apply, ihd (Nat.lt_of_succ_lt hj)]

private lemma cyc_iterate_labeling_sub_label {V : Type*} [Fintype V] (s : ToricState V) (d : ℕ)
    (v : V) : (ToricState.cyc^[d] s).labeling v - (ToricState.cyc^[d] s).label =
      s.labeling v - s.label := by
  have hnz : NeZero (Fintype.card V) := s.neZeroCard
  rw [ToricState.cyc_iterate_labeling_apply, ToricState.cyc_iterate_label,
    finRotate_iterate_eq_add, finRotate_iterate_eq_add, add_sub_add_right_eq_sub]

private lemma cyc_iterate_coin {V : Type*} [Fintype V] (s : ToricState V) (d : ℕ) :
    (ToricState.cyc^[d] s).coin = s.coin := by
  induction d generalizing s with
  | zero => rfl | succ d ih => rw [Function.iterate_succ_apply, ih, ToricState.cyc_coin]

private lemma iso_isTree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  obtain ⟨v₀⟩ := hG.connected.nonempty; have hne : Nonempty W := ⟨e v₀⟩
  refine ⟨⟨fun u v ↦ ?_⟩, isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_⟩
  · simpa [e.apply_symm_apply] using (hG.connected (e.symm u) (e.symm v)).map e.toHom
  · rw [isBridge_iff]; rintro ⟨p⟩
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic (e.symm.map_rel_iff.mpr huv)
    let f : H.deleteEdges {s(u, v)} →g G.deleteEdges {s(e.symm u, e.symm v)} :=
      ⟨fun a ↦ e.symm a, fun {a b} h ↦ by
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
        refine deleteEdges_adj.mpr ⟨e.symm.map_rel_iff.mpr h1, fun heq ↦ h2 ?_⟩
        simpa [e.apply_symm_apply] using congrArg (Sym2.map e) heq⟩
    exact isBridge_iff.mp hbr ⟨p.map f⟩

private lemma labeling_eq_label_iff_coin_eq {V : Type*} [Fintype V] (s : ToricState V) (v : V) :
    s.labeling v = s.label ↔ s.coin = v :=
  ⟨fun h ↦ s.labeling.injective (by rw [s.labeling_coin, h]), fun h ↦ by rw [← h, s.labeling_coin]⟩

private lemma labeling_eq_nextLabel_iff_nextCoin_eq {V : Type*} [Fintype V]
    (s : ToricState V) (v : V) : s.labeling v = s.nextLabel ↔ s.nextCoin = v :=
  ⟨fun h ↦ s.labeling.injective (by rw [s.labeling_nextCoin, h]),
    fun h ↦ by rw [← h, s.labeling_nextCoin]⟩

private lemma card_dvd_toricOrbitLength {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ToricState V) :
    Fintype.card V ∣ G.toricOrbitLength s := by
  have hnz : NeZero (Fintype.card V) := s.neZeroCard
  have hlbl := congrArg (fun x : ToricState V ↦ x.label.val) (G.iterate_toricOrbitLength s)
  rw [toricPromotion_iterate_label, finRotate_iterate_val] at hlbl
  have hcong : s.label.val + G.toricOrbitLength s ≡ s.label.val + 0 [MOD Fintype.card V] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt s.label.isLt] using hlbl
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' s.label.val hcong)

private def BridgeReturn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (B : Set V) (x : ToricState V) (t m ν : ℕ) : Prop :=
  (G.toricPromotion^[t + m * (Fintype.card V - 1)] x).MovesTo G v u ∧
  (∀ k, t < k → k < t + m * (Fintype.card V - 1) →
    ¬ (G.toricPromotion^[k] x).MovesTo G v u) ∧
  (∀ k, t + 1 ≤ k → k ≤ t + m * (Fintype.card V - 1) → (G.toricPromotion^[k] x).coin ∈ B) ∧
  (∀ a ∈ B, ∀ b : V, a ≠ b → ∃! k, t + 1 ≤ k ∧ k ≤ t + m * (Fintype.card V - 1) ∧
    (G.toricPromotion^[k] x).coin = a ∧ (G.toricPromotion^[k] x).nextCoin = b) ∧
  G.toricPromotion^[t + m * (Fintype.card V - 1) + 1] x =
    ToricState.cyc^[ν] (((G.toricPromotion^[t] x).swapVertices u v).advanceLabel)

private lemma bridgeReturn_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {u v : V} {B : Set V} {B' : Set W} (hB : e '' B = B')
    {x : ToricState V} {t m ν : ℕ} (h : BridgeReturn G u v B x t m ν) :
    BridgeReturn H (e u) (e v) B' (x.mapEquiv e.toEquiv) t m ν := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by rw [hcard, iso_toricPromotion_iterate, movesTo_mapEquiv_iff]; exact h1,
    fun k hk1 hk2 hmv ↦ by
      rw [hcard] at hk2; rw [iso_toricPromotion_iterate, movesTo_mapEquiv_iff] at hmv
      exact h2 k hk1 hk2 hmv,
    fun k hk1 hk2 ↦ by
      rw [hcard] at hk2; rw [iso_toricPromotion_iterate, ToricState.mapEquiv_coin, ← hB]
      exact ⟨_, h3 k hk1 hk2, rfl⟩,
    fun a ha b hab ↦ ?_,
    by rw [hcard, iso_toricPromotion_iterate, h5, mapEquiv_cyc_iterate, mapEquiv_advanceLabel,
      ToricState.mapEquiv_swapVertices, iso_toricPromotion_iterate]; rfl⟩
  rw [← hB] at ha; obtain ⟨w, hw, rfl⟩ := ha
  obtain ⟨k, hk, huniq⟩ := h4 w hw (e.symm b) (fun heq ↦ hab (by rw [heq, e.apply_symm_apply]))
  refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
  · dsimp only
    rw [hcard, iso_toricPromotion_iterate, ToricState.mapEquiv_coin, ToricState.mapEquiv_nextCoin]
    exact ⟨hk.1, hk.2.1, congrArg (fun z ↦ e z) hk.2.2.1,
      (congrArg (fun z ↦ e z) hk.2.2.2).trans (e.apply_symm_apply b)⟩
  · dsimp only at hk'
    rw [hcard, iso_toricPromotion_iterate, ToricState.mapEquiv_coin,
      ToricState.mapEquiv_nextCoin] at hk'
    exact huniq k' ⟨hk'.1, hk'.2.1, e.injective hk'.2.2.1,
      (e.symm_apply_apply _).symm.trans (congrArg e.symm hk'.2.2.2)⟩

private lemma bridgeReturn_shift {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} {B : Set V} {x : ToricState V} {t m ν : ℕ}
    (h : BridgeReturn G u v B (G.toricPromotion^[t] x) 0 m ν) :
    BridgeReturn G u v B x t m ν := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  simp only [zero_add, Function.iterate_zero_apply] at h1 h2 h3 h4 h5
  set L := m * (Fintype.card V - 1)
  have hit : ∀ r, G.toricPromotion^[t + r] x = G.toricPromotion^[r] (G.toricPromotion^[t] x) :=
    fun r ↦ by rw [Nat.add_comm t r, Function.iterate_add_apply]
  refine ⟨by rw [hit]; exact h1,
    fun k hk1 hk2 ↦ by rw [← show t + (k - t) = k by omega, hit]; exact h2 _ (by omega) (by omega),
    fun k hk1 hk2 ↦ by rw [← show t + (k - t) = k by omega, hit]; exact h3 _ (by omega) (by omega),
    fun a ha b hab ↦ ?_,
    by rw [show t + L + 1 = t + (L + 1) by omega, hit (L + 1)]; exact h5⟩
  obtain ⟨r, hr, huniq⟩ := h4 a ha b hab
  refine ⟨t + r, ⟨by omega, by omega, by rw [hit]; exact hr.2.2.1, by rw [hit]; exact hr.2.2.2⟩,
    fun k' hk' ↦ ?_⟩
  have hkt : t + (k' - t) = k' := by omega
  have hr' := huniq (k' - t) ⟨by omega, by omega,
    by rw [← hit, hkt]; exact hk'.2.2.1, by rw [← hit, hkt]; exact hk'.2.2.2⟩
  omega

private lemma stepDisp_eq_sum_range {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ToricState V) (k : ℕ) (v : V) :
    stepDisp G s k v = ∑ r ∈ Finset.range k, (G.toricPromotion^[r] s).stepDelta G v := by
  induction k with | zero => simp | succ k ih => rw [stepDisp_succ, Finset.sum_range_succ, ih]

private lemma sum_stepDelta_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ToricState V) : ∑ v : V, s.stepDelta G v = 0 := by
  rw [Finset.sum_congr rfl fun v _ ↦ ToricState.stepDelta_def G s v]
  by_cases hadj : G.Adj s.coin s.nextCoin <;> simp [hadj, Finset.sum_sub_distrib]

private lemma sum_stepDisp_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ToricState V) (k : ℕ) :
    ∑ v : V, stepDisp G s k v = 0 := by
  induction k with
  | zero => simp | succ k ih => simp [stepDisp_succ, Finset.sum_add_distrib, ih, sum_stepDelta_univ]

private lemma deltaPair_sum_inl_eval {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    [DecidableEq V_S] [DecidableEq V_T] (S : SimpleGraph V_S) (T : SimpleGraph V_T)
    (s₀ : V_S) (p₀ : V_T) [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (z : V_S ⊕ V_T) :
    (∑ w : V_T, ∑ u : V_S,
      (if (bridgeJoin S T s₀ p₀).Adj (.inr w) (.inl u) then (0 : ℤ)
       else (if z = .inr w then 1 else 0) - (if z = .inl u then 1 else 0))) =
      match z with
      | .inl u => if u = s₀ then 1 - (Fintype.card V_T : ℤ) else -(Fintype.card V_T : ℤ)
      | .inr w => if w = p₀ then (Fintype.card V_S : ℤ) - 1 else (Fintype.card V_S : ℤ) := by
  have hm : 1 ≤ Fintype.card V_T := Fintype.card_pos_iff.mpr ⟨p₀⟩
  have hν : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  rcases z with u₀ | w₀
  · have hin : ∀ w : V_T, (∑ u : V_S,
        if (bridgeJoin S T s₀ p₀).Adj (.inr w) (.inl u) then (0 : ℤ)
        else (if (Sum.inl u₀ : V_S ⊕ V_T) = .inr w then 1 else 0) -
          (if (Sum.inl u₀ : V_S ⊕ V_T) = .inl u then 1 else 0)) =
        if w = p₀ ∧ u₀ = s₀ then 0 else -1 := fun w ↦ by
      rw [Finset.sum_eq_single u₀]
      · by_cases hw : w = p₀ <;> by_cases hus : u₀ = s₀ <;>
          simp [bridgeJoin_adj_inr_inl, hw, hus]
      · intro u _ hu
        have hne' : u₀ ≠ u := hu.symm
        by_cases hadj : (bridgeJoin S T s₀ p₀).Adj (.inr w) (.inl u) <;> simp [hadj, hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hin]
    by_cases hus : u₀ = s₀
    · simp only [hus, and_true, ↓reduceIte]
      have hite : ∀ w : V_T, (if w = p₀ then (0 : ℤ) else -1) =
          (-1 : ℤ) - if w = p₀ then -1 else 0 := fun w ↦ by split_ifs <;> omega
      simp only [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]; omega
    · simp only [hus, and_false, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_neg_one]
  · rw [Finset.sum_comm]
    have hin : ∀ u : V_S, (∑ w : V_T,
        if (bridgeJoin S T s₀ p₀).Adj (.inr w) (.inl u) then (0 : ℤ)
        else (if (Sum.inr w₀ : V_S ⊕ V_T) = .inr w then 1 else 0) -
          (if (Sum.inr w₀ : V_S ⊕ V_T) = .inl u then 1 else 0)) =
        if w₀ = p₀ ∧ u = s₀ then 0 else 1 := fun u ↦ by
      rw [Finset.sum_eq_single w₀]
      · by_cases hwp : w₀ = p₀ <;> by_cases hus : u = s₀ <;>
          simp [bridgeJoin_adj_inr_inl, hwp, hus]
      · intro w _ hw
        have hne' : w₀ ≠ w := hw.symm
        by_cases hadj : (bridgeJoin S T s₀ p₀).Adj (.inr w) (.inl u) <;> simp [hadj, hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hin]
    by_cases hwp : w₀ = p₀
    · simp only [hwp, true_and, ↓reduceIte]
      have hite : ∀ u : V_S, (if u = s₀ then (0 : ℤ) else 1) =
          (1 : ℤ) - if u = s₀ then 1 else 0 := fun u ↦ by split_ifs <;> omega
      simp only [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]; omega
    · simp only [hwp, false_and, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]

private lemma treeReturn_final_state {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (x : ToricState (V_S ⊕ V_T))
    (hmove : x.MovesTo (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀))
    (hret : ((bridgeJoin S T s₀ p₀).toricPromotion^[Fintype.card V_T *
      (Fintype.card (V_S ⊕ V_T) - 1)] x).MovesTo (bridgeJoin S T s₀ p₀) (.inr p₀) (.inl s₀))
    (hstay : ∀ k, 1 ≤ k → k ≤ Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) →
      ∃ w : V_T, ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).coin = .inr w)
    (huniq : ∀ (w : V_T) (y : V_S ⊕ V_T), .inr w ≠ y →
      ∃! k, 1 ≤ k ∧ k ≤ Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).coin = .inr w ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).nextCoin = y) :
    (bridgeJoin S T s₀ p₀).toricPromotion^[Fintype.card V_T *
        (Fintype.card (V_S ⊕ V_T) - 1) + 1] x =
      ToricState.cyc^[Fintype.card V_S] ((x.swapVertices (.inl s₀) (.inr p₀)).advanceLabel) := by
  classical
  let G := bridgeJoin S T s₀ p₀; let m := Fintype.card V_T; let ν := Fintype.card V_S
  let N := Fintype.card (V_S ⊕ V_T); let L := m * (N - 1)
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨p₀⟩; have hν : 1 ≤ ν := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hN_eq : N = ν + m := Fintype.card_sum; have hN2 : 2 ≤ N := by omega
  have hnz : NeZero N := x.neZeroCard
  let rhs := ToricState.cyc^[ν] ((x.swapVertices (.inl s₀) (.inr p₀)).advanceLabel)
  have hlabel : (G.toricPromotion^[L + 1] x).label = rhs.label := by
    rw [toricPromotion_iterate_label]; apply Fin.ext; rw [finRotate_iterate_val]
    have hrhs_lbl : rhs.label.val = (x.label.val + (ν + 1)) % N := by
      simp only [rhs, ToricState.cyc_iterate_label, ToricState.advanceLabel_label,
        finRotate_iterate_val]
      rw [show ((x.swapVertices (.inl s₀) (.inr p₀)).nextLabel).val = (x.label.val + 1) % N from by
            rw [swapVertices_nextLabel, x.nextLabel_eq_add_one, Fin.val_add, fin_val_one hN2],
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 ν]
    rw [hrhs_lbl]
    have hcong : L + 1 + m ≡ ν + 1 + m [MOD N] := by
      have h1 : L + 1 + m = m * N + 1 := by
        dsimp [L]; calc m * (N - 1) + 1 + m = m * ((N - 1) + 1) + 1 := by ring
          _ = m * N + 1 := by rw [Nat.sub_add_cancel (by omega)]
      rw [h1, show ν + 1 + m = 1 * N + 1 by omega]; simp [Nat.ModEq]
    change (x.label.val + (L + 1)) % N = (x.label.val + (ν + 1)) % N
    simpa [Nat.ModEq, Nat.add_assoc] using
      Nat.ModEq.add_left x.label.val (Nat.ModEq.add_right_cancel' m hcong)
  have hstep0 : ∀ z, x.stepDelta G z = 0 := fun z ↦ by
    rcases hmove with ⟨hc, hn, hadj⟩; change G.Adj (.inl s₀) (.inr p₀) at hadj
    rw [ToricState.stepDelta_def, hc, hn]; simp [hadj]
  have hstepL : ∀ z, (G.toricPromotion^[L] x).stepDelta G z = 0 := fun z ↦ by
    rcases hret with ⟨hc, hn, hadj⟩; change G.Adj (.inr p₀) (.inl s₀) at hadj
    rw [ToricState.stepDelta_def, hc, hn]; simp [hadj]
  let deltaPair : (V_S ⊕ V_T) → V_T × (V_S ⊕ V_T) → ℤ := fun z p ↦
    if G.Adj (.inr p.1) p.2 then 0 else (if z = .inr p.1 then 1 else 0) - (if z = p.2 then 1 else 0)
  have hdisp_eq : ∀ z, stepDisp G x L z = ∑ w : V_T, ∑ u : V_S, deltaPair z (w, .inl u) := by
    intro z
    have hsum1 : stepDisp G x L z =
        ∑ r ∈ Finset.Icc 1 L, (G.toricPromotion^[r] x).stepDelta G z := by
      have hr : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [stepDisp_eq_sum_range]
      have hsplit := Finset.sum_range_succ (fun r ↦ (G.toricPromotion^[r] x).stepDelta G z) L
      rw [hr, Finset.sum_insert (by simp)] at hsplit
      simp only [Function.iterate_zero_apply, hstep0 z, hstepL z, add_zero, zero_add] at hsplit
      exact hsplit.symm
    let P : Finset (V_T × (V_S ⊕ V_T)) := Finset.univ.filter fun p ↦ .inr p.1 ≠ p.2
    let wOf : ∀ r, r ∈ Finset.Icc 1 L → V_T := fun r hr ↦
      Classical.choose (hstay r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2)
    have hwOf : ∀ r (hr : r ∈ Finset.Icc 1 L), (G.toricPromotion^[r] x).coin = .inr (wOf r hr) :=
      fun r hr ↦ Classical.choose_spec (hstay r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2)
    have hsum2 :
        ∑ r ∈ Finset.Icc 1 L, (G.toricPromotion^[r] x).stepDelta G z = ∑ p ∈ P, deltaPair z p := by
      refine Finset.sum_bij (fun r hr ↦ (wOf r hr, (G.toricPromotion^[r] x).nextCoin))
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun r hr ↦ ?_)
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ← hwOf r hr]
        exact (G.toricPromotion^[r] x).coin_ne_nextCoin hN2
      · have hfst : wOf r₁ hr₁ = wOf r₂ hr₂ := congrArg Prod.fst heq
        have hsnd : (G.toricPromotion^[r₁] x).nextCoin = (G.toricPromotion^[r₂] x).nextCoin :=
          congrArg Prod.snd heq
        have hne : (.inr (wOf r₁ hr₁) : V_S ⊕ V_T) ≠ (G.toricPromotion^[r₁] x).nextCoin := by
          rw [← hwOf r₁ hr₁]; exact (G.toricPromotion^[r₁] x).coin_ne_nextCoin hN2
        obtain ⟨k, -, huniq'⟩ := huniq _ _ hne
        exact (huniq' r₁
            ⟨(Finset.mem_Icc.mp hr₁).1, (Finset.mem_Icc.mp hr₁).2, hwOf r₁ hr₁, rfl⟩).trans
          (huniq' r₂ ⟨(Finset.mem_Icc.mp hr₂).1, (Finset.mem_Icc.mp hr₂).2,
            by rw [hwOf r₂ hr₂, ← hfst], hsnd.symm⟩).symm
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨r, hr, -⟩ := huniq p.1 p.2 hp
        have hmem : r ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hr.1, hr.2.1⟩
        exact ⟨r, hmem, Prod.ext (Sum.inr.inj ((hwOf r hmem).symm.trans hr.2.2.1)) hr.2.2.2⟩
      · rw [ToricState.stepDelta_def]; dsimp only [deltaPair]; rw [hwOf r hr]
    have hsum3 : ∑ p ∈ P, deltaPair z p = ∑ p : V_T × (V_S ⊕ V_T), deltaPair z p := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      simp [deltaPair, hp]
    have hsum4 : ∑ p : V_T × (V_S ⊕ V_T), deltaPair z p =
        (∑ w : V_T, ∑ u : V_S, deltaPair z (w, .inl u)) +
          ∑ w : V_T, ∑ w' : V_T, deltaPair z (w, .inr w') := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have hsymm : ∑ w : V_T, ∑ w' : V_T, deltaPair z (w, .inr w') = 0 := by
      set A := ∑ w : V_T, ∑ w' : V_T, deltaPair z (w, .inr w')
      have hneg : A = -A := calc
        A = ∑ w' : V_T, ∑ w : V_T, deltaPair z (w, .inr w') := Finset.sum_comm
        _ = ∑ w' : V_T, ∑ w : V_T, (-deltaPair z (w', .inr w)) := by
            refine Finset.sum_congr rfl fun w' _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [deltaPair, G, bridgeJoin_adj_inr_inr, T.adj_comm w w']; split_ifs <;> omega
        _ = -A := by simp [A, Finset.sum_neg_distrib]
      omega
    rw [hsum1, hsum2, hsum3, hsum4, hsymm, add_zero]
  apply ToricState.ext _ hlabel; ext z
  have hnext : (G.toricPromotion^[L + 1] x).labeling z = (G.toricPromotion^[L] x).labeling z := by
    rw [Function.iterate_succ_apply', hret.toricPromotion_eq, ToricState.advanceLabel_labeling]
  rw [hnext]; apply Int.natCast_inj.mp
  have hmod := cumDisp_mod_card_eq_labeling G x L z
  have hrhs : (rhs.labeling z).val =
      (((x.swapVertices (.inl s₀) (.inr p₀)).labeling z).val + ν) % Fintype.card (V_S ⊕ V_T) := by
    simp only [rhs, ToricState.cyc_iterate_labeling_apply, ToricState.advanceLabel_labeling,
      finRotate_iterate_val]
  rcases hmove with ⟨hc0, hn0, -⟩
  have hl_s0 : x.labeling (.inl s₀) = x.label := (labeling_eq_label_iff_coin_eq x _).mpr hc0
  have hl_p0 : x.labeling (.inr p₀) = x.nextLabel :=
    (labeling_eq_nextLabel_iff_nextCoin_eq x _).mpr hn0
  have hnl_mod : ((x.nextLabel.val : ℤ)) = ((x.label.val : ℤ) + 1) % (N : ℤ) := by
    rw [x.nextLabel_eq_add_one, Fin.val_add, fin_val_one hN2]; norm_cast
  have hz_N : (N : ℤ) = (ν : ℤ) + (m : ℤ) := by omega
  dsimp only [N, m, ν] at *
  rw [← hmod, hrhs, Int.natCast_emod, cumDisp_def, hdisp_eq, deltaPair_sum_inl_eval]
  rcases z with u | w₀
  · by_cases hus : u = s₀
    · rw [hus]; simp only [↓reduceIte, ToricState.swapVertices_labeling_apply_left, hl_s0, hl_p0,
        Nat.cast_add]
      conv_rhs => rw [hnl_mod, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      conv_lhs => rw [← Int.add_emod_right _ (Fintype.card (V_S ⊕ V_T) : ℤ)]
      congr 1; omega
    · simp only [hus, ↓reduceIte, Nat.cast_add]
      rw [ToricState.swapVertices_labeling_apply_of_ne _ (by simp [hus]) (by simp)]
      conv_lhs => rw [← Int.add_emod_right _ (Fintype.card (V_S ⊕ V_T) : ℤ)]
      congr 1; omega
  · by_cases hwp : w₀ = p₀
    · rw [hwp]; simp only [↓reduceIte, ToricState.swapVertices_labeling_apply_right, hl_s0, hl_p0,
        Nat.cast_add]
      conv_lhs => rw [hnl_mod, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; omega
    · simp only [hwp, ↓reduceIte, Nat.cast_add]
      rw [ToricState.swapVertices_labeling_apply_of_ne _ (by simp) (by simp [hwp])]

end Helpers

/-! ### 2. Macro-Step Decomposition and Strong Induction Core -/

section CoreInduction

private lemma strictly_mono_interval {f : ℕ → ℕ} (hf : ∀ r, f r < f (r + 1))
    {a b k : ℕ} (hab : a ≤ b) (hka : f a ≤ k) (hkb : k < f b) :
    ∃ r, a ≤ r ∧ r < b ∧ f r ≤ k ∧ k < f (r + 1) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0] at hka; exact absurd (lt_of_le_of_lt hka hkb) (lt_irrefl _)
  | succ b ih =>
    by_cases hlt : k < f b
    · have hab' : a ≤ b := by
        by_contra hgt; have ha : a = b + 1 := by omega
        rw [ha] at hka
        exact absurd (lt_of_lt_of_le (hf b) (le_trans hka (le_of_lt hlt))) (lt_irrefl _)
      obtain ⟨r, h1, h2, h3, h4⟩ := ih hab' hlt; exact ⟨r, h1, Nat.lt_succ_of_lt h2, h3, h4⟩
    · have hle : a ≤ b := by
        by_contra hgt; have ha : a = b + 1 := by omega
        rw [ha] at hka; exact absurd hkb (not_lt.mpr hka)
      exact ⟨b, hle, Nat.lt_succ_self b, not_lt.mp hlt, hkb⟩

private lemma pos_step_of_offset {V : Type*} [Fintype V] {c v : V} (hN2 : 2 ≤ Fintype.card V)
    {s s' : ToricState V} (hs_coin : s.coin = c) (hs_next : s.nextCoin = v)
    (hs'_coin : s'.coin = c) (hs'_v : (s'.labeling v - s'.label).val = Fintype.card V - 1)
    (hs'_other : ∀ u, u ≠ c → u ≠ v →
      (s'.labeling u - s'.label).val = (s.labeling u - s.label).val - 1) :
    let pos : ToricState V → V → Fin (Fintype.card V - 1) := fun t w ↦
      ⟨((t.labeling w - t.label).val - 1) % (Fintype.card V - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩
    ∀ u, u ≠ c → pos s' u = (finRotate (Fintype.card V - 1)).symm (pos s u) := by
  intro pos u huc
  have hnz : NeZero (Fintype.card V) := s.neZeroCard
  have hpos_val : ∀ (t : ToricState V) (w : V), t.coin = c → w ≠ c →
      (pos t w).val = (t.labeling w - t.label).val - 1 ∧ 1 ≤ (t.labeling w - t.label).val := by
    intro t w htc hwc
    have hne0 : t.labeling w - t.label ≠ 0 := fun h ↦ hwc <|
      ((labeling_eq_label_iff_coin_eq t w).mp (sub_eq_zero.mp h)).symm.trans htc
    have hlt := (t.labeling w - t.label).isLt
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)⟩
  obtain ⟨hps_val, hps_ge1⟩ := hpos_val s u hs_coin huc
  obtain ⟨hps'_val, _⟩ := hpos_val s' u hs'_coin huc
  have hsymm_val : ∀ a : Fin (Fintype.card V - 1),
      ((finRotate (Fintype.card V - 1)).symm a).val =
        if a.val = 0 then Fintype.card V - 2 else a.val - 1 := fun a ↦ by
    have ha_lt := a.isLt
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte]
      have ha_eq : a = ⟨0, Nat.sub_pos_of_lt hN2⟩ := Fin.ext ha0
      have hrot : (finRotate (Fintype.card V - 1)).symm a =
          ⟨Fintype.card V - 2, by omega⟩ := by
        rw [ha_eq, Equiv.symm_apply_eq]
        apply Fin.ext
        rcases eq_or_ne (Fintype.card V) 2 with h2 | hne2
        · have hsub : Subsingleton (Fin (Fintype.card V - 1)) :=
            ⟨fun x y ↦ Fin.ext (by omega)⟩
          exact congrArg Fin.val (Subsingleton.elim _ _)
        · have hnz' : NeZero (Fintype.card V - 1) := ⟨by omega⟩
          rw [finRotate_apply, Fin.val_add, fin_val_one (by omega), Fin.val_mk, Fin.val_mk,
            show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega, Nat.mod_self]
      rw [hrot]
    · simp only [ha0, ↓reduceIte]
      rw [finRotate_symm_apply, Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne ha0)]
  apply Fin.ext; rw [hsymm_val]
  by_cases huv : u = v
  · have hps0 : (pos s u).val = 0 := by
      have h1 : s.labeling u - s.label = 1 := sub_eq_iff_eq_add.mpr (by
        rw [add_comm, ← s.nextLabel_eq_add_one,
          labeling_eq_nextLabel_iff_nextCoin_eq, hs_next, huv])
      rw [hps_val, h1, fin_val_one hN2]
    rw [hps'_val, huv, hs'_v, ← huv, hps0]; simp only [↓reduceIte]; omega
  · have ha_ne1 : s.labeling u - s.label ≠ 1 := fun h ↦ huv <| by
      have h' : s.labeling u = s.nextLabel := by
        rw [s.nextLabel_eq_add_one, add_comm]; exact sub_eq_iff_eq_add.mp h
      exact ((labeling_eq_nextLabel_iff_nextCoin_eq s u).mp h').symm.trans hs_next
    have ha_ge2 : 2 ≤ (s.labeling u - s.label).val := by
      have hne1 : (s.labeling u - s.label).val ≠ 1 := fun h ↦
        ha_ne1 (Fin.ext (h.trans (fin_val_one hN2).symm))
      omega
    have hlt_a := (s.labeling u - s.label).isLt
    rw [hps'_val, hs'_other u huc huv, hps_val]
    simp [show (s.labeling u - s.label).val - 1 ≠ 0 by omega]

private lemma notMem_inr_bridgeReachSet {V_S V_T : Type*} {T : SimpleGraph V_T} {p₀ z : V_T}
    (hT : T.IsTree) (hzs : T.Adj p₀ z) :
    (.inr p₀ : V_S ⊕ V_T) ∉ Sum.inr '' T.bridgeReachSet z p₀ := by
  rintro ⟨w, hw, heq⟩
  exact (hT.isBridge_of_adj hzs).notMem_bridgeReachSet_swap (Sum.inr.inj heq ▸ hw)

private noncomputable def branchSplitIso {V_S V_T : Type*} (S : SimpleGraph V_S)
    (T : SimpleGraph V_T) (s₀ : V_S) (p₀ z : V_T) (hT : T.IsTree) (hzs : T.Adj p₀ z) :
    bridgeJoin ((bridgeJoin S T s₀ p₀).induce ((Sum.inr '' T.bridgeReachSet z p₀)ᶜ))
      (T.induce (T.bridgeReachSet z p₀))
      ⟨.inr p₀, notMem_inr_bridgeReachSet hT hzs⟩
      ⟨z, T.self_mem_bridgeReachSet z p₀⟩ ≃g
      bridgeJoin S T s₀ p₀ := by
  classical
  let B := T.bridgeReachSet z p₀
  have hp₀_not : p₀ ∉ B := (hT.isBridge_of_adj hzs).notMem_bridgeReachSet_swap
  refine
    { toFun := fun a ↦ match a with | .inl y => y.val | .inr w => .inr w.val
      invFun := fun a ↦ match a with
        | .inl u => .inl ⟨.inl u, by simp⟩
        | .inr w => if hw : w ∈ B then .inr ⟨w, hw⟩
                    else .inl ⟨.inr w, by rintro ⟨w', hw', heq⟩; exact hw (Sum.inr.inj heq ▸ hw')⟩
      left_inv := fun a ↦ by
        rcases a with ⟨u | w, hy⟩ | ⟨w, hw⟩
        · rfl
        · exact by have hnw : w ∉ B := fun h ↦ hy ⟨w, h, rfl⟩; simp [B, hnw]
        · simp [B, hw]
      right_inv := fun a ↦ by
        rcases a with u | w
        · rfl
        · by_cases hw : w ∈ B <;> simp [B, hw]
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨y₁, hy₁⟩ | ⟨w₁, hw₁⟩ <;> rcases b with ⟨y₂, hy₂⟩ | ⟨w₂, hw₂⟩
        · simp
        · simp only [bridgeJoin_adj_inl_inr, Subtype.ext_iff]
          refine ⟨fun hadj ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
          · change (bridgeJoin S T s₀ p₀).Adj y₁ (.inr w₂) at hadj
            rcases y₁ with u₁ | v₁
            · rw [bridgeJoin_adj_inl_inr] at hadj; exact (hp₀_not (hadj.2 ▸ hw₂)).elim
            · rw [bridgeJoin_adj_inr_inr] at hadj
              have heq := eq_of_mem_bridgeReachSet_of_notMem_of_adj hw₂
                (fun h ↦ hy₁ ⟨v₁, h, rfl⟩) hadj.symm
              exact ⟨congrArg Sum.inr heq.2, heq.1⟩
          · change (bridgeJoin S T s₀ p₀).Adj y₁ (.inr w₂)
            rw [h1, h2]; exact (bridgeJoin_adj_inr_inr _ _ _ _ _ _).mpr hzs
        · simp only [bridgeJoin_adj_inr_inl, Subtype.ext_iff]
          refine ⟨fun hadj ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
          · change (bridgeJoin S T s₀ p₀).Adj (.inr w₁) y₂ at hadj
            rcases y₂ with u₂ | v₂
            · rw [bridgeJoin_adj_inr_inl] at hadj; exact (hp₀_not (hadj.2 ▸ hw₁)).elim
            · rw [bridgeJoin_adj_inr_inr] at hadj
              have heq := eq_of_mem_bridgeReachSet_of_notMem_of_adj hw₁
                (fun h ↦ hy₂ ⟨v₂, h, rfl⟩) hadj
              exact ⟨congrArg Sum.inr heq.2, heq.1⟩
          · change (bridgeJoin S T s₀ p₀).Adj (.inr w₁) y₂
            rw [h1, h2]; exact (bridgeJoin_adj_inr_inr _ _ _ _ _ _).mpr hzs.symm
        · simp }

private noncomputable def edgeSplitIso {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) :
    bridgeJoin (T.induce (T.bridgeReachSet u v)) (T.induce (T.bridgeReachSet v u))
      ⟨u, T.self_mem_bridgeReachSet u v⟩ ⟨v, T.self_mem_bridgeReachSet v u⟩ ≃g T := by
  classical
  have hbr := hT.isBridge_of_adj huv
  refine
    { toFun := fun a ↦ match a with | .inl y => y.val | .inr w => w.val
      invFun := fun a ↦ if ha : a ∈ T.bridgeReachSet u v then .inl ⟨a, ha⟩
        else .inr ⟨a, (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr a).mpr ha⟩
      left_inv := fun a ↦ by
        rcases a with ⟨y, hy⟩ | ⟨w, hw⟩
        · simp [hy]
        · exact by have hnw : w ∉ T.bridgeReachSet u v :=
              Set.disjoint_left.mp hbr.disjoint_bridgeReachSet.symm hw; simp [hnw]
      right_inv := fun a ↦ by by_cases ha : a ∈ T.bridgeReachSet u v <;> simp [ha]
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨y₁, hy₁⟩ | ⟨w₁, hw₁⟩ <;> rcases b with ⟨y₂, hy₂⟩ | ⟨w₂, hw₂⟩
        · simp
        · simp only [bridgeJoin_adj_inl_inr, Subtype.ext_iff]
          exact ⟨fun hadj ↦ hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hy₁ hw₂ (Or.inl hadj),
            fun ⟨h1, h2⟩ ↦ by change T.Adj y₁ w₂; rw [h1, h2]; exact huv⟩
        · simp only [bridgeJoin_adj_inr_inl, Subtype.ext_iff]
          exact ⟨fun hadj ↦ hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hy₂ hw₁ (Or.inl hadj.symm),
            fun ⟨h1, h2⟩ ↦ by change T.Adj w₁ y₂; rw [h1, h2]; exact huv.symm⟩
        · simp }

private lemma bridgeReturn_branch_step {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ z : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hT : T.IsTree) (hzs : T.Adj p₀ z)
    (hN2 : 2 ≤ Fintype.card (V_S ⊕ V_T)) {s : ToricState (V_S ⊕ V_T)}
    (hs_coin : s.coin = .inr p₀) (hs_next : s.nextCoin = .inr z)
    [Fintype ↥(T.bridgeReachSet z p₀)]
    [Fintype ↥((Sum.inr '' T.bridgeReachSet z p₀)ᶜ : Set (V_S ⊕ V_T))]
    (hret_sub : ∀ (d : DecidableRel (bridgeJoin
        ((bridgeJoin S T s₀ p₀).induce ((Sum.inr '' T.bridgeReachSet z p₀)ᶜ))
        (T.induce (T.bridgeReachSet z p₀))
        ⟨.inr p₀, notMem_inr_bridgeReachSet hT hzs⟩
        ⟨z, T.self_mem_bridgeReachSet z p₀⟩).Adj),
      @BridgeReturn _ _ (bridgeJoin
        ((bridgeJoin S T s₀ p₀).induce ((Sum.inr '' T.bridgeReachSet z p₀)ᶜ))
        (T.induce (T.bridgeReachSet z p₀))
        ⟨.inr p₀, notMem_inr_bridgeReachSet hT hzs⟩
        ⟨z, T.self_mem_bridgeReachSet z p₀⟩) d
        (.inl ⟨.inr p₀, notMem_inr_bridgeReachSet hT hzs⟩)
        (.inr ⟨z, T.self_mem_bridgeReachSet z p₀⟩)
        (Set.range Sum.inr)
        (s.mapEquiv (branchSplitIso S T s₀ p₀ z hT hzs).symm.toEquiv) 0
        (Fintype.card ↥(T.bridgeReachSet z p₀))
        (Fintype.card ↥((Sum.inr '' T.bridgeReachSet z p₀)ᶜ : Set (V_S ⊕ V_T)))) :
    let N := Fintype.card (V_S ⊕ V_T)
    let dur := 1 + (T.bridgeReachSet z p₀).ncard * (N - 1)
    let pos : ToricState (V_S ⊕ V_T) → (V_S ⊕ V_T) → Fin (N - 1) := fun t w ↦
      ⟨((t.labeling w - t.label).val - 1) % (N - 1), Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩
    ((bridgeJoin S T s₀ p₀).toricPromotion^[dur] s).coin = .inr p₀ ∧
    (∀ u, u ≠ .inr p₀ →
      pos ((bridgeJoin S T s₀ p₀).toricPromotion^[dur] s) u =
        (finRotate (N - 1)).symm (pos s u)) ∧
    (∀ k, k < dur →
      (∃ w : V_T, ((bridgeJoin S T s₀ p₀).toricPromotion^[k] s).coin = .inr w) ∧
      ¬ ((bridgeJoin S T s₀ p₀).toricPromotion^[k] s).MovesTo
          (bridgeJoin S T s₀ p₀) (.inr p₀) (.inl s₀)) ∧
    (∀ k, 1 ≤ k → k < dur →
      ((bridgeJoin S T s₀ p₀).toricPromotion^[k] s).coin ∈ Sum.inr '' T.bridgeReachSet z p₀) ∧
    (∀ w ∈ T.bridgeReachSet z p₀, ∀ y : V_S ⊕ V_T, .inr w ≠ y →
      ∃! k, 1 ≤ k ∧ k < dur ∧ ((bridgeJoin S T s₀ p₀).toricPromotion^[k] s).coin = .inr w ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] s).nextCoin = y) := by
  classical
  let G := bridgeJoin S T s₀ p₀; let N := Fintype.card (V_S ⊕ V_T); let B := T.bridgeReachSet z p₀
  have hp₀_not : p₀ ∉ B := (hT.isBridge_of_adj hzs).notMem_bridgeReachSet_swap
  let e := branchSplitIso S T s₀ p₀ z hT hzs
  have hm'_eq : Fintype.card ↥B = B.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hB_img : e '' Set.range Sum.inr = Sum.inr '' B := by
    ext a; constructor
    · rintro ⟨_, ⟨w, rfl⟩, hwa⟩; exact ⟨w.val, w.property, hwa⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨.inr ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
  have hret_G := bridgeReturn_of_iso e hB_img (hret_sub inferInstance)
  have he_id : e.symm.toEquiv.trans e.toEquiv = Equiv.refl _ :=
    Equiv.ext fun a ↦ e.apply_symm_apply a
  rw [show e (.inl _) = .inr p₀ from rfl, show e (.inr _) = .inr z from rfl,
    ToricState.mapEquiv_trans, he_id, ToricState.mapEquiv_refl] at hret_G
  rcases hret_G with ⟨_, _, hG3, hG4, hG5⟩
  have hdur_eq : 1 + B.ncard * (N - 1) = Fintype.card ↥B * (N - 1) + 1 := by
    rw [hm'_eq]; omega
  dsimp only; rw [hdur_eq]
  have hs'_eq : G.toricPromotion^[Fintype.card ↥B * (N - 1) + 1] s =
      ToricState.cyc^[Fintype.card ↥((Sum.inr '' B)ᶜ : Set (V_S ⊕ V_T))]
        ((s.swapVertices (.inr p₀) (.inr z)).advanceLabel) := by
    simpa only [zero_add, Function.iterate_zero_apply] using hG5
  have hswap_nl : (s.swapVertices (.inr p₀) (.inr z)).nextLabel = s.nextLabel :=
    swapVertices_nextLabel s (.inr p₀) (.inr z)
  have hs'_coin : (G.toricPromotion^[Fintype.card ↥B * (N - 1) + 1] s).coin = .inr p₀ := by
    rw [hs'_eq, cyc_iterate_coin, ToricState.advanceLabel_coin]
    apply (labeling_eq_nextLabel_iff_nextCoin_eq
      (s.swapVertices (.inr p₀) (.inr z)) (.inr p₀)).mp
    rw [ToricState.swapVertices_labeling_apply_left, hswap_nl,
      (labeling_eq_nextLabel_iff_nextCoin_eq s (.inr z)).mpr hs_next]
  have hs'_pos : ∀ u, u ≠ .inr p₀ →
      (fun t w ↦ (⟨((t.labeling w - t.label).val - 1) % (N - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩ : Fin (N - 1)))
        (G.toricPromotion^[Fintype.card ↥B * (N - 1) + 1] s) u =
        (finRotate (N - 1)).symm (⟨((s.labeling u - s.label).val - 1) % (N - 1),
          Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩) := by
    refine pos_step_of_offset hN2 hs_coin hs_next hs'_coin ?_ ?_
    · have := s.neZeroCard
      rw [hs'_eq, cyc_iterate_labeling_sub_label, ToricState.advanceLabel_labeling,
        ToricState.advanceLabel_label, hswap_nl,
        ToricState.swapVertices_labeling_apply_right,
        (labeling_eq_label_iff_coin_eq s (.inr p₀)).mpr hs_coin, s.nextLabel_eq_add_one,
        show s.label - (s.label + 1) = (-1 : Fin N) by abel, Fin.val_neg]
      split_ifs with h0
      · have h1 : ((1 : Fin N) : ℕ) = 0 := congrArg Fin.val h0
        rw [fin_val_one hN2] at h1; omega
      · rw [fin_val_one hN2]
    · intro u hup huz; have := s.neZeroCard
      rw [hs'_eq, cyc_iterate_labeling_sub_label, ToricState.advanceLabel_labeling,
        ToricState.advanceLabel_label, hswap_nl,
        ToricState.swapVertices_labeling_apply_of_ne s hup huz, s.nextLabel_eq_add_one,
        show s.labeling u - (s.label + 1) = (s.labeling u - s.label) - 1 by abel]
      exact Fin.val_sub_one_of_ne_zero fun h ↦ hup <|
        ((labeling_eq_label_iff_coin_eq s u).mp (sub_eq_zero.mp h)).symm.trans hs_coin
  dsimp only [B, N] at *
  refine ⟨hs'_coin, hs'_pos, ?_, fun k hk1 hk2 ↦ hG3 k hk1 (by omega), fun w hw y hwy ↦ ?_⟩
  · intro k hk; by_cases hk0 : k = 0
    · rw [hk0]; exact ⟨⟨p₀, hs_coin⟩, fun hmv ↦ Sum.inr_ne_inl (hs_next.symm.trans hmv.2.1)⟩
    · obtain ⟨w, hw, hw_eq⟩ := hG3 k (Nat.pos_of_ne_zero hk0) (by omega)
      exact ⟨⟨w, hw_eq.symm⟩, fun hmv ↦ hp₀_not (Sum.inr.inj (hw_eq.trans hmv.1) ▸ hw)⟩
  · obtain ⟨k, hk, huniq⟩ := hG4 (.inr w) ⟨w, hw, rfl⟩ y hwy
    exact ⟨k, ⟨hk.1, by omega, hk.2.2⟩, fun k' hk' ↦ huniq k' ⟨hk'.1, by omega, hk'.2.2⟩⟩

private lemma bridgeReturn_nonadj_step {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hN2 : 2 ≤ Fintype.card (V_S ⊕ V_T))
    {s : ToricState (V_S ⊕ V_T)} {v : V_S ⊕ V_T} (hs_coin : s.coin = .inr p₀)
    (hs_next : s.nextCoin = v) (hv_s0 : v ≠ .inl s₀)
    (hnadj_case : ¬ ∃ z : V_T, v = .inr z ∧ T.Adj p₀ z) :
    let G := bridgeJoin S T s₀ p₀; let N := Fintype.card (V_S ⊕ V_T)
    (G.toricPromotion^[1] s).coin = .inr p₀ ∧
    (∀ u, u ≠ .inr p₀ →
      (⟨(((G.toricPromotion^[1] s).labeling u - (G.toricPromotion^[1] s).label).val - 1) % (N - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩ : Fin (N - 1)) =
      (finRotate (N - 1)).symm ⟨((s.labeling u - s.label).val - 1) % (N - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩) ∧
    (∀ k, k < 1 → (∃ w : V_T, (G.toricPromotion^[k] s).coin = .inr w) ∧
      ¬ (G.toricPromotion^[k] s).MovesTo G (.inr p₀) (.inl s₀)) := by
  let G := bridgeJoin S T s₀ p₀; let N := Fintype.card (V_S ⊕ V_T)
  have hnadj : ¬ G.Adj s.coin s.nextCoin := by
    rw [hs_coin, hs_next]
    rcases v with u | z
    · rw [bridgeJoin_adj_inr_inl]; rintro ⟨rfl, _⟩; exact hv_s0 rfl
    · rw [bridgeJoin_adj_inr_inr]; exact fun h ↦ hnadj_case ⟨z, rfl, h⟩
  have hs'_coin : (G.toricPromotion s).coin = .inr p₀ := by
    rw [toricPromotion_coin_of_not_adj G s hnadj, hs_coin]
  have hs'_pos : ∀ u : V_S ⊕ V_T, u ≠ .inr p₀ →
      (⟨(((G.toricPromotion^[1] s).labeling u - (G.toricPromotion^[1] s).label).val - 1) % (N - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩ : Fin (N - 1)) =
      (finRotate (N - 1)).symm ⟨((s.labeling u - s.label).val - 1) % (N - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩ := by
    refine pos_step_of_offset hN2 hs_coin hs_next hs'_coin ?_ ?_
    · have := s.neZeroCard
      rw [Function.iterate_one, toricPromotion_label, toricPromotion_labeling_of_not_adj G s hnadj,
        Equiv.trans_apply, (labeling_eq_nextLabel_iff_nextCoin_eq s v).mpr hs_next,
        Equiv.swap_apply_right, s.nextLabel_eq_add_one,
        show s.label - (s.label + 1) = (-1 : Fin N) by abel, Fin.val_neg]
      split_ifs with h0
      · have h1 : ((1 : Fin N) : ℕ) = 0 := congrArg Fin.val h0
        rw [fin_val_one hN2] at h1; omega
      · rw [fin_val_one hN2]
    · intro u hup huv; have := s.neZeroCard
      have hne1 : s.labeling u ≠ s.label := fun h ↦
        hup (((labeling_eq_label_iff_coin_eq s u).mp h).symm.trans hs_coin)
      have hne2 : s.labeling u ≠ s.nextLabel := fun h ↦
        huv (((labeling_eq_nextLabel_iff_nextCoin_eq s u).mp h).symm.trans hs_next)
      rw [Function.iterate_one, toricPromotion_label, toricPromotion_labeling_of_not_adj G s hnadj,
        Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, s.nextLabel_eq_add_one,
        show s.labeling u - (s.label + 1) = (s.labeling u - s.label) - 1 by abel]
      exact Fin.val_sub_one_of_ne_zero fun h ↦ hup <|
        ((labeling_eq_label_iff_coin_eq s u).mp (sub_eq_zero.mp h)).symm.trans hs_coin
  refine ⟨hs'_coin, hs'_pos, fun k hk ↦ ?_⟩
  obtain rfl : k = 0 := by omega
  exact ⟨⟨p₀, hs_coin⟩, fun hmv ↦ hv_s0 (hs_next.symm.trans hmv.2.1)⟩

private lemma bridgeReturn_core.{u} (m : ℕ) :
    ∀ {V_S V_T : Type u} [Fintype V_S] [Fintype V_T]
      (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
      [DecidableRel (bridgeJoin S T s₀ p₀).Adj],
      T.IsTree → Fintype.card V_T = m →
      ∀ (x : ToricState (V_S ⊕ V_T)),
        x.MovesTo (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀) →
        BridgeReturn (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀) (Set.range Sum.inr)
          x 0 (Fintype.card V_T) (Fintype.card V_S) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V_S V_T _ _ S T s₀ p₀ _ hT hm x hmove
    classical
    let G := bridgeJoin S T s₀ p₀; let ν := Fintype.card V_S; let N := Fintype.card (V_S ⊕ V_T)
    have hm_pos : 1 ≤ m := hm ▸ Fintype.card_pos_iff.mpr ⟨p₀⟩
    have hN_eq : N = ν + m := hm ▸ Fintype.card_sum
    have hN2 : 2 ≤ N := by have : 1 ≤ ν := Fintype.card_pos_iff.mpr ⟨s₀⟩; omega
    have hnz : NeZero N := x.neZeroCard; have hnz' : NeZero (N - 1) := ⟨by omega⟩
    let x₁ := G.toricPromotion x
    have hx₁_eq : x₁ = x.advanceLabel := hmove.toricPromotion_eq
    have hx₁_coin : x₁.coin = .inr p₀ := hmove.toricPromotion_coin
    let pos : ToricState (V_S ⊕ V_T) → (V_S ⊕ V_T) → Fin (N - 1) := fun t v ↦
      ⟨((t.labeling v - t.label).val - 1) % (N - 1), Nat.mod_lt _ (Nat.sub_pos_of_lt hN2)⟩
    have hpos_val : ∀ (t : ToricState (V_S ⊕ V_T)) (v : V_S ⊕ V_T), t.coin = .inr p₀ →
        v ≠ .inr p₀ → (pos t v).val = (t.labeling v - t.label).val - 1 ∧
          1 ≤ (t.labeling v - t.label).val := fun t v htc hvc ↦ by
      have hne0 : t.labeling v - t.label ≠ 0 := fun h ↦ hvc <|
        ((labeling_eq_label_iff_coin_eq t v).mp (sub_eq_zero.mp h)).symm.trans htc
      have hlt := (t.labeling v - t.label).isLt
      exact ⟨Nat.mod_eq_of_lt (by omega), Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)⟩
    have hpos_zero : ∀ (t : ToricState (V_S ⊕ V_T)) (v : V_S ⊕ V_T), t.coin = .inr p₀ →
        v ≠ .inr p₀ → (pos t v = 0 ↔ t.nextCoin = v) := fun t v htc hvc ↦ by
      obtain ⟨hpv, _⟩ := hpos_val t v htc hvc
      have hlt := (t.labeling v - t.label).isLt
      rw [← labeling_eq_nextLabel_iff_nextCoin_eq, t.nextLabel_eq_add_one, add_comm,
        ← sub_eq_iff_eq_add, Fin.ext_iff, Fin.ext_iff, Fin.val_zero, fin_val_one hN2, hpv]
      omega
    let e_pos : {v : V_S ⊕ V_T // v ≠ .inr p₀} ≃ Fin (N - 1) := by
      refine Equiv.ofBijective (fun v ↦ pos x₁ v.val)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, ?_⟩)
      · obtain ⟨h1, ha1⟩ := hpos_val x₁ a.val hx₁_coin a.property
        obtain ⟨h2, hb1⟩ := hpos_val x₁ b.val hx₁_coin b.property
        have hsub : x₁.labeling a.val - x₁.label = x₁.labeling b.val - x₁.label := by
          apply Fin.ext; have := congrArg Fin.val hab; rw [h1, h2] at this; omega
        exact Subtype.ext (x₁.labeling.injective (by
          rw [← sub_add_cancel (x₁.labeling a.val) x₁.label, hsub, sub_add_cancel]))
      · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hpos_s0 : pos x₁ (.inl s₀) = ⟨N - 2, by omega⟩ := by
      have hl : x₁.labeling (.inl s₀) - x₁.label = -1 := by
        rcases hmove with ⟨hc, -, -⟩
        rw [hx₁_eq, ToricState.advanceLabel_labeling, ToricState.advanceLabel_label,
          x.nextLabel_eq_add_one, (labeling_eq_label_iff_coin_eq x _).mpr hc]; abel
      apply Fin.ext; change (pos x₁ (.inl s₀)).val = N - 2
      rw [(hpos_val x₁ (.inl s₀) hx₁_coin (by simp)).1, hl, Fin.val_neg]
      split_ifs with h0
      · have h1 : ((1 : Fin N) : ℕ) = 0 := congrArg Fin.val h0
        rw [fin_val_one hN2] at h1; omega
      · dsimp only [N]; rw [fin_val_one hN2]; omega
    have hv_last : (e_pos.symm ⟨N - 2, by omega⟩).val = .inl s₀ := by
      have h : e_pos ⟨.inl s₀, by simp⟩ = ⟨N - 2, by omega⟩ := hpos_s0
      exact congrArg Subtype.val (e_pos.symm_apply_eq.mpr h.symm)
    let f_dur : (V_S ⊕ V_T) → ℕ := fun v ↦ match v with
      | .inl _ => 1
      | .inr z => if T.Adj p₀ z then 1 + (T.bridgeReachSet z p₀).ncard * (N - 1) else 1
    let macroStep : ℕ → ℕ := fun r ↦ if hr : r < N - 1 then f_dur (e_pos.symm ⟨r, hr⟩).val else 1
    let t_seq : ℕ → ℕ := fun r ↦ 1 + ∑ j ∈ Finset.range r, macroStep j
    have ht_seq_0 : t_seq 0 = 1 := by simp [t_seq]
    have ht_seq_succ : ∀ r, t_seq (r + 1) = t_seq r + macroStep r := fun r ↦ by
      simp only [t_seq, Finset.sum_range_succ]; omega
    have ht_seq_mono : ∀ r, t_seq r < t_seq (r + 1) := fun r ↦ by
      have hpos : 1 ≤ macroStep r := by
        dsimp [macroStep]; split_ifs with hr
        · cases (e_pos.symm ⟨r, hr⟩).val with
          | inl _ => simp [f_dur]
          | inr z => dsimp [f_dur]; split_ifs <;> omega
        · omega
      rw [ht_seq_succ]; omega
    have ht_seq_last : t_seq (N - 2) = m * (N - 1) := by
      have hlast_step : macroStep (N - 2) = 1 := by
        simp [macroStep, show N - 2 < N - 1 by omega, hv_last, f_dur]
      have hsum1 : t_seq (N - 2) = ∑ r : Fin (N - 1), f_dur (e_pos.symm r).val := by
        rw [show t_seq (N - 2) = ∑ j ∈ Finset.range (N - 1), macroStep j from by
            rw [show N - 1 = (N - 2) + 1 by omega, Finset.sum_range_succ, hlast_step]
            dsimp [t_seq]; omega, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [macroStep, r.isLt]
      rw [hsum1, Fintype.sum_equiv e_pos.symm _ (fun v ↦ f_dur v.val) (fun _ ↦ rfl)]
      let g_extra : (V_S ⊕ V_T) → ℕ := fun v ↦ match v with
        | .inl _ => 0 | .inr z => if T.Adj p₀ z then (T.bridgeReachSet z p₀).ncard * (N - 1) else 0
      have hsum4 : ∑ v : {v : V_S ⊕ V_T // v ≠ .inr p₀}, f_dur v.val =
          (N - 1) + ∑ v : {v : V_S ⊕ V_T // v ≠ .inr p₀}, g_extra v.val := by
        have hf_split : ∀ v : V_S ⊕ V_T, f_dur v = 1 + g_extra v := fun v ↦ by
          cases v with | inl _ => rfl | inr z => dsimp [f_dur, g_extra]; split_ifs <;> rfl
        simp_rw [hf_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, smul_eq_mul, mul_one]; rfl
      have hsum5 : ∑ v : {v : V_S ⊕ V_T // v ≠ .inr p₀}, g_extra v.val =
          ∑ z ∈ T.neighborFinset p₀, (T.bridgeReachSet z p₀).ncard * (N - 1) := by
        have hsplit : ∑ v : V_S ⊕ V_T, g_extra v =
            ∑ v : {v : V_S ⊕ V_T // v ≠ .inr p₀}, g_extra v.val := by
          rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ .inr p₀) g_extra,
            show ∑ v : {v : V_S ⊕ V_T // ¬ v ≠ .inr p₀}, g_extra v.val = 0 from
              Finset.sum_eq_zero fun v _ ↦ by rw [not_not.mp v.property]; simp [g_extra], add_zero]
        rw [← hsplit, Fintype.sum_sum_type]
        simp only [g_extra, Finset.sum_const_zero, zero_add, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext z; simp [mem_neighborFinset]) fun z _ ↦ by simp
      have htree_sum := hT.sum_ncard_bridgeReachSet_neighborFinset p₀
      rw [← Finset.sum_mul, show ∑ z ∈ T.neighborFinset p₀, (T.bridgeReachSet z p₀).ncard =
        m - 1 by omega] at hsum5
      rw [hsum4, hsum5]; calc (N - 1) + (m - 1) * (N - 1) = (1 + (m - 1)) * (N - 1) := by ring
        _ = m * (N - 1) := by rw [Nat.add_sub_of_le hm_pos]
    have hmacroStep_spec : ∀ (s : ToricState (V_S ⊕ V_T)) (v : V_S ⊕ V_T),
        s.coin = .inr p₀ → s.nextCoin = v → v ≠ .inr p₀ → v ≠ .inl s₀ →
        let dur := f_dur v
        (G.toricPromotion^[dur] s).coin = .inr p₀ ∧
        (∀ u, u ≠ .inr p₀ → pos (G.toricPromotion^[dur] s) u = (finRotate (N - 1)).symm (pos s u)) ∧
        (∀ k, k < dur → (∃ w : V_T, (G.toricPromotion^[k] s).coin = .inr w) ∧
          ¬ (G.toricPromotion^[k] s).MovesTo G (.inr p₀) (.inl s₀)) ∧
        (∀ (z : V_T), v = .inr z → T.Adj p₀ z →
          (∀ k, 1 ≤ k → k < dur →
            (G.toricPromotion^[k] s).coin ∈ Sum.inr '' T.bridgeReachSet z p₀) ∧
          (∀ w ∈ T.bridgeReachSet z p₀, ∀ y : V_S ⊕ V_T, .inr w ≠ y →
            ∃! k, 1 ≤ k ∧ k < dur ∧ (G.toricPromotion^[k] s).coin = .inr w ∧
              (G.toricPromotion^[k] s).nextCoin = y)) ∧
        ((¬ ∃ z : V_T, v = .inr z ∧ T.Adj p₀ z) → dur = 1) := by
      intro s v hs_coin hs_next hv_ne hv_s0
      by_cases hbr_case : ∃ z : V_T, v = .inr z ∧ T.Adj p₀ z
      · obtain ⟨z, rfl, hzs⟩ := hbr_case
        rw [show f_dur (.inr z) = 1 + (T.bridgeReachSet z p₀).ncard * (N - 1) by simp [f_dur, hzs]]
        have hm'_lt : Fintype.card ↥(T.bridgeReachSet z p₀) < m := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← hm, ← Nat.card_eq_fintype_card,
            ← Set.ncard_univ]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦
            (hT.isBridge_of_adj hzs).notMem_bridgeReachSet_swap (h ▸ Set.mem_univ p₀))
            (Set.toFinite _)
        have hstep := bridgeReturn_branch_step S T s₀ p₀ z hT hzs hN2 hs_coin hs_next (fun d ↦ by
          let e := branchSplitIso S T s₀ p₀ z hT hzs
          have hmove' : (s.mapEquiv e.symm.toEquiv).MovesTo
              (bridgeJoin (G.induce _) (T.induce _) _ _)
              (e.symm (.inr p₀)) (e.symm (.inr z)) :=
            (movesTo_mapEquiv_iff e.symm s (.inr p₀) (.inr z)).mpr
              ⟨hs_coin, hs_next, (bridgeJoin_adj_inr_inr S T s₀ p₀ p₀ z).mpr hzs⟩
          rw [show e.symm (.inr p₀) = .inl ⟨.inr p₀, notMem_inr_bridgeReachSet hT hzs⟩ from
              e.symm_apply_eq.mpr rfl,
            show e.symm (.inr z) = .inr ⟨z, T.self_mem_bridgeReachSet z p₀⟩ from
              e.symm_apply_eq.mpr rfl] at hmove'
          exact @ih (Fintype.card ↥(T.bridgeReachSet z p₀)) hm'_lt _ _ _ _
            (G.induce _) (T.induce _) _ _ d
            (hT.isTree_induce_bridgeReachSet z p₀) rfl (s.mapEquiv e.symm.toEquiv) hmove')
        exact ⟨hstep.1, hstep.2.1, hstep.2.2.1,
          fun z' hz' _ ↦ by rw [Sum.inr.inj hz'.symm]; exact hstep.2.2.2,
          fun hno ↦ (hno ⟨z, rfl, hzs⟩).elim⟩
      · have hdur1 : f_dur v = 1 := by
          cases v with
          | inl _ => rfl
          | inr z =>
            by_cases hz : T.Adj p₀ z
            · exact (hbr_case ⟨z, rfl, hz⟩).elim
            · simp [f_dur, hz]
        rw [hdur1]
        have hstep := bridgeReturn_nonadj_step S T s₀ p₀ hN2 hs_coin hs_next hv_s0 hbr_case
        exact ⟨hstep.1, hstep.2.1, hstep.2.2,
          fun z hz hzs ↦ (hbr_case ⟨z, hz, hzs⟩).elim, fun _ ↦ rfl⟩
    have hj_lt_of_ne :
        ∀ {v : V_S ⊕ V_T} (hv : v ≠ .inr p₀), v ≠ .inl s₀ → (e_pos ⟨v, hv⟩).val < N - 2 := by
      intro v hv hvs0; have hlt := (e_pos ⟨v, hv⟩).isLt
      have hne : (e_pos ⟨v, hv⟩).val ≠ N - 2 := fun heq ↦ hvs0 <| by
        have he : (⟨N - 2, by omega⟩ : Fin (N - 1)) = e_pos ⟨v, hv⟩ := (Fin.ext heq).symm
        exact (congrArg Subtype.val (e_pos.symm_apply_eq.mpr he)).symm.trans hv_last
      omega
    have hs_seq : ∀ r, r ≤ N - 2 →
        (G.toricPromotion^[t_seq r] x).coin = .inr p₀ ∧
        (∀ v, v ≠ .inr p₀ →
          pos (G.toricPromotion^[t_seq r] x) v = ((finRotate (N - 1)).symm)^[r] (pos x₁ v)) := by
      intro r hr; induction r with
      | zero => exact ⟨hx₁_coin, fun v _ ↦ by simp [ht_seq_0, x₁]⟩
      | succ r ih_r =>
        obtain ⟨hcr, hpr⟩ := ih_r (by omega)
        set s_r := G.toricPromotion^[t_seq r] x; let v_r := (e_pos.symm ⟨r, by omega⟩).val
        have hv_ne : v_r ≠ .inr p₀ := (e_pos.symm ⟨r, by omega⟩).property
        have hv_s0 : v_r ≠ .inl s₀ := fun h ↦ by
          have h1 : (e_pos ⟨v_r, hv_ne⟩).val = r :=
            congrArg Fin.val (e_pos.apply_symm_apply ⟨r, by omega⟩)
          have h2 : (e_pos ⟨v_r, hv_ne⟩).val = N - 2 := by
            change (pos x₁ v_r).val = N - 2; rw [h, hpos_s0, Fin.val_mk]
          omega
        have hv_next : s_r.nextCoin = v_r := by
          rw [← hpos_zero s_r v_r hcr hv_ne, hpr v_r hv_ne]
          have heq : pos x₁ v_r = ⟨r, by omega⟩ :=
            congrArg Fin.val (e_pos.apply_symm_apply ⟨r, by omega⟩) |> Fin.ext
          rw [heq]; exact finRotate_symm_iterate_zero r (by omega)
        have hstep := hmacroStep_spec s_r v_r hcr hv_next hv_ne hv_s0
        have hdur_eq : f_dur v_r = macroStep r := by simp [macroStep, show r < N - 1 by omega, v_r]
        have hit_eq : G.toricPromotion^[t_seq (r + 1)] x = G.toricPromotion^[f_dur v_r] s_r := by
          rw [ht_seq_succ, hdur_eq, Nat.add_comm (t_seq r), Function.iterate_add_apply]
        exact ⟨hit_eq ▸ hstep.1, fun v hv ↦ by
          rw [hit_eq, hstep.2.1 v hv, hpr v hv, Function.iterate_succ_apply']⟩
    have hL_eq : m * (Fintype.card (V_S ⊕ V_T) - 1) = t_seq (N - 2) := ht_seq_last.symm
    have hs_last := hs_seq (N - 2) le_rfl
    have hret_end : (G.toricPromotion^[m * (Fintype.card (V_S ⊕ V_T) - 1)] x).MovesTo
        G (.inr p₀) (.inl s₀) := by
      rw [hL_eq]; refine ⟨hs_last.1, ?_, (bridgeJoin_adj_inr_inl S T s₀ p₀ p₀ s₀).mpr ⟨rfl, rfl⟩⟩
      rw [← hpos_zero _ _ hs_last.1 (by simp), hs_last.2 (.inl s₀) (by simp), hpos_s0]
      exact finRotate_symm_iterate_zero (N - 2) (by omega)
    have hret_end' : (G.toricPromotion^[t_seq (N - 2)] x).MovesTo G (.inr p₀) (.inl s₀) :=
      hL_eq ▸ hret_end
    have hinterval_spec : ∀ j (hj : j < N - 2),
        (G.toricPromotion^[t_seq j] x).coin = .inr p₀ ∧
        (G.toricPromotion^[t_seq j] x).nextCoin = (e_pos.symm ⟨j, by omega⟩).val ∧
        (e_pos.symm ⟨j, by omega⟩).val ≠ .inr p₀ ∧ (e_pos.symm ⟨j, by omega⟩).val ≠ .inl s₀ := by
      intro j hj; obtain ⟨hcj, hpj⟩ := hs_seq j (by omega)
      let v_j := (e_pos.symm ⟨j, by omega⟩).val
      have hv_ne : v_j ≠ .inr p₀ := (e_pos.symm ⟨j, by omega⟩).property
      have hv_s0 : v_j ≠ .inl s₀ := fun h ↦ by
        have h1 : (e_pos ⟨v_j, hv_ne⟩).val = j :=
          congrArg Fin.val (e_pos.apply_symm_apply ⟨j, by omega⟩)
        have h2 : (e_pos ⟨v_j, hv_ne⟩).val = N - 2 := by
          change (pos x₁ v_j).val = N - 2; rw [h, hpos_s0, Fin.val_mk]
        omega
      have hv_next : (G.toricPromotion^[t_seq j] x).nextCoin = v_j := by
        rw [← hpos_zero _ v_j hcj hv_ne, hpj v_j hv_ne]
        have heq : pos x₁ v_j = ⟨j, by omega⟩ :=
          congrArg Fin.val (e_pos.apply_symm_apply ⟨j, by omega⟩) |> Fin.ext
        rw [heq]; exact finRotate_symm_iterate_zero j (by omega)
      exact ⟨hcj, hv_next, hv_ne, hv_s0⟩
    have hinterval_coin : ∀ k', 1 ≤ k' → k' < t_seq (N - 2) →
        (∃ j', ∃ (hj' : j' < N - 2), k' = t_seq j' ∧ (G.toricPromotion^[k'] x).coin = .inr p₀ ∧
          (G.toricPromotion^[k'] x).nextCoin = (e_pos.symm ⟨j', by omega⟩).val) ∨
        (∃ j', ∃ (hj' : j' < N - 2), ∃ z',
          (e_pos.symm ⟨j', by omega⟩).val = .inr z' ∧ T.Adj p₀ z' ∧
          t_seq j' < k' ∧ k' < t_seq (j' + 1) ∧
          (G.toricPromotion^[k'] x).coin ∈ Sum.inr '' T.bridgeReachSet z' p₀) := by
      intro k' hk1 hk2
      obtain ⟨j', -, hj', hjk1, hjk2⟩ := strictly_mono_interval ht_seq_mono (Nat.zero_le _)
        (by simpa [ht_seq_0] using hk1) hk2
      obtain ⟨hcj', hv_next', hv_ne', hv_s0'⟩ := hinterval_spec j' hj'
      have hstep' := hmacroStep_spec (G.toricPromotion^[t_seq j'] x)
        (e_pos.symm ⟨j', by omega⟩).val hcj' hv_next' hv_ne' hv_s0'
      have hdur_eq' : f_dur (e_pos.symm ⟨j', by omega⟩).val = macroStep j' := by
        simp [macroStep, show j' < N - 1 by omega]
      by_cases hk_eq : k' = t_seq j'
      · exact Or.inl ⟨j', hj', hk_eq, hk_eq ▸ hcj', hk_eq ▸ hv_next'⟩
      · by_cases hbr' : ∃ z' : V_T, (e_pos.symm ⟨j', by omega⟩).val = .inr z' ∧ T.Adj p₀ z'
        · obtain ⟨z', hz'_eq, hzs'⟩ := hbr'
          have hmem := (hstep'.2.2.2.1 z' hz'_eq hzs').1 (k' - t_seq j') (by omega)
            (by rw [ht_seq_succ] at hjk2; rw [hdur_eq']; omega)
          rw [← Function.iterate_add_apply, show (k' - t_seq j') + t_seq j' = k' by omega] at hmem
          exact Or.inr ⟨j', hj', z', hz'_eq, hzs', by omega, hjk2, hmem⟩
        · obtain hdur1 := hstep'.2.2.2.2 hbr'
          rw [ht_seq_succ] at hjk2; rw [← hdur_eq', hdur1] at hjk2; omega
    have hnot_before : ∀ k, 0 < k → k < m * (Fintype.card (V_S ⊕ V_T) - 1) →
        ¬ (G.toricPromotion^[k] x).MovesTo G (.inr p₀) (.inl s₀) := by
      intro k hk1 hk2 hmv; rw [hL_eq] at hk2
      rcases hinterval_coin k hk1 hk2 with ⟨j, hj, _, _, hn⟩ | ⟨_, _, z, _, hzs, _, _, hc⟩
      · exact (hinterval_spec j hj).2.2.2 (hn.symm.trans hmv.2.1)
      · obtain ⟨w, hw, hweq⟩ := hc
        exact (hT.isBridge_of_adj hzs).notMem_bridgeReachSet_swap
          (Sum.inr.inj (hweq.trans hmv.1) ▸ hw)
    have hstay_in : ∀ k, 1 ≤ k → k ≤ m * (Fintype.card (V_S ⊕ V_T) - 1) →
        (G.toricPromotion^[k] x).coin ∈ Set.range Sum.inr := by
      intro k hk1 hk2; rw [hL_eq] at hk2
      rcases eq_or_lt_of_le hk2 with rfl | hlt
      · exact ⟨p₀, hs_last.1.symm⟩
      · rcases hinterval_coin k hk1 hlt with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, _, _, _, hc⟩
        · exact ⟨p₀, hc.symm⟩
        · obtain ⟨w, _, hw⟩ := hc; exact ⟨w, hw⟩
    have hstep_le : ∀ a b, a ≤ b → t_seq a ≤ t_seq b := fun a b hab ↦ by
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
      | succ b ihb =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ihb (by omega)) (Nat.le_of_lt (ht_seq_mono b))
    have huniq_pair : ∀ a ∈ (Set.range Sum.inr : Set (V_S ⊕ V_T)), ∀ y : V_S ⊕ V_T, a ≠ y →
        ∃! k, 1 ≤ k ∧ k ≤ Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) ∧
          (G.toricPromotion^[k] x).coin = a ∧ (G.toricPromotion^[k] x).nextCoin = y := by
      rintro _ ⟨w, rfl⟩ y hwy
      by_cases hwp : w = p₀
      · rw [hwp]
        by_cases hys : y = .inl s₀
        · rw [hys]; refine ⟨t_seq (N - 2), ⟨by rw [← hL_eq]; exact Nat.mul_pos hm_pos (by omega),
            by rw [← hL_eq, hm], hret_end'.1, hret_end'.2.1⟩, fun k' hk' ↦ ?_⟩
          rw [hm, hL_eq] at hk'; by_contra hkne
          exact hnot_before k' hk'.1 (by rw [hL_eq]; exact lt_of_le_of_ne hk'.2.1 hkne)
            ⟨hk'.2.2.1, hk'.2.2.2, (bridgeJoin_adj_inr_inl S T s₀ p₀ p₀ s₀).mpr ⟨rfl, rfl⟩⟩
        · have hy_ne : y ≠ .inr p₀ := fun h ↦ hwy (by rw [hwp, h])
          let j := (e_pos ⟨y, hy_ne⟩).val
          have hj_lt : j < N - 2 := hj_lt_of_ne hy_ne hys
          have hvj_eq : (e_pos.symm ⟨j, by omega⟩).val = y :=
            congrArg Subtype.val (e_pos.symm_apply_eq.mpr (Fin.ext rfl))
          obtain ⟨hcj, hv_next, -, -⟩ := hinterval_spec j hj_lt
          have ht_lt : t_seq j < t_seq (N - 2) :=
            lt_of_lt_of_le (ht_seq_mono j) (hstep_le (j + 1) (N - 2) (by omega))
          refine ⟨t_seq j, ⟨by dsimp [t_seq]; omega, by rw [hm, hL_eq]; exact le_of_lt ht_lt,
            hcj, by rwa [hvj_eq] at hv_next⟩, fun k' hk' ↦ ?_⟩
          rw [hm, hL_eq] at hk'
          have hne_end : k' ≠ t_seq (N - 2) := fun heq ↦ hys <| by
            rw [heq] at hk'; exact hk'.2.2.2.symm.trans hret_end'.2.1
          rcases hinterval_coin k' hk'.1 (lt_of_le_of_ne hk'.2.1 hne_end) with
            ⟨j', _, hk_eq, _, hn'⟩ | ⟨_, _, z, _, hzs, _, _, hc'⟩
          · rw [hk_eq]
            have he1 : (⟨j', by omega⟩ : Fin (N - 1)) = e_pos ⟨y, hy_ne⟩ := by
              rw [← e_pos.symm_apply_eq]; exact Subtype.ext (hn'.symm.trans hk'.2.2.2)
            rw [show j' = j from congrArg Fin.val he1]
          · rw [hk'.2.2.1] at hc'; obtain ⟨w', hw', heqw⟩ := hc'
            exact ((hT.isBridge_of_adj hzs).notMem_bridgeReachSet_swap
              (Sum.inr.inj heqw ▸ hw')).elim
      · have hw_c : w ∈ ({p₀}ᶜ : Set V_T) := hwp
        rw [← hT.biUnion_bridgeReachSet_neighborSet p₀] at hw_c
        simp only [Set.mem_iUnion, mem_neighborSet] at hw_c
        obtain ⟨z, hzs, hwz⟩ := hw_c
        have hz_ne : (.inr z : V_S ⊕ V_T) ≠ .inr p₀ := fun h ↦ hzs.ne' (Sum.inr.inj h)
        let j := (e_pos ⟨.inr z, hz_ne⟩).val
        have hvj_eq : (e_pos.symm ⟨j, hj_lt_of_ne hz_ne (by simp) |>.trans (by omega)⟩).val =
            .inr z := congrArg Subtype.val (e_pos.symm_apply_eq.mpr (Fin.ext rfl))
        obtain ⟨hcj, hv_next, hv_ne, hv_s0⟩ := hinterval_spec j (hj_lt_of_ne hz_ne (by simp))
        have hstep := hmacroStep_spec (G.toricPromotion^[t_seq j] x)
          (e_pos.symm ⟨j, by omega⟩).val hcj hv_next hv_ne hv_s0
        obtain ⟨r, hr, huniq_r⟩ := (hstep.2.2.2.1 z hvj_eq hzs).2 w hwz y hwy
        have hdur_eq : f_dur (e_pos.symm ⟨j, by omega⟩).val = macroStep j := by
          simp [macroStep, show j < N - 1 by omega]
        have htr_le : t_seq j + r ≤ t_seq (N - 2) := le_trans
          (Nat.le_of_lt (by rw [ht_seq_succ, ← hdur_eq]; omega))
          (hstep_le (j + 1) (N - 2) (hj_lt_of_ne hz_ne (by simp)))
        have hkt_eq : G.toricPromotion^[t_seq j + r] x =
            G.toricPromotion^[r] (G.toricPromotion^[t_seq j] x) := by
          rw [Nat.add_comm (t_seq j) r, Function.iterate_add_apply]
        refine ⟨t_seq j + r, ⟨by dsimp [t_seq]; omega, by rw [hm, hL_eq]; exact htr_le,
          hkt_eq ▸ hr.2.2.1, hkt_eq ▸ hr.2.2.2⟩, fun k' hk' ↦ ?_⟩
        rw [hm, hL_eq] at hk'
        have hne_end : k' ≠ t_seq (N - 2) := fun heq ↦ hwp <| by
          rw [heq] at hk'; exact Sum.inr.inj (hk'.2.2.1.symm.trans hret_end'.1)
        rcases hinterval_coin k' hk'.1 (lt_of_le_of_ne hk'.2.1 hne_end) with
          ⟨_, _, _, hc', _⟩ | ⟨j', _, z', hz'_eq, hzs', hjk1', hjk2', hc'⟩
        · exact absurd (Sum.inr.inj (hk'.2.2.1.symm.trans hc')) hwp
        · rw [hk'.2.2.1] at hc'; obtain ⟨w', hw', heqw⟩ := hc'
          have hzz' : z' = z := by
            by_contra hne_zz'
            have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet p₀
              (i := ⟨z', hzs'⟩) (j := ⟨z, hzs⟩) (fun h ↦ hne_zz' (congrArg Subtype.val h))
            exact Set.disjoint_left.mp hdisj (Sum.inr.inj heqw ▸ hw') hwz
          subst hzz'
          have hj_eq : j' = j := congrArg Fin.val (e_pos.symm.injective
            (Subtype.ext (hz'_eq.trans hvj_eq.symm)))
          subst hj_eq
          have hkt' : G.toricPromotion^[k'] x =
              G.toricPromotion^[k' - t_seq j] (G.toricPromotion^[t_seq j] x) := by
            rw [← Function.iterate_add_apply, show (k' - t_seq j) + t_seq j = k' by omega]
          have hr' := huniq_r (k' - t_seq j) ⟨by omega,
            by rw [ht_seq_succ, ← hdur_eq] at hjk2'; omega,
            by rw [← hkt']; exact hk'.2.2.1, by rw [← hkt']; exact hk'.2.2.2⟩
          omega
    have hfinal := treeReturn_final_state S T s₀ p₀ x hmove (by rw [hm]; exact hret_end)
      (by intro k hk1 hk2; obtain ⟨w, hw⟩ := hstay_in k hk1 (by rw [← hm]; exact hk2)
          exact ⟨w, hw.symm⟩)
      (by intro w y hwy; obtain ⟨k, hk, hu⟩ := huniq_pair (.inr w) ⟨w, rfl⟩ y hwy
          exact ⟨k, hk, fun k' hk' ↦ hu k' hk'⟩)
    rw [← hm] at hret_end hnot_before hstay_in
    dsimp only [BridgeReturn]
    simp only [zero_add, Function.iterate_zero_apply]
    exact ⟨hret_end, hnot_before, hstay_in, huniq_pair, by simpa using hfinal⟩

private lemma bridgeReturn_bridgeJoin.{u₁, u₂} {V_S : Type u₁} {V_T : Type u₂}
    [Fintype V_S] [Fintype V_T] (S : SimpleGraph V_S) (T : SimpleGraph V_T)
    (s₀ : V_S) (p₀ : V_T) [DecidableRel (bridgeJoin S T s₀ p₀).Adj]
    (hT : T.IsTree) (x : ToricState (V_S ⊕ V_T)) (t : ℕ)
    (hmove : ((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀)) :
    BridgeReturn (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀) (Set.range Sum.inr)
      x t (Fintype.card V_T) (Fintype.card V_S) := by
  classical
  let V_S' := ULift.{u₂, u₁} V_S; let V_T' := ULift.{u₁, u₂} V_T
  let S' : SimpleGraph V_S' := S.comap ULift.down; let T' : SimpleGraph V_T' := T.comap ULift.down
  let eS : S' ≃g S := ⟨Equiv.ulift, Iff.rfl⟩; let eT : T' ≃g T := ⟨Equiv.ulift, Iff.rfl⟩
  let e : bridgeJoin S' T' (ULift.up s₀) (ULift.up p₀) ≃g bridgeJoin S T s₀ p₀ :=
    eS.bridgeJoin eT (ULift.up s₀) (ULift.up p₀)
  have he_inl : e (.inl (ULift.up s₀)) = .inl s₀ :=
    eS.bridgeJoin_apply_inl eT (ULift.up s₀) (ULift.up p₀) (ULift.up s₀)
  have he_inr : e (.inr (ULift.up p₀)) = .inr p₀ :=
    eS.bridgeJoin_apply_inr eT (ULift.up s₀) (ULift.up p₀) (ULift.up p₀)
  let x₀ := (bridgeJoin S T s₀ p₀).toricPromotion^[t] x
  have hmove' : (x₀.mapEquiv e.symm.toEquiv).MovesTo
      (bridgeJoin S' T' (ULift.up s₀) (ULift.up p₀))
      (.inl (ULift.up s₀)) (.inr (ULift.up p₀)) := by
    rw [show (Sum.inl (ULift.up s₀) : V_S' ⊕ V_T') = e.symm (.inl s₀) from
        (e.symm_apply_eq.mpr he_inl.symm).symm,
      show (Sum.inr (ULift.up p₀) : V_S' ⊕ V_T') = e.symm (.inr p₀) from
        (e.symm_apply_eq.mpr he_inr.symm).symm]
    exact (movesTo_mapEquiv_iff e.symm x₀ _ _).mpr hmove
  have hcore := bridgeReturn_core (Fintype.card V_T') S' T' (ULift.up s₀) (ULift.up p₀)
    (iso_isTree eT.symm hT) rfl (x₀.mapEquiv e.symm.toEquiv) hmove'
  have hB : e '' Set.range Sum.inr = Set.range Sum.inr := by
    ext a; constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w.down, (eS.bridgeJoin_apply_inr eT (ULift.up s₀) (ULift.up p₀) w).symm⟩
    · rintro ⟨w, rfl⟩; exact ⟨.inr (ULift.up w), ⟨ULift.up w, rfl⟩,
        eS.bridgeJoin_apply_inr eT (ULift.up s₀) (ULift.up p₀) (ULift.up w)⟩
  have h0 := bridgeReturn_of_iso e hB hcore
  rw [ToricState.mapEquiv_trans, show e.symm.toEquiv.trans e.toEquiv = Equiv.refl _ from
      Equiv.ext fun z ↦ e.apply_symm_apply z, ToricState.mapEquiv_refl,
    he_inl, he_inr, Fintype.card_ulift, Fintype.card_ulift] at h0
  convert bridgeReturn_shift (bridgeJoin S T s₀ p₀) h0

end CoreInduction

/-! ### 3. Public Return Theorems and Defant's Tree Theorem -/

section MainTheorems

/-- **Seekamp's tree-bridge return lemma**: on a bridge join `bridgeJoin S T s₀ p₀` where `T` is a
finite tree of order `m` and `S` has order `ν` (`N = ν + m`), if at time `t` the coin moves from
`.inl s₀` to `.inr p₀`, then:
1. at time `t + m * (N - 1)` the coin moves from `.inr p₀` to `.inl s₀`;
2. no strictly intermediate time `k ∈ (t, t + m * (N - 1))` moves from `.inr p₀` to `.inl s₀`;
3. at every `k ∈ [t + 1, t + m * (N - 1)]`, the coin lies in `Sum.inr`;
4. every pair `(.inr w, y)` (`w : V_T`, `y ≠ .inr w`) occurs uniquely as `(coin, nextCoin)` on
   `[t + 1, t + m * (N - 1)]`;
5. at time `t + m * (N - 1) + 1`, the state equals `ToricState.cyc^[ν]` of the
   swapped-and-advanced state at time `t`. -/
theorem toricPromotion_bridgeJoin_tree_return {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hT : T.IsTree) (x : ToricState (V_S ⊕ V_T))
    (t : ℕ)
    (hmove : ((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀)) :
    ((bridgeJoin S T s₀ p₀).toricPromotion^[t + Fintype.card V_T *
        (Fintype.card (V_S ⊕ V_T) - 1)] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inr p₀) (.inl s₀) ∧
    (∀ k, t < k → k < t + Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) →
      ¬ ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).MovesTo
        (bridgeJoin S T s₀ p₀) (.inr p₀) (.inl s₀)) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) →
      ∃ w : V_T, ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).coin = .inr w) ∧
    (∀ (w : V_T) (y : V_S ⊕ V_T), .inr w ≠ y →
      ∃! k, t + 1 ≤ k ∧ k ≤ t + Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).coin = .inr w ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).nextCoin = y) ∧
    (bridgeJoin S T s₀ p₀).toricPromotion^[t + Fintype.card V_T *
        (Fintype.card (V_S ⊕ V_T) - 1) + 1] x =
      ToricState.cyc^[Fintype.card V_S]
        ((((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).swapVertices
          (.inl s₀) (.inr p₀)).advanceLabel) := by
  rcases bridgeReturn_bridgeJoin S T s₀ p₀ hT x t hmove with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, fun k hk1 hk2 ↦ let ⟨w, hw⟩ := h3 k hk1 hk2; ⟨w, hw.symm⟩,
    fun w y hwy ↦ h4 (.inr w) ⟨w, rfl⟩ y hwy, h5⟩

/-- Inverse `ToricState.cyc^[Fintype.card V_T]` form of
`SimpleGraph.toricPromotion_bridgeJoin_tree_return`. -/
theorem toricPromotion_bridgeJoin_tree_return_cyc_card {V_S V_T : Type*} [Fintype V_S]
    [Fintype V_T] (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hT : T.IsTree) (x : ToricState (V_S ⊕ V_T))
    (t : ℕ) (hmove : ((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀)) :
    ToricState.cyc^[Fintype.card V_T]
        ((bridgeJoin S T s₀ p₀).toricPromotion^[t + Fintype.card V_T *
          (Fintype.card (V_S ⊕ V_T) - 1) + 1] x) =
      (((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).swapVertices
        (.inl s₀) (.inr p₀)).advanceLabel := by
  rw [(toricPromotion_bridgeJoin_tree_return S T s₀ p₀ hT x t hmove).2.2.2.2,
    ← Function.iterate_add_apply, add_comm (Fintype.card V_T) (Fintype.card V_S),
    ← Fintype.card_sum]
  exact ToricState.cyc_iterate_card _

/-- **Adams--Defant--Striker tree-edge return lemma**: for any edge `u ~ v` of a finite tree `T`
of order `m`, let `η := (T.edgeSide v u).card`. If the coin moves from `u` to `v` at time `t`,
then:
1. at time `t + η * (m - 1)` the coin moves from `v` to `u`;
2. no strictly intermediate time `k ∈ (t, t + η * (m - 1))` moves from `v` to `u`;
3. at every `k ∈ [t + 1, t + η * (m - 1)]`, the coin lies in `T.edgeSide v u`;
4. every pair `(a, b)` with `a ∈ T.edgeSide v u` and `a ≠ b` occurs uniquely as `(coin, nextCoin)`
   on `[t + 1, t + η * (m - 1)]`;
5. at time `t + η * (m - 1) + 1`, the state equals `ToricState.cyc^[(T.edgeSide u v).card]` of
   the swapped-and-advanced state at time `t`. -/
theorem IsTree.toricPromotion_edge_return {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (x : ToricState V) (t : ℕ) (hmove : (T.toricPromotion^[t] x).MovesTo T u v) :
    (T.toricPromotion^[t + (T.edgeSide v u).card * (Fintype.card V - 1)] x).MovesTo T v u ∧
    (∀ k, t < k → k < t + (T.edgeSide v u).card * (Fintype.card V - 1) →
      ¬ (T.toricPromotion^[k] x).MovesTo T v u) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + (T.edgeSide v u).card * (Fintype.card V - 1) →
      (T.toricPromotion^[k] x).coin ∈ T.edgeSide v u) ∧
    (∀ a ∈ T.edgeSide v u, ∀ b : V, a ≠ b →
      ∃! k, t + 1 ≤ k ∧ k ≤ t + (T.edgeSide v u).card * (Fintype.card V - 1) ∧
        (T.toricPromotion^[k] x).coin = a ∧ (T.toricPromotion^[k] x).nextCoin = b) ∧
    T.toricPromotion^[t + (T.edgeSide v u).card * (Fintype.card V - 1) + 1] x =
      ToricState.cyc^[(T.edgeSide u v).card]
        (((T.toricPromotion^[t] x).swapVertices u v).advanceLabel) := by
  classical
  let S' := T.induce (T.bridgeReachSet u v); let T' := T.induce (T.bridgeReachSet v u)
  let u₀ : ↥(T.bridgeReachSet u v) := ⟨u, T.self_mem_bridgeReachSet u v⟩
  let v₀ : ↥(T.bridgeReachSet v u) := ⟨v, T.self_mem_bridgeReachSet v u⟩
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u
  let e := edgeSplitIso T hT huv
  have hcard_uv : Fintype.card ↥(T.bridgeReachSet u v) = (T.edgeSide u v).card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← coe_edgeSide_eq_bridgeReachSet,
      Set.ncard_coe_finset]
  have hcard_vu : Fintype.card ↥(T.bridgeReachSet v u) = (T.edgeSide v u).card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← coe_edgeSide_eq_bridgeReachSet,
      Set.ncard_coe_finset]
  have hmove' : ((bridgeJoin S' T' u₀ v₀).toricPromotion^[t] (x.mapEquiv e.symm.toEquiv)).MovesTo
      (bridgeJoin S' T' u₀ v₀) (.inl u₀) (.inr v₀) := by
    rw [iso_toricPromotion_iterate, show (Sum.inl u₀ : _ ⊕ _) = e.symm u from
        (e.symm_apply_eq.mpr rfl).symm,
      show (Sum.inr v₀ : _ ⊕ _) = e.symm v from (e.symm_apply_eq.mpr rfl).symm]
    exact (movesTo_mapEquiv_iff e.symm _ _ _).mpr hmove
  have hbr_G := bridgeReturn_bridgeJoin S' T' u₀ v₀ hT' (x.mapEquiv e.symm.toEquiv) t hmove'
  have hB : e '' Set.range Sum.inr = (T.edgeSide v u : Set V) := by
    ext a; rw [coe_edgeSide_eq_bridgeReachSet]
    exact ⟨fun ⟨_, ⟨w, rfl⟩, hwa⟩ ↦ hwa ▸ w.property, fun ha ↦ ⟨.inr ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩⟩
  have hbr_T := bridgeReturn_of_iso e hB hbr_G
  dsimp only [BridgeReturn] at hbr_T
  rw [ToricState.mapEquiv_trans, show e.symm.toEquiv.trans e.toEquiv = Equiv.refl _ from
      Equiv.ext fun z ↦ e.apply_symm_apply z, ToricState.mapEquiv_refl,
    show e (.inl u₀) = u from rfl, show e (.inr v₀) = v from rfl, hcard_uv, hcard_vu] at hbr_T
  rcases hbr_T with ⟨hT1, hT2, hT3, hT4, hT5⟩
  exact ⟨hT1, hT2, fun k hk1 hk2 ↦ SetLike.mem_coe.mp (hT3 k hk1 hk2),
    fun a ha b hab ↦ hT4 a (SetLike.mem_coe.mpr ha) b hab, hT5⟩

/-- Inverse `ToricState.cyc^[(T.edgeSide v u).card]` form of
`SimpleGraph.IsTree.toricPromotion_edge_return`. -/
theorem IsTree.toricPromotion_edge_return_cyc_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (x : ToricState V) (t : ℕ) (hmove : (T.toricPromotion^[t] x).MovesTo T u v) :
    ToricState.cyc^[(T.edgeSide v u).card]
        (T.toricPromotion^[t + (T.edgeSide v u).card * (Fintype.card V - 1) + 1] x) =
      ((T.toricPromotion^[t] x).swapVertices u v).advanceLabel := by
  rw [(hT.toricPromotion_edge_return huv x t hmove).2.2.2.2, ← Function.iterate_add_apply,
    show (T.edgeSide v u).card + (T.edgeSide u v).card = Fintype.card V from by
      rw [add_comm]; exact hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj huv)]
  exact ToricState.cyc_iterate_card _

private lemma exists_cross_before_orbit {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (x : ToricState V)
    (hm2 : 2 ≤ Fintype.card V) {v₀ : V} (huv₀ : T.Adj x.coin v₀) :
    ∃ t₀ < T.toricOrbitLength x, (T.toricPromotion^[t₀] x).MovesTo T x.coin v₀ := by
  classical
  by_contra hno; push Not at hno
  let m := Fintype.card V; let L := T.toricOrbitLength x; let u₀ := x.coin
  have hnz : NeZero m := x.neZeroCard; have hL_pos : 0 < L := T.toricOrbitLength_pos x
  have hm_le_L : m ≤ L := Nat.le_of_dvd hL_pos (card_dvd_toricOrbitLength T x)
  have hbr : T.IsBridge s(u₀, v₀) := hT.isBridge_of_adj huv₀
  have hside : ∀ k ≤ L, (T.toricPromotion^[k] x).coin ∈ T.edgeSide u₀ v₀ := by
    intro k hk; induction k with
    | zero => exact T.self_mem_edgeSide u₀ v₀
    | succ k ih =>
      have hck := ih (by omega); rw [Function.iterate_succ_apply']; set s := T.toricPromotion^[k] x
      by_cases hadj : T.Adj s.coin s.nextCoin
      · rw [toricPromotion_coin_of_adj T s hadj]; by_contra hnot
        rw [← SetLike.mem_coe, coe_edgeSide_eq_bridgeReachSet] at hck hnot
        have heq := eq_of_mem_bridgeReachSet_of_notMem_of_adj hck hnot hadj
        exact hno k (by omega) ⟨heq.1, heq.2, by
          change T.Adj u₀ v₀; rw [← heq.1, ← heq.2]; exact hadj⟩
      · rw [toricPromotion_coin_of_not_adj T s hadj]; exact hck
  have hnot_v0 : ∀ k ≤ L, (T.toricPromotion^[k] x).coin ≠ v₀ := fun k hk h ↦
    hbr.notMem_edgeSide (h ▸ hside k hk)
  have hmono : ∀ k < L, cumDisp T x (k + 1) v₀ ≤ cumDisp T x k v₀ := fun k hk ↦
    cumDisp_succ_le_of_coin_ne T x (hnot_v0 k (by omega))
  have hanti : ∀ k ≤ L, cumDisp T x k v₀ ≤ cumDisp T x 0 v₀ := fun k hk ↦ by
    induction k with
    | zero => exact le_rfl | succ k ih => exact le_trans (hmono k (by omega)) (ih (by omega))
  have hlt : cumDisp T x L v₀ < cumDisp T x 0 v₀ := by
    refine lt_of_le_of_ne (hanti L le_rfl) fun heq ↦ ?_
    have hconst : ∀ k ≤ L, cumDisp T x k v₀ = cumDisp T x 0 v₀ := fun k hk ↦ by
      have hdec : ∀ d, k + d ≤ L → cumDisp T x (k + d) v₀ ≤ cumDisp T x k v₀ := fun d ↦ by
        induction d with | zero => intro _; exact le_rfl | succ d ihd =>
          intro hd; exact le_trans (hmono (k + d) (by omega)) (ihd (by omega))
      have h' := hdec (L - k) (by omega); rw [Nat.add_sub_of_le hk] at h'; have := hanti k hk; omega
    let d := (x.labeling v₀ - x.label).val
    have hd_ge1 : 1 ≤ d := Nat.pos_of_ne_zero (Fin.val_ne_of_ne fun h ↦ huv₀.ne.symm <|
      ((labeling_eq_label_iff_coin_eq x v₀).mp (sub_eq_zero.mp h)).symm)
    have hd_lt : d < m := (x.labeling v₀ - x.label).isLt
    let t_star := d - 1
    have hlbl_eq : (T.toricPromotion^[t_star] x).labeling v₀ = x.labeling v₀ := by
      have hmod1 := cumDisp_mod_card_eq_labeling T x t_star v₀
      rw [hconst t_star (by omega), cumDisp_mod_card_eq_labeling T x 0 v₀,
        Function.iterate_zero_apply] at hmod1
      exact Fin.ext (Int.ofNat.inj hmod1.symm)
    have hnext_eq : (T.toricPromotion^[t_star] x).nextCoin = v₀ := by
      rw [← labeling_eq_nextLabel_iff_nextCoin_eq, hlbl_eq]; apply Fin.ext
      rw [(T.toricPromotion^[t_star] x).nextLabel_eq_add_one, toricPromotion_iterate_label,
        Fin.val_add, finRotate_iterate_val, fin_val_one hm2, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod, add_assoc, Nat.sub_add_cancel hd_ge1, ← Fin.val_add, add_sub_cancel]
    have hnadj_star :
        ¬ T.Adj (T.toricPromotion^[t_star] x).coin (T.toricPromotion^[t_star] x).nextCoin :=
      fun hadj ↦ hnot_v0 (t_star + 1) (by omega)
        (by rw [Function.iterate_succ_apply', toricPromotion_coin_of_adj T _ hadj, hnext_eq])
    have hsd : (T.toricPromotion^[t_star] x).stepDelta T v₀ = -1 := by
      rw [ToricState.stepDelta_def]
      have hne_cn : (T.toricPromotion^[t_star] x).nextCoin ≠
          (T.toricPromotion^[t_star] x).coin :=
        ((T.toricPromotion^[t_star] x).coin_ne_nextCoin hm2).symm
      have heq_n : v₀ = (T.toricPromotion^[t_star] x).nextCoin := hnext_eq.symm
      simp only [hnadj_star, hne_cn, heq_n, ↓reduceIte]; norm_num
    have hsucc := cumDisp_succ T x t_star v₀
    rw [hconst (t_star + 1) (by omega), hconst t_star (by omega), hsd] at hsucc; omega
  have hdiff_const : ∀ a b : V, T.Adj a b →
      cumDisp T x L a - cumDisp T x 0 a = cumDisp T x L b - cumDisp T x 0 b := fun a b hab ↦ by
    have hdiv := div_sub_cumDisp_const_of_adj T x L hab
    have hmod_eq : (cumDisp T x L a - cumDisp T x L b) % (Fintype.card V : ℤ) =
        (cumDisp T x 0 a - cumDisp T x 0 b) % (Fintype.card V : ℤ) := by
      conv_lhs => rw [Int.sub_emod, cumDisp_mod_card_eq_labeling T x L a,
        cumDisp_mod_card_eq_labeling T x L b, T.iterate_toricOrbitLength x]
      conv_rhs => rw [Int.sub_emod, cumDisp_mod_card_eq_labeling T x 0 a,
        cumDisp_mod_card_eq_labeling T x 0 b, Function.iterate_zero_apply]
    have h1 := Int.emod_add_mul_ediv (cumDisp T x L a - cumDisp T x L b) (Fintype.card V : ℤ)
    have h2 := Int.emod_add_mul_ediv (cumDisp T x 0 a - cumDisp T x 0 b) (Fintype.card V : ℤ)
    rw [hdiv, hmod_eq] at h1; omega
  have hall_const :
      ∀ w : V, cumDisp T x L w - cumDisp T x 0 w = cumDisp T x L v₀ - cumDisp T x 0 v₀ := by
    intro w; suffices hwalk : ∀ {a b : V}, T.Walk a b →
        cumDisp T x L a - cumDisp T x 0 a = cumDisp T x L b - cumDisp T x 0 b from
      (hwalk (hT.connected v₀ w).some).symm
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hdiff_const _ _ hadj).trans ih
  have hsum_zero : ∑ w : V, (cumDisp T x L w - cumDisp T x 0 w) = 0 := by
    have ht : ∀ w : V, cumDisp T x L w - cumDisp T x 0 w = stepDisp T x L w := fun w ↦ by
      rw [cumDisp_def, cumDisp_zero, add_sub_cancel_left]
    simp_rw [ht]; exact sum_stepDisp_univ T x L
  have hsum_neg : ∑ w : V, (cumDisp T x L w - cumDisp T x 0 w) =
      (m : ℤ) * (cumDisp T x L v₀ - cumDisp T x 0 v₀) := by
    simp_rw [hall_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hprod_neg : (m : ℤ) * (cumDisp T x L v₀ - cumDisp T x 0 v₀) < 0 :=
    mul_neg_of_pos_of_neg (by omega) (by omega)
  omega

/-- **Defant's tree theorem (2023)**: on a finite tree `T : SimpleGraph V`, every state
`x : ToricState V` has toric promotion orbit length `1` if `Fintype.card V = 1`, and
`Fintype.card V * (Fintype.card V - 1)` if `2 ≤ Fintype.card V`. -/
theorem IsTree.toricOrbitLength_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (x : ToricState V) :
    T.toricOrbitLength x =
      if Fintype.card V = 1 then 1 else Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hm_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases eq_or_ne (Fintype.card V) 1 with hm1 | hmne1
  · simp only [hm1, ↓reduceIte]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have htop : T = ⊤ := by ext a b; cases Subsingleton.elim a b; simp
    subst htop
    simpa [toricOrbitLength_def, Subsingleton.elim ‹DecidableRel (⊤ : SimpleGraph V).Adj›
      (Classical.decRel _), hm1] using toricOrbitLength_top x
  · simp only [hmne1, ↓reduceIte]; have hm2 : 2 ≤ Fintype.card V := by omega
    let m := Fintype.card V; let u₀ := x.coin
    have hex_adj : ∃ v₀ : V, T.Adj u₀ v₀ := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hm2
      obtain ⟨w, hw⟩ := exists_ne u₀; obtain ⟨p⟩ := hT.connected u₀ w
      cases p with | nil => exact (hw rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨v₀, huv₀⟩ := hex_adj
    have hbr : T.IsBridge s(u₀, v₀) := hT.isBridge_of_adj huv₀
    obtain ⟨t₀, -, hmove0⟩ := exists_cross_before_orbit hT x hm2 huv₀
    set y := T.toricPromotion^[t₀] x; rw [← T.toricOrbitLength_iterate x t₀]
    let η := (T.edgeSide v₀ u₀).card; let ν := (T.edgeSide u₀ v₀).card
    have hsum_sides : η + ν = m := by rw [add_comm]; exact hT.connected.card_edgeSide_add_swap hbr
    let t₁ := η * (m - 1); let t₂ := m * (m - 1)
    have ht2_eq : t₁ + ν * (m - 1) = t₂ := by dsimp [t₁, t₂]; rw [← Nat.add_mul, hsum_sides]
    obtain ⟨h1_move, -, h1_stay, -, h1_end⟩ := hT.toricPromotion_edge_return huv₀ y 0 hmove0
    simp only [zero_add, Function.iterate_zero_apply] at h1_move h1_stay h1_end
    obtain ⟨h2_move, h2_min, -, -, h2_end⟩ := hT.toricPromotion_edge_return huv₀.symm y t₁ h1_move
    rw [ht2_eq] at h2_move h2_min h2_end
    have h1_end' : T.toricPromotion^[t₁ + 1] y =
        ToricState.cyc^[ν] (y.swapVertices u₀ v₀).advanceLabel := h1_end
    have hreturn : T.toricPromotion^[t₂] y = y := by
      apply T.toricPromotion_bijective.injective
      rw [show T.toricPromotion (T.toricPromotion^[t₂] y) = T.toricPromotion^[t₂ + 1] y from
          (Function.iterate_succ_apply' _ _ _).symm, h2_end, hmove0.toricPromotion_eq,
        swapVertices_advanceLabel, ← h1_move.toricPromotion_eq,
        show T.toricPromotion (T.toricPromotion^[t₁] y) = T.toricPromotion^[t₁ + 1] y from
          (Function.iterate_succ_apply' _ _ _).symm, h1_end', cyc_iterate_swapVertices,
        ← swapVertices_advanceLabel, ToricState.swapVertices_symm _ v₀ u₀,
        ToricState.swapVertices_swapVertices, ← Function.iterate_add_apply, hsum_sides,
        ToricState.cyc_iterate_card]
    refine T.toricOrbitLength_eq_of_first_return (Nat.mul_pos hm_pos (by omega)) hreturn
      fun k hk0 hk_lt heq ↦ ?_
    have hkm : (T.toricPromotion^[k] y).MovesTo T u₀ v₀ := heq.symm ▸ hmove0
    rcases le_or_gt k t₁ with hk_le | hk_gt
    · exact (hT.isBridge_of_adj huv₀.symm).notMem_edgeSide (hkm.1 ▸ h1_stay k hk0 hk_le)
    · exact h2_min k hk_gt hk_lt hkm

/-- Specialization of `SimpleGraph.IsTree.toricOrbitLength_eq` when `2 ≤ Fintype.card V`. -/
theorem IsTree.toricOrbitLength_eq_of_two_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (x : ToricState V) (hcard : 2 ≤ Fintype.card V) :
    T.toricOrbitLength x = Fintype.card V * (Fintype.card V - 1) := by
  rw [hT.toricOrbitLength_eq x]; simp [show Fintype.card V ≠ 1 by omega]

end MainTheorems

end SimpleGraph
