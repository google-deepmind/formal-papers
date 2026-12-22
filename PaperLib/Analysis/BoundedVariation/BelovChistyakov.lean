module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Data.Finset.Sort

/-!
# Belov--Chistyakov Regular Selection Theorem for Bounded Variation Set-Valued Maps

This module establishes the Belov--Chistyakov regular selection principle for compact-valued
mappings of bounded variation from a closed real interval `[a, b]` into a metric space `(X, d)`,
together with Lipschitz, continuous bounded-variation, singleton, and non-compact sharpness
corollaries.

## Main declarations

- `SetValuedMap.exists_selection_edist_le_eVariationOn`: given a nonempty compact-valued map
  `F : ℝ → Set X` on `Set.Icc a b` (`a ≤ b`) and an initial point `x₀ ∈ F t₀` (`t₀ ∈ Set.Icc a b`),
  produces a selection `f : ℝ → X` with `f t₀ = x₀` satisfying
  `edist (f u) (f v) ≤ eVariationOn F_nc (Set.Icc u v)` for all `a ≤ u ≤ v ≤ b`, where `F_nc` is
  the induced `TopologicalSpace.NonemptyCompacts X`-valued map.
- `SetValuedMap.exists_boundedVariationOn_selection`: bounded-variation selection `f` with
  `f t₀ = x₀` and `eVariationOn f (Set.Icc a b) ≤ eVariationOn F_nc (Set.Icc a b)`.
- `SetValuedMap.exists_lipschitzOnWith_selection`: `K`-Lipschitz selection `f` with `f t₀ = x₀`
  when `F_nc` is `K`-Lipschitz on `Set.Icc a b`.
- `SetValuedMap.exists_continuousOn_boundedVariationOn_selection`: continuous bounded-variation
  selection `f` with `f t₀ = x₀` and
  `eVariationOn f (Set.Icc a b) ≤ eVariationOn F_nc (Set.Icc a b)` when `F_nc` is continuous and
  of bounded variation on `Set.Icc a b`.
- `SetValuedMap.exists_singleton_selection_eq`: base-case specialization to singleton-valued maps
  `F t = {g t}`, recovering `f = g` on `Set.Icc a b` with equal total variation.
- `SetValuedMap.not_exists_boundedVariationOn_selection_Ioc`: sharpness counterexample showing that
  compactness of the fiber sets cannot be dropped even when pairwise Hausdorff distances vanish.

## References

* Parneet Kaur, Rattan Lal, Ankit Kumar, *On the Set-Valued Katugampola Fractional Integral:
  Properties and Regular Selections*, arXiv:2609.00702 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace SetValuedMap

section Helpers

variable {X : Type*} [MetricSpace X]

private def compactHull {a b : ℝ} (F : ℝ → Set X)
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t))
    (x₀ : X) (t : ℝ) : NonemptyCompacts X :=
  if ht : t ∈ Icc a b then
    ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
  else
    ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩

private lemma coe_compactHull_of_mem {a b : ℝ} {F : ℝ → Set X}
    {h_ne : ∀ t ∈ Icc a b, (F t).Nonempty}
    {h_comp : ∀ t ∈ Icc a b, IsCompact (F t)}
    {x₀ : X} {t : ℝ} (ht : t ∈ Icc a b) :
    (compactHull F h_ne h_comp x₀ t : Set X) = F t := by
  simp [compactHull, ht]

private lemma exists_mem_right_edist_le {a b : ℝ} {F : ℝ → Set X}
    {h_ne : ∀ t ∈ Icc a b, (F t).Nonempty}
    {h_comp : ∀ t ∈ Icc a b, IsCompact (F t)}
    {x₀ : X} {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    {x : X} (hx : x ∈ F u) :
    ∃ y ∈ F v, edist x y ≤ eVariationOn (compactHull F h_ne h_comp x₀) (Icc u v) := by
  obtain ⟨y, hy, hyd⟩ := (h_comp v hv).exists_infEDist_eq_edist (h_ne v hv) x
  refine ⟨y, hy, ?_⟩
  have h1 : infEDist x (F v) ≤ hausdorffEDist (F u) (F v) :=
    infEDist_le_hausdorffEDist_of_mem hx
  have h2 : hausdorffEDist (F u) (F v) =
      edist (compactHull F h_ne h_comp x₀ u) (compactHull F h_ne h_comp x₀ v) := by
    rw [← coe_compactHull_of_mem (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀) hu,
      ← coe_compactHull_of_mem (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀) hv]
    rfl
  exact hyd.symm.le.trans <| h1.trans <| h2.le.trans <|
    eVariationOn.edist_le _ (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)

private lemma exists_mem_left_edist_le {a b : ℝ} {F : ℝ → Set X}
    {h_ne : ∀ t ∈ Icc a b, (F t).Nonempty}
    {h_comp : ∀ t ∈ Icc a b, IsCompact (F t)}
    {x₀ : X} {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    {y : X} (hy : y ∈ F v) :
    ∃ x ∈ F u, edist x y ≤ eVariationOn (compactHull F h_ne h_comp x₀) (Icc u v) := by
  obtain ⟨x, hx, hxd⟩ := (h_comp u hu).exists_infEDist_eq_edist (h_ne u hu) y
  refine ⟨x, hx, ?_⟩
  have h1 : infEDist y (F u) ≤ hausdorffEDist (F v) (F u) :=
    infEDist_le_hausdorffEDist_of_mem hy
  have h2 : hausdorffEDist (F v) (F u) =
      edist (compactHull F h_ne h_comp x₀ u) (compactHull F h_ne h_comp x₀ v) := by
    rw [hausdorffEDist_comm,
      ← coe_compactHull_of_mem (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀) hu,
      ← coe_compactHull_of_mem (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀) hv]
    rfl
  rw [edist_comm]
  exact hxd.symm.le.trans <| h1.trans <| h2.le.trans <|
    eVariationOn.edist_le _ (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)

private lemma exists_grid_adjacent_selection {a b : ℝ} {F : ℝ → Set X}
    {h_ne : ∀ t ∈ Icc a b, (F t).Nonempty}
    {h_comp : ∀ t ∈ Icc a b, IsCompact (F t)}
    {x₀ : X} {n : ℕ} (s : Fin (n + 1) → Icc a b) (hs : Monotone s)
    (k : Fin (n + 1)) {yk : X} (hyk : yk ∈ F (s k).val) :
    ∃ y : Fin (n + 1) → X,
      (∀ i, y i ∈ F (s i).val) ∧
      y k = yk ∧
      ∀ m : Fin n,
        edist (y m.castSucc) (y m.succ) ≤
          eVariationOn (compactHull F h_ne h_comp x₀) (Icc (s m.castSucc).val (s m.succ).val) := by
  let fwdStep (m : ℕ) (prev : { x : X // ∀ h : k.val + m < n + 1, x ∈ F (s ⟨k.val + m, h⟩).val }) :
      { x : X // ∀ h : k.val + (m + 1) < n + 1, x ∈ F (s ⟨k.val + (m + 1), h⟩).val } :=
    if h : k.val + (m + 1) < n + 1 then
      let hprev : k.val + m < n + 1 := Nat.lt_of_succ_lt h
      let iPrev : Fin (n + 1) := ⟨k.val + m, hprev⟩
      let iNext : Fin (n + 1) := ⟨k.val + (m + 1), h⟩
      let hEx := exists_mem_right_edist_le (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀)
        (s iPrev).property (s iNext).property (hs (Fin.mk_le_mk.mpr (Nat.le_succ _)))
          (prev.property hprev)
      ⟨Classical.choose hEx, fun _ ↦ (Classical.choose_spec hEx).1⟩
    else
      ⟨yk, fun h' ↦ False.elim (h h')⟩
  let seqFwd : ∀ m : ℕ,
      { x : X // ∀ h : k.val + m < n + 1, x ∈ F (s ⟨k.val + m, h⟩).val } :=
    Nat.rec ⟨yk, fun _ ↦ hyk⟩ fwdStep
  let bwdStep (m : ℕ) (prev : { x : X // ∀ h : m ≤ k.val,
      x ∈ F (s ⟨k.val - m, Nat.sub_lt_of_lt k.isLt⟩).val }) :
      { x : X // ∀ h : m + 1 ≤ k.val,
        x ∈ F (s ⟨k.val - (m + 1), Nat.sub_lt_of_lt k.isLt⟩).val } :=
    if h : m + 1 ≤ k.val then
      let hprev : m ≤ k.val := Nat.le_of_succ_le h
      let iPrev : Fin (n + 1) := ⟨k.val - m, Nat.sub_lt_of_lt k.isLt⟩
      let iNext : Fin (n + 1) := ⟨k.val - (m + 1), Nat.sub_lt_of_lt k.isLt⟩
      let hEx := exists_mem_left_edist_le (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀)
        (s iNext).property (s iPrev).property (hs (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left
          (Nat.le_succ m) k.val)))
        (prev.property hprev)
      ⟨Classical.choose hEx, fun _ ↦ (Classical.choose_spec hEx).1⟩
    else
      ⟨yk, fun h' ↦ False.elim (h h')⟩
  let seqBwd : ∀ m : ℕ,
      { x : X // ∀ h : m ≤ k.val, x ∈ F (s ⟨k.val - m, Nat.sub_lt_of_lt k.isLt⟩).val } :=
    Nat.rec ⟨yk, fun _ ↦ hyk⟩ bwdStep
  let y : Fin (n + 1) → X := fun i ↦
    if k.val ≤ i.val then (seqFwd (i.val - k.val)).val else (seqBwd (k.val - i.val)).val
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    dsimp only [y]
    split_ifs with hki
    · have hi : (⟨k.val + (i.val - k.val), by omega⟩ : Fin (n + 1)) = i := by
        ext
        dsimp
        omega
      simpa only [hi] using (seqFwd (i.val - k.val)).property (by omega)
    · have hi : (⟨k.val - (k.val - i.val), Nat.sub_lt_of_lt k.isLt⟩ : Fin (n + 1)) = i := by
        ext
        dsimp
        omega
      simpa only [hi] using (seqBwd (k.val - i.val)).property (by omega)
  · have hyk_eq : y k = (seqFwd (k.val - k.val)).val :=
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot le_rfl)
    rw [hyk_eq, Nat.sub_self]
    rfl
  · intro m
    by_cases hkm : k.val ≤ m.val
    · have hkm1 : k.val ≤ m.succ.val := by simp [Fin.val_succ]; omega
      have hdiff : m.succ.val - k.val = (m.val - k.val) + 1 := by simp [Fin.val_succ]; omega
      have hlt : k.val + ((m.val - k.val) + 1) < n + 1 := by omega
      have hy0 : y m.castSucc = (seqFwd (m.val - k.val)).val :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hkm)
      have hy1 : y m.succ = (seqFwd ((m.val - k.val) + 1)).val := by
        have h1 : y m.succ = (seqFwd (m.succ.val - k.val)).val :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hkm1)
        rw [h1]
        exact congrArg (fun d ↦ (seqFwd d).val) hdiff
      have hstep : seqFwd ((m.val - k.val) + 1) = fwdStep (m.val - k.val) (seqFwd
        (m.val - k.val)) :=
        rfl
      have h_eq1 : (⟨k.val + (m.val - k.val), Nat.lt_of_succ_lt hlt⟩ : Fin (n + 1)) =
        m.castSucc := by
        ext
        dsimp
        omega
      have h_eq2 : (⟨k.val + ((m.val - k.val) + 1), hlt⟩ : Fin (n + 1)) = m.succ := by
        ext
        simp only [Fin.val_succ]
        omega
      rw [hy0, hy1, hstep]
      dsimp only [fwdStep]
      split_ifs
      simpa only [h_eq1, h_eq2] using (Classical.choose_spec
        (exists_mem_right_edist_le (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀)
          (s ⟨k.val + (m.val - k.val), Nat.lt_of_succ_lt hlt⟩).property
          (s ⟨k.val + ((m.val - k.val) + 1), hlt⟩).property
          (hs (Fin.mk_le_mk.mpr (Nat.le_succ _)))
          ((seqFwd (m.val - k.val)).property (Nat.lt_of_succ_lt hlt)))).2
    · have hm1k : m.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
      have hdiff : k.val - m.val = (k.val - m.succ.val) + 1 := by simp [Fin.val_succ]; omega
      have hle : (k.val - m.succ.val) + 1 ≤ k.val := by omega
      have hy0 : y m.castSucc = (seqBwd ((k.val - m.succ.val) + 1)).val := by
        have h0 : y m.castSucc = (seqBwd (k.val - m.val)).val :=
          ite_eq_right_iff.mpr fun hle' ↦ False.elim (hkm hle')
        rw [h0]
        exact congrArg (fun d ↦ (seqBwd d).val) hdiff
      have hy1 : y m.succ = (seqBwd (k.val - m.succ.val)).val := by
        rcases eq_or_lt_of_le hm1k with heq | hlt
        · have hsucc_k : m.succ = k := Fin.ext heq
          have hyk_eq : y k = (seqFwd (k.val - k.val)).val :=
            ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot le_rfl)
          rw [hsucc_k, hyk_eq, Nat.sub_self]
          rfl
        · have hnot : ¬ k.val ≤ m.succ.val := not_le.mpr hlt
          exact ite_eq_right_iff.mpr fun hle' ↦ False.elim (hnot hle')
      have hstep : seqBwd ((k.val - m.succ.val) + 1) =
          bwdStep (k.val - m.succ.val) (seqBwd (k.val - m.succ.val)) := rfl
      have h_eq1 : (⟨k.val - ((k.val - m.succ.val) + 1), Nat.sub_lt_of_lt k.isLt⟩ : Fin (n + 1)) =
          m.castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      have h_eq2 : (⟨k.val - (k.val - m.succ.val), Nat.sub_lt_of_lt k.isLt⟩ : Fin (n + 1)) =
          m.succ := by
        ext
        simp only [Fin.val_succ]
        omega
      rw [hy0, hy1, hstep]
      dsimp only [bwdStep]
      split_ifs
      simpa only [h_eq1, h_eq2] using (Classical.choose_spec
        (exists_mem_left_edist_le (h_ne := h_ne) (h_comp := h_comp) (x₀ := x₀)
          (s ⟨k.val - ((k.val - m.succ.val) + 1), Nat.sub_lt_of_lt k.isLt⟩).property
          (s ⟨k.val - (k.val - m.succ.val), Nat.sub_lt_of_lt k.isLt⟩).property
          (hs (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left (Nat.le_succ _) k.val)))
          ((seqBwd (k.val - m.succ.val)).property (Nat.le_of_succ_le hle)))).2

private lemma edist_le_of_adjacent_eVariationOn {a b : ℝ} {f : ℝ → NonemptyCompacts X}
    {n : ℕ} {s : Fin (n + 1) → Icc a b} (hs : Monotone s) {y : Fin (n + 1) → X}
    (hadj : ∀ m : Fin n,
      edist (y m.castSucc) (y m.succ) ≤ eVariationOn f (Icc (s m.castSucc).val (s m.succ).val))
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    edist (y i) (y j) ≤ eVariationOn f (Icc (s i).val (s j).val) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  revert j
  induction d with
  | zero =>
    intro j _ hd
    have hji : j = i := Fin.ext (by omega)
    subst hji
    simp
  | succ d ih =>
    intro j hij hd
    have hprev_lt : i.val + d < n + 1 := by omega
    let jPrev : Fin (n + 1) := ⟨i.val + d, hprev_lt⟩
    let m : Fin n := ⟨i.val + d, Nat.succ_lt_succ_iff.mp (by omega)⟩
    have hm_cast : m.castSucc = jPrev := Fin.ext rfl
    have hm_succ : m.succ = j := Fin.ext (by simp [m]; omega)
    have hle1 : i ≤ jPrev := Fin.mk_le_mk.mpr (Nat.le_add_right i.val d)
    have hle2 : jPrev ≤ j := hm_cast ▸ hm_succ ▸ m.castSucc_le_succ
    calc edist (y i) (y j)
        ≤ edist (y i) (y jPrev) + edist (y jPrev) (y j) := edist_triangle _ _ _
      _ ≤ eVariationOn f (Icc (s i).val (s jPrev).val) +
            eVariationOn f (Icc (s jPrev).val (s j).val) := by
          refine add_le_add (ih hle1 rfl) ?_
          simpa only [hm_cast, hm_succ] using hadj m
      _ = eVariationOn f (Icc (s i).val (s j).val) := by
          simpa only [univ_inter] using
            eVariationOn.Icc_add_Icc f (hs hle1) (hs hle2) (mem_univ (s jPrev).val)

private lemma eVariationOn_le_of_edist_le_eVariationOn {a b : ℝ} {f : ℝ → X}
    {g : ℝ → NonemptyCompacts X}
    (h_edist : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      edist (f u) (f v) ≤ eVariationOn g (Icc u v)) :
    eVariationOn f (Icc a b) ≤ eVariationOn g (Icc a b) := by
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, eVariationOn g (Icc (u i) (u (i + 1))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_comm]
        exact h_edist (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
    _ = eVariationOn g (Icc (u 0) (u n)) := eVariationOn.sum' g hu_mono
    _ ≤ eVariationOn g (Icc a b) :=
        eVariationOn.mono g (Icc_subset_Icc (hu_mem 0).1 (hu_mem n).2)

private lemma continuousOn_of_edist_le_eVariationOn {a b : ℝ} {f : ℝ → X}
    {g : ℝ → NonemptyCompacts X}
    (h_cont : ContinuousOn g (Icc a b)) (h_bv : BoundedVariationOn g (Icc a b))
    (h_edist : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      edist (f u) (f v) ≤ eVariationOn g (Icc u v)) :
    ContinuousOn f (Icc a b) := by
  intro t ht
  rw [ContinuousWithinAt]
  refine EMetric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h_left : Tendsto (fun s ↦ eVariationOn g (Icc a b ∩ Icc s t)) (𝓝[Icc a b] t) (𝓝 0) :=
    h_bv.tendsto_eVariationOn_Icc_zero_left ((h_cont t ht).mono inter_subset_left)
  have h_right : Tendsto (fun s ↦ eVariationOn g (Icc a b ∩ Icc t s)) (𝓝[Icc a b] t) (𝓝 0) :=
    h_bv.tendsto_eVariationOn_Icc_zero_right ((h_cont t ht).mono inter_subset_left)
  have h_ev_l : ∀ᶠ s in 𝓝[Icc a b] t, eVariationOn g (Icc a b ∩ Icc s t) < ε :=
    (tendsto_order.1 h_left).2 ε hε
  have h_ev_r : ∀ᶠ s in 𝓝[Icc a b] t, eVariationOn g (Icc a b ∩ Icc t s) < ε :=
    (tendsto_order.1 h_right).2 ε hε
  filter_upwards [self_mem_nhdsWithin, h_ev_l, h_ev_r] with s hs hsl hsr
  rcases le_total s t with hst | hts
  · have hsub : Icc a b ∩ Icc s t = Icc s t := inter_eq_right.mpr (Icc_subset_Icc hs.1 ht.2)
    rw [hsub] at hsl
    exact (h_edist s hs t ht hst).trans_lt hsl
  · have hsub : Icc a b ∩ Icc t s = Icc t s := inter_eq_right.mpr (Icc_subset_Icc ht.1 hs.2)
    rw [hsub] at hsr
    rw [edist_comm]
    exact (h_edist t ht s hs hts).trans_lt hsr

end Helpers

section MainTheorems

variable {X : Type*} [MetricSpace X]

/-- **Belov--Chistyakov regular selection theorem.** Given a nonempty compact-valued map
`F : ℝ → Set X` on `[a, b]` (`a ≤ b`), a basepoint `t₀ ∈ [a, b]`, and `x₀ ∈ F t₀`, there exists a
selection `f : ℝ → X` with `f t ∈ F t` for all `t ∈ [a, b]`, `f t₀ = x₀`, and
`edist (f u) (f v) ≤ eVariationOn F_nc [u, v]` for all `a ≤ u ≤ v ≤ b`, where `F_nc` is the induced
`NonemptyCompacts X`-valued map. -/
theorem exists_selection_edist_le_eVariationOn
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Set X}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₀ : X} (hx₀ : x₀ ∈ F t₀) :
    let F_nc : ℝ → NonemptyCompacts X := fun t ↦ if ht : t ∈ Icc a b then
      ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩ else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩
    ∃ f : ℝ → X,
      (∀ t ∈ Icc a b, f t ∈ F t) ∧
      f t₀ = x₀ ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        edist (f u) (f v) ≤ eVariationOn F_nc (Icc u v) := by
  intro F_nc
  have hF_nc_eq : F_nc = compactHull F h_ne h_comp x₀ := rfl
  rw [hF_nc_eq]
  let Ω := ∀ t : Icc a b, X
  let K_all : Set Ω := Set.pi univ fun t : Icc a b ↦ F t.val
  have hK_all_compact : IsCompact K_all := isCompact_univ_pi fun t ↦ h_comp t.val t.property
  have hK_all_closed : IsClosed K_all :=
    isClosed_set_pi fun t _ ↦ (h_comp t.val t.property).isClosed
  let K : Finset (Icc a b) → Set Ω := fun P ↦
    K_all ∩ {g : Ω | g ⟨t₀, ht₀⟩ = x₀ ∧
      ∀ u ∈ P, ∀ v ∈ P, u.val ≤ v.val →
        edist (g u) (g v) ≤ eVariationOn (compactHull F h_ne h_comp x₀) (Icc u.val v.val)}
  have hK_closed : ∀ P, IsClosed (K P) := by
    intro P
    dsimp only [K]
    rw [ofPred_and]
    refine hK_all_closed.inter <|
      (isClosed_eq (continuous_apply (⟨t₀, ht₀⟩ : Icc a b)) continuous_const).inter ?_
    have h_eq : {g : Ω | ∀ u ∈ P, ∀ v ∈ P, u.val ≤ v.val →
        edist (g u) (g v) ≤ eVariationOn (compactHull F h_ne h_comp x₀) (Icc u.val v.val)} =
        ⋂ u ∈ P, ⋂ v ∈ P, ⋂ (_ : u.val ≤ v.val),
          {g : Ω | edist (g u) (g v) ≤
            eVariationOn (compactHull F h_ne h_comp x₀) (Icc u.val v.val)} := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter]
    rw [h_eq]
    refine isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦
      isClosed_iInter fun (_ : u.val ≤ v.val) ↦ ?_
    exact isClosed_le ((continuous_apply u).edist (continuous_apply v)) continuous_const
  have hK_compact : ∀ P, IsCompact (K P) := fun P ↦
    hK_all_compact.of_isClosed_subset (hK_closed P) inter_subset_left
  have hK_directed : Directed (· ⊇ ·) K := by
    intro P₁ P₂
    refine ⟨P₁ ∪ P₂, ?_, ?_⟩
    · rintro g ⟨hg_all, hg₀, hg_ed⟩
      exact ⟨hg_all, hg₀, fun u hu v hv huv ↦
        hg_ed u (Finset.mem_union_left P₂ hu) v (Finset.mem_union_left P₂ hv) huv⟩
    · rintro g ⟨hg_all, hg₀, hg_ed⟩
      exact ⟨hg_all, hg₀, fun u hu v hv huv ↦
        hg_ed u (Finset.mem_union_right P₁ hu) v (Finset.mem_union_right P₁ hv) huv⟩
  have hK_nonempty : ∀ P, (K P).Nonempty := by
    intro P
    let Q : Finset (Icc a b) := insert ⟨t₀, ht₀⟩ P
    have hQ_ne : Q.Nonempty := ⟨⟨t₀, ht₀⟩, Finset.mem_insert_self _ _⟩
    let n : ℕ := Q.card - 1
    have hcard : Q.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hQ_ne)).symm
    let iso : Fin (n + 1) ≃o Q := Q.orderIsoOfFin hcard
    let s : Fin (n + 1) → Icc a b := fun i ↦ (iso i).val
    have hs_mono : Monotone s := fun i j hij ↦ iso.monotone hij
    let k : Fin (n + 1) := iso.symm ⟨⟨t₀, ht₀⟩, Finset.mem_insert_self _ _⟩
    have hsk : (s k).val = t₀ := by
      simp [s, k]
    obtain ⟨y, hy_mem, hyk, hy_adj⟩ := exists_grid_adjacent_selection (h_ne := h_ne)
      (h_comp := h_comp) (x₀ := x₀) s hs_mono k (hsk.symm ▸ hx₀)
    have hy_all : ∀ i j : Fin (n + 1), i ≤ j →
        edist (y i) (y j) ≤ eVariationOn (compactHull F h_ne h_comp x₀) (Icc (s i).val (s j).val) :=
      fun _ _ hij ↦ edist_le_of_adjacent_eVariationOn hs_mono hy_adj hij
    let g : Ω := fun t ↦
      if ht : t ∈ Q then
        y (iso.symm ⟨t, ht⟩)
      else
        (h_ne t.val t.property).choose
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t _
      dsimp only [g]
      split_ifs with ht
      · have hst : (s (iso.symm ⟨t, ht⟩)).val = t.val := by simp [s]
        simpa only [hst] using hy_mem (iso.symm ⟨t, ht⟩)
      · exact (h_ne t.val t.property).choose_spec
    · have ht₀Q : (⟨t₀, ht₀⟩ : Icc a b) ∈ Q := Finset.mem_insert_self _ _
      simp only [g, ht₀Q, ↓reduceDIte]
      exact hyk
    · intro u hu v hv huv
      have huQ : u ∈ Q := Finset.mem_insert_of_mem hu
      have hvQ : v ∈ Q := Finset.mem_insert_of_mem hv
      have h_le_Q : (⟨u, huQ⟩ : Q) ≤ ⟨v, hvQ⟩ := huv
      have h_iso_le : iso.symm ⟨u, huQ⟩ ≤ iso.symm ⟨v, hvQ⟩ := iso.symm.monotone h_le_Q
      have hsu : (s (iso.symm ⟨u, huQ⟩)).val = u.val := by simp [s]
      have hsv : (s (iso.symm ⟨v, hvQ⟩)).val = v.val := by simp [s]
      simp only [g, huQ, hvQ, ↓reduceDIte]
      simpa only [hsu, hsv] using hy_all _ _ h_iso_le
  have h_nonempty_Icc : Nonempty (Icc a b) := (nonempty_Icc.mpr hab).to_subtype
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_directed hK_nonempty hK_compact hK_closed
  rw [mem_iInter] at hg
  refine ⟨fun t ↦ if ht : t ∈ Icc a b then g ⟨t, ht⟩ else x₀, ?_, ?_, ?_⟩
  · intro t ht
    simp only [ht, ↓reduceDIte]
    exact (hg ∅).1 ⟨t, ht⟩ (mem_univ _)
  · simp only [ht₀, ↓reduceDIte]
    exact (hg ∅).2.1
  · intro u hu v hv huv
    simp only [hu, hv, ↓reduceDIte]
    let P : Finset (Icc a b) := {⟨u, hu⟩, ⟨v, hv⟩}
    exact (hg P).2.2 ⟨u, hu⟩ (Finset.mem_insert_self _ _)
      ⟨v, hv⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv

/-- **Bounded-variation selection corollary.** If the induced `NonemptyCompacts X`-valued map
`F_nc` has bounded variation on `[a, b]`, then there exists a selection `f : ℝ → X` with
`f t ∈ F t` on `[a, b]`, `f t₀ = x₀`, `BoundedVariationOn f [a, b]`, and
`eVariationOn f [a, b] ≤ eVariationOn F_nc [a, b]`. -/
theorem exists_boundedVariationOn_selection
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Set X}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₀ : X} (hx₀ : x₀ ∈ F t₀)
    (h_bv : BoundedVariationOn
      (fun t : ℝ ↦ (if ht : t ∈ Icc a b then ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
        else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩ : NonemptyCompacts X))
      (Icc a b)) :
    let F_nc : ℝ → NonemptyCompacts X := fun t ↦ if ht : t ∈ Icc a b then
      ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩ else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩
    ∃ f : ℝ → X,
      (∀ t ∈ Icc a b, f t ∈ F t) ∧
      f t₀ = x₀ ∧
      BoundedVariationOn f (Icc a b) ∧
      eVariationOn f (Icc a b) ≤ eVariationOn F_nc (Icc a b) := by
  intro F_nc
  obtain ⟨f, hf_mem, hf_t₀, hf_edist⟩ :=
    exists_selection_edist_le_eVariationOn hab h_ne h_comp ht₀ hx₀
  have h_var : eVariationOn f (Icc a b) ≤ eVariationOn F_nc (Icc a b) :=
    eVariationOn_le_of_edist_le_eVariationOn hf_edist
  exact ⟨f, hf_mem, hf_t₀, ne_top_of_le_ne_top h_bv h_var, h_var⟩

/-- **Lipschitz selection corollary.** If the induced `NonemptyCompacts X`-valued map `F_nc` is
`K`-Lipschitz on `[a, b]`, then there exists a `K`-Lipschitz selection `f : ℝ → X` on `[a, b]`
with `f t₀ = x₀`. -/
theorem exists_lipschitzOnWith_selection
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Set X}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₀ : X} (hx₀ : x₀ ∈ F t₀)
    {K : ℝ≥0}
    (h_lip : LipschitzOnWith K
      (fun t : ℝ ↦ (if ht : t ∈ Icc a b then ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
        else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩ : NonemptyCompacts X))
      (Icc a b)) :
    ∃ f : ℝ → X,
      (∀ t ∈ Icc a b, f t ∈ F t) ∧
      f t₀ = x₀ ∧
      LipschitzOnWith K f (Icc a b) := by
  obtain ⟨f, hf_mem, hf_t₀, hf_edist⟩ :=
    exists_selection_edist_le_eVariationOn hab h_ne h_comp ht₀ hx₀
  refine ⟨f, hf_mem, hf_t₀, fun u hu v hv ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [edist_comm, edist_comm u v]
    exact this v hv u hu (le_of_not_ge huv)
  calc edist (f u) (f v)
      ≤ eVariationOn
          (fun t : ℝ ↦ (if ht : t ∈ Icc a b then ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
            else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩ : NonemptyCompacts X))
          (Icc u v) := hf_edist u hu v hv huv
    _ ≤ K * eVariationOn id (Icc u v) :=
        h_lip.comp_eVariationOn_le (fun _ hx ↦ Icc_subset_Icc hu.1 hv.2 hx)
    _ = K * ENNReal.ofReal (v - u) := by rw [eVariationOn_id_Icc]
    _ = K * edist u v := by
        rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]

/-- **Continuous bounded-variation selection corollary.** If the induced `NonemptyCompacts X`-valued
map `F_nc` is both continuous and of bounded variation on `[a, b]`, then there exists a continuous
bounded-variation selection `f : ℝ → X` on `[a, b]` with `f t₀ = x₀` and
`eVariationOn f [a, b] ≤ eVariationOn F_nc [a, b]`. -/
theorem exists_continuousOn_boundedVariationOn_selection
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Set X}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₀ : X} (hx₀ : x₀ ∈ F t₀)
    (h_cont : ContinuousOn
      (fun t : ℝ ↦ (if ht : t ∈ Icc a b then ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
        else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩ : NonemptyCompacts X))
      (Icc a b))
    (h_bv : BoundedVariationOn
      (fun t : ℝ ↦ (if ht : t ∈ Icc a b then ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
        else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩ : NonemptyCompacts X))
      (Icc a b)) :
    let F_nc : ℝ → NonemptyCompacts X := fun t ↦ if ht : t ∈ Icc a b then
      ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩ else ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩
    ∃ f : ℝ → X,
      (∀ t ∈ Icc a b, f t ∈ F t) ∧
      f t₀ = x₀ ∧
      ContinuousOn f (Icc a b) ∧
      BoundedVariationOn f (Icc a b) ∧
      eVariationOn f (Icc a b) ≤ eVariationOn F_nc (Icc a b) := by
  intro F_nc
  obtain ⟨f, hf_mem, hf_t₀, hf_edist⟩ :=
    exists_selection_edist_le_eVariationOn hab h_ne h_comp ht₀ hx₀
  have h_var : eVariationOn f (Icc a b) ≤ eVariationOn F_nc (Icc a b) :=
    eVariationOn_le_of_edist_le_eVariationOn hf_edist
  exact ⟨f, hf_mem, hf_t₀,
    continuousOn_of_edist_le_eVariationOn h_cont h_bv hf_edist,
    ne_top_of_le_ne_top h_bv h_var, h_var⟩

/-- **Singleton base-case witness.** For a singleton-valued map `F t = {g t}` on `[a, b]`, any
regular selection coincides with `g` on `[a, b]` and has the exact same total variation on `[a, b]`
as the induced `NonemptyCompacts X`-valued map. -/
theorem exists_singleton_selection_eq
    {a b : ℝ} (hab : a ≤ b) (g : ℝ → X) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    let F : ℝ → Set X := fun t ↦ {g t}
    let F_nc : ℝ → NonemptyCompacts X := fun t ↦
      if t ∈ Icc a b then
        ⟨⟨F t, isCompact_singleton⟩, singleton_nonempty (g t)⟩
      else
        ⟨⟨{g t₀}, isCompact_singleton⟩, singleton_nonempty (g t₀)⟩
    ∃ f : ℝ → X,
      EqOn f g (Icc a b) ∧
      f t₀ = g t₀ ∧
      eVariationOn f (Icc a b) = eVariationOn F_nc (Icc a b) := by
  intro F F_nc
  obtain ⟨f, hf_mem, hf_t₀, _⟩ := exists_selection_edist_le_eVariationOn hab (F := F)
    (fun t _ ↦ singleton_nonempty (g t)) (fun _ _ ↦ isCompact_singleton) ht₀ (mem_singleton (g t₀))
  have h_eqOn : EqOn f g (Icc a b) := fun t ht ↦ mem_singleton_iff.mp (hf_mem t ht)
  have h_iso : eVariationOn (fun t ↦ ({g t} : NonemptyCompacts X)) (Icc a b) =
      eVariationOn g (Icc a b) := by
    apply le_antisymm
    · refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
      have h_sum : ∑ i ∈ Finset.range n,
          edist ({g (u (i + 1))} : NonemptyCompacts X) {g (u i)} =
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) :=
        Finset.sum_congr rfl fun i _ ↦ NonemptyCompacts.isometry_singleton.edist_eq _ _
      rw [h_sum]
      exact eVariationOn.sum_le hu_mono hu_mem
    · refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
      have h_sum : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) =
          ∑ i ∈ Finset.range n,
            edist ({g (u (i + 1))} : NonemptyCompacts X) {g (u i)} :=
        Finset.sum_congr rfl fun i _ ↦ (NonemptyCompacts.isometry_singleton.edist_eq _ _).symm
      rw [h_sum]
      exact eVariationOn.sum_le (f := fun t ↦ ({g t} : NonemptyCompacts X)) hu_mono hu_mem
  have h_fnc : EqOn F_nc (fun t ↦ ({g t} : NonemptyCompacts X)) (Icc a b) := by
    intro t ht
    ext x
    simp only [F_nc, F, ht, ↓reduceIte]
    rfl
  have h_fnc_var : eVariationOn F_nc (Icc a b) =
      eVariationOn (fun t ↦ ({g t} : NonemptyCompacts X)) (Icc a b) :=
    eVariationOn.congr h_fnc
  refine ⟨f, h_eqOn, hf_t₀, ?_⟩
  rw [eVariationOn.congr h_eqOn, h_fnc_var, h_iso]

/-- **Non-compact sharpness counterexample.** Without compactness of the fiber sets, a bounded
nonempty set-valued map `F : ℝ → Set ℝ` on `[0, 1]` with `F 0 = [0, 1]` and `F t = (0, 1]` for
`t > 0` satisfies `Metric.hausdorffDist (F s) (F t) = 0` for all `s, t ∈ [0, 1]`, yet admits no
selection `f` with `f 0 = 0` and `eVariationOn f [0, 1] ≤ 0`. -/
theorem not_exists_boundedVariationOn_selection_Ioc :
    let F : ℝ → Set ℝ := fun t ↦ if t = 0 then Icc 0 1 else Ioc 0 1
    (∀ t ∈ Icc (0 : ℝ) 1, (F t).Nonempty) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, hausdorffDist (F s) (F t) = 0) ∧
    (0 : ℝ) ∈ F 0 ∧
    ¬ ∃ f : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ F t) ∧
      f 0 = 0 ∧
      eVariationOn f (Icc (0 : ℝ) 1) ≤ 0 := by
  intro F
  have h_closure : ∀ t : ℝ, closure (F t) = Icc 0 1 := by
    intro t
    dsimp only [F]
    split_ifs
    · exact isClosed_Icc.closure_eq
    · exact closure_Ioc zero_ne_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _
    dsimp only [F]
    split_ifs
    · exact ⟨0, left_mem_Icc.mpr zero_le_one⟩
    · exact ⟨1, right_mem_Ioc.mpr zero_lt_one⟩
  · intro s _ t _
    rw [← hausdorffDist_closure, h_closure s, h_closure t, hausdorffDist_self_zero]
  · simp [F]
  · rintro ⟨f, hf_mem, hf0, hf_var⟩
    have hf1 : f 1 ∈ Ioc (0 : ℝ) 1 := by
      have h1 := hf_mem 1 (right_mem_Icc.mpr zero_le_one)
      simpa [F] using h1
    have h_pos : (0 : ℝ≥0∞) < edist (f 0) (f 1) := by
      rw [hf0, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hf1.1]
      exact ENNReal.ofReal_pos.mpr hf1.1
    have h_le : edist (f 0) (f 1) ≤ eVariationOn f (Icc (0 : ℝ) 1) :=
      eVariationOn.edist_le f (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    exact not_lt_of_ge (h_le.trans hf_var) h_pos

end MainTheorems

end SetValuedMap
