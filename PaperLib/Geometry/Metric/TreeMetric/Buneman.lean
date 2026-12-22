/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Metric.TreeMetric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Geometry.Metric.TreeMetric.Surgery

/-!
# The Four-Point Condition and Buneman's Theorem

This module defines Gromov's symmetric four-point condition (`Metric.FourPointCondition`),
establishes its equivalence with Gromov $0$-hyperbolicity, its pullback invariance along
isometries, and its pairwise-distinct reduction on pseudometric spaces, and proves **Buneman's
Theorem** characterizing finite metric spaces satisfying the four-point condition as precisely
those admitting an isometric embedding into a finite positive-edge-weighted tree (and equivalently
into a metric tree `Metric.IsRealTree` in the same universe). We conclude with concrete nontrivial
positive (weighted $4$-star / tripod) and negative ($4$-cycle $C_4$) witnesses.

## Main declarations

- `Metric.FourPointCondition`, `Metric.fourPointCondition_def`, `Metric.fourPointCondition_iff`,
  `Isometry.fourPointCondition`, `Metric.fourPointCondition_of_pairwise_ne`,
  `Metric.fourPointCondition_iff_distinct`, `Metric.fourPointCondition_iff_max_attained_twice`,
  `Metric.IsRealTree.fourPointCondition`,
  `Metric.fourPointCondition_iff_isGromovHyperbolicWith_zero`: four-point condition API and
  equivalence with Gromov $0$-hyperbolicity.
- `Metric.exists_isometry_weightedMetric_of_fourPointCondition`,
  `Metric.fourPointCondition_iff_exists_isometry_weightedMetric`,
  `Metric.exists_isometry_isRealTree_of_fourPointCondition`,
  `Metric.fourPointCondition_iff_exists_isometry_isRealTree`: **Buneman's Theorem** for finite
  metric spaces (including empty and small cardinalities).
- `Metric.starFourWeight`, `Metric.isPosEdgeWeight_starFourWeight`,
  `Metric.fourPointCondition_starGraph_four`, `Metric.not_fourPointCondition_cycleGraph_four`,
  `Metric.not_exists_isometry_weightedMetric_cycleGraph_four`,
  `Metric.not_exists_isometry_isRealTree_cycleGraph_four`: concrete weighted-tripod positive
  witness and $4$-cycle negative witnesses.

## References

* Francisco Arrepol, Mauricio Soto-Gomez, Christopher Thraves Caro, *Robinson spaces and their
  representation in low-dimensional metric spaces*, arXiv:2602.21023 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Metric

/-! ### The Four-Point Condition -/

section FourPointCondition

/-- A space `X` with a distance function satisfies Gromov's symmetric *four-point condition* if
for all `x, y, u, v : X`,
`dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u)`. -/
@[expose]
def FourPointCondition (X : Type*) [Dist X] : Prop :=
  ∀ x y u v : X, dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u)

theorem fourPointCondition_def (X : Type*) [Dist X] :
    FourPointCondition X =
      ∀ x y u v : X, dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u) :=
  rfl

@[simp, grind =]
theorem fourPointCondition_iff {X : Type*} [Dist X] :
    FourPointCondition X ↔
      ∀ x y u v : X, dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u) :=
  Iff.rfl

/-- Pullback of the four-point condition along any isometry between pseudometric spaces. -/
theorem _root_.Isometry.fourPointCondition {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hY : FourPointCondition Y) :
    FourPointCondition X := fun x y u v ↦ by
  simpa only [hf.dist_eq] using hY (f x) (f y) (f u) (f v)

/-- On a pseudometric space, the four-point inequality holds automatically whenever two of the
four points coincide, so checking pairwise distinct quadruples suffices. -/
theorem fourPointCondition_of_pairwise_ne {X : Type*} [PseudoMetricSpace X]
    (h : ∀ ⦃x y u v : X⦄, x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
      dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u)) :
    FourPointCondition X := by
  intro x y u v
  by_cases hxy : x = y
  · subst hxy
    refine le_max_of_le_left ?_
    simpa only [dist_self, zero_add, dist_comm x u] using dist_triangle u x v
  by_cases hxu : x = u
  · subst hxu
    refine le_max_of_le_right ?_
    rw [dist_comm y x, add_comm (dist x v)]
  by_cases hxv : x = v
  · subst hxv
    refine le_max_of_le_left ?_
    rw [dist_comm u x, dist_comm y x, add_comm (dist x u)]
  by_cases hyu : y = u
  · subst hyu
    exact le_max_of_le_left le_rfl
  by_cases hyv : y = v
  · subst hyv
    refine le_max_of_le_right ?_
    rw [dist_comm u y]
  by_cases huv : u = v
  · subst huv
    refine le_max_of_le_left ?_
    simpa only [dist_self, add_zero, dist_comm u y] using dist_triangle x u y
  exact h hxy hxu hxv hyu hyv huv

private lemma three_four_point_of_all {X : Type*} [PseudoMetricSpace X]
    (hX : FourPointCondition X) (x y u v : X) :
    dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u) ∧
      dist x u + dist y v ≤ max (dist x y + dist u v) (dist x v + dist y u) ∧
      dist x v + dist y u ≤ max (dist x y + dist u v) (dist x u + dist y v) := by
  refine ⟨hX x y u v, by simpa only [dist_comm y u] using hX x u y v, ?_⟩
  have h3 := hX x v u y
  rwa [dist_comm u y, dist_comm v y, dist_comm v u, max_comm] at h3

private lemma le_max_three_iff_max_attained_twice {a b c : ℝ} :
    (a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b) ↔
      let m := max a (max b c)
      (a = m ∧ b = m) ∨ (a = m ∧ c = m) ∨ (b = m ∧ c = m) := by
  dsimp only
  set m := max a (max b c) with hm_def
  have ha : a ≤ m := le_max_left a (max b c)
  have hb : b ≤ m := (le_max_left b c).trans (le_max_right a (max b c))
  have hc : c ≤ m := (le_max_right b c).trans (le_max_right a (max b c))
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, ?_⟩
  · rcases max_choice a (max b c) with hm | hm
    · have hma : m = a := hm_def.trans hm
      rcases le_max_iff.mp h1 with hab | hac
      exacts [Or.inl ⟨hma.symm, le_antisymm hb (by linarith)⟩,
        Or.inr (Or.inl ⟨hma.symm, le_antisymm hc (by linarith)⟩)]
    · rcases max_choice b c with hbc | hbc
      · have hmb : m = b := hm_def.trans (hm.trans hbc)
        rcases le_max_iff.mp h2 with hba | hbc'
        exacts [Or.inl ⟨le_antisymm ha (by linarith), hmb.symm⟩,
          Or.inr (Or.inr ⟨hmb.symm, le_antisymm hc (by linarith)⟩)]
      · have hmc : m = c := hm_def.trans (hm.trans hbc)
        rcases le_max_iff.mp h3 with hca | hcb
        exacts [Or.inr (Or.inl ⟨le_antisymm ha (by linarith), hmc.symm⟩),
          Or.inr (Or.inr ⟨le_antisymm hb (by linarith), hmc.symm⟩)]
  · rintro (⟨ham, hbm⟩ | ⟨ham, hcm⟩ | ⟨hbm, hcm⟩)
    · exact ⟨le_max_of_le_left (by linarith), le_max_of_le_left (by linarith),
        le_max_of_le_left (by linarith)⟩
    · exact ⟨le_max_of_le_right (by linarith), le_max_of_le_right (by linarith),
        le_max_of_le_left (by linarith)⟩
    · exact ⟨le_max_of_le_left (by linarith), le_max_of_le_right (by linarith),
        le_max_of_le_right (by linarith)⟩

/-- A pseudometric space satisfies the four-point condition if and only if the symmetric triple of
four-point inequalities holds on every quadruple of pairwise distinct points. -/
theorem fourPointCondition_iff_distinct {X : Type*} [PseudoMetricSpace X] :
    FourPointCondition X ↔
      ∀ ⦃x y u v : X⦄, x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
        (dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u) ∧
         dist x u + dist y v ≤ max (dist x y + dist u v) (dist x v + dist y u) ∧
         dist x v + dist y u ≤ max (dist x y + dist u v) (dist x u + dist y v)) := by
  refine ⟨fun hX x y u v _ _ _ _ _ _ ↦ three_four_point_of_all hX x y u v, fun h ↦ ?_⟩
  exact fourPointCondition_of_pairwise_ne fun x y u v hxy hxu hxv hyu hyv huv ↦
    (h hxy hxu hxv hyu hyv huv).1

/-- Among the three pairwise distance sums `dist x y + dist u v`, `dist x u + dist y v`, and
`dist x v + dist y u` on any four points, the maximum is attained at least twice if and only if
`X` satisfies the four-point condition. -/
theorem fourPointCondition_iff_max_attained_twice {X : Type*} [PseudoMetricSpace X] :
    FourPointCondition X ↔
      ∀ x y u v : X,
        let a := dist x y + dist u v
        let b := dist x u + dist y v
        let c := dist x v + dist y u
        let m := max a (max b c)
        (a = m ∧ b = m) ∨ (a = m ∧ c = m) ∨ (b = m ∧ c = m) := by
  refine ⟨fun hX x y u v ↦ le_max_three_iff_max_attained_twice.mp
    (three_four_point_of_all hX x y u v), fun h x y u v ↦ ?_⟩
  exact (le_max_three_iff_max_attained_twice.mpr (h x y u v)).1

/-- A pseudometric space satisfies the four-point condition if and only if it is Gromov
$0$-hyperbolic. -/
theorem fourPointCondition_iff_isGromovHyperbolicWith_zero (X : Type*) [PseudoMetricSpace X] :
    FourPointCondition X ↔ IsGromovHyperbolicWith 0 X := by
  rw [isGromovHyperbolicWith_iff_four_point, fourPointCondition_def]
  simp

/-- Every metric tree (`Metric.IsRealTree`) satisfies the four-point condition. -/
theorem IsRealTree.fourPointCondition (T : Type*) [MetricSpace T] [IsRealTree T] :
    FourPointCondition T :=
  (fourPointCondition_iff_isGromovHyperbolicWith_zero T).mpr IsRealTree.isGromovHyperbolicWith_zero

end FourPointCondition

/-! ### Buneman's Theorem -/

section Buneman

universe u

private def optionFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv y := by refine Fin.cases ?_ ?_ y <;> simp

private lemma transport_weightedTree_equiv {V W : Type*} (e : V ≃ W) {T : SimpleGraph V}
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    ∃ (T' : SimpleGraph W) (_ : T'.IsTree) (w' : W → W → ℝ) (_ : T'.IsPosEdgeWeight w'),
      ∀ a b : V, T'.weightedDist w' (e a) (e b) = T.weightedDist w a b := by
  let T' : SimpleGraph W := T.comap e.symm
  let φ : T ≃g T' := ⟨e, fun {x y} ↦ by simp [T', SimpleGraph.comap_adj]⟩
  have hT' : T'.IsTree := φ.isTree_iff.mp hT
  let w' : W → W → ℝ := fun x y ↦ w (e.symm x) (e.symm y)
  have hw' : T'.IsPosEdgeWeight w' := by
    refine ⟨fun x y hxy ↦ hw.pos ?_, fun x y ↦ hw.symm _ _⟩
    simpa [T', SimpleGraph.comap_adj] using hxy
  refine ⟨T', hT', w', hw', fun a b ↦ ?_⟩
  let q : T'.Walk (e a) (e b) := (hT.uniquePath a b).map φ.toHom
  have hq_path : q.IsPath := (hT.uniquePath_isPath a b).map e.injective
  have hq_eq : q = hT'.uniquePath (e a) (e b) := hT'.uniquePath_eq_of_isPath hq_path
  have hwt : ∀ {u v : V} (p : T.Walk u v), (p.map φ.toHom).weight w' = p.weight w := by
    intro u v p
    induction p with
    | nil => rfl
    | cons _ r ih =>
      rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.weight_cons, ih,
        SimpleGraph.Walk.weight_cons]
      simp [w', φ]
  rw [hT'.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw'.nonneg h), ← hq_eq, hwt,
    hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h)]

private lemma walk_split_at_weight {V : Type*} {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y) :
    ∀ {a b : V} (p : T.Walk a b) {α : ℝ}, 0 ≤ α → α ≤ p.weight w →
      (∃ (c : V) (p₁ : T.Walk a c) (p₂ : T.Walk c b), p = p₁.append p₂ ∧ p₁.weight w = α) ∨
      (∃ (u₁ u₂ : V) (hadj : T.Adj u₁ u₂) (q₁ : T.Walk a u₁) (q₂ : T.Walk u₂ b),
        p = q₁.append (.cons hadj q₂) ∧ q₁.weight w < α ∧ α < q₁.weight w + w u₁ u₂)
  | a, _, .nil, α, h0, hle => by
    have hα : α = 0 := le_antisymm (by simpa using hle) h0
    exact Or.inl ⟨a, .nil, .nil, rfl, hα.symm⟩
  | a, b, .cons (v := a') hadj q, α, h0, hle => by
    by_cases hα0 : α = 0
    · exact Or.inl ⟨a, .nil, .cons hadj q, rfl, hα0.symm⟩
    have hα_pos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hα0)
    by_cases hlt : α < w a a'
    · exact Or.inr ⟨a, a', hadj, .nil, q, rfl, by simpa using hα_pos, by simpa using hlt⟩
    · have hwa : w a a' ≤ α := not_lt.mp hlt
      have hq_le : α - w a a' ≤ q.weight w := by
        rw [SimpleGraph.Walk.weight_cons] at hle
        linarith
      rcases walk_split_at_weight hw q (sub_nonneg.mpr hwa) hq_le with
        ⟨c, p₁, p₂, hq_eq, hp₁⟩ | ⟨u₁, u₂, h₁₂, q₁, q₂, hq_eq, hq1, hq2⟩
      · refine Or.inl ⟨c, .cons hadj p₁, p₂, ?_, ?_⟩
        · rw [hq_eq, SimpleGraph.Walk.cons_append]
        · rw [SimpleGraph.Walk.weight_cons, hp₁]; ring
      · refine Or.inr ⟨u₁, u₂, h₁₂, .cons hadj q₁, q₂, ?_, ?_, ?_⟩
        · rw [hq_eq, SimpleGraph.Walk.cons_append]
        · rw [SimpleGraph.Walk.weight_cons]; linarith
        · rw [SimpleGraph.Walk.weight_cons]; linarith

private lemma dist_eq_sub_of_fourPoint {M : Type*} [PseudoMetricSpace M] (hM : FourPointCondition M)
    {a b c x : M} {α β : ℝ} (hac : dist a c = α) (hcb : dist c b = β) (hab : dist a b = α + β)
    (hle : α ≤ gromovProduct a b x) : dist c x = dist a x - α := by
  have htri := dist_triangle a c x
  have hfp := hM a b c x
  have hgp : α + dist b x ≤ dist a x + β := by
    rw [gromovProduct_eq, hab] at hle
    linarith
  have hmax : max (dist a c + dist b x) (dist a x + dist c b) = dist a x + β := by
    rw [hac, hcb]
    exact max_eq_right hgp
  rw [hab, dist_comm b c, hmax] at hfp
  linarith

private lemma extend_tree_with_point {X : Type u} [MetricSpace X] {z : X}
    {m₁ : ℕ} {T₁ : SimpleGraph (Fin m₁)} (hT₁ : T₁.IsTree) {w₁ : Fin m₁ → Fin m₁ → ℝ}
    (hw₁ : T₁.IsPosEdgeWeight w₁) (f₁ : {x : X // x ≠ z} → Fin m₁)
    (hf₁ : ∀ x y : {x : X // x ≠ z}, T₁.weightedDist w₁ (f₁ x) (f₁ y) = dist x.val y.val)
    {v_c : Fin m₁} {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hvc : ∀ x : {x : X // x ≠ z}, T₁.weightedDist w₁ v_c (f₁ x) = dist z x.val - ℓ) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (_ : T.IsTree) (w : Fin m → Fin m → ℝ)
      (_ : T.IsPosEdgeWeight w) (f : X → Fin m),
      ∀ u v : X, T.weightedDist w (f u) (f v) = dist u v := by
  classical
  by_cases hℓ : ℓ = 0
  · refine ⟨m₁, T₁, hT₁, w₁, hw₁, fun u ↦ if hu : u = z then v_c else f₁ ⟨u, hu⟩, fun u v ↦ ?_⟩
    by_cases hu : u = z <;> by_cases hv : v = z
    · subst hu; subst hv
      simp [SimpleGraph.weightedDist_self (fun _ _ h ↦ hw₁.nonneg h)]
    · subst hu
      simp only [↓reduceDIte, hv]
      rw [hvc ⟨v, hv⟩, hℓ, sub_zero]
    · subst hv
      simp only [hu, ↓reduceDIte]
      rw [SimpleGraph.weightedDist_symm hw₁.symm, hvc ⟨u, hu⟩, hℓ, sub_zero, dist_comm]
    · simp only [hu, ↓reduceDIte, hv]
      exact hf₁ ⟨u, hu⟩ ⟨v, hv⟩
  · have hℓ_pos : 0 < ℓ := lt_of_le_of_ne hℓ0 (Ne.symm hℓ)
    obtain ⟨T, hT, w, hw, hdist⟩ := transport_weightedTree_equiv (optionFinEquiv m₁)
      (hT₁.attachOptionLeaf v_c) (hw₁.attachOptionLeaf v_c hℓ_pos)
    let f : X → Fin (m₁ + 1) := fun u ↦
      optionFinEquiv m₁ (if hu : u = z then none else some (f₁ ⟨u, hu⟩))
    refine ⟨m₁ + 1, T, hT, w, hw, f, fun u v ↦ ?_⟩
    have hw₁0 : ∀ ⦃a b : Fin m₁⦄, T₁.Adj a b → 0 ≤ w₁ a b := fun _ _ h ↦ hw₁.nonneg h
    by_cases hu : u = z <;> by_cases hv : v = z
    · subst hu; subst hv
      simp [SimpleGraph.weightedDist_self (fun _ _ h ↦ hw.nonneg h)]
    · subst hu
      simp only [f, ↓reduceDIte, hv]
      rw [hdist, SimpleGraph.weightedDist_attachOptionLeaf_none_some hT₁ hw₁0 v_c hℓ0 (f₁ ⟨v, hv⟩),
        hvc ⟨v, hv⟩]
      ring
    · subst hv
      simp only [f, hu, ↓reduceDIte]
      rw [SimpleGraph.weightedDist_symm hw.symm, hdist,
        SimpleGraph.weightedDist_attachOptionLeaf_none_some hT₁ hw₁0 v_c hℓ0 (f₁ ⟨u, hu⟩),
        hvc ⟨u, hu⟩, dist_comm]
      ring
    · simp only [f, hu, ↓reduceDIte, hv]
      rw [hdist, SimpleGraph.weightedDist_attachOptionLeaf_some_some hT₁ hw₁0 v_c hℓ0,
        hf₁ ⟨u, hu⟩ ⟨v, hv⟩]

private lemma exists_weightedTree_embedding_card :
    ∀ n : ℕ, ∀ (X : Type u) [Fintype X] [MetricSpace X], Fintype.card X = n →
      FourPointCondition X →
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (_ : T.IsTree) (w : Fin m → Fin m → ℝ)
        (_ : T.IsPosEdgeWeight w) (f : X → Fin m),
        ∀ u v : X, T.weightedDist w (f u) (f v) = dist u v
  | 0, X, _, _, hcard, _ => by
    have hem : IsEmpty X := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨1, ⊥, SimpleGraph.IsTree.of_subsingleton, fun _ _ ↦ 1,
      SimpleGraph.isPosEdgeWeight_const ⊥ one_pos, isEmptyElim, fun u ↦ isEmptyElim u⟩
  | 1, X, _, _, hcard, _ => by
    have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨1, ⊥, SimpleGraph.IsTree.of_subsingleton, fun _ _ ↦ 1,
      SimpleGraph.isPosEdgeWeight_const ⊥ one_pos, fun _ ↦ 0, fun u v ↦ by
      rw [Subsingleton.elim u v, dist_self,
        SimpleGraph.weightedDist_self (fun _ _ _ ↦ zero_le_one)]⟩
  | n + 2, X, instF, instM, hcard, hX => by
    classical
    obtain ⟨z⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    let X' : Type u := {x : X // x ≠ z}
    have hcard' : Fintype.card X' = n + 1 := by
      have hcompl : Fintype.card X' = Fintype.card X - Fintype.card {x : X // x = z} :=
        Fintype.card_subtype_compl (· = z)
      have h2 : Fintype.card {x : X // x = z} = 1 := Fintype.card_subtype_eq z
      omega
    have hX' : FourPointCondition X' :=
      (Isometry.of_dist_eq fun (_ _ : X') ↦ rfl :
        Isometry (Subtype.val : X' → X)).fourPointCondition hX
    obtain ⟨m₀, T₀, hT₀, w₀, hw₀, f₀, hf₀⟩ :=
      exists_weightedTree_embedding_card (n + 1) X' hcard' hX'
    have hneX' : Nonempty X' := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨⟨a₀, b₀⟩, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (X' × X'))
      (fun p : X' × X' ↦ gromovProduct z p.1.val p.2.val) Finset.univ_nonempty
    dsimp only at hmin
    set ℓ : ℝ := gromovProduct z a₀.val b₀.val
    set α : ℝ := dist z a₀.val - ℓ
    set β : ℝ := dist z b₀.val - ℓ
    have hℓ0 : 0 ≤ ℓ := gromovProduct_nonneg z a₀.val b₀.val
    have hα0 : 0 ≤ α := by
      have hle := hmin (a₀, a₀) (Finset.mem_univ _)
      dsimp only at hle
      rw [gromovProduct_self] at hle
      linarith
    have hβ0 : 0 ≤ β := by
      have hle := hmin (b₀, b₀) (Finset.mem_univ _)
      dsimp only at hle
      rw [gromovProduct_self] at hle
      linarith
    have hαβ : α + β = dist a₀.val b₀.val := by
      dsimp only [α, β, ℓ]
      rw [gromovProduct_eq]
      ring
    have hhyp : IsGromovHyperbolicWith 0 X :=
      (fourPointCondition_iff_isGromovHyperbolicWith_zero X).mp hX
    have hbranch : ∀ x : X',
        (dist z x.val - ℓ = dist a₀.val x.val - α ∧ α ≤ gromovProduct a₀.val b₀.val x.val) ∨
        (dist z x.val - ℓ = dist b₀.val x.val - β ∧ β ≤ gromovProduct b₀.val a₀.val x.val) := by
      intro x
      have hle1 : ℓ ≤ gromovProduct z a₀.val x.val := hmin (a₀, x) (Finset.mem_univ _)
      have hle2 : ℓ ≤ gromovProduct z x.val b₀.val := hmin (x, b₀) (Finset.mem_univ _)
      have hgp := hhyp.le_gromovProduct z a₀.val x.val b₀.val
      rw [sub_zero] at hgp
      have hmin_eq : min (gromovProduct z a₀.val x.val) (gromovProduct z x.val b₀.val) = ℓ :=
        le_antisymm hgp (le_min hle1 hle2)
      rcases min_choice (gromovProduct z a₀.val x.val) (gromovProduct z x.val b₀.val) with hL | hR
      · left
        have heq : gromovProduct z a₀.val x.val = ℓ := hL.symm.trans hmin_eq
        refine ⟨?_, ?_⟩
        · dsimp only [α]; rw [← heq, gromovProduct_eq]; ring
        · dsimp only [α]
          have heq_id : gromovProduct z a₀.val x.val - gromovProduct z x.val b₀.val =
              (dist z a₀.val - ℓ) - gromovProduct a₀.val b₀.val x.val := by
            dsimp only [ℓ]
            rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq, gromovProduct_eq,
              dist_comm x.val b₀.val]
            ring
          linarith
      · right
        have heq : gromovProduct z x.val b₀.val = ℓ := hR.symm.trans hmin_eq
        refine ⟨?_, ?_⟩
        · dsimp only [β]; rw [← heq, gromovProduct_eq, dist_comm x.val b₀.val]; ring
        · dsimp only [β]
          have heq_id : gromovProduct z x.val b₀.val - gromovProduct z a₀.val x.val =
              (dist z b₀.val - ℓ) - gromovProduct b₀.val a₀.val x.val := by
            dsimp only [ℓ]
            rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq, gromovProduct_eq,
              dist_comm b₀.val a₀.val, dist_comm x.val b₀.val]
            ring
          linarith
    have hvc_of_endpoints : ∀ {m₁ : ℕ} {T₁ : SimpleGraph (Fin m₁)} (hT₁ : T₁.IsTree)
        {w₁ : Fin m₁ → Fin m₁ → ℝ} (hw₁ : T₁.IsPosEdgeWeight w₁) (f₁ : X' → Fin m₁)
        (hf₁ : ∀ u v : X', T₁.weightedDist w₁ (f₁ u) (f₁ v) = dist u.val v.val)
        {v_c : Fin m₁} (ha : T₁.weightedDist w₁ v_c (f₁ a₀) = α)
        (hb : T₁.weightedDist w₁ v_c (f₁ b₀) = β) (x : X'),
        T₁.weightedDist w₁ v_c (f₁ x) = dist z x.val - ℓ := by
      intro m₁ T₁ hT₁ w₁ hw₁ f₁ hf₁ v_c ha hb x
      let _ : T₁.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
      let M₁ := T₁.WeightedMetric w₁ hT₁.connected hw₁
      have hfp₁ : FourPointCondition M₁ :=
        (fourPointCondition_iff_isGromovHyperbolicWith_zero M₁).mpr
          (hT₁.isGromovHyperbolicWith_zero_weightedMetric hw₁)
      have ha' : dist (⟨f₁ a₀⟩ : M₁) ⟨v_c⟩ = α := by
        rw [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.weightedDist_symm hw₁.symm, ha]
      have hb' : dist (⟨f₁ b₀⟩ : M₁) ⟨v_c⟩ = β := by
        rw [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.weightedDist_symm hw₁.symm, hb]
      have hab' : dist (⟨f₁ a₀⟩ : M₁) ⟨f₁ b₀⟩ = α + β := by
        rw [SimpleGraph.WeightedMetric.dist_eq, hf₁ a₀ b₀, hαβ]
      rcases hbranch x with ⟨hzx, hgp_x⟩ | ⟨hzx, hgp_x⟩
      · rw [hzx]
        have hgp' : α ≤ gromovProduct (⟨f₁ a₀⟩ : M₁) ⟨f₁ b₀⟩ ⟨f₁ x⟩ := by
          simpa only [gromovProduct_eq, SimpleGraph.WeightedMetric.dist_eq, hf₁] using hgp_x
        have hdist_eq := dist_eq_sub_of_fourPoint hfp₁ ha' hb hab' hgp'
        rw [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.WeightedMetric.dist_eq,
          hf₁ a₀ x] at hdist_eq
        exact hdist_eq
      · rw [hzx]
        have hgp' : β ≤ gromovProduct (⟨f₁ b₀⟩ : M₁) ⟨f₁ a₀⟩ ⟨f₁ x⟩ := by
          simpa only [gromovProduct_eq, SimpleGraph.WeightedMetric.dist_eq, hf₁] using hgp_x
        have hba' : dist (⟨f₁ b₀⟩ : M₁) ⟨f₁ a₀⟩ = β + α := by
          rw [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.weightedDist_symm hw₁.symm,
            hf₁ a₀ b₀, ← hαβ, add_comm]
        have hdist_eq := dist_eq_sub_of_fourPoint hfp₁ hb' ha hba' hgp'
        rw [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.WeightedMetric.dist_eq,
          hf₁ b₀ x] at hdist_eq
        exact hdist_eq
    have hf₀' : ∀ u v : X', T₀.weightedDist w₀ (f₀ u) (f₀ v) = dist u.val v.val := fun u v ↦
      (hf₀ u v).trans (Subtype.dist_eq u v)
    have hw₀0 : ∀ ⦃u v : Fin m₀⦄, T₀.Adj u v → 0 ≤ w₀ u v := fun _ _ h ↦ hw₀.nonneg h
    let p₀ := hT₀.uniquePath (f₀ a₀) (f₀ b₀)
    have hp₀_wt : p₀.weight w₀ = α + β := by
      rw [← hT₀.weightedDist_eq_uniquePath_weight hw₀0, hf₀' a₀ b₀, hαβ]
    rcases walk_split_at_weight hw₀0 p₀ hα0 (by linarith) with
      ⟨v_c, p₁, p₂, hp₀_eq, hp₁_wt⟩ | ⟨u₁, u₂, hadj, q₁, q₂, hp₀_eq, hq1_lt, hq1_gt⟩
    · have hp₁_path : p₁.IsPath := by
        have h := hT₀.uniquePath_isPath (f₀ a₀) (f₀ b₀)
        change p₀.IsPath at h
        rw [hp₀_eq] at h
        exact h.of_append_left
      have hp₂_path : p₂.IsPath := by
        have h := hT₀.uniquePath_isPath (f₀ a₀) (f₀ b₀)
        change p₀.IsPath at h
        rw [hp₀_eq] at h
        exact h.of_append_right
      have hvc_a : T₀.weightedDist w₀ v_c (f₀ a₀) = α := by
        rw [SimpleGraph.weightedDist_symm hw₀.symm,
          hT₀.weightedDist_eq_uniquePath_weight hw₀0, ← hT₀.uniquePath_eq_of_isPath hp₁_path,
          hp₁_wt]
      have hvc_b : T₀.weightedDist w₀ v_c (f₀ b₀) = β := by
        have hsum_w : p₁.weight w₀ + p₂.weight w₀ = α + β := by
          rw [← SimpleGraph.Walk.weight_append, ← hp₀_eq, hp₀_wt]
        rw [hT₀.weightedDist_eq_uniquePath_weight hw₀0, ← hT₀.uniquePath_eq_of_isPath hp₂_path]
        linarith
      exact extend_tree_with_point hT₀ hw₀ f₀ hf₀ hℓ0 (hvc_of_endpoints hT₀ hw₀ f₀ hf₀' hvc_a hvc_b)
    · let δ₁ : ℝ := α - q₁.weight w₀
      let δ₂ : ℝ := q₁.weight w₀ + w₀ u₁ u₂ - α
      have hδ₁ : 0 < δ₁ := sub_pos.mpr hq1_lt
      have hδ₂ : 0 < δ₂ := sub_pos.mpr hq1_gt
      have hsum : δ₁ + δ₂ = w₀ u₁ u₂ := by dsimp only [δ₁, δ₂]; ring
      have hp₀_path : p₀.IsPath := hT₀.uniquePath_isPath (f₀ a₀) (f₀ b₀)
      have hcons_eq : p₀ = (q₁.concat hadj).append q₂ := by
        rw [hp₀_eq, SimpleGraph.Walk.concat_eq_append, ← SimpleGraph.Walk.append_assoc]
        rfl
      have hq₁_path : q₁.IsPath := (hp₀_eq ▸ hp₀_path).of_append_left
      have hq₁_cat_path : (q₁.concat hadj).IsPath := (hcons_eq ▸ hp₀_path).of_append_left
      have hq₂_path : q₂.IsPath := (hcons_eq ▸ hp₀_path).of_append_right
      have hq₂_cons_path : (SimpleGraph.Walk.cons hadj q₂).IsPath :=
        (hp₀_eq ▸ hp₀_path).of_append_right
      have hdu1_a : T₀.weightedDist w₀ u₁ (f₀ a₀) = q₁.weight w₀ := by
        rw [hT₀.weightedDist_eq_uniquePath_weight hw₀0,
          ← hT₀.uniquePath_eq_of_isPath hq₁_path.reverse,
          SimpleGraph.Walk.weight_reverse hw₀.symm]
      have hdu2_a : T₀.weightedDist w₀ u₂ (f₀ a₀) = w₀ u₁ u₂ + q₁.weight w₀ := by
        rw [hT₀.weightedDist_eq_uniquePath_weight hw₀0,
          ← hT₀.uniquePath_eq_of_isPath hq₁_cat_path.reverse,
          SimpleGraph.Walk.weight_reverse hw₀.symm, SimpleGraph.Walk.weight_concat]
        ring
      have hdu2_b : T₀.weightedDist w₀ u₂ (f₀ b₀) = q₂.weight w₀ := by
        rw [hT₀.weightedDist_eq_uniquePath_weight hw₀0,
          ← hT₀.uniquePath_eq_of_isPath hq₂_path]
      have hdu1_b : T₀.weightedDist w₀ u₁ (f₀ b₀) = w₀ u₁ u₂ + q₂.weight w₀ := by
        rw [hT₀.weightedDist_eq_uniquePath_weight hw₀0,
          ← hT₀.uniquePath_eq_of_isPath hq₂_cons_path, SimpleGraph.Walk.weight_cons]
      let T₁ := T₀.subdivideOptionEdge u₁ u₂
      have hT₁ : T₁.IsTree := hT₀.subdivideOptionEdge hadj
      let w₁ := SimpleGraph.subdivideOptionEdgeWeight w₀ u₁ u₂ δ₁ δ₂
      have hw₁ : T₁.IsPosEdgeWeight w₁ := hw₀.subdivideOptionEdge u₁ u₂ hδ₁ hδ₂
      have hd₁_some :
          ∀ x y : X', T₁.weightedDist w₁ (some (f₀ x)) (some (f₀ y)) = dist x.val y.val := by
        intro x y
        rw [SimpleGraph.weightedDist_subdivideOptionEdge_some_some hT₀ hw₀ hadj hδ₁.le hδ₂.le hsum,
          hf₀' x y]
      have hnone_a : T₁.weightedDist w₁ none (some (f₀ a₀)) = α := by
        rw [SimpleGraph.weightedDist_subdivideOptionEdge_none_some hT₀ hw₀ hadj hδ₁.le hδ₂.le hsum,
          hdu1_a, hdu2_a]
        have hle_min : δ₁ + q₁.weight w₀ ≤ δ₂ + (w₀ u₁ u₂ + q₁.weight w₀) := by
          dsimp only [δ₁, δ₂]; linarith [hw₀.nonneg hadj]
        rw [min_eq_left hle_min]
        dsimp only [δ₁]; ring
      have hnone_b : T₁.weightedDist w₁ none (some (f₀ b₀)) = β := by
        have hwt_total : q₁.weight w₀ + w₀ u₁ u₂ + q₂.weight w₀ = α + β := by
          rw [← hp₀_wt, hp₀_eq, SimpleGraph.Walk.weight_append, SimpleGraph.Walk.weight_cons]
          ring
        rw [SimpleGraph.weightedDist_subdivideOptionEdge_none_some hT₀ hw₀ hadj hδ₁.le hδ₂.le hsum,
          hdu1_b, hdu2_b]
        have hle_min : δ₂ + q₂.weight w₀ ≤ δ₁ + (w₀ u₁ u₂ + q₂.weight w₀) := by
          dsimp only [δ₁, δ₂]; linarith [hw₀.nonneg hadj]
        rw [min_eq_right hle_min]
        dsimp only [δ₂]; linarith
      obtain ⟨T₂, hT₂, w₂, hw₂, hdist₂⟩ := transport_weightedTree_equiv (optionFinEquiv m₀) hT₁ hw₁
      let f₂ : X' → Fin (m₀ + 1) := fun x ↦ optionFinEquiv m₀ (some (f₀ x))
      let v_c : Fin (m₀ + 1) := optionFinEquiv m₀ none
      have hf₂ : ∀ x y : X', T₂.weightedDist w₂ (f₂ x) (f₂ y) = dist x y := fun x y ↦ by
        rw [hdist₂, hd₁_some x y, Subtype.dist_eq]
      have hf₂' : ∀ x y : X', T₂.weightedDist w₂ (f₂ x) (f₂ y) = dist x.val y.val := fun x y ↦
        (hf₂ x y).trans (Subtype.dist_eq x y)
      have hvc_a : T₂.weightedDist w₂ v_c (f₂ a₀) = α := by rw [hdist₂, hnone_a]
      have hvc_b : T₂.weightedDist w₂ v_c (f₂ b₀) = β := by rw [hdist₂, hnone_b]
      exact extend_tree_with_point hT₂ hw₂ f₂ hf₂ hℓ0 (hvc_of_endpoints hT₂ hw₂ f₂ hf₂' hvc_a hvc_b)

/-- **Buneman's Theorem (weighted combinatorial tree form)**: every finite metric space satisfying
the four-point condition admits an isometric embedding into a finite positive-edge-weighted tree. -/
theorem exists_isometry_weightedMetric_of_fourPointCondition (X : Type u) [Finite X] [MetricSpace X]
    (hX : FourPointCondition X) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (w : Fin m → Fin m → ℝ)
      (hw : T.IsPosEdgeWeight w) (f : X → T.WeightedMetric w hT.connected hw),
      let _ : T.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
      Isometry f := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨m, T, hT, w, hw, f, hf⟩ :=
    exists_weightedTree_embedding_card (Fintype.card X) X rfl hX
  let _ : T.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
  exact ⟨m, T, hT, w, hw, fun x ↦ ⟨f x⟩, Isometry.of_dist_eq fun u v ↦ hf u v⟩

/-- **Buneman's Characterization (weighted tree form)**: a finite metric space satisfies the
four-point condition if and only if it embeds isometrically into a finite positive-edge-weighted
tree. -/
theorem fourPointCondition_iff_exists_isometry_weightedMetric (X : Type u) [Finite X]
    [MetricSpace X] :
    FourPointCondition X ↔
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (w : Fin m → Fin m → ℝ)
        (hw : T.IsPosEdgeWeight w) (f : X → T.WeightedMetric w hT.connected hw),
        let _ : T.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
        Isometry f := by
  refine ⟨exists_isometry_weightedMetric_of_fourPointCondition X, ?_⟩
  rintro ⟨m, T, hT, w, hw, f, hf⟩
  let _ : T.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
  exact hf.fourPointCondition ((fourPointCondition_iff_isGromovHyperbolicWith_zero _).mpr
    (hT.isGromovHyperbolicWith_zero_weightedMetric hw))

/-- **Buneman's Theorem (metric-tree form)**: every finite metric space satisfying the four-point
condition admits an isometric embedding into a metric tree (`Metric.IsRealTree`) in the same
universe. -/
theorem exists_isometry_isRealTree_of_fourPointCondition (X : Type u) [Finite X] [MetricSpace X]
    (hX : FourPointCondition X) :
    ∃ (T : Type u) (_ : MetricSpace T) (_ : IsRealTree T) (f : X → T), Isometry f := by
  obtain ⟨m, T₀, hT₀, w, hw, f₀, hf₀⟩ :=
    exists_isometry_weightedMetric_of_fourPointCondition X hX
  let _ : T₀.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
  obtain ⟨R, instR, hR, g, hg⟩ := hT₀.exists_isometry_isRealTree_weightedMetric hw
  have hus : Isometry (ULift.up : R → ULift.{u} R) := Isometry.of_dist_eq fun _ _ ↦ rfl
  exact ⟨ULift.{u} R, inferInstance, inferInstance, fun x ↦ ULift.up (g (f₀ x)),
    (hus.comp hg).comp hf₀⟩

/-- **Buneman's Characterization (metric-tree form)**: a finite metric space satisfies the
four-point condition if and only if it embeds isometrically into a metric tree
(`Metric.IsRealTree`) in the same universe. -/
theorem fourPointCondition_iff_exists_isometry_isRealTree (X : Type u) [Finite X] [MetricSpace X] :
    FourPointCondition X ↔
      ∃ (T : Type u) (_ : MetricSpace T) (_ : IsRealTree T) (f : X → T), Isometry f := by
  refine ⟨exists_isometry_isRealTree_of_fourPointCondition X, ?_⟩
  rintro ⟨T, instM, hT, f, hf⟩
  exact hf.fourPointCondition (IsRealTree.fourPointCondition T)

end Buneman

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Asymmetric-length symmetric edge weight on the $4$-star `SimpleGraph.starGraph (0 : Fin 4)`
assigning length `1` to `{0, 1}`, `2` to `{0, 2}`, and `3` to `{0, 3}`. -/
@[expose]
def starFourWeight (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
  else 3

theorem starFourWeight_def (i j : Fin 4) :
    starFourWeight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
      else 3 := rfl

/-- `Metric.starFourWeight` is a positive symmetric edge weight on
`SimpleGraph.starGraph (0 : Fin 4)`. -/
theorem isPosEdgeWeight_starFourWeight :
    (SimpleGraph.starGraph (0 : Fin 4)).IsPosEdgeWeight starFourWeight := by
  refine ⟨fun i j _ ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [starFourWeight_def]
    split_ifs <;> norm_num
  · dsimp only [starFourWeight_def]
    fin_cases i <;> fin_cases j <;> norm_num

/-- Positive witness: the weighted $4$-star (tripod) metric on `Fin 4` satisfies
`Metric.FourPointCondition` and therefore embeds isometrically into a `Metric.IsRealTree`. -/
theorem fourPointCondition_starGraph_four :
    FourPointCondition
      ((SimpleGraph.starGraph (0 : Fin 4)).WeightedMetric starFourWeight
        (SimpleGraph.connected_starGraph 0) isPosEdgeWeight_starFourWeight) :=
  (fourPointCondition_iff_isGromovHyperbolicWith_zero _).mpr
    ((SimpleGraph.isTree_starGraph 0).isGromovHyperbolicWith_zero_weightedMetric
      isPosEdgeWeight_starFourWeight)

/-- Negative witness: the unit $4$-cycle `cycleGraph 4` metric fails
`Metric.FourPointCondition`. -/
theorem not_fourPointCondition_cycleGraph_four :
    ¬ FourPointCondition
      ((SimpleGraph.cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
        SimpleGraph.connected_cycleGraph_add_one
        (SimpleGraph.isPosEdgeWeight_const (SimpleGraph.cycleGraph 4) one_pos)) := by
  rw [fourPointCondition_iff_isGromovHyperbolicWith_zero]
  exact SimpleGraph.not_isGromovHyperbolicWith_zero_weightedMetric_cycleGraph_four

/-- Negative witness: the unit $4$-cycle `cycleGraph 4` metric admits no isometric embedding into
any finite positive-edge-weighted tree. -/
theorem not_exists_isometry_weightedMetric_cycleGraph_four :
    ¬ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (w : Fin m → Fin m → ℝ)
      (hw : T.IsPosEdgeWeight w)
      (f : (SimpleGraph.cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
        SimpleGraph.connected_cycleGraph_add_one
        (SimpleGraph.isPosEdgeWeight_const (SimpleGraph.cycleGraph 4) one_pos) →
        T.WeightedMetric w hT.connected hw),
      let _ : T.LocallyFinite := fun _ ↦ Set.Finite.fintype (Set.toFinite _)
      Isometry f := by
  let _ : Finite ((SimpleGraph.cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
      SimpleGraph.connected_cycleGraph_add_one
      (SimpleGraph.isPosEdgeWeight_const (SimpleGraph.cycleGraph 4) one_pos)) :=
    Finite.of_equiv (Fin 4) (SimpleGraph.toWeightedMetric _ _ _ _)
  rw [← fourPointCondition_iff_exists_isometry_weightedMetric]
  exact not_fourPointCondition_cycleGraph_four

/-- Negative witness: the unit $4$-cycle `cycleGraph 4` metric admits no isometric embedding into
any metric tree (`Metric.IsRealTree`). -/
theorem not_exists_isometry_isRealTree_cycleGraph_four :
    ¬ ∃ (T : Type) (_ : MetricSpace T) (_ : IsRealTree T)
      (f : (SimpleGraph.cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
        SimpleGraph.connected_cycleGraph_add_one
        (SimpleGraph.isPosEdgeWeight_const (SimpleGraph.cycleGraph 4) one_pos) → T),
      Isometry f := by
  let _ : Finite ((SimpleGraph.cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
      SimpleGraph.connected_cycleGraph_add_one
      (SimpleGraph.isPosEdgeWeight_const (SimpleGraph.cycleGraph 4) one_pos)) :=
    Finite.of_equiv (Fin 4) (SimpleGraph.toWeightedMetric _ _ _ _)
  rw [← fourPointCondition_iff_exists_isometry_isRealTree]
  exact not_fourPointCondition_cycleGraph_four

end Witnesses

end Metric
