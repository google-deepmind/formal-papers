module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Metric Prism, Homotopy Invariance, and Compact-Support Vanishing in Alexander–Spanier Cohomology

This module develops the metric and homotopy theory of integral Alexander–Spanier cohomology on top
of `PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier`:
1. **Lebesgue-number metric characterization**: on compact pseudometric spaces, local vanishing of a
   raw cochain is equivalent to vanishing on tuples of sufficiently small diameter.
2. **Simplicial prism operator**: raw prism operator `AlgebraicTopology.rawASPrism` and the raw
   prism homotopy identities `rawASPrism_zero_rawASCoboundary` and
   `rawASCoboundary_rawASPrism_add` for arbitrary maps $f, g : W \to Z$.
3. **Homotopy invariance and compact-support neighborhood vanishing**:
   `reducedASCohomologyMap_eq_of_homotopy`, contractible vanishing, and compact-support
   neighborhood vanishing `relASCohomologyMap_eq_zero_of_dist_lt` for closed pairs $(Z, A)$ in
   compact metric spaces.
4. **Witnesses (under standard Lean axioms)**: `reducedASCohomologyBoolZeroEquiv`
   ($\widetilde{H}^0_{\mathrm{AS}}(\mathrm{Bool}; \mathbb{Z}) \simeq+ \mathbb{Z}$),
   `subsingleton_reducedASCohomology_punit`, and `subsingleton_reducedASCohomology_unitInterval`.

## Main declarations

- `AlgebraicTopology.isLocallyZeroASCochain_iff_exists_pos_dist_lt`,
  `AlgebraicTopology.rawASPrism`, `AlgebraicTopology.rawASPrism_zero_rawASCoboundary`,
  `AlgebraicTopology.rawASCoboundary_rawASPrism_add`.
- `AlgebraicTopology.reducedASCohomologyMap_eq_of_homotopy`,
  `AlgebraicTopology.subsingleton_reducedASCohomology_of_contractibleSpace`,
  `AlgebraicTopology.relASCohomologyMap_eq_zero_of_dist_lt`,
  `AlgebraicTopology.relASCohomologyMap_eq_zero_of_subset_isOpen`.
- `AlgebraicTopology.reducedASCohomologyBoolZeroEquiv`,
  `AlgebraicTopology.nontrivial_reducedASCohomology_bool_zero`,
  `AlgebraicTopology.subsingleton_reducedASCohomology_punit`,
  `AlgebraicTopology.subsingleton_reducedASCohomology_unitInterval`.
-/

@[expose] public section

open Set Topology

namespace AlgebraicTopology

universe u v

/-! ### 1. Lebesgue Characterization and Simplicial Prism Operator -/

section MetricPrismAndHomotopy

/-- Lebesgue-number characterization of locally zero Alexander–Spanier cochains on compact
pseudometric spaces. -/
theorem isLocallyZeroASCochain_iff_exists_pos_dist_lt {Z : Type u} [PseudoMetricSpace Z]
    [CompactSpace Z] {k : ℕ} {φ : (Fin (k + 1) → Z) → ℤ} :
    IsLocallyZeroASCochain k φ ↔
      ∃ ε > 0, ∀ x : Fin (k + 1) → Z, (∀ i j, dist (x i) (x j) < ε) → φ x = 0 := by
  constructor
  · rintro ⟨U, hUo, hUcov, hUz⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ hUo hUcov.symm.le
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨V, hVU, hball⟩ := hleb (x 0) (mem_univ _)
    exact hUz V hVU x (by
      rintro _ ⟨i, rfl⟩
      exact hball (by simpa [Metric.mem_ball, dist_comm] using hx 0 i))
  · rintro ⟨ε, hε, hφ⟩
    rw [isLocallyZeroASCochain_iff_forall]
    intro z
    refine ⟨Metric.ball z (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε),
      fun x hx ↦ hφ x fun i j ↦ ?_⟩
    have hi : dist (x i) z < ε / 2 := hx ⟨i, rfl⟩
    have hj : dist (x j) z < ε / 2 := hx ⟨j, rfl⟩
    linarith [dist_triangle_right (x i) (x j) z]

/-- Simplicial prism operator sending a raw $(k+1)$-cochain on $Z$ and arbitrary maps
$f, g : W \to Z$ to a raw $k$-cochain on $W$. -/
def rawASPrism {W : Type v} {Z : Type u} (k : ℕ) (f g : W → Z)
    (φ : (Fin (k + 2) → Z) → ℤ) : (Fin (k + 1) → W) → ℤ :=
  fun x ↦ ∑ p : Fin (k + 1), (-1 : ℤ) ^ (p : ℕ) *
    φ (fun j : Fin (k + 2) ↦
      if h : (j : ℕ) ≤ (p : ℕ) then f (x ⟨j, lt_of_le_of_lt h p.isLt⟩)
      else g (x ⟨(j : ℕ) - 1, by omega⟩))

private def prismTuple {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (p : Fin (k + 1)) (x : Fin (k + 1) → W) : Fin (k + 2) → Z :=
  fun j ↦ if h : (j : ℕ) ≤ (p : ℕ) then f (x ⟨j, lt_of_le_of_lt h p.isLt⟩)
    else g (x ⟨(j : ℕ) - 1, by omega⟩)

private lemma prismTuple_zero {W : Type v} {Z : Type u} (f g : W → Z) (x : Fin 1 → W) :
    prismTuple f g 0 x = ![f (x 0), g (x 0)] := by
  ext j; fin_cases j <;> simp [prismTuple]

/-- Degree-$0$ raw simplicial prism identity: $P_0(d\varphi) = g^*\varphi - f^*\varphi$. -/
theorem rawASPrism_zero_rawASCoboundary {W : Type v} {Z : Type u} (f g : W → Z)
    (φ : (Fin 1 → Z) → ℤ) (x : Fin 1 → W) :
    rawASPrism 0 f g (rawASCoboundary 0 φ) x = φ (g ∘ x) - φ (f ∘ x) := by
  have h01 : rawASPrism 0 f g (rawASCoboundary 0 φ) x =
      rawASCoboundary 0 φ (prismTuple f g 0 x) := by
    rw [rawASPrism, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    exact congrArg (rawASCoboundary 0 φ) (by ext j; fin_cases j <;> simp [prismTuple])
  rw [h01, prismTuple_zero, rawASCoboundary_def, Fin.sum_univ_two]
  have h0 : (![f (x 0), g (x 0)] ∘ Fin.succAbove 0) = (fun _ ↦ g (x 0)) := by
    ext t; fin_cases t; rfl
  have h1 : (![f (x 0), g (x 0)] ∘ Fin.succAbove 1) = (fun _ ↦ f (x 0)) := by
    ext t; fin_cases t; rfl
  have hg : (g ∘ x) = (fun _ ↦ g (x 0)) := by ext t; fin_cases t; rfl
  have hf : (f ∘ x) = (fun _ ↦ f (x 0)) := by ext t; fin_cases t; rfl
  rw [h0, h1, hg, hf]; simp; ring

private lemma prismTuple_face_left {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (q : Fin (k + 2)) (j : Fin (k + 3)) (x : Fin (k + 2) → W) (hj : (j : ℕ) < (q : ℕ)) :
    prismTuple f g q x ∘ j.succAbove =
      prismTuple f g ⟨(q : ℕ) - 1, by omega⟩ (x ∘ (⟨j, by omega⟩ : Fin (k + 2)).succAbove) := by
  ext t
  simp only [Function.comp_apply, prismTuple]
  have hjt : (j.succAbove t : ℕ) = if (t : ℕ) < (j : ℕ) then (t : ℕ) else (t : ℕ) + 1 := by
    by_cases h : t.castSucc < j
    · have h' : (t : ℕ) < (j : ℕ) := h
      rw [Fin.succAbove_of_castSucc_lt j t h, Fin.val_castSucc]; simp [h']
    · have h' : ¬ (t : ℕ) < (j : ℕ) := h
      rw [Fin.succAbove_of_le_castSucc j t (not_lt.mp h), Fin.val_succ]; simp [h']
  have hjs : ∀ (s : Fin (k + 1)),
      ((⟨j, by omega⟩ : Fin (k + 2)).succAbove s : ℕ) =
        if (s : ℕ) < (j : ℕ) then (s : ℕ) else (s : ℕ) + 1 := by
    intro s
    by_cases h : s.castSucc < (⟨j, by omega⟩ : Fin (k + 2))
    · have h' : (s : ℕ) < (j : ℕ) := h
      rw [Fin.succAbove_of_castSucc_lt _ s h, Fin.val_castSucc]; simp [h']
    · have h' : ¬ (s : ℕ) < (j : ℕ) := h
      rw [Fin.succAbove_of_le_castSucc _ s (not_lt.mp h), Fin.val_succ]; simp [h']
  split_ifs with h1 h2 h3
  · refine congrArg (f ∘ x) (Fin.ext ?_)
    rw [hjt, hjs]
  · exfalso; rw [hjt] at h1; split_ifs at h1 <;> omega
  · exfalso; rw [hjt] at h1; split_ifs at h1 <;> omega
  · refine congrArg (g ∘ x) (Fin.ext ?_)
    change (j.succAbove t : ℕ) - 1 = ((⟨j, by omega⟩ : Fin (k + 2)).succAbove ⟨(t : ℕ) - 1, _⟩ : ℕ)
    rw [hjt, hjs]; dsimp only; split_ifs <;> omega

private lemma prismTuple_face_right {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (q : Fin (k + 2)) (j : Fin (k + 3)) (x : Fin (k + 2) → W) (hj : (q : ℕ) + 1 < (j : ℕ)) :
    prismTuple f g q x ∘ j.succAbove =
      prismTuple f g ⟨q, by omega⟩
        (x ∘ (⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2)).succAbove) := by
  ext t
  simp only [Function.comp_apply, prismTuple]
  have hjt : (j.succAbove t : ℕ) = if (t : ℕ) < (j : ℕ) then (t : ℕ) else (t : ℕ) + 1 := by
    by_cases h : t.castSucc < j
    · have h' : (t : ℕ) < (j : ℕ) := h
      rw [Fin.succAbove_of_castSucc_lt j t h, Fin.val_castSucc]; simp [h']
    · have h' : ¬ (t : ℕ) < (j : ℕ) := h
      rw [Fin.succAbove_of_le_castSucc j t (not_lt.mp h), Fin.val_succ]; simp [h']
  have hjs : ∀ (s : Fin (k + 1)),
      ((⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2)).succAbove s : ℕ) =
        if (s : ℕ) < (j : ℕ) - 1 then (s : ℕ) else (s : ℕ) + 1 := by
    intro s
    by_cases h : s.castSucc < (⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2))
    · have h' : (s : ℕ) < (j : ℕ) - 1 := h
      rw [Fin.succAbove_of_castSucc_lt _ s h, Fin.val_castSucc]; simp [h']
    · have h' : ¬ (s : ℕ) < (j : ℕ) - 1 := h
      rw [Fin.succAbove_of_le_castSucc _ s (not_lt.mp h), Fin.val_succ]; simp [h']
  split_ifs with h1 h2 h3
  · refine congrArg (f ∘ x) (Fin.ext ?_)
    change (j.succAbove t : ℕ) = ((⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2)).succAbove ⟨t, _⟩ : ℕ)
    rw [hjt, hjs]; dsimp only; split_ifs <;> omega
  · exfalso; rw [hjt] at h1; split_ifs at h1 <;> omega
  · exfalso; rw [hjt] at h1; split_ifs at h1 <;> omega
  · refine congrArg (g ∘ x) (Fin.ext ?_)
    change (j.succAbove t : ℕ) - 1 =
      ((⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2)).succAbove ⟨(t : ℕ) - 1, _⟩ : ℕ)
    rw [hjt, hjs]; dsimp only; split_ifs <;> omega

private lemma prismTuple_face_diag_left {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (q : Fin (k + 2)) (x : Fin (k + 2) → W) :
    prismTuple f g q x ∘ q.castSucc.succAbove =
      fun t : Fin (k + 2) ↦ if (t : ℕ) < (q : ℕ) then f (x t) else g (x t) := by
  ext t
  simp only [Function.comp_apply, prismTuple]
  by_cases htq : (t : ℕ) < (q : ℕ)
  · have hlt : t.castSucc < q.castSucc := htq
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp [htq, htq.le]
  · have hle : q.castSucc ≤ t.castSucc := not_lt.mp htq
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp [htq]

private lemma prismTuple_face_diag_right {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (q : Fin (k + 2)) (x : Fin (k + 2) → W) :
    prismTuple f g q x ∘ q.succ.succAbove =
      fun t : Fin (k + 2) ↦ if (t : ℕ) ≤ (q : ℕ) then f (x t) else g (x t) := by
  ext t
  simp only [Function.comp_apply, prismTuple]
  by_cases htq : (t : ℕ) ≤ (q : ℕ)
  · have hlt : t.castSucc < q.succ := Nat.lt_succ_of_le htq
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp [htq]
  · have hle : q.succ ≤ t.castSucc := by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp [htq, show ¬ (t : ℕ) < (q : ℕ) by omega]

private lemma fin_sum_telescope {n : ℕ} (a : Fin (n + 1) → ℤ) :
    ∑ q : Fin n, (a q.castSucc - a q.succ) = a 0 - a (Fin.last n) := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i ↦ a i.castSucc)
    have hsucc : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun i ↦ Fin.ext rfl
    simp_rw [hsucc]
    rw [h1]
    have h0 : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext rfl
    have hL : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    rw [h0, hL]
    ring

/-- Raw simplicial prism identity in all positive degrees:
$d(P_k \varphi) + P_{k+1}(d\varphi) = g^*\varphi - f^*\varphi$ for arbitrary maps
$f, g : W \to Z$. -/
theorem rawASCoboundary_rawASPrism_add {W : Type v} {Z : Type u} (k : ℕ) (f g : W → Z)
    (φ : (Fin (k + 2) → Z) → ℤ) (x : Fin (k + 2) → W) :
    rawASCoboundary k (rawASPrism k f g φ) x +
      rawASPrism (k + 1) f g (rawASCoboundary (k + 1) φ) x =
      φ (g ∘ x) - φ (f ∘ x) := by
  let term : Fin (k + 2) → Fin (k + 3) → ℤ := fun q j ↦
    (-1 : ℤ) ^ ((q : ℕ) + (j : ℕ)) * φ (prismTuple f g q x ∘ j.succAbove)
  have hP : rawASPrism (k + 1) f g (rawASCoboundary (k + 1) φ) x =
      ∑ q : Fin (k + 2), ∑ j : Fin (k + 3), term q j := by
    simp only [rawASPrism, rawASCoboundary_def, Finset.mul_sum, term]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (-1 : ℤ) ^ (q : ℕ) * ((-1 : ℤ) ^ (j : ℕ) * φ (prismTuple f g q x ∘ j.succAbove)) = _
    rw [← mul_assoc, ← pow_add]
  have hdP : rawASCoboundary k (rawASPrism k f g φ) x =
      ∑ i : Fin (k + 2), ∑ p : Fin (k + 1),
        (-1 : ℤ) ^ ((i : ℕ) + (p : ℕ)) * φ (prismTuple f g p (x ∘ i.succAbove)) := by
    simp only [rawASCoboundary_def, rawASPrism, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    change (-1 : ℤ) ^ (i : ℕ) * ((-1 : ℤ) ^ (p : ℕ) * φ (prismTuple f g p (x ∘ i.succAbove))) = _
    rw [← mul_assoc, ← pow_add]
  rw [hdP, hP]
  have hsplit : ∀ q : Fin (k + 2),
      ∑ j : Fin (k + 3), term q j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) ↦ (j : ℕ) < (q : ℕ)), term q j) +
        (term q q.castSucc + term q q.succ) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) ↦ (q : ℕ) + 1 < (j : ℕ)), term q j) := by
    intro q
    let A1 := Finset.univ.filter (fun j : Fin (k + 3) ↦ (j : ℕ) < (q : ℕ))
    let A2 : Finset (Fin (k + 3)) := {q.castSucc, q.succ}
    let A3 := Finset.univ.filter (fun j : Fin (k + 3) ↦ (q : ℕ) + 1 < (j : ℕ))
    have hdisj12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hj2
      rcases hj2 with rfl | rfl <;> simp at hj1
    have hdisj123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun j hj12 hj3 ↦ by
      simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hj12
      simp only [A3, Finset.mem_filter, Finset.mem_univ, true_and] at hj3
      rcases hj12 with hj1 | (rfl | rfl)
      · omega
      · simp at hj3
      · simp at hj3
    have huniv : Finset.univ = (A1 ∪ A2) ∪ A3 := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, A1, A2, A3, Finset.mem_filter,
        true_and, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases lt_trichotomy (j : ℕ) (q : ℕ) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl (Fin.ext h)))
      · by_cases hq1 : (j : ℕ) = (q : ℕ) + 1
        · exact Or.inl (Or.inr (Or.inr (Fin.ext hq1)))
        · exact Or.inr (by omega)
    have hne : q.castSucc ≠ q.succ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    nth_rw 1 [huniv]
    rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12, Finset.sum_pair hne]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag : ∑ q : Fin (k + 2), (term q q.castSucc + term q q.succ) = φ (g ∘ x) - φ (f ∘ x) := by
    let a : Fin (k + 3) → ℤ := fun m ↦
      φ (fun t : Fin (k + 2) ↦ if (t : ℕ) < (m : ℕ) then f (x t) else g (x t))
    have hterm : ∀ q : Fin (k + 2),
        term q q.castSucc + term q q.succ = a q.castSucc - a q.succ := by
      intro q
      have hs1 : (-1 : ℤ) ^ ((q : ℕ) + (q.castSucc : ℕ)) = 1 := by
        rw [Fin.val_castSucc, ← two_mul, pow_mul]; norm_num
      have hs2 : (-1 : ℤ) ^ ((q : ℕ) + (q.succ : ℕ)) = -1 := by
        rw [Fin.val_succ, ← add_assoc, ← two_mul, pow_add, pow_mul]; norm_num
      simp only [term, hs1, hs2, one_mul, neg_one_mul, ← sub_eq_add_neg,
        prismTuple_face_diag_left, prismTuple_face_diag_right]
      congr 2; ext t; simp only [Fin.val_succ, Nat.lt_succ_iff]
    simp_rw [hterm, fin_sum_telescope]
    have ha0 : a 0 = φ (g ∘ x) := congrArg φ (by ext t; simp)
    have haL : a (Fin.last (k + 2)) = φ (f ∘ x) := congrArg φ (by ext t; simp [t.isLt])
    rw [ha0, haL]
  have hoff1 : ∑ i : Fin (k + 2), ∑ p : Fin (k + 1),
      (-1 : ℤ) ^ ((i : ℕ) + (p : ℕ)) * φ (prismTuple f g p (x ∘ i.succAbove)) =
      -(∑ q : Fin (k + 2),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) ↦ (j : ℕ) < (q : ℕ)), term q j) -
      (∑ q : Fin (k + 2),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) ↦ (q : ℕ) + 1 < (j : ℕ)), term q j) := by
    rw [← Finset.sum_product']
    let Q := Fin (k + 2) × Fin (k + 1)
    let S1 : Finset Q := Finset.univ.filter (fun ip : Q ↦ (ip.1 : ℕ) ≤ (ip.2 : ℕ))
    rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S1, sub_eq_add_neg]
    congr 1
    · let R1 := Finset.univ.sigma (fun q : Fin (k + 2) ↦
          Finset.univ.filter (fun j : Fin (k + 3) ↦ (j : ℕ) < (q : ℕ)))
      have hR1 : (∑ q : Fin (k + 2),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) ↦ (j : ℕ) < (q : ℕ)), term q j) =
          ∑ z ∈ R1, term z.1 z.2 := by
        rw [Finset.sum_sigma']
      rw [hR1, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun ip _ ↦ ⟨ip.2.succ, ⟨ip.1, by omega⟩⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, p⟩ hip
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hip
        simp [R1]; omega
      · rintro ⟨i₁, p₁⟩ _ ⟨i₂, p₂⟩ _ heq
        have hp : p₁ = p₂ := Fin.succ_injective _ (congrArg Sigma.fst heq)
        subst hp
        have hi : i₁ = i₂ := Fin.ext (by
          have := congrArg (fun z : Σ q : Fin (k + 2), Fin (k + 3) ↦ (z.2 : ℕ)) heq
          simpa using this)
        exact Prod.ext hi rfl
      · rintro ⟨q, j⟩ hqj
        simp only [R1, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hqj
        refine ⟨(⟨j, by omega⟩, ⟨(q : ℕ) - 1, by omega⟩), ?_, ?_⟩
        · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl))
      · rintro ⟨i, p⟩ hip
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hip
        dsimp only [term]
        have hf := prismTuple_face_left f g p.succ ⟨i, by omega⟩ x
          (by change (i : ℕ) < (p.succ : ℕ); simp; omega)
        have hpf : (⟨((p.succ : ℕ) - 1), by omega⟩ : Fin (k + 1)) = p := by ext; simp
        have hif : (⟨((⟨(i : ℕ), by omega⟩ : Fin (k + 3)) : ℕ),
            by dsimp; omega⟩ : Fin (k + 2)) = i := by
          ext; simp
        rw [hpf, hif] at hf
        rw [hf, Fin.val_succ]
        have hs : -((-1 : ℤ) ^ ((p : ℕ) + 1 + (i : ℕ))) = (-1 : ℤ) ^ ((i : ℕ) + (p : ℕ)) := by
          rw [show (p : ℕ) + 1 + (i : ℕ) = ((i : ℕ) + (p : ℕ)) + 1 by ring, pow_succ]; ring
        rw [← neg_mul, hs]
    · let R2 := Finset.univ.sigma (fun q : Fin (k + 2) ↦
          Finset.univ.filter (fun j : Fin (k + 3) ↦ (q : ℕ) + 1 < (j : ℕ)))
      have hR2 : (∑ q : Fin (k + 2),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) ↦ (q : ℕ) + 1 < (j : ℕ)), term q j) =
          ∑ z ∈ R2, term z.1 z.2 := by
        rw [Finset.sum_sigma']
      rw [hR2, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun ip _ ↦ ⟨ip.2.castSucc, ⟨(ip.1 : ℕ) + 1, by omega⟩⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, p⟩ hip
        simp only [S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le] at hip
        simp [R2]; omega
      · rintro ⟨i₁, p₁⟩ _ ⟨i₂, p₂⟩ _ heq
        have hp : p₁ = p₂ := Fin.castSucc_injective _ (congrArg Sigma.fst heq)
        subst hp
        have hi : i₁ = i₂ := Fin.ext (by
          have := congrArg (fun z : Σ q : Fin (k + 2), Fin (k + 3) ↦ (z.2 : ℕ)) heq
          simpa using this)
        exact Prod.ext hi rfl
      · rintro ⟨q, j⟩ hqj
        simp only [R2, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hqj
        refine ⟨(⟨(j : ℕ) - 1, by omega⟩, ⟨q, by omega⟩), ?_, ?_⟩
        · simp only [S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          omega
        · exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by dsimp; omega)))
      · rintro ⟨i, p⟩ hip
        simp only [S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le] at hip
        dsimp only [term]
        have hf := prismTuple_face_right f g p.castSucc ⟨(i : ℕ) + 1, by omega⟩ x
          (by change (p.castSucc : ℕ) + 1 < (i : ℕ) + 1; simp; omega)
        have hpf : (⟨(p.castSucc : ℕ), by simp; omega⟩ : Fin (k + 1)) = p := by ext; simp
        have hif : (⟨((i : ℕ) + 1 - 1), by omega⟩ : Fin (k + 2)) = i := by ext; simp
        rw [hpf, hif] at hf
        rw [hf]
        have hs : -((-1 : ℤ) ^ ((p.castSucc : ℕ) + ((i : ℕ) + 1))) =
            (-1 : ℤ) ^ ((i : ℕ) + (p : ℕ)) := by
          rw [Fin.val_castSucc, show (p : ℕ) + ((i : ℕ) + 1) = ((i : ℕ) + (p : ℕ)) + 1 by ring,
            pow_succ]; ring
        rw [← neg_mul, hs]
  rw [hoff1, hdiag]
  ring

end MetricPrismAndHomotopy

/-! ### 2. Homotopy Invariance, Compact-Support Vanishing, and Witnesses (under standard Lean
  axioms)
-/

section HomotopyCompactSupportWitnesses

private lemma locallyZero_rawASPrism_of_dist {W : Type v} {Z : Type u} [TopologicalSpace W]
    [PseudoMetricSpace Z] (k : ℕ) {f g : C(W, Z)} {ψ : (Fin (k + 2) → Z) → ℤ} {δ : ℝ}
    (hδ : 0 < δ) (hψ : ∀ x : Fin (k + 2) → Z, (∀ i j, dist (x i) (x j) < δ) → ψ x = 0)
    (hfg : ∀ w : W, dist (f w) (g w) < δ / 4) :
    IsLocallyZeroASCochain k (rawASPrism k f g ψ) := by
  rw [isLocallyZeroASCochain_iff_forall]
  intro w
  let V := f ⁻¹' Metric.ball (f w) (δ / 4) ∩ g ⁻¹' Metric.ball (g w) (δ / 4)
  have hVo : IsOpen V :=
    (Metric.isOpen_ball.preimage f.continuous).inter (Metric.isOpen_ball.preimage g.continuous)
  have hwV : w ∈ V := ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
  refine ⟨V, hVo, hwV, fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
  suffices h0 : ψ (prismTuple f g p x) = 0 by
    change (-1 : ℤ) ^ (p : ℕ) * ψ (prismTuple f g p x) = 0
    rw [h0, mul_zero]
  refine hψ _ fun i j ↦ ?_
  have hpt : ∀ u : Fin (k + 2), dist (prismTuple f g p x u) (f w) < δ / 2 := fun u ↦ by
    simp only [prismTuple]
    split_ifs with h
    · exact (hx ⟨⟨u, _⟩, rfl⟩).1.trans (by linarith)
    · have hg1 : dist (g (x ⟨(u : ℕ) - 1, by omega⟩)) (g w) < δ / 4 := (hx ⟨_, rfl⟩).2
      have hg2 : dist (g w) (f w) < δ / 4 := by rw [dist_comm]; exact hfg w
      linarith [dist_triangle (g (x ⟨(u : ℕ) - 1, by omega⟩)) (g w) (f w)]
  linarith [dist_triangle_right (prismTuple f g p x i) (prismTuple f g p x j) (f w), hpt i, hpt j]

private lemma reducedASCohomologyMap_apply_eq_of_dist {W : Type v} {Z : Type u}
    [TopologicalSpace W] [PseudoMetricSpace Z] {f g : C(W, Z)} (k : ℕ)
    (c : asCocycleSubgroup Z k) {φ : (Fin (k + 1) → Z) → ℤ} (hcφ : asCochainMk φ = c.val)
    {δ : ℝ} (hδ : 0 < δ)
    (hdφ : ∀ x : Fin (k + 2) → Z, (∀ i j, dist (x i) (x j) < δ) → rawASCoboundary k φ x = 0)
    (hfg : ∀ w : W, dist (f w) (g w) < δ / 4) :
    reducedASCohomologyMap f k
        (toReducedASCohomology Z k (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) =
      reducedASCohomologyMap g k
        (toReducedASCohomology Z k (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) := by
  have hP_loc : IsLocallyZeroASCochain k (rawASPrism k f g (rawASCoboundary k φ)) :=
    locallyZero_rawASPrism_of_dist k hδ hdφ hfg
  cases k with
  | zero =>
    have hdiff : asCochainMk (fun z : Fin 1 → W ↦ φ (g ∘ z)) -
        asCochainMk (fun z : Fin 1 → W ↦ φ (f ∘ z)) = 0 := by
      rw [← map_sub, asCochainMk_eq_zero_iff]
      convert hP_loc using 1
      ext z; exact (rawASPrism_zero_rawASCoboundary f g φ z).symm
    have hsub : asCohomologyMap f 0 (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) c) =
        asCohomologyMap g 0 (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) c) := by
      simp only [asCohomologyMap_mk]; congr 1; apply Subtype.ext
      change asCochainMap f 0 c.val = asCochainMap g 0 c.val
      rw [← hcφ, asCochainMap_asCochainMk, asCochainMap_asCochainMk]
      exact (sub_eq_zero.mp hdiff).symm
    rw [reducedASCohomologyMap_toReduced, reducedASCohomologyMap_toReduced, hsub]
  | succ k =>
    change asCohomologyMap f (k + 1) (QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) c) =
      asCohomologyMap g (k + 1) (QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) c)
    simp only [asCohomologyMap_mk]
    symm; rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_asCoboundarySubgroup_succ_iff k).mpr ?_)
    refine ⟨asCochainMk (rawASPrism k f g φ), ?_⟩
    change asCoboundary W k (asCochainMk (rawASPrism k f g φ)) =
      asCochainMap g (k + 1) c.val - asCochainMap f (k + 1) c.val
    rw [← hcφ, asCoboundary_asCochainMk, asCochainMap_asCochainMk, asCochainMap_asCochainMk,
      ← map_sub, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    convert hP_loc.neg using 1
    ext z
    have hid := rawASCoboundary_rawASPrism_add k (⇑f) (⇑g) φ z
    simp only [Pi.sub_apply, Pi.neg_apply]; linarith

private lemma exists_nat_homotopy_step_dist_lt {W : Type v} {Z : Type u} [TopologicalSpace W]
    [CompactSpace W] [PseudoMetricSpace Z] (H : C(unitInterval × W, Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (s t : unitInterval) (w : W), |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
      dist (H (s, w)) (H (t, w)) < ε := by
  have hpt : ∀ (t₀ : unitInterval) (w₀ : W), ∃ (r : ℝ) (U : Set W),
      0 < r ∧ IsOpen U ∧ w₀ ∈ U ∧ ∀ s ∈ Metric.ball t₀ r, ∀ w ∈ U,
        dist (H (s, w)) (H (t₀, w₀)) < ε / 4 := by
    intro t₀ w₀
    obtain ⟨U₀, V₀, hU₀, hV₀, htU, hwV, hsub⟩ := isOpen_prod_iff.mp
      ((Metric.isOpen_ball (x := H (t₀, w₀)) (ε := ε / 4)).preimage H.continuous)
      t₀ w₀ (Metric.mem_ball_self (by positivity))
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hU₀ t₀ htU
    exact ⟨r, V₀, hr, hV₀, hwV, fun s hs w hw ↦ hsub ⟨hrball hs, hw⟩⟩
  have hslice : ∀ t₀ : unitInterval, ∃ r : ℝ, 0 < r ∧ ∀ (s : unitInterval) (w : W),
      dist s t₀ < r → dist (H (s, w)) (H (t₀, w)) < ε / 2 := by
    intro t₀
    choose r U hr hUo hwU hdist using hpt t₀
    obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover U hUo
      (fun w _ ↦ mem_iUnion.mpr ⟨w, hwU w⟩)
    by_cases hTne : T.Nonempty
    · refine ⟨T.inf' hTne r, (Finset.lt_inf'_iff hTne).mpr fun w _ ↦ hr w, fun s w hs ↦ ?_⟩
      obtain ⟨w₀, hw₀T, hww₀⟩ := mem_iUnion₂.mp (hTcov (mem_univ w))
      have hs0 : s ∈ Metric.ball t₀ (r w₀) := lt_of_lt_of_le hs (Finset.inf'_le r hw₀T)
      have h1 := hdist w₀ s hs0 w hww₀
      have h2 := hdist w₀ t₀ (Metric.mem_ball_self (hr w₀)) w hww₀
      linarith [dist_triangle_right (H (s, w)) (H (t₀, w)) (H (t₀, w₀))]
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      refine ⟨1, one_pos, fun s w _ ↦ ?_⟩
      exfalso; have := hTcov (mem_univ w); simp [hTne] at this
  choose rt hrt hdist_t using hslice
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t ↦ Metric.isOpen_ball (x := t) (ε := rt t))
    (eq_univ_of_forall fun t ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hrt t)⟩).symm.le
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨N + 1, Nat.succ_pos N, fun s t w hst ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hleb s (mem_univ _)
  have hs0 : dist s t₀ < rt t₀ := ht₀ (Metric.mem_ball_self hδ)
  have hst' : dist s t ≤ 1 / ((N : ℝ) + 1) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hst
  have ht0 : dist t t₀ < rt t₀ := ht₀ (by
    rw [Metric.mem_ball, dist_comm]
    exact hst'.trans_lt (hN.trans (half_lt_self hδ)))
  linarith [dist_triangle_right (H (s, w)) (H (t, w)) (H (t₀, w)),
    hdist_t t₀ s w hs0, hdist_t t₀ t w ht0]

/-- Homotopy invariance of reduced Alexander–Spanier cohomology for homotopic maps from a compact
space $W$ into a compact pseudometric space $Z$. -/
theorem reducedASCohomologyMap_eq_of_homotopy {W : Type v} {Z : Type u} [TopologicalSpace W]
    [CompactSpace W] [PseudoMetricSpace Z] [CompactSpace Z] {f g : C(W, Z)}
    (H : ContinuousMap.Homotopy f g) (k : ℕ) :
    reducedASCohomologyMap f k = reducedASCohomologyMap g k := by
  let slice : unitInterval → C(W, Z) := fun t ↦ H.toContinuousMap.curry t
  ext x
  obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective Z k x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c.val
  change asCochainMk φ = c.val at hcφ
  have hcocyc : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
    have hc2 : asCoboundary Z k c.val = 0 := c.property
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hc2]
  obtain ⟨δ, hδ, hdφ⟩ := isLocallyZeroASCochain_iff_exists_pos_dist_lt.mp hcocyc
  obtain ⟨N, hN, hHstep⟩ := exists_nat_homotopy_step_dist_lt H.toContinuousMap (div_pos hδ four_pos)
  let pts : ℕ → unitInterval := fun m ↦ ⟨min (max ((m : ℝ) / (N : ℝ)) 0) 1,
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  have hpts_val : ∀ m ≤ N, (pts m : ℝ) = (m : ℝ) / (N : ℝ) := fun m hm ↦ by
    have h0 : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)
    have h1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hm)
    simp [pts, max_eq_left h0, min_eq_left h1]
  have hind : ∀ m ≤ N,
      reducedASCohomologyMap (slice (pts 0)) k (toReducedASCohomology Z k
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) =
      reducedASCohomologyMap (slice (pts m)) k (toReducedASCohomology Z k
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hm)]
      apply reducedASCohomologyMap_apply_eq_of_dist k c hcφ hδ hdφ
      intro w
      refine hHstep (pts m) (pts (m + 1)) w ?_
      rw [hpts_val m (Nat.le_of_succ_le hm), hpts_val (m + 1) hm]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [show ((m : ℝ) / (N : ℝ)) - (((m + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) by
        push_cast; ring, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hNpos.le)]
  have h0 : slice (pts 0) = f := by
    ext w; change H (pts 0, w) = f w
    have hp0 : pts 0 = 0 := Subtype.ext (by simp [pts])
    rw [hp0, H.apply_zero]
  have h1 : slice (pts N) = g := by
    ext w; change H (pts N, w) = g w
    have hpN : pts N = 1 := Subtype.ext (by
      have hval := hpts_val N le_rfl
      rw [div_self (Nat.cast_ne_zero.mpr hN.ne')] at hval; exact hval)
    rw [hpN, H.apply_one]
  simpa only [h0, h1] using hind N le_rfl

private lemma fin_sum_neg_one_pow (n : ℕ) :
    (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ)) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases Nat.even_or_odd n with hn | hn
    · have h1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, h1, hn.neg_one_pow]
    · have h1 : Even (n + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hn)
      simp [Nat.not_even_iff_odd.mpr hn, h1, hn.neg_one_pow]

/-- Unconditional (under standard Lean axioms) vanishing of reduced Alexander–Spanier cohomology on
`PUnit`. -/
theorem subsingleton_reducedASCohomology_punit (k : ℕ) :
    Subsingleton (ReducedASCohomology PUnit.{u + 1} k) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨u, rfl⟩ := toReducedASCohomology_surjective PUnit.{u + 1} k y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup PUnit.{u + 1} k) c.val
  change asCochainMk φ = c.val at hcφ
  have hconst : ∀ {m : ℕ} (ψ : (Fin m → PUnit.{u + 1}) → ℤ) (x : Fin m → PUnit.{u + 1}),
      ψ x = ψ (fun _ ↦ PUnit.unit) := fun ψ x ↦ by congr 1
  cases k with
  | zero =>
    rw [toReducedASCohomology_zero_eq_zero_iff]
    refine ⟨φ (fun _ ↦ PUnit.unit), ?_⟩
    rw [asCohomologyZeroAug_apply]
    congr 1; apply Subtype.ext
    change asCochainMk (constRawASCochain PUnit.{u + 1} (φ fun _ ↦ PUnit.unit)) = c.val
    rw [← hcφ]
    exact congrArg asCochainMk (by ext x; rw [constRawASCochain_apply, hconst φ x])
  | succ k =>
    change QuotientAddGroup.mk' (asCoboundarySubgroup PUnit.{u + 1} (k + 1)) c = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_asCoboundarySubgroup_succ_iff k).mpr ?_)
    have hc0 : rawASCoboundary (k + 1) φ (fun _ ↦ PUnit.unit) = 0 := by
      have h0 : asCoboundary PUnit.{u + 1} (k + 1) (asCochainMk φ) = 0 := by
        rw [hcφ]; exact c.property
      rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
        isLocallyZeroASCochain_iff_forall] at h0
      obtain ⟨V, _, hp, hVz⟩ := h0 PUnit.unit
      exact hVz _ (by rintro _ ⟨_, rfl⟩; exact hp)
    have hsum : rawASCoboundary (k + 1) φ (fun _ ↦ PUnit.unit) =
        (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ)) * φ (fun _ ↦ PUnit.unit) := by
      simp only [rawASCoboundary_def, Finset.sum_mul]
    rw [hsum, fin_sum_neg_one_pow] at hc0
    rcases Nat.even_or_odd (k + 3) with he | ho
    · have ho2 : ¬ Even (k + 2) := fun h ↦ by
        obtain ⟨m, hm⟩ := he; obtain ⟨r, hr⟩ := h; omega
      refine ⟨asCochainMk (fun _ : Fin (k + 1) → PUnit.{u + 1} ↦ φ (fun _ ↦ PUnit.unit)), ?_⟩
      rw [asCoboundary_asCochainMk, ← hcφ]
      refine congrArg asCochainMk (by
        ext x
        simp only [rawASCoboundary_def]
        rw [← Finset.sum_mul, fin_sum_neg_one_pow]
        simp [ho2, hconst φ x])
    · have he3 : ¬ Even (k + 3) := Nat.not_even_iff_odd.mpr ho
      simp only [he3, ↓reduceIte, one_mul] at hc0
      refine ⟨0, ?_⟩
      rw [map_zero, ← hcφ]
      symm; rw [asCochainMk_eq_zero_iff]
      refine ⟨{univ}, by simp, sUnion_singleton univ, fun _ _ x _ ↦ ?_⟩
      rw [hconst φ x, hc0]

/-- Contractible compact pseudometric spaces have vanishing reduced Alexander–Spanier cohomology
in all degrees. -/
theorem subsingleton_reducedASCohomology_of_contractibleSpace {Z : Type u}
    [PseudoMetricSpace Z] [CompactSpace Z] [ContractibleSpace Z] (k : ℕ) :
    Subsingleton (ReducedASCohomology Z k) := by
  obtain ⟨z₀, ⟨H⟩⟩ := id_nullhomotopic Z
  have heq := reducedASCohomologyMap_eq_of_homotopy H k
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  have h1 : reducedASCohomologyMap (ContinuousMap.id Z) k a = a := by
    rw [reducedASCohomologyMap_id]; rfl
  have h0 : reducedASCohomologyMap (ContinuousMap.const Z z₀) k a = 0 := by
    let p : C(Z, PUnit.{u + 1}) := ContinuousMap.const Z PUnit.unit
    let q : C(PUnit.{u + 1}, Z) := ContinuousMap.const PUnit.{u + 1} z₀
    have hfac : ContinuousMap.const Z z₀ = q.comp p := rfl
    rw [hfac, reducedASCohomologyMap_comp, AddMonoidHom.comp_apply]
    have hp := (subsingleton_reducedASCohomology_punit k).elim (reducedASCohomologyMap q k a) 0
    rw [hp, map_zero]
  rw [← h1, heq, h0]

/-- Vanishing of reduced Alexander–Spanier cohomology on `unitInterval` in all degrees. -/
theorem subsingleton_reducedASCohomology_unitInterval (k : ℕ) :
    Subsingleton (ReducedASCohomology unitInterval k) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  exact subsingleton_reducedASCohomology_of_contractibleSpace k

/-- Metric-free compact-Hausdorff open-neighborhood vanishing: for a compact Hausdorff space $Z$,
a closed subset $A \subseteq Z$, and any relative cohomology class
$c \in H^{k+1}_{\mathrm{AS}}(Z, A)$, there exists an open neighborhood $U \supseteq A$ such that
for any topological space $Z'$, subset $A' \subseteq Z'$, and continuous pair map $F : C(Z', Z)$
with $F(A') \subseteq A$ and $\mathrm{range}(F) \subseteq U$, the pullback $F^*(c)$ vanishes in
$H^{k+1}_{\mathrm{AS}}(Z', A')$. -/
theorem relASCohomologyMap_eq_zero_of_subset_isOpen {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {A : Set Z} (hA : IsClosed A) (k : ℕ)
    (c : RelASCohomology Z A (k + 1)) :
    ∃ U : Set Z, IsOpen U ∧ A ⊆ U ∧
      ∀ {Z' : Type v} [TopologicalSpace Z'] {A' : Set Z'}
        (F : C(Z', Z)) (hF : F '' A' ⊆ A),
        Set.range F ⊆ U → relASCohomologyMap F hF (k + 1) c = 0 := by
  classical
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A (k + 1)) c
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z (k + 1)) u.val.val
  change asCochainMk φ = u.val.val at hcφ
  have hlocA : IsLocallyZeroASCochain (k + 1)
      (fun x : Fin (k + 2) → A ↦ φ (Subtype.val ∘ x)) :=
    mem_relASCochainSubgroup_iff.mp (hcφ ▸ u.val.property)
  have hcocyc : IsLocallyZeroASCochain (k + 2) (rawASCoboundary (k + 1) φ) := by
    have hu2 : asCoboundary Z (k + 1) u.val.val = 0 := congrArg Subtype.val u.property
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hu2]
  rw [isLocallyZeroASCochain_iff_forall] at hlocA hcocyc
  have hpt : ∀ a : A, ∃ (H G : Set Z), IsOpen H ∧ IsOpen G ∧ (a : Z) ∈ H ∧
      closure H ⊆ G ∧
      (∀ x : Fin (k + 2) → A, (∀ i, (x i : Z) ∈ G) → φ (Subtype.val ∘ x) = 0) ∧
      (∀ x : Fin (k + 3) → Z, range x ⊆ G → rawASCoboundary (k + 1) φ x = 0) :=
    fun a ↦ by
      obtain ⟨Va, hVao, haVa, hVaz⟩ := hlocA a
      obtain ⟨Wa, hWao, hWa_eq⟩ := isOpen_induced_iff.mp hVao
      obtain ⟨Ga', hGa'o, haGa', hGa'z⟩ := hcocyc a
      let G := Wa ∩ Ga'
      have hGo : IsOpen G := hWao.inter hGa'o
      have haG : (a : Z) ∈ G := ⟨hWa_eq.symm.subset haVa, haGa'⟩
      obtain ⟨H, ⟨haH, hHo⟩, hHG⟩ :=
        (hasBasis_opens_closure (a : Z)).mem_iff.mp (hGo.mem_nhds haG)
      refine ⟨H, G, hHo, hGo, haH, hHG, fun x hx ↦ hVaz x ?_, fun x hx ↦ hGa'z x ?_⟩
      · rintro _ ⟨i, rfl⟩; exact hWa_eq.subset (hx i).1
      · exact hx.trans inter_subset_right
  choose H G hHo _ haH hHG hGφ hGdφ using hpt
  obtain ⟨T, hTcov⟩ := hA.isCompact.elim_finite_subcover (fun a : A ↦ H a) hHo
    fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, haH ⟨a, ha⟩⟩
  let badJ : Finset (Finset A) :=
    T.powerset.filter (fun J ↦ (A ∩ ⋂ j ∈ J, closure (H j)) = ∅)
  let Fbad : Set Z := ⋃ J ∈ badJ, ⋂ j ∈ J, closure (H j)
  have hFbad : IsClosed Fbad := isClosed_biUnion_finset fun J _ ↦
    isClosed_biInter fun j _ ↦ isClosed_closure
  let U : Set Z := (⋃ a ∈ T, H a) \ Fbad
  have hUo : IsOpen U := (isOpen_biUnion fun a _ ↦ hHo a).sdiff hFbad
  have hAU : A ⊆ U := fun a ha ↦ by
    refine ⟨hTcov ha, fun hbad ↦ ?_⟩
    obtain ⟨J, hJ, haJ⟩ := mem_iUnion₂.mp hbad
    have hne : (A ∩ ⋂ j ∈ J, closure (H j)).Nonempty := ⟨a, ha, haJ⟩
    exact hne.ne_empty (Finset.mem_filter.mp hJ).2
  refine ⟨U, hUo, hAU, fun {Z'} _ {A'} F hF hFU ↦ ?_⟩
  have hU_wit : ∀ z ∈ U, ∃ a ∈ A, ∀ j ∈ T, z ∈ H j → a ∈ closure (H j) :=
    fun z hz ↦ by
      let Jz : Finset A := T.filter (fun a ↦ z ∈ H a)
      have hJz_mem : Jz ∈ T.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ T)
      have hz_inter : z ∈ ⋂ j ∈ Jz, closure (H j) := by
        simp only [mem_iInter, Jz, Finset.mem_filter]
        exact fun j hj ↦ subset_closure hj.2
      have hne : (A ∩ ⋂ j ∈ Jz, closure (H j)).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        exact hz.2 (mem_iUnion₂.mpr ⟨Jz, Finset.mem_filter.mpr ⟨hJz_mem, hempty⟩, hz_inter⟩)
      obtain ⟨a, haA, ha_inter⟩ := hne
      exact ⟨a, haA, fun j hj hzj ↦
        mem_iInter₂.mp ha_inter j (Finset.mem_filter.mpr ⟨hj, hzj⟩)⟩
  let π : Z → Z := fun z ↦
    if hz : z ∈ A then z
    else if h : ∃ a ∈ A, ∀ j ∈ T, z ∈ H j → a ∈ closure (H j)
      then Classical.choose h else z
  have hπ_A : ∀ {a : Z}, a ∈ A → π a = a := fun ha ↦ by simp [π, ha]
  have hπ_mem : ∀ w : Z', π (F w) ∈ A := fun w ↦ by
    by_cases hw : F w ∈ A
    · rw [hπ_A hw]; exact hw
    · have hwit := hU_wit (F w) (hFU ⟨w, rfl⟩)
      simp only [π, hw, ↓reduceDIte, hwit]
      exact (Classical.choose_spec hwit).1
  have hπ_cl : ∀ w : Z', ∀ j ∈ T, F w ∈ H j → π (F w) ∈ closure (H j) :=
    fun w j hj hFj ↦ by
      by_cases hw : F w ∈ A
      · rw [hπ_A hw]; exact subset_closure hFj
      · have hwit := hU_wit (F w) (hFU ⟨w, rfl⟩)
        simp only [π, hw, ↓reduceDIte, hwit]
        exact (Classical.choose_spec hwit).2 j hj hFj
  let g : Z' → Z := fun w ↦ π (F w)
  have h_nbhd : ∀ w : Z', ∃ j : A, j ∈ T ∧ F w ∈ H j := fun w ↦ by
    obtain ⟨j, hjT, hjw⟩ := mem_iUnion₂.mp (hFU ⟨w, rfl⟩).1
    exact ⟨j, hjT, hjw⟩
  have hgφ_loc : IsLocallyZeroASCochain (k + 1) (fun x : Fin (k + 2) → Z' ↦ φ (g ∘ x)) := by
    rw [isLocallyZeroASCochain_iff_forall]
    intro w
    obtain ⟨j₀, hj₀T, hwj₀⟩ := h_nbhd w
    refine ⟨F ⁻¹' H j₀, (hHo j₀).preimage F.continuous, hwj₀, fun x hx ↦ ?_⟩
    let xA : Fin (k + 2) → A := fun i ↦ ⟨g (x i), hπ_mem (x i)⟩
    exact hGφ j₀ xA fun i ↦ hHG j₀ (hπ_cl (x i) j₀ hj₀T (hx ⟨i, rfl⟩))
  have hP_d_loc : IsLocallyZeroASCochain (k + 1)
      (rawASPrism (k + 1) F g (rawASCoboundary (k + 1) φ)) := by
    rw [isLocallyZeroASCochain_iff_forall]
    intro w
    obtain ⟨j₀, hj₀T, hwj₀⟩ := h_nbhd w
    refine ⟨F ⁻¹' H j₀, (hHo j₀).preimage F.continuous, hwj₀,
      fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
    have h0 : rawASCoboundary (k + 1) φ (prismTuple (F : Z' → Z) g p x) = 0 := by
      refine hGdφ j₀ _ ?_
      rintro _ ⟨u, rfl⟩
      simp only [prismTuple]
      split_ifs with h
      · exact hHG j₀ (subset_closure (hx ⟨_, rfl⟩))
      · exact hHG j₀ (hπ_cl _ j₀ hj₀T (hx ⟨_, rfl⟩))
    change (-1 : ℤ) ^ (p : ℕ) * rawASCoboundary (k + 1) φ (prismTuple (F : Z' → Z) g p x) = 0
    rw [h0, mul_zero]
  have hP_rel : asCochainMk (rawASPrism k F g φ) ∈ relASCochainSubgroup Z' A' k := by
    rw [mem_relASCochainSubgroup_iff, isLocallyZeroASCochain_iff_forall]
    intro a'
    obtain ⟨j₀, hj₀T, ha'j₀⟩ := h_nbhd a'.val
    refine ⟨Subtype.val ⁻¹' (F ⁻¹' H j₀),
      ((hHo j₀).preimage F.continuous).preimage continuous_subtypeVal, ha'j₀,
      fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
    let fA := restrictSubsetMap F hF
    let xA : Fin (k + 2) → A := fun j ↦
      if h : (j : ℕ) ≤ (p : ℕ) then fA (x ⟨j, lt_of_le_of_lt h p.isLt⟩)
      else fA (x ⟨(j : ℕ) - 1, by omega⟩)
    have htuple : prismTuple (F : Z' → Z) g p (Subtype.val ∘ x) = Subtype.val ∘ xA := by
      ext j
      simp only [prismTuple, Function.comp_apply, xA]
      split_ifs with h
      · rfl
      · exact hπ_A (hF ⟨(x ⟨(j : ℕ) - 1, by omega⟩).val,
          (x ⟨(j : ℕ) - 1, by omega⟩).property, rfl⟩)
    have h0 : φ (prismTuple (F : Z' → Z) g p (Subtype.val ∘ x)) = 0 := by
      rw [htuple]
      refine hGφ j₀ xA fun u ↦ hHG j₀ (subset_closure ?_)
      simp only [xA]
      split_ifs <;> exact hx ⟨_, rfl⟩
    change (-1 : ℤ) ^ (p : ℕ) * φ (prismTuple (F : Z' → Z) g p (Subtype.val ∘ x)) = 0
    rw [h0, mul_zero]
  rw [relASCohomologyMap_mk]
  refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_relASCoboundarySubgroup_succ_iff k).mpr ?_)
  refine ⟨⟨-asCochainMk (rawASPrism k F g φ), neg_mem hP_rel⟩, ?_⟩
  ext1
  change asCoboundary Z' k (-asCochainMk (rawASPrism k F g φ)) = asCochainMap F (k + 1) u.val.val
  rw [map_neg, ← hcφ, asCoboundary_asCochainMk, asCochainMap_asCochainMk, ← sub_eq_zero]
  have hsub : -asCochainMk (rawASCoboundary k (rawASPrism k F g φ)) -
      asCochainMk (fun x : Fin (k + 2) → Z' ↦ φ (F ∘ x)) =
      asCochainMk (rawASPrism (k + 1) F g (rawASCoboundary (k + 1) φ)) -
      asCochainMk (fun x : Fin (k + 2) → Z' ↦ φ (g ∘ x)) := by
    rw [← map_neg, ← map_sub, ← map_sub]; congr 1; ext x
    have hid := rawASCoboundary_rawASPrism_add k (⇑F) g φ x
    simp only [Pi.neg_apply, Pi.sub_apply]; linarith
  rw [hsub, asCochainMk_eq_zero_iff.mpr hP_d_loc, asCochainMk_eq_zero_iff.mpr hgφ_loc, sub_zero]

/-- Compact-support neighborhood vanishing: for a compact metric space $Z$, a closed subset
$A \subseteq Z$, and any relative cohomology class $c \in H^{k+1}_{\mathrm{AS}}(Z, A)$, there
exists $\varepsilon > 0$ such that for any topological space $Z'$, subset $A' \subseteq Z'$, and
continuous pair map $F : C(Z', Z)$ with $F(A') \subseteq A$ whose entire image lies in the
$\varepsilon$-neighborhood of $A$, the pullback $F^*(c)$ vanishes in
$H^{k+1}_{\mathrm{AS}}(Z', A')$. -/
theorem relASCohomologyMap_eq_zero_of_dist_lt {Z : Type u} [MetricSpace Z] [CompactSpace Z]
    {A : Set Z} (hA : IsClosed A) (k : ℕ) (c : RelASCohomology Z A (k + 1)) :
    ∃ ε > 0, ∀ {Z' : Type v} [TopologicalSpace Z'] {A' : Set Z'},
      ∀ (F : C(Z', Z)) (hF : F '' A' ⊆ A),
        (∀ w : Z', ∃ a ∈ A, dist (F w) a < ε) → relASCohomologyMap F hF (k + 1) c = 0 := by
  obtain ⟨U, hUo, hAU, hU⟩ := relASCohomologyMap_eq_zero_of_subset_isOpen hA k c
  obtain ⟨ε, hε, hthick⟩ := hA.isCompact.exists_thickening_subset_open hUo hAU
  refine ⟨ε, hε, fun {Z'} _ {A'} F hF hnear ↦ hU F hF ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, haA, hdist⟩ := hnear w
  exact hthick (Metric.ball_subset_thickening haA ε (by simpa [Metric.mem_ball] using hdist))

/-- Explicit additive isomorphism $\widetilde{H}^0_{\mathrm{AS}}(\mathrm{Bool}; \mathbb{Z})
\simeq+ \mathbb{Z}$ sending $[\varphi] \mapsto \varphi(\mathrm{true}) - \varphi(\mathrm{false})$. -/
def reducedASCohomologyBoolZeroEquiv : ReducedASCohomology Bool 0 ≃+ ℤ :=
  let boolEvalCocycle : asCocycleSubgroup Bool 0 →+ ℤ :=
    (QuotientAddGroup.lift (asLocallyZeroSubgroup Bool 0)
      { toFun := fun φ ↦ φ (fun _ ↦ true) - φ (fun _ ↦ false)
        map_zero' := by simp
        map_add' := fun φ ψ ↦ by simp; ring }
      fun φ hφ ↦ by
        change IsLocallyZeroASCochain 0 φ at hφ
        rw [isLocallyZeroASCochain_iff_forall] at hφ
        obtain ⟨Vt, _, htv, htz⟩ := hφ true
        obtain ⟨Vf, _, hfv, hfz⟩ := hφ false
        have ht0 : φ (fun _ ↦ true) = 0 := htz _ (by rintro _ ⟨_, rfl⟩; exact htv)
        have hf0 : φ (fun _ ↦ false) = 0 := hfz _ (by rintro _ ⟨_, rfl⟩; exact hfv)
        rw [AddMonoidHom.mem_ker]; simp [ht0, hf0]).comp (asCocycleSubgroup Bool 0).subtype
  let boolEvalH0 : ASCohomology Bool 0 →+ ℤ :=
    QuotientAddGroup.lift (asCoboundarySubgroup Bool 0) boolEvalCocycle fun c hc ↦ by
      rw [mem_asCoboundarySubgroup_zero_iff] at hc; subst hc; exact boolEvalCocycle.map_zero
  let boolEvalReduced : ReducedASCohomology Bool 0 →+ ℤ :=
    QuotientAddGroup.lift (asCohomologyZeroAug Bool).range boolEvalH0 fun x ⟨n, hn⟩ ↦ by
      rw [AddMonoidHom.mem_ker]; subst hn
      change (constRawASCochain Bool n fun _ ↦ true) -
        (constRawASCochain Bool n fun _ ↦ false) = 0
      simp
  { toFun := boolEvalReduced
    invFun := fun n ↦ toReducedASCohomology Bool 0
      (QuotientAddGroup.mk' (asCoboundarySubgroup Bool 0)
        ⟨asCochainMk (fun x : Fin 1 → Bool ↦ if x 0 then n else 0), by
          rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
            isLocallyZeroASCochain_iff_forall]
          intro b
          refine ⟨{b}, isOpen_discrete _, mem_singleton b, fun x hx ↦ ?_⟩
          have hx0 : x (Fin.succAbove 0 0) = b := hx ⟨_, rfl⟩
          have hx1 : x (Fin.succAbove 1 0) = b := hx ⟨_, rfl⟩
          rw [rawASCoboundary_def, Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
          change (if x (Fin.succAbove 0 0) then n else 0) +
            -(if x (Fin.succAbove 1 0) then n else 0) = 0
          rw [hx0, hx1, add_neg_cancel]⟩)
    left_inv := fun x ↦ by
      obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective Bool 0 x
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Bool 0) y
      obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Bool 0) c.val
      change asCochainMk φ = c.val at hcφ
      dsimp only
      symm; rw [← sub_eq_zero, ← map_sub, ← map_sub, toReducedASCohomology_zero_eq_zero_iff]
      refine ⟨φ (fun _ ↦ false), ?_⟩
      rw [asCohomologyZeroAug_apply]
      congr 1; apply Subtype.ext
      change asCochainMk (constRawASCochain Bool (φ (fun _ ↦ false))) = c.val - asCochainMk _
      rw [← hcφ, ← map_sub, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
        isLocallyZeroASCochain_iff_forall]
      intro b
      refine ⟨{b}, isOpen_discrete _, mem_singleton b, fun t ht ↦ ?_⟩
      have ht0 : t = (fun _ ↦ b) := by ext i; fin_cases i; exact ht ⟨0, rfl⟩
      have hval : boolEvalReduced (toReducedASCohomology Bool 0
          (QuotientAddGroup.mk' (asCoboundarySubgroup Bool 0) c)) =
          φ (fun _ ↦ true) - φ (fun _ ↦ false) := by
        change boolEvalCocycle c = _
        have hcc : c = ⟨asCochainMk φ, by rw [hcφ]; exact c.property⟩ := Subtype.ext hcφ.symm
        rw [hcc]
        rfl
      rw [ht0, hval]
      cases b <;> simp
    right_inv := fun n ↦ by
      change (if true then n else 0) - (if false then n else 0) = n
      simp
    map_add' := map_add boolEvalReduced }

/-- Non-vanishing witness: $\widetilde{H}^0_{\mathrm{AS}}(\mathrm{Bool}; \mathbb{Z})$ is
nontrivial. -/
theorem nontrivial_reducedASCohomology_bool_zero : Nontrivial (ReducedASCohomology Bool 0) :=
  reducedASCohomologyBoolZeroEquiv.symm.injective.nontrivial

/-- Unconditional (under standard Lean axioms) vanishing of higher reduced Alexander–Spanier
cohomology on any
discrete topological space. -/
theorem subsingleton_reducedASCohomology_succ_of_discreteTopology {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (k : ℕ) : Subsingleton (ReducedASCohomology D (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup D (k + 1)) y
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup D (k + 1)) c.val
  change asCochainMk φ = c.val at hcφ
  change QuotientAddGroup.mk' (asCoboundarySubgroup D (k + 1)) c = 0
  refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_asCoboundarySubgroup_succ_iff k).mpr ?_)
  have hc0 : ∀ d : D, rawASCoboundary (k + 1) φ (fun _ ↦ d) = 0 := fun d ↦ by
    have h0 : asCoboundary D (k + 1) (asCochainMk φ) = 0 := by
      rw [hcφ]; exact c.property
    rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall] at h0
    obtain ⟨V, _, hdV, hVz⟩ := h0 d
    exact hVz _ (by rintro _ ⟨_, rfl⟩; exact hdV)
  have hsum : ∀ d : D, rawASCoboundary (k + 1) φ (fun _ ↦ d) =
      (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ)) * φ (fun _ ↦ d) := fun d ↦ by
    simp only [rawASCoboundary_def, Finset.sum_mul]; rfl
  rcases Nat.even_or_odd (k + 3) with he | ho
  · have ho2 : ¬ Even (k + 2) := fun h ↦ by
      obtain ⟨m, hm⟩ := he; obtain ⟨r, hr⟩ := h; omega
    refine ⟨asCochainMk (fun x : Fin (k + 1) → D ↦ φ (fun _ ↦ x 0)), ?_⟩
    rw [asCoboundary_asCochainMk, ← hcφ, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall]
    intro d
    refine ⟨{d}, isOpen_discrete _, mem_singleton d, fun x hx ↦ ?_⟩
    have hx_eq : x = (fun _ ↦ d) := by ext i; exact hx ⟨i, rfl⟩
    rw [hx_eq]
    simp only [Pi.sub_apply, rawASCoboundary_def]
    have hconst : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) * φ (fun _ ↦ d)) =
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ)) * φ (fun _ ↦ d) := by
      rw [Finset.sum_mul]
    have hsub0 : ∀ i : Fin (k + 2), ((fun _ : Fin (k + 2) ↦ d) ∘ i.succAbove) 0 = d := fun _ ↦ rfl
    simp_rw [hsub0, hconst, fin_sum_neg_one_pow]
    simp [ho2]
  · have he3 : ¬ Even (k + 3) := Nat.not_even_iff_odd.mpr ho
    have hdiag0 : ∀ d : D, φ (fun _ ↦ d) = 0 := fun d ↦ by
      have hd := hc0 d
      rw [hsum d, fin_sum_neg_one_pow] at hd
      simpa [he3] using hd
    refine ⟨0, ?_⟩
    rw [map_zero, ← hcφ]
    symm; rw [asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
    intro d
    refine ⟨{d}, isOpen_discrete _, mem_singleton d, fun x hx ↦ ?_⟩
    have hx_eq : x = (fun _ ↦ d) := by ext i; exact hx ⟨i, rfl⟩
    rw [hx_eq, hdiag0 d]

end HomotopyCompactSupportWitnesses

end AlgebraicTopology
