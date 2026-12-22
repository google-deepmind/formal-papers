module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Polar Preorder Polytopes and the Athanasiadis–Chapoton Opposite-Preorder Conjecture

This module develops the Athanasiadis–Chapoton polar preorder polytope
$\mathcal{R}_\tau^\vee \subseteq \mathbb{R}^E$ associated with a preorder $(E, \le)$ and formulates
the open Athanasiadis–Chapoton opposite-preorder conjecture
$h^*(\mathcal{R}_\tau^\vee; t) = h^*(\mathcal{R}_{\tau^{\mathrm{op}}}^\vee; t)$ as a canonical
`Prop` predicate under standard Lean axioms.

## Main declarations

- `Order.orderIdealIndicator`, `Order.negBasisVec`, `Order.polarPreorderGenerators`: $\{0, 1\}$
  indicator vectors of subsets/lower sets, negative standard basis vectors $-e_i$, and the
  generator set of $\mathcal{R}_\tau^\vee$.
- `Order.polarPreorderPolytope`, `Order.polarPreorderIntGenerators`: the polar preorder polytope
  $\mathcal{R}_\tau^\vee \subseteq \mathbb{R}^E$, together with convexity, nonemptiness,
  interiority of the origin, all-lower-set and integer generator convex-hull representations,
  compactness, and boundedness for finite $E$.
- `Order.reindexPolytope_polarPreorderPolytope`, `Order.ehrCount_polarPreorderPolytope_congr`,
  `Order.ehrhartSeries_polarPreorderPolytope_congr`, `Order.affineDim_polarPreorderPolytope_congr`,
  `Order.hStarPoly_polarPreorderPolytope_congr`: coordinate transport and Ehrhart invariance under
  preorder isomorphisms $e : E_1 \simeq_o E_2$, full-dimensionality
  $\dim_{\mathrm{aff}}(\mathcal{R}_\tau^\vee) = |E|$, and exact empty and singleton formulas.
- `Order.PolarPreorderOppositeConjectureFor`, `Order.AthanasiadisChapotonOppositeConjecture`,
  `Order.athanasiadisChapotonOppositeConjecture_iff_forall_finite`: the object-level and global
  Athanasiadis–Chapoton opposite-preorder conjecture under standard Lean axioms, its
  universe-polymorphic finite-preorder equivalence, duality symmetry, isomorphism invariance, and
  unconditional proofs for self-dual, symmetric, empty, singleton, and finite linearly ordered
  preorders.

## References

* Congyi Luo, *A proof of the Athanasiadis-Chapoton ordinal-sum conjecture*, arXiv:2609.28507
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace Order

/-! ### Generator vectors and polar preorder polytope -/

section Generators

/-- The $\{0, 1\}$-valued indicator vector $\mathbf{1}_I \in \mathbb{R}^E$ of $I \subseteq E$. -/
noncomputable def orderIdealIndicator {E : Type*} (I : Set E) : E → ℝ := Set.indicator I 1

/-- Definitional characterization of `Order.orderIdealIndicator`. -/
theorem orderIdealIndicator_def {E : Type*} (I : Set E) :
    orderIdealIndicator I = Set.indicator I 1 := rfl

@[simp, grind =] lemma orderIdealIndicator_apply_of_mem {E : Type*} {I : Set E} {i : E}
    (hi : i ∈ I) : orderIdealIndicator I i = 1 := by simp [orderIdealIndicator_def, hi]

@[simp, grind =] lemma orderIdealIndicator_apply_of_notMem {E : Type*} {I : Set E} {i : E}
    (hi : i ∉ I) : orderIdealIndicator I i = 0 := by simp [orderIdealIndicator_def, hi]

/-- Every coordinate of `Order.orderIdealIndicator I` is nonnegative. -/
theorem orderIdealIndicator_nonneg {E : Type*} (I : Set E) (i : E) :
    0 ≤ orderIdealIndicator I i := by by_cases hi : i ∈ I <;> simp [hi]

/-- Every coordinate of `Order.orderIdealIndicator I` is at most $1$. -/
theorem orderIdealIndicator_le_one {E : Type*} (I : Set E) (i : E) :
    orderIdealIndicator I i ≤ 1 := by by_cases hi : i ∈ I <;> simp [hi]

/-- The indicator vector of the empty subset is $0$. -/
@[simp] theorem orderIdealIndicator_empty {E : Type*} : orderIdealIndicator (∅ : Set E) = 0 := by
  funext i; simp

/-- The indicator vector of `Set.univ` is the all-ones vector $1$. -/
@[simp] theorem orderIdealIndicator_univ {E : Type*} :
    orderIdealIndicator (Set.univ : Set E) = 1 := by funext i; simp

/-- For a lower set $I \subseteq E$ on a type with `≤`, $i \le j$ implies
$(\mathbf{1}_I)_j \le (\mathbf{1}_I)_i$. -/
theorem orderIdealIndicator_le_of_le {E : Type*} [LE E] {I : Set E} (hI : IsLowerSet I)
    {i j : E} (hij : i ≤ j) : orderIdealIndicator I j ≤ orderIdealIndicator I i := by
  by_cases hj : j ∈ I
  · rw [orderIdealIndicator_apply_of_mem hj, orderIdealIndicator_apply_of_mem (hI hij hj)]
  · rw [orderIdealIndicator_apply_of_notMem hj]; exact orderIdealIndicator_nonneg I i

/-- On a preorder $E$, the indicator vector of any lower set $I \subseteq E$ is antitone. -/
theorem antitone_orderIdealIndicator {E : Type*} [Preorder E] {I : Set E} (hI : IsLowerSet I) :
    Antitone (orderIdealIndicator I) := fun _ _ hij ↦ orderIdealIndicator_le_of_le hI hij

/-- The negative $i$-th standard basis vector $-e_i \in \mathbb{R}^E$. -/
noncomputable def negBasisVec {E : Type*} (i : E) : E → ℝ := -Set.indicator {i} 1

/-- Definitional characterization of `Order.negBasisVec`. -/
theorem negBasisVec_def {E : Type*} (i : E) : negBasisVec i = -Set.indicator {i} 1 := rfl

@[simp, grind =] lemma negBasisVec_apply_self {E : Type*} (i : E) : negBasisVec i i = -1 := by
  simp [negBasisVec_def]

/-- Evaluating `Order.negBasisVec i` at $j \ne i$ yields $0$. -/
theorem negBasisVec_apply_of_ne {E : Type*} {i j : E} (hne : j ≠ i) : negBasisVec i j = 0 := by
  simp [negBasisVec_def, hne]

/-- Under `DecidableEq E`, `Order.negBasisVec i` coincides with `-Pi.single i 1`. -/
theorem negBasisVec_eq_neg_single {E : Type*} [DecidableEq E] (i : E) :
    negBasisVec i = -Pi.single i 1 := funext fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp
  · simp [negBasisVec_apply_of_ne hji, Pi.single_eq_of_ne hji]

/-- The generator set of the polar preorder polytope of a preorder $E$: negative standard basis
vectors $\{-e_i : i \in E\}$ together with indicator vectors of nonempty lower sets. -/
noncomputable def polarPreorderGenerators (E : Type*) [Preorder E] : Set (E → ℝ) :=
  {v | ∃ i : E, v = negBasisVec i} ∪
    {v | ∃ I : LowerSet E, (I : Set E).Nonempty ∧ v = orderIdealIndicator (I : Set E)}

/-- Definitional characterization of `Order.polarPreorderGenerators`. -/
theorem polarPreorderGenerators_def (E : Type*) [Preorder E] :
    polarPreorderGenerators E = {v | ∃ i : E, v = negBasisVec i} ∪
      {v | ∃ I : LowerSet E, (I : Set E).Nonempty ∧ v = orderIdealIndicator (I : Set E)} := rfl

@[simp, grind =] lemma mem_polarPreorderGenerators {E : Type*} [Preorder E] {v : E → ℝ} :
    v ∈ polarPreorderGenerators E ↔ (∃ i : E, v = negBasisVec i) ∨
      (∃ I : LowerSet E, (I : Set E).Nonempty ∧ v = orderIdealIndicator (I : Set E)) := Iff.rfl

/-- The Athanasiadis–Chapoton polar preorder polytope $\mathcal{R}_\tau^\vee \subseteq \mathbb{R}^E$
of a preorder $E$: `convexHull ℝ (polarPreorderGenerators E)` when $E$ is nonempty, else $\{0\}$. -/
noncomputable def polarPreorderPolytope (E : Type*) [Preorder E] : Set (E → ℝ) := by
  classical exact if Nonempty E then convexHull ℝ (polarPreorderGenerators E) else {0}

/-- Definitional characterization of `Order.polarPreorderPolytope`. -/
theorem polarPreorderPolytope_def (E : Type*) [Preorder E] :
    polarPreorderPolytope E = @ite _ (Nonempty E) (Classical.propDecidable _)
      (convexHull ℝ (polarPreorderGenerators E)) {0} := rfl

/-- When $E$ is nonempty, `Order.polarPreorderPolytope E` equals the convex hull of
`Order.polarPreorderGenerators E`. -/
theorem polarPreorderPolytope_of_nonempty (E : Type*) [Preorder E] [Nonempty E] :
    polarPreorderPolytope E = convexHull ℝ (polarPreorderGenerators E) := by
  rw [polarPreorderPolytope_def, ite_eq_left ‹Nonempty E›]

/-- When $E$ is empty, `Order.polarPreorderPolytope E` is $\{0\}$. -/
@[simp] theorem polarPreorderPolytope_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] :
    polarPreorderPolytope E = {0} := by
  rw [polarPreorderPolytope_def, ite_eq_right (not_nonempty_iff.mpr ‹IsEmpty E›)]

/-- Every negative basis vector `-e_i` belongs to `Order.polarPreorderPolytope E`. -/
theorem negBasisVec_mem_polarPreorderPolytope {E : Type*} [Preorder E] (i : E) :
    negBasisVec i ∈ polarPreorderPolytope E := by
  have : Nonempty E := ⟨i⟩
  rw [polarPreorderPolytope_of_nonempty]; exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

/-- The indicator vector of every nonempty lower set belongs to `Order.polarPreorderPolytope E`. -/
theorem orderIdealIndicator_mem_polarPreorderPolytope {E : Type*} [Preorder E] {I : LowerSet E}
    (hI : (I : Set E).Nonempty) : orderIdealIndicator (I : Set E) ∈ polarPreorderPolytope E := by
  rcases hI with ⟨i, hi⟩; have : Nonempty E := ⟨i⟩
  rw [polarPreorderPolytope_of_nonempty]; exact subset_convexHull ℝ _ (Or.inr ⟨I, ⟨i, hi⟩, rfl⟩)

/-- The polar preorder polytope `Order.polarPreorderPolytope E` is convex over $\mathbb{R}$. -/
theorem convex_polarPreorderPolytope (E : Type*) [Preorder E] :
    Convex ℝ (polarPreorderPolytope E) := by
  by_cases hE : Nonempty E
  · rw [polarPreorderPolytope_of_nonempty]; exact convex_convexHull ℝ _
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [polarPreorderPolytope_of_isEmpty]; exact convex_singleton 0

/-- The polar preorder polytope `Order.polarPreorderPolytope E` is nonempty. -/
theorem polarPreorderPolytope_nonempty (E : Type*) [Preorder E] :
    (polarPreorderPolytope E).Nonempty := by
  by_cases hE : Nonempty E
  · rcases hE with ⟨i⟩; exact ⟨negBasisVec i, negBasisVec_mem_polarPreorderPolytope i⟩
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [polarPreorderPolytope_of_isEmpty]; exact Set.singleton_nonempty 0

/-- For any finite nonempty preorder $E$, the origin $0$ lies in the interior of
`Order.polarPreorderPolytope E`. -/
theorem zero_mem_interior_polarPreorderPolytope (E : Type*) [Preorder E] [Finite E] [Nonempty E] :
    (0 : E → ℝ) ∈ interior (polarPreorderPolytope E) := by
  have := Fintype.ofFinite E
  let d : ℕ := Fintype.card E
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let ε : ℝ := 1 / (2 * ((d : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have h2d1ε : 2 * ((d : ℝ) + 1) * ε = 1 := by dsimp only [ε]; field_simp [hd1.ne']
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hy_coord : ∀ i : E, |y i| < ε := fun i ↦ by
    simpa [Real.dist_0_eq_abs] using (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hy) i
  let c₀ : ℝ := (1 + ∑ i : E, y i) / ((d : ℝ) + 1)
  have hsum_lower : -(d : ℝ) * ε ≤ ∑ i : E, y i :=
    (show -(d : ℝ) * ε = ∑ _i : E, (-ε) by simp [d]).trans_le
      (Finset.sum_le_sum fun i _ ↦ (abs_lt.mp (hy_coord i)).1.le)
  have hc₀_gt : ε < c₀ := by dsimp only [c₀]; rw [lt_div_iff₀ hd1]; nlinarith
  let w : Option E → ℝ := Option.elim' c₀ (fun i ↦ c₀ - y i)
  let z : Option E → (E → ℝ) :=
    Option.elim' (orderIdealIndicator ((⊤ : LowerSet E) : Set E)) negBasisVec
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option E)), 0 ≤ w o := by
    rintro (_ | i) _
    · exact (hε.trans hc₀_gt).le
    · change 0 ≤ c₀ - y i; linarith [(abs_lt.mp (hy_coord i)).2]
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option E)), w o = 1 := by
    rw [Fintype.sum_option]
    change c₀ + ∑ i : E, (c₀ - y i) = 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_div_cancel₀ (1 + ∑ i : E, y i) hd1.ne']
  have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option E)), z o ∈ polarPreorderPolytope E := by
    rintro (_ | i) _
    · exact orderIdealIndicator_mem_polarPreorderPolytope (by simp [Set.univ_nonempty])
    · exact negBasisVec_mem_polarPreorderPolytope i
  have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option E)), w o • z o = y := funext fun j ↦ by
    rw [Finset.sum_apply, Fintype.sum_option]
    change c₀ * orderIdealIndicator ((⊤ : LowerSet E) : Set E) j +
      ∑ i : E, (c₀ - y i) * negBasisVec i j = y j
    rw [LowerSet.coe_top, orderIdealIndicator_univ, Pi.one_apply, mul_one, Finset.sum_eq_single j]
    · rw [negBasisVec_apply_self]; ring
    · intro i _ hij; rw [negBasisVec_apply_of_ne hij.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact hcomb_eq ▸ (convex_polarPreorderPolytope E).sum_mem hw_nonneg hw_sum hz_mem

/-- For any finite preorder $E$, $0 \in \mathbb{R}^E$ lies in `Order.polarPreorderPolytope E`. -/
theorem zero_mem_polarPreorderPolytope (E : Type*) [Preorder E] [Finite E] :
    (0 : E → ℝ) ∈ polarPreorderPolytope E := by
  by_cases hE : Nonempty E
  · exact interior_subset (zero_mem_interior_polarPreorderPolytope E)
  · have : IsEmpty E := not_nonempty_iff.mp hE; simp

/-- For any finite preorder $E$, `Order.polarPreorderPolytope E` equals the convex hull of all
negative basis vectors and all lower-set indicator vectors (including $I = \bot$). -/
theorem polarPreorderPolytope_eq_convexHull_all_lowerSets (E : Type*) [Preorder E] [Finite E] :
    polarPreorderPolytope E = convexHull ℝ ({v | ∃ i : E, v = negBasisVec i} ∪
      {v | ∃ I : LowerSet E, v = orderIdealIndicator (I : Set E)}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_polarPreorderPolytope E))
  · by_cases hE : Nonempty E
    · rw [polarPreorderPolytope_of_nonempty]
      exact convexHull_mono fun v hv ↦ hv.elim (fun ⟨i, hv⟩ ↦ Or.inl ⟨i, hv⟩)
        (fun ⟨I, _, hv⟩ ↦ Or.inr ⟨I, hv⟩)
    · have : IsEmpty E := not_nonempty_iff.mp hE
      rw [polarPreorderPolytope_of_isEmpty, Set.singleton_subset_iff]
      exact subset_convexHull ℝ _ (Or.inr ⟨⊥, by simp⟩)
  · rintro v (⟨i, rfl⟩ | ⟨I, rfl⟩)
    · exact negBasisVec_mem_polarPreorderPolytope i
    · by_cases hI : (I : Set E).Nonempty
      · exact orderIdealIndicator_mem_polarPreorderPolytope hI
      · rw [Set.not_nonempty_iff_eq_empty.mp hI, orderIdealIndicator_empty]
        exact zero_mem_polarPreorderPolytope E

/-- Finite integer generator set in $\mathbb{Z}^E$ for `Order.polarPreorderPolytope E`: all negative
integer basis vectors and all integer indicator vectors of lower sets (including $I = \bot$). -/
noncomputable def polarPreorderIntGenerators (E : Type*) [Preorder E] [Fintype E] :
    Finset (E → ℤ) := by
  classical
  have : Finite (LowerSet E) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype (LowerSet E) := Fintype.ofFinite (LowerSet E)
  exact Finset.univ.image (fun i : E ↦ -Set.indicator ({i} : Set E) (1 : E → ℤ)) ∪
    Finset.univ.image (fun I : LowerSet E ↦ Set.indicator (I : Set E) (1 : E → ℤ))

private lemma mem_polarPreorderIntGenerators_iff {E : Type*} [Preorder E] [Fintype E] {z : E → ℤ} :
    z ∈ polarPreorderIntGenerators E ↔ (∃ i : E, z = -Set.indicator ({i} : Set E) (1 : E → ℤ)) ∨
      (∃ I : LowerSet E, z = Set.indicator (I : Set E) (1 : E → ℤ)) := by
  classical
  dsimp only [polarPreorderIntGenerators]
  let _ : Finite (LowerSet E) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype (LowerSet E) := Fintype.ofFinite (LowerSet E)
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto

/-- `Order.polarPreorderIntGenerators E` is always nonempty (as $I = \bot$ contributes $0$). -/
theorem polarPreorderIntGenerators_nonempty (E : Type*) [Preorder E] [Fintype E] :
    (polarPreorderIntGenerators E).Nonempty :=
  ⟨0, mem_polarPreorderIntGenerators_iff.mpr (Or.inr ⟨⊥, by funext i; simp⟩)⟩

/-- For any finite preorder $E$, `Order.polarPreorderPolytope E` is the real convex hull of the
canonical real cast of `Order.polarPreorderIntGenerators E`. -/
theorem polarPreorderPolytope_eq_convexHull_intCast (E : Type*) [Preorder E] [Fintype E] :
    polarPreorderPolytope E =
      convexHull ℝ (LatticePolytope.intCast '' (polarPreorderIntGenerators E : Set (E → ℤ))) := by
  rw [polarPreorderPolytope_eq_convexHull_all_lowerSets]; congr 1; ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    mem_polarPreorderIntGenerators_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, rfl⟩ | ⟨I, rfl⟩)
    · refine ⟨-Set.indicator ({i} : Set E) 1, Or.inl ⟨i, rfl⟩, funext fun j ↦ ?_⟩
      by_cases hji : j = i <;> simp [LatticePolytope.intCast_apply, negBasisVec_def, hji]
    · refine ⟨Set.indicator (I : Set E) 1, Or.inr ⟨I, rfl⟩, funext fun j ↦ ?_⟩
      by_cases hj : j ∈ I <;> simp [LatticePolytope.intCast_apply, hj]
  · rintro ⟨z, ⟨i, rfl⟩ | ⟨I, rfl⟩, rfl⟩
    · refine Or.inl ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i <;> simp [LatticePolytope.intCast_apply, negBasisVec_def, hji]
    · refine Or.inr ⟨I, funext fun j ↦ ?_⟩
      by_cases hj : j ∈ I <;> simp [LatticePolytope.intCast_apply, hj]

/-- For any finite preorder $E$, `Order.polarPreorderPolytope E` is compact in $\mathbb{R}^E$. -/
theorem isCompact_polarPreorderPolytope (E : Type*) [Preorder E] [Finite E] :
    IsCompact (polarPreorderPolytope E) := by
  have := Fintype.ofFinite E
  rw [polarPreorderPolytope_eq_convexHull_intCast E]
  exact ((polarPreorderIntGenerators E).finite_toSet.image
    LatticePolytope.intCast).isCompact_convexHull ℝ

/-- For any finite preorder $E$, `Order.polarPreorderPolytope E` is bounded in $\mathbb{R}^E$. -/
theorem isBounded_polarPreorderPolytope (E : Type*) [Preorder E] [Finite E] :
    Bornology.IsBounded (polarPreorderPolytope E) := by
  have := Fintype.ofFinite E; exact (isCompact_polarPreorderPolytope E).isBounded

/-- Non-tautology witness on `Fin 2`: the indicator vector $(0, 1)$ of the non-lower-set singleton
$\{1\}$ does not belong to `Order.polarPreorderPolytope (Fin 2)`. -/
theorem orderIdealIndicator_singleton_one_not_mem_polarPreorderPolytope_fin_two :
    orderIdealIndicator ({1} : Set (Fin 2)) ∉ polarPreorderPolytope (Fin 2) := by
  intro hmem; rw [polarPreorderPolytope_of_nonempty] at hmem
  have hsep : polarPreorderGenerators (Fin 2) ⊆ {x : Fin 2 → ℝ | 2 * x 1 - x 0 ≤ 1} := by
    rintro v (⟨i, rfl⟩ | ⟨I, _, rfl⟩)
    · fin_cases i
      · simp [negBasisVec_apply_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      · simp [negBasisVec_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)]; norm_num
    · change 2 * orderIdealIndicator (I : Set (Fin 2)) 1 -
        orderIdealIndicator (I : Set (Fin 2)) 0 ≤ 1
      by_cases h1 : (1 : Fin 2) ∈ I
      · rw [orderIdealIndicator_apply_of_mem h1,
          orderIdealIndicator_apply_of_mem (I.lower (by decide : (0 : Fin 2) ≤ 1) h1)]; norm_num
      · rw [orderIdealIndicator_apply_of_notMem h1]
        linarith [orderIdealIndicator_nonneg (I : Set (Fin 2)) 0]
  have hconv : Convex ℝ {x : Fin 2 → ℝ | 2 * x 1 - x 0 ≤ 1} := fun x hx y hy a b ha hb hab ↦ by
    change 2 * (a * x 1 + b * y 1) - (a * x 0 + b * y 0) ≤ 1
    change 2 * x 1 - x 0 ≤ 1 at hx; change 2 * y 1 - y 0 ≤ 1 at hy; nlinarith
  have hval : 2 * orderIdealIndicator ({1} : Set (Fin 2)) 1 -
      orderIdealIndicator ({1} : Set (Fin 2)) 0 ≤ 1 := convexHull_min hsep hconv hmem
  simp at hval

end Generators

/-! ### Preorder isomorphism transport and exact base cases -/

section IsomorphismAndBaseCases

/-- Reindexing `Order.polarPreorderPolytope E₁` along an order isomorphism `e : E₁ ≃o E₂` of
arbitrary preorders yields `Order.polarPreorderPolytope E₂`. -/
theorem reindexPolytope_polarPreorderPolytope {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    (e : E₁ ≃o E₂) : LatticePolytope.reindexPolytope e.toEquiv (polarPreorderPolytope E₁) =
      polarPreorderPolytope E₂ := by
  let L : (E₁ → ℝ) ≃ₗ[ℝ] (E₂ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.toEquiv.symm
  let Lm : (E₁ → ℝ) →ₗ[ℝ] (E₂ → ℝ) := L.toLinearMap
  have hreindex : ∀ P : Set (E₁ → ℝ),
      LatticePolytope.reindexPolytope e.toEquiv P = Lm '' P := fun P ↦ by
    ext y; rw [LatticePolytope.mem_reindexPolytope]
    exact ⟨fun hy ↦ ⟨y ∘ e.toEquiv, hy, funext fun k ↦ by simp [Lm, L]⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [Lm, L, Function.comp_def] using hx⟩
  rw [hreindex]
  by_cases hE₁ : Nonempty E₁
  · rcases hE₁ with ⟨x₀⟩
    have : Nonempty E₁ := ⟨x₀⟩; have : Nonempty E₂ := ⟨e x₀⟩
    rw [polarPreorderPolytope_of_nonempty, polarPreorderPolytope_of_nonempty, Lm.image_convexHull]
    congr 1
    have hneg : ∀ i : E₁, Lm (negBasisVec i) = negBasisVec (e i) := fun i ↦ funext fun j ↦ by
      change negBasisVec i (e.symm j) = negBasisVec (e i) j
      by_cases hj : j = e i
      · subst hj; simp
      · rw [negBasisVec_apply_of_ne (fun h ↦ hj (by rw [← h, e.apply_symm_apply])),
          negBasisVec_apply_of_ne hj]
    have hideal : ∀ I : LowerSet E₁, Lm (orderIdealIndicator (I : Set E₁)) =
        orderIdealIndicator ((LowerSet.map e I : LowerSet E₂) : Set E₂) := fun I ↦ funext fun j ↦ by
      change orderIdealIndicator (I : Set E₁) (e.symm j) =
        orderIdealIndicator ((LowerSet.map e I : LowerSet E₂) : Set E₂) j
      by_cases hj : e.symm j ∈ I
      · rw [orderIdealIndicator_apply_of_mem hj, orderIdealIndicator_apply_of_mem
          (show j ∈ ((LowerSet.map e I : LowerSet E₂) : Set E₂) from LowerSet.mem_map.mpr hj)]
      · rw [orderIdealIndicator_apply_of_notMem hj, orderIdealIndicator_apply_of_notMem
          (show j ∉ ((LowerSet.map e I : LowerSet E₂) : Set E₂) from mt LowerSet.mem_map.mp hj)]
    ext w; simp only [Set.mem_image, mem_polarPreorderGenerators]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨i, rfl⟩ | ⟨I, hI, rfl⟩, rfl⟩
      · exact Or.inl ⟨e i, hneg i⟩
      · exact Or.inr ⟨LowerSet.map e I, by rw [LowerSet.coe_map]; exact hI.image e, hideal I⟩
    · rintro (⟨j, rfl⟩ | ⟨J, hJ, rfl⟩)
      · exact ⟨negBasisVec (e.symm j), Or.inl ⟨e.symm j, rfl⟩, by simp [hneg]⟩
      · refine ⟨orderIdealIndicator ((LowerSet.map e.symm J : LowerSet E₁) : Set E₁),
          Or.inr ⟨LowerSet.map e.symm J, by rw [LowerSet.coe_map]; exact hJ.image e.symm, rfl⟩, ?_⟩
        rw [hideal (LowerSet.map e.symm J)]; congr 1; ext x; simp
  · have : IsEmpty E₁ := not_nonempty_iff.mp hE₁
    have : IsEmpty E₂ := e.toEquiv.symm.isEmpty; simp

/-- Preorder isomorphisms preserve `LatticePolytope.ehrCount` on `Order.polarPreorderPolytope`. -/
theorem ehrCount_polarPreorderPolytope_congr {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    (e : E₁ ≃o E₂) (q : ℕ) : LatticePolytope.ehrCount (polarPreorderPolytope E₁) q =
      LatticePolytope.ehrCount (polarPreorderPolytope E₂) q := by
  rw [← reindexPolytope_polarPreorderPolytope e, LatticePolytope.ehrCount_reindexPolytope]

/-- Preorder isomorphisms preserve `LatticePolytope.ehrhartSeries` on
`Order.polarPreorderPolytope`. -/
theorem ehrhartSeries_polarPreorderPolytope_congr {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    (e : E₁ ≃o E₂) : LatticePolytope.ehrhartSeries (polarPreorderPolytope E₁) =
      LatticePolytope.ehrhartSeries (polarPreorderPolytope E₂) := by
  ext q; rw [LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
    ehrCount_polarPreorderPolytope_congr e q]

/-- Preorder isomorphisms preserve `LatticePolytope.affineDim` on `Order.polarPreorderPolytope`. -/
theorem affineDim_polarPreorderPolytope_congr {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    (e : E₁ ≃o E₂) : LatticePolytope.affineDim (polarPreorderPolytope E₁) =
      LatticePolytope.affineDim (polarPreorderPolytope E₂) := by
  rw [← reindexPolytope_polarPreorderPolytope e, LatticePolytope.affineDim_reindexPolytope]

/-- Preorder isomorphisms preserve `LatticePolytope.hStarPoly` on `Order.polarPreorderPolytope`. -/
theorem hStarPoly_polarPreorderPolytope_congr {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    (e : E₁ ≃o E₂) : LatticePolytope.hStarPoly (polarPreorderPolytope E₁) =
      LatticePolytope.hStarPoly (polarPreorderPolytope E₂) := by
  rw [LatticePolytope.hStarPoly_def, LatticePolytope.hStarPoly_def,
    affineDim_polarPreorderPolytope_congr e, LatticePolytope.hStarPolyAt_def,
    LatticePolytope.hStarPolyAt_def, ehrhartSeries_polarPreorderPolytope_congr e]

/-- Preorder isomorphisms preserve `LatticePolytope.HasEhrhartRationalSeries` on
`Order.polarPreorderPolytope`. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope_congr {E₁ E₂ : Type*}
    [Preorder E₁] [Preorder E₂] (e : E₁ ≃o E₂) :
    LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope E₁) ↔
      LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope E₂) :=
  ⟨fun h ↦ reindexPolytope_polarPreorderPolytope e ▸ h.reindexPolytope e.toEquiv,
   fun h ↦ reindexPolytope_polarPreorderPolytope e.symm ▸ h.reindexPolytope e.symm.toEquiv⟩

/-- For an empty preorder $E$, `Order.polarPreorderPolytope E` has affine dimension $0$. -/
theorem affineDim_polarPreorderPolytope_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] :
    LatticePolytope.affineDim (polarPreorderPolytope E) = 0 := by
  rw [polarPreorderPolytope_of_isEmpty, LatticePolytope.affineDim_def, vectorSpan_singleton,
    finrank_bot]

/-- Every polar preorder polytope of a finite preorder $E$ is full-dimensional:
$\dim_{\mathrm{aff}}(\mathcal{R}_\tau^\vee) = |E|$. -/
theorem affineDim_polarPreorderPolytope (E : Type*) [Preorder E] [Fintype E] :
    LatticePolytope.affineDim (polarPreorderPolytope E) = Fintype.card E := by
  by_cases hE : Nonempty E
  · exact LatticePolytope.affineDim_eq_card_of_nonempty_interior
      ⟨0, zero_mem_interior_polarPreorderPolytope E⟩
  · have : IsEmpty E := not_nonempty_iff.mp hE
    rw [affineDim_polarPreorderPolytope_of_isEmpty, Fintype.card_eq_zero]

/-- For an empty preorder $E$, every dilation $q \mathcal{R}_\tau^\vee$ has Ehrhart count $1$. -/
theorem ehrCount_polarPreorderPolytope_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] (q : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope E) q = 1 := by
  have hset : LatticePolytope.latticeSet (polarPreorderPolytope E) q = {0} := by
    ext z
    rw [polarPreorderPolytope_of_isEmpty, LatticePolytope.mem_latticeSet, Set.smul_set_singleton,
      smul_zero, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ LatticePolytope.intCast_injective (hz.trans LatticePolytope.intCast_zero.symm),
      fun hz ↦ hz ▸ LatticePolytope.intCast_zero⟩
  rw [LatticePolytope.ehrCount_def, hset, Set.ncard_singleton]

private lemma one_sub_X_mul_ehrhartSeries_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (0 + 1) *
      LatticePolytope.ehrhartSeries (polarPreorderPolytope E) = ((1 : ℝ[X]) : PowerSeries ℝ) := by
  rw [pow_one]; ext k; rw [Polynomial.coeff_coe, Polynomial.coeff_one]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      LatticePolytope.coeff_ehrhartSeries, ehrCount_polarPreorderPolytope_of_isEmpty, Nat.cast_one,
      ite_eq_left rfl]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
      ehrCount_polarPreorderPolytope_of_isEmpty, ehrCount_polarPreorderPolytope_of_isEmpty,
      sub_self, ite_eq_right (Nat.succ_ne_zero n)]

/-- For an empty preorder $E$, `Order.polarPreorderPolytope E` satisfies
`LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope_of_isEmpty (E : Type*) [Preorder E]
    [IsEmpty E] : LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope E) :=
  LatticePolytope.hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_polarPreorderPolytope_of_isEmpty E) (by simp)
    (one_sub_X_mul_ehrhartSeries_of_isEmpty E)

/-- For an empty preorder $E$, `LatticePolytope.hStarPoly (polarPreorderPolytope E) = 1`. -/
theorem hStarPoly_polarPreorderPolytope_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] :
    LatticePolytope.hStarPoly (polarPreorderPolytope E) = 1 :=
  LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_polarPreorderPolytope_of_isEmpty E) (by simp)
    (one_sub_X_mul_ehrhartSeries_of_isEmpty E)

/-- On a one-element preorder $E$ (`Unique E`), `Order.polarPreorderPolytope E` is the closed
interval $[-1, 1]$ at the unique coordinate `default`. -/
theorem polarPreorderPolytope_of_unique (E : Type*) [Preorder E] [Unique E] :
    polarPreorderPolytope E = {x : E → ℝ | -1 ≤ x default ∧ x default ≤ 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [polarPreorderPolytope_of_nonempty]
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro v (⟨i, rfl⟩ | ⟨I, _, rfl⟩)
      · rw [Unique.eq_default i]; exact ⟨by simp, by simp⟩
      · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (orderIdealIndicator_nonneg (I : Set E) default),
          orderIdealIndicator_le_one (I : Set E) default⟩
    · change -1 ≤ a * x default + b * y default ∧ a * x default + b * y default ≤ 1
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  · intro x hx
    let a : ℝ := (1 - x default) / 2
    let b : ℝ := (1 + x default) / 2
    have ha : 0 ≤ a := by dsimp only [a]; linarith [hx.2]
    have hb : 0 ≤ b := by dsimp only [b]; linarith [hx.1]
    have hab : a + b = 1 := by dsimp only [a, b]; ring
    have hmem := (convex_polarPreorderPolytope E)
      (negBasisVec_mem_polarPreorderPolytope (default : E))
      (orderIdealIndicator_mem_polarPreorderPolytope (I := ⊤) ⟨default, Set.mem_univ default⟩)
      ha hb hab
    have heq : a • negBasisVec (default : E) +
        b • orderIdealIndicator ((⊤ : LowerSet E) : Set E) = x := funext fun i ↦ by
      rw [Unique.eq_default i, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, negBasisVec_apply_self,
        LowerSet.coe_top, orderIdealIndicator_univ, Pi.one_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [a, b]; ring
    rwa [← heq]

/-- On a one-element preorder $E$ (`Unique E`), `Order.polarPreorderPolytope E` has affine
dimension $1$. -/
theorem affineDim_polarPreorderPolytope_of_unique (E : Type*) [Preorder E] [Unique E] :
    LatticePolytope.affineDim (polarPreorderPolytope E) = 1 := by
  let _ : Fintype E := Fintype.ofSubsingleton default
  rw [affineDim_polarPreorderPolytope E, Fintype.card_unique]

/-- On a one-element preorder $E$ (`Unique E`), `ehrCount (polarPreorderPolytope E) q = 2 * q + 1`.
-/
theorem ehrCount_polarPreorderPolytope_of_unique (E : Type*) [Preorder E] [Unique E] (q : ℕ) :
    LatticePolytope.ehrCount (polarPreorderPolytope E) q = 2 * q + 1 := by
  have hmem : ∀ z : E → ℤ, z ∈ LatticePolytope.latticeSet (polarPreorderPolytope E) q ↔
      -(q : ℤ) ≤ z default ∧ z default ≤ (q : ℤ) := fun z ↦ by
    rw [LatticePolytope.mem_latticeSet, polarPreorderPolytope_of_unique, Set.mem_smul_set]
    refine ⟨?_, fun ⟨hz₁, hz₂⟩ ↦ ?_⟩
    · rintro ⟨x, ⟨hx₁, hx₂⟩, hqx⟩
      have hzd : (z default : ℝ) = (q : ℝ) * x default := (congrFun hqx default).symm
      have hlo : -(q : ℝ) ≤ (z default : ℝ) := by rw [hzd]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have hhi : (z default : ℝ) ≤ (q : ℝ) := by rw [hzd]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · by_cases hq : q = 0
      · subst hq; refine ⟨0, ⟨by norm_num, by norm_num⟩, funext fun i ↦ ?_⟩
        rw [Unique.eq_default i]; simp [show z default = 0 by omega]
      · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
        refine ⟨fun _ ↦ (z default : ℝ) / (q : ℝ), ⟨?_, ?_⟩,
          funext fun i ↦ Unique.eq_default i ▸ mul_div_cancel₀ _ hqpos.ne'⟩
        · rw [le_div_iff₀ hqpos]; linarith [show -(q : ℝ) ≤ (z default : ℝ) by exact_mod_cast hz₁]
        · rw [div_le_one hqpos]; exact_mod_cast hz₂
  have heq : LatticePolytope.latticeSet (polarPreorderPolytope E) q ≃ Fin (2 * q + 1) :=
    { toFun := fun z ↦
        ⟨(z.val default + (q : ℤ)).toNat, by have := (hmem z.val).mp z.property; omega⟩
      invFun := fun k ↦ ⟨fun _ ↦ (k.val : ℤ) - (q : ℤ), (hmem _).mpr ⟨by omega, by omega⟩⟩
      left_inv := fun z ↦ by
        have := (hmem z.val).mp z.property; ext i; rw [Unique.eq_default i]
        change ((z.val default + (q : ℤ)).toNat : ℤ) - (q : ℤ) = z.val default; omega
      right_inv := fun k ↦ by
        ext; change (((k.val : ℤ) - (q : ℤ) + (q : ℤ)).toNat) = k.val; omega }
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma one_sub_X_sq_mul_ehrhartSeries_of_unique (E : Type*) [Preorder E] [Unique E] :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (1 + 1) *
        LatticePolytope.ehrhartSeries (polarPreorderPolytope E) =
      ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
  have hstep1 : (1 - PowerSeries.X : PowerSeries ℝ) *
      LatticePolytope.ehrhartSeries (polarPreorderPolytope E) =
        PowerSeries.mk (fun k : ℕ ↦ if k = 0 then 1 else 2) := by
    ext k; rw [PowerSeries.coeff_mk]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        LatticePolytope.coeff_ehrhartSeries, ehrCount_polarPreorderPolytope_of_unique,
        ite_eq_left rfl]; norm_num
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
        ehrCount_polarPreorderPolytope_of_unique, ehrCount_polarPreorderPolytope_of_unique,
        ite_eq_right (Nat.succ_ne_zero n)]; push_cast; ring
  rw [sq, mul_assoc, hstep1]; ext k
  rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_mk]; norm_num
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    cases m with
    | zero => norm_num
    | succ r => simp

/-- On a one-element preorder $E$ (`Unique E`), `Order.polarPreorderPolytope E` satisfies
`LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope_of_unique (E : Type*) [Preorder E]
    [Unique E] : LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope E) :=
  LatticePolytope.hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_polarPreorderPolytope_of_unique E)
    ((Polynomial.natDegree_add_le 1 Polynomial.X).trans
      (max_le (by simp) Polynomial.natDegree_X_le))
    (one_sub_X_sq_mul_ehrhartSeries_of_unique E)

/-- On a one-element preorder $E$ (`Unique E`), `hStarPoly (polarPreorderPolytope E) = 1 + X`. -/
theorem hStarPoly_polarPreorderPolytope_of_unique (E : Type*) [Preorder E] [Unique E] :
    LatticePolytope.hStarPoly (polarPreorderPolytope E) = 1 + Polynomial.X :=
  LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_polarPreorderPolytope_of_unique E)
    ((Polynomial.natDegree_add_le 1 Polynomial.X).trans
      (max_le (by simp) Polynomial.natDegree_X_le))
    (one_sub_X_sq_mul_ehrhartSeries_of_unique E)

end IsomorphismAndBaseCases

/-! ### The Athanasiadis–Chapoton opposite-preorder conjecture -/

section OppositeConjecture

/-- Object-level statement of the **Athanasiadis–Chapoton Opposite-Preorder Conjecture** (2026,
Conjecture 6.2) for a preorder $E$:
$h^*(\mathcal{R}_\tau^\vee; X) = h^*(\mathcal{R}_{\tau^{\mathrm{op}}}^\vee; X)$. -/
def PolarPreorderOppositeConjectureFor (E : Type*) [Preorder E] : Prop :=
  LatticePolytope.hStarPoly (polarPreorderPolytope E) =
    LatticePolytope.hStarPoly (polarPreorderPolytope Eᵒᵈ)

/-- Definitional characterization of `Order.PolarPreorderOppositeConjectureFor`. -/
theorem polarPreorderOppositeConjectureFor_def (E : Type*) [Preorder E] :
    PolarPreorderOppositeConjectureFor E =
      (LatticePolytope.hStarPoly (polarPreorderPolytope E) =
        LatticePolytope.hStarPoly (polarPreorderPolytope Eᵒᵈ)) := rfl

@[simp, grind =] lemma polarPreorderOppositeConjectureFor_iff {E : Type*} [Preorder E] :
    PolarPreorderOppositeConjectureFor E ↔
      LatticePolytope.hStarPoly (polarPreorderPolytope E) =
        LatticePolytope.hStarPoly (polarPreorderPolytope Eᵒᵈ) := Iff.rfl

/-- **Athanasiadis–Chapoton Opposite-Preorder Conjecture** (2026, Conjecture 6.2): for every finite
preorder $\tau$ on $\{0, \dots, n - 1\}$,
$h^*(\mathcal{R}_\tau^\vee; X) = h^*(\mathcal{R}_{\tau^{\mathrm{op}}}^\vee; X)$. -/
def AthanasiadisChapotonOppositeConjecture : Prop :=
  ∀ (n : ℕ) (p : Preorder (Fin n)), @PolarPreorderOppositeConjectureFor (Fin n) p

/-- Definitional characterization of `Order.AthanasiadisChapotonOppositeConjecture`. -/
theorem athanasiadisChapotonOppositeConjecture_def :
    AthanasiadisChapotonOppositeConjecture =
      ∀ (n : ℕ) (p : Preorder (Fin n)), @PolarPreorderOppositeConjectureFor (Fin n) p := rfl

@[simp, grind =] lemma athanasiadisChapotonOppositeConjecture_iff :
    AthanasiadisChapotonOppositeConjecture ↔
      ∀ (n : ℕ) (p : Preorder (Fin n)), @PolarPreorderOppositeConjectureFor (Fin n) p := Iff.rfl

/-- Duality symmetry of `Order.PolarPreorderOppositeConjectureFor`. -/
theorem PolarPreorderOppositeConjectureFor.symm {E : Type*} [Preorder E]
    (h : PolarPreorderOppositeConjectureFor E) : PolarPreorderOppositeConjectureFor Eᵒᵈ :=
  polarPreorderOppositeConjectureFor_iff.mpr (polarPreorderOppositeConjectureFor_iff.mp h).symm

/-- Invariance of `Order.PolarPreorderOppositeConjectureFor` under preorder isomorphism. -/
theorem polarPreorderOppositeConjectureFor_congr {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    (e : E₁ ≃o E₂) :
    PolarPreorderOppositeConjectureFor E₁ ↔ PolarPreorderOppositeConjectureFor E₂ := by
  rw [polarPreorderOppositeConjectureFor_iff, polarPreorderOppositeConjectureFor_iff,
    hStarPoly_polarPreorderPolytope_congr e, hStarPoly_polarPreorderPolytope_congr e.dual]

/-- Universe-polymorphic equivalence under standard Lean axioms:
`Order.AthanasiadisChapotonOppositeConjecture` holds if and only if
`Order.PolarPreorderOppositeConjectureFor E` holds for every finite preorder `E : Type u`. -/
theorem athanasiadisChapotonOppositeConjecture_iff_forall_finite.{u} :
    AthanasiadisChapotonOppositeConjecture ↔
      ∀ (E : Type u) [Preorder E] [Finite E], PolarPreorderOppositeConjectureFor E := by
  refine ⟨fun h E _ _ ↦ ?_, fun h n p ↦ ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E
    let p : Preorder (Fin n) := Preorder.lift e.symm
    let eIso : @OrderIso E (Fin n) _ p.toLE :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp }
    exact (@polarPreorderOppositeConjectureFor_congr E (Fin n) _ p eIso).mpr (h n p)
  · let pLift : Preorder (ULift.{u} (Fin n)) :=
      @Preorder.lift (ULift.{u} (Fin n)) (Fin n) p ULift.down
    let eIso : @OrderIso (ULift.{u} (Fin n)) (Fin n) pLift.toLE p.toLE :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    exact (@polarPreorderOppositeConjectureFor_congr (ULift.{u} (Fin n)) (Fin n) pLift p eIso).mp
      (@h (ULift.{u} (Fin n)) pLift inferInstance)

/-- Every self-dual preorder ($E \simeq_o E^{\mathrm{op}}$) unconditionally satisfies
`Order.PolarPreorderOppositeConjectureFor` under standard Lean axioms. -/
theorem polarPreorderOppositeConjectureFor_of_selfDual {E : Type*} [Preorder E]
    (e : E ≃o Eᵒᵈ) : PolarPreorderOppositeConjectureFor E :=
  polarPreorderOppositeConjectureFor_iff.mpr (hStarPoly_polarPreorderPolytope_congr e)

/-- Every symmetric preorder ($i \le j \implies j \le i$) unconditionally satisfies
`Order.PolarPreorderOppositeConjectureFor` under standard Lean axioms. -/
theorem polarPreorderOppositeConjectureFor_of_symm {E : Type*} [Preorder E]
    (hsym : ∀ i j : E, i ≤ j → j ≤ i) : PolarPreorderOppositeConjectureFor E :=
  polarPreorderOppositeConjectureFor_of_selfDual
    { toEquiv := OrderDual.toDual, map_rel_iff' := fun {i j} ↦ ⟨hsym j i, hsym i j⟩ }

/-- Every empty preorder unconditionally satisfies `Order.PolarPreorderOppositeConjectureFor` in
standard Lean axioms. -/
theorem polarPreorderOppositeConjectureFor_of_isEmpty (E : Type*) [Preorder E] [IsEmpty E] :
    PolarPreorderOppositeConjectureFor E :=
  polarPreorderOppositeConjectureFor_of_symm fun i ↦ isEmptyElim i

/-- Every singleton preorder (`Unique E`) unconditionally satisfies
`Order.PolarPreorderOppositeConjectureFor` under standard Lean axioms. -/
theorem polarPreorderOppositeConjectureFor_of_unique (E : Type*) [Preorder E] [Unique E] :
    PolarPreorderOppositeConjectureFor E :=
  polarPreorderOppositeConjectureFor_of_symm fun i j _ ↦ by rw [Subsingleton.elim i j]

/-- Every finite linear order unconditionally satisfies `Order.PolarPreorderOppositeConjectureFor`
under standard Lean axioms, since reversing a finite chain gives $E \simeq_o E^{\mathrm{op}}$. -/
theorem polarPreorderOppositeConjectureFor_of_linearOrder (E : Type*) [LinearOrder E] [Finite E] :
    PolarPreorderOppositeConjectureFor E := by
  have := Fintype.ofFinite E
  let emb : Fin (Fintype.card E) ↪o E := (Finset.univ : Finset E).orderEmbOfFin Finset.card_univ
  have hsurj : Function.Surjective emb :=
    Set.range_eq_univ.mp (by rw [Finset.range_orderEmbOfFin, Finset.coe_univ])
  let eFin : Fin (Fintype.card E) ≃o E :=
    { toEquiv := Equiv.ofBijective emb ⟨emb.injective, hsurj⟩, map_rel_iff' := emb.map_rel_iff }
  exact polarPreorderOppositeConjectureFor_of_selfDual
    (eFin.symm.trans (Fin.revOrderIso.symm.trans eFin.dual))

end OppositeConjecture

end Order
