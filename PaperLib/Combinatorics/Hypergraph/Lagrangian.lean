module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Hypergraph Lagrangians, Simplex Optimality, and Shift-Link Symmetrization

Variational theory of hypergraph Lagrangians over `TauCeti.UniformHypergraph`:
standard simplex and Lagrangian (`simplexSet`, `lagrangianPoly`, `lagrangian`, `IsOptimalWeight`),
monotonicity/KKT (`lagrangian_mono_of_embeds`, `lagrangianPartial`,
`IsOptimalWeight.lagrangianPartial_le`), shift-link symmetrization (`shiftLink`, `pairAvg`,
`IsPairwiseSymmetric`), and complete hypergraph evaluations (`lagrangian_complete`).

## Main declarations

- `TauCeti.UniformHypergraph.simplexSet`, `isCompact_simplexSet`, `convex_simplexSet`,
  `nonempty_simplexSet_iff`, `lagrangianPoly`, `continuous_lagrangianPoly`, `lagrangianPoly_smul`,
  `lagrangian`, `IsOptimalWeight`
- `TauCeti.UniformHypergraph.lagrangian_nonneg`, `lagrangianPoly_le_lagrangian`,
  `exists_isOptimalWeight`, `card_edges_div_pow_le_lagrangian`,
  `factorial_mul_lagrangianPoly_le_one`, `factorial_mul_lagrangian_le_one`,
  `factorial_mul_lagrangian_le_one_sub`, `factorial_mul_lagrangian_lt_one`,
  `lagrangian_mono_of_embeds`, `lagrangian_mono_subset`, `lagrangian_induce_le`,
  `Iso.lagrangian_eq`, `IsIso.lagrangian_eq`, `lagrangian_mapEquiv`,
  `lagrangianPartial`, `hasDerivAt_lagrangianPoly_update`, `sum_mul_lagrangianPartial_eq`,
  `IsOptimalWeight.lagrangianPartial_le`, `IsOptimalWeight.lagrangianPartial_eq_of_pos`
- `TauCeti.UniformHypergraph.shiftLink`, `pairAvg`, `pairAvg_mem_simplexSet`,
  `lagrangianPoly_pairAvg_sub`, `lagrangianPoly_le_pairAvg`, `eq_of_lagrangianPoly_pairAvg_eq`,
  `IsPairwiseSymmetric`, `exists_const_on_of_isPairwiseSymmetric`,
  `exists_isOptimalWeight_const_on_family`
- `TauCeti.UniformHypergraph.lagrangian_complete`, `lagrangian_complete_self`,
  `lagrangian_complete_three_three`, `lagrangian_complete_three_four`

## References

* Zilong Yan, Yuejian Peng, *Non-jumping Tur\'an densities of hypergraphs*, arXiv:2112.14943
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### 1. Standard simplex, Lagrangian polynomial, and hypergraph Lagrangian -/

section BasicLagrangian

variable {r : ℕ} {V : Type*}

/-- The **standard probability simplex** `Δ_V` on a finite vertex type `V`: nonnegative real
weight vectors summing to `1`. -/
def simplexSet (V : Type*) [Fintype V] : Set (V → ℝ) := {x : V → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

lemma simplexSet_def (V : Type*) [Fintype V] :
    simplexSet V = {x : V → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1} := by rfl

lemma mem_simplexSet_iff [Fintype V] {x : V → ℝ} :
    x ∈ simplexSet V ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 := Iff.rfl

/-- The standard probability simplex `simplexSet V` is compact in `V → ℝ`. -/
theorem isCompact_simplexSet (V : Type*) [Fintype V] : IsCompact (simplexSet V) := by
  have hc : IsClosed (simplexSet V) := by
    rw [show simplexSet V = (⋂ v : V, {x : V → ℝ | 0 ≤ x v}) ∩ {x : V → ℝ | ∑ v, x v = 1} by
      ext x; simp [mem_simplexSet_iff]]
    exact (isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (continuous_finsetSum _ fun v _ ↦ continuous_apply v) continuous_const)
  exact IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ ↦ 1)) hc
    fun x hx ↦ ⟨hx.1, fun v ↦ hx.2 ▸ single_le_sum (fun w _ ↦ hx.1 w) (mem_univ v)⟩

/-- The standard probability simplex `simplexSet V` is convex in `V → ℝ`. -/
theorem convex_simplexSet (V : Type*) [Fintype V] : Convex ℝ (simplexSet V) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
      mul_one, hab]⟩

/-- On a nonempty finite vertex type `V`, `simplexSet V` is nonempty. -/
theorem nonempty_simplexSet (V : Type*) [Fintype V] [Nonempty V] : (simplexSet V).Nonempty := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨fun v ↦ if v = v₀ then 1 else 0, fun v ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩

/-- `simplexSet V` is nonempty if and only if `V` is nonempty. -/
theorem nonempty_simplexSet_iff (V : Type*) [Fintype V] : (simplexSet V).Nonempty ↔ Nonempty V := by
  refine ⟨fun ⟨x, _, hsum⟩ ↦ ?_, fun _ ↦ nonempty_simplexSet V⟩
  by_contra h; have : IsEmpty V := not_nonempty_iff.mp h; simp at hsum

/-- The **hypergraph Lagrangian polynomial** `λ(G, x) = ∑ e ∈ G.edges, ∏ v ∈ e, x v` of an
`r`-uniform hypergraph `G` evaluated at `x : V → ℝ`. -/
def lagrangianPoly {r : ℕ} {V : Type*} (G : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  ∑ e ∈ G.edges, ∏ v ∈ e, x v

lemma lagrangianPoly_def (G : UniformHypergraph r V) (x : V → ℝ) :
    G.lagrangianPoly x = ∑ e ∈ G.edges, ∏ v ∈ e, x v := by rfl

@[simp] lemma lagrangianPoly_empty (r : ℕ) (V : Type*) (x : V → ℝ) :
    (empty r V).lagrangianPoly x = 0 := by simp [lagrangianPoly_def]

/-- The Lagrangian polynomial `G.lagrangianPoly : (V → ℝ) → ℝ` is continuous. -/
theorem continuous_lagrangianPoly (G : UniformHypergraph r V) : Continuous G.lagrangianPoly := by
  rw [show G.lagrangianPoly = fun x ↦ ∑ e ∈ G.edges, ∏ v ∈ e, x v from funext G.lagrangianPoly_def]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetProd _ fun v _ ↦ continuous_apply v

lemma lagrangianPoly_nonneg (G : UniformHypergraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ G.lagrangianPoly x :=
  lagrangianPoly_def G x ▸ sum_nonneg fun _ _ ↦ prod_nonneg fun v _ ↦ hx v

/-- The Lagrangian polynomial `G.lagrangianPoly` is homogeneous of degree `r`. -/
theorem lagrangianPoly_smul (G : UniformHypergraph r V) (c : ℝ) (x : V → ℝ) :
    G.lagrangianPoly (c • x) = c ^ r * G.lagrangianPoly x := by
  rw [lagrangianPoly_def, lagrangianPoly_def, mul_sum]
  exact sum_congr rfl fun e he ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, G.edge_card e he]

lemma lagrangianPoly_mono_subset {G₁ G₂ : UniformHypergraph r V} (hsub : G₁.edges ⊆ G₂.edges)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : G₁.lagrangianPoly x ≤ G₂.lagrangianPoly x :=
  lagrangianPoly_def G₁ x ▸ lagrangianPoly_def G₂ x ▸
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ prod_nonneg fun v _ ↦ hx v

/-- The **hypergraph Lagrangian** `λ(G) = sup_{x ∈ Δ_V} λ(G, x)` of an `r`-uniform hypergraph `G`
on a finite vertex type `V` (taking `sSup ∅ = 0` when `V` is empty). -/
noncomputable def lagrangian [Fintype V] (G : UniformHypergraph r V) : ℝ :=
  sSup (G.lagrangianPoly '' simplexSet V)

lemma lagrangian_def [Fintype V] (G : UniformHypergraph r V) :
    G.lagrangian = sSup (G.lagrangianPoly '' simplexSet V) := by rfl

@[simp] lemma lagrangian_empty [Fintype V] (r : ℕ) : (empty r V).lagrangian = 0 := by
  rw [lagrangian_def]; by_cases hV : Nonempty V
  · rw [show (empty r V).lagrangianPoly '' simplexSet V = {0} by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff, lagrangianPoly_empty]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := nonempty_simplexSet V; ⟨x, hx, h.symm⟩⟩,
      csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hV ((nonempty_simplexSet_iff V).mp hne),
      Set.image_empty, Real.sSup_empty]

@[simp] lemma lagrangian_of_isEmpty [Fintype V] [IsEmpty V] (G : UniformHypergraph r V) :
    G.lagrangian = 0 := by
  have hemp : simplexSet V = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦ by
    obtain ⟨v⟩ := (nonempty_simplexSet_iff V).mp hne; exact isEmptyElim v
  rw [lagrangian_def, hemp, Set.image_empty, Real.sSup_empty]

/-- Predicate asserting that `x ∈ simplexSet V` attains the hypergraph Lagrangian `G.lagrangian`. -/
def IsOptimalWeight [Fintype V] (G : UniformHypergraph r V) (x : V → ℝ) : Prop :=
  x ∈ simplexSet V ∧ G.lagrangianPoly x = G.lagrangian

lemma isOptimalWeight_def [Fintype V] (G : UniformHypergraph r V) (x : V → ℝ) :
    G.IsOptimalWeight x = (x ∈ simplexSet V ∧ G.lagrangianPoly x = G.lagrangian) := by rfl

@[simp, grind =] lemma isOptimalWeight_iff [Fintype V] {G : UniformHypergraph r V} {x : V → ℝ} :
    G.IsOptimalWeight x ↔ x ∈ simplexSet V ∧ G.lagrangianPoly x = G.lagrangian := Iff.rfl

end BasicLagrangian

/-! ### 2. Monotonicity, isomorphism invariance, Euler identity, and simplex KKT -/

section MonoAndKKT

variable {r : ℕ} {U V W : Type*}

/-- Every `r`-uniform hypergraph on a finite vertex type has nonnegative Lagrangian. -/
theorem lagrangian_nonneg [Fintype V] (G : UniformHypergraph r V) : 0 ≤ G.lagrangian := by
  by_cases hV : Nonempty V
  · rcases nonempty_simplexSet V with ⟨x, hx⟩
    exact (G.lagrangianPoly_nonneg hx.1).trans (le_csSup
      ((isCompact_simplexSet V).bddAbove_image G.continuous_lagrangianPoly.continuousOn)
      (Set.mem_image_of_mem _ hx))
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [lagrangian_of_isEmpty]

/-- For every feasible weight `x ∈ simplexSet V`, `G.lagrangianPoly x ≤ G.lagrangian`. -/
theorem lagrangianPoly_le_lagrangian [Fintype V] (G : UniformHypergraph r V) {x : V → ℝ}
    (hx : x ∈ simplexSet V) : G.lagrangianPoly x ≤ G.lagrangian :=
  le_csSup ((isCompact_simplexSet V).bddAbove_image G.continuous_lagrangianPoly.continuousOn)
    (Set.mem_image_of_mem _ hx)

/-- On a nonempty finite vertex type `V`, `G` admits an optimal vertex weight `x ∈ simplexSet V`. -/
theorem exists_isOptimalWeight [Fintype V] [Nonempty V] (G : UniformHypergraph r V) :
    ∃ x : V → ℝ, G.IsOptimalWeight x := by
  rcases (isCompact_simplexSet V).exists_isMaxOn (nonempty_simplexSet V)
    G.continuous_lagrangianPoly.continuousOn with ⟨x, hx, hmax⟩
  refine ⟨x, hx, ?_⟩; rw [lagrangian_def]
  exact (IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hx,
    by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩).symm

/-- **Uniform-weight lower bound**: `#G.edges / |V| ^ r ≤ G.lagrangian`. -/
theorem card_edges_div_pow_le_lagrangian [Fintype V] [Nonempty V] (G : UniformHypergraph r V) :
    (#G.edges : ℝ) / (Fintype.card V : ℝ) ^ r ≤ G.lagrangian := by
  have hc : (0 : ℝ) < Fintype.card V := by positivity
  let u : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
  have hu : u ∈ simplexSet V :=
    ⟨fun _ ↦ by positivity, by simp [u, sum_const, card_univ, nsmul_eq_mul, hc.ne']⟩
  exact (show G.lagrangianPoly u = (#G.edges : ℝ) / (Fintype.card V : ℝ) ^ r by
    rw [lagrangianPoly_def, sum_congr rfl (g := fun _ ↦ 1 / (Fintype.card V : ℝ) ^ r) fun e he ↦ by
      simp [u, prod_const, G.edge_card e he, one_div], sum_const, nsmul_eq_mul, mul_one_div]) ▸
    G.lagrangianPoly_le_lagrangian hu

private lemma sum_inj_tuples_prod_eq [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (x : V → ℝ) :
    (r.factorial : ℝ) * G.lagrangianPoly x =
      ∑ p ∈ (univ : Finset (Fin r → V)).filter
        (fun p ↦ Function.Injective p ∧ univ.image p ∈ G.edges), ∏ i : Fin r, x (p i) := by
  classical
  rw [lagrangianPoly_def, mul_sum]
  let fib : Finset V → Finset (Fin r → V) := fun e ↦
    (univ : Finset (Fin r → V)).filter fun p ↦ Function.Injective p ∧ univ.image p = e
  have hpart : (univ : Finset (Fin r → V)).filter
      (fun p ↦ Function.Injective p ∧ univ.image p ∈ G.edges) = G.edges.biUnion fib := by
    ext p; simp only [fib, mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun ⟨hi, hp⟩ ↦ ⟨univ.image p, hp, hi, rfl⟩, fun ⟨e, he, hi, h⟩ ↦ ⟨hi, h ▸ he⟩⟩
  have hdisj : Set.PairwiseDisjoint (G.edges : Set (Finset V)) fib := fun e₁ _ e₂ _ hne ↦ by
    change Disjoint (fib e₁) (fib e₂); rw [Finset.disjoint_left]
    exact fun p h₁ h₂ ↦ hne (((mem_filter.mp h₁).2.2).symm.trans (mem_filter.mp h₂).2.2)
  rw [hpart, sum_biUnion hdisj]; refine sum_congr rfl fun e he ↦ ?_
  have hcard_fib : #(fib e) = r.factorial := by
    have hbij : Fintype.card (Fin r ≃ ↥e) = #(fib e) := by
      rw [← card_univ]; refine card_bij (fun (φ : Fin r ≃ ↥e) _ ↦ fun i ↦ (φ i).val) ?_ ?_ ?_
      · intro φ _; refine mem_filter.mpr ⟨mem_univ _, Subtype.val_injective.comp φ.injective, ?_⟩
        ext v; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).property, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, by simp⟩⟩
      · intro _ _ _ _ hEq; ext i; exact congrFun hEq i
      · intro p hp; rcases mem_filter.mp hp with ⟨_, hinj, hEq⟩
        let f : Fin r ↪ ↥e := ⟨fun i ↦ ⟨p i, hEq ▸ mem_image_of_mem p (mem_univ i)⟩,
          fun i j hij ↦ hinj (congrArg Subtype.val hij)⟩
        exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨f.injective, by rw [Fintype.card_fin, Fintype.card_coe, G.edge_card e he]⟩),
          mem_univ _, funext fun _ ↦ rfl⟩
    rw [← hbij, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r))
      (Fintype.equivFinOfCardEq (show Fintype.card ↥e = r by simp [G.edge_card e he]))),
      Fintype.card_perm, Fintype.card_fin]
  rw [sum_congr rfl (g := fun _ ↦ ∏ v ∈ e, x v) fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨_, hinj, hEq⟩
      rw [← hEq, prod_image (fun _ _ _ _ hij ↦ hinj hij)],
    sum_const, hcard_fib, nsmul_eq_mul]

/-- For `1 ≤ r` and `x ∈ simplexSet V`, `r! * G.lagrangianPoly x ≤ 1`. -/
theorem factorial_mul_lagrangianPoly_le_one [Fintype V] (G : UniformHypergraph r V) (_hr : 1 ≤ r)
    {x : V → ℝ} (hx : x ∈ simplexSet V) : (r.factorial : ℝ) * G.lagrangianPoly x ≤ 1 := by
  classical
  rw [sum_inj_tuples_prod_eq, ← (by rw [← Fintype.sum_pow, hx.2, one_pow] :
    ∑ p : Fin r → V, (∏ i : Fin r, x (p i)) = 1)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hx.1 _

/-- For `1 ≤ r`, `r! * G.lagrangian ≤ 1`. -/
theorem factorial_mul_lagrangian_le_one [Fintype V] (G : UniformHypergraph r V) (hr : 1 ≤ r) :
    (r.factorial : ℝ) * G.lagrangian ≤ 1 := by
  by_cases hV : Nonempty V
  · rcases G.exists_isOptimalWeight with ⟨x, hx, hEq⟩
    exact hEq ▸ G.factorial_mul_lagrangianPoly_le_one hr hx
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [lagrangian_of_isEmpty, mul_zero]; norm_num

/-- For `2 ≤ r` on a nonempty finite vertex type `V`,
`r! * G.lagrangian ≤ 1 - 1 / |V| ^ (r - 1)`. -/
theorem factorial_mul_lagrangian_le_one_sub [Fintype V] [Nonempty V] (G : UniformHypergraph r V)
    (hr : 2 ≤ r) :
    (r.factorial : ℝ) * G.lagrangian ≤ 1 - 1 / (Fintype.card V : ℝ) ^ (r - 1) := by
  classical
  rcases G.exists_isOptimalWeight with ⟨x, hx, hEq⟩
  rw [← hEq, sum_inj_tuples_prod_eq]
  let S := (univ : Finset (Fin r → V)).filter
    fun p ↦ Function.Injective p ∧ univ.image p ∈ G.edges
  let D := (univ : Finset (Fin r → V)).filter fun p ↦ ∃ v : V, p = Function.const (Fin r) v
  have hdisj : Disjoint S D := by
    rw [Finset.disjoint_left]; rintro p hpS hpD
    rcases mem_filter.mp hpS with ⟨_, hinj, _⟩; rcases mem_filter.mp hpD with ⟨_, v, rfl⟩
    exact (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩) (hinj rfl)
  have hsum_le : (∑ p ∈ S, ∏ i : Fin r, x (p i)) + ∑ p ∈ D, ∏ i : Fin r, x (p i) ≤ 1 := by
    rw [← sum_union hdisj, ← (by rw [← Fintype.sum_pow, hx.2, one_pow] :
      ∑ p : Fin r → V, (∏ i : Fin r, x (p i)) = 1)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hx.1 _
  have hD_eq : ∑ p ∈ D, ∏ i : Fin r, x (p i) = ∑ v : V, x v ^ r := by
    refine sum_bij (fun p _ ↦ p ⟨0, by omega⟩) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h0; rcases mem_filter.mp hp₁ with ⟨_, _, rfl⟩
      rcases mem_filter.mp hp₂ with ⟨_, _, rfl⟩; simp_all [Function.const_apply]
    · intro v _; exact ⟨Function.const (Fin r) v, mem_filter.mpr ⟨mem_univ _, v, rfl⟩, rfl⟩
    · intro p hp; rcases mem_filter.mp hp with ⟨_, v, rfl⟩; simp [prod_const]
  have hcardpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hjensen : 1 / (Fintype.card V : ℝ) ^ (r - 1) ≤ ∑ v : V, x v ^ r := by
    have hmap := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (t := univ)
      (w := fun _ : V ↦ 1 / (Fintype.card V : ℝ)) (p := x) (fun _ _ ↦ by positivity)
      (by simp [sum_const, card_univ, nsmul_eq_mul, hcardpos.ne']) (fun v _ ↦ hx.1 v)
    simp only [smul_eq_mul, ← mul_sum, hx.2, mul_one, one_div, inv_pow] at hmap
    rw [show (Fintype.card V : ℝ) ^ r = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (r - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_add, pow_one, mul_comm],
      mul_inv] at hmap
    have hmap' : (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) ^ (r - 1))⁻¹ ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ v : V, x v ^ r := by simpa [mul_comm] using hmap
    rw [mul_le_mul_iff_right₀ (inv_pos.mpr hcardpos)] at hmap'
    simpa [one_div, inv_pow] using hmap'
  change (∑ p ∈ S, ∏ i : Fin r, x (p i)) ≤ 1 - 1 / (Fintype.card V : ℝ) ^ (r - 1); linarith

/-- For `2 ≤ r` on any finite vertex type `V`, `r! * G.lagrangian < 1`. -/
theorem factorial_mul_lagrangian_lt_one [Fintype V] (G : UniformHypergraph r V) (hr : 2 ≤ r) :
    (r.factorial : ℝ) * G.lagrangian < 1 := by
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < 1 / (Fintype.card V : ℝ) ^ (r - 1) := by positivity
    linarith [G.factorial_mul_lagrangian_le_one_sub hr]
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [lagrangian_of_isEmpty, mul_zero]; norm_num

/-- **Embedding monotonicity**: if `G₁` embeds into `G₂`, then `G₁.lagrangian ≤ G₂.lagrangian`. -/
theorem lagrangian_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {G₁ : UniformHypergraph r U} {G₂ : UniformHypergraph r V} (hemb : G₁.Embeds G₂) :
    G₁.lagrangian ≤ G₂.lagrangian := by
  by_cases hU : Nonempty U
  · classical
    rcases embeds_iff.mp hemb with ⟨φ, hφ⟩; rcases isEmbed_iff.mp hφ with ⟨hφinj, hφhom⟩
    rcases G₁.exists_isOptimalWeight with ⟨x, hx, hEq⟩
    let y : V → ℝ := fun w ↦ if hw : ∃ u : U, φ u = w then x hw.choose else 0
    have hy_app : ∀ u : U, y (φ u) = x u := fun u ↦ by
      dsimp only [y]; split_ifs with hex
      · exact congrArg x (hφinj hex.choose_spec)
      · exact absurd ⟨u, rfl⟩ hex
    have hy_nn : ∀ w : V, 0 ≤ y w := fun w ↦ by
      dsimp only [y]; split_ifs with hw <;> [exact hx.1 hw.choose; exact le_rfl]
    have hy_sum : ∑ w : V, y w = 1 := by
      have hz : ∑ w ∈ univ \ univ.image φ, y w = 0 := sum_eq_zero fun w hw ↦ by
        simp [y, show ¬ ∃ u : U, φ u = w from fun ⟨u, hu⟩ ↦
          (mem_sdiff.mp hw).2 (mem_image.mpr ⟨u, mem_univ u, hu⟩)]
      rw [← union_sdiff_of_subset (subset_univ (univ.image φ)),
        sum_union disjoint_sdiff_self_right, hz, add_zero, sum_image (fun a _ b _ h ↦ hφinj h)]
      simpa [hy_app] using hx.2
    have hpoly : G₁.lagrangianPoly x ≤ G₂.lagrangianPoly y := by
      rw [lagrangianPoly_def, lagrangianPoly_def]
      have hterm : ∀ e ∈ G₁.edges, ∏ v ∈ e, x v = ∏ w ∈ e.image φ, y w := fun e _ ↦ by
        rw [prod_image (fun a _ b _ h ↦ hφinj h)]; exact prod_congr rfl fun u _ ↦ (hy_app u).symm
      rw [sum_congr rfl hterm, ← sum_image (f := fun f ↦ ∏ w ∈ f, y w)
          (fun e₁ _ e₂ _ h ↦ Finset.image_injective hφinj h)]
      exact sum_le_sum_of_subset_of_nonneg (fun f hf ↦ by
        rcases mem_image.mp hf with ⟨e, he, rfl⟩; exact hφhom.image_mem he)
        (fun _ _ _ ↦ prod_nonneg fun w _ ↦ hy_nn w)
    exact hEq ▸ hpoly.trans (G₂.lagrangianPoly_le_lagrangian ⟨hy_nn, hy_sum⟩)
  · have : IsEmpty U := not_nonempty_iff.mp hU; rw [G₁.lagrangian_of_isEmpty]
    exact G₂.lagrangian_nonneg

/-- **Subhypergraph edge-inclusion monotonicity**: if `G₁.edges ⊆ G₂.edges`, then
`G₁.lagrangian ≤ G₂.lagrangian`. -/
theorem lagrangian_mono_subset [Fintype V] {G₁ G₂ : UniformHypergraph r V}
    (hsub : G₁.edges ⊆ G₂.edges) : G₁.lagrangian ≤ G₂.lagrangian := by
  classical
  exact lagrangian_mono_of_embeds (embeds_iff.mpr ⟨id, isEmbed_iff.mpr
    ⟨Function.injective_id, (G₁.isHom_id).mono_right hsub⟩⟩)

/-- Inducing on a vertex subset `U` cannot increase the Lagrangian. -/
theorem lagrangian_induce_le [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (U : Finset V) : (G.induce U).lagrangian ≤ G.lagrangian :=
  lagrangian_mono_subset fun _ he ↦ (mem_induce_edges_iff.mp he).1

/-- Isomorphic `r`-uniform hypergraphs have equal Lagrangians. -/
theorem Iso.lagrangian_eq [Fintype U] [Fintype V] {G₁ : UniformHypergraph r U}
    {G₂ : UniformHypergraph r V} (φ : G₁.Iso G₂) : G₁.lagrangian = G₂.lagrangian := by
  classical
  exact le_antisymm (lagrangian_mono_of_embeds φ.isInducedEmbed.isEmbed.embeds)
    (lagrangian_mono_of_embeds φ.symm.isInducedEmbed.isEmbed.embeds)

/-- If `G₁.IsIso G₂`, then `G₁.lagrangian = G₂.lagrangian`. -/
theorem IsIso.lagrangian_eq [Fintype U] [Fintype V] {G₁ : UniformHypergraph r U}
    {G₂ : UniformHypergraph r V} (h : G₁.IsIso G₂) : G₁.lagrangian = G₂.lagrangian := by
  rcases isIso_iff.mp h with ⟨φ⟩; exact φ.lagrangian_eq

@[simp] theorem lagrangian_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V)
    (G : UniformHypergraph r U) : (G.mapEquiv φ).lagrangian = G.lagrangian :=
  (G.isoMapEquiv φ).symm.lagrangian_eq

/-- Partial derivative `∂λ(G, x) / ∂x_u = ∑_{e ∈ E(G), u ∈ e} ∏_{w ∈ e \ {u}} x_w` of the
Lagrangian polynomial with respect to vertex `u`. -/
def lagrangianPartial [DecidableEq V] (G : UniformHypergraph r V) (x : V → ℝ) (u : V) : ℝ :=
  ∑ e ∈ G.edges.filter (u ∈ ·), ∏ w ∈ e.erase u, x w

lemma lagrangianPartial_def [DecidableEq V] (G : UniformHypergraph r V) (x : V → ℝ) (u : V) :
    G.lagrangianPartial x u = ∑ e ∈ G.edges.filter (u ∈ ·), ∏ w ∈ e.erase u, x w := by rfl

/-- Along coordinate `u`, `t ↦ G.lagrangianPoly (Function.update x u t)` is differentiable with
derivative `G.lagrangianPartial x u` at `x u`. -/
theorem hasDerivAt_lagrangianPoly_update [DecidableEq V] (G : UniformHypergraph r V)
    (x : V → ℝ) (u : V) :
    HasDerivAt (fun t ↦ G.lagrangianPoly (Function.update x u t))
      (G.lagrangianPartial x u) (x u) := by
  have hterm : ∀ e ∈ G.edges, HasDerivAt (fun t ↦ ∏ v ∈ e, Function.update x u t v)
      (if u ∈ e then ∏ w ∈ e.erase u, x w else 0) (x u) := fun e _ ↦ by
    by_cases hu : u ∈ e
    · simp only [hu, ↓reduceIte]
      rw [show (fun t ↦ ∏ v ∈ e, Function.update x u t v) = fun t ↦ t * ∏ w ∈ e.erase u, x w by
        funext t; rw [← mul_prod_erase e _ hu, Function.update_self,
          prod_update_of_notMem (notMem_erase u e)]]
      simpa using (hasDerivAt_id (x u)).mul_const (∏ w ∈ e.erase u, x w)
    · simp only [hu, ↓reduceIte]
      rw [show (fun t ↦ ∏ v ∈ e, Function.update x u t v) = fun _ ↦ ∏ v ∈ e, x v from
        funext fun t ↦ prod_update_of_notMem hu x t]
      exact hasDerivAt_const (x u) _
  rw [show (fun t ↦ G.lagrangianPoly (Function.update x u t)) =
      fun t ↦ ∑ e ∈ G.edges, ∏ v ∈ e, Function.update x u t v from
      funext fun _ ↦ lagrangianPoly_def _ _,
    ← (by rw [lagrangianPartial_def, sum_filter] :
      (∑ e ∈ G.edges, if u ∈ e then ∏ w ∈ e.erase u, x w else 0) = G.lagrangianPartial x u)]
  exact HasDerivAt.fun_sum hterm

/-- **Euler's homogeneous identity**:
`∑ v : V, x v * G.lagrangianPartial x v = r * G.lagrangianPoly x`. -/
theorem sum_mul_lagrangianPartial_eq [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (x : V → ℝ) : ∑ v : V, x v * G.lagrangianPartial x v = (r : ℝ) * G.lagrangianPoly x := by
  calc ∑ v : V, x v * G.lagrangianPartial x v
      = ∑ v : V, ∑ e ∈ G.edges, if v ∈ e then ∏ w ∈ e, x w else 0 := sum_congr rfl fun v _ ↦ by
          rw [lagrangianPartial_def, mul_sum, sum_filter]
          exact sum_congr rfl fun e _ ↦ by split_ifs with hv <;> [exact mul_prod_erase e x hv; simp]
    _ = ∑ e ∈ G.edges, ∑ v : V, if v ∈ e then ∏ w ∈ e, x w else 0 := sum_comm
    _ = ∑ e ∈ G.edges, (r : ℝ) * (∏ w ∈ e, x w) := sum_congr rfl fun e he ↦ by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, G.edge_card e he,
            nsmul_eq_mul]
    _ = (r : ℝ) * G.lagrangianPoly x := by rw [← mul_sum, lagrangianPoly_def]

private lemma sum_erase_pair_eq [Fintype V] [DecidableEq V] {x y : V → ℝ} {a b : V} (hab : a ≠ b)
    (hrest : ∀ w ∉ ({a, b} : Finset V), y w = x w) (hxsum : ∑ w : V, x w = 1) :
    ∑ w : V, y w = y a + y b + (1 - x a - x b) := by
  have hbm : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  have hrest_eq : ∑ w ∈ (univ.erase a).erase b, y w = ∑ w ∈ (univ.erase a).erase b, x w :=
    sum_congr rfl fun w hw ↦ hrest w (by
      simp [(mem_erase.mp (mem_erase.mp hw).2).1, (mem_erase.mp hw).1])
  rw [← add_sum_erase univ y (mem_univ a), ← add_sum_erase (univ.erase a) y hbm, hrest_eq]
  rw [← add_sum_erase univ x (mem_univ a), ← add_sum_erase (univ.erase a) x hbm] at hxsum; linarith

private lemma hasDerivAt_shift_lagrangianPoly [DecidableEq V] (G : UniformHypergraph r V)
    (x : V → ℝ) {a b : V} (hab : a ≠ b) :
    HasDerivAt
      (fun t ↦ G.lagrangianPoly fun w ↦ if w = a then x a + t else if w = b then x b - t else x w)
      (G.lagrangianPartial x a - G.lagrangianPartial x b) 0 := by
  let γ : ℝ → V → ℝ := fun t w ↦ if w = a then x a + t else if w = b then x b - t else x w
  have hterm : ∀ e ∈ G.edges, HasDerivAt (fun t ↦ ∏ w ∈ e, γ t w)
      ((if a ∈ e then ∏ w ∈ e.erase a, x w else 0) -
        if b ∈ e then ∏ w ∈ e.erase b, x w else 0) 0 := fun e _ ↦ by
    have ha_d : HasDerivAt (fun t : ℝ ↦ if a ∈ e then x a + t else 1) (if a ∈ e then 1 else 0) 0 :=
      by by_cases ha : a ∈ e <;> [simpa [ha] using (hasDerivAt_id (0 : ℝ)).const_add (x a);
        simpa [ha] using hasDerivAt_const (0 : ℝ) (1 : ℝ)]
    have hb_d : HasDerivAt (fun t : ℝ ↦ if b ∈ e then x b - t else 1) (if b ∈ e then -1 else 0) 0 :=
      by by_cases hb : b ∈ e <;> [simpa [hb] using (hasDerivAt_id (0 : ℝ)).const_sub (x b);
        simpa [hb] using hasDerivAt_const (0 : ℝ) (1 : ℝ)]
    let C : ℝ := ∏ w ∈ (e.erase a).erase b, x w
    have hrest_eq : ∀ t : ℝ, ∏ w ∈ (e.erase a).erase b, γ t w = C := fun t ↦
      prod_congr rfl fun w hw ↦ by
        simp [γ, (mem_erase.mp hw).1, (mem_erase.mp (mem_erase.mp hw).2).1]
    have hfun : (fun t ↦ ∏ w ∈ e, γ t w) =
        fun t ↦ C * ((if a ∈ e then x a + t else 1) * (if b ∈ e then x b - t else 1)) := by
      funext t; by_cases ha : a ∈ e <;> by_cases hb : b ∈ e
      · rw [← mul_prod_erase e _ ha, ← mul_prod_erase (e.erase a) _ (mem_erase.mpr ⟨hab.symm, hb⟩),
          hrest_eq t]; simp [γ, ha, hb, hab.symm]; ring
      · rw [← mul_prod_erase e _ ha, show e.erase a = (e.erase a).erase b from
          (erase_eq_self.mpr fun h ↦ hb (mem_erase.mp h).2).symm, hrest_eq t]
        simp [γ, ha, hb]; ring
      · rw [← mul_prod_erase e _ hb, show e.erase b = (e.erase a).erase b by
          rw [erase_right_comm, erase_eq_self.mpr fun h ↦ ha (mem_erase.mp h).2], hrest_eq t]
        simp [γ, ha, hb, hab.symm]; ring
      · rw [show e = (e.erase a).erase b by rw [erase_eq_self.mpr ha, erase_eq_self.mpr hb],
          hrest_eq t]; simp [ha, hb]
    rw [hfun]; convert (ha_d.mul hb_d).const_mul C using 1
    by_cases ha : a ∈ e <;> by_cases hb : b ∈ e
    · have h1 : ∏ w ∈ e.erase a, x w = x b * C := by
        rw [← mul_prod_erase (e.erase a) x (mem_erase.mpr ⟨hab.symm, hb⟩)]
      have h2 : ∏ w ∈ e.erase b, x w = x a * C := by
        rw [← mul_prod_erase (e.erase b) x (mem_erase.mpr ⟨hab, ha⟩), erase_right_comm]
      simp [ha, hb, h1, h2]; ring
    · rw [show e.erase a = (e.erase a).erase b from
        (erase_eq_self.mpr fun h ↦ hb (mem_erase.mp h).2).symm]; simp [ha, hb, C]
    · rw [show e.erase b = (e.erase a).erase b by
        rw [erase_right_comm, erase_eq_self.mpr fun h ↦ ha (mem_erase.mp h).2]]; simp [ha, hb, C]
    · simp [ha, hb]
  rw [show (fun t ↦ G.lagrangianPoly (γ t)) = fun t ↦ ∑ e ∈ G.edges, ∏ w ∈ e, γ t w from
      funext fun _ ↦ lagrangianPoly_def _ _,
    ← (by rw [lagrangianPartial_def, lagrangianPartial_def, sum_sub_distrib, ← sum_filter,
      ← sum_filter] :
      ∑ e ∈ G.edges, ((if a ∈ e then ∏ w ∈ e.erase a, x w else 0) -
        if b ∈ e then ∏ w ∈ e.erase b, x w else 0) =
        G.lagrangianPartial x a - G.lagrangianPartial x b)]
  exact HasDerivAt.fun_sum hterm

/-- **Simplex KKT upper bound**: at any optimal weight `x`, every partial derivative satisfies
`G.lagrangianPartial x u ≤ r * G.lagrangian`. -/
theorem IsOptimalWeight.lagrangianPartial_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {x : V → ℝ} (hx : G.IsOptimalWeight x) (u : V) :
    G.lagrangianPartial x u ≤ (r : ℝ) * G.lagrangian := by
  have hstep : ∀ a b : V, 0 < x b → G.lagrangianPartial x a ≤ G.lagrangianPartial x b := by
    intro a b hxb; by_cases hab : a = b
    · subst hab; exact le_rfl
    · let γ : ℝ → V → ℝ := fun t w ↦ if w = a then x a + t else if w = b then x b - t else x w
      have hle0 : G.lagrangianPartial x a - G.lagrangianPartial x b ≤ 0 := by
        refine le_of_tendsto (G.hasDerivAt_shift_lagrangianPoly x hab).tendsto_slope_zero_right ?_
        filter_upwards [Ioo_mem_nhdsGT hxb] with t ht
        have hγ : γ t ∈ simplexSet V := ⟨fun w ↦ by
          dsimp only [γ]
          split_ifs <;> [linarith [ht.1, hx.1.1 a]; linarith [ht.2]; exact hx.1.1 w],
          by
            rw [sum_erase_pair_eq hab (fun w hw ↦ by
                simp only [mem_insert, mem_singleton, not_or] at hw; simp [γ, hw.1, hw.2]) hx.1.2]
            simp only [γ, ↓reduceIte, Ne.symm hab]; ring⟩
        have hγ0 : γ 0 = x := by
          funext w; simp only [γ, add_zero, sub_zero]
          split_ifs with h1 h2 <;> [rw [h1]; rw [h2]; rfl]
        have hle : G.lagrangianPoly (γ t) ≤ G.lagrangianPoly (γ 0) :=
          hγ0 ▸ hx.2 ▸ G.lagrangianPoly_le_lagrangian hγ
        change t⁻¹ • (G.lagrangianPoly (γ (0 + t)) - G.lagrangianPoly (γ 0)) ≤ 0
        rw [zero_add, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hle)
      linarith
  obtain ⟨v₀, hxv₀⟩ : ∃ v : V, 0 < x v := by
    by_contra hall; push Not at hall
    have h0 : ∑ v : V, x v = 0 := sum_eq_zero fun v _ ↦ le_antisymm (hall v) (hx.1.1 v)
    linarith [hx.1.2]
  have heq_v₀ : G.lagrangianPartial x v₀ = (r : ℝ) * G.lagrangian := by
    calc G.lagrangianPartial x v₀
        = (∑ v : V, x v) * G.lagrangianPartial x v₀ := by rw [hx.1.2, one_mul]
      _ = ∑ v : V, x v * G.lagrangianPartial x v₀ := sum_mul _ _ _
      _ = ∑ v : V, x v * G.lagrangianPartial x v := sum_congr rfl fun v _ ↦ by
            rcases (hx.1.1 v).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · rw [le_antisymm (hstep v₀ v hpos) (hstep v v₀ hxv₀)]
      _ = (r : ℝ) * G.lagrangian := (G.sum_mul_lagrangianPartial_eq x).trans (by rw [hx.2])
  exact (hstep u v₀ hxv₀).trans_eq heq_v₀

/-- **Simplex KKT equality on the positive support**: at any optimal weight `x`, every vertex `v`
with `0 < x v` satisfies `G.lagrangianPartial x v = r * G.lagrangian`. -/
theorem IsOptimalWeight.lagrangianPartial_eq_of_pos [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {x : V → ℝ} (hx : G.IsOptimalWeight x) {v : V} (hxv : 0 < x v) :
    G.lagrangianPartial x v = (r : ℝ) * G.lagrangian := by
  refine le_antisymm (hx.lagrangianPartial_le v) ?_
  by_contra hlt; push Not at hlt
  have hstrict : ∑ w : V, x w * G.lagrangianPartial x w <
      ∑ w : V, x w * ((r : ℝ) * G.lagrangian) :=
    sum_lt_sum (fun w _ ↦ mul_le_mul_of_nonneg_left (hx.lagrangianPartial_le w) (hx.1.1 w))
      ⟨v, mem_univ v, mul_lt_mul_of_pos_left hlt hxv⟩
  rw [G.sum_mul_lagrangianPartial_eq x, hx.2, ← sum_mul, hx.1.2, one_mul] at hstrict
  exact lt_irrefl _ hstrict

end MonoAndKKT

/-! ### 3. Shift-link pairwise and subset-wide weight symmetrization -/

section ShiftLinkSymmetry

variable {r : ℕ} {V : Type*}

/-- The **shift-link** `L_G(j \ i)` of vertex `j` relative to `i`: subsets `f ⊆ V \ {i, j}`
such that `insert j f ∈ G.edges` and `insert i f ∉ G.edges`. -/
def shiftLink [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (j i : V) :
    Finset (Finset V) :=
  ((Finset.univ \ {i, j}).powerset).filter fun f ↦ insert j f ∈ G.edges ∧ insert i f ∉ G.edges

lemma shiftLink_def [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (j i : V) :
    G.shiftLink j i =
      ((Finset.univ \ {i, j}).powerset).filter fun f ↦
        insert j f ∈ G.edges ∧ insert i f ∉ G.edges := by rfl

@[simp, grind =] lemma mem_shiftLink_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {j i : V} {f : Finset V} :
    f ∈ G.shiftLink j i ↔ i ∉ f ∧ j ∉ f ∧ insert j f ∈ G.edges ∧ insert i f ∉ G.edges := by
  rw [shiftLink_def, mem_filter, mem_powerset]
  refine ⟨fun ⟨hf, hmem, hnmem⟩ ↦ ⟨fun hi ↦ (mem_sdiff.mp (hf hi)).2 (by simp),
    fun hj ↦ (mem_sdiff.mp (hf hj)).2 (by simp), hmem, hnmem⟩,
    fun ⟨hi, hj, hmem, hnmem⟩ ↦ ⟨fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hpair ↦ ?_⟩,
      hmem, hnmem⟩⟩
  rcases mem_insert.mp hpair with rfl | hsingleton
  · exact hi hv
  · rw [mem_singleton] at hsingleton; exact hj (hsingleton ▸ hv)

/-- Averaging the weights `x i` and `x j` while leaving all other coordinates unchanged. -/
noncomputable def pairAvg [DecidableEq V] (x : V → ℝ) (i j : V) : V → ℝ :=
  fun k ↦ if k = i ∨ k = j then (x i + x j) / 2 else x k

lemma pairAvg_def [DecidableEq V] (x : V → ℝ) (i j : V) :
    pairAvg x i j = fun k ↦ if k = i ∨ k = j then (x i + x j) / 2 else x k := by rfl

@[simp, grind =] lemma pairAvg_apply [DecidableEq V] (x : V → ℝ) (i j k : V) :
    pairAvg x i j k = if k = i ∨ k = j then (x i + x j) / 2 else x k := by rw [pairAvg_def]

/-- Averaging two distinct coordinates preserves membership in `simplexSet V`. -/
theorem pairAvg_mem_simplexSet [Fintype V] [DecidableEq V] {x : V → ℝ} {i j : V} (hij : i ≠ j)
    (hx : x ∈ simplexSet V) : pairAvg x i j ∈ simplexSet V := by
  refine ⟨fun k ↦ by
      simp only [pairAvg_apply]; split_ifs <;> [linarith [hx.1 i, hx.1 j]; exact hx.1 k],
    ?_⟩
  rw [sum_erase_pair_eq hij (fun k hk ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [pairAvg_apply, hk.1, hk.2]) hx.2]
  simp only [pairAvg_apply, true_or, or_true, ↓reduceIte]; ring

/-- **Pairwise shift-link averaging identity**: when `i ≠ j` and both `G.shiftLink i j` and
`G.shiftLink j i` are empty,
`G.lagrangianPoly (pairAvg x i j) - G.lagrangianPoly x =`
`∑ e ∈ G.edges with {i, j} ⊆ e, ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e.erase i).erase j, x k`. -/
theorem lagrangianPoly_pairAvg_sub [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (x : V → ℝ) {i j : V} (hij : i ≠ j)
    (h1 : G.shiftLink i j = ∅) (h2 : G.shiftLink j i = ∅) :
    G.lagrangianPoly (pairAvg x i j) - G.lagrangianPoly x =
      ∑ e ∈ G.edges.filter (fun e ↦ {i, j} ⊆ e),
        ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e.erase i).erase j, x k := by
  let y := pairAvg x i j
  let E00 := G.edges.filter fun e ↦ i ∉ e ∧ j ∉ e
  let E10 := G.edges.filter fun e ↦ i ∈ e ∧ j ∉ e
  let E01 := G.edges.filter fun e ↦ i ∉ e ∧ j ∈ e
  let E11 := G.edges.filter fun e ↦ {i, j} ⊆ e
  have hpart : ∀ (z : V → ℝ), G.lagrangianPoly z = (∑ e ∈ E00, ∏ v ∈ e, z v) +
      (∑ e ∈ E10, ∏ v ∈ e, z v) + (∑ e ∈ E01, ∏ v ∈ e, z v) + (∑ e ∈ E11, ∏ v ∈ e, z v) :=
    fun z ↦ by
      let f : Finset V → ℝ := fun e ↦ ∏ v ∈ e, z v
      rw [lagrangianPoly_def, ← sum_filter_add_sum_filter_not G.edges (i ∈ ·) f,
        ← sum_filter_add_sum_filter_not (G.edges.filter (i ∈ ·)) (j ∈ ·) f,
        ← sum_filter_add_sum_filter_not (G.edges.filter (i ∉ ·)) (j ∈ ·) f,
        filter_filter, filter_filter, filter_filter, filter_filter,
        show (G.edges.filter fun e ↦ i ∈ e ∧ j ∈ e) = E11 by
          ext e; simp [E11, insert_subset_iff, singleton_subset_iff]]
      change _ = _ + (∑ e ∈ G.edges.filter (fun e ↦ i ∈ e ∧ j ∉ e), f e) +
        (∑ e ∈ G.edges.filter (fun e ↦ i ∉ e ∧ j ∈ e), f e) + _
      ring
  have h00 : ∑ e ∈ E00, ∏ v ∈ e, y v = ∑ e ∈ E00, ∏ v ∈ e, x v :=
    sum_congr rfl fun e he ↦ prod_congr rfl fun k hk ↦ by
      rcases (mem_filter.mp he).2 with ⟨hni, hnj⟩
      simp [y, pairAvg_apply, (show k ≠ i from fun h ↦ hni (h ▸ hk)),
        (show k ≠ j from fun h ↦ hnj (h ▸ hk))]
  have hbij_link : ∀ (z : V → ℝ),
      ∑ e ∈ E01, ∏ v ∈ e, z v = ∑ e ∈ E10, z j * ∏ k ∈ e.erase i, z k := fun z ↦ by
    refine sum_bij (fun e _ ↦ insert i (e.erase j)) ?_ ?_ ?_ ?_
    · intro e he; rcases mem_filter.mp he with ⟨_, hni, hj⟩
      have hnot_in : insert i (e.erase j) ∈ G.edges := by
        by_contra hnot
        have hm : e.erase j ∈ G.shiftLink j i := mem_shiftLink_iff.mpr
          ⟨fun h ↦ hni (mem_erase.mp h).2, notMem_erase j e, by rwa [insert_erase hj], hnot⟩
        rw [h2] at hm; exact notMem_empty _ hm
      exact mem_filter.mpr ⟨hnot_in, mem_insert_self i _, fun hj' ↦
        (mem_insert.mp hj').elim (fun h ↦ hij h.symm) (notMem_erase j e)⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have hsub := congrArg (·.erase i) hEq
      rw [erase_insert (fun h ↦ (mem_filter.mp he₁).2.1 (mem_erase.mp h).2),
        erase_insert (fun h ↦ (mem_filter.mp he₂).2.1 (mem_erase.mp h).2)] at hsub
      rw [← insert_erase (mem_filter.mp he₁).2.2, ← insert_erase (mem_filter.mp he₂).2.2, hsub]
    · intro e he; rcases mem_filter.mp he with ⟨_, hi, hnj⟩
      have hnot_in : insert j (e.erase i) ∈ G.edges := by
        by_contra hnot
        have hm : e.erase i ∈ G.shiftLink i j := mem_shiftLink_iff.mpr
          ⟨fun h ↦ hnj (mem_erase.mp h).2, notMem_erase i e, by rwa [insert_erase hi], hnot⟩
        rw [h1] at hm; exact notMem_empty _ hm
      refine ⟨insert j (e.erase i), mem_filter.mpr ⟨hnot_in, fun hi' ↦
        (mem_insert.mp hi').elim hij (notMem_erase i e), mem_insert_self j _⟩, ?_⟩
      rw [erase_insert (fun h ↦ hnj (mem_erase.mp h).2), insert_erase hi]
    · intro e he; rcases mem_filter.mp he with ⟨_, hni, hj⟩
      rw [← mul_prod_erase e z hj, erase_insert (fun h ↦ hni (mem_erase.mp h).2)]
  have h10_01 : (∑ e ∈ E10, ∏ v ∈ e, y v) + (∑ e ∈ E01, ∏ v ∈ e, y v) =
      (∑ e ∈ E10, ∏ v ∈ e, x v) + (∑ e ∈ E01, ∏ v ∈ e, x v) := by
    rw [hbij_link y, hbij_link x, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e he ↦ ?_; rcases mem_filter.mp he with ⟨_, hi, hnj⟩
    have hpe : ∏ k ∈ e.erase i, y k = ∏ k ∈ e.erase i, x k := prod_congr rfl fun k hk ↦ by
      simp [y, pairAvg_apply, (mem_erase.mp hk).1,
        (show k ≠ j from fun h ↦ hnj (h ▸ (mem_erase.mp hk).2))]
    rw [← mul_prod_erase e y hi, ← mul_prod_erase e x hi, hpe, ← add_mul, ← add_mul,
      show y i + y j = x i + x j by
        simp only [y, pairAvg_apply]; simp only [true_or, or_true, ↓reduceIte]; ring]
  have h11 : (∑ e ∈ E11, ∏ v ∈ e, y v) - (∑ e ∈ E11, ∏ v ∈ e, x v) =
      ∑ e ∈ E11, ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e.erase i).erase j, x k := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun e he ↦ ?_
    have hsub : {i, j} ⊆ e := (mem_filter.mp he).2
    have hi : i ∈ e := hsub (by simp)
    have hj : j ∈ e.erase i := mem_erase.mpr ⟨hij.symm, hsub (by simp)⟩
    have hrest : ∏ k ∈ (e.erase i).erase j, y k = ∏ k ∈ (e.erase i).erase j, x k :=
      prod_congr rfl fun k hk ↦ by
        simp [y, pairAvg_apply, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]
    rw [← mul_prod_erase e y hi, ← mul_prod_erase (e.erase i) y hj, hrest,
      ← mul_prod_erase e x hi, ← mul_prod_erase (e.erase i) x hj]
    simp only [y, pairAvg_apply]; simp only [true_or, or_true, ↓reduceIte]; ring
  rw [hpart y, hpart x, h00]; linarith

/-- Under nonnegative vertex weights, pairwise averaging across `i ≠ j` with
`G.shiftLink i j = G.shiftLink j i = ∅` cannot decrease `G.lagrangianPoly`. -/
theorem lagrangianPoly_le_pairAvg [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    {x : V → ℝ} (hx : ∀ k, 0 ≤ x k) {i j : V} (hij : i ≠ j)
    (h1 : G.shiftLink i j = ∅) (h2 : G.shiftLink j i = ∅) :
    G.lagrangianPoly x ≤ G.lagrangianPoly (pairAvg x i j) := by
  have hdiff := G.lagrangianPoly_pairAvg_sub x hij h1 h2
  have hnn : 0 ≤ ∑ e ∈ G.edges.filter (fun e ↦ {i, j} ⊆ e),
      ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e.erase i).erase j, x k :=
    sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (prod_nonneg fun k _ ↦ hx k)
  linarith

/-- If `{i, j} ⊆ e₀ ∈ G.edges`, all weights are strictly positive, and pairwise averaging preserves
`G.lagrangianPoly`, then `x i = x j`. -/
theorem eq_of_lagrangianPoly_pairAvg_eq [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    {x : V → ℝ} (hx : ∀ k, 0 < x k) {i j : V} (hij : i ≠ j)
    (h1 : G.shiftLink i j = ∅) (h2 : G.shiftLink j i = ∅)
    {e₀ : Finset V} (he₀ : e₀ ∈ G.edges) (hsub : {i, j} ⊆ e₀)
    (hEq : G.lagrangianPoly (pairAvg x i j) = G.lagrangianPoly x) : x i = x j := by
  have hsum0 : ∑ e ∈ G.edges.filter (fun e ↦ {i, j} ⊆ e),
      ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e.erase i).erase j, x k = 0 := by
    rw [← G.lagrangianPoly_pairAvg_sub x hij h1 h2, hEq, sub_self]
  have hle : ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e₀.erase i).erase j, x k ≤ 0 := hsum0 ▸
    single_le_sum (f := fun e ↦ ((x i - x j) ^ 2 / 4) * ∏ k ∈ (e.erase i).erase j, x k)
      (fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
        (prod_nonneg fun k _ ↦ (hx k).le)) (mem_filter.mpr ⟨he₀, hsub⟩)
  have hdiv := nonpos_of_mul_nonpos_left hle (prod_pos fun k _ ↦ hx k)
  nlinarith [sq_nonneg (x i - x j)]

/-- A vertex subset `S : Finset V` is **pairwise symmetric** in `G` if `G.shiftLink i j = ∅` and
`G.shiftLink j i = ∅` for all distinct `i, j ∈ S`. -/
def IsPairwiseSymmetric [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (S : Finset V) : Prop :=
  ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i ≠ j → G.shiftLink i j = ∅ ∧ G.shiftLink j i = ∅

lemma isPairwiseSymmetric_def [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (S : Finset V) : G.IsPairwiseSymmetric S =
      (∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i ≠ j → G.shiftLink i j = ∅ ∧ G.shiftLink j i = ∅) := by
  rfl

lemma isPairwiseSymmetric_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {S : Finset V} : G.IsPairwiseSymmetric S ↔
      ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i ≠ j → G.shiftLink i j = ∅ ∧ G.shiftLink j i = ∅ := Iff.rfl

/-- **Subset-wide weight symmetrization**: for any `x ∈ simplexSet V` and pairwise symmetric
`S : Finset V`, there exists `z ∈ simplexSet V` with `G.lagrangianPoly x ≤ G.lagrangianPoly z`,
agreeing with `x` outside `S`, and constant on `S`. -/
theorem exists_const_on_of_isPairwiseSymmetric [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) {x : V → ℝ} (hx : x ∈ simplexSet V) {S : Finset V}
    (hS : G.IsPairwiseSymmetric S) :
    ∃ z ∈ simplexSet V, G.lagrangianPoly x ≤ G.lagrangianPoly z ∧
      (∀ w ∉ S, z w = x w) ∧ ∀ i ∈ S, ∀ j ∈ S, z i = z j := by
  let K : Set (V → ℝ) := {z | z ∈ simplexSet V ∧ G.lagrangianPoly x ≤ G.lagrangianPoly z ∧
    ∀ w ∉ S, z w = x w}
  have hK_closed : IsClosed K := by
    rw [show K = simplexSet V ∩ {z : V → ℝ | G.lagrangianPoly x ≤ G.lagrangianPoly z} ∩
        ⋂ w ∈ ({w : V | w ∉ S}), {z : V → ℝ | z w = x w} by
      ext z; simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact ((isCompact_simplexSet V).isClosed.inter
      (isClosed_le continuous_const G.continuous_lagrangianPoly)).inter
      (isClosed_biInter fun w _ ↦ isClosed_eq (continuous_apply w) continuous_const)
  let Φ : (V → ℝ) → ℝ := fun z ↦ ∑ u ∈ S, z u ^ 2
  rcases ((isCompact_simplexSet V).of_isClosed_subset hK_closed fun _ hz ↦ hz.1).exists_isMinOn
    ⟨x, hx, le_rfl, fun _ _ ↦ rfl⟩
    (continuous_finsetSum _ fun u _ ↦ (continuous_apply u).pow 2).continuousOn with ⟨z, hzK, hzMin⟩
  refine ⟨z, hzK.1, hzK.2.1, hzK.2.2, fun i hi j hj ↦ ?_⟩
  by_contra hij_ne; have hij : i ≠ j := fun h ↦ hij_ne (by subst h; rfl)
  obtain ⟨h1, h2⟩ := hS hi hj hij; let z' := pairAvg z i j
  have hz'K : z' ∈ K := ⟨pairAvg_mem_simplexSet hij hzK.1,
    hzK.2.1.trans (G.lagrangianPoly_le_pairAvg hzK.1.1 hij h1 h2), fun w hw ↦ by
      simp only [z', pairAvg_apply, (show w ≠ i from fun h ↦ hw (h ▸ hi)),
        (show w ≠ j from fun h ↦ hw (h ▸ hj)), or_self, ↓reduceIte]; exact hzK.2.2 w hw⟩
  have hΦ_diff : Φ z' - Φ z = -((z i - z j) ^ 2 / 2) := by
    have hj_mem : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩; simp only [Φ]
    rw [← add_sum_erase S _ hi, ← add_sum_erase (S.erase i) _ hj_mem,
      ← add_sum_erase S _ hi, ← add_sum_erase (S.erase i) _ hj_mem,
      sum_congr rfl (g := fun u ↦ z u ^ 2) fun u hu ↦ by
        simp [z', pairAvg_apply, (mem_erase.mp hu).1, (mem_erase.mp (mem_erase.mp hu).2).1],
      show z' i = (z i + z j) / 2 by simp [z', pairAvg_apply],
      show z' j = (z i + z j) / 2 by simp [z', pairAvg_apply]]; ring
  have hsq_pos : 0 < (z i - z j) ^ 2 / 2 := by
    have : z i - z j ≠ 0 := sub_ne_zero.mpr hij_ne; positivity
  exact absurd (hzMin hz'K) (by linarith : Φ z' < Φ z).not_ge

/-- **Family-wide optimal weight symmetrization**: given pairwise disjoint, pairwise symmetric
subsets `S q : Finset V`, there exists an optimal weight `z` for `G` constant on each `S q`. -/
theorem exists_isOptimalWeight_const_on_family [Fintype V] [DecidableEq V] [Nonempty V]
    (G : UniformHypergraph r V) {ι : Type*} [Finite ι] (S : ι → Finset V)
    (hdisj : Pairwise (Function.onFun Disjoint S)) (hS : ∀ q : ι, G.IsPairwiseSymmetric (S q)) :
    ∃ z : V → ℝ, G.IsOptimalWeight z ∧ ∀ q : ι, ∀ i ∈ S q, ∀ j ∈ S q, z i = z j := by
  classical
  let _ := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hstep : ∀ k : ℕ, k ≤ Fintype.card ι → ∃ z : V → ℝ, G.IsOptimalWeight z ∧
      ∀ (q : ι), (e q).val < k → ∀ i ∈ S q, ∀ j ∈ S q, z i = z j := fun k ↦ by
    induction k with
    | zero => intro _; rcases G.exists_isOptimalWeight with ⟨z, hz⟩
              exact ⟨z, hz, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk; rcases ih (Nat.le_of_succ_le hk) with ⟨z, hzOpt, hzConst⟩
        let q₀ : ι := e.symm ⟨k, hk⟩
        rcases G.exists_const_on_of_isPairwiseSymmetric hzOpt.1 (hS q₀) with
          ⟨z', hz'Simp, hz'Poly, hz'Out, hz'On⟩
        refine ⟨z', ⟨hz'Simp, le_antisymm (G.lagrangianPoly_le_lagrangian hz'Simp)
          (hzOpt.2 ▸ hz'Poly)⟩, fun q hq i hi j hj ↦ ?_⟩
        by_cases hqk : (e q).val < k
        · have hne : q ≠ q₀ := fun h ↦ by
            have hek : (e q).val = k := by simp [q₀, h]
            omega
          rw [hz'Out i (Finset.disjoint_left.mp (hdisj hne) hi),
            hz'Out j (Finset.disjoint_left.mp (hdisj hne) hj)]
          exact hzConst q hqk i hi j hj
        · have hek : (e q).val = k := by omega
          have hqq₀ : q = q₀ := e.injective (Fin.ext (by simpa [q₀] using hek))
          subst hqq₀; exact hz'On i hi j hj
  rcases hstep (Fintype.card ι) le_rfl with ⟨z, hzOpt, hzConst⟩
  exact ⟨z, hzOpt, fun q i hi j hj ↦ hzConst q (e q).isLt i hi j hj⟩

end ShiftLinkSymmetry

/-! ### 4. Complete hypergraph Lagrangians -/

section CompleteWitnesses

/-- **Complete hypergraph Lagrangian**: for `1 ≤ r ≤ s`,
`(complete r (Fin s)).lagrangian = (s.choose r : ℝ) / (s : ℝ) ^ r`. -/
theorem lagrangian_complete {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    (complete r (Fin s)).lagrangian = (s.choose r : ℝ) / (s : ℝ) ^ r := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs; have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hsym : (complete r (Fin s)).IsPairwiseSymmetric (univ : Finset (Fin s)) := fun i _ j _ _ ↦ by
    have hlink : ∀ a b : Fin s, (complete r (Fin s)).shiftLink a b = ∅ := fun a b ↦ by
      ext f; simp only [mem_shiftLink_iff, mem_edges_complete, notMem_empty, iff_false, not_and]
      intro ha hb hca hcb
      rw [card_insert_of_notMem hb] at hca; rw [card_insert_of_notMem ha] at hcb; exact hcb hca
    exact ⟨hlink i j, hlink j i⟩
  rcases (complete r (Fin s)).exists_isOptimalWeight_const_on_family
    (fun _ : Unit ↦ (univ : Finset (Fin s))) (fun _ _ h ↦ absurd rfl h) (fun _ ↦ hsym) with
    ⟨z, hzOpt, hzConst⟩
  have hz_val : ∀ i : Fin s, z i = 1 / (s : ℝ) := fun i ↦ by
    have hsum := hzOpt.1.2
    simp_rw [fun j ↦ hzConst () j (mem_univ j) i (mem_univ i), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hs0]; linarith
  rw [← hzOpt.2, lagrangianPoly_def, sum_congr rfl (g := fun _ ↦ 1 / (s : ℝ) ^ r) fun e he ↦ by
      simp [hz_val, prod_const, (complete r (Fin s)).edge_card e he, one_div],
    sum_const, card_edges_complete, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- **Single-hyperedge Lagrangian**: for `1 ≤ r`, `(complete r (Fin r)).lagrangian = 1 / r ^ r`. -/
theorem lagrangian_complete_self {r : ℕ} (hr : 1 ≤ r) :
    (complete r (Fin r)).lagrangian = 1 / (r : ℝ) ^ r := by
  rw [lagrangian_complete hr le_rfl, Nat.choose_self, Nat.cast_one]

/-- The Lagrangian of the complete `3`-uniform hypergraph on `3` vertices is `1 / 27`. -/
theorem lagrangian_complete_three_three : (complete 3 (Fin 3)).lagrangian = 1 / 27 := by
  rw [lagrangian_complete_self (by omega)]; norm_num

/-- The Lagrangian of the complete `3`-uniform hypergraph on `4` vertices is `1 / 16`. -/
theorem lagrangian_complete_three_four : (complete 3 (Fin 4)).lagrangian = 1 / 16 := by
  rw [lagrangian_complete (by omega) (by omega)]; norm_num [show Nat.choose 4 3 = 4 by decide]

end CompleteWitnesses

end TauCeti.UniformHypergraph
