module

public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import PaperLib.Topology.Hyperspace.Polish
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Separation.DisjointCover
import TauCeti.Topology.Constructions.Pi

/-!
# Generic Cantor Subsets and the Kuratowski–Mycielski Independent Compacta Theorem

This module develops Baire-category genericity of Cantor subsets and relational independence in the
Vietoris hyperspace `TopologicalSpace.NonemptyCompacts X`, establishes the Kuratowski–Mycielski
theorem constructing independent Cantor sets inside arbitrary nonempty open subsets of completely
metrizable spaces without isolated points, and applies it to construct $\mathbb{Q}$-linearly
independent and rationally-difference-independent Cantor subsets of $\mathbb{R}$.

1. **Finitary relational independence (`Descriptive.IsIndependentFor`,
   `Descriptive.IsIndependentTuple`, `Descriptive.IsIndependentRel`)**: independence of subsets
   $K \subseteq X$ against indexed families of finitary relations $R_i \subseteq X^{\kappa_i}$ on
   injective tuples, with monotonicity, union/singleton/empty laws, and binary specialization.
2. **Residuality of Cantor sets in `NonemptyCompacts X`**: over any metrizable space $X$, both the
   preperfect locus and the totally disconnected locus (hence the Cantor-set locus) are $G_\delta$
   in `NonemptyCompacts X`, and total disconnectedness is dense; when $X$ is completely metrizable
   without isolated points, every nonempty open subset of $X$ contains a Cantor subset, making the
   Cantor-set locus dense and residual in `NonemptyCompacts X`.
3. **Generic independence and Kuratowski–Mycielski**: for any closed $F \subseteq X^\kappa$ with
   $\kappa$ finite, full tuple avoidance is open in `NonemptyCompacts X`, $F$-independence is
   $G_\delta$ when $X$ is metrizable (and open when $F$ avoids non-injective tuples), and nowhere
   dense closed relations yield dense independence; combining these yields residuality of
   Cantor independent compacta and the Kuratowski–Mycielski theorem.
4. **Applications and sharpness witnesses**: $\mathbb{Q}$-linearly independent and
   rational-difference-independent Cantor subsets of $\mathbb{R}$, positive/negative witnesses on
   $\mathbb{R}$, and counterexamples on $\mathbb{Q}$, $\mathbb{N}$, and $\mathbb{R}$ showing
   necessity of completeness, perfection, and diagonal avoidance.
5. **Bundled Cantor hyperspace (`TopologicalSpace.CantorSubsets X`)**: subspace Vietoris topology,
   Hausdorff uniformity and metric, complete metrizability, Polishness, Baire-category restriction
   from `NonemptyCompacts X`, and uniform non-completeness of `CantorSubsets ℝ`.

## Main declarations

- `Descriptive.IsIndependentFor`, `Descriptive.IsIndependentTuple`, `Descriptive.IsIndependentRel`:
  finitary and binary relational independence predicates with `_def`, `_iff`, monotonicity, and
  structural API.
- `IsOpen.exists_isCantorSet_subset`, `TopologicalSpace.NonemptyCompacts.isGδ_setOf_preperfect`,
  `TopologicalSpace.NonemptyCompacts.isGδ_setOf_isTotallyDisconnected`,
  `TopologicalSpace.NonemptyCompacts.dense_setOf_isTotallyDisconnected`,
  `TopologicalSpace.NonemptyCompacts.isGδ_setOf_isCantorSet`,
  `TopologicalSpace.NonemptyCompacts.dense_setOf_preperfect`,
  `TopologicalSpace.NonemptyCompacts.dense_setOf_isCantorSet`,
  `TopologicalSpace.NonemptyCompacts.mem_residual_setOf_isCantorSet`:
  Cantor-set genericity in `NonemptyCompacts X`.
- `TopologicalSpace.NonemptyCompacts.isOpen_setOf_forall_range_subset_notMem`,
  `TopologicalSpace.NonemptyCompacts.isOpen_setOf_isIndependentTuple_of_injective`,
  `TopologicalSpace.NonemptyCompacts.isGδ_setOf_isIndependentTuple_of_isClosed`,
  `TopologicalSpace.NonemptyCompacts.dense_setOf_isIndependentTuple_of_isNowhereDense`,
  `TopologicalSpace.NonemptyCompacts.mem_residual_setOf_isIndependentTuple_of_isNowhereDense`,
  `TopologicalSpace.NonemptyCompacts.mem_residual_setOf_isIndependentTuple_of_isMeagre`,
  `TopologicalSpace.NonemptyCompacts.mem_residual_setOf_isIndependentFor`:
  generic independence in `NonemptyCompacts X`.
- `TopologicalSpace.NonemptyCompacts.mem_residual_setOf_isCantorSet_and_isIndependentFor`,
  `TopologicalSpace.NonemptyCompacts.dense_setOf_isCantorSet_and_isIndependentFor`,
  `IsOpen.exists_isCantorSet_subset_and_isIndependentFor`,
  `Descriptive.exists_isCantorSet_and_isIndependentFor`,
  `IsOpen.exists_isCantorSet_subset_isIndependentRel`,
  `Descriptive.exists_isCantorSet_isIndependentRel`,
  `Descriptive.exists_isCantorSet_pairwise_not_mem`:
  Kuratowski–Mycielski theorem and binary relation specialization.
- `Descriptive.exists_isCantorSet_subset_linearIndependent_rat_real`,
  `Descriptive.exists_isCantorSet_linearIndependent_rat_real`,
  `Descriptive.exists_isCantorSet_ratDiff_independent_real`,
  `TopologicalSpace.NonemptyCompacts.setOf_preperfect_rat_eq_empty`,
  `TopologicalSpace.NonemptyCompacts.setOf_preperfect_nat_eq_empty`,
  `TopologicalSpace.NonemptyCompacts.not_isOpen_setOf_isIndependentTuple_closed_real`:
  applications on $\mathbb{R}$ and sharpness/non-vacuity witnesses.
- `TopologicalSpace.CantorSubsets`, `TopologicalSpace.CantorSubsets.homeomorphSubtype`,
  `TopologicalSpace.CantorSubsets.instIsCompletelyMetrizableSpace`,
  `TopologicalSpace.CantorSubsets.instPolishSpace`, `TopologicalSpace.CantorSubsets.baireSpace`,
  `TopologicalSpace.CantorSubsets.dense_setOf_of_dense_isGδ`,
  `TopologicalSpace.CantorSubsets.mem_residual_setOf_of_mem_residual`,
  `TopologicalSpace.CantorSubsets.not_completeSpace_cantorSubsets_real`:
  bundled Cantor hyperspace $\mathcal{C}(X)$, Polish/Baire structure, comeagre restriction, and
  Hausdorff non-completeness over $\mathbb{R}$.

## References

* Olga Frolkina, *Most Cantor sets in $\mathbb R^N$ are in general position with respect to all
  projections*, arXiv:2104.10495 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

namespace Descriptive

section RelationalIndependence

variable {X I : Type*} {κ : I → Type*}

/-- A subset `K : Set X` is **independent** (`Descriptive.IsIndependentFor R K`) for an indexed
family of finitary relations `R : ∀ i : I, Set (κ i → X)` if for every `i : I` and every injective
tuple `t : κ i → X` with `Set.range t ⊆ K`, we have `t ∉ R i`. -/
def IsIndependentFor (R : ∀ i : I, Set (κ i → X)) (K : Set X) : Prop :=
  ∀ (i : I) (t : κ i → X), Set.range t ⊆ K → Function.Injective t → t ∉ R i

/-- Definitional unfolding of `Descriptive.IsIndependentFor`. -/
lemma isIndependentFor_def (R : ∀ i : I, Set (κ i → X)) (K : Set X) :
    IsIndependentFor R K =
      (∀ (i : I) (t : κ i → X), Set.range t ⊆ K → Function.Injective t → t ∉ R i) := rfl

/-- Membership characterization for `Descriptive.IsIndependentFor`. -/
@[simp, grind =]
lemma isIndependentFor_iff {R : ∀ i : I, Set (κ i → X)} {K : Set X} :
    IsIndependentFor R K ↔
      ∀ (i : I) (t : κ i → X), Set.range t ⊆ K → Function.Injective t → t ∉ R i := Iff.rfl

/-- Independence is preserved when passing to subsets. -/
lemma IsIndependentFor.mono {R : ∀ i : I, Set (κ i → X)} {K₁ K₂ : Set X}
    (hK : IsIndependentFor R K₂) (hsub : K₁ ⊆ K₂) : IsIndependentFor R K₁ :=
  fun i t ht hinj ↦ hK i t (ht.trans hsub) hinj

/-- Independence is preserved when shrinking the relation family. -/
lemma IsIndependentFor.anti_rel {R₁ R₂ : ∀ i : I, Set (κ i → X)} {K : Set X}
    (hK : IsIndependentFor R₂ K) (hR : ∀ i, R₁ i ⊆ R₂ i) : IsIndependentFor R₁ K :=
  fun i t ht hinj htR ↦ hK i t ht hinj (hR i htR)

/-- The empty set is independent whenever every arity type `κ i` is nonempty. -/
lemma isIndependentFor_empty [∀ i, Nonempty (κ i)] (R : ∀ i : I, Set (κ i → X)) :
    IsIndependentFor R (∅ : Set X) := by
  intro i t ht _
  obtain ⟨j⟩ := ‹∀ i, Nonempty (κ i)› i
  exact (ht (Set.mem_range_self j)).elim

/-- Every singleton `{x}` is independent whenever every arity type `κ i` has at least two
elements. -/
lemma isIndependentFor_singleton [∀ i, Nontrivial (κ i)] (R : ∀ i : I, Set (κ i → X)) (x : X) :
    IsIndependentFor R ({x} : Set X) := by
  intro i t ht hinj
  obtain ⟨j₁, j₂, hj⟩ := ‹∀ i, Nontrivial (κ i)› i
  have h1 : t j₁ = x := Set.mem_singleton_iff.mp (ht (Set.mem_range_self j₁))
  have h2 : t j₂ = x := Set.mem_singleton_iff.mp (ht (Set.mem_range_self j₂))
  exact (hj (hinj (h1.trans h2.symm))).elim

/-- Independence for a union of relation families is equivalent to simultaneous independence for
all constituent families. -/
lemma isIndependentFor_iUnion {ι : Type*} (S : ι → ∀ i : I, Set (κ i → X)) (K : Set X) :
    IsIndependentFor (fun i ↦ ⋃ m, S m i) K ↔ ∀ m, IsIndependentFor (S m) K := by
  simp only [isIndependentFor_iff, Set.mem_iUnion, not_exists]
  exact ⟨fun h m i t ht hinj ↦ h i t ht hinj m, fun h i t ht hinj m ↦ h m i t ht hinj⟩

/-- A subset `K : Set X` is **independent** (`Descriptive.IsIndependentTuple R K`) for a single
`κ₀`-ary relation `R : Set (κ₀ → X)` if no injective tuple `t : κ₀ → X` with `Set.range t ⊆ K`
lies in `R`. -/
def IsIndependentTuple {κ₀ : Type*} (R : Set (κ₀ → X)) (K : Set X) : Prop :=
  ∀ t : κ₀ → X, Set.range t ⊆ K → Function.Injective t → t ∉ R

/-- Definitional unfolding of `Descriptive.IsIndependentTuple`. -/
lemma isIndependentTuple_def {κ₀ : Type*} (R : Set (κ₀ → X)) (K : Set X) :
    IsIndependentTuple R K = (∀ t : κ₀ → X, Set.range t ⊆ K → Function.Injective t → t ∉ R) := rfl

/-- Characterization of `Descriptive.IsIndependentTuple`. -/
@[simp, grind =]
lemma isIndependentTuple_iff {κ₀ : Type*} {R : Set (κ₀ → X)} {K : Set X} :
    IsIndependentTuple R K ↔ ∀ t : κ₀ → X, Set.range t ⊆ K → Function.Injective t → t ∉ R :=
  Iff.rfl

/-- `IsIndependentTuple R K` coincides with `IsIndependentFor (fun _ : Unit ↦ R) K`. -/
@[grind =]
lemma isIndependentTuple_iff_isIndependentFor {κ₀ : Type*} {R : Set (κ₀ → X)} {K : Set X} :
    IsIndependentTuple R K ↔ IsIndependentFor (fun _ : Unit ↦ R) K := by
  simp [isIndependentTuple_iff, isIndependentFor_iff]

/-- Indexed independence is equivalent to pointwise `IsIndependentTuple` at each index. -/
@[grind =]
lemma isIndependentFor_iff_forall_isIndependentTuple {R : ∀ i : I, Set (κ i → X)} {K : Set X} :
    IsIndependentFor R K ↔ ∀ i : I, IsIndependentTuple (R i) K := Iff.rfl

/-- Single-relation independence is preserved when passing to subsets. -/
lemma IsIndependentTuple.mono {κ₀ : Type*} {R : Set (κ₀ → X)} {K₁ K₂ : Set X}
    (hK : IsIndependentTuple R K₂) (hsub : K₁ ⊆ K₂) : IsIndependentTuple R K₁ :=
  fun t ht hinj ↦ hK t (ht.trans hsub) hinj

/-- Single-relation independence is preserved when shrinking the relation. -/
lemma IsIndependentTuple.anti_rel {κ₀ : Type*} {R₁ R₂ : Set (κ₀ → X)} {K : Set X}
    (hK : IsIndependentTuple R₂ K) (hR : R₁ ⊆ R₂) : IsIndependentTuple R₁ K :=
  fun t ht hinj htR ↦ hK t ht hinj (hR htR)

/-- A subset `K : Set X` is **independent** (`Descriptive.IsIndependentRel R K`) for a binary
relation `R : Set (X × X)` if `(x, y) ∉ R` for all distinct `x, y ∈ K`. -/
def IsIndependentRel (R : Set (X × X)) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∉ R

/-- Definitional unfolding of `Descriptive.IsIndependentRel`. -/
lemma isIndependentRel_def (R : Set (X × X)) (K : Set X) :
    IsIndependentRel R K = (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∉ R) := rfl

/-- Characterization of `Descriptive.IsIndependentRel`. -/
@[simp, grind =]
lemma isIndependentRel_iff {R : Set (X × X)} {K : Set X} :
    IsIndependentRel R K ↔ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x, y) ∉ R := Iff.rfl

/-- Binary independence is equivalent to tuple independence on `Fin 2 → X`. -/
lemma isIndependentRel_iff_isIndependentTuple {R : Set (X × X)} {K : Set X} :
    IsIndependentRel R K ↔ IsIndependentTuple {t : Fin 2 → X | (t 0, t 1) ∈ R} K := by
  constructor
  · intro h t ht hinj hmem
    exact h (t 0) (ht (Set.mem_range_self 0)) (t 1) (ht (Set.mem_range_self 1))
      (hinj.ne (by decide)) hmem
  · intro h x hx y hy hxy hmem
    let t : Fin 2 → X := ![x, y]
    have ht_range : Set.range t ⊆ K := by
      rintro z ⟨i, rfl⟩
      fin_cases i <;> assumption
    have ht_inj : Function.Injective t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hxy hij).elim | exact (hxy hij.symm).elim
    exact h t ht_range ht_inj hmem

/-- Binary independence is preserved when passing to subsets. -/
lemma IsIndependentRel.mono {R : Set (X × X)} {K₁ K₂ : Set X}
    (hK : IsIndependentRel R K₂) (hsub : K₁ ⊆ K₂) : IsIndependentRel R K₁ :=
  fun x hx y hy hxy ↦ hK x (hsub hx) y (hsub hy) hxy

/-- Binary independence is preserved when shrinking the relation. -/
lemma IsIndependentRel.anti_rel {R₁ R₂ : Set (X × X)} {K : Set X}
    (hK : IsIndependentRel R₂ K) (hR : R₁ ⊆ R₂) : IsIndependentRel R₁ K :=
  fun x hx y hy hxy hmem ↦ hK x hx y hy hxy (hR hmem)

end RelationalIndependence

end Descriptive

section CantorInOpen

/-- In a completely metrizable space `X` without isolated points, every nonempty open set `V`
contains a Cantor subset `C ⊆ V`. -/
theorem IsOpen.exists_isCantorSet_subset {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] {V : Set X}
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ C : Set X, C ⊆ V ∧ Descriptive.IsCantorSet C := by
  let _ := upgradeIsCompletelyMetrizable X
  obtain ⟨x, hxV⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV x hxV
  let D : Set X := closure (Metric.ball x (r / 2))
  have hD_sub : D ⊆ V :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
  have hD_perf : Perfect D := Metric.isOpen_ball.perfect_closure
  have hD_ne : D.Nonempty := ⟨x, subset_closure (Metric.mem_ball_self (half_pos hr_pos))⟩
  obtain ⟨f, hf_range, hf_cont, hf_inj⟩ := hD_perf.exists_nat_bool_injection hD_ne
  have hf_closed : Topology.IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  let e : Set.range f ≃ₜ (ℕ → Bool) := hf_closed.isEmbedding.toHomeomorph.symm
  exact ⟨Set.range f, hf_range.trans hD_sub, Descriptive.isCantorSet_of_homeomorph_cantorSpace ⟨e⟩⟩

end CantorInOpen

namespace TopologicalSpace.NonemptyCompacts

section CantorGenericity

/-- In `NonemptyCompacts X` over a metrizable space `X`, the collection of preperfect
(dense-in-itself) nonempty compact subsets is $G_\delta$. -/
theorem isGδ_setOf_preperfect {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    IsGδ {K : NonemptyCompacts X | Preperfect (K : Set X)} := by
  let _ := metrizableSpaceMetric X
  let U : ℕ → Set (NonemptyCompacts X) := fun n ↦
    {K : NonemptyCompacts X |
      ∀ x ∈ (K : Set X), ∃ y ∈ (K : Set X), 0 < dist x y ∧ dist x y < ((n : ℝ) + 1)⁻¹}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    rw [Metric.isOpen_iff]
    intro K hK
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hpt : ∀ x ∈ (K : Set X),
        ∃ y ∈ (K : Set X), 0 < dist x y ∧ dist x y < ((n : ℝ) + 1)⁻¹ := hK
    choose y hyK hxy_pos hxy_lt using hpt
    let δ : ↥(K : Set X) → ℝ := fun x ↦
      min (dist x.val (y x.val x.property)) (((n : ℝ) + 1)⁻¹ - dist x.val (y x.val x.property)) / 4
    have hδ_pos : ∀ x : ↥(K : Set X), 0 < δ x := by
      intro x
      have h1 : 0 < dist x.val (y x.val x.property) := hxy_pos x.val x.property
      have h2 : 0 < ((n : ℝ) + 1)⁻¹ - dist x.val (y x.val x.property) :=
          sub_pos.mpr (hxy_lt x.val x.property)
      exact div_pos (lt_min h1 h2) (by norm_num)
    obtain ⟨t, hcov⟩ := K.isCompact.elim_finite_subcover
      (fun x : ↥(K : Set X) ↦ Metric.ball x.val (δ x)) (fun _ ↦ Metric.isOpen_ball)
      fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos ⟨z, hz⟩)⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := K.nonempty
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hcov hx₀)
      exact ⟨x, hx⟩
    let ε : ℝ := t.inf' ht_ne δ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hδ_pos x
    refine ⟨ε, hε_pos, fun L hL z hzL ↦ ?_⟩
    have hLK : Metric.hausdorffDist (L : Set X) (K : Set X) < ε := by
      simpa [NonemptyCompacts.dist_eq] using hL
    have hKL : Metric.hausdorffDist (K : Set X) (L : Set X) < ε := by
      rwa [Metric.hausdorffDist_comm]
    obtain ⟨w, hwK, hzw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hzL hLK (edist_ne_top L K)
    obtain ⟨x, hxt, hwx⟩ := Set.mem_iUnion₂.mp (hcov hwK)
    have hε_le : ε ≤ δ x := Finset.inf'_le δ hxt
    obtain ⟨y', hy'L, hyy'⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt (hyK x.val x.property) hKL (edist_ne_top K L)
    have hδ_le1 : 4 * δ x ≤ dist x.val (y x.val x.property) := by
      dsimp [δ]
      linarith [min_le_left (dist x.val (y x.val x.property)) (((n : ℝ) +
          1)⁻¹ - dist x.val (y x.val x.property))]
    have hδ_le2 : 4 * δ x ≤ ((n : ℝ) + 1)⁻¹ - dist x.val (y x.val x.property) := by
      dsimp [δ]
      linarith [min_le_right (dist x.val (y x.val x.property)) (((n : ℝ) +
          1)⁻¹ - dist x.val (y x.val x.property))]
    have hzw' : dist z w < δ x := hzw.trans_le hε_le
    have hwx' : dist w x.val < δ x := Metric.mem_ball.mp hwx
    have hyy'' : dist (y x.val x.property) y' < δ x := hyy'.trans_le hε_le
    refine ⟨y', hy'L, ?_, ?_⟩
    · have htri : dist x.val (y x.val x.property) ≤
          dist x.val w + dist w z + dist z y' + dist y' (y x.val x.property) := by
        linarith [dist_triangle x.val w z, dist_triangle x.val z y', dist_triangle x.val y'
            (y x.val x.property)]
      rw [dist_comm x.val w, dist_comm w z, dist_comm y' (y x.val x.property)] at htri
      linarith [hδ_pos x]
    · have htri : dist z y' ≤
          dist z w + dist w x.val + dist x.val (y x.val x.property) +
              dist (y x.val x.property) y' := by
        linarith [dist_triangle z w x.val, dist_triangle z x.val (y x.val x.property),
          dist_triangle z (y x.val x.property) y']
      linarith [hδ_pos x]
  have heq : {K : NonemptyCompacts X | Preperfect (K : Set X)} = ⋂ n : ℕ, U n := by
    ext K
    rw [Set.mem_iInter, Set.mem_ofPred_eq, preperfect_iff_nhds]
    constructor
    · intro hK n x hx
      obtain ⟨y, ⟨hy_ball, hyK⟩, hyx⟩ :=
        hK x hx (Metric.ball x ((n : ℝ) + 1)⁻¹)
          (Metric.ball_mem_nhds x (inv_pos.mpr (by positivity)))
      rw [Metric.mem_ball, dist_comm] at hy_ball
      exact ⟨y, hyK, dist_pos.mpr hyx.symm, hy_ball⟩
    · intro hK x hx V hV
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
      have hn' : ((n : ℝ) + 1)⁻¹ < r := by simpa [one_div] using hn
      obtain ⟨y, hyK, hy_pos, hy_lt⟩ := hK n x hx
      exact ⟨y, ⟨hr_sub (by simpa [Metric.mem_ball, dist_comm] using hy_lt.trans hn'), hyK⟩,
        (dist_pos.mp hy_pos).symm⟩
  rw [heq]
  exact IsGδ.iInter_of_isOpen hU_open

/-- In `NonemptyCompacts X` over a metrizable space `X`, the collection of totally disconnected
nonempty compact subsets is $G_\delta$. -/
theorem isGδ_setOf_isTotallyDisconnected {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    IsGδ {K : NonemptyCompacts X | IsTotallyDisconnected (K : Set X)} := by
  let _ := metrizableSpaceMetric X
  let W : ℕ → Set (NonemptyCompacts X) := fun n ↦
    {K : NonemptyCompacts X |
      ∃ (m : ℕ) (U : Fin m → Set X),
        (∀ i, IsOpen (U i)) ∧ Pairwise (Disjoint on U) ∧
        (∀ i, Metric.ediam (U i) < ((n : ℝ≥0∞) + 1)⁻¹) ∧ (K : Set X) ⊆ ⋃ i, U i}
  have hW_open : ∀ n : ℕ, IsOpen (W n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro K ⟨m, U, hUo, hUd, hUdiam, hKsub⟩
    refine ⟨NonemptyCompacts.vietorisUpper (⋃ i, U i), fun L hL ↦ ⟨m, U, hUo, hUd, hUdiam, hL⟩,
      isOpen_vietorisUpper (isOpen_iUnion hUo), hKsub⟩
  have heq : {K : NonemptyCompacts X | IsTotallyDisconnected (K : Set X)} = ⋂ n : ℕ, W n := by
    ext K
    rw [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hK n
      let ε : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
      have hε_pos : 0 < ε := ENNReal.inv_pos.mpr (by finiteness)
      have hε_ne_top : ε ≠ ⊤ := by
        dsimp [ε]
        have hge : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1 := le_add_self
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hge)
      have hr_pos : 0 < ε / 2 := ENNReal.div_pos hε_pos.ne' (by norm_num)
      have hr2_pos : 0 < (ε / 2) / 2 := ENNReal.div_pos hr_pos.ne' (by norm_num)
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
      let _ : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr hK
      let B : K → Opens K := fun x ↦
        ⟨((↑) : K → X) ⁻¹' Metric.eball x.val ((ε / 2) / 2),
          Metric.isOpen_eball.preimage continuous_subtypeVal⟩
      have hBcov : IsOpenCover B := IsOpenCover.of_sets (fun x ↦ (B x).isOpen) <|
        Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, by simpa [B, Metric.mem_eball] using hr2_pos⟩
      obtain ⟨m, V, hV, hVcov, hVdisj⟩ :=
        hBcov.exists_finite_nonempty_disjoint_clopen_cover
      choose center hcenter using fun i : Fin m ↦ (hV i).2
      let C : Fin m → Set X := fun i ↦ ((↑) : K → X) '' (V i : Set K)
      have hC_compact : ∀ i, IsCompact (C i) := fun i ↦
        (V i).isClosed.isCompact.image continuous_subtypeVal
      have hC_disj : Pairwise (Disjoint on C) := by
        intro i j hij
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have hmem : a ∈ V i ⊓ V j := ⟨ha, Subtype.val_injective hab ▸ hb⟩
        rw [(hVdisj hij).eq_bot] at hmem
        exact hmem
      have hsep : ∀ i j : Fin m, i ≠ j →
          ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧ C i ⊆ P ∧ C j ⊆ Q ∧ Disjoint P Q :=
        fun i j hij ↦ normal_separation (hC_compact i).isClosed (hC_compact j).isClosed
          (hC_disj hij)
      classical
      choose P Q hPo hQo hCP hCQ hPQ using hsep
      let U : Fin m → Set X := fun i ↦
        Metric.eball (center i).val ((ε / 2) / 2) ∩
          ⋂ (j : Fin m) (hij : i ≠ j), P i j hij ∩ Q j i hij.symm
      refine ⟨m, U, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun x hxK ↦ ?_⟩
      · exact Metric.isOpen_eball.inter
          (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hij ↦
            (hPo i j hij).inter (hQo j i hij.symm))
      · refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
        have h1 : z ∈ P i j hij :=
          ((Set.mem_iInter₂.mp hzi.2 j hij).1)
        have h2 : z ∈ Q i j hij :=
          ((Set.mem_iInter₂.mp hzj.2 i hij.symm).2)
        exact Set.disjoint_left.mp (hPQ i j hij) h1 h2
      · have hediam_ball :
            Metric.ediam (Metric.eball (center i).val ((ε / 2) / 2)) ≤ ε / 2 := by
          refine Metric.ediam_le fun y hy z hz ↦ ?_
          have hy' : edist y (center i).val ≤ (ε / 2) / 2 := (Metric.mem_eball.mp hy).le
          have hz' : edist (center i).val z ≤ (ε / 2) / 2 := by
            rw [edist_comm]; exact (Metric.mem_eball.mp hz).le
          calc edist y z ≤ edist y (center i).val + edist (center i).val z := edist_triangle _ _ _
            _ ≤ (ε / 2) / 2 + (ε / 2) / 2 := add_le_add hy' hz'
            _ = ε / 2 := ENNReal.add_halves (ε / 2)
        have hlt_half : ε / 2 < ε := ENNReal.half_lt_self hε_pos.ne' hε_ne_top
        exact (Metric.ediam_mono Set.inter_subset_left).trans_lt (hediam_ball.trans_lt hlt_half)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hVcov (Set.mem_univ (⟨x, hxK⟩ : K)))
        refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
        · exact hcenter i hi
        · refine Set.mem_iInter₂.mpr fun j hij ↦ ⟨?_, ?_⟩
          · exact hCP i j hij ⟨⟨x, hxK⟩, hi, rfl⟩
          · exact hCQ j i hij.symm ⟨⟨x, hxK⟩, hi, rfl⟩
    · intro hK S hSK hS
      by_contra hnot
      rw [Set.not_subsingleton_iff] at hnot
      obtain ⟨x, hxS, y, hyS, hxy⟩ := hnot
      have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdist_pos
      have hed_lt : ((n : ℝ≥0∞) + 1)⁻¹ < edist x y := by
        have hn' : (1 / ((n : ℝ) + 1) : ℝ) < dist x y := hn
        have hnn : (ENNReal.ofReal (1 / ((n : ℝ) + 1))) < ENNReal.ofReal (dist x y) :=
          (ENNReal.ofReal_lt_ofReal_iff hdist_pos).mpr hn'
        rw [← edist_dist] at hnn
        refine lt_of_eq_of_lt ?_ hnn
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        simp [ENNReal.ofReal_add, ENNReal.ofReal_natCast]
      obtain ⟨m, U, hUo, hUd, hUdiam, hKcov⟩ := hK n
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hKcov (hSK hxS))
      let A : Set X := U i₀
      let B : Set X := ⋃ (j : Fin m) (_ : j ≠ i₀), U j
      have hAo : IsOpen A := hUo i₀
      have hBo : IsOpen B := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hUo j
      have hSAB : S ⊆ A ∪ B := by
        intro z hzS
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hKcov (hSK hzS))
        by_cases hji : j = i₀
        · exact Or.inl (by dsimp [A]; rw [← hji]; exact hj)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, hj⟩)
      have hAB_disj : Disjoint A B := by
        refine Set.disjoint_left.mpr fun z hzA hzB ↦ ?_
        obtain ⟨j, hji, hj⟩ := Set.mem_iUnion₂.mp hzB
        exact Set.disjoint_left.mp (hUd hji.symm) hzA hj
      rcases hS.subset_or_subset hAo hBo hAB_disj hSAB with hSA | hSB
      · have hed_le : edist x y ≤ Metric.ediam (U i₀) :=
          Metric.edist_le_ediam_of_mem (hSA hxS) (hSA hyS)
        exact (hed_lt.trans_le hed_le).asymm (hUdiam i₀)
      · exact Set.disjoint_left.mp hAB_disj hi₀ (hSB hxS)
  rw [heq]
  exact IsGδ.iInter_of_isOpen hW_open

/-- In `NonemptyCompacts X` over a metrizable space `X`, the collection of totally disconnected
nonempty compact subsets is dense (as it contains all finite nonempty subsets). -/
theorem dense_setOf_isTotallyDisconnected {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    Dense {K : NonemptyCompacts X | IsTotallyDisconnected (K : Set X)} := by
  refine dense_setOfPred_finite.mono fun K hKfin ↦ ?_
  have : Finite (K : Set X) := hKfin
  have : DiscreteTopology (K : Set X) := Finite.instDiscreteTopology
  exact totallyDisconnectedSpace_subtype_iff.mp inferInstance

/-- In `NonemptyCompacts X` over a metrizable space `X`, the collection of Cantor subsets is
$G_\delta$. -/
theorem isGδ_setOf_isCantorSet {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    IsGδ {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X)} := by
  have heq : {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X)} =
      {K : NonemptyCompacts X | Preperfect (K : Set X)} ∩
      {K : NonemptyCompacts X | IsTotallyDisconnected (K : Set X)} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Descriptive.isCantorSet_iff, perfect_def]
    exact ⟨fun ⟨_, _, ⟨_, hp⟩, ht⟩ ↦ ⟨hp, ht⟩,
      fun ⟨hp, ht⟩ ↦ ⟨K.nonempty, K.isCompact, ⟨K.isCompact.isClosed, hp⟩, ht⟩⟩
  rw [heq]
  exact isGδ_setOf_preperfect.inter isGδ_setOf_isTotallyDisconnected

/-- In `NonemptyCompacts X` over a completely metrizable space `X` without isolated points, the
collection of preperfect nonempty compact subsets is dense. -/
theorem dense_setOf_preperfect {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] :
    Dense {K : NonemptyCompacts X | Preperfect (K : Set X)} := by
  rw [isTopologicalBasis_vietorisBasicBasis.dense_iff]
  rintro B ⟨k, hk, U, hUo, rfl⟩ ⟨L, hL⟩
  rw [mem_vietorisBasic_iff] at hL
  have hUne : ∀ i : Fin k, (U i).Nonempty := fun i ↦ (hL.2 i).mono Set.inter_subset_right
  choose C hCsub hCantor using fun i : Fin k ↦ (hUo i).exists_isCantorSet_subset (hUne i)
  let K : NonemptyCompacts X :=
    ⟨⟨⋃ i, C i, isCompact_iUnion fun i ↦ (hCantor i).isCompact⟩,
      (hCantor ⟨0, hk⟩).nonempty.mono (Set.subset_iUnion C _)⟩
  refine ⟨K, mem_vietorisBasic_iff.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · exact Set.iUnion_subset fun i ↦ (hCsub i).trans (Set.subset_iUnion U i)
  · exact (hCantor i).nonempty.mono
      (Set.subset_inter (Set.subset_iUnion C i) (hCsub i))
  · intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact ((hCantor i).preperfect x hxi).mono (Filter.principal_mono.mpr (Set.subset_iUnion C i))

/-- In `NonemptyCompacts X` over a completely metrizable space `X` without isolated points, the
collection of Cantor subsets is dense. -/
theorem dense_setOf_isCantorSet {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] :
    Dense {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X)} := by
  have heq : {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X)} =
      {K : NonemptyCompacts X | Preperfect (K : Set X)} ∩
      {K : NonemptyCompacts X | IsTotallyDisconnected (K : Set X)} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Descriptive.isCantorSet_iff, perfect_def]
    exact ⟨fun ⟨_, _, ⟨_, hp⟩, ht⟩ ↦ ⟨hp, ht⟩,
      fun ⟨hp, ht⟩ ↦ ⟨K.nonempty, K.isCompact, ⟨K.isCompact.isClosed, hp⟩, ht⟩⟩
  rw [heq]
  exact Dense.inter_of_Gδ isGδ_setOf_preperfect isGδ_setOf_isTotallyDisconnected
    dense_setOf_preperfect dense_setOf_isTotallyDisconnected

/-- In `NonemptyCompacts X` over a completely metrizable space `X` without isolated points, the
collection of Cantor subsets is residual (comeagre). -/
theorem mem_residual_setOf_isCantorSet {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] :
    {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X)} ∈
      residual (NonemptyCompacts X) :=
  residual_of_dense_Gδ isGδ_setOf_isCantorSet dense_setOf_isCantorSet

end CantorGenericity

section GenericIndependence

private lemma exists_isOpen_superset_univ_pi_subset_fin {X : Type*} [TopologicalSpace X] :
    ∀ (m : ℕ) {K : Set X}, IsCompact K → ∀ {U : Set (Fin m → X)}, IsOpen U →
      Set.univ.pi (fun _ : Fin m ↦ K) ⊆ U →
      ∃ G : Set X, IsOpen G ∧ K ⊆ G ∧ Set.univ.pi (fun _ : Fin m ↦ G) ⊆ U
  | 0, _, _, U, hUo, hKU => by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun t _ ↦ hKU ?_⟩
    intro i _
    exact i.elim0
  | m + 1, K, hK, U, hUo, hKU => by
    let split : (Fin (m + 1) → X) ≃ₜ X × (Fin m → X) :=
      { toFun := fun t ↦ (t 0, Fin.tail t)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun t ↦ by ext i; refine Fin.cases rfl (fun j ↦ rfl) i
        right_inv := fun ⟨x, t⟩ ↦ Prod.ext rfl (by ext j; rfl)
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun j ↦ continuous_apply j.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    let U' : Set (X × (Fin m → X)) := split.symm ⁻¹' U
    have hU'o : IsOpen U' := hUo.preimage split.symm.continuous
    have hprod : K ×ˢ Set.univ.pi (fun _ : Fin m ↦ K) ⊆ U' := by
      rintro ⟨x, t⟩ ⟨hxK, htK⟩
      change Fin.cons x t ∈ U
      refine hKU fun i _ ↦ ?_
      refine Fin.cases hxK (fun j ↦ htK j (Set.mem_univ j)) i
    obtain ⟨V, W, hVo, hWo, hKV, hKW, hVW⟩ :=
      generalized_tube_lemma hK (isCompact_univ_pi fun _ ↦ hK) hU'o hprod
    obtain ⟨G₀, hG₀o, hKG₀, hG₀W⟩ :=
      exists_isOpen_superset_univ_pi_subset_fin m hK hWo hKW
    refine ⟨V ∩ G₀, hVo.inter hG₀o, Set.subset_inter hKV hKG₀, fun t ht ↦ ?_⟩
    have ht_split : split t ∈ V ×ˢ W := by
      refine ⟨(ht 0 (Set.mem_univ 0)).1, hG₀W fun j _ ↦ ?_⟩
      exact (ht j.succ (Set.mem_univ j.succ)).2
    have hmem := hVW ht_split
    change Fin.cons (t 0) (Fin.tail t) ∈ U at hmem
    simpa [split] using hmem

private lemma exists_isOpen_superset_univ_pi_subset {X κ : Type*} [TopologicalSpace X] [Finite κ]
    {K : Set X} (hK : IsCompact K) {U : Set (κ → X)} (hU : IsOpen U)
    (hKU : Set.univ.pi (fun _ ↦ K) ⊆ U) :
    ∃ G : Set X, IsOpen G ∧ K ⊆ G ∧ Set.univ.pi (fun _ ↦ G) ⊆ U := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let ePi : (κ → X) ≃ₜ (Fin m → X) :=
    { toFun := fun f i ↦ f (e.symm i)
      invFun := fun g k ↦ g (e k)
      left_inv := fun f ↦ funext fun k ↦ by simp
      right_inv := fun g ↦ funext fun i ↦ by simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (e.symm i)
      continuous_invFun := continuous_pi fun k ↦ continuous_apply (e k) }
  have hKU' : Set.univ.pi (fun _ : Fin m ↦ K) ⊆ ePi.symm ⁻¹' U := by
    intro t ht
    refine hKU fun k _ ↦ ?_
    simpa [ePi] using ht (e k) (Set.mem_univ _)
  obtain ⟨G, hGo, hKG, hGU⟩ :=
    exists_isOpen_superset_univ_pi_subset_fin m hK (hU.preimage ePi.symm.continuous) hKU'
  refine ⟨G, hGo, hKG, fun t ht ↦ ?_⟩
  have hmem : ePi t ∈ ePi.symm ⁻¹' U := hGU fun i _ ↦ ht (e.symm i) (Set.mem_univ _)
  simpa [ePi] using hmem

/-- For any finite arity type `κ` and closed relation `F : Set (κ → X)` on a topological space `X`,
the locus of nonempty compact subsets `K` containing no `κ`-tuples from `F` (injective or not) is
open in `NonemptyCompacts X`. -/
theorem isOpen_setOf_forall_range_subset_notMem {X κ : Type*} [TopologicalSpace X] [Finite κ]
    {F : Set (κ → X)} (hF : IsClosed F) :
    IsOpen {K : NonemptyCompacts X | ∀ t : κ → X, Set.range t ⊆ (K : Set X) → t ∉ F} := by
  rw [isOpen_iff_forall_mem_open]
  intro K hK
  have hKU : Set.univ.pi (fun _ : κ ↦ (K : Set X)) ⊆ Fᶜ := by
    intro t ht htF
    exact hK t (Set.range_subset_iff.mpr fun j ↦ ht j (Set.mem_univ j)) htF
  obtain ⟨G, hGo, hKG, hGF⟩ :=
    exists_isOpen_superset_univ_pi_subset K.isCompact hF.isOpen_compl hKU
  refine ⟨NonemptyCompacts.vietorisUpper G, fun L hLG t htL htF ↦ ?_,
    isOpen_vietorisUpper hGo, hKG⟩
  exact hGF (fun j _ ↦ hLG (htL (Set.mem_range_self j))) htF

/-- If `F : Set (κ → X)` is closed (`κ` finite) and contains only injective tuples, then the locus
of `F`-independent nonempty compacta is open in `NonemptyCompacts X`. -/
theorem isOpen_setOf_isIndependentTuple_of_injective {X κ : Type*}
    [TopologicalSpace X] [Finite κ] {F : Set (κ → X)} (hF : IsClosed F)
    (hFinj : ∀ t ∈ F, Function.Injective t) :
    IsOpen {K : NonemptyCompacts X | Descriptive.IsIndependentTuple F (K : Set X)} := by
  have heq : {K : NonemptyCompacts X | Descriptive.IsIndependentTuple F (K : Set X)} =
      {K : NonemptyCompacts X | ∀ t : κ → X, Set.range t ⊆ (K : Set X) → t ∉ F} := by
    ext K
    exact ⟨fun h t ht htF ↦ h t ht (hFinj t htF) htF, fun h t ht _ ↦ h t ht⟩
  rw [heq]
  exact isOpen_setOf_forall_range_subset_notMem hF

/-- Over a metrizable space `X`, for any finite arity type `κ` and closed relation
`F : Set (κ → X)`, the locus of `F`-independent nonempty compacta is $G_\delta$ in
`NonemptyCompacts X`. -/
theorem isGδ_setOf_isIndependentTuple_of_isClosed {X κ : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [Finite κ] {F : Set (κ → X)} (hF : IsClosed F) :
    IsGδ {K : NonemptyCompacts X | Descriptive.IsIndependentTuple F (K : Set X)} := by
  let _ := metrizableSpaceMetric X
  classical
  let Fseq : ℕ → Set (κ → X) := fun n ↦
    F ∩ {t : κ → X | ∀ i j : κ, i ≠ j → ((n : ℝ) + 1)⁻¹ ≤ dist (t i) (t j)}
  have hF_closed : ∀ n : ℕ, IsClosed (Fseq n) := by
    intro n
    have hsep : ∀ i j : κ, IsClosed {t : κ → X | ((n : ℝ) + 1)⁻¹ ≤ dist (t i) (t j)} :=
      fun i j ↦ isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
    have hset : {t : κ → X | ∀ i j : κ, i ≠ j → ((n : ℝ) + 1)⁻¹ ≤ dist (t i) (t j)} =
        ⋂ i : κ, ⋂ j : κ, ⋂ (_ : i ≠ j),
          {t : κ → X | ((n : ℝ) + 1)⁻¹ ≤ dist (t i) (t j)} := by
      ext t; simp
    exact hF.inter (hset ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ hsep i j)
  have hF_inj : ∀ n : ℕ, ∀ t ∈ Fseq n, Function.Injective t := by
    intro n t ⟨_, hsep⟩ i j hij
    by_contra hne
    have hle := hsep i j hne
    rw [hij, dist_self] at hle
    exact not_lt_of_ge hle (inv_pos.mpr (by positivity))
  have hO_open : ∀ n : ℕ,
      IsOpen {K : NonemptyCompacts X | Descriptive.IsIndependentTuple (Fseq n) (K : Set X)} :=
    fun n ↦ isOpen_setOf_isIndependentTuple_of_injective (hF_closed n) (hF_inj n)
  have heq : {K : NonemptyCompacts X | Descriptive.IsIndependentTuple F (K : Set X)} =
      ⋂ n : ℕ, {K : NonemptyCompacts X | Descriptive.IsIndependentTuple (Fseq n) (K : Set X)} := by
    ext K
    rw [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hK n ↦ hK.anti_rel Set.inter_subset_left, fun hK t ht hinj htF ↦ ?_⟩
    cases nonempty_fintype κ
    let f : κ × κ → ℕ := fun p ↦ if p.1 ≠ p.2 then Nat.ceil (dist (t p.1) (t p.2))⁻¹ else 0
    let n : ℕ := Finset.univ.sup f
    refine hK n t ht hinj ⟨htF, fun i j hij ↦ ?_⟩
    have hd_pos : 0 < dist (t i) (t j) := dist_pos.mpr (hinj.ne hij)
    have hle_sup : Nat.ceil (dist (t i) (t j))⁻¹ ≤ n := by
      have hmem : (i, j) ∈ (Finset.univ : Finset (κ × κ)) := Finset.mem_univ _
      have hle := Finset.le_sup (f := f) hmem
      have hval : f (i, j) = Nat.ceil (dist (t i) (t j))⁻¹ := by simp [f, hij]
      rwa [hval] at hle
    have h1 : (dist (t i) (t j))⁻¹ ≤ (n : ℝ) + 1 := by
      calc (dist (t i) (t j))⁻¹ ≤ (Nat.ceil (dist (t i) (t j))⁻¹ : ℝ) := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast hle_sup
        _ ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    exact inv_le_of_inv_le₀ hd_pos h1
  rw [heq]
  exact IsGδ.iInter_of_isOpen hO_open

/-- For any topological space `X`, arity type `κ`, and closed nowhere dense relation
`F : Set (κ → X)`, the locus of `F`-independent nonempty compacta is dense in
`NonemptyCompacts X`. -/
theorem dense_setOf_isIndependentTuple_of_isNowhereDense {X κ : Type*} [TopologicalSpace X]
    {F : Set (κ → X)} (hF_closed : IsClosed F) (hF_nd : IsNowhereDense F) :
    Dense {K : NonemptyCompacts X | Descriptive.IsIndependentTuple F (K : Set X)} := by
  rw [isTopologicalBasis_vietorisBasicBasis.dense_iff]
  rintro B ⟨k, hk, V, hVo, rfl⟩ ⟨L, hL⟩
  rw [mem_vietorisBasic_iff] at hL
  have hVne : ∀ i : Fin k, (V i).Nonempty := fun i ↦ (hL.2 i).mono Set.inter_subset_right
  have hFc : IsOpen Fᶜ ∧ Dense Fᶜ := isClosed_isNowhereDense_iff_compl.mp ⟨hF_closed, hF_nd⟩
  obtain ⟨W, _, hWne, hWV, hWpi⟩ :=
    TauCeti.exists_forall_univ_pi_subset (I := Fin k) (C := Unit) (κ := fun _ ↦ κ)
      hVo hVne (fun _ ↦ hFc.1) (fun _ ↦ hFc.2)
  choose x hxW using hWne
  let A : NonemptyCompacts X :=
    ⟨⟨Set.range x, (Set.finite_range x).isCompact⟩, ⟨x ⟨0, hk⟩, Set.mem_range_self _⟩⟩
  refine ⟨A, mem_vietorisBasic_iff.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, hWV i (hxW i)⟩
  · exact ⟨x i, Set.mem_range_self i, hWV i (hxW i)⟩
  · intro t ht hinj htF
    have htex : ∀ j : κ, ∃ i : Fin k, x i = t j := fun j ↦ ht (Set.mem_range_self j)
    choose s hs using htex
    have hs_inj : Function.Injective s := by
      intro j₁ j₂ hj
      exact hinj ((hs j₁).symm.trans (hj ▸ hs j₂))
    have ht_pi : t ∈ Set.univ.pi fun j ↦ W (s j) := fun j _ ↦ by
      rw [← hs j]; exact hxW (s j)
    exact hWpi () s hs_inj ht_pi htF

/-- Over a metrizable space `X`, if `F : Set (κ → X)` (`κ` finite) is closed and nowhere dense,
then the locus of `F`-independent nonempty compacta is residual in `NonemptyCompacts X`. -/
theorem mem_residual_setOf_isIndependentTuple_of_isNowhereDense {X κ : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [Finite κ] {F : Set (κ → X)}
    (hF_closed : IsClosed F) (hF_nd : IsNowhereDense F) :
    {K : NonemptyCompacts X | Descriptive.IsIndependentTuple F (K : Set X)} ∈
      residual (NonemptyCompacts X) :=
  residual_of_dense_Gδ (isGδ_setOf_isIndependentTuple_of_isClosed hF_closed)
    (dense_setOf_isIndependentTuple_of_isNowhereDense hF_closed hF_nd)

/-- Over a metrizable space `X`, if `R : Set (κ → X)` (`κ` finite) is meagre, then the locus of
`R`-independent nonempty compacta is residual in `NonemptyCompacts X`. -/
theorem mem_residual_setOf_isIndependentTuple_of_isMeagre {X κ : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [Finite κ] {R : Set (κ → X)} (hR : IsMeagre R) :
    {K : NonemptyCompacts X | Descriptive.IsIndependentTuple R (K : Set X)} ∈
      residual (NonemptyCompacts X) := by
  obtain ⟨S, hSo, hSd, hScnt, hSsub⟩ := mem_residual_iff.mp hR
  have hres : (⋂ U ∈ S, {K : NonemptyCompacts X | Descriptive.IsIndependentTuple Uᶜ (K : Set X)}) ∈
      residual (NonemptyCompacts X) := by
    refine (countable_bInter_mem hScnt).mpr fun U hUS ↦ ?_
    have hUc : IsClosed Uᶜ ∧ IsNowhereDense Uᶜ :=
      isClosed_compl_and_isNowhereDense_compl.mpr ⟨hSo U hUS, hSd U hUS⟩
    exact mem_residual_setOf_isIndependentTuple_of_isNowhereDense hUc.1 hUc.2
  refine Filter.mem_of_superset hres fun K hK t ht hinj htR ↦ ?_
  have hnot_sInter : t ∉ ⋂₀ S := fun hmem ↦ hSsub hmem htR
  rw [Set.mem_sInter] at hnot_sInter
  push Not at hnot_sInter
  obtain ⟨U, hUS, htU⟩ := hnot_sInter
  exact (Set.mem_iInter₂.mp hK U hUS) t ht hinj htU

/-- Over a metrizable space `X`, for any countable family `R : ∀ i : I, Set (κ i → X)` of meagre
finitary relations (`κ i` finite), the locus of `R`-independent nonempty compacta is residual in
`NonemptyCompacts X`. -/
theorem mem_residual_setOf_isIndependentFor {X I : Type*} {κ : I → Type*}
    [TopologicalSpace X] [MetrizableSpace X] [Countable I] (hκ : ∀ i, Finite (κ i))
    {R : ∀ i : I, Set (κ i → X)} (hR : ∀ i, IsMeagre (R i)) :
    {K : NonemptyCompacts X | Descriptive.IsIndependentFor R (K : Set X)} ∈
      residual (NonemptyCompacts X) := by
  have heq : {K : NonemptyCompacts X | Descriptive.IsIndependentFor R (K : Set X)} =
      ⋂ i : I, {K : NonemptyCompacts X | Descriptive.IsIndependentTuple (R i) (K : Set X)} := by
    ext K
    simp
  rw [heq]
  exact countable_iInter_mem.mpr fun i ↦
    let _ := hκ i
    mem_residual_setOf_isIndependentTuple_of_isMeagre (hR i)

end GenericIndependence

section KuratowskiMycielskiHyperspace

/-- In `NonemptyCompacts X` over a completely metrizable space `X` without isolated points, for any
countable family of meagre finitary relations `R`, the locus of `R`-independent Cantor subsets is
residual in `NonemptyCompacts X`. -/
theorem mem_residual_setOf_isCantorSet_and_isIndependentFor {X I : Type*} {κ : I → Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Countable I]
    (hκ : ∀ i, Finite (κ i)) {R : ∀ i : I, Set (κ i → X)} (hR : ∀ i, IsMeagre (R i)) :
    {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X) ∧
      Descriptive.IsIndependentFor R (K : Set X)} ∈ residual (NonemptyCompacts X) :=
  Filter.inter_mem mem_residual_setOf_isCantorSet (mem_residual_setOf_isIndependentFor hκ hR)

/-- In `NonemptyCompacts X` over a completely metrizable space `X` without isolated points, for any
countable family of meagre finitary relations `R`, the locus of `R`-independent Cantor subsets is
dense in `NonemptyCompacts X`. -/
theorem dense_setOf_isCantorSet_and_isIndependentFor {X I : Type*} {κ : I → Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Countable I]
    (hκ : ∀ i, Finite (κ i)) {R : ∀ i : I, Set (κ i → X)} (hR : ∀ i, IsMeagre (R i)) :
    Dense {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X) ∧
      Descriptive.IsIndependentFor R (K : Set X)} :=
  dense_of_mem_residual (mem_residual_setOf_isCantorSet_and_isIndependentFor hκ hR)

end KuratowskiMycielskiHyperspace

end TopologicalSpace.NonemptyCompacts

section KuratowskiMycielski

/-- **Kuratowski–Mycielski Theorem (localized to a nonempty open set)**: in a completely
metrizable space `X` without isolated points, for every countable family of meagre finitary
relations `R : ∀ i : I, Set (κ i → X)` (`κ i` finite) and every nonempty open set `U : Set X`,
there exists a Cantor set `C ⊆ U` that is `R`-independent. -/
theorem IsOpen.exists_isCantorSet_subset_and_isIndependentFor {X I : Type*} {κ : I → Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Countable I]
    (hκ : ∀ i, Finite (κ i)) {R : ∀ i : I, Set (κ i → X)} (hR : ∀ i, IsMeagre (R i))
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : Set X, C ⊆ U ∧ Descriptive.IsCantorSet C ∧ Descriptive.IsIndependentFor R C := by
  obtain ⟨x, hxU⟩ := hne
  have hV_open : IsOpen (NonemptyCompacts.vietorisUpper U) :=
    NonemptyCompacts.isOpen_vietorisUpper hU
  have hV_ne : (NonemptyCompacts.vietorisUpper U).Nonempty :=
    ⟨{x}, by simpa using hxU⟩
  obtain ⟨K, hKU, hK_cantor, hK_ind⟩ :=
    (NonemptyCompacts.dense_setOf_isCantorSet_and_isIndependentFor hκ hR).inter_open_nonempty
      (NonemptyCompacts.vietorisUpper U) hV_open hV_ne
  exact ⟨K, hKU, hK_cantor, hK_ind⟩

/-- **Kuratowski–Mycielski Theorem**: every nonempty completely metrizable space `X` without
isolated points admits a Cantor subset `C` (hence homeomorphic to `ℕ → Bool`) that is independent
for any given countable family of meagre finitary relations. -/
theorem Descriptive.exists_isCantorSet_and_isIndependentFor {X I : Type*} {κ : I → Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X]
    [Countable I] (hκ : ∀ i, Finite (κ i)) {R : ∀ i : I, Set (κ i → X)}
    (hR : ∀ i, IsMeagre (R i)) :
    ∃ C : Set X, Descriptive.IsCantorSet C ∧ Descriptive.IsIndependentFor R C := by
  obtain ⟨C, -, hC_cantor, hC_ind⟩ :=
    isOpen_univ.exists_isCantorSet_subset_and_isIndependentFor hκ hR Set.univ_nonempty
  exact ⟨C, hC_cantor, hC_ind⟩

private def finTwoProdHomeomorph (X : Type*) [TopologicalSpace X] : (Fin 2 → X) ≃ₜ X × X where
  toFun := fun t ↦ (t 0, t 1)
  invFun := fun p i ↦ if i = 0 then p.1 else p.2
  left_inv := fun t ↦ by ext i; fin_cases i <;> rfl
  right_inv := fun p ↦ Prod.ext rfl rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;>
    [exact continuous_fst; exact continuous_snd]

private lemma isMeagre_preimage_finTwoProd {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (hR : IsMeagre R) : IsMeagre {t : Fin 2 → X | (t 0, t 1) ∈ R} := by
  let e := finTwoProdHomeomorph X
  have heq : {t : Fin 2 → X | (t 0, t 1) ∈ R} = e.symm '' R := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ht ↦ ⟨(t 0, t 1), ht, by ext i; fin_cases i <;> rfl⟩,
      fun ⟨p, hpR, hpt⟩ ↦ by rw [← hpt]; exact hpR⟩
  rw [heq]
  exact e.symm.isEmbedding.isInducing.isMeagre_image hR

/-- **Mycielski's binary relation theorem (localized)**: in a completely metrizable space `X`
without isolated points, for every countable family of meagre binary relations `R : I → Set (X × X)`
and every nonempty open set `U`, there exists a Cantor set `C ⊆ U` independent for every `R i`. -/
theorem IsOpen.exists_isCantorSet_subset_isIndependentRel {X I : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Countable I] {R : I → Set (X × X)}
    (hR : ∀ i, IsMeagre (R i)) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : Set X, C ⊆ U ∧ Descriptive.IsCantorSet C ∧ ∀ i, Descriptive.IsIndependentRel (R i) C := by
  let R' : I → Set (Fin 2 → X) := fun i ↦ {t : Fin 2 → X | (t 0, t 1) ∈ R i}
  have hR' : ∀ i, IsMeagre (R' i) := fun i ↦ isMeagre_preimage_finTwoProd (hR i)
  obtain ⟨C, hCU, hC_cantor, hC_ind⟩ :=
    hU.exists_isCantorSet_subset_and_isIndependentFor (fun _ ↦ inferInstance) hR' hne
  refine ⟨C, hCU, hC_cantor, fun i ↦ ?_⟩
  exact Descriptive.isIndependentRel_iff_isIndependentTuple.mpr
    (Descriptive.isIndependentFor_iff_forall_isIndependentTuple.mp hC_ind i)

/-- **Mycielski's binary relation theorem**: in a nonempty completely metrizable space `X` without
isolated points, for every countable family of meagre binary relations `R : I → Set (X × X)`,
there exists a Cantor set `C` independent for every `R i`. -/
theorem Descriptive.exists_isCantorSet_isIndependentRel {X I : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] [Countable I]
    {R : I → Set (X × X)} (hR : ∀ i, IsMeagre (R i)) :
    ∃ C : Set X, Descriptive.IsCantorSet C ∧ ∀ i, Descriptive.IsIndependentRel (R i) C := by
  obtain ⟨C, -, hC_cantor, hC_ind⟩ :=
    isOpen_univ.exists_isCantorSet_subset_isIndependentRel hR Set.univ_nonempty
  exact ⟨C, hC_cantor, hC_ind⟩

/-- Every nonempty completely metrizable space `X` without isolated points contains a Cantor set
`C` avoiding any single meagre binary relation `R : Set (X × X)` off the diagonal. -/
theorem Descriptive.exists_isCantorSet_pairwise_not_mem {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] {R : Set (X × X)}
    (hR : IsMeagre R) :
    ∃ C : Set X, Descriptive.IsCantorSet C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x, y) ∉ R := by
  obtain ⟨C, hC_cantor, hC_ind⟩ :=
    Descriptive.exists_isCantorSet_isIndependentRel (R := fun _ : Unit ↦ R) (fun _ ↦ hR)
  exact ⟨C, hC_cantor, hC_ind ()⟩

end KuratowskiMycielski

namespace Descriptive

section ApplicationsAndWitnesses

private lemma isNowhereDense_linearHyperplane {k : ℕ} (q : Fin k → ℚ) (hq : q ≠ 0) :
    IsNowhereDense {t : Fin k → ℝ | ∑ j : Fin k, (q j : ℝ) * t j = 0} := by
  have hcl : IsClosed {t : Fin k → ℝ | ∑ j : Fin k, (q j : ℝ) * t j = 0} :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
      continuous_const
  rw [hcl.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro t ht
  have hne_exists : ∃ j₀ : Fin k, q j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne_exists
  have hj₀_real : (q j₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hj₀
  have hmem_nhds : {t : Fin k → ℝ | ∑ j : Fin k, (q j : ℝ) * t j = 0} ∈ 𝓝 t :=
    mem_of_superset (isOpen_interior.mem_nhds ht) interior_subset
  have hcont : Continuous fun ε : ℝ ↦ Function.update t j₀ (t j₀ + ε) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      simp only [Function.update_self]
      exact continuous_const.add continuous_id
    · simp only [Function.update_of_ne hj]
      exact continuous_const
  have hlim : Tendsto (fun ε : ℝ ↦ Function.update t j₀ (t j₀ + ε)) (𝓝 (0 : ℝ)) (𝓝 t) := by
    convert hcont.continuousAt.tendsto using 2
    simp
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (hlim.eventually hmem_nhds)
  have h0_mem : t ∈ {t : Fin k → ℝ | ∑ j : Fin k, (q j : ℝ) * t j = 0} :=
    interior_subset ht
  have hε_mem : Function.update t j₀ (t j₀ + (δ / 2)) ∈
      {t : Fin k → ℝ | ∑ j : Fin k, (q j : ℝ) * t j = 0} := by
    refine hδ_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hdiff : (∑ j : Fin k, (q j : ℝ) * Function.update t j₀ (t j₀ + δ / 2) j) -
      (∑ j : Fin k, (q j : ℝ) * t j) = 0 := by
    rw [Set.mem_ofPred_eq] at h0_mem hε_mem
    linarith
  rw [← Finset.sum_sub_distrib] at hdiff
  have hsum_single :
      (∑ j : Fin k, ((q j : ℝ) * Function.update t j₀ (t j₀ + δ / 2) j - (q j : ℝ) * t j)) =
        (q j₀ : ℝ) * (δ / 2) := by
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans
      ?_
    · simp [Function.update_of_ne hj]
    · simp only [Function.update_self]; ring
  rw [hsum_single] at hdiff
  rcases mul_eq_zero.mp hdiff with hq0 | hδ0
  · exact hj₀_real hq0
  · linarith [half_pos hδ_pos]

/-- Every nonempty open subset `U ⊆ ℝ` contains a Cantor subset `C ⊆ U` that is linearly
independent over `ℚ`. -/
theorem exists_isCantorSet_subset_linearIndependent_rat_real {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ C : Set ℝ, C ⊆ U ∧ IsCantorSet C ∧ LinearIndependent ℚ ((↑) : C → ℝ) := by
  let I : Type := Σ k : ℕ, {q : Fin k → ℚ // q ≠ 0}
  let κ : I → Type := fun i ↦ Fin i.1
  let R : ∀ i : I, Set (κ i → ℝ) := fun i ↦
    {t : Fin i.1 → ℝ | ∑ j : Fin i.1, (i.2.val j : ℝ) * t j = 0}
  have hR : ∀ i : I, IsMeagre (R i) := fun i ↦
    (isNowhereDense_linearHyperplane i.2.val i.2.property).isMeagre
  obtain ⟨C, hCU, hC_cantor, hC_ind⟩ :=
    hU.exists_isCantorSet_subset_and_isIndependentFor (fun _ ↦ inferInstance) hR hne
  refine ⟨C, hCU, hC_cantor, linearIndependent_iff'.mpr fun s g hsum c hc ↦ ?_⟩
  by_contra hgc
  let e : Fin s.card ≃ s := s.equivFin.symm
  let t : Fin s.card → ℝ := fun j ↦ (e j : ℝ)
  let q : Fin s.card → ℚ := fun j ↦ g (e j)
  have ht_range : Set.range t ⊆ C := by
    rintro _ ⟨j, rfl⟩
    exact (e j).val.property
  have ht_inj : Function.Injective t :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hc_eq : (e (e.symm ⟨c, hc⟩) : s) = ⟨c, hc⟩ := e.apply_symm_apply ⟨c, hc⟩
    have hval := congrFun hq0 (e.symm ⟨c, hc⟩)
    simp only [q, Pi.zero_apply] at hval
    rw [hc_eq] at hval
    exact hgc hval
  have hsum_t : ∑ j : Fin s.card, (q j : ℝ) * t j = 0 := by
    have heq : (∑ j : Fin s.card, (q j : ℝ) * t j) = ∑ x : s, (g x.val : ℝ) * (x.val : ℝ) :=
      Fintype.sum_equiv e (fun j ↦ (q j : ℝ) * t j) (fun x ↦ (g x.val : ℝ) *
          (x.val : ℝ)) fun j ↦ rfl
    rw [heq, Finset.sum_coe_sort s (fun x ↦ (g x : ℝ) * (x : ℝ))]
    simpa [Rat.smul_def, mul_comm] using hsum
  exact hC_ind ⟨s.card, ⟨q, hq_ne⟩⟩ t ht_range ht_inj hsum_t

/-- There exists a Cantor set `C ⊆ ℝ` that is linearly independent over `ℚ`. -/
theorem exists_isCantorSet_linearIndependent_rat_real :
    ∃ C : Set ℝ, IsCantorSet C ∧ LinearIndependent ℚ ((↑) : C → ℝ) := by
  obtain ⟨C, -, hC, hlin⟩ :=
    exists_isCantorSet_subset_linearIndependent_rat_real isOpen_univ Set.univ_nonempty
  exact ⟨C, hC, hlin⟩

/-- There exists a Cantor set `C ⊆ ℝ` whose distinct elements never differ by a rational number. -/
theorem exists_isCantorSet_ratDiff_independent_real :
    ∃ C : Set ℝ, IsCantorSet C ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x - y ∉ Set.range ((↑) : ℚ → ℝ) := by
  let R : ℚ → Set (ℝ × ℝ) := fun q ↦ {p : ℝ × ℝ | p.1 - p.2 = (q : ℝ)}
  have hR_meagre : ∀ q : ℚ, IsMeagre (R q) := by
    intro q
    have hcl : IsClosed (R q) :=
      isClosed_eq (continuous_fst.sub continuous_snd) continuous_const
    refine IsNowhereDense.isMeagre ?_
    rw [hcl.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    have hp_mem : p ∈ R q := interior_subset hp
    have hp'_mem : (p.1 + ε / 2, p.2) ∈ R q := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · simpa using hε
    change p.1 - p.2 = (q : ℝ) at hp_mem
    change (p.1 + ε / 2) - p.2 = (q : ℝ) at hp'_mem
    linarith [half_pos hε]
  obtain ⟨C, hC_cantor, hC_ind⟩ := exists_isCantorSet_isIndependentRel hR_meagre
  refine ⟨C, hC_cantor, fun x hx y hy hxy ⟨q, hq⟩ ↦ ?_⟩
  exact hC_ind q x hx y hy hxy hq.symm

/-- Positive witness on `ℝ`: the classical middle-third `cantorSet` is a Cantor set. -/
theorem isCantorSet_cantorSet_real : IsCantorSet cantorSet :=
  isCantorSet_of_homeomorph_cantorSpace ⟨cantorSetHomeomorphNatToBool⟩

/-- Negative witness on `ℝ`: the compact interval `[0, 1]` is not a Cantor set because it is
connected and nontrivial, hence not totally disconnected. -/
theorem not_isCantorSet_Icc_real : ¬ IsCantorSet (Set.Icc (0 : ℝ) 1) := by
  intro hC
  have hsub : (Set.Icc (0 : ℝ) 1).Subsingleton :=
    hC.isTotallyDisconnected (Set.Icc (0 : ℝ) 1) Set.Subset.rfl isPreconnected_Icc
  exact zero_ne_one (hsub ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)

/-- Negative witness on `ℝ`: the classical middle-third `cantorSet` is not `ℚ`-linearly independent
(since `0 ∈ cantorSet`), in contrast to `exists_isCantorSet_linearIndependent_rat_real`. -/
theorem not_linearIndependent_cantorSet_real :
    ¬ LinearIndependent ℚ ((↑) : cantorSet → ℝ) := fun hlin ↦
  hlin.ne_zero (⟨0, zero_mem_cantorSet⟩ : cantorSet) rfl

/-- Positive and negative `[Nontrivial]` witnesses for `IsIndependentFor` on `ℝ`: `{1, √2}` is
independent for the `ℚ`-linear-dependence relation while `{0}` is not (on `Fin 1 → ℝ` via
`1 * x = 0`). -/
theorem exists_nontrivial_isIndependentFor_and_not :
    ∃ (X : Type) (_ : Nontrivial X) (I : Type) (κ : I → Type) (R : ∀ i : I, Set (κ i → X))
      (K₁ K₂ : Set X), IsIndependentFor R K₁ ∧ ¬ IsIndependentFor R K₂ := by
  refine ⟨ℝ, inferInstance, Unit, fun _ ↦ Fin 1, fun _ ↦ {t : Fin 1 → ℝ | t 0 = 0},
    {1}, {0}, ?_, ?_⟩
  · intro _ t ht _ hmem
    have h1 : t 0 = 1 := Set.mem_singleton_iff.mp (ht (Set.mem_range_self 0))
    exact one_ne_zero (h1.symm.trans hmem)
  · intro h
    refine h () (fun _ ↦ (0 : ℝ)) (fun x ⟨_, hx⟩ ↦ hx ▸ Set.mem_singleton 0)
      (fun a b _ ↦ Subsingleton.elim a b) rfl

end ApplicationsAndWitnesses

end Descriptive

namespace TopologicalSpace.NonemptyCompacts

section SharpnessWitnesses

/-- Sharpness witness showing completeness cannot be omitted in `dense_setOf_preperfect` and
`dense_setOf_isCantorSet`: on `ℚ` (which is metrizable and has no isolated points), no nonempty
compact subset is preperfect. -/
theorem setOf_preperfect_rat_eq_empty :
    {K : NonemptyCompacts ℚ | Preperfect (K : Set ℚ)} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro K hK
  obtain ⟨⟨x, hxK⟩, hx_open⟩ :=
    Descriptive.exists_isOpen_singleton_of_isCompact_countable K.isCompact K.nonempty
      (Set.to_countable _)
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hx_open
  have hxU : x ∈ U := by
    have : (⟨x, hxK⟩ : ↥(K : Set ℚ)) ∈ ((↑) : ↥(K : Set ℚ) → ℚ) ⁻¹' U := hUeq.symm ▸ rfl
    exact this
  obtain ⟨y, ⟨hyU, hyK⟩, hyx⟩ := preperfect_iff_nhds.mp hK x hxK U (hUo.mem_nhds hxU)
  have hmem : (⟨y, hyK⟩ : ↥(K : Set ℚ)) ∈ ((↑) : ↥(K : Set ℚ) → ℚ) ⁻¹' U := hyU
  rw [hUeq] at hmem
  exact hyx (congrArg Subtype.val (Set.mem_singleton_iff.mp hmem))

/-- `ℚ` has no isolated points (`PerfectSpace ℚ`), yet `{K : NonemptyCompacts ℚ | Preperfect K}`
is not dense in `NonemptyCompacts ℚ`. -/
theorem not_dense_setOf_preperfect_rat :
    PerfectSpace ℚ ∧ ¬ Dense {K : NonemptyCompacts ℚ | Preperfect (K : Set ℚ)} := by
  have hP : PerfectSpace ℚ := by
    refine ⟨preperfect_iff_nhds.mpr fun q _ U hU ↦ ?_⟩
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    refine ⟨(q + b) / 2, ⟨hsub ⟨?_, ?_⟩, trivial⟩, ?_⟩ <;> linarith [hab.1, hab.2]
  refine ⟨hP, fun hd ↦ ?_⟩
  have hne := hd.nonempty
  rw [setOf_preperfect_rat_eq_empty] at hne
  exact Set.not_nonempty_empty hne

/-- Sharpness witness showing `PerfectSpace` cannot be omitted in `dense_setOf_preperfect` and
`dense_setOf_isCantorSet`: on discrete `ℕ` (`PolishSpace ℕ`), no nonempty compact subset is
preperfect. -/
theorem setOf_preperfect_nat_eq_empty :
    {K : NonemptyCompacts ℕ | Preperfect (K : Set ℕ)} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro K hK
  obtain ⟨x, hxK⟩ := K.nonempty
  obtain ⟨y, ⟨hy_eq, _⟩, hyx⟩ :=
    preperfect_iff_nhds.mp hK x hxK {x} (isOpen_discrete {x} |>.mem_nhds rfl)
  exact hyx (Set.mem_singleton_iff.mp hy_eq)

/-- `{K : NonemptyCompacts ℕ | Preperfect K}` is not dense in `NonemptyCompacts ℕ`. -/
theorem not_dense_setOf_preperfect_nat :
    ¬ Dense {K : NonemptyCompacts ℕ | Preperfect (K : Set ℕ)} := by
  intro hd
  have hne := hd.nonempty
  rw [setOf_preperfect_nat_eq_empty] at hne
  exact Set.not_nonempty_empty hne

/-- Sharpness witness showing diagonal avoidance is necessary for openness in
`isOpen_setOf_isIndependentTuple_of_injective`: for the closed nowhere dense line
`F = {t : Fin 2 → ℝ | t 1 = 2 * t 0}`, `{K : NonemptyCompacts ℝ | IsIndependentTuple F K}` is
$G_\delta$ (and dense) but not open at `{0}`. -/
theorem not_isOpen_setOf_isIndependentTuple_closed_real :
    ∃ F : Set (Fin 2 → ℝ), IsClosed F ∧ IsNowhereDense F ∧
      ¬ IsOpen {K : NonemptyCompacts ℝ | Descriptive.IsIndependentTuple F (K : Set ℝ)} := by
  let F : Set (Fin 2 → ℝ) := {t : Fin 2 → ℝ | t 1 = 2 * t 0}
  have hF_closed : IsClosed F :=
    isClosed_eq (continuous_apply 1) (continuous_const.mul (continuous_apply 0))
  have hF_nd : IsNowhereDense F := by
    rw [hF_closed.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht)
    have ht0 : t ∈ F := interior_subset ht
    have ht1 : Function.update t 1 (t 1 + ε / 2) ∈ F := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simpa [Function.update_of_ne] using hε
      · dsimp
        rw [Function.update_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
    change t 1 = 2 * t 0 at ht0
    change t 1 + ε / 2 = 2 * t 0 at ht1
    linarith [half_pos hε]
  refine ⟨F, hF_closed, hF_nd, fun hopen ↦ ?_⟩
  have h0_mem : ({(0 : ℝ)} : NonemptyCompacts ℝ) ∈
      {K : NonemptyCompacts ℝ | Descriptive.IsIndependentTuple F (K : Set ℝ)} := by
    intro t ht hinj _
    have h0 : t 0 = 0 := Set.mem_singleton_iff.mp (ht (Set.mem_range_self 0))
    have h1 : t 1 = 0 := Set.mem_singleton_iff.mp (ht (Set.mem_range_self 1))
    have hne : (0 : Fin 2) ≠ 1 := by decide
    exact hne (hinj (h0.trans h1.symm))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen {0} h0_mem
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let Kδ : NonemptyCompacts ℝ :=
    ⟨⟨{δ, 2 * δ}, ((Set.finite_singleton (2 * δ)).insert δ).isCompact⟩, ⟨δ, Or.inl rfl⟩⟩
  have hdist : dist Kδ ({(0 : ℝ)} : NonemptyCompacts ℝ) < ε := by
    rw [NonemptyCompacts.dist_eq]
    have hle : Metric.hausdorffDist (Kδ : Set ℝ) ({(0 : ℝ)} : Set ℝ) ≤ 2 * δ := by
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
      · rintro x (rfl | rfl)
        · exact ⟨0, Set.mem_singleton 0, by
            simpa [Real.dist_eq, abs_of_pos hδ] using le_mul_of_one_le_left hδ.le one_le_two⟩
        · exact ⟨0, Set.mem_singleton 0, by simp [abs_of_pos hδ]⟩
      · rintro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨δ, Or.inl rfl, by
          simpa [Real.dist_eq, abs_of_pos hδ] using le_mul_of_one_le_left hδ.le one_le_two⟩
    exact hle.trans_lt (by dsimp [δ]; linarith)
  have hKδ_mem := hball (Metric.mem_ball.mpr hdist)
  let t : Fin 2 → ℝ := ![δ, 2 * δ]
  have ht_range : Set.range t ⊆ (Kδ : Set ℝ) := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ht_inj : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by dsimp [t]; linarith)
  exact hKδ_mem t ht_range ht_inj rfl

end SharpnessWitnesses

end TopologicalSpace.NonemptyCompacts

namespace TopologicalSpace

/-- The **Cantor hyperspace** `TopologicalSpace.CantorSubsets X` ($\mathcal{C}(X)$) of all nonempty
compact subsets of `X` that are Cantor sets. -/
@[ext]
structure CantorSubsets (X : Type*) [TopologicalSpace X] where
  /-- The underlying nonempty compact subset of `X`. -/
  toNonemptyCompacts : NonemptyCompacts X
  /-- The underlying subset is a Cantor set. -/
  isCantorSet' : Descriptive.IsCantorSet (toNonemptyCompacts : Set X)

namespace CantorSubsets

section Topology
variable {X : Type*} [TopologicalSpace X]

/-- `CantorSubsets X` embeds into `Set X` via its underlying nonempty compact subset. -/
instance instSetLike : SetLike (CantorSubsets X) X where
  coe C := (C.toNonemptyCompacts : Set X)
  coe_injective _ _ h := CantorSubsets.ext (SetLike.coe_injective h)

/-- Subset inclusion induces a partial order on `CantorSubsets X`. -/
instance instPartialOrder : PartialOrder (CantorSubsets X) := .ofSetLike (CantorSubsets X)

@[simp, grind =] lemma coe_toNonemptyCompacts (C : CantorSubsets X) :
    (C.toNonemptyCompacts : Set X) = (C : Set X) := rfl

@[simp, grind =] lemma coe_mk (K : NonemptyCompacts X) (h : Descriptive.IsCantorSet (K : Set X)) :
    ((⟨K, h⟩ : CantorSubsets X) : Set X) = (K : Set X) := rfl

@[simp, grind =] lemma mem_toNonemptyCompacts {C : CantorSubsets X} {x : X} :
    x ∈ C.toNonemptyCompacts ↔ x ∈ C := Iff.rfl

@[simp, grind =] lemma mem_mk {K : NonemptyCompacts X} {h : Descriptive.IsCantorSet (K : Set X)}
    {x : X} : x ∈ (⟨K, h⟩ : CantorSubsets X) ↔ x ∈ K := Iff.rfl

lemma toNonemptyCompacts_injective : Function.Injective (toNonemptyCompacts (X := X)) :=
  fun _ _ ↦ CantorSubsets.ext

lemma coe_injective : Function.Injective ((↑) : CantorSubsets X → Set X) := SetLike.coe_injective

@[simp, grind =] lemma toNonemptyCompacts_inj {C₁ C₂ : CantorSubsets X} :
    C₁.toNonemptyCompacts = C₂.toNonemptyCompacts ↔ C₁ = C₂ := toNonemptyCompacts_injective.eq_iff

lemma coe_inj {C₁ C₂ : CantorSubsets X} : (C₁ : Set X) = C₂ ↔ C₁ = C₂ := SetLike.coe_set_eq

lemma isCantorSet (C : CantorSubsets X) : Descriptive.IsCantorSet (C : Set X) := C.isCantorSet'

lemma isCompact (C : CantorSubsets X) : IsCompact (C : Set X) := C.toNonemptyCompacts.isCompact

lemma nonempty (C : CantorSubsets X) : (C : Set X).Nonempty := C.toNonemptyCompacts.nonempty

lemma perfect (C : CantorSubsets X) : Perfect (C : Set X) := C.isCantorSet.perfect

lemma preperfect (C : CantorSubsets X) : Preperfect (C : Set X) := C.isCantorSet.preperfect

lemma isTotallyDisconnected (C : CantorSubsets X) : IsTotallyDisconnected (C : Set X) :=
  C.isCantorSet.isTotallyDisconnected

/-- Every Cantor subset `s : Set X` lifts to `CantorSubsets X`. -/
instance instCanLift : CanLift (Set X) (CantorSubsets X) (↑) Descriptive.IsCantorSet where
  prf s hs := ⟨⟨⟨⟨s, hs.isCompact⟩, hs.nonempty⟩, hs⟩, rfl⟩

/-- `CantorSubsets X` carries the subspace Vietoris topology induced from `NonemptyCompacts X`. -/
instance instTopologicalSpace : TopologicalSpace (CantorSubsets X) :=
  TopologicalSpace.induced toNonemptyCompacts inferInstance

/-- `toNonemptyCompacts : CantorSubsets X → NonemptyCompacts X` is a topological inducing map. -/
@[fun_prop] lemma isInducing_toNonemptyCompacts :
    Topology.IsInducing (toNonemptyCompacts (X := X)) := ⟨rfl⟩

/-- `toNonemptyCompacts : CantorSubsets X → NonemptyCompacts X` is a topological embedding. -/
@[fun_prop] lemma isEmbedding_toNonemptyCompacts :
    Topology.IsEmbedding (toNonemptyCompacts (X := X)) :=
  ⟨isInducing_toNonemptyCompacts, toNonemptyCompacts_injective⟩

/-- `toNonemptyCompacts : CantorSubsets X → NonemptyCompacts X` is continuous. -/
@[fun_prop] lemma continuous_toNonemptyCompacts : Continuous (toNonemptyCompacts (X := X)) :=
  isInducing_toNonemptyCompacts.continuous

/-- The range of `toNonemptyCompacts` is the Cantor-set locus in `NonemptyCompacts X`. -/
@[simp, grind =] lemma range_toNonemptyCompacts :
    Set.range (toNonemptyCompacts (X := X)) =
      {K : NonemptyCompacts X | Descriptive.IsCantorSet (K : Set X)} := by
  ext K; exact ⟨by rintro ⟨C, rfl⟩; exact C.isCantorSet, fun h ↦ ⟨⟨K, h⟩, rfl⟩⟩

/-- Homeomorphism between `CantorSubsets X` and the Cantor-set subtype of `NonemptyCompacts X`. -/
def homeomorphSubtype :
    CantorSubsets X ≃ₜ {K : NonemptyCompacts X // Descriptive.IsCantorSet (K : Set X)} where
  toFun C := ⟨C.toNonemptyCompacts, C.isCantorSet⟩
  invFun K := ⟨K.val, K.property⟩
  left_inv C := by cases C; rfl
  right_inv K := by cases K; rfl
  continuous_toFun := continuous_toNonemptyCompacts.subtype_mk _
  continuous_invFun := isInducing_toNonemptyCompacts.continuous_iff.mpr continuous_subtypeVal

@[simp, grind =] lemma homeomorphSubtype_apply (C : CantorSubsets X) :
    homeomorphSubtype C = ⟨C.toNonemptyCompacts, C.isCantorSet⟩ := rfl

@[simp, grind =] lemma homeomorphSubtype_symm_apply
    (K : {K : NonemptyCompacts X // Descriptive.IsCantorSet (K : Set X)}) :
    homeomorphSubtype.symm K = ⟨K.val, K.property⟩ := rfl

end Topology

section UniformAndMetric

/-- Over a uniform space `X`, `CantorSubsets X` carries the subspace Hausdorff uniformity. -/
instance instUniformSpace {X : Type*} [UniformSpace X] : UniformSpace (CantorSubsets X) :=
  UniformSpace.comap toNonemptyCompacts inferInstance

/-- Over a metric space `X`, `CantorSubsets X` carries the restricted Hausdorff metric. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] :
    MetricSpace (CantorSubsets X) :=
  MetricSpace.induced toNonemptyCompacts toNonemptyCompacts_injective inferInstance

/-- The distance on `CantorSubsets X` is the Hausdorff distance between underlying sets. -/
lemma dist_eq {X : Type*} [MetricSpace X] {C₁ C₂ : CantorSubsets X} :
    dist C₁ C₂ = Metric.hausdorffDist (C₁ : Set X) (C₂ : Set X) := rfl

/-- `toNonemptyCompacts` is an isometry for the Hausdorff metric. -/
lemma isometry_toNonemptyCompacts {X : Type*} [MetricSpace X] :
    Isometry (toNonemptyCompacts (X := X)) := fun _ _ ↦ rfl

end UniformAndMetric

section PolishAndBaire
variable {X : Type*} [TopologicalSpace X]

/-- Over a metrizable space `X`, `CantorSubsets X` is metrizable. -/
instance instMetrizableSpace [MetrizableSpace X] : MetrizableSpace (CantorSubsets X) :=
  isEmbedding_toNonemptyCompacts.metrizableSpace

/-- Over a completely metrizable space `X`, `CantorSubsets X` is completely metrizable. -/
instance instIsCompletelyMetrizableSpace [IsCompletelyMetrizableSpace X] :
    IsCompletelyMetrizableSpace (CantorSubsets X) :=
  have : IsCompletelyMetrizableSpace
      {K : NonemptyCompacts X // Descriptive.IsCantorSet (K : Set X)} :=
    NonemptyCompacts.isGδ_setOf_isCantorSet.isCompletelyMetrizableSpace
  homeomorphSubtype.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- Over a Polish space `X`, `CantorSubsets X` is a Polish space. -/
instance instPolishSpace [PolishSpace X] : PolishSpace (CantorSubsets X) :=
  have : SecondCountableTopology (CantorSubsets X) :=
    isEmbedding_toNonemptyCompacts.secondCountableTopology
  ⟨⟩

/-- Over a completely metrizable space `X`, `CantorSubsets X` is a Baire space. -/
theorem baireSpace [IsCompletelyMetrizableSpace X] : BaireSpace (CantorSubsets X) := inferInstance

/-- Over a nonempty completely metrizable perfect space `X`, `CantorSubsets X` is nonempty. -/
instance instNonempty [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] :
    Nonempty (CantorSubsets X) := by
  obtain ⟨C, -, hC⟩ := isOpen_univ.exists_isCantorSet_subset (Set.univ_nonempty (α := X))
  exact ⟨⟨⟨⟨C, hC.isCompact⟩, hC.nonempty⟩, hC⟩⟩

/-- Preimages of $G_\delta$ subsets of `NonemptyCompacts X` in `CantorSubsets X` are $G_\delta$. -/
theorem isGδ_preimage_toNonemptyCompacts {S : Set (NonemptyCompacts X)} (hS : IsGδ S) :
    IsGδ (toNonemptyCompacts ⁻¹' S) := hS.preimage continuous_toNonemptyCompacts

/-- A $G_\delta$ property on `NonemptyCompacts X` restricts to $G_\delta$ on `CantorSubsets X`. -/
theorem isGδ_setOf_of_isGδ {P : Set X → Prop}
    (hP : IsGδ {K : NonemptyCompacts X | P (K : Set X)}) :
    IsGδ {C : CantorSubsets X | P (C : Set X)} := isGδ_preimage_toNonemptyCompacts hP

/-- Over a completely metrizable perfect space, preimages of dense $G_\delta$ sets are dense. -/
theorem dense_preimage_toNonemptyCompacts_of_dense_isGδ [IsCompletelyMetrizableSpace X]
    [PerfectSpace X] {S : Set (NonemptyCompacts X)} (hd : Dense S) (hG : IsGδ S) :
    Dense (toNonemptyCompacts ⁻¹' S) := by
  have hd_inter : Dense (S ∩ Set.range (toNonemptyCompacts (X := X))) := by
    rw [range_toNonemptyCompacts]
    exact Dense.inter_of_Gδ hG NonemptyCompacts.isGδ_setOf_isCantorSet
      hd NonemptyCompacts.dense_setOf_isCantorSet
  rw [dense_iff_inter_open]
  rintro U hUo ⟨C₀, hC₀⟩
  obtain ⟨V, hVo, rfl⟩ := isInducing_toNonemptyCompacts.isOpen_iff.mp hUo
  obtain ⟨_, ⟨hKV, hKS, C, rfl⟩⟩ :=
    hd_inter.inter_open_nonempty V hVo ⟨C₀.toNonemptyCompacts, hC₀⟩
  exact ⟨C, hKV, hKS⟩

/-- Over a completely metrizable perfect space, dense $G_\delta$ properties restrict densely. -/
theorem dense_setOf_of_dense_isGδ [IsCompletelyMetrizableSpace X] [PerfectSpace X]
    {P : Set X → Prop} (hd : Dense {K : NonemptyCompacts X | P (K : Set X)})
    (hG : IsGδ {K : NonemptyCompacts X | P (K : Set X)}) :
    Dense {C : CantorSubsets X | P (C : Set X)} :=
  dense_preimage_toNonemptyCompacts_of_dense_isGδ hd hG

/-- Over a completely metrizable perfect space `X`, residual sets restrict to residual sets. -/
theorem mem_residual_preimage_toNonemptyCompacts [IsCompletelyMetrizableSpace X] [PerfectSpace X]
    {S : Set (NonemptyCompacts X)} (hS : S ∈ residual (NonemptyCompacts X)) :
    toNonemptyCompacts ⁻¹' S ∈ residual (CantorSubsets X) := by
  obtain ⟨T, hTS, hTG, hTd⟩ := mem_residual.mp hS
  exact Filter.mem_of_superset
    (residual_of_dense_Gδ (isGδ_preimage_toNonemptyCompacts hTG)
      (dense_preimage_toNonemptyCompacts_of_dense_isGδ hTd hTG))
    (Set.preimage_mono hTS)

/-- Over a completely metrizable perfect space, residual set-properties restrict residually. -/
theorem mem_residual_setOf_of_mem_residual [IsCompletelyMetrizableSpace X] [PerfectSpace X]
    {P : Set X → Prop}
    (hP : {K : NonemptyCompacts X | P (K : Set X)} ∈ residual (NonemptyCompacts X)) :
    {C : CantorSubsets X | P (C : Set X)} ∈ residual (CantorSubsets X) :=
  mem_residual_preimage_toNonemptyCompacts hP

/-- Sharpness witness: `CantorSubsets ℝ` is Polish, yet its Hausdorff metric is not complete. -/
theorem not_completeSpace_cantorSubsets_real : ¬ CompleteSpace (CantorSubsets ℝ) := fun _ ↦ by
  have hcl : IsClosed (Set.range (toNonemptyCompacts (X := ℝ))) :=
    isometry_toNonemptyCompacts.isUniformEmbedding.isUniformInducing.isComplete_range.isClosed
  rw [range_toNonemptyCompacts] at hcl
  have huniv : {K : NonemptyCompacts ℝ | Descriptive.IsCantorSet (K : Set ℝ)} = Set.univ :=
    hcl.closure_eq.symm.trans NonemptyCompacts.dense_setOf_isCantorSet.closure_eq
  have h0 : ({(0 : ℝ)} : NonemptyCompacts ℝ) ∈
      {K : NonemptyCompacts ℝ | Descriptive.IsCantorSet (K : Set ℝ)} := huniv ▸ Set.mem_univ _
  exact Descriptive.not_isCantorSet_singleton (0 : ℝ) h0

end PolishAndBaire

end CantorSubsets

end TopologicalSpace
