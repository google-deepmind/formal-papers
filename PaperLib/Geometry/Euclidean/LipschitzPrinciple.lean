module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Frontier

/-!
# The Planar Lipschitz Principle

This module proves the planar Lipschitz principle (Bachmann 1904; Davenport 1951) for bounded
measurable subsets of the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): if the topological
frontier of a bounded measurable set `R ⊆ ℝ²` is covered by the image of a continuous curve
`γ : ℝ → ℝ²` on a compact interval `[a, b]` of finite Euclidean variation at most `L ≥ 0`, then the
number of integer lattice points in `R` differs from the planar Lebesgue area `volume.real R` by at
most `4 * (L + 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `EuclideanGeometry.unitCell`: the half-open unit square
  `[m - 1/2, m + 1/2) × [n - 1/2, n + 1/2)` centered at `(m, n) ∈ ℤ²`, with its convexity,
  preconnectedness, measurability, unit volume, pairwise disjointness, covering, and
  frontier-dichotomy API.
* `EuclideanGeometry.continuousOn_toReal_eVariationOn_Icc`: continuity of the cumulative total
  variation `t ↦ (eVariationOn γ (Set.Icc a t)).toReal` for a continuous bounded-variation curve
  into a pseudometric space.
* `EuclideanGeometry.exists_finset_unitCell_cover_image`: any continuous curve of variation at most
  `L ≥ 0` in `ℝ²` meets at most `4 * (⌊L⌋₊ + 1)` unit cells.
* `EuclideanGeometry.lipschitzPrinciple_ncard`, `EuclideanGeometry.lipschitzPrinciple_finset`,
  `EuclideanGeometry.lipschitzPrinciple_ncard_of_isClosed`,
  `EuclideanGeometry.lipschitzPrinciple_finset_of_isClosed`,
  `EuclideanGeometry.lipschitzPrinciple_ncard_of_lipschitzOnWith`: the planar Lipschitz principle in
  `Set.ncard`, `Finset (ℤ × ℤ)` cardinality, closed-bounded, and Lipschitz-curve forms.
* `EuclideanGeometry.lipschitzPrinciple_unitSquare_witness`: non-vacuity witness on `[0, 1]²`.

## References

* Sudipa Das, Sushant Kala, Arunabha Mukhopadhyay, Anwesh Ray, *On the distribution of shapes of
  pure quartic number fields*, arXiv:2506.23766 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace EuclideanGeometry

/-! ### Half-open unit cells centered at integer lattice points -/

/-- The half-open unit square `[m - 1/2, m + 1/2) × [n - 1/2, n + 1/2)` in `ℝ²` centered at the
integer lattice point `(m, n) ∈ ℤ²`. -/
def unitCell (m n : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ico ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ∧
       p 1 ∈ Set.Ico ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)}

/-- Definitional unfolding of `EuclideanGeometry.unitCell`. -/
theorem unitCell_def (m n : ℤ) :
    unitCell m n =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Ico ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ∧
        p 1 ∈ Set.Ico ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.unitCell`. -/
@[simp, grind =]
theorem mem_unitCell_iff (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitCell m n ↔
      ((m : ℝ) - 1 / 2 ≤ p 0 ∧ p 0 < (m : ℝ) + 1 / 2) ∧
      ((n : ℝ) - 1 / 2 ≤ p 1 ∧ p 1 < (n : ℝ) + 1 / 2) := by
  rfl

/-- The integer lattice point `(m, n)` lies in its centered unit cell `unitCell m n`. -/
theorem latticePoint_mem_unitCell (m n : ℤ) :
    WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∈ unitCell m n := by
  simp only [mem_unitCell_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> constructor <;> linarith

/-- An integer lattice point `(m', n')` belongs to `unitCell m n` if and only if
`m' = m` and `n' = n`. -/
theorem latticePoint_mem_unitCell_iff (m n m' n' : ℤ) :
    WithLp.toLp 2 ![(m' : ℝ), (n' : ℝ)] ∈ unitCell m n ↔ m' = m ∧ n' = n := by
  constructor
  · intro h
    simp only [mem_unitCell_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    have hm₁ : m - 1 < m' := by exact_mod_cast (show (m : ℝ) - 1 < (m' : ℝ) by linarith)
    have hm₂ : m' < m + 1 := by exact_mod_cast (show (m' : ℝ) < (m : ℝ) + 1 by linarith)
    have hn₁ : n - 1 < n' := by exact_mod_cast (show (n : ℝ) - 1 < (n' : ℝ) by linarith)
    have hn₂ : n' < n + 1 := by exact_mod_cast (show (n' : ℝ) < (n : ℝ) + 1 by linarith)
    omega
  · rintro ⟨rfl, rfl⟩
    exact latticePoint_mem_unitCell m' n'

/-- Every half-open unit cell `unitCell m n` is convex. -/
theorem convex_unitCell (m n : ℤ) : Convex ℝ (unitCell m n) := by
  have heq : unitCell m n =
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ⁻¹'
        Set.Ico ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) ∩
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ⁻¹'
        Set.Ico ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := rfl
  rw [heq]
  exact ((convex_Ico _ _).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
    ((convex_Ico _ _).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

/-- Every half-open unit cell `unitCell m n` is preconnected. -/
theorem isPreconnected_unitCell (m n : ℤ) : IsPreconnected (unitCell m n) :=
  (convex_unitCell m n).isPreconnected

/-- Every half-open unit cell `unitCell m n` is Borel measurable. -/
theorem measurableSet_unitCell (m n : ℤ) : MeasurableSet (unitCell m n) := by
  have heq : unitCell m n =
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ⁻¹'
        Set.Ico ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) ∩
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ⁻¹'
        Set.Ico ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := rfl
  rw [heq]
  exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

/-- Every half-open unit cell `unitCell m n` has planar Lebesgue measure `1`. -/
@[simp, grind =]
theorem volume_unitCell (m n : ℤ) : volume (unitCell m n) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  rw [← hmp.measure_preimage (measurableSet_unitCell m n).nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' unitCell m n =
      Set.univ.pi fun i : Fin 2 ↦
        Set.Ico (![(m : ℝ) - 1 / 2, (n : ℝ) - 1 / 2] i)
                (![(m : ℝ) + 1 / 2, (n : ℝ) + 1 / 2] i) := by
    ext x
    simp only [Set.mem_preimage, mem_unitCell_iff, Set.mem_univ_pi,
      Set.mem_Ico, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  rw [hpre, Real.volume_pi_Ico, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf
  simp

/-- Every half-open unit cell `unitCell m n` has real planar Lebesgue measure `1`. -/
@[simp, grind =]
theorem volume_real_unitCell (m n : ℤ) : volume.real (unitCell m n) = 1 := by
  simp [Measure.real, volume_unitCell]

/-- Distinct integer lattice points have disjoint half-open unit cells. -/
theorem pairwise_disjoint_unitCell :
    Pairwise (Disjoint on fun z : ℤ × ℤ ↦ unitCell z.1 z.2) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  simp only [mem_unitCell_iff] at hp₁ hp₂
  have hm₁ : m₁ < m₂ + 1 := by exact_mod_cast (show (m₁ : ℝ) < (m₂ : ℝ) + 1 by linarith)
  have hm₂ : m₂ < m₁ + 1 := by exact_mod_cast (show (m₂ : ℝ) < (m₁ : ℝ) + 1 by linarith)
  have hn₁ : n₁ < n₂ + 1 := by exact_mod_cast (show (n₁ : ℝ) < (n₂ : ℝ) + 1 by linarith)
  have hn₂ : n₂ < n₁ + 1 := by exact_mod_cast (show (n₂ : ℝ) < (n₁ : ℝ) + 1 by linarith)
  exact hne (Prod.ext (by omega) (by omega))

/-- Every point `p ∈ ℝ²` belongs to the unit cell indexed by `(⌊p 0 + 1/2⌋, ⌊p 1 + 1/2⌋)`. -/
private lemma mem_unitCell_floor (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitCell ⌊p 0 + 1 / 2⌋ ⌊p 1 + 1 / 2⌋ := by
  simp only [mem_unitCell_iff]
  exact ⟨⟨by linarith [Int.floor_le (p 0 + 1 / 2)],
      by linarith [Int.lt_floor_add_one (p 0 + 1 / 2)]⟩,
    ⟨by linarith [Int.floor_le (p 1 + 1 / 2)],
      by linarith [Int.lt_floor_add_one (p 1 + 1 / 2)]⟩⟩

/-- The half-open unit cells tile the entire Euclidean plane `ℝ²`. -/
theorem iUnion_unitCell : (⋃ z : ℤ × ℤ, unitCell z.1 z.2) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨(⌊p 0 + 1 / 2⌋, ⌊p 1 + 1 / 2⌋), mem_unitCell_floor p⟩

/-- If a half-open unit cell `unitCell m n` is disjoint from the topological frontier of `R`,
then it is either completely contained in `R` or completely disjoint from `R`. -/
theorem unitCell_subset_or_disjoint_of_disjoint_frontier
    (R : Set (EuclideanSpace ℝ (Fin 2))) (m n : ℤ)
    (hdisj : Disjoint (unitCell m n) (frontier R)) :
    unitCell m n ⊆ R ∨ Disjoint (unitCell m n) R := by
  rcases (isPreconnected_unitCell m n).subset_interior_or_subset_compl_closure hdisj with
    hsub | hsub
  · exact Or.inl (hsub.trans interior_subset)
  · exact Or.inr (Set.disjoint_left.mpr fun p hp hpR ↦ hsub hp (subset_closure hpR))

/-! ### Continuity of cumulative variation and cell-crossing bounds -/

/-- If a curve `γ` into a pseudometric space is continuous and of bounded variation on `[a, b]`
with `a ≤ b`, then the cumulative real variation `t ↦ (eVariationOn γ (Set.Icc a t)).toReal` is
continuous on `[a, b]`. -/
theorem continuousOn_toReal_eVariationOn_Icc
    {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {a b : ℝ} (_hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_bv : BoundedVariationOn γ (Set.Icc a b)) :
    ContinuousOn (fun t ↦ (eVariationOn γ (Set.Icc a t)).toReal) (Set.Icc a b) := by
  have hfin : ∀ s ⊆ Set.Icc a b, eVariationOn γ s ≠ ⊤ := fun s hs ↦
    ne_top_of_le_ne_top hγ_bv (eVariationOn.mono γ hs)
  intro x hx
  have hsplit : Set.Icc a b = (Set.Icc a b ∩ Set.Iic x) ∪ (Set.Icc a b ∩ Set.Ici x) := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun hy ↦ (le_total y x).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rw [ContinuousWithinAt, hsplit, nhdsWithin_union]
  refine tendsto_sup.mpr ⟨?_, ?_⟩
  · have hleft := hγ_bv.tendsto_eVariationOn_Icc_zero_left
      ((hγ_cont x hx).mono Set.inter_subset_left)
    have hleft' : Tendsto (fun y ↦ eVariationOn γ (Set.Icc y x))
        (𝓝[Set.Icc a b ∩ Set.Iic x] x) (𝓝 0) := by
      refine (hleft.mono_left (nhdsWithin_mono x Set.inter_subset_left)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      congr 1
      exact Set.inter_eq_right.mpr (Set.Icc_subset_Icc hy.1.1 hx.2)
    have hleft_real : Tendsto (fun y ↦ (eVariationOn γ (Set.Icc y x)).toReal)
        (𝓝[Set.Icc a b ∩ Set.Iic x] x) (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hleft'
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h
    have hsub := tendsto_const_nhds (x := (eVariationOn γ (Set.Icc a x)).toReal) |>.sub hleft_real
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ) hy.1.1 hy.2 (Set.mem_univ y)
    simp only [Set.univ_inter] at hadd
    have htoReal : (eVariationOn γ (Set.Icc a y)).toReal +
        (eVariationOn γ (Set.Icc y x)).toReal = (eVariationOn γ (Set.Icc a x)).toReal := by
      rw [← ENNReal.toReal_add (hfin _ (Set.Icc_subset_Icc_right hy.1.2))
        (hfin _ (Set.Icc_subset_Icc hy.1.1 hx.2)), hadd]
    linarith
  · have hright := hγ_bv.tendsto_eVariationOn_Icc_zero_right
      ((hγ_cont x hx).mono Set.inter_subset_left)
    have hright' : Tendsto (fun y ↦ eVariationOn γ (Set.Icc x y))
        (𝓝[Set.Icc a b ∩ Set.Ici x] x) (𝓝 0) := by
      refine (hright.mono_left (nhdsWithin_mono x Set.inter_subset_left)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      congr 1
      exact Set.inter_eq_right.mpr (Set.Icc_subset_Icc hx.1 hy.1.2)
    have hright_real : Tendsto (fun y ↦ (eVariationOn γ (Set.Icc x y)).toReal)
        (𝓝[Set.Icc a b ∩ Set.Ici x] x) (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hright'
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h
    have hadd_lim :=
      tendsto_const_nhds (x := (eVariationOn γ (Set.Icc a x)).toReal) |>.add hright_real
    rw [add_zero] at hadd_lim
    refine hadd_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ) hx.1 hy.2 (Set.mem_univ x)
    simp only [Set.univ_inter] at hadd
    have htoReal : (eVariationOn γ (Set.Icc a x)).toReal +
        (eVariationOn γ (Set.Icc x y)).toReal = (eVariationOn γ (Set.Icc a y)).toReal := by
      rw [← ENNReal.toReal_add (hfin _ (Set.Icc_subset_Icc_right hx.2))
        (hfin _ (Set.Icc_subset_Icc hx.1 hy.1.2)), hadd]
    linarith

/-- Any subset of `ℝ` of diameter at most `1` meets at most `2` half-open unit intervals
`[m - 1/2, m + 1/2)` with `m ∈ ℤ`. -/
private lemma exists_finset_card_le_two_of_abs_sub_le_one
    {A : Set ℝ} (hA : ∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ 1) :
    ∃ F : Finset ℤ, F.card ≤ 2 ∧
      ∀ m : ℤ, (∃ x ∈ A, (m : ℝ) - 1 / 2 ≤ x ∧ x < (m : ℝ) + 1 / 2) → m ∈ F := by
  classical
  let M : Set ℤ := {m | ∃ x ∈ A, (m : ℝ) - 1 / 2 ≤ x ∧ x < (m : ℝ) + 1 / 2}
  have hdiff : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₂ ≤ m₁ + 1 := by
    rintro m₁ ⟨x₁, hx₁A, _, hx₁u⟩ m₂ ⟨x₂, hx₂A, hx₂l, _⟩
    have hxy : x₂ - x₁ ≤ 1 := (le_abs_self _).trans (hA x₂ hx₂A x₁ hx₁A)
    have hlt' : m₂ < m₁ + 2 := by exact_mod_cast (show (m₂ : ℝ) < (m₁ : ℝ) + 2 by linarith)
    omega
  by_cases hM : M.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hM
    let G : Finset ℤ := (Finset.Icc (m₀ - 1) (m₀ + 1)).filter (· ∈ M)
    have hGne : G.Nonempty :=
      ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm₀⟩⟩
    let mmin : ℤ := G.min' hGne
    have hmmin_mem : mmin ∈ M := (Finset.mem_filter.mp (Finset.min'_mem G hGne)).2
    refine ⟨{mmin, mmin + 1}, Finset.card_le_two, fun m hm ↦ ?_⟩
    have hmG : m ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := hdiff m hm m₀ hm₀; omega, hdiff m₀ hm₀ m hm⟩, hm⟩
    have hle₁ : mmin ≤ m := Finset.min'_le G m hmG
    have hle₂ : m ≤ mmin + 1 := hdiff mmin hmmin_mem m hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · exact ⟨∅, by simp, fun m hm ↦ False.elim (hM ⟨m, hm⟩)⟩

/-- Any subset of `ℝ²` of Euclidean diameter at most `1` intersects at most `4` half-open unit
cells `unitCell m n`. -/
private lemma exists_finset_unitCell_card_le_four
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 1) :
    ∃ C : Finset (ℤ × ℤ), C.card ≤ 4 ∧
      ∀ z : ℤ × ℤ, (unitCell z.1 z.2 ∩ S).Nonempty → z ∈ C := by
  have hcoord : ∀ i : Fin 2, ∀ x ∈ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) '' S,
      ∀ y ∈ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) '' S, |x - y| ≤ 1 := by
    rintro i _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    calc |p i - q i| = ‖(p - q) i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖p - q‖ := PiLp.norm_apply_le (p - q) i
      _ = dist p q := (dist_eq_norm p q).symm
      _ ≤ 1 := hS p hp q hq
  obtain ⟨F₀, hF₀_card, hF₀⟩ := exists_finset_card_le_two_of_abs_sub_le_one (hcoord 0)
  obtain ⟨F₁, hF₁_card, hF₁⟩ := exists_finset_card_le_two_of_abs_sub_le_one (hcoord 1)
  refine ⟨F₀ ×ˢ F₁, by rw [Finset.card_product]; exact Nat.mul_le_mul hF₀_card hF₁_card, ?_⟩
  rintro ⟨m, n⟩ ⟨p, hp_cell, hpS⟩
  simp only [mem_unitCell_iff] at hp_cell
  exact Finset.mem_product.mpr
    ⟨hF₀ m ⟨p 0, ⟨p, hpS, rfl⟩, hp_cell.1⟩, hF₁ n ⟨p 1, ⟨p, hpS, rfl⟩, hp_cell.2⟩⟩

/-- Equipartition of a continuous function `V` on `[a, b]` with `V a = 0` and `0 ≤ V b` into
`N ≥ 1` monotone nodes `u 0 = a ≤ u 1 ≤ … ≤ u N = b` with equal `V`-increments `V b / N`. -/
private lemma exists_variation_partition
    {V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hV_cont : ContinuousOn V (Set.Icc a b))
    (hVa : V a = 0) (hVb : 0 ≤ V b) {N : ℕ} (hN : 0 < N) :
    ∃ u : ℕ → ℝ, u 0 = a ∧ u N = b ∧
      (∀ i ≤ N, u i ∈ Set.Icc a b) ∧
      (∀ i < N, u i ≤ u (i + 1)) ∧
      (∀ i ≤ N, V (u i) = (i : ℝ) * (V b / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : 0 ≤ V b / (N : ℝ) := div_nonneg hVb hNpos.le
  have hstep : ∀ k ≤ N, ∃ t : ℕ → ℝ, t 0 = a ∧
      (∀ i ≤ k, t i ∈ Set.Icc a b) ∧
      (∀ i ≤ k, V (t i) = (i : ℝ) * (V b / (N : ℝ))) ∧
      (∀ i < k, t i ≤ t (i + 1)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ ↦ a, rfl, fun i hi ↦ ⟨le_rfl, hab⟩,
        fun i hi ↦ by rw [Nat.eq_zero_of_le_zero hi]; simp [hVa], fun i hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨t, ht0, ht_mem, ht_val, ht_mono⟩ := ih (Nat.le_of_succ_le hk)
      have htk_mem : t k ∈ Set.Icc a b := ht_mem k le_rfl
      have hlo : V (t k) ≤ ((k + 1 : ℕ) : ℝ) * (V b / (N : ℝ)) := by
        rw [ht_val k le_rfl]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdiv
      have hhi : ((k + 1 : ℕ) : ℝ) * (V b / (N : ℝ)) ≤ V b := by
        calc ((k + 1 : ℕ) : ℝ) * (V b / (N : ℝ))
            ≤ (N : ℝ) * (V b / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdiv
          _ = V b := mul_div_cancel₀ _ hNpos.ne'
      obtain ⟨s, hs_mem, hs_val⟩ := intermediate_value_Icc htk_mem.2
        (hV_cont.mono (Set.Icc_subset_Icc_left htk_mem.1)) ⟨hlo, hhi⟩
      refine ⟨fun i ↦ if i ≤ k then t i else s, by simp [ht0], ?_, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with hik
        · exact ht_mem i hik
        · exact ⟨htk_mem.1.trans hs_mem.1, hs_mem.2⟩
      · intro i hi
        dsimp only
        split_ifs with hik
        · exact ht_val i hik
        · rw [show i = k + 1 by omega]; exact hs_val
      · intro i hi
        dsimp only
        split_ifs with h₁ h₂
        · exact ht_mono i (by omega)
        · rw [show i = k by omega]; exact hs_mem.1
        · omega
        · omega
  obtain ⟨t, ht0, ht_mem, ht_val, ht_mono⟩ := hstep N le_rfl
  refine ⟨fun i ↦ if i < N then t i else b, by simp [hN, ht0], by simp, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    split_ifs with hiN
    · exact ht_mem i (le_of_lt hiN)
    · exact ⟨hab, le_rfl⟩
  · intro i hi
    dsimp only
    split_ifs with h₁
    · exact ht_mono i hi
    · exact (ht_mem i (le_of_lt hi)).2
  · intro i hi
    dsimp only
    split_ifs with hiN
    · exact ht_val i (le_of_lt hiN)
    · rw [show i = N by omega, mul_div_cancel₀ _ hNpos.ne']

/-- A monotone partition covers `[u 0, u N]` by the subintervals `[u i, u (i + 1)]`. -/
private lemma Icc_subset_biUnion_Icc {u : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hu : ∀ i < N, u i ≤ u (i + 1)) :
    Set.Icc (u 0) (u N) ⊆ ⋃ i ∈ Finset.range N, Set.Icc (u i) (u (i + 1)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    intro x hx
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Set.mem_biUnion (Finset.mem_range.mpr Nat.zero_lt_one) hx
    · rcases le_total x (u k) with hxk | hkx
      · rcases Set.mem_iUnion₂.mp (ih (Nat.pos_of_ne_zero hk0)
            (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)) ⟨hx.1, hxk⟩) with ⟨i, hi, hxi⟩
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
          hxi
      · exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self k)) ⟨hkx, hx.2⟩

/-- A continuous curve `γ : ℝ → ℝ²` on `[a, b]` (`a ≤ b`) of Euclidean variation at most
`ENNReal.ofReal L` (`0 ≤ L`) meets at most `4 * (⌊L⌋₊ + 1)` half-open unit cells `unitCell m n`. -/
theorem exists_finset_unitCell_cover_image
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_var : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L) (hL : 0 ≤ L) :
    ∃ C : Finset (ℤ × ℤ), C.card ≤ 4 * (Nat.floor L + 1) ∧
      ∀ z : ℤ × ℤ, (unitCell z.1 z.2 ∩ γ '' Set.Icc a b).Nonempty → z ∈ C := by
  classical
  have hγ_bv : BoundedVariationOn γ (Set.Icc a b) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ_var
  set N : ℕ := Nat.floor L + 1
  have hNpos : 0 < N := Nat.succ_pos _
  let V : ℝ → ℝ := fun t ↦ (eVariationOn γ (Set.Icc a t)).toReal
  have hV_cont : ContinuousOn V (Set.Icc a b) :=
    continuousOn_toReal_eVariationOn_Icc hab hγ_cont hγ_bv
  have hVa : V a = 0 := by
    simp only [V, Set.Icc_self, eVariationOn.subsingleton γ Set.subsingleton_singleton,
      ENNReal.toReal_zero]
  have hVb_le : V b ≤ L := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ_var
    rwa [ENNReal.toReal_ofReal hL] at this
  obtain ⟨u, hu0, huN, hu_mem, hu_mono, hu_val⟩ :=
    exists_variation_partition hab hV_cont hVa ENNReal.toReal_nonneg hNpos
  have hsub_cover : ∀ k : ℕ, ∃ Ck : Finset (ℤ × ℤ), Ck.card ≤ 4 ∧
      (k < N → ∀ z : ℤ × ℤ,
        (unitCell z.1 z.2 ∩ γ '' Set.Icc (u k) (u (k + 1))).Nonempty → z ∈ Ck) := by
    intro k
    by_cases hkN : k < N
    · have hsub : Set.Icc (u k) (u (k + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hu_mem k (le_of_lt hkN)).1 (hu_mem (k + 1) hkN).2
      have hbv_k : BoundedVariationOn γ (Set.Icc (u k) (u (k + 1))) := hγ_bv.mono hsub
      have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ)
        (hu_mem k (le_of_lt hkN)).1 (hu_mono k hkN) (Set.mem_univ (u k))
      simp only [Set.univ_inter] at hadd
      have hfin₁ : eVariationOn γ (Set.Icc a (u k)) ≠ ⊤ :=
        ne_top_of_le_ne_top hγ_bv
          (eVariationOn.mono γ (Set.Icc_subset_Icc_right (hu_mem k (le_of_lt hkN)).2))
      have hvar_k : (eVariationOn γ (Set.Icc (u k) (u (k + 1)))).toReal ≤ 1 := by
        have htoReal : V (u k) + (eVariationOn γ (Set.Icc (u k) (u (k + 1)))).toReal =
            V (u (k + 1)) := by
          dsimp only [V]
          rw [← ENNReal.toReal_add hfin₁ hbv_k, hadd]
        have hdiff : (eVariationOn γ (Set.Icc (u k) (u (k + 1)))).toReal = V b / (N : ℝ) := by
          have hk1 := hu_val (k + 1) hkN
          have hk0 := hu_val k (le_of_lt hkN)
          push_cast at hk1
          linarith
        rw [hdiff]
        have hLN : L < (N : ℝ) := by
          simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one L
        exact (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (hVb_le.trans hLN.le)
      obtain ⟨Ck, hCk_card, hCk_mem⟩ := exists_finset_unitCell_card_le_four
        (S := γ '' Set.Icc (u k) (u (k + 1))) (by
          rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
          exact (hbv_k.dist_le hs ht).trans hvar_k)
      exact ⟨Ck, hCk_card, fun _ ↦ hCk_mem⟩
    · exact ⟨∅, by simp, fun h ↦ (hkN h).elim⟩
  choose Ck hCk_card hCk_mem using hsub_cover
  refine ⟨(Finset.range N).biUnion Ck, ?_, ?_⟩
  · calc ((Finset.range N).biUnion Ck).card
        ≤ ∑ k ∈ Finset.range N, (Ck k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range N, 4 := Finset.sum_le_sum fun k _ ↦ hCk_card k
      _ = 4 * N := by simp [mul_comm]
  · rintro z ⟨p, hp_cell, s, hs, rfl⟩
    have hs' : s ∈ Set.Icc (u 0) (u N) := by rwa [hu0, huN]
    rcases Set.mem_iUnion₂.mp (Icc_subset_biUnion_Icc hNpos hu_mono hs') with ⟨k, hk, hsk⟩
    exact Finset.mem_biUnion.mpr
      ⟨k, hk, hCk_mem k (Finset.mem_range.mp hk) z ⟨γ s, hp_cell, s, hsk, rfl⟩⟩

/-! ### Main theorems: the planar Lipschitz principle -/

/-- Injectivity of the canonical lattice embedding `ℤ × ℤ → ℝ²`. -/
private lemma toLp_int_injective :
    Function.Injective (fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  have h0 : (m₁ : ℝ) = (m₂ : ℝ) := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 : (n₁ : ℝ) = (n₂ : ℝ) := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

/-- Any bounded set `R ⊆ ℝ²` is covered by the unit cells indexed by a finite square box `B`. -/
private lemma exists_finset_cover_of_isBounded
    {R : Set (EuclideanSpace ℝ (Fin 2))} (hR_bdd : Bornology.IsBounded R) :
    ∃ B : Finset (ℤ × ℤ), R ⊆ ⋃ z ∈ B, unitCell z.1 z.2 := by
  obtain ⟨r, hr⟩ := hR_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let K : ℤ := ⌈max r 0 + 1⌉
  have hK : max r 0 + 1 ≤ (K : ℝ) := Int.le_ceil _
  refine ⟨Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K, fun p hp ↦ ?_⟩
  have hnorm : ‖p‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hr hp
  have hcoord : ∀ i : Fin 2, ⌊p i + 1 / 2⌋ ∈ Finset.Icc (-K) K := by
    intro i
    have hi : |p i| ≤ r := by
      calc |p i| = ‖p i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p‖ := PiLp.norm_apply_le p i
        _ ≤ r := hnorm
    have hi_lo : -r ≤ p i := (abs_le.mp hi).1
    have hi_hi : p i ≤ r := (abs_le.mp hi).2
    have hfl_le : (⌊p i + 1 / 2⌋ : ℝ) ≤ (K : ℝ) :=
      (Int.floor_le _).trans (by linarith [le_max_left r 0])
    have hfl_ge : (-(K : ℝ)) < (⌊p i + 1 / 2⌋ : ℝ) := by
      have := Int.lt_floor_add_one (p i + 1 / 2)
      linarith [le_max_left r 0, le_max_right r 0]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hfl_ge.le, by exact_mod_cast hfl_le⟩
  exact Set.mem_biUnion (x := (⌊p 0 + 1 / 2⌋, ⌊p 1 + 1 / 2⌋))
    (Finset.mem_product.mpr ⟨hcoord 0, hcoord 1⟩) (mem_unitCell_floor p)

/-- Relating `Finset.filter` cardinality to `Set.ncard` of lattice points in `R`. -/
private lemma card_filter_eq_ncard_inter_lattice
    {R : Set (EuclideanSpace ℝ (Fin 2))} {B : Finset (ℤ × ℤ)}
    [DecidablePred fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R]
    (hB : ∀ p : ℤ × ℤ, WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R → p ∈ B) :
    (B.filter fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R).card =
      (R ∩ {p : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard := by
  let f : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  have himg : f '' ((B.filter fun p ↦ f p ∈ R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      R ∩ {p : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact ⟨hp.2, p.1, p.2, rfl⟩
    · rintro ⟨hxR, m, n, rfl⟩
      exact ⟨(m, n), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hB (m, n) hxR, hxR⟩), rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ toLp_int_injective, Set.ncard_coe_finset]

/-- The planar Lipschitz principle (Bachmann 1904; Davenport 1951), `Set.ncard` form: for any
bounded measurable subset `R ⊆ ℝ²` whose frontier is covered by a continuous curve `γ` on `[a, b]`
(`a ≤ b`) of Euclidean variation at most `L ≥ 0`, the lattice-point count of `R` differs from its
planar Lebesgue area by at most `4 * (L + 1)`. -/
theorem lipschitzPrinciple_ncard
    {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR_meas : MeasurableSet R) (hR_bdd : Bornology.IsBounded R)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_var : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L) (hL : 0 ≤ L)
    (hfr : frontier R ⊆ γ '' Set.Icc a b) :
    |((R ∩ {p : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard : ℝ) -
      volume.real R| ≤ 4 * (L + 1) := by
  classical
  obtain ⟨B, hB_cov⟩ := exists_finset_cover_of_isBounded hR_bdd
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_unitCell_cover_image hab hγ_cont hγ_var hL
  have hB_lat : ∀ p : ℤ × ℤ, WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R → p ∈ B := by
    intro p hpR
    rcases Set.mem_iUnion₂.mp (hB_cov hpR) with ⟨z, hzB, hmem⟩
    have hpeq := (latticePoint_mem_unitCell_iff z.1 z.2 p.1 p.2).mp hmem
    rwa [show p = z from Prod.ext hpeq.1 hpeq.2]
  have hncard : ((R ∩ {p : EuclideanSpace ℝ (Fin 2) |
      ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard : ℝ) =
      ∑ z ∈ B, if WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] ∈ R then (1 : ℝ) else 0 := by
    rw [← card_filter_eq_ncard_inter_lattice hB_lat, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp
  have hR_eq : R = ⋃ z ∈ B, R ∩ unitCell z.1 z.2 := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    rcases Set.mem_iUnion₂.mp (hB_cov hp) with ⟨z, hzB, hpz⟩
    exact ⟨z, hzB, hp, hpz⟩
  have hvol : volume.real R = ∑ z ∈ B, volume.real (R ∩ unitCell z.1 z.2) := by
    conv_lhs => rw [hR_eq]
    refine measureReal_biUnion_finset ?_ ?_ ?_
    · intro z₁ _ z₂ _ hne
      exact (pairwise_disjoint_unitCell hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro z _
      exact hR_meas.inter (measurableSet_unitCell z.1 z.2)
    · intro z _
      exact ne_top_of_le_ne_top (by simp [volume_unitCell]) (measure_mono Set.inter_subset_right)
  have hcell_err : ∀ z ∈ B,
      |(if WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] ∈ R then (1 : ℝ) else 0) -
        volume.real (R ∩ unitCell z.1 z.2)| ≤ if z ∈ C then (1 : ℝ) else 0 := by
    intro z _
    by_cases hzC : z ∈ C
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hzC).elim)]
      have hv0 : 0 ≤ volume.real (R ∩ unitCell z.1 z.2) := ENNReal.toReal_nonneg
      have hv1 : volume.real (R ∩ unitCell z.1 z.2) ≤ 1 := by
        calc volume.real (R ∩ unitCell z.1 z.2)
            ≤ volume.real (unitCell z.1 z.2) :=
              measureReal_mono Set.inter_subset_right (by simp [volume_unitCell])
          _ = 1 := volume_real_unitCell z.1 z.2
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hzC h).elim)]
      have hdisj_fr : Disjoint (unitCell z.1 z.2) (frontier R) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne
        exact hzC (hC_cov z ((Set.ne_empty_iff_nonempty.mp hne).mono
          (Set.inter_subset_inter_right _ hfr)))
      rcases unitCell_subset_or_disjoint_of_disjoint_frontier R z.1 z.2 hdisj_fr with
        hsub | hdisj
      · have hlat : WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] ∈ R :=
          hsub (latticePoint_mem_unitCell z.1 z.2)
        have hinter : R ∩ unitCell z.1 z.2 = unitCell z.1 z.2 := Set.inter_eq_right.mpr hsub
        simp [hlat, hinter, volume_real_unitCell]
      · have hlat : WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] ∉ R :=
          fun h ↦ Set.disjoint_left.mp hdisj (latticePoint_mem_unitCell z.1 z.2) h
        have hinter : R ∩ unitCell z.1 z.2 = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj.symm
        simp [hlat, hinter]
  calc |((R ∩ {p : EuclideanSpace ℝ (Fin 2) |
            ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard : ℝ) -
          volume.real R|
      = |∑ z ∈ B, ((if WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] ∈ R then (1 : ℝ) else 0) -
          volume.real (R ∩ unitCell z.1 z.2))| := by
        rw [hncard, hvol, Finset.sum_sub_distrib]
    _ ≤ ∑ z ∈ B, |(if WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)] ∈ R then (1 : ℝ) else 0) -
          volume.real (R ∩ unitCell z.1 z.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ B, if z ∈ C then (1 : ℝ) else 0 := Finset.sum_le_sum hcell_err
    _ = ((B.filter (· ∈ C)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> simp
    _ ≤ (C.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun z hz ↦ (Finset.mem_filter.mp hz).2)
    _ ≤ ((4 * (Nat.floor L + 1) : ℕ) : ℝ) := by exact_mod_cast hC_card
    _ ≤ 4 * (L + 1) := by
        push_cast
        linarith [Nat.floor_le hL]

/-- The planar Lipschitz principle in explicit `Finset (ℤ × ℤ)` cardinality form: filtering any
finite set `B : Finset (ℤ × ℤ)` containing all integer lattice points of `R` yields a count
differing from `volume.real R` by at most `4 * (L + 1)`. -/
theorem lipschitzPrinciple_finset
    {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR_meas : MeasurableSet R) (hR_bdd : Bornology.IsBounded R)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_var : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L) (hL : 0 ≤ L)
    (hfr : frontier R ⊆ γ '' Set.Icc a b)
    {B : Finset (ℤ × ℤ)}
    [DecidablePred fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R]
    (hB : ∀ p : ℤ × ℤ, WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R → p ∈ B) :
    |((B.filter fun p : ℤ × ℤ ↦
        WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R).card : ℝ) -
      volume.real R| ≤ 4 * (L + 1) := by
  rw [card_filter_eq_ncard_inter_lattice hB]
  exact lipschitzPrinciple_ncard hR_meas hR_bdd hab hγ_cont hγ_var hL hfr

/-- Closed-bounded specialization of the planar Lipschitz principle (`Set.ncard` form). -/
theorem lipschitzPrinciple_ncard_of_isClosed
    {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR_closed : IsClosed R) (hR_bdd : Bornology.IsBounded R)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_var : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L) (hL : 0 ≤ L)
    (hfr : frontier R ⊆ γ '' Set.Icc a b) :
    |((R ∩ {p : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard : ℝ) -
      volume.real R| ≤ 4 * (L + 1) :=
  lipschitzPrinciple_ncard hR_closed.measurableSet hR_bdd hab hγ_cont hγ_var hL hfr

/-- Closed-bounded specialization of the planar Lipschitz principle (`Finset` form). -/
theorem lipschitzPrinciple_finset_of_isClosed
    {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR_closed : IsClosed R) (hR_bdd : Bornology.IsBounded R)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_var : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L) (hL : 0 ≤ L)
    (hfr : frontier R ⊆ γ '' Set.Icc a b)
    {B : Finset (ℤ × ℤ)}
    [DecidablePred fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R]
    (hB : ∀ p : ℤ × ℤ, WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R → p ∈ B) :
    |((B.filter fun p : ℤ × ℤ ↦
        WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R).card : ℝ) -
      volume.real R| ≤ 4 * (L + 1) :=
  lipschitzPrinciple_finset hR_closed.measurableSet hR_bdd hab hγ_cont hγ_var hL hfr hB

/-- Lipschitz-curve specialization of the planar Lipschitz principle: if the frontier of a bounded
measurable set `R ⊆ ℝ²` is covered by a `K`-Lipschitz curve on `[a, b]` (`a ≤ b`), then the
lattice-point discrepancy is at most `4 * (K * (b - a) + 1)`. -/
theorem lipschitzPrinciple_ncard_of_lipschitzOnWith
    {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hR_meas : MeasurableSet R) (hR_bdd : Bornology.IsBounded R)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {K : NNReal} {a b : ℝ} (hab : a ≤ b)
    (hγ_lip : LipschitzOnWith K γ (Set.Icc a b))
    (hfr : frontier R ⊆ γ '' Set.Icc a b) :
    |((R ∩ {p : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard : ℝ) -
      volume.real R| ≤ 4 * ((K : ℝ) * (b - a) + 1) := by
  have hvar : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal ((K : ℝ) * (b - a)) := by
    have hcomp := hγ_lip.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
    rw [eVariationOn_id_Icc] at hcomp
    simpa only [Function.comp_id, ENNReal.ofReal_mul (NNReal.coe_nonneg K),
      ENNReal.ofReal_coe_nnreal] using hcomp
  exact lipschitzPrinciple_ncard hR_meas hR_bdd hab hγ_lip.continuousOn hvar
    (mul_nonneg (NNReal.coe_nonneg K) (sub_nonneg.mpr hab)) hfr

/-! ### Non-vacuity witness on the closed unit square -/

/-- Non-vacuity witness: the closed unit square `[0, 1]² ⊆ ℝ²` is closed and bounded, has a
`1`-Lipschitz boundary parametrization on `[0, 4]` of variation at most `4`, contains exactly `4`
integer lattice points, and has planar Lebesgue area `1`. -/
theorem lipschitzPrinciple_unitSquare_witness :
    let R : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
    IsClosed R ∧ Bornology.IsBounded R ∧
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        LipschitzOnWith 1 γ (Set.Icc (0 : ℝ) 4) ∧
        frontier R ⊆ γ '' Set.Icc (0 : ℝ) 4) ∧
      (R ∩ {p : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard = 4 ∧
      volume.real R = 1 := by
  dsimp only
  set R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hR_closed : IsClosed R := (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  have hR_bdd : Bornology.IsBounded R := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun p hp ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
    have hsq : p 0 ^ 2 + p 1 ^ 2 ≤ 2 ^ 2 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by norm_num)])
  have hγ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      LipschitzOnWith 1 γ (Set.Icc (0 : ℝ) 4) ∧ frontier R ⊆ γ '' Set.Icc (0 : ℝ) 4 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ 1 then WithLp.toLp 2 ![t, 0]
      else if t ≤ 2 then WithLp.toLp 2 ![1, t - 1]
      else if t ≤ 3 then WithLp.toLp 2 ![3 - t, 1]
      else WithLp.toLp 2 ![0, 4 - t]
    refine ⟨γ, ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      simp only [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, Fin.sum_univ_two,
        Real.dist_eq, sq_abs]
      have hsq : (γ s 0 - γ t 0) ^ 2 + (γ s 1 - γ t 1) ^ 2 ≤ (s - t) ^ 2 := by
        dsimp only [γ]
        split_ifs <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          nlinarith [hs.1, hs.2, ht.1, ht.2]
      calc √((γ s 0 - γ t 0) ^ 2 + (γ s 1 - γ t 1) ^ 2)
          ≤ √((s - t) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |s - t| := Real.sqrt_sq_eq_abs (s - t)
    · intro p hp
      have hpR : p ∈ R := hR_closed.frontier_subset hp
      have hsub : {q : EuclideanSpace ℝ (Fin 2) |
          q 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 ∈ Set.Ioo (0 : ℝ) 1} ⊆ interior R :=
        interior_maximal (fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, Set.Ioo_subset_Icc_self hq.2⟩)
          ((isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1))
      have hbdry : p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1 := by
        by_contra h
        push Not at h
        exact hp.2 (hsub ⟨⟨lt_of_le_of_ne hpR.1.1 (Ne.symm h.1),
            lt_of_le_of_ne hpR.1.2 h.2.1⟩,
          ⟨lt_of_le_of_ne hpR.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne hpR.2.2 h.2.2.2⟩⟩)
      have heq_p : ∀ a b : ℝ, p 0 = a → p 1 = b → WithLp.toLp 2 ![a, b] = p := by
        intro a b ha hb; ext i; fin_cases i <;> simp [ha, hb]
      rcases hbdry with h00 | h01 | h10 | h11
      · refine ⟨4 - p 1, ⟨by linarith [hpR.2.2], by linarith [hpR.2.1]⟩, ?_⟩
        dsimp only [γ]; split_ifs
        · linarith [hpR.2.2]
        · linarith [hpR.2.2]
        · exact heq_p _ _ (by linarith [hpR.2.2]) (by linarith [hpR.2.2])
        · exact heq_p _ _ h00 (by ring)
      · refine ⟨1 + p 1, ⟨by linarith [hpR.2.1], by linarith [hpR.2.2]⟩, ?_⟩
        dsimp only [γ]; split_ifs
        · exact heq_p _ _ (by linarith [hpR.2.1]) (by linarith [hpR.2.1])
        · exact heq_p _ _ h01 (by ring)
        · linarith [hpR.2.2]
        · linarith [hpR.2.2]
      · refine ⟨p 0, ⟨hpR.1.1, by linarith [hpR.1.2]⟩, ?_⟩
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hpR.1.2).elim)]
        exact heq_p _ _ rfl h10
      · refine ⟨3 - p 0, ⟨by linarith [hpR.1.2], by linarith [hpR.1.1]⟩, ?_⟩
        dsimp only [γ]; split_ifs
        · linarith [hpR.1.2]
        · exact heq_p _ _ (by linarith [hpR.1.2]) (by linarith [hpR.1.2])
        · exact heq_p _ _ (by ring) h11
        · linarith [hpR.1.1]
  have hncard : (R ∩ {p : EuclideanSpace ℝ (Fin 2) |
      ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard = 4 := by
    classical
    let B : Finset (ℤ × ℤ) := Finset.Icc 0 1 ×ˢ Finset.Icc 0 1
    have hB : ∀ p : ℤ × ℤ, WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R → p ∈ B := by
      rintro ⟨m, n⟩ hp
      simp only [R, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.1.1, by exact_mod_cast hp.1.2⟩,
         Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.2.1, by exact_mod_cast hp.2.2⟩⟩
    rw [← card_filter_eq_ncard_inter_lattice hB]
    have hfilt : (B.filter fun p : ℤ × ℤ ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ R) = B := by
      refine Finset.filter_true_of_mem fun ⟨m, n⟩ hmn ↦ ?_
      rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm0, hm1⟩
      rcases Finset.mem_Icc.mp hn with ⟨hn0, hn1⟩
      simp only [R, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨⟨by exact_mod_cast hm0, by exact_mod_cast hm1⟩,
        ⟨by exact_mod_cast hn0, by exact_mod_cast hn1⟩⟩
    rw [hfilt]
    decide
  have hvol : volume.real R = 1 := by
    have hmp := PiLp.volume_preserving_toLp (Fin 2)
    have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' R =
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext x
      simp only [Set.mem_preimage, R, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
      tauto
    have hvol_eq : volume R = 1 := by
      rw [← hmp.measure_preimage hR_closed.measurableSet.nullMeasurableSet, hpre,
        Real.volume_Icc_pi, Fin.prod_univ_two]
      simp
    simp [Measure.real, hvol_eq]
  exact ⟨hR_closed, hR_bdd, hγ, hncard, hvol⟩

end EuclideanGeometry
