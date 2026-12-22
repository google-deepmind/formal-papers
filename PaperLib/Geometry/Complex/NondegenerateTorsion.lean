module

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Symplectic.AlmostComplex

import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Weights.Dimension

/-!
# Four-Dimensional Almost Complex Lie Algebras with Non-Degenerate Torsion

Algebraic theory of almost complex structures with non-degenerate Nijenhuis torsion on
$4$-dimensional real Lie algebras, derived-algebra dimension bounds over characteristic-zero
fields, and Gray's $4$-dimensional nearly-Kähler vanishing theorem.

## Main declarations

- `LieAlgebra.nijenhuis`, `LieAlgebra.torsionSubmodule`, `LieAlgebra.apply_mem_torsionSubmodule`,
  `LieAlgebra.finrank_torsionSubmodule_eq_two`,
  `LieAlgebra.nijenhuis_eq_zero_of_mem_torsionSubmodule`,
  `LieAlgebra.nijenhuis_ne_zero_of_mem_of_notMem_torsionSubmodule`.
- `LieAlgebra.HasNondegenerateTorsion`, `LieAlgebra.hasNondegenerateTorsion_iff_forall`,
  `LieAlgebra.linearIndependent_adaptedFrame`, `LieAlgebra.torsionDerivedTwo`,
  `LieAlgebra.finrank_torsionDerivedTwo_eq_three`, `LieAlgebra.torsionDerivedThree`,
  `LieAlgebra.finrank_torsionDerivedThree_eq_three_or_four`, `LieAlgebra.IsFundamentalTorsion`,
  `LieAlgebra.not_isFundamentalTorsion_iff_closed`.
- `LieAlgebra.IsDistinguishedVector`, `LieAlgebra.exists_isDistinguishedVector`,
  `LieAlgebra.isDistinguishedVector_unique_up_to_sign`, `LieAlgebra.adaptedBasis`,
  `LieAlgebra.lie_neg_apply_neg`, `LieAlgebra.map_nijenhuis`, `LieAlgebra.map_torsionSubmodule`,
  `LieAlgebra.hasNondegenerateTorsion_congr`, `LieAlgebra.isFundamentalTorsion_congr`,
  `LieAlgebra.isDistinguishedVector_congr`.
- `LieAlgebra.center_inf_torsionSubmodule_eq_bot`, `LieAlgebra.two_le_finrank_derivedSeries_one`,
  `LieAlgebra.finrank_derivedSeries_one_le_three`,
  `LieAlgebra.finrank_derivedSeries_one_eq_three_of_not_isSolvable`,
  `LieAlgebra.isCompl_derivedSeries_one_center_of_not_isSolvable`,
  `TauCeti.AlmostComplexStructure.eq_zero_of_nearlyKahler_finrank_four`,
  `LieAlgebra.ModelFundamental`, `LieAlgebra.ModelNonFundamental`, `LieAlgebra.ModelAbelian`,
  `LieAlgebra.nondegenerateTorsionWitness`.
-/

@[expose] public section

open TauCeti
open scoped TensorProduct

/-! ### 0. Shared Linear-Algebraic Helpers -/

private lemma range_vec2 {α : Type*} (a b : α) : Set.range ![a, b] = ({a, b} : Set α) := by
  ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
    fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

private lemma linearIndependent_quad_of_jInvariant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : AlmostComplexStructure V) {W : Submodule ℝ V} (hJW : ∀ v ∈ W, J v ∈ W)
    {x y : V} (hxW : x ∈ W) (hx : x ≠ 0) (hyW : y ∉ W) :
    LinearIndependent ℝ ![x, J x, y, J y] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hmem : c 2 • y + c 3 • J y ∈ W := by
    rw [eq_neg_of_add_eq_zero_right (by rw [← hc]; abel :
      c 0 • x + c 1 • J x + (c 2 • y + c 3 • J y) = 0)]
    exact W.neg_mem (W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ (hJW x hxW)))
  have hmemJ : -(c 3 • y) + c 2 • J y ∈ W := by
    have h1 := hJW _ hmem; simp only [J.apply_add, J.apply_smul, J.apply_apply, smul_neg] at h1
    simpa [add_comm] using h1
  have hsq : (c 2 ^ 2 + c 3 ^ 2) • y ∈ W := by
    rw [show (c 2 ^ 2 + c 3 ^ 2) • y =
        c 2 • (c 2 • y + c 3 • J y) - c 3 • (-(c 3 • y) + c 2 • J y) by module]
    exact W.sub_mem (W.smul_mem _ hmem) (W.smul_mem _ hmemJ)
  have hc23 : c 2 ^ 2 + c 3 ^ 2 = 0 := by
    by_contra hne; have h1 := W.smul_mem (c 2 ^ 2 + c 3 ^ 2)⁻¹ hsq
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h1; exact hyW h1
  have hc2 : c 2 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3)]
  have hc3 : c 3 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3)]
  have hp := (LinearIndependent.pair_iff.mp (J.linearIndependent_pair hx)) (c 0) (c 1)
    (by simpa [hc2, hc3] using hc)
  intro i; fin_cases i <;> first | exact hp.1 | exact hp.2 | exact hc2 | exact hc3

namespace LieAlgebra

/-! ### 1. Nijenhuis Torsion and the Torsion Submodule -/

section NijenhuisTorsion
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The Nijenhuis torsion of an almost complex structure `J` on a real Lie algebra `L`. -/
def nijenhuis (J : AlmostComplexStructure L) : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ L) J.toLinearMap

/-- Definitional unfolding of `LieAlgebra.nijenhuis`. -/
theorem nijenhuis_def (J : AlmostComplexStructure L) :
    nijenhuis J = LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ L) J.toLinearMap := rfl

/-- Explicit bracket formula for the Nijenhuis torsion of `J` on a real Lie algebra. -/
theorem nijenhuis_apply (J : AlmostComplexStructure L) (x y : L) :
    nijenhuis J x y = ⁅J x, J y⁆ - ⁅x, y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ := by
  rw [nijenhuis_def, LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ J.square_neg]
  simp only [LieAlgebra.lieBracket_apply]
  change ⁅J x, J y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ - ⁅x, y⁆ = _; abel

/-- The Nijenhuis torsion is alternating: `nijenhuis J x x = 0`. -/
@[simp, grind =] theorem nijenhuis_self (J : AlmostComplexStructure L) (x : L) :
    nijenhuis J x x = 0 :=
  LinearMap.nijenhuisTorsion_self (LieAlgebra.lieBracket_self ℝ L) J.toLinearMap x

/-- Skew-symmetry of the Nijenhuis torsion. -/
theorem nijenhuis_swap (J : AlmostComplexStructure L) (x y : L) :
    nijenhuis J y x = -nijenhuis J x y :=
  LinearMap.nijenhuisTorsion_swap (LieAlgebra.lieBracket_self ℝ L) J.toLinearMap x y

/-- Left $J$-antilinearity of the Nijenhuis torsion. -/
@[simp, grind =] theorem nijenhuis_apply_left (J : AlmostComplexStructure L) (x y : L) :
    nijenhuis J (J x) y = -J (nijenhuis J x y) := by
  rw [nijenhuis_apply, nijenhuis_apply, J.apply_apply]
  simp only [neg_lie, J.apply_sub, J.apply_apply, map_neg]; abel

/-- Right $J$-antilinearity of the Nijenhuis torsion. -/
@[simp, grind =] theorem nijenhuis_apply_right (J : AlmostComplexStructure L) (x y : L) :
    nijenhuis J x (J y) = -J (nijenhuis J x y) := by
  rw [nijenhuis_swap, nijenhuis_apply_left, nijenhuis_swap, map_neg, neg_neg]

/-- Double $J$-application negates the Nijenhuis torsion. -/
theorem nijenhuis_apply_both (J : AlmostComplexStructure L) (x y : L) :
    nijenhuis J (J x) (J y) = -nijenhuis J x y := by simp

/-- The Nijenhuis torsion vanishes on any pair `(x, J x)`. -/
theorem nijenhuis_apply_self_apply (J : AlmostComplexStructure L) (x : L) :
    nijenhuis J x (J x) = 0 := by simp

/-- The torsion submodule `⨆ x, range (nijenhuis J x)` spanned by all values of `nijenhuis J`. -/
def torsionSubmodule (J : AlmostComplexStructure L) : Submodule ℝ L :=
  ⨆ x : L, LinearMap.range (nijenhuis J x)

/-- Definitional unfolding of `LieAlgebra.torsionSubmodule`. -/
theorem torsionSubmodule_def (J : AlmostComplexStructure L) :
    torsionSubmodule J = ⨆ x : L, LinearMap.range (nijenhuis J x) := rfl

/-- Every value `nijenhuis J x y` belongs to `torsionSubmodule J`. -/
theorem nijenhuis_mem_torsionSubmodule (J : AlmostComplexStructure L) (x y : L) :
    nijenhuis J x y ∈ torsionSubmodule J := Submodule.mem_iSup_of_mem x ⟨y, rfl⟩

/-- Universal property of `torsionSubmodule J` as a submodule upper bound. -/
theorem torsionSubmodule_le_iff (J : AlmostComplexStructure L) {p : Submodule ℝ L} :
    torsionSubmodule J ≤ p ↔ ∀ x y : L, nijenhuis J x y ∈ p :=
  ⟨fun h x y ↦ h (nijenhuis_mem_torsionSubmodule J x y), fun h ↦ iSup_le fun x ↦
    LinearMap.range_le_iff_comap.mpr (Submodule.eq_top_iff'.mpr fun y ↦ h x y)⟩

/-- The torsion submodule is trivial if and only if the Nijenhuis torsion vanishes. -/
theorem torsionSubmodule_eq_bot_iff (J : AlmostComplexStructure L) :
    torsionSubmodule J = ⊥ ↔ nijenhuis J = 0 := by
  rw [← le_bot_iff, torsionSubmodule_le_iff]
  exact ⟨fun h ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ (Submodule.mem_bot ℝ).mp (h x y),
    fun h x y ↦ by simp [h]⟩

/-- The torsion submodule is $J$-invariant. -/
theorem apply_mem_torsionSubmodule (J : AlmostComplexStructure L) {v : L}
    (hv : v ∈ torsionSubmodule J) : J v ∈ torsionSubmodule J :=
  ((torsionSubmodule_le_iff J).mpr fun x y ↦ by
    change J (nijenhuis J x y) ∈ torsionSubmodule J
    rw [show J (nijenhuis J x y) = -nijenhuis J (J x) y by rw [nijenhuis_apply_left, neg_neg]]
    exact (torsionSubmodule J).neg_mem (nijenhuis_mem_torsionSubmodule J (J x) y) :
    torsionSubmodule J ≤ (torsionSubmodule J).comap J.toLinearMap) hv

/-- The torsion submodule lies in `L' ⊔ J(L')`, where `L' = derivedSeries ℝ L 1`. -/
theorem torsionSubmodule_le_derivedSeries_sup_map (J : AlmostComplexStructure L) :
    torsionSubmodule J ≤
      (derivedSeries ℝ L 1).toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule.map J.toLinearMap := by
  rw [torsionSubmodule_le_iff]; intro x y
  have hm : ∀ a b : L, ⁅a, b⁆ ∈ (derivedSeries ℝ L 1).toSubmodule := fun a b ↦
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
  rw [nijenhuis_apply, show ⁅J x, J y⁆ - ⁅x, y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ =
      (⁅J x, J y⁆ - ⁅x, y⁆) - J (⁅J x, y⁆ + ⁅x, J y⁆) by rw [J.apply_add]; abel]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ (hm _ _) (hm _ _)))
    (Submodule.mem_sup_right ⟨_, Submodule.add_mem _ (hm _ _) (hm _ _), rfl⟩)

/-- On any real Lie algebra, `⁅a • x + b • J x, J (a • x + b • J x)⁆ = (a² + b²) • ⁅x, J x⁆`. -/
theorem lie_smul_add_smul_apply (J : AlmostComplexStructure L) (x : L) (a b : ℝ) :
    ⁅a • x + b • J x, J (a • x + b • J x)⁆ = (a ^ 2 + b ^ 2) • ⁅x, J x⁆ := by
  rw [J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply, smul_neg]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_neg, lie_self, smul_zero, add_zero, zero_add]
  rw [show ⁅J x, x⁆ = -⁅x, J x⁆ by rw [← lie_skew]]; module

private lemma nijenhuis_mem_span_of_quad_basis (J : AlmostComplexStructure L)
    (hdim : Module.finrank ℝ L = 4) {a b : L} (hli : LinearIndependent ℝ ![a, J a, b, J b])
    (x y : L) :
    nijenhuis J x y ∈ Submodule.span ℝ ({nijenhuis J a b, J (nijenhuis J a b)} : Set L) := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  set v := nijenhuis J a b; set S : Submodule ℝ L := Submodule.span ℝ ({v, J v} : Set L)
  have hvS : v ∈ S := Submodule.subset_span (Set.mem_insert v _)
  have hJvS : J v ∈ S := Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton _))
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hpair : ∀ i j : Fin 4, nijenhuis J (B i) (B j) ∈ S := fun i j ↦ by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nijenhuis_self,
      nijenhuis_apply_left, nijenhuis_apply_right, J.apply_zero, neg_zero, map_neg,
      J.apply_apply, neg_neg, nijenhuis_swap J a b]
    all_goals first
      | exact S.zero_mem | exact hvS | exact hJvS | exact S.neg_mem hvS | exact S.neg_mem hJvS
  rw [← B.sum_repr x, map_sum, LinearMap.sum_apply]
  refine S.sum_mem fun i _ ↦ by
    rw [map_smul, LinearMap.smul_apply]; refine S.smul_mem _ ?_; rw [← B.sum_repr y, map_sum]
    exact S.sum_mem fun j _ ↦ by rw [map_smul]; exact S.smul_mem _ (hpair i j)

/-- On a $4$-dimensional real Lie algebra with `nijenhuis J ≠ 0`, `torsionSubmodule J` has
dimension $2$. -/
theorem finrank_torsionSubmodule_eq_two (J : AlmostComplexStructure L)
    (hdim : Module.finrank ℝ L = 4) (hN : nijenhuis J ≠ 0) :
    Module.finrank ℝ (torsionSubmodule J) = 2 := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  have ⟨a, b, hab⟩ : ∃ a b : L, nijenhuis J a b ≠ 0 := by
    by_contra h; push Not at h; exact hN (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ h a b)
  have ha0 : a ≠ 0 := fun ha ↦ hab (by rw [ha, map_zero, LinearMap.zero_apply])
  have hli : LinearIndependent ℝ ![a, J a, b, J b] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hact := congrArg (fun z ↦ nijenhuis J z a) hc
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, nijenhuis_self, nijenhuis_apply_left, J.apply_zero, neg_zero,
      smul_zero, zero_add] at hact
    rw [nijenhuis_swap J a b, map_neg, neg_neg] at hact
    have hpv := (LinearIndependent.pair_iff.mp (J.linearIndependent_pair hab)) (-c 2) (c 3)
      (by simpa [neg_smul] using hact)
    have hc2 : c 2 = 0 := neg_eq_zero.mp hpv.1
    have hpa := (LinearIndependent.pair_iff.mp (J.linearIndependent_pair ha0)) (c 0) (c 1)
      (by simpa [hc2, hpv.2] using hc)
    intro i; fin_cases i <;> first | exact hpa.1 | exact hpa.2 | exact hc2 | exact hpv.2
  have heq : torsionSubmodule J =
      Submodule.span ℝ ({nijenhuis J a b, J (nijenhuis J a b)} : Set L) :=
    le_antisymm ((torsionSubmodule_le_iff J).mpr (nijenhuis_mem_span_of_quad_basis J hdim hli))
      (Submodule.span_le.mpr (Set.pair_subset (nijenhuis_mem_torsionSubmodule J a b)
        (apply_mem_torsionSubmodule J (nijenhuis_mem_torsionSubmodule J a b))))
  rw [heq, ← range_vec2, finrank_span_eq_card (J.linearIndependent_pair hab), Fintype.card_fin]

/-- Any nonzero `x ∈ torsionSubmodule J` spans `torsionSubmodule J` together with `J x`. -/
theorem span_pair_eq_torsionSubmodule (J : AlmostComplexStructure L)
    (hdim : Module.finrank ℝ L = 4) (hN : nijenhuis J ≠ 0) {x : L}
    (hx : x ∈ torsionSubmodule J) (hx0 : x ≠ 0) :
    Submodule.span ℝ ({x, J x} : Set L) = torsionSubmodule J := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.pair_subset hx (apply_mem_torsionSubmodule J hx)))
    (by rw [← range_vec2, finrank_span_eq_card (J.linearIndependent_pair hx0), Fintype.card_fin,
      finrank_torsionSubmodule_eq_two J hdim hN])

/-- **CR vanishing**: `nijenhuis J` vanishes on `torsionSubmodule J` in dimension $4$. -/
theorem nijenhuis_eq_zero_of_mem_torsionSubmodule (J : AlmostComplexStructure L)
    (hdim : Module.finrank ℝ L = 4) (hN : nijenhuis J ≠ 0)
    {a b : L} (ha : a ∈ torsionSubmodule J) (hb : b ∈ torsionSubmodule J) :
    nijenhuis J a b = 0 := by
  by_cases ha0 : a = 0; · simp [ha0]
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp
    ((span_pair_eq_torsionSubmodule J hdim hN ha ha0) ▸ hb)
  simp [map_add, map_smul]

/-- **Non-vanishing across the torsion submodule**: for nonzero `x ∈ torsionSubmodule J` and
`y ∉ torsionSubmodule J`, `nijenhuis J x y ≠ 0`. -/
theorem nijenhuis_ne_zero_of_mem_of_notMem_torsionSubmodule (J : AlmostComplexStructure L)
    (hdim : Module.finrank ℝ L = 4) (hN : nijenhuis J ≠ 0)
    {x y : L} (hx : x ∈ torsionSubmodule J) (hx0 : x ≠ 0) (hy : y ∉ torsionSubmodule J) :
    nijenhuis J x y ≠ 0 := fun h0 ↦ hN <| LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
  have hmem := nijenhuis_mem_span_of_quad_basis J hdim
    (linearIndependent_quad_of_jInvariant J (fun _ ↦ apply_mem_torsionSubmodule J) hx hx0 hy) u v
  rw [h0, J.apply_zero, Set.pair_eq_singleton] at hmem; simpa using hmem
end NijenhuisTorsion

/-! ### 2. Non-Degenerate Torsion and the Derived Filtration -/

section NondegenerateTorsion
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- An almost complex structure `J` on `L` has *non-degenerate torsion* if `finrank ℝ L = 4`,
`nijenhuis J ≠ 0`, and some `x ∈ torsionSubmodule J` satisfies `⁅x, J x⁆ ∉ torsionSubmodule J`. -/
def HasNondegenerateTorsion (J : AlmostComplexStructure L) : Prop :=
  Module.finrank ℝ L = 4 ∧ nijenhuis J ≠ 0 ∧
    ∃ x ∈ torsionSubmodule J, ⁅x, J x⁆ ∉ torsionSubmodule J

/-- Definitional unfolding of `LieAlgebra.HasNondegenerateTorsion`. -/
theorem hasNondegenerateTorsion_def (J : AlmostComplexStructure L) :
    HasNondegenerateTorsion J = (Module.finrank ℝ L = 4 ∧ nijenhuis J ≠ 0 ∧
      ∃ x ∈ torsionSubmodule J, ⁅x, J x⁆ ∉ torsionSubmodule J) := rfl

/-- Equivalence unfolding of `LieAlgebra.HasNondegenerateTorsion`. -/
theorem hasNondegenerateTorsion_iff {J : AlmostComplexStructure L} :
    HasNondegenerateTorsion J ↔ Module.finrank ℝ L = 4 ∧ nijenhuis J ≠ 0 ∧
      ∃ x ∈ torsionSubmodule J, ⁅x, J x⁆ ∉ torsionSubmodule J := Iff.rfl

/-- Non-degeneracy of torsion is equivalent to `⁅x, J x⁆ ∉ torsionSubmodule J` for every nonzero
`x ∈ torsionSubmodule J`. -/
theorem hasNondegenerateTorsion_iff_forall {J : AlmostComplexStructure L} :
    HasNondegenerateTorsion J ↔ Module.finrank ℝ L = 4 ∧ nijenhuis J ≠ 0 ∧
      ∀ x ∈ torsionSubmodule J, x ≠ 0 → ⁅x, J x⁆ ∉ torsionSubmodule J := by
  refine ⟨fun ⟨hdim, hN, x₀, hx₀, hT₀⟩ ↦ ⟨hdim, hN, fun x hx hx0 hmem ↦ ?_⟩,
    fun ⟨hdim, hN, hall⟩ ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp
      ((span_pair_eq_torsionSubmodule J hdim hN hx₀ (fun h ↦ hT₀ (by simp [h]))) ▸ hx)
    rw [lie_smul_add_smul_apply] at hmem
    have hab : a ^ 2 + b ^ 2 ≠ 0 := fun h0 ↦ hx0 (by
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [ha, hb])
    have h1 := (torsionSubmodule J).smul_mem (a ^ 2 + b ^ 2)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hab, one_smul] at h1; exact hT₀ h1
  · have hfin := finrank_torsionSubmodule_eq_two J hdim hN
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show torsionSubmodule J ≠ ⊥ by intro hbot; rw [hbot, finrank_bot] at hfin; omega)
    exact ⟨hdim, hN, x, hx, hall x hx hx0⟩

/-- Under non-degenerate torsion, `![x, J x, ⁅x, J x⁆, J ⁅x, J x⁆]` is linearly independent. -/
theorem linearIndependent_adaptedFrame {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) {x : L} (hx : x ∈ torsionSubmodule J) (hx0 : x ≠ 0) :
    LinearIndependent ℝ ![x, J x, ⁅x, J x⁆, J ⁅x, J x⁆] :=
  linearIndependent_quad_of_jInvariant J (fun _ ↦ apply_mem_torsionSubmodule J) hx hx0
    ((hasNondegenerateTorsion_iff_forall.mp hJ).2.2 x hx hx0)

/-- The second term `𝒱₋₂` of the torsion derived filtration. -/
def torsionDerivedTwo (J : AlmostComplexStructure L) : Submodule ℝ L :=
  torsionSubmodule J ⊔
    Submodule.span ℝ {z : L | ∃ x ∈ torsionSubmodule J, ∃ y ∈ torsionSubmodule J, ⁅x, y⁆ = z}

/-- Definitional unfolding of `LieAlgebra.torsionDerivedTwo`. -/
theorem torsionDerivedTwo_def (J : AlmostComplexStructure L) :
    torsionDerivedTwo J = torsionSubmodule J ⊔
      Submodule.span ℝ {z : L | ∃ x ∈ torsionSubmodule J, ∃ y ∈ torsionSubmodule J, ⁅x, y⁆ = z} :=
  rfl

/-- The third term `𝒱₋₃` of the torsion derived filtration. -/
def torsionDerivedThree (J : AlmostComplexStructure L) : Submodule ℝ L :=
  torsionDerivedTwo J ⊔
    Submodule.span ℝ {z : L | ∃ x ∈ torsionSubmodule J, ∃ y ∈ torsionDerivedTwo J, ⁅x, y⁆ = z}

/-- Definitional unfolding of `LieAlgebra.torsionDerivedThree`. -/
theorem torsionDerivedThree_def (J : AlmostComplexStructure L) :
    torsionDerivedThree J = torsionDerivedTwo J ⊔
      Submodule.span ℝ {z : L | ∃ x ∈ torsionSubmodule J, ∃ y ∈ torsionDerivedTwo J, ⁅x, y⁆ = z} :=
  rfl

/-- The torsion submodule is *fundamental* if `torsionDerivedThree J = ⊤`. -/
def IsFundamentalTorsion (J : AlmostComplexStructure L) : Prop := torsionDerivedThree J = ⊤

/-- Definitional unfolding of `LieAlgebra.IsFundamentalTorsion`. -/
theorem isFundamentalTorsion_def (J : AlmostComplexStructure L) :
    IsFundamentalTorsion J = (torsionDerivedThree J = ⊤) := rfl

/-- Equivalence unfolding of `LieAlgebra.IsFundamentalTorsion`. -/
theorem isFundamentalTorsion_iff {J : AlmostComplexStructure L} :
    IsFundamentalTorsion J ↔ torsionDerivedThree J = ⊤ := Iff.rfl

/-- Under non-degenerate torsion, `torsionDerivedTwo J = span {x, J x, ⁅x, J x⁆}`. -/
theorem torsionDerivedTwo_eq_span_triple {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) {x : L} (hx : x ∈ torsionSubmodule J) (hx0 : x ≠ 0) :
    torsionDerivedTwo J = Submodule.span ℝ ({x, J x, ⁅x, J x⁆} : Set L) := by
  have hspan := span_pair_eq_torsionSubmodule J hJ.1 hJ.2.1 hx hx0
  refine le_antisymm (sup_le (hspan ▸ Submodule.span_mono fun _ h ↦ by rcases h with rfl | rfl <;>
    simp) (Submodule.span_le.mpr fun _ ⟨u, hu, v, hv, h⟩ ↦ ?_)) (Submodule.span_le.mpr fun _ h ↦ ?_)
  · subst h; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ hu)
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ hv)
    rw [show ⁅a • x + b • J x, c • x + d • J x⁆ = (a * d - b * c) • ⁅x, J x⁆ by
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add]
      rw [show ⁅J x, x⁆ = -⁅x, J x⁆ by rw [← lie_skew]]; module]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rcases h with rfl | rfl | rfl
    exacts [Submodule.mem_sup_left hx, Submodule.mem_sup_left (apply_mem_torsionSubmodule J hx),
      Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx, J x,
        apply_mem_torsionSubmodule J hx, rfl⟩)]

/-- Under non-degenerate torsion, `torsionDerivedTwo J` has dimension $3$. -/
theorem finrank_torsionDerivedTwo_eq_three {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) : Module.finrank ℝ (torsionDerivedTwo J) = 3 := by
  obtain ⟨x, hx, hT⟩ := hJ.2.2; have hx0 : x ≠ 0 := fun h ↦ hT (by simp [h])
  have hli3 : LinearIndependent ℝ ![x, J x, ⁅x, J x⁆] :=
    (show ![x, J x, ⁅x, J x⁆] = ![x, J x, ⁅x, J x⁆, J ⁅x, J x⁆] ∘ Fin.castSucc by
      ext i; fin_cases i <;> rfl) ▸ (linearIndependent_adaptedFrame hJ hx hx0).comp
        Fin.castSucc (Fin.castSucc_injective 3)
  have hr : Set.range ![x, J x, ⁅x, J x⁆] = ({x, J x, ⁅x, J x⁆} : Set L) := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  rw [torsionDerivedTwo_eq_span_triple hJ hx hx0, ← hr, finrank_span_eq_card hli3, Fintype.card_fin]

/-- Under non-degenerate torsion, `torsionDerivedThree J` has dimension $3$ or $4$. -/
theorem finrank_torsionDerivedThree_eq_three_or_four {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) :
    Module.finrank ℝ (torsionDerivedThree J) = 3 ∨
      Module.finrank ℝ (torsionDerivedThree J) = 4 := by
  have hdim := hJ.1; have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  have h3 : 3 ≤ Module.finrank ℝ (torsionDerivedThree J) :=
    (finrank_torsionDerivedTwo_eq_three hJ) ▸ Submodule.finrank_mono le_sup_left
  have h4 : Module.finrank ℝ (torsionDerivedThree J) ≤ 4 := hdim ▸ Submodule.finrank_le _
  omega

/-- Under non-degenerate torsion, `J` is non-fundamental iff `torsionDerivedTwo J` is closed
under the Lie bracket. -/
theorem not_isFundamentalTorsion_iff_closed {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) :
    ¬ IsFundamentalTorsion J ↔
      ∀ a ∈ torsionDerivedTwo J, ∀ b ∈ torsionDerivedTwo J, ⁅a, b⁆ ∈ torsionDerivedTwo J := by
  have hdim := hJ.1; have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun hnf a ha b hb ↦ ?_, fun hcl hfund ↦ ?_⟩
  · have heq : torsionDerivedTwo J = torsionDerivedThree J := Submodule.eq_of_le_of_finrank_eq
      le_sup_left ((finrank_torsionDerivedTwo_eq_three hJ).trans
        ((finrank_torsionDerivedThree_eq_three_or_four hJ).resolve_right
          fun h4 ↦ hnf (Submodule.eq_top_of_finrank_eq (h4.trans hdim.symm))).symm)
    obtain ⟨x₀, hx₀, hT⟩ := hJ.2.2; have hJx₀ := apply_mem_torsionSubmodule J hx₀
    have hT2 : ⁅x₀, J x₀⁆ ∈ torsionDerivedTwo J :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨x₀, hx₀, J x₀, hJx₀, rfl⟩)
    have hbrV : ∀ u ∈ torsionSubmodule J, ∀ v ∈ torsionDerivedTwo J,
        ⁅u, v⁆ ∈ torsionDerivedTwo J := fun u hu v hv ↦
      heq ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)
    have hspan2 := torsionDerivedTwo_eq_span_triple hJ hx₀ (fun h ↦ hT (by simp [h]))
    have hmem3 : ∀ w ∈ torsionDerivedTwo J, ∃ p q r : ℝ, w = p • x₀ + q • J x₀ + r • ⁅x₀, J x₀⁆ :=
      fun w hw ↦ by
        obtain ⟨p, v, hv, rfl⟩ := Submodule.mem_span_insert.mp (hspan2 ▸ hw)
        obtain ⟨q, r, rfl⟩ := Submodule.mem_span_pair.mp hv; exact ⟨p, q, r, by module⟩
    obtain ⟨a₁, a₂, a₃, rfl⟩ := hmem3 a ha; obtain ⟨b₁, b₂, b₃, rfl⟩ := hmem3 b hb
    have hTx : ⁅⁅x₀, J x₀⁆, x₀⁆ ∈ torsionDerivedTwo J := by
      rw [← lie_skew]
      exact (torsionDerivedTwo J).neg_mem (hbrV x₀ hx₀ _ hT2)
    have hTJx : ⁅⁅x₀, J x₀⁆, J x₀⁆ ∈ torsionDerivedTwo J := by
      rw [← lie_skew]
      exact (torsionDerivedTwo J).neg_mem (hbrV (J x₀) hJx₀ _ hT2)
    have hba : ⁅⁅x₀, J x₀⁆, b₁ • x₀ + b₂ • J x₀ + b₃ • ⁅x₀, J x₀⁆⁆ ∈ torsionDerivedTwo J := by
      simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero]
      exact (torsionDerivedTwo J).add_mem
        ((torsionDerivedTwo J).smul_mem _ hTx)
        ((torsionDerivedTwo J).smul_mem _ hTJx)
    simp only [add_lie, smul_lie]
    exact (torsionDerivedTwo J).add_mem ((torsionDerivedTwo J).add_mem
      ((torsionDerivedTwo J).smul_mem _ (hbrV x₀ hx₀ _ hb))
      ((torsionDerivedTwo J).smul_mem _ (hbrV (J x₀) hJx₀ _ hb)))
      ((torsionDerivedTwo J).smul_mem _ hba)
  · have hle : torsionDerivedThree J ≤ torsionDerivedTwo J := sup_le le_rfl
      (Submodule.span_le.mpr fun _ ⟨u, hu, v, hv, h⟩ ↦ h ▸ hcl u (Submodule.mem_sup_left hu) v hv)
    rw [isFundamentalTorsion_iff.mp hfund, top_le_iff] at hle
    have h4 : Module.finrank ℝ (torsionDerivedTwo J) = 4 := by rw [hle, finrank_top, hdim]
    have h3 := finrank_torsionDerivedTwo_eq_three hJ; omega
end NondegenerateTorsion

/-! ### 3. Distinguished Vectors, Adapted Bases, and Lie-Equivalence Invariance -/

section DistinguishedVectors
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A vector `x` is *distinguished* if `x ∈ torsionSubmodule J`, `x ≠ 0`, and
`nijenhuis J x ⁅x, J x⁆ = x`. -/
def IsDistinguishedVector (J : AlmostComplexStructure L) (x : L) : Prop :=
  x ∈ torsionSubmodule J ∧ x ≠ 0 ∧ nijenhuis J x ⁅x, J x⁆ = x

/-- Definitional unfolding of `LieAlgebra.IsDistinguishedVector`. -/
theorem isDistinguishedVector_def (J : AlmostComplexStructure L) (x : L) :
    IsDistinguishedVector J x =
      (x ∈ torsionSubmodule J ∧ x ≠ 0 ∧ nijenhuis J x ⁅x, J x⁆ = x) := rfl

/-- Equivalence unfolding of `LieAlgebra.IsDistinguishedVector`. -/
theorem isDistinguishedVector_iff {J : AlmostComplexStructure L} {x : L} :
    IsDistinguishedVector J x ↔
      x ∈ torsionSubmodule J ∧ x ≠ 0 ∧ nijenhuis J x ⁅x, J x⁆ = x := Iff.rfl

/-- Negating `x` preserves the bracket `⁅x, J x⁆`. -/
theorem lie_neg_apply_neg (J : AlmostComplexStructure L) (x : L) :
    ⁅-x, J (-x)⁆ = ⁅x, J x⁆ := by simp [map_neg]

/-- The negative of a distinguished vector is again distinguished. -/
theorem IsDistinguishedVector.neg {J : AlmostComplexStructure L} {x : L}
    (hx : IsDistinguishedVector J x) : IsDistinguishedVector J (-x) :=
  ⟨(torsionSubmodule J).neg_mem hx.1, neg_ne_zero.mpr hx.2.1, by
    rw [lie_neg_apply_neg, map_neg, LinearMap.neg_apply, hx.2.2]⟩

/-- Any distinguished vector on a $4$-dimensional real Lie algebra witnesses non-degenerate
torsion. -/
theorem IsDistinguishedVector.hasNondegenerateTorsion {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x : L} (hx : IsDistinguishedVector J x) :
    HasNondegenerateTorsion J := by
  have hN : nijenhuis J ≠ 0 := fun h0 ↦ hx.2.1 (by rw [← hx.2.2, h0]; simp)
  exact ⟨hdim, hN, x, hx.1, fun hT ↦ hx.2.1
    (hx.2.2 ▸ nijenhuis_eq_zero_of_mem_torsionSubmodule J hdim hN hx.1 hT)⟩

/-- **Existence of distinguished vectors**: every almost complex structure with non-degenerate
torsion on a $4$-dimensional real Lie algebra admits a distinguished vector. -/
theorem exists_isDistinguishedVector {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) : ∃ x : L, IsDistinguishedVector J x := by
  obtain ⟨a, ha, hTa⟩ := hJ.2.2; have ha0 : a ≠ 0 := fun h ↦ hTa (by simp [h])
  set T := ⁅a, J a⁆
  have hNT := nijenhuis_ne_zero_of_mem_of_notMem_torsionSubmodule J hJ.1 hJ.2.1 ha ha0 hTa
  obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp
    ((span_pair_eq_torsionSubmodule J hJ.1 hJ.2.1 ha ha0) ▸ nijenhuis_mem_torsionSubmodule J a T)
  have hpq_pos : 0 < p ^ 2 + q ^ 2 := lt_of_le_of_ne (by positivity) fun h0 ↦ hNT (by
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [← hpq, hp, hq]; simp)
  set r := Real.sqrt (p ^ 2 + q ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hpq_pos
  have hr_sq : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hpq_pos.le
  obtain ⟨c, d, hcd, hcp, hcq⟩ : ∃ c d : ℝ,
      (c ≠ 0 ∨ d ≠ 0) ∧ c * p + d * q = r * c ∧ c * q - d * p = r * d := by
    by_cases hpr : p + r = 0
    · have hq0 : q = 0 := by nlinarith [hr_sq, sq_nonneg q]
      exact ⟨0, 1, Or.inr one_ne_zero, by nlinarith, by nlinarith⟩
    · exact ⟨p + r, q, Or.inl hpr, by nlinarith [hr_sq], by ring⟩
  set u := c • a + d • J a
  have hu_mem : u ∈ torsionSubmodule J := (torsionSubmodule J).add_mem
    ((torsionSubmodule J).smul_mem c ha)
    ((torsionSubmodule J).smul_mem d (apply_mem_torsionSubmodule J ha))
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have hp := (LinearIndependent.pair_iff.mp (J.linearIndependent_pair ha0)) c d h0
    rcases hcd with hc | hd <;> [exact hc hp.1; exact hd hp.2]
  have hNu : nijenhuis J u T = r • u := by
    have hNJa : nijenhuis J (J a) T = q • a - p • J a := by
      rw [nijenhuis_apply_left, ← hpq, J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply,
        smul_neg]; module
    rw [show nijenhuis J u T = c • nijenhuis J a T + d • nijenhuis J (J a) T by
      simp [u, map_add, map_smul], ← hpq, hNJa,
      show c • (p • a + q • J a) + d • (q • a - p • J a) =
        (c * p + d * q) • a + (c * q - d * p) • J a by module, hcp, hcq]; module
  set μ := (c ^ 2 + d ^ 2) * r
  have hμ_pos : 0 < μ := mul_pos (hcd.elim
    (fun hc ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg d))
    (fun hd ↦ add_pos_of_nonneg_of_pos (sq_nonneg c) (sq_pos_of_ne_zero hd))) hr_pos
  set t := (Real.sqrt μ)⁻¹
  refine ⟨t • u, (torsionSubmodule J).smul_mem t hu_mem,
    smul_ne_zero (inv_pos.mpr (Real.sqrt_pos.mpr hμ_pos)).ne' hu0, ?_⟩
  rw [show ⁅t • u, J (t • u)⁆ = (t ^ 2 * (c ^ 2 + d ^ 2)) • T by
    rw [J.apply_smul, smul_lie, lie_smul, lie_smul_add_smul_apply]; module,
    map_smul, map_smul, LinearMap.smul_apply, hNu, smul_smul, smul_smul]
  congr 1; have htsq : t ^ 2 * μ = 1 := by
    rw [inv_pow, Real.sq_sqrt hμ_pos.le, inv_mul_cancel₀ hμ_pos.ne']
  calc t ^ 2 * (c ^ 2 + d ^ 2) * t * r = t * (t ^ 2 * μ) := by ring
    _ = t := by rw [htsq, mul_one]

/-- **Uniqueness of distinguished vectors up to sign**: any two distinguished vectors agree up to
sign in dimension $4$. -/
theorem isDistinguishedVector_unique_up_to_sign {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x y : L}
    (hx : IsDistinguishedVector J x) (hy : IsDistinguishedVector J y) : y = x ∨ y = -x := by
  have hJ := hx.hasNondegenerateTorsion hdim
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp
    ((span_pair_eq_torsionSubmodule J hdim hJ.2.1 hx.1 hx.2.1) ▸ hy.1)
  have hNy : nijenhuis J (a • x + b • J x) ⁅a • x + b • J x, J (a • x + b • J x)⁆ =
      ((a ^ 2 + b ^ 2) * a) • x + (-((a ^ 2 + b ^ 2) * b)) • J x := by
    rw [lie_smul_add_smul_apply]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      nijenhuis_apply_left, hx.2.2]; module
  have hp := (LinearIndependent.pair_iff.mp (J.linearIndependent_pair hx.2.1))
    ((a ^ 2 + b ^ 2) * a - a) (-((a ^ 2 + b ^ 2) * b) - b) (by
      have h1 := hy.2.2; rw [hNy] at h1; rw [← sub_eq_zero.mpr h1]; module)
  have hb0 : b = 0 := (mul_eq_zero.mp (by linarith [hp.2] :
    b * (a ^ 2 + b ^ 2 + 1) = 0)).resolve_right (by positivity)
  have ha_sq : a ^ 2 = 1 := by
    have ha0 : a ≠ 0 := fun h0 ↦ hy.2.1 (by simp [h0, hb0])
    have h1 : a * (a ^ 2 - 1) = 0 := by rw [hb0] at hp; linarith [hp.1]
    linarith [(mul_eq_zero.mp h1).resolve_left ha0]
  rcases sq_eq_one_iff.mp ha_sq with rfl | rfl <;> [left; right] <;> simp [hb0]

/-- Canonical adapted basis `(x, J x, ⁅x, J x⁆, J ⁅x, J x⁆)` for a distinguished vector `x`. -/
noncomputable def adaptedBasis {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x : L} (hx : IsDistinguishedVector J x) :
    Module.Basis (Fin 4) ℝ L :=
  let _ : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_adaptedFrame (hx.hasNondegenerateTorsion hdim) hx.1 hx.2.1) (by simp [hdim])

/-- Definitional evaluation of `LieAlgebra.adaptedBasis`. -/
theorem adaptedBasis_apply {J : AlmostComplexStructure L} (hdim : Module.finrank ℝ L = 4)
    {x : L} (hx : IsDistinguishedVector J x) (i : Fin 4) :
    adaptedBasis hdim hx i = ![x, J x, ⁅x, J x⁆, J ⁅x, J x⁆] i := by simp [adaptedBasis]

/-- The zeroth adapted basis vector is the distinguished vector `x`. -/
@[simp, grind =] theorem adaptedBasis_zero {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x : L} (hx : IsDistinguishedVector J x) :
    adaptedBasis hdim hx 0 = x := by simp [adaptedBasis_apply]

/-- The first adapted basis vector is `J x`. -/
@[simp, grind =] theorem adaptedBasis_one {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x : L} (hx : IsDistinguishedVector J x) :
    adaptedBasis hdim hx 1 = J x := by simp [adaptedBasis_apply]

/-- The second adapted basis vector is `⁅x, J x⁆`. -/
@[simp, grind =] theorem adaptedBasis_two {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x : L} (hx : IsDistinguishedVector J x) :
    adaptedBasis hdim hx 2 = ⁅x, J x⁆ := by simp [adaptedBasis_apply]

/-- The third adapted basis vector is `J ⁅x, J x⁆`. -/
@[simp, grind =] theorem adaptedBasis_three {J : AlmostComplexStructure L}
    (hdim : Module.finrank ℝ L = 4) {x : L} (hx : IsDistinguishedVector J x) :
    adaptedBasis hdim hx 3 = J ⁅x, J x⁆ := by simp [adaptedBasis_apply]
end DistinguishedVectors

section EquivalenceInvariance
variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]

/-- Intertwining Lie algebra isomorphisms intertwine Nijenhuis torsions. -/
theorem map_nijenhuis (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) (x y : L₁) :
    φ (nijenhuis J₁ x y) = nijenhuis J₂ (φ x) (φ y) := by
  rw [nijenhuis_apply, nijenhuis_apply]; simp only [map_sub, LieEquiv.map_lie, hφ]

/-- Intertwining Lie algebra isomorphisms map `torsionSubmodule J₁` onto `torsionSubmodule J₂`. -/
theorem map_torsionSubmodule (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) :
    (torsionSubmodule J₁).map φ.toLinearEquiv.toLinearMap = torsionSubmodule J₂ :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr ((torsionSubmodule_le_iff J₁).mpr fun x y ↦ by
    change φ (nijenhuis J₁ x y) ∈ torsionSubmodule J₂
    rw [map_nijenhuis φ hφ]; exact nijenhuis_mem_torsionSubmodule J₂ (φ x) (φ y)))
    ((torsionSubmodule_le_iff J₂).mpr fun u v ↦
      ⟨nijenhuis J₁ (φ.symm u) (φ.symm v), nijenhuis_mem_torsionSubmodule J₁ _ _, by
        change φ (nijenhuis J₁ (φ.symm u) (φ.symm v)) = nijenhuis J₂ u v
        rw [map_nijenhuis φ hφ, φ.apply_symm_apply, φ.apply_symm_apply]⟩)

/-- Membership in `torsionSubmodule` is preserved and reflected by intertwining Lie isomorphisms. -/
theorem mem_torsionSubmodule_map_iff (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) (x : L₁) :
    φ x ∈ torsionSubmodule J₂ ↔ x ∈ torsionSubmodule J₁ := by
  rw [← map_torsionSubmodule φ hφ, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ φ.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Non-degeneracy of the torsion is invariant under intertwining Lie algebra isomorphisms. -/
theorem hasNondegenerateTorsion_congr (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) :
    HasNondegenerateTorsion J₁ ↔ HasNondegenerateTorsion J₂ := by
  have hN : nijenhuis J₁ ≠ 0 ↔ nijenhuis J₂ ≠ 0 := not_congr ⟨fun h ↦ by
      ext u v; have h1 := map_nijenhuis φ hφ (φ.symm u) (φ.symm v)
      rw [φ.apply_symm_apply, φ.apply_symm_apply, h] at h1; simpa using h1.symm,
    fun h ↦ by
      ext x y; apply φ.injective; have h1 := map_nijenhuis φ hφ x y; rw [h] at h1; simpa using h1⟩
  have hex : (∃ x ∈ torsionSubmodule J₁, ⁅x, J₁ x⁆ ∉ torsionSubmodule J₁) ↔
      ∃ y ∈ torsionSubmodule J₂, ⁅y, J₂ y⁆ ∉ torsionSubmodule J₂ :=
    ⟨fun ⟨x, hx, hT⟩ ↦ ⟨φ x, (mem_torsionSubmodule_map_iff φ hφ x).mpr hx, by
        rwa [← hφ x, ← LieEquiv.map_lie, mem_torsionSubmodule_map_iff φ hφ]⟩,
     fun ⟨y, hy, hT⟩ ↦ ⟨φ.symm y, (mem_torsionSubmodule_map_iff φ hφ _).mp (by simpa using hy),
        fun hm ↦ hT (by have h := (mem_torsionSubmodule_map_iff φ hφ _).mpr hm
                        rwa [LieEquiv.map_lie, hφ, φ.apply_symm_apply] at h)⟩⟩
  rw [hasNondegenerateTorsion_iff, hasNondegenerateTorsion_iff, φ.toLinearEquiv.finrank_eq, hN, hex]

private lemma map_span_lie (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {P₁ Q₁ : Submodule ℝ L₁} {P₂ Q₂ : Submodule ℝ L₂}
    (hP : ∀ x, φ x ∈ P₂ ↔ x ∈ P₁) (hQ : ∀ x, φ x ∈ Q₂ ↔ x ∈ Q₁) :
    (Submodule.span ℝ {z : L₁ | ∃ x ∈ P₁, ∃ y ∈ Q₁, ⁅x, y⁆ = z}).map φ.toLinearEquiv.toLinearMap =
      Submodule.span ℝ {z : L₂ | ∃ u ∈ P₂, ∃ v ∈ Q₂, ⁅u, v⁆ = z} := by
  rw [Submodule.map_span]; congr 1; ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨φ x, (hP x).mpr hx, φ y, (hQ y).mpr hy, (LieEquiv.map_lie φ x y).symm⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨⁅φ.symm u, φ.symm v⁆, ⟨φ.symm u, (hP _).mp (by simpa using hu),
      φ.symm v, (hQ _).mp (by simpa using hv), rfl⟩, by
        change φ ⁅φ.symm u, φ.symm v⁆ = ⁅u, v⁆
        rw [LieEquiv.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]⟩

/-- Intertwining Lie algebra isomorphisms map `torsionDerivedTwo J₁` onto `torsionDerivedTwo J₂`. -/
theorem map_torsionDerivedTwo (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) :
    (torsionDerivedTwo J₁).map φ.toLinearEquiv.toLinearMap = torsionDerivedTwo J₂ := by
  rw [torsionDerivedTwo_def, torsionDerivedTwo_def, Submodule.map_sup, map_torsionSubmodule φ hφ,
    map_span_lie φ (mem_torsionSubmodule_map_iff φ hφ) (mem_torsionSubmodule_map_iff φ hφ)]

/-- Intertwining Lie isomorphisms map `torsionDerivedThree J₁` onto `torsionDerivedThree J₂`. -/
theorem map_torsionDerivedThree (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) :
    (torsionDerivedThree J₁).map φ.toLinearEquiv.toLinearMap = torsionDerivedThree J₂ := by
  have hmem2 : ∀ x, φ x ∈ torsionDerivedTwo J₂ ↔ x ∈ torsionDerivedTwo J₁ := fun x ↦ by
    rw [← map_torsionDerivedTwo φ hφ, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ φ.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [torsionDerivedThree_def, torsionDerivedThree_def, Submodule.map_sup,
    map_torsionDerivedTwo φ hφ, map_span_lie φ (mem_torsionSubmodule_map_iff φ hφ) hmem2]

/-- Fundamentality of the torsion submodule is invariant under intertwining Lie isomorphisms. -/
theorem isFundamentalTorsion_congr (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) :
    IsFundamentalTorsion J₁ ↔ IsFundamentalTorsion J₂ := by
  rw [isFundamentalTorsion_iff, isFundamentalTorsion_iff, ← map_torsionDerivedThree φ hφ]
  exact ⟨fun h ↦ by rw [h, Submodule.map_top, LinearMap.range_eq_top]; exact φ.surjective,
    fun h ↦ Submodule.eq_top_iff'.mpr fun x ↦
      let ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (h ▸ Submodule.mem_top (x := φ x))
      φ.injective hyx ▸ hy⟩

/-- Distinguished vectors are preserved and reflected by intertwining Lie algebra isomorphisms. -/
theorem isDistinguishedVector_congr (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {J₁ : AlmostComplexStructure L₁}
    {J₂ : AlmostComplexStructure L₂} (hφ : ∀ x, φ (J₁ x) = J₂ (φ x)) (x : L₁) :
    IsDistinguishedVector J₁ x ↔ IsDistinguishedVector J₂ (φ x) := by
  rw [isDistinguishedVector_iff, isDistinguishedVector_iff, mem_torsionSubmodule_map_iff φ hφ]
  have heq : nijenhuis J₁ x ⁅x, J₁ x⁆ = x ↔ nijenhuis J₂ (φ x) ⁅φ x, J₂ (φ x)⁆ = φ x := by
    rw [← φ.injective.eq_iff]; change φ (nijenhuis J₁ x ⁅x, J₁ x⁆) = φ x ↔ _
    rw [map_nijenhuis φ hφ, LieEquiv.map_lie, hφ]
  exact and_congr_right fun _ ↦ and_congr (not_congr (by simp)) heq
end EquivalenceInvariance

/-! ### 4. Center Intersection and Derived-Algebra Dimension Bounds -/

section DerivedBounds
section TorsionBounds
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Under non-degenerate torsion, the center of `L` meets `torsionSubmodule J` trivially. -/
theorem center_inf_torsionSubmodule_eq_bot {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) : (center ℝ L).toSubmodule ⊓ torsionSubmodule J = ⊥ := by
  rw [eq_bot_iff]; intro x ⟨hxZ, hxV⟩; rw [Submodule.mem_bot]; by_contra hx0
  have hzero : ⁅x, J x⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L x).mp hxZ (J x), neg_zero]
  exact (hasNondegenerateTorsion_iff_forall.mp hJ).2.2 x hxV hx0
    (hzero ▸ (torsionSubmodule J).zero_mem)

/-- Under non-degenerate torsion, `derivedSeries ℝ L 1` has dimension at least $2$. -/
theorem two_le_finrank_derivedSeries_one {J : AlmostComplexStructure L}
    (hJ : HasNondegenerateTorsion J) : 2 ≤ Module.finrank ℝ (derivedSeries ℝ L 1) := by
  have hdim := hJ.1; have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx, hT⟩ := hJ.2.2; have hx0 : x ≠ 0 := fun h ↦ hT (by simp [h])
  set T := ⁅x, J x⁆; have hT0 : T ≠ 0 := fun h ↦ hT (h ▸ (torsionSubmodule J).zero_mem)
  by_contra hlt
  have hle1 : Module.finrank ℝ (derivedSeries ℝ L 1).toSubmodule ≤ 1 := by
    change Module.finrank ℝ (derivedSeries ℝ L 1) ≤ 1; omega
  have hle : Submodule.span ℝ ({T} : Set L) ≤ (derivedSeries ℝ L 1).toSubmodule :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top (J x))))
  have hspanT := Submodule.eq_of_le_of_finrank_eq hle
    (by have := (finrank_span_singleton hT0).symm.trans_le (Submodule.finrank_mono hle)
        rw [finrank_span_singleton hT0]; omega)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp ((torsionSubmodule_le_derivedSeries_sup_map J
    ).trans (by rw [← hspanT, Submodule.map_span, Set.image_singleton, ← Submodule.span_union,
      Set.singleton_union]) hx)
  exact one_ne_zero (Fintype.linearIndependent_iff.mp (linearIndependent_adaptedFrame hJ hx hx0)
    ![1, 0, -a, -b] (by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul,
        add_zero, neg_smul]; change x + -(a • T) + -(b • J T) = 0; rw [← hab]; abel) 0)
end TorsionBounds

section FourDimCharZero
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

private lemma isKilling_finrank_ne_one_two_four [FiniteDimensional K L] [IsKilling K L] :
    Module.finrank K L ≠ 1 ∧ Module.finrank K L ≠ 2 ∧ Module.finrank K L ≠ 4 := by
  let A := AlgebraicClosure K
  have _ : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  have hdimA : Module.finrank A (A ⊗[K] L) = Module.finrank K L := by rw [Module.finrank_baseChange]
  obtain ⟨H, _, ⟨b⟩⟩ := TauCeti.exists_isCartanSubalgebra_base A (A ⊗[K] L)
  have hd := TauCeti.finrank_eq_finrank_cartan_add_two_mul_ncard_posRoots H b
  have hle_pos : Module.finrank A H ≤ (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard := by
    rw [Module.finrank_eq_card_basis b.toCoweightBasis, Fintype.card_coe, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi ↦
      (TauCeti.mem_posRoots _ b i).mpr (TauCeti.mem_support_iff_isPos_and_forall_ne_add.mp hi).1)
      (Set.toFinite _)
  have hzero : Module.finrank A H = 0 → Module.finrank K L = 0 := fun hH0 ↦ by
    have _ : Subsingleton H := Module.finrank_zero_iff.mp hH0
    have hempty : H.root = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
      have _ : Subsingleton (Module.Dual A H) :=
        ⟨fun _ _ ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact (IsKilling.rootSystem H).ne_zero ⟨α, hα⟩ (Subsingleton.elim _ _)
    have hsum := TauCeti.finrank_eq_finrank_cartan_add_card_root H
    rw [hH0, hempty, Finset.card_empty, add_zero, hdimA] at hsum; exact hsum
  rw [hdimA] at hd
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (by_cases hH0 : Module.finrank A H = 0; · have := hzero hH0; omega
     · omega)

omit [CharZero K] in
private lemma derivedSeries_one_ne_top_of_isSolvable
    (hpos : 0 < Module.finrank K L) [IsSolvable L] : derivedSeries K L 1 ≠ ⊤ := fun htop ↦ by
  have hall : ∀ k : ℕ, derivedSeries K L k = ⊤ := fun k ↦ by
    induction k with
    | zero => rw [derivedSeries_def, derivedSeriesOfIdeal_zero]
    | succ k ih =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, ih]; exact htop
  obtain ⟨k, hk⟩ := IsSolvable.solvable K L; rw [hall k] at hk
  have _ : Subsingleton L := ⟨fun x y ↦ sub_eq_zero.mp
    ((LieSubmodule.mem_bot _).mp (hk ▸ LieSubmodule.mem_top (x - y)))⟩
  rw [Module.finrank_zero_of_subsingleton] at hpos; omega

omit [CharZero K] in
private lemma isLieAbelian_of_finrank_eq_one {M : Type*} [LieRing M] [LieAlgebra K M]
    (h1 : Module.finrank K M = 1) : IsLieAbelian M := by
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e, -, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show (⊤ : Submodule K M) ≠ ⊥ by
    intro h; have := congrArg (fun p : Submodule K M ↦ Module.finrank K p) h; simp [h1] at this)
  have hspan := Submodule.eq_top_of_finrank_eq ((finrank_span_singleton he0).trans h1.symm)
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := x))
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := y)); simp

private lemma hasCentralRadical_and_finrank_center_of_not_isSolvable
    (hdim : Module.finrank K L = 4) (hns : ¬ IsSolvable L) :
    HasCentralRadical K L ∧ Module.finrank K (center K L) = 1 := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement K L
  have _ : IsKilling K S := isKilling_of_equiv ((radical K L).quotientEquivOfIsCompl S hS)
  have hsum : Module.finrank K (radical K L) + Module.finrank K S = 4 :=
    (Submodule.finrank_add_eq_of_isCompl hS).trans hdim
  have hforb := isKilling_finrank_ne_one_two_four (K := K) (L := S)
  have hS0 : Module.finrank K S ≠ 0 := fun h0 ↦ by
    have hRtop : radical K L = ⊤ := (LieSubmodule.toSubmodule_inj _ _).mp
      (Submodule.eq_top_of_finrank_eq (by change Module.finrank K (radical K L) = _; omega))
    have hsolR : IsSolvable (radical K L) := inferInstance
    rw [hRtop] at hsolR; exact hns ((solvable_iff_equiv_solvable LieIdeal.topEquiv).mp hsolR)
  have hR1 : Module.finrank K (radical K L) = 1 := by omega
  let _ : LieRing (Module.End K (radical K L)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K (radical K L)) := LieAlgebra.ofAssociativeAlgebra
  have _ : IsLieAbelian (Module.End K (radical K L)) :=
    isLieAbelian_of_finrank_eq_one (K := K) (by rw [Module.finrank_linearMap, hR1, mul_one])
  let act : S →ₗ⁅K⁆ Module.End K (radical K L) :=
    { toFun := fun s ↦ ⟨⟨fun r ↦ ⟨⁅(s : L), (r : L)⁆, (radical K L).lie_mem r.property⟩,
        fun _ _ ↦ Subtype.ext (lie_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (lie_smul _ _ _)⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_lie _ _ _)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (smul_lie _ _ _)
      map_lie' := fun {s₁ s₂} ↦ LinearMap.ext fun r ↦ Subtype.ext <| by
        change ⁅⁅(s₁ : L), (s₂ : L)⁆, (r : L)⁆ = _ - _; exact lie_lie (s₁ : L) (s₂ : L) (r : L) }
  have hact0 := LieHom.eq_zero_of_derivedSeries_one_eq_top act
    (TauCeti.derivedSeries_one_eq_top_of_isKilling K S)
  have _ : IsLieAbelian (radical K L) := isLieAbelian_of_finrank_eq_one (K := K) hR1
  have hReqZ : radical K L = center K L := by
    refine le_antisymm (fun r hr ↦ ?_) (center_le_radical K L)
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    obtain ⟨r', hr', s, hs, rfl⟩ := Submodule.mem_sup.mp
      (hS.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
    have h1 : ⁅r', r⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero (radical K L) (radical K L) ⟨r', hr'⟩ ⟨r, hr⟩)
    have h2 : ⁅s, r⁆ = 0 := by
      simpa [act] using congrArg
        (fun f : S →ₗ⁅K⁆ Module.End K (radical K L) ↦ (f ⟨s, hs⟩ ⟨r, hr⟩ : L)) hact0
    rw [add_lie, h1, h2, add_zero]
  exact ⟨⟨hReqZ⟩, hReqZ ▸ hR1⟩

/-- **Non-solvable $4$-dimensional Lie algebras split reductively**: `L = L' ⊕ Z(L)`. -/
theorem isCompl_derivedSeries_one_center_of_not_isSolvable
    (hdim : Module.finrank K L = 4) (hns : ¬ IsSolvable L) :
    IsCompl (derivedSeries K L 1) (center K L) := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have _ := (hasCentralRadical_and_finrank_center_of_not_isSolvable hdim hns).1
  exact (TauCeti.isCompl_center_derivedSeries K L).symm

/-- **Non-solvable $4$-dimensional Lie algebras have $3$-dimensional derived ideal**. -/
theorem finrank_derivedSeries_one_eq_three_of_not_isSolvable
    (hdim : Module.finrank K L = 4) (hns : ¬ IsSolvable L) :
    Module.finrank K (derivedSeries K L 1) = 3 := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have ⟨_, hZ1⟩ := hasCentralRadical_and_finrank_center_of_not_isSolvable hdim hns
  have hsum := (Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr
    (isCompl_derivedSeries_one_center_of_not_isSolvable hdim hns))).trans hdim
  change Module.finrank K (derivedSeries K L 1) + Module.finrank K (center K L) = 4 at hsum
  omega

/-- **No $4$-dimensional Lie algebra over a field of characteristic zero is perfect**. -/
theorem finrank_derivedSeries_one_le_three (hdim : Module.finrank K L = 4) :
    Module.finrank K (derivedSeries K L 1) ≤ 3 := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  by_cases hsol : IsSolvable L
  · have hne := derivedSeries_one_ne_top_of_isSolvable (K := K) (L := L) (by omega)
    have hlt : Module.finrank K (derivedSeries K L 1) < Module.finrank K L :=
      Submodule.finrank_lt (fun h ↦ hne ((LieSubmodule.toSubmodule_inj _ _).mp
        (by rw [h, LieSubmodule.top_toSubmodule])))
    omega
  · exact (finrank_derivedSeries_one_eq_three_of_not_isSolvable hdim hsol).le
end FourDimCharZero
end DerivedBounds
end LieAlgebra

/-! ### 5. Gray's $4$-Dimensional Nearly-Kähler Vanishing Theorem -/

namespace TauCeti.AlmostComplexStructure

/-- **Gray's $4$-dimensional nearly-Kähler vanishing theorem**: on a $4$-dimensional real vector
space `(V, J)` with a `J`-invariant positive-definite symmetric bilinear form `g`, every
alternating, right `J`-antilinear, `g`-skew bilinear map `A : V →ₗ[ℝ] V →ₗ[ℝ] V` vanishes. -/
theorem eq_zero_of_nearlyKahler_finrank_four
    {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)
    (hdim : Module.finrank ℝ V = 4) {g : LinearMap.BilinForm ℝ V}
    (hgJ : ∀ x y, g (J x) (J y) = g x y) (hg_symm : ∀ x y, g x y = g y x)
    (hg_pos : ∀ x ≠ 0, 0 < g x x) {A : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hA_self : ∀ x, A x x = 0) (hA_anti : ∀ x y, A x (J y) = -J (A x y))
    (hA_skew : ∀ x y z, g (A x y) z = -g y (A x z)) : A = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hA_skew12 : ∀ x y, A y x = -A x y := fun x y ↦ by
    have h := hA_self (x + y)
    simp only [map_add, LinearMap.add_apply, hA_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hT12 : ∀ x y z, g (A y x) z = -g (A x y) z := fun x y z ↦ by
    rw [hA_skew12, map_neg, LinearMap.neg_apply]
  have hT23 : ∀ x y z, g (A x z) y = -g (A x y) z := fun x y z ↦ by
    rw [hA_skew x y z, hg_symm y (A x z)]; ring
  have hTd12 : ∀ x z, g (A x x) z = 0 := fun x z ↦ by rw [hA_self, map_zero, LinearMap.zero_apply]
  have hTd23 : ∀ x y, g (A x y) y = 0 := fun x y ↦ by linarith [hT23 x y y]
  have hTd13 : ∀ x y, g (A x y) x = 0 := fun x y ↦ by linarith [hT23 x y x, hTd12 x y]
  have hTJ23 : ∀ x y z, g (A x (J y)) z = g (A x y) (J z) := fun x y z ↦ by
    rw [hA_anti, map_neg, LinearMap.neg_apply, J.bilinForm_apply_left_eq_neg_apply_right hgJ,
      neg_neg]
  have hTp23 : ∀ x y, g (A x y) (J y) = 0 := fun x y ↦ by linarith [hTJ23 x y y, hT23 x (J y) y]
  have hTpJ23 : ∀ x y, g (A x (J y)) y = 0 := fun x y ↦ by rw [hTJ23, hTp23]
  have hTp12 : ∀ x z, g (A x (J x)) z = 0 := fun x z ↦ by
    linarith [hT23 x (J x) z, hT12 x z (J x), hTp23 z x]
  have hTpJ12 : ∀ x z, g (A (J x) x) z = 0 := fun x z ↦ by rw [hT12, hTp12, neg_zero]
  have hTp13 : ∀ x y, g (A x y) (J x) = 0 := fun x y ↦ by linarith [hT12 x y (J x), hTp23 y x]
  have hTpJ13 : ∀ x y, g (A (J x) y) x = 0 := fun x y ↦ by linarith [hT12 (J x) y x, hTpJ23 y x]
  obtain ⟨e₁, -, he₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show (⊤ : Submodule ℝ V) ≠ ⊥ by
    intro h; have := congrArg (fun p : Submodule ℝ V ↦ Module.finrank ℝ p) h; simp [hdim] at this)
  let W : Submodule ℝ V := Submodule.span ℝ ({e₁, J e₁} : Set V)
  have hJW : ∀ v ∈ W, J v ∈ W := fun v hv ↦ by
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hv
    exact Submodule.mem_span_pair.mpr ⟨-s, r, by
      rw [J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply]; module⟩
  have hWdim : Module.finrank ℝ W = 2 := by
    change Module.finrank ℝ (Submodule.span ℝ ({e₁, J e₁} : Set V)) = 2
    rw [← range_vec2, finrank_span_eq_card (J.linearIndependent_pair he₁), Fintype.card_fin]
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : V, e₂ ∉ W := by
    by_contra h; push Not at h
    have := congrArg (fun p : Submodule ℝ V ↦ Module.finrank ℝ p) (Submodule.eq_top_iff'.mpr h)
    simp [hWdim, hdim] at this
  let B := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_quad_of_jInvariant J hJW
      (Submodule.subset_span (Set.mem_insert e₁ _)) he₁ he₂) (by simp [hdim])
  have hT_basis : ∀ i j k : Fin 4, g (A (B i) (B j)) (B k) = 0 := fun i j k ↦ by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first
      | exact hTd12 _ _ | exact hTd23 _ _ | exact hTd13 _ _ | exact hTp23 _ _ | exact hTpJ23 _ _
      | exact hTp12 _ _ | exact hTpJ12 _ _ | exact hTp13 _ _ | exact hTpJ13 _ _
  have hT_zero : ∀ x y z : V, g (A x y) z = 0 := fun x y z ↦ by
    rw [← B.sum_repr x, ← B.sum_repr y, ← B.sum_repr z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ by rw [hT_basis k j i, mul_zero]))
  ext x y; by_contra hne0; linarith [hg_pos (A x y) hne0, hT_zero x y (A x y)]
end TauCeti.AlmostComplexStructure

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

namespace LieAlgebra
section Witnesses

/-- Tagged $4$-dimensional real vector space `Fin 4 → ℝ` carrying distinct Lie algebra models. -/
def Fin4Model (_ : Fin 3) : Type := Fin 4 → ℝ

namespace Fin4Model
variable {k : Fin 3}
instance : AddCommGroup (Fin4Model k) := inferInstanceAs (AddCommGroup (Fin 4 → ℝ))

instance : Module ℝ (Fin4Model k) := inferInstanceAs (Module ℝ (Fin 4 → ℝ))

/-- Coordinate constructor for `Fin4Model k`. -/
def vec (a b c d : ℝ) : Fin4Model k := ![a, b, c, d]

private lemma vec0 (a b c d : ℝ) : (vec a b c d : Fin4Model k) 0 = a := rfl

private lemma vec1 (a b c d : ℝ) : (vec a b c d : Fin4Model k) 1 = b := rfl

private lemma vec2 (a b c d : ℝ) : (vec a b c d : Fin4Model k) 2 = c := rfl

private lemma vec3 (a b c d : ℝ) : (vec a b c d : Fin4Model k) 3 = d := rfl

private lemma add_app (x y : Fin4Model k) (i : Fin 4) : (x + y) i = x i + y i := rfl

private lemma sub_app (x y : Fin4Model k) (i : Fin 4) : (x - y) i = x i - y i := rfl

private lemma neg_app (x : Fin4Model k) (i : Fin 4) : (-x) i = -x i := rfl

private lemma smul_app (r : ℝ) (x : Fin4Model k) (i : Fin 4) : (r • x) i = r * x i := rfl

private lemma zero_app (i : Fin 4) : (0 : Fin4Model k) i = 0 := rfl

/-- Standard almost complex structure on `Fin4Model k` pairing `(0, 1)` and `(2, 3)`. -/
def J (k : Fin 3) : AlmostComplexStructure (Fin4Model k) where
  toLinearMap :=
    { toFun := fun v ↦ vec (-v 1) (v 0) (-v 3) (v 2)
      map_add' := fun _ _ ↦ funext fun i ↦ by
        fin_cases i <;> simp [add_app, vec0, vec1, vec2, vec3] <;> ring
      map_smul' := fun _ _ ↦ funext fun i ↦ by
        fin_cases i <;> simp [smul_app, vec0, vec1, vec2, vec3] }
  square_neg := LinearMap.ext fun v ↦ funext fun i ↦ by
    let w : Fin4Model k := vec (-v 1) (v 0) (-v 3) (v 2)
    change (vec (-w 1) (w 0) (-w 3) (w 2) : Fin4Model k) i = (-v) i
    fin_cases i <;> simp [w, neg_app, vec0, vec1, vec2, vec3]

private lemma J_app (x : Fin4Model k) : J k x = vec (-x 1) (x 0) (-x 3) (x 2) := rfl

/-- `Fin4Model k` has dimension $4$. -/
theorem finrank_eq_four : Module.finrank ℝ (Fin4Model k) = 4 := Module.finrank_fin_fun ℝ
end Fin4Model

attribute [local simp] Fin4Model.vec0 Fin4Model.vec1 Fin4Model.vec2 Fin4Model.vec3
  Fin4Model.add_app Fin4Model.sub_app Fin4Model.neg_app Fin4Model.smul_app
  Fin4Model.zero_app Fin4Model.J_app

/-- Fundamental solvable $4$-dimensional model Lie algebra $\mathbb{R} \ltimes \mathbb{R}^3$. -/
abbrev ModelFundamental : Type := Fin4Model 0

/-- Non-fundamental non-solvable $4$-dimensional model Lie algebra
$\mathfrak{sl}_2(\mathbb{R}) \oplus \mathbb{R}$. -/
abbrev ModelNonFundamental : Type := Fin4Model 1

/-- Abelian $4$-dimensional model Lie algebra on `Fin 4 → ℝ` with zero bracket. -/
abbrev ModelAbelian : Type := Fin4Model 2

namespace ModelFundamental
open Fin4Model
instance : Bracket ModelFundamental ModelFundamental where
  bracket x y := vec 0 (x 0 * y 3 - y 0 * x 3)
    (x 0 * (y 1 - y 3) - y 0 * (x 1 - x 3)) (x 0 * y 2 - y 0 * x 2)

instance : LieRing ModelFundamental where
  add_lie _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_add _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_self _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket]
  leibniz_lie _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring

instance : LieAlgebra ℝ ModelFundamental where
  lie_smul _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring

/-- Standard almost complex structure on `ModelFundamental`. -/
abbrev J : AlmostComplexStructure ModelFundamental := Fin4Model.J 0

/-- Distinguished basis vector `e₀ = (1, 0, 0, 0)` of `ModelFundamental`. -/
def e0 : ModelFundamental := vec 1 0 0 0

/-- `e0` is a distinguished vector for `(ModelFundamental, J)`. -/
theorem isDistinguishedVector_e0 : IsDistinguishedVector J e0 := by
  have hNe0 : nijenhuis J e0 ⁅e0, J e0⁆ = e0 := by
    rw [nijenhuis_apply]; exact funext fun i ↦ by fin_cases i <;> simp [e0, Bracket.bracket]
  refine ⟨hNe0 ▸ nijenhuis_mem_torsionSubmodule J e0 ⁅e0, J e0⁆, fun h0 ↦ ?_, hNe0⟩
  have h := congrFun h0 0; simp [e0] at h

/-- `ModelFundamental.J` has non-degenerate torsion. -/
theorem hasNondegenerateTorsion_J : HasNondegenerateTorsion J :=
  isDistinguishedVector_e0.hasNondegenerateTorsion finrank_eq_four

/-- `ModelFundamental.J` has fundamental torsion. -/
theorem isFundamentalTorsion_J : IsFundamentalTorsion J := by
  rw [isFundamentalTorsion_iff, eq_top_iff]
  have he0V := isDistinguishedVector_e0.1; have hJe0V := apply_mem_torsionSubmodule J he0V
  have hT2 : ⁅e0, J e0⁆ ∈ torsionDerivedTwo J :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨e0, he0V, J e0, hJe0V, rfl⟩)
  have hJT3 : J ⁅e0, J e0⁆ ∈ torsionDerivedThree J := by
    rw [show J ⁅e0, J e0⁆ = ⁅e0, ⁅e0, J e0⁆⁆ from funext fun i ↦ by
      fin_cases i <;> simp [e0, Bracket.bracket]]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨e0, he0V, _, hT2, rfl⟩)
  let B := adaptedBasis finrank_eq_four isDistinguishedVector_e0
  rw [← B.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
  · change B 0 ∈ _; simp only [B, adaptedBasis_zero]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left he0V)
  · change B 1 ∈ _; simp only [B, adaptedBasis_one]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left hJe0V)
  · change B 2 ∈ _; simp only [B, adaptedBasis_two]
    exact Submodule.mem_sup_left hT2
  · change B 3 ∈ _; simp only [B, adaptedBasis_three]
    exact hJT3
end ModelFundamental

namespace ModelNonFundamental
open Fin4Model
instance : Bracket ModelNonFundamental ModelNonFundamental where
  bracket x y := vec (-(x 1 * y 2 - x 2 * y 1)) (x 2 * y 0 - x 0 * y 2) (x 0 * y 1 - x 1 * y 0) 0

instance : LieRing ModelNonFundamental where
  add_lie _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_add _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_self _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  leibniz_lie _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring

instance : LieAlgebra ℝ ModelNonFundamental where
  lie_smul _ _ _ := funext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring

/-- Standard almost complex structure on `ModelNonFundamental`. -/
abbrev J : AlmostComplexStructure ModelNonFundamental := Fin4Model.J 1

/-- Distinguished vector `x₀ = (1/2, 1/2, 0, 0)` of `(ModelNonFundamental, J)`. -/
noncomputable def x0 : ModelNonFundamental := vec (1 / 2) (1 / 2) 0 0

/-- `x0` is a distinguished vector for `(ModelNonFundamental, J)`. -/
theorem isDistinguishedVector_x0 : IsDistinguishedVector J x0 := by
  have hNx0 : nijenhuis J x0 ⁅x0, J x0⁆ = x0 := by
    rw [nijenhuis_apply]; exact funext fun i ↦ by
      fin_cases i <;> simp [x0, Bracket.bracket] <;> ring
  refine ⟨hNx0 ▸ nijenhuis_mem_torsionSubmodule J x0 ⁅x0, J x0⁆, fun h0 ↦ ?_, hNx0⟩
  have h := congrFun h0 0; simp [x0] at h

/-- `ModelNonFundamental.J` has non-degenerate torsion. -/
theorem hasNondegenerateTorsion_J : HasNondegenerateTorsion J :=
  isDistinguishedVector_x0.hasNondegenerateTorsion finrank_eq_four

/-- `ModelNonFundamental.J` is non-fundamental (its `torsionDerivedTwo` is `sl₂(ℝ)`). -/
theorem not_isFundamentalTorsion_J : ¬ IsFundamentalTorsion J := fun hfund ↦ by
  let H : Submodule ℝ ModelNonFundamental :=
    { carrier := {v | v 3 = 0}
      add_mem' := fun {a b} ha hb ↦
        show a 3 + b 3 = 0 by rw [show a 3 = 0 from ha, show b 3 = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {a} ha ↦
        show r * a 3 = 0 by rw [show a 3 = 0 from ha, mul_zero] }
  have hbrH : ∀ a b : ModelNonFundamental, ⁅a, b⁆ ∈ H := fun a b ↦ by
    change ⁅a, b⁆ 3 = 0; simp [Bracket.bracket]
  have hVH : torsionSubmodule J ≤ H := by
    rw [← span_pair_eq_torsionSubmodule J finrank_eq_four hasNondegenerateTorsion_J.2.1
      isDistinguishedVector_x0.1 isDistinguishedVector_x0.2.1, Submodule.span_le]
    rintro v (rfl | rfl) <;> [change x0 3 = 0; change (J x0) 3 = 0] <;> simp [x0]
  have hV3H : torsionDerivedThree J ≤ H := sup_le
    (sup_le hVH (Submodule.span_le.mpr fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ hbrH _ _))
    (Submodule.span_le.mpr fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ hbrH _ _)
  have hmem : (vec 0 0 0 1 : ModelNonFundamental) ∈ H :=
    hV3H (isFundamentalTorsion_iff.mp hfund ▸ Submodule.mem_top)
  change (vec 0 0 0 1 : ModelNonFundamental) 3 = 0 at hmem; simp at hmem
end ModelNonFundamental

namespace ModelAbelian
instance : Bracket ModelAbelian ModelAbelian := ⟨fun _ _ ↦ 0⟩

instance : LieRing ModelAbelian where
  add_lie _ _ _ := by simp [Bracket.bracket]
  lie_add _ _ _ := by simp [Bracket.bracket]
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp [Bracket.bracket]

instance : LieAlgebra ℝ ModelAbelian where
  lie_smul _ _ _ := by simp [Bracket.bracket]

/-- Standard almost complex structure on `ModelAbelian`. -/
abbrev J : AlmostComplexStructure ModelAbelian := Fin4Model.J 2

/-- `ModelAbelian.J` fails `HasNondegenerateTorsion` because its Nijenhuis torsion vanishes. -/
theorem not_hasNondegenerateTorsion_J : ¬ HasNondegenerateTorsion J := fun hJ ↦
  hJ.2.1 (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    rw [nijenhuis_apply]; simp [Bracket.bracket])
end ModelAbelian

/-- Positive and negative nontrivial witnesses for `HasNondegenerateTorsion`,
`IsFundamentalTorsion`, and `IsDistinguishedVector` on $4$-dimensional real Lie algebras. -/
theorem nondegenerateTorsionWitness :
    HasNondegenerateTorsion ModelFundamental.J ∧ IsFundamentalTorsion ModelFundamental.J ∧
      IsDistinguishedVector ModelFundamental.J ModelFundamental.e0 ∧
      HasNondegenerateTorsion ModelNonFundamental.J ∧ ¬ IsFundamentalTorsion ModelNonFundamental.J ∧
      IsDistinguishedVector ModelNonFundamental.J ModelNonFundamental.x0 ∧
      ¬ HasNondegenerateTorsion ModelAbelian.J :=
  ⟨ModelFundamental.hasNondegenerateTorsion_J, ModelFundamental.isFundamentalTorsion_J,
   ModelFundamental.isDistinguishedVector_e0, ModelNonFundamental.hasNondegenerateTorsion_J,
   ModelNonFundamental.not_isFundamentalTorsion_J, ModelNonFundamental.isDistinguishedVector_x0,
   ModelAbelian.not_hasNondegenerateTorsion_J⟩
end Witnesses
end LieAlgebra
