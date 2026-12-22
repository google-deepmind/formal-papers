module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vertex Cover Programs, Sparse Bases, and the Chromatic Gap

Integer and linear vertex-cover formulations of graph coloring and fractional graph coloring over
independent sets, equivalence with $\chi(G)$ and $\chi_f(G)$, existence of sparse optimal
fractional colorings via rank-nullity, and Lovász's logarithmic integrality gap theorem.

## Main declarations

- **Vertex-weight sum identity**: `PaperLib.SimpleGraph.vertexWeight_eq_sum_indepSets_filter`.
- **Vertex-cover integer program `(VCIP)`**: `PaperLib.SimpleGraph.IsVCIPFeasible`,
  `PaperLib.SimpleGraph.isVCIPFeasible_def`, `PaperLib.SimpleGraph.IsVCIPFeasible.one_le_sum`,
  `PaperLib.SimpleGraph.IsVCIPFeasible.zero_or_one`, `PaperLib.SimpleGraph.IsVCIPFeasible.nonneg`,
  `PaperLib.SimpleGraph.isVCIPFeasible_zero`, `PaperLib.SimpleGraph.vcipOptVal`,
  `PaperLib.SimpleGraph.vcipOptVal_def`,
  `PaperLib.SimpleGraph.vcipOptVal_eq_chromaticNumber_toNat`,
  `PaperLib.SimpleGraph.natCast_vcipOptVal_eq_chromaticNumber`,
  `PaperLib.SimpleGraph.exists_optimal_vcip`, `PaperLib.SimpleGraph.vcipOptVal_of_isEmpty`,
  `PaperLib.SimpleGraph.vcipOptVal_bot_of_nonempty`, `PaperLib.SimpleGraph.vcipOptVal_top`.
- **Vertex-cover linear program `(VCLP)` and sparse basis**: `PaperLib.SimpleGraph.IsVCLPFeasible`,
  `PaperLib.SimpleGraph.isVCLPFeasible_def`,
  `PaperLib.SimpleGraph.IsVCLPFeasible.one_le_vertexWeight`,
  `PaperLib.SimpleGraph.IsVCLPFeasible.nonneg`, `PaperLib.SimpleGraph.IsVCLPFeasible.le_one`,
  `PaperLib.SimpleGraph.IsVCLPFeasible.isFractionalColoring`,
  `PaperLib.SimpleGraph.isVCLPFeasible_singletonWeight`,
  `PaperLib.SimpleGraph.isVCLPFeasible_zero`, `PaperLib.SimpleGraph.vclpOptVal`,
  `PaperLib.SimpleGraph.vclpOptVal_def`,
  `PaperLib.SimpleGraph.vclpOptVal_eq_fractionalChromaticNumber`,
  `PaperLib.SimpleGraph.exists_optimal_vclp`, `PaperLib.SimpleGraph.exists_sparse_optimal_vclp`,
  `PaperLib.SimpleGraph.vclpOptVal_of_isEmpty`,
  `PaperLib.SimpleGraph.vclpOptVal_bot_of_nonempty`, `PaperLib.SimpleGraph.vclpOptVal_top`.
- **Lovász logarithmic integrality gap**:
  `PaperLib.SimpleGraph.chromaticNumber_toNat_le_one_add_log_mul_fractionalChromaticNumber`,
  `PaperLib.SimpleGraph.chromaticNumber_toNat_le_one_add_inv_log_two_mul`,
  `PaperLib.SimpleGraph.exists_chromaticNumber_le_log_mul_fractionalChromaticNumber`.
- **Nontrivial witnesses**: `PaperLib.SimpleGraph.vclpOptVal_cycleGraph_five`,
  `PaperLib.SimpleGraph.vcipOptVal_cycleGraph_five`,
  `PaperLib.SimpleGraph.vclpOptVal_lt_vcipOptVal_cycleGraph_five`,
  `PaperLib.SimpleGraph.exists_isVCIPFeasible_and_not_cycleGraph_five`,
  `PaperLib.SimpleGraph.exists_isVCLPFeasible_and_not_cycleGraph_five`,
  `PaperLib.SimpleGraph.vcipOptVal_top_fin_two`, `PaperLib.SimpleGraph.vclpOptVal_top_fin_two`,
  `PaperLib.SimpleGraph.exists_isFractionalColoring_not_isVCLPFeasible_top_fin_two`,
  `PaperLib.SimpleGraph.exists_isVCIPFeasible_and_not_top_fin_two`.

## References

- L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. **13**
  (1975), 383–390, DOI: `10.1016/0012-365x(75)90058-8`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1993, DOI: `10.1007/978-3-642-78240-4`.
- W.-J. van Hoeve, *Graph coloring with decision diagrams*, Math. Program. **192** (2021),
  631–674, DOI: `10.1007/s10107-021-01662-x`.
* Timo Brand, Stephan Held, *Fractional Chromatic Numbers from Exact Decision Diagrams*,
  arXiv:2411.03003 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex Weight Identity and Vertex Cover Integer Program `(VCIP)` -/

section VCIP

variable {V : Type*} [Fintype V]

/-- The vertex weight of `γ` at `v` equals the sum of `γ S` over all independent sets `S` of `G`
containing `v`. -/
theorem vertexWeight_eq_sum_indepSets_filter [DecidableEq V] (G : SimpleGraph V)
    (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v = ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), γ S := by
  rw [G.vertexWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp [mem_indepSets_iff]

private lemma sum_vertexWeight_eq_sum_indepSets_mul_card [DecidableEq V] (G : SimpleGraph V)
    (γ : Finset V → ℝ) (U : Finset V) :
    ∑ v ∈ U, G.vertexWeight γ v = ∑ S ∈ G.indepSets, γ S * ((S ∩ U).card : ℝ) := by
  calc
    ∑ v ∈ U, G.vertexWeight γ v
        = ∑ v ∈ U, ∑ S ∈ G.indepSets, if v ∈ S then γ S else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [vertexWeight_eq_sum_indepSets_filter, Finset.sum_filter]
    _ = ∑ S ∈ G.indepSets, ∑ v ∈ U, if v ∈ S then γ S else 0 := Finset.sum_comm
    _ = ∑ S ∈ G.indepSets, γ S * ((S ∩ U).card : ℝ) :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hfilter : U.filter (fun v ↦ v ∈ S) = S ∩ U := by
              ext v
              simp [Finset.mem_inter, and_comm]
            rw [hfilter]

/-- Feasibility predicate for the vertex-cover integer program `(VCIP)` on a finite simple graph
`G`: `z` assigns `0` or `1` to every independent set of `G`, and every vertex `v` is covered by
independent sets with total weight at least `1`. -/
def IsVCIPFeasible [DecidableEq V] (G : SimpleGraph V) (z : Finset V → ℤ) : Prop :=
  (∀ v : V, 1 ≤ ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z S) ∧
    (∀ S ∈ G.indepSets, z S = 0 ∨ z S = 1)

/-- Definitional characterization of `PaperLib.SimpleGraph.IsVCIPFeasible`. -/
theorem isVCIPFeasible_def [DecidableEq V] (G : SimpleGraph V) (z : Finset V → ℤ) :
    IsVCIPFeasible G z ↔
      (∀ v : V, 1 ≤ ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z S) ∧
        (∀ S ∈ G.indepSets, z S = 0 ∨ z S = 1) :=
  Iff.rfl

/-- Every vertex is covered with integer weight at least `1` in a `(VCIP)`-feasible vector. -/
theorem IsVCIPFeasible.one_le_sum [DecidableEq V] {G : SimpleGraph V} {z : Finset V → ℤ}
    (hz : IsVCIPFeasible G z) (v : V) :
    1 ≤ ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z S :=
  hz.1 v

/-- Every independent set receives weight `0` or `1` in a `(VCIP)`-feasible vector. -/
theorem IsVCIPFeasible.zero_or_one [DecidableEq V] {G : SimpleGraph V} {z : Finset V → ℤ}
    (hz : IsVCIPFeasible G z) {S : Finset V} (hS : S ∈ G.indepSets) :
    z S = 0 ∨ z S = 1 :=
  hz.2 S hS

/-- Every independent set receives nonnegative integer weight in a `(VCIP)`-feasible vector. -/
theorem IsVCIPFeasible.nonneg [DecidableEq V] {G : SimpleGraph V} {z : Finset V → ℤ}
    (hz : IsVCIPFeasible G z) {S : Finset V} (hS : S ∈ G.indepSets) :
    0 ≤ z S := by
  rcases hz.zero_or_one hS with h0 | h1 <;> omega

/-- The optimal value of the vertex-cover integer program `(VCIP)` on a finite simple graph `G`. -/
noncomputable def vcipOptVal [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ z : Finset V → ℤ, IsVCIPFeasible G z ∧ ∑ S ∈ G.indepSets, z S = (k : ℤ)}

/-- Definitional characterization of `PaperLib.SimpleGraph.vcipOptVal`. -/
theorem vcipOptVal_def [DecidableEq V] (G : SimpleGraph V) :
    vcipOptVal G =
      sInf {k : ℕ | ∃ z : Finset V → ℤ, IsVCIPFeasible G z ∧ ∑ S ∈ G.indepSets, z S = (k : ℤ)} := by
  rw [vcipOptVal]

private lemma chromaticNumber_toNat_le_of_isVCIPFeasible [DecidableEq V] {G : SimpleGraph V}
    {z : Finset V → ℤ} (hz : IsVCIPFeasible G z) {m : ℕ}
    (hsum : ∑ S ∈ G.indepSets, z S = (m : ℤ)) :
    G.chromaticNumber.toNat ≤ m := by
  classical
  let F : Finset (Finset V) := G.indepSets.filter (fun S ↦ z S = 1)
  have hF_card : F.card = m := by
    have hsum_F : ∑ S ∈ G.indepSets, z S = (F.card : ℤ) := by
      have hzero_rest : ∑ S ∈ G.indepSets.filter (fun S ↦ ¬ (z S = 1)), z S = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        rw [Finset.mem_filter] at hS
        exact (hz.zero_or_one hS.1).resolve_right hS.2
      calc
        ∑ S ∈ G.indepSets, z S
            = ∑ S ∈ F, z S + ∑ S ∈ G.indepSets.filter (fun S ↦ ¬ (z S = 1)), z S :=
              (Finset.sum_filter_add_sum_filter_not G.indepSets (fun S ↦ z S = 1) z).symm
        _ = ∑ _S ∈ F, (1 : ℤ) + 0 := by
              rw [hzero_rest]
              congr 1
              exact Finset.sum_congr rfl fun S hS ↦ (Finset.mem_filter.mp hS).2
        _ = (F.card : ℤ) := by simp
    exact_mod_cast hsum_F.symm.trans hsum
  have hcov : ∀ v : V, ∃ S ∈ F, v ∈ S := by
    intro v
    by_contra hnot
    push Not at hnot
    have hzero : ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z S = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Finset.mem_filter] at hS
      have hne1 : z S ≠ 1 := fun h1 ↦ hnot S (Finset.mem_filter.mpr ⟨hS.1, h1⟩) hS.2
      exact (hz.zero_or_one hS.1).resolve_right hne1
    have hle := hz.one_le_sum v
    omega
  let C : G.Coloring F :=
    Coloring.mk (fun v ↦ ⟨Classical.choose (hcov v), (Classical.choose_spec (hcov v)).1⟩)
      fun {u v} hadj hEq ↦ by
        have hu_spec := Classical.choose_spec (hcov u)
        have hv_spec := Classical.choose_spec (hcov v)
        have hS_eq : Classical.choose (hcov u) = Classical.choose (hcov v) :=
          congrArg Subtype.val hEq
        have hind : G.IsIndepSet ((Classical.choose (hcov u) : Finset V) : Set V) :=
          mem_indepSets_iff.mp (Finset.mem_filter.mp hu_spec.1).1
        exact hind hu_spec.2 (hS_eq ▸ hv_spec.2) hadj.ne hadj
  have hcol : G.Colorable m := by
    simpa [Fintype.card_coe, hF_card] using C.colorable
  have hle_enat : G.chromaticNumber ≤ (m : ℕ∞) := chromaticNumber_le_iff_colorable.mpr hcol
  exact ENat.toNat_le_of_le_natCast hle_enat

private lemma exists_isVCIPFeasible_le_chromaticNumber_toNat [DecidableEq V] (G : SimpleGraph V) :
    ∃ z : Finset V → ℤ, IsVCIPFeasible G z ∧
      ∃ m : ℕ, ∑ S ∈ G.indepSets, z S = (m : ℤ) ∧ m ≤ G.chromaticNumber.toNat := by
  classical
  let k : ℕ := G.chromaticNumber.toNat
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  let z : Finset V → ℤ := fun S ↦ if C.integralWeight S = 1 then 1 else 0
  have hz_cast : ∀ S ∈ G.indepSets, (z S : ℝ) = C.integralWeight S := fun S hS ↦ by
    rcases C.isIntegralColoring_integralWeight.zero_or_one hS with h | h <;> simp [z, h]
  have hz_feas : IsVCIPFeasible G z := by
    refine ⟨fun v ↦ ?_, fun S _ ↦ by dsimp [z]; split_ifs <;> simp⟩
    have hv_real : ((∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z S : ℤ) : ℝ) = 1 := by
      push_cast
      rw [Finset.sum_congr rfl fun S hS ↦ hz_cast S (Finset.mem_filter.mp hS).1,
        ← vertexWeight_eq_sum_indepSets_filter, C.vertexWeight_integralWeight]
    exact_mod_cast hv_real.ge
  let m : ℕ := (∑ S ∈ G.indepSets, z S).toNat
  have hm_eq : ∑ S ∈ G.indepSets, z S = (m : ℤ) :=
    (Int.toNat_of_nonneg (Finset.sum_nonneg fun _ ↦ hz_feas.nonneg)).symm
  have hm_le : m ≤ k := by
    have hm_real : (m : ℝ) ≤ (k : ℝ) := by
      calc
        (m : ℝ) = ((∑ S ∈ G.indepSets, z S : ℤ) : ℝ) := by rw [hm_eq, Int.cast_natCast]
        _ = ∑ S ∈ G.indepSets, (z S : ℝ) := by push_cast; rfl
        _ = G.totalWeight C.integralWeight := by
              rw [G.totalWeight_def]
              exact Finset.sum_congr rfl fun S hS ↦ hz_cast S hS
        _ ≤ (k : ℝ) := by simpa using C.totalWeight_integralWeight_le
    exact_mod_cast hm_real
  exact ⟨z, hz_feas, m, hm_eq, hm_le⟩

/-- The optimal value of `(VCIP)` on a finite simple graph `G` equals the `ℕ`-valued chromatic
number `G.chromaticNumber.toNat`. -/
theorem vcipOptVal_eq_chromaticNumber_toNat [DecidableEq V] (G : SimpleGraph V) :
    vcipOptVal G = G.chromaticNumber.toNat := by
  obtain ⟨z, hz_feas, m, hm_eq, hm_le⟩ := exists_isVCIPFeasible_le_chromaticNumber_toNat G
  have hmem :
      m ∈ {k : ℕ | ∃ z : Finset V → ℤ, IsVCIPFeasible G z ∧ ∑ S ∈ G.indepSets, z S = (k : ℤ)} :=
    ⟨z, hz_feas, hm_eq⟩
  have hle : vcipOptVal G ≤ G.chromaticNumber.toNat := (Nat.sInf_le hmem).trans hm_le
  obtain ⟨z_opt, hz_opt, hsum_opt⟩ := Nat.sInf_mem ⟨m, hmem⟩
  have hge : G.chromaticNumber.toNat ≤ vcipOptVal G :=
    chromaticNumber_toNat_le_of_isVCIPFeasible hz_opt hsum_opt
  exact le_antisymm hle hge

/-- Casting `vcipOptVal G` to `ℕ∞` recovers the chromatic number `G.chromaticNumber`. -/
theorem natCast_vcipOptVal_eq_chromaticNumber [DecidableEq V] (G : SimpleGraph V) :
    (vcipOptVal G : ℕ∞) = G.chromaticNumber := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  rw [vcipOptVal_eq_chromaticNumber_toNat, ENat.natCast_toNat hne]

/-- Every finite simple graph admits a `(VCIP)`-feasible integral vector attaining
`vcipOptVal G`. -/
theorem exists_optimal_vcip [DecidableEq V] (G : SimpleGraph V) :
    ∃ z : Finset V → ℤ, IsVCIPFeasible G z ∧ ∑ S ∈ G.indepSets, z S = (vcipOptVal G : ℤ) := by
  obtain ⟨z, hz_feas, m, hm_eq, _⟩ := exists_isVCIPFeasible_le_chromaticNumber_toNat G
  have hne : {k : ℕ | ∃ z : Finset V → ℤ,
      IsVCIPFeasible G z ∧ ∑ S ∈ G.indepSets, z S = (k : ℤ)}.Nonempty :=
    ⟨m, z, hz_feas, hm_eq⟩
  exact Nat.sInf_mem hne

/-- The identically zero vector is not `(VCIP)`-feasible on any graph with at least one vertex. -/
@[simp]
theorem isVCIPFeasible_zero [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    ¬ IsVCIPFeasible G 0 := by
  intro h0
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := h0.one_le_sum v
  simp at hv

/-- The `(VCIP)` optimal value of any graph on an empty vertex type is `0`. -/
@[simp, grind =]
theorem vcipOptVal_of_isEmpty [DecidableEq V] [IsEmpty V] (G : SimpleGraph V) :
    vcipOptVal G = 0 := by
  rw [vcipOptVal_eq_chromaticNumber_toNat, chromaticNumber_eq_zero_of_isEmpty]
  rfl

/-- The `(VCIP)` optimal value of the edgeless graph on a nonempty finite vertex type is `1`. -/
@[simp, grind =]
theorem vcipOptVal_bot_of_nonempty [DecidableEq V] [Nonempty V] :
    vcipOptVal (⊥ : SimpleGraph V) = 1 := by
  rw [vcipOptVal_eq_chromaticNumber_toNat, chromaticNumber_bot]
  rfl

/-- The `(VCIP)` optimal value of the complete graph on `V` equals `Fintype.card V`. -/
@[simp, grind =]
theorem vcipOptVal_top [DecidableEq V] :
    vcipOptVal (⊤ : SimpleGraph V) = Fintype.card V := by
  rw [vcipOptVal_eq_chromaticNumber_toNat, chromaticNumber_top]
  simp

end VCIP

/-! ### 2. Vertex Cover Linear Program `(VCLP)` and Sparse Optimal Basis -/

section VCLP

variable {V : Type*} [Fintype V]

/-- Feasibility predicate for the vertex-cover linear program `(VCLP)` on a finite simple graph
`G`: `z` assigns values in `[0, 1]` to every independent set of `G`, and every vertex `v` receives
vertex weight at least `1`. -/
def IsVCLPFeasible (G : SimpleGraph V) (z : Finset V → ℝ) : Prop :=
  (∀ v : V, 1 ≤ G.vertexWeight z v) ∧ (∀ S ∈ G.indepSets, 0 ≤ z S ∧ z S ≤ 1)

/-- Definitional characterization of `PaperLib.SimpleGraph.IsVCLPFeasible`. -/
theorem isVCLPFeasible_def (G : SimpleGraph V) (z : Finset V → ℝ) :
    IsVCLPFeasible G z ↔
      (∀ v : V, 1 ≤ G.vertexWeight z v) ∧ (∀ S ∈ G.indepSets, 0 ≤ z S ∧ z S ≤ 1) :=
  Iff.rfl

/-- Every vertex receives weight at least `1` in a `(VCLP)`-feasible vector. -/
theorem IsVCLPFeasible.one_le_vertexWeight {G : SimpleGraph V} {z : Finset V → ℝ}
    (hz : IsVCLPFeasible G z) (v : V) : 1 ≤ G.vertexWeight z v :=
  hz.1 v

/-- Every independent set receives nonnegative weight in a `(VCLP)`-feasible vector. -/
theorem IsVCLPFeasible.nonneg {G : SimpleGraph V} {z : Finset V → ℝ}
    (hz : IsVCLPFeasible G z) {S : Finset V} (hS : S ∈ G.indepSets) : 0 ≤ z S :=
  (hz.2 S hS).1

/-- Every independent set receives weight at most `1` in a `(VCLP)`-feasible vector. -/
theorem IsVCLPFeasible.le_one {G : SimpleGraph V} {z : Finset V → ℝ}
    (hz : IsVCLPFeasible G z) {S : Finset V} (hS : S ∈ G.indepSets) : z S ≤ 1 :=
  (hz.2 S hS).2

/-- Every `(VCLP)`-feasible vector is a fractional coloring of `G`. -/
theorem IsVCLPFeasible.isFractionalColoring {G : SimpleGraph V} {z : Finset V → ℝ}
    (hz : IsVCLPFeasible G z) : G.IsFractionalColoring z :=
  ⟨fun _ ↦ hz.nonneg, hz.one_le_vertexWeight⟩

/-- The optimal value of the vertex-cover linear program `(VCLP)` on a finite simple graph `G`. -/
noncomputable def vclpOptVal (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧ G.totalWeight z = w}

/-- Definitional characterization of `PaperLib.SimpleGraph.vclpOptVal`. -/
theorem vclpOptVal_def (G : SimpleGraph V) :
    vclpOptVal G =
      sInf {w : ℝ | ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧ G.totalWeight z = w} := by
  rw [vclpOptVal]

private lemma isVCLPFeasible_clamp {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) :
    IsVCLPFeasible G (fun S ↦ min (γ S) 1) ∧
      G.totalWeight (fun S ↦ min (γ S) 1) ≤ G.totalWeight γ := by
  classical
  let z : Finset V → ℝ := fun S ↦ min (γ S) 1
  have hz_bounds : ∀ S ∈ G.indepSets, 0 ≤ z S ∧ z S ≤ 1 := fun S hS ↦
    ⟨le_min (hγ.nonneg hS) zero_le_one, min_le_right _ _⟩
  have hz_vw : ∀ v : V, 1 ≤ G.vertexWeight z v := by
    intro v
    rw [vertexWeight_eq_sum_indepSets_filter]
    by_cases hex : ∃ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), 1 ≤ γ S
    · obtain ⟨S₀, hS₀, h1⟩ := hex
      have hmin1 : z S₀ = 1 := min_eq_right h1
      have hle := Finset.single_le_sum
        (fun S hS ↦ (hz_bounds S (Finset.mem_filter.mp hS).1).1) hS₀
      linarith
    · push Not at hex
      have hsum_eq :
          ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z S = G.vertexWeight γ v := by
        rw [vertexWeight_eq_sum_indepSets_filter]
        exact Finset.sum_congr rfl fun S hS ↦ min_eq_left (hex S hS).le
      rw [hsum_eq]
      exact hγ.one_le_vertexWeight v
  have htot : G.totalWeight z ≤ G.totalWeight γ := by
    rw [G.totalWeight_def, G.totalWeight_def]
    exact Finset.sum_le_sum fun S _ ↦ min_le_left (γ S) 1
  exact ⟨⟨hz_vw, hz_bounds⟩, htot⟩

private lemma bddBelow_vclp_weights (G : SimpleGraph V) :
    BddBelow {w : ℝ | ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧ G.totalWeight z = w} := by
  refine ⟨0, ?_⟩
  rintro w ⟨z, hz, rfl⟩
  exact hz.isFractionalColoring.totalWeight_nonneg

/-- The optimal value of `(VCLP)` on a finite simple graph `G` equals the fractional chromatic
number `G.fractionalChromaticNumber`. -/
theorem vclpOptVal_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    vclpOptVal G = G.fractionalChromaticNumber := by
  obtain ⟨γ, hγ, hγ_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  obtain ⟨hz_feas, hz_tot⟩ := isVCLPFeasible_clamp hγ
  have hle1 : vclpOptVal G ≤ G.fractionalChromaticNumber :=
    (csInf_le (bddBelow_vclp_weights G) ⟨_, hz_feas, rfl⟩).trans (hz_tot.trans_eq hγ_tot)
  have hle2 : G.fractionalChromaticNumber ≤ vclpOptVal G := by
    refine le_csInf ⟨G.totalWeight _, _, hz_feas, rfl⟩ ?_
    rintro w ⟨z, hz, rfl⟩
    exact fractionalChromaticNumber_le_totalWeight hz.isFractionalColoring
  exact le_antisymm hle1 hle2

/-- Every finite simple graph admits a `(VCLP)`-feasible vector attaining `vclpOptVal G`. -/
theorem exists_optimal_vclp (G : SimpleGraph V) :
    ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧ G.totalWeight z = vclpOptVal G := by
  obtain ⟨γ, hγ, hγ_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  obtain ⟨hz_feas, hz_tot⟩ := isVCLPFeasible_clamp hγ
  refine ⟨_, hz_feas, le_antisymm (hz_tot.trans_eq (hγ_tot.trans
    (vclpOptVal_eq_fractionalChromaticNumber G).symm)) ?_⟩
  exact csInf_le (bddBelow_vclp_weights G) ⟨_, hz_feas, rfl⟩

private lemma exists_ker_nonpos_sum [DecidableEq V]
    (M : Finset (Finset V)) (hlt : Fintype.card V < M.card) :
    ∃ d : M → ℝ, d ≠ 0 ∧ (∀ v : V, (∑ S : M, if v ∈ S.val then d S else 0) = 0) ∧
      ∑ S : M, d S ≤ 0 := by
  let Φ : (M → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun d v ↦ ∑ S : M, if v ∈ S.val then d S else 0
      map_add' := fun d₁ d₂ ↦ by
        ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
      map_smul' := fun c d ↦ by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp }
  have hfinrank : Module.finrank ℝ (V → ℝ) < Module.finrank ℝ (M → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe]; exact hlt
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have h1 := Φ.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (V → ℝ) :=
      (LinearMap.range Φ).finrank_le
    omega
  obtain ⟨d₀, hd₀_ker, hd₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hker_pos)
  rw [LinearMap.mem_ker] at hd₀_ker
  rcases le_total (∑ S : M, d₀ S) 0 with hle | hge
  · exact ⟨d₀, hd₀_ne, fun v ↦ congrFun hd₀_ker v, hle⟩
  · have hneg : Φ (-d₀) = 0 := by rw [map_neg, hd₀_ker, neg_zero]
    exact ⟨-d₀, neg_ne_zero.mpr hd₀_ne, fun v ↦ congrFun hneg v, by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_nonpos]; exact hge⟩

private lemma exists_sparse_optimal_fractionalColoring_aux (G : SimpleGraph V) :
    ∀ m : ℕ, ∀ z : Finset V → ℝ, G.IsFractionalColoring z →
      G.totalWeight z = G.fractionalChromaticNumber →
      (G.indepSets.filter fun S ↦ 0 < z S).card ≤ m →
      ∃ z' : Finset V → ℝ, G.IsFractionalColoring z' ∧
        G.totalWeight z' = G.fractionalChromaticNumber ∧
        (G.indepSets.filter fun S ↦ 0 < z' S).card ≤ Fintype.card V := by
  classical
  intro m
  induction m with
  | zero => exact fun z hz htot hcard ↦ ⟨z, hz, htot, hcard.trans (Nat.zero_le _)⟩
  | succ m ih =>
    intro z hz htot hcard
    let M : Finset (Finset V) := G.indepSets.filter (fun S ↦ 0 < z S)
    by_cases hleV : M.card ≤ Fintype.card V
    · exact ⟨z, hz, htot, hleV⟩
    · obtain ⟨d, hd_ne, hd_ker, hd_sum⟩ := exists_ker_nonpos_sum M (Nat.lt_of_not_ge hleV)
      have hex_neg : ∃ S : M, d S < 0 := by
        by_contra hnot; push Not at hnot
        exact hd_ne (funext fun S ↦ (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦ hnot T).mp
          (le_antisymm hd_sum (Finset.sum_nonneg fun T _ ↦ hnot T)) S (Finset.mem_univ S))
      let negM : Finset M := Finset.univ.filter (fun S : M ↦ d S < 0)
      obtain ⟨S_neg, hS_neg⟩ := hex_neg
      have hnegM_ne : negM.Nonempty := ⟨S_neg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_neg⟩⟩
      let ratios : Finset ℝ := negM.image (fun S : M ↦ z S.val / (-d S))
      have hratios_ne : ratios.Nonempty := hnegM_ne.image _
      let t : ℝ := ratios.min' hratios_ne
      obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hratios_ne)
      have hdS₀_neg : d S₀ < 0 := (Finset.mem_filter.mp hS₀_mem).2
      have hzS₀_pos : 0 < z S₀.val := (Finset.mem_filter.mp S₀.property).2
      have ht_pos : 0 < t := by
        rw [show t = z S₀.val / (-d S₀) from hS₀_eq.symm]
        exact div_pos hzS₀_pos (neg_pos.mpr hdS₀_neg)
      let z' : Finset V → ℝ := fun S ↦ if hS : S ∈ M then z S + t * d ⟨S, hS⟩ else 0
      have hz'_eq : ∀ S ∈ G.indepSets, z' S = z S + if hS : S ∈ M then t * d ⟨S, hS⟩ else 0 := by
        intro S hS
        by_cases hSM : S ∈ M
        · simp [z', hSM]
        · have hz0 : z S = 0 :=
            le_antisymm (le_of_not_gt fun hp ↦ hSM (Finset.mem_filter.mpr ⟨hS, hp⟩))
              (hz.nonneg hS)
          simp [z', hSM, hz0]
      have hz'_nonneg : ∀ S ∈ G.indepSets, 0 ≤ z' S := by
        intro S _
        by_cases hSM : S ∈ M
        · change 0 ≤ (if hS : S ∈ M then z S + t * d ⟨S, hS⟩ else 0)
          rw [dite_eq_left hSM]
          have hzS_pos : 0 < z S := (Finset.mem_filter.mp hSM).2
          by_cases hd_nonneg : 0 ≤ d ⟨S, hSM⟩
          · exact add_nonneg hzS_pos.le (mul_nonneg ht_pos.le hd_nonneg)
          · have hd_lt : d ⟨S, hSM⟩ < 0 := lt_of_not_ge hd_nonneg
            have ht_le : t ≤ z S / (-d ⟨S, hSM⟩) := Finset.min'_le ratios _
              (Finset.mem_image.mpr ⟨⟨S, hSM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_lt⟩,
                rfl⟩)
            have hmul := (le_div_iff₀ (neg_pos.mpr hd_lt)).mp ht_le
            linarith
        · simp [z', hSM]
      have hz'_vw : ∀ v : V, 1 ≤ G.vertexWeight z' v := by
        intro v
        rw [vertexWeight_eq_sum_indepSets_filter]
        have hsum_split :
            ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), z' S =
              G.vertexWeight z v +
                ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S),
                  (if hS : S ∈ M then t * d ⟨S, hS⟩ else 0) := by
          rw [vertexWeight_eq_sum_indepSets_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S hS ↦ hz'_eq S (Finset.mem_filter.mp hS).1
        have hker_sum :
            ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S),
              (if hS : S ∈ M then t * d ⟨S, hS⟩ else 0) = 0 := by
          have h1 :
              ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S),
                (if hS : S ∈ M then t * d ⟨S, hS⟩ else 0) =
                ∑ S ∈ M, if v ∈ S then (if hS : S ∈ M then t * d ⟨S, hS⟩ else 0) else 0 := by
            rw [Finset.sum_filter]
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot ↦ ?_).symm
            by_cases hv : v ∈ S
            · simp only [hv, ↓reduceIte]; exact dite_eq_right hnot
            · simp only [hv, ↓reduceIte]
          have h2 :
              ∑ S ∈ M, (if v ∈ S then (if hS : S ∈ M then t * d ⟨S, hS⟩ else 0) else 0) =
                t * ∑ S : M, if v ∈ S.val then d S else 0 := by
            rw [← Finset.sum_coe_sort M, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            by_cases hv : v ∈ S.val <;> simp [hv]
          rw [h1, h2, hd_ker v, mul_zero]
        rw [hsum_split, hker_sum, add_zero]
        exact hz.one_le_vertexWeight v
      have hz'_fc : G.IsFractionalColoring z' := ⟨hz'_nonneg, hz'_vw⟩
      have hz'_tot : G.totalWeight z' = G.fractionalChromaticNumber := by
        have htot_le : G.totalWeight z' ≤ G.totalWeight z := by
          rw [G.totalWeight_def, G.totalWeight_def]
          have hsum_eq :
              ∑ S ∈ G.indepSets, z' S =
                ∑ S ∈ G.indepSets, z S +
                  ∑ S ∈ G.indepSets, if hS : S ∈ M then t * d ⟨S, hS⟩ else 0 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun S hS ↦ hz'_eq S hS
          have hpert :
              ∑ S ∈ G.indepSets, (if hS : S ∈ M then t * d ⟨S, hS⟩ else 0) =
                t * ∑ S : M, d S := by
            rw [← Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot ↦ dite_eq_right hnot,
              ← Finset.sum_coe_sort M, Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ ↦ by simp
          rw [hsum_eq, hpert]
          linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hd_sum]
        exact le_antisymm (htot_le.trans_eq htot) (fractionalChromaticNumber_le_totalWeight hz'_fc)
      have hz'S₀_zero : z' S₀.val = 0 := by
        change (if hS : S₀.val ∈ M then z S₀.val + t * d ⟨S₀.val, hS⟩ else 0) = 0
        rw [dite_eq_left S₀.property, show t = z S₀.val / (-d S₀) from hS₀_eq.symm]
        have hne : -d S₀ ≠ 0 := neg_ne_zero.mpr hdS₀_neg.ne
        field_simp [hne, hdS₀_neg.ne]
        ring
      have hM'_sub : G.indepSets.filter (fun S ↦ 0 < z' S) ⊆ M.erase S₀.val := by
        intro S hS
        rw [Finset.mem_filter] at hS
        have hSM : S ∈ M := by
          by_contra hnot
          have h0 : z' S = 0 := by simp [z', hnot]
          linarith [hS.2]
        have hne : S ≠ S₀.val := fun hEq ↦ by rw [hEq, hz'S₀_zero] at hS; exact lt_irrefl 0 hS.2
        exact Finset.mem_erase.mpr ⟨hne, hSM⟩
      have hcard' : (G.indepSets.filter fun S ↦ 0 < z' S).card ≤ m := by
        have h1 : (G.indepSets.filter fun S ↦ 0 < z' S).card ≤ (M.erase S₀.val).card :=
          Finset.card_le_card hM'_sub
        rw [Finset.card_erase_of_mem S₀.property] at h1
        have hM_le : M.card ≤ m + 1 := hcard
        omega
      exact ih z' hz'_fc hz'_tot hcard'

/-- **Sparse optimal `(VCLP)` solution**: every finite simple graph `G` admits an optimal
`(VCLP)`-feasible vector supported on at most `Fintype.card V` independent sets. -/
theorem exists_sparse_optimal_vclp (G : SimpleGraph V) :
    ∃ z : Finset V → ℝ, IsVCLPFeasible G z ∧ G.totalWeight z = vclpOptVal G ∧
      (G.indepSets.filter fun S ↦ 0 < z S).card ≤ Fintype.card V := by
  obtain ⟨z₀, hz₀_feas, hz₀_tot⟩ := exists_optimal_vclp G
  have hz₀_fc := hz₀_feas.isFractionalColoring
  have hz₀_fc_tot : G.totalWeight z₀ = G.fractionalChromaticNumber :=
    hz₀_tot.trans (vclpOptVal_eq_fractionalChromaticNumber G)
  obtain ⟨z', hz'_fc, hz'_tot, hz'_card⟩ :=
    exists_sparse_optimal_fractionalColoring_aux G _ z₀ hz₀_fc hz₀_fc_tot le_rfl
  obtain ⟨hz''_feas, hz''_tot⟩ := isVCLPFeasible_clamp hz'_fc
  have hz''_opt : G.totalWeight (fun S ↦ min (z' S) 1) = vclpOptVal G := by
    refine le_antisymm ?_ (csInf_le (bddBelow_vclp_weights G) ⟨_, hz''_feas, rfl⟩)
    exact hz''_tot.trans_eq (hz'_tot.trans (vclpOptVal_eq_fractionalChromaticNumber G).symm)
  have hsupp_eq :
      (G.indepSets.filter fun S ↦ 0 < min (z' S) 1) = G.indepSets.filter fun S ↦ 0 < z' S := by
    ext S
    simp [lt_min_iff, zero_lt_one]
  exact ⟨fun S ↦ min (z' S) 1, hz''_feas, hz''_opt, hsupp_eq ▸ hz'_card⟩

/-- The canonical singleton weight function `singletonWeight` is `(VCLP)`-feasible on every
finite simple graph `G`. -/
@[simp]
theorem isVCLPFeasible_singletonWeight (G : SimpleGraph V) :
    IsVCLPFeasible G singletonWeight := by
  have hint := isIntegralColoring_singletonWeight G
  refine ⟨hint.isFractionalColoring.one_le_vertexWeight, fun S hS ↦ ?_⟩
  rcases hint.zero_or_one hS with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The identically zero weight function is not `(VCLP)`-feasible on any graph with at least one
vertex. -/
@[simp]
theorem isVCLPFeasible_zero [Nonempty V] (G : SimpleGraph V) :
    ¬ IsVCLPFeasible G 0 := by
  classical
  intro h0
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := h0.one_le_vertexWeight v
  have hvw0 : G.vertexWeight (0 : Finset V → ℝ) v = 0 := by
    rw [vertexWeight_eq_sum_indepSets_filter]
    simp
  linarith

/-- The `(VCLP)` optimal value of any graph on an empty vertex type is `0`. -/
@[simp, grind =]
theorem vclpOptVal_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    vclpOptVal G = 0 :=
  (vclpOptVal_eq_fractionalChromaticNumber G).trans G.fractionalChromaticNumber_of_isEmpty

/-- The `(VCLP)` optimal value of the edgeless graph on a nonempty finite vertex type is `1`. -/
@[simp, grind =]
theorem vclpOptVal_bot_of_nonempty [Nonempty V] :
    vclpOptVal (⊥ : SimpleGraph V) = 1 :=
  (vclpOptVal_eq_fractionalChromaticNumber (⊥ : SimpleGraph V)).trans
    fractionalChromaticNumber_bot_of_nonempty

/-- The `(VCLP)` optimal value of the complete graph on `V` equals `Fintype.card V`. -/
@[simp, grind =]
theorem vclpOptVal_top :
    vclpOptVal (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) :=
  (vclpOptVal_eq_fractionalChromaticNumber (⊤ : SimpleGraph V)).trans
    fractionalChromaticNumber_top

end VCLP

/-! ### 3. Lovász's Logarithmic Integrality Gap Theorem -/

section LovaszRatio

variable {V : Type*} [Fintype V]

private lemma exists_greedy_indepSet_sdiff_le [DecidableEq V] (G : SimpleGraph V)
    {γ : Finset V → ℝ} (hγ : G.IsFractionalColoring γ) {w : ℝ} (hw : G.totalWeight γ = w)
    (hw_pos : 0 < w) (U : Finset V) :
    ∃ S ∈ G.indepSets, S ⊆ U ∧ ((U \ S).card : ℝ) ≤ (1 - 1 / w) * (U.card : ℝ) := by
  let cand : Finset (Finset V) := G.indepSets.filter (fun S ↦ S ⊆ U)
  have hcand_ne : cand.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨G.empty_mem_indepSets, Finset.empty_subset U⟩⟩
  obtain ⟨S, hS_cand, hS_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  rw [Finset.mem_filter] at hS_cand
  refine ⟨S, hS_cand.1, hS_cand.2, ?_⟩
  have hU_le : (U.card : ℝ) ≤ w * (S.card : ℝ) := by
    calc
      (U.card : ℝ) = ∑ _v ∈ U, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ U, G.vertexWeight γ v :=
            Finset.sum_le_sum fun v _ ↦ hγ.one_le_vertexWeight v
      _ = ∑ T ∈ G.indepSets, γ T * ((T ∩ U).card : ℝ) :=
            sum_vertexWeight_eq_sum_indepSets_mul_card G γ U
      _ ≤ ∑ T ∈ G.indepSets, γ T * (S.card : ℝ) := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hγ.nonneg hT)
            have hTU_cand : T ∩ U ∈ cand :=
              Finset.mem_filter.mpr
                ⟨mem_indepSets_of_subset Finset.inter_subset_left hT, Finset.inter_subset_right⟩
            exact_mod_cast hS_max (T ∩ U) hTU_cand
      _ = (∑ T ∈ G.indepSets, γ T) * (S.card : ℝ) := (Finset.sum_mul ..).symm
      _ = w * (S.card : ℝ) := by rw [← G.totalWeight_def γ, hw]
  have hdiv : (U.card : ℝ) / w ≤ (S.card : ℝ) := (div_le_iff₀ hw_pos).mpr (by linarith)
  have hcard_le : S.card ≤ U.card := Finset.card_le_card hS_cand.2
  rw [Finset.card_sdiff_of_subset hS_cand.2, Nat.cast_sub hcard_le]
  linarith [show (1 - 1 / w) * (U.card : ℝ) = (U.card : ℝ) - (U.card : ℝ) / w by ring]

/-- **Lovász's (1975) ratio theorem**: for every finite simple graph `G` on a nonempty vertex
type `V`, the chromatic number satisfies `χ(G) ≤ (1 + log |V|) * χ_f(G)`. -/
theorem chromaticNumber_toNat_le_one_add_log_mul_fractionalChromaticNumber
    (G : SimpleGraph V) [Nonempty V] :
    (G.chromaticNumber.toNat : ℝ) ≤
      (1 + Real.log (Fintype.card V)) * G.fractionalChromaticNumber := by
  classical
  obtain ⟨γ, hγ, hw⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  set w : ℝ := G.fractionalChromaticNumber
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hw_ge_one : 1 ≤ w :=
    (hγ.one_le_vertexWeight v₀).trans ((vertexWeight_le_totalWeight hγ.1 v₀).trans hw.le)
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge_one
  let step : Finset V → Finset V :=
    fun U ↦ Classical.choose (exists_greedy_indepSet_sdiff_le G hγ hw hw_pos U)
  have hstep_spec : ∀ U : Finset V,
      step U ∈ G.indepSets ∧ step U ⊆ U ∧
        ((U \ step U).card : ℝ) ≤ (1 - 1 / w) * (U.card : ℝ) :=
    fun U ↦ Classical.choose_spec (exists_greedy_indepSet_sdiff_le G hγ hw hw_pos U)
  let rem : ℕ → Finset V := Nat.rec Finset.univ (fun _ U ↦ U \ step U)
  let m₀ : ℕ := Nat.floor (w * Real.log (Fintype.card V))
  let k : ℕ := m₀ + 1
  have hrem_empty : rem k = ∅ := by
    rcases eq_or_lt_of_le hw_ge_one with hw1 | hw_gt1
    · have hstep_k := (hstep_spec (rem m₀)).2.2
      have hrem_k : rem k = rem m₀ \ step (rem m₀) := rfl
      rw [← hrem_k, ← hw1] at hstep_k
      norm_num at hstep_k
      exact hstep_k
    · rw [← Finset.card_eq_zero]
      have hbase_nonneg : 0 ≤ 1 - 1 / w :=
        sub_nonneg.mpr ((div_lt_one hw_pos).mpr hw_gt1).le
      have hrem_pow : ∀ i : ℕ, ((rem i).card : ℝ) ≤ (1 - 1 / w) ^ i * (Fintype.card V : ℝ) := by
        intro i
        induction i with
        | zero => simp [rem]
        | succ i ih =>
          have hstep_i : ((rem (i + 1)).card : ℝ) ≤ (1 - 1 / w) * ((rem i).card : ℝ) :=
            (hstep_spec (rem i)).2.2
          calc
            ((rem (i + 1)).card : ℝ) ≤ (1 - 1 / w) * ((rem i).card : ℝ) := hstep_i
            _ ≤ (1 - 1 / w) * ((1 - 1 / w) ^ i * (Fintype.card V : ℝ)) :=
                  mul_le_mul_of_nonneg_left ih hbase_nonneg
            _ = (1 - 1 / w) ^ (i + 1) * (Fintype.card V : ℝ) := by ring
      have hexp_le : (1 - 1 / w) ^ k ≤ Real.exp (-(k : ℝ) / w) := by
        calc
          (1 - 1 / w) ^ k ≤ (Real.exp (-(1 / w))) ^ k :=
            pow_le_pow_left₀ hbase_nonneg (Real.one_sub_le_exp_neg (1 / w)) k
          _ = Real.exp ((k : ℝ) * (-(1 / w))) := (Real.exp_natCast_mul k (-(1 / w))).symm
          _ = Real.exp (-(k : ℝ) / w) := by ring_nf
      have hk_gt : w * Real.log (Fintype.card V) < (k : ℝ) := by
        simpa [k, m₀] using Nat.lt_floor_add_one (w * Real.log (Fintype.card V))
      have hcardV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
      have hexp_lt : Real.exp (-(k : ℝ) / w) < (Fintype.card V : ℝ)⁻¹ := by
        have harg_lt : -(k : ℝ) / w < -Real.log (Fintype.card V) := by
          rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hw_pos]
          linarith
        calc
          Real.exp (-(k : ℝ) / w) < Real.exp (-Real.log (Fintype.card V)) :=
            Real.exp_lt_exp.mpr harg_lt
          _ = (Fintype.card V : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hcardV_pos]
      have hlt_one : ((rem k).card : ℝ) < 1 := by
        calc
          ((rem k).card : ℝ) ≤ (1 - 1 / w) ^ k * (Fintype.card V : ℝ) := hrem_pow k
          _ ≤ Real.exp (-(k : ℝ) / w) * (Fintype.card V : ℝ) :=
                mul_le_mul_of_nonneg_right hexp_le hcardV_pos.le
          _ < (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) :=
                mul_lt_mul_of_pos_right hexp_lt hcardV_pos
          _ = 1 := inv_mul_cancel₀ hcardV_pos.ne'
      have hnat_lt : (rem k).card < 1 := by exact_mod_cast hlt_one
      omega
  have hcov_aux : ∀ i : ℕ, ∀ v : V, v ∈ rem i ∨ ∃ j < i, v ∈ step (rem j) := by
    intro i
    induction i with
    | zero => exact fun v ↦ Or.inl (Finset.mem_univ v)
    | succ i ih =>
      intro v
      rcases ih v with hv_rem | ⟨j, hj, hv_step⟩
      · by_cases hv_s : v ∈ step (rem i)
        · exact Or.inr ⟨i, Nat.lt_succ_self i, hv_s⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv_rem, hv_s⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hv_step⟩
  have hcov : ∀ v : V, ∃ j : Fin k, v ∈ step (rem j.val) := by
    intro v
    rcases hcov_aux k v with hv_rem | ⟨j, hj, hv_step⟩
    · simp [hrem_empty] at hv_rem
    · exact ⟨⟨j, hj⟩, hv_step⟩
  let C : G.Coloring (Fin k) :=
    Coloring.mk (fun v ↦ Classical.choose (hcov v)) fun {u v} hadj hEq ↦ by
      have hu := Classical.choose_spec (hcov u)
      have hv := Classical.choose_spec (hcov v)
      rw [hEq] at hu
      have hind :
          G.IsIndepSet ((step (rem (Classical.choose (hcov v)).val) : Finset V) : Set V) :=
        mem_indepSets_iff.mp (hstep_spec (rem (Classical.choose (hcov v)).val)).1
      exact hind hu hv hadj.ne hadj
  have hchi_le_k : (G.chromaticNumber.toNat : ℝ) ≤ (k : ℝ) := by
    have hcol : G.Colorable k := by simpa using C.colorable
    have hle_enat : G.chromaticNumber ≤ (k : ℕ∞) := chromaticNumber_le_iff_colorable.mpr hcol
    exact_mod_cast ENat.toNat_le_of_le_natCast hle_enat
  have hk_le : (k : ℝ) ≤ (1 + Real.log (Fintype.card V)) * w := by
    have hcardV_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hlog_nonneg : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg hcardV_ge
    have hfloor_le : (m₀ : ℝ) ≤ w * Real.log (Fintype.card V) :=
      Nat.floor_le (mul_nonneg hw_pos.le hlog_nonneg)
    have hk_cast : (k : ℝ) = (m₀ : ℝ) + 1 := by simp [k]
    linarith
  exact hchi_le_k.trans hk_le

/-- Explicit logarithmic integrality gap bound for finite simple graphs with at least `2`
vertices: `χ(G) ≤ (1 + 1 / log 2) * log |V| * χ_f(G)`. -/
theorem chromaticNumber_toNat_le_one_add_inv_log_two_mul
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    (G.chromaticNumber.toNat : ℝ) ≤
      (1 + 1 / Real.log 2) * Real.log (Fintype.card V) * G.fractionalChromaticNumber := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := @chromaticNumber_toNat_le_one_add_log_mul_fractionalChromaticNumber V _ G hne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (Fintype.card V) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hcard)
  have hone_le : 1 ≤ (1 / Real.log 2) * Real.log (Fintype.card V) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]
    linarith
  have hcoeff :
      1 + Real.log (Fintype.card V) ≤ (1 + 1 / Real.log 2) * Real.log (Fintype.card V) := by
    linarith [show (1 + 1 / Real.log 2) * Real.log (Fintype.card V) =
      (1 / Real.log 2) * Real.log (Fintype.card V) + Real.log (Fintype.card V) by ring]
  have hmul :
      (1 + Real.log (Fintype.card V)) * G.fractionalChromaticNumber ≤
        (1 + 1 / Real.log 2) * Real.log (Fintype.card V) * G.fractionalChromaticNumber :=
    mul_le_mul_of_nonneg_right hcoeff G.fractionalChromaticNumber_nonneg
  exact h1.trans hmul

/-- Asymptotic logarithmic integrality gap: there exists a universal constant `C > 0` such that
`χ(G) ≤ C * log |V| * χ_f(G)` for every finite simple graph `G` with `|V| ≥ 2`. -/
theorem exists_chromaticNumber_le_log_mul_fractionalChromaticNumber :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), 2 ≤ Fintype.card V →
        (G.chromaticNumber.toNat : ℝ) ≤
          C * Real.log (Fintype.card V) * G.fractionalChromaticNumber :=
  ⟨1 + 1 / Real.log 2, by positivity, fun G hcard ↦
    chromaticNumber_toNat_le_one_add_inv_log_two_mul G hcard⟩

end LovaszRatio

/-! ### 4. Nontrivial Witnesses on `cycleGraph 5` and `⊤ : SimpleGraph (Fin 2)` -/

section Witnesses

/-- Nontrivial witness: the `(VCLP)` optimal value of the 5-cycle `cycleGraph 5` is `5 / 2`. -/
theorem vclpOptVal_cycleGraph_five : vclpOptVal (cycleGraph 5) = 5 / 2 :=
  vclpOptVal_eq_fractionalChromaticNumber (cycleGraph 5) |>.trans
    fractionalChromaticNumber_cycleGraph_five

/-- Nontrivial witness: the `(VCIP)` optimal value of the 5-cycle `cycleGraph 5` is `3`. -/
theorem vcipOptVal_cycleGraph_five : vcipOptVal (cycleGraph 5) = 3 := by
  rw [vcipOptVal_eq_chromaticNumber_toNat]
  have h3 : (cycleGraph 5).chromaticNumber ≤ 3 := by
    let c : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]
    have hc : ∀ {u v : Fin 5}, (cycleGraph 5).Adj u v → c u ≠ c v := by decide
    exact chromaticNumber_le_iff_colorable.mpr (Coloring.mk c hc).colorable
  have hnot2 : ¬ (cycleGraph 5).Colorable 2 := by
    rintro ⟨C⟩
    have hle : (cycleGraph 5).fractionalChromaticNumber ≤ 2 := by
      simpa using C.fractionalChromaticNumber_le
    rw [fractionalChromaticNumber_cycleGraph_five] at hle
    norm_num at hle
  have hge3 : (3 : ℕ∞) ≤ (cycleGraph 5).chromaticNumber := by
    by_contra hlt
    rw [not_le] at hlt
    have hle2 : (cycleGraph 5).chromaticNumber ≤ 2 := Order.le_of_lt_add_one hlt
    exact hnot2 (chromaticNumber_le_iff_colorable.mp hle2)
  have hchi3 : (cycleGraph 5).chromaticNumber = 3 := le_antisymm h3 hge3
  rw [hchi3]
  rfl

/-- Strict integrality gap witness: on `cycleGraph 5`, `(VCLP)` is strictly smaller than `(VCIP)`.
-/
theorem vclpOptVal_lt_vcipOptVal_cycleGraph_five :
    vclpOptVal (cycleGraph 5) < (vcipOptVal (cycleGraph 5) : ℝ) := by
  rw [vclpOptVal_cycleGraph_five, vcipOptVal_cycleGraph_five]
  norm_num

/-- Positive and negative witnesses for `IsVCIPFeasible` on `cycleGraph 5`: the all-zero vector is
infeasible, while `cycleGraph 5` admits a `(VCIP)`-feasible vector of total weight `3`. -/
theorem exists_isVCIPFeasible_and_not_cycleGraph_five :
    (∃ z : Finset (Fin 5) → ℤ, IsVCIPFeasible (cycleGraph 5) z) ∧
      (∃ z : Finset (Fin 5) → ℤ, ¬ IsVCIPFeasible (cycleGraph 5) z) := by
  obtain ⟨z, hz, _⟩ := exists_optimal_vcip (cycleGraph 5)
  exact ⟨⟨z, hz⟩, ⟨0, isVCIPFeasible_zero (cycleGraph 5)⟩⟩

/-- Positive and negative witnesses for `IsVCLPFeasible` on `cycleGraph 5`. -/
theorem exists_isVCLPFeasible_and_not_cycleGraph_five :
    (∃ z : Finset (Fin 5) → ℝ, IsVCLPFeasible (cycleGraph 5) z) ∧
      (∃ z : Finset (Fin 5) → ℝ, ¬ IsVCLPFeasible (cycleGraph 5) z) := by
  obtain ⟨z, hz, _⟩ := exists_optimal_vclp (cycleGraph 5)
  exact ⟨⟨z, hz⟩, ⟨0, isVCLPFeasible_zero (cycleGraph 5)⟩⟩

/-- Nontrivial witness: the `(VCIP)` optimal value of `⊤ : SimpleGraph (Fin 2)` is `2`. -/
theorem vcipOptVal_top_fin_two : vcipOptVal (⊤ : SimpleGraph (Fin 2)) = 2 := by simp

/-- Nontrivial witness: the `(VCLP)` optimal value of `⊤ : SimpleGraph (Fin 2)` is `2`. -/
theorem vclpOptVal_top_fin_two : vclpOptVal (⊤ : SimpleGraph (Fin 2)) = 2 := by simp

/-- Negative witness distinguishing `IsVCLPFeasible` from `IsFractionalColoring` on
`⊤ : SimpleGraph (Fin 2)`: assigning weight `2` to `{0}` and `1` to `{1}` gives a fractional
coloring that violates the `(VCLP)` upper bound `z S ≤ 1`. -/
theorem exists_isFractionalColoring_not_isVCLPFeasible_top_fin_two :
    ∃ z : Finset (Fin 2) → ℝ,
      (⊤ : SimpleGraph (Fin 2)).IsFractionalColoring z ∧
        ¬ IsVCLPFeasible (⊤ : SimpleGraph (Fin 2)) z := by
  let z : Finset (Fin 2) → ℝ := fun S ↦ if S = {0} then 2 else if S = {1} then 1 else 0
  have hnonneg : ∀ S ∈ (⊤ : SimpleGraph (Fin 2)).indepSets, 0 ≤ z S := fun S _ ↦ by
    dsimp [z]; split_ifs <;> norm_num
  have hcover : ∀ v : Fin 2, 1 ≤ (⊤ : SimpleGraph (Fin 2)).vertexWeight z v := fun v ↦ by
    rw [vertexWeight_eq_sum_indepSets_filter]
    have hmem : ({v} : Finset (Fin 2)) ∈
        (⊤ : SimpleGraph (Fin 2)).indepSets.filter (fun S ↦ v ∈ S) :=
      Finset.mem_filter.mpr ⟨singleton_mem_indepSets ⊤ v, Finset.mem_singleton_self v⟩
    have hle := Finset.single_le_sum (fun S hS ↦ hnonneg S (Finset.mem_filter.mp hS).1) hmem
    have hzv : 1 ≤ z {v} := by fin_cases v <;> simp [z]
    exact hzv.trans hle
  refine ⟨z, ⟨hnonneg, hcover⟩, fun hfeas ↦ ?_⟩
  have hle1 := hfeas.le_one (singleton_mem_indepSets ⊤ 0)
  simp [z] at hle1

/-- Positive and negative witnesses for `IsVCIPFeasible` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem exists_isVCIPFeasible_and_not_top_fin_two :
    (∃ z : Finset (Fin 2) → ℤ, IsVCIPFeasible (⊤ : SimpleGraph (Fin 2)) z) ∧
      (∃ z : Finset (Fin 2) → ℤ, ¬ IsVCIPFeasible (⊤ : SimpleGraph (Fin 2)) z) := by
  obtain ⟨z, hz, _⟩ := exists_optimal_vcip (⊤ : SimpleGraph (Fin 2))
  refine ⟨⟨z, hz⟩, ⟨fun S ↦ if S = {0} then 2 else 1, fun hbad ↦ ?_⟩⟩
  have h01 := hbad.zero_or_one (singleton_mem_indepSets ⊤ 0)
  simp at h01

end Witnesses

end PaperLib.SimpleGraph
