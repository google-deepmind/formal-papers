module

public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Unregularized Matrix Optimal Transport Duality and Feasibility Rounding

This module develops unregularized discrete optimal transport on finite matrix grids
`Matrix ι κ ℝ` alongside the marginal-feasibility rounding operators of Altschuler, Niles-Weed,
and Rigollet. Specifically, it establishes:

1. **Unregularized primal cost, dual objective, and strong Kantorovich duality**: the Frobenius
   transport pairing `Matrix.unregularizedTransportCost`, the Kantorovich dual objective
   `Matrix.unregularizedDualValue`, the primal infimum `Matrix.unregularizedTransportValue` over
   `Matrix.transportPolytope r c`, bridges to `TauCeti.TransportMatrix.cost` and
   `TauCeti.finiteDualValue`, weak duality, primal attainment, and strong duality across all
   nonnegative marginals `(r, c)` of equal total mass (including the zero-mass edge case).
2. **Matrix oscillation**: `Matrix.maxEntry`, `Matrix.minEntry`, and `Matrix.osc` (`C_{\max} -
   C_{\min}`) on nonempty finite grids, together with entrywise difference bounds, interval
   bounds, constant vanishing, and transpose invariance.
3. **One-sided column-marginal repair (`Matrix.rowFeasibleRepair`)**: guarded column clipping
   `Matrix.clipScale` and rank-one deficit redistribution preserving all row sums of `Z`, restoring
   any nonnegative target column marginal `c` of matching total mass, and changing the transport
   cost by at most `C.osc * ((1 / 2) * ∑ j, |(∑ i, Z i j) - c j|)`.
4. **Two-sided plan rounding (`Matrix.roundPlan`)**: sequential row and column repair into
   `Matrix.transportPolytope r c` with the sharp oscillation error bound
   `C.osc * ((1 / 2) * ∑ i, |(∑ j, Z i j) - r i| + (1 / 2) * ∑ j, |(∑ i, Z i j) - c j|)`.
5. **Non-vacuity and sharpness witnesses**: explicit `2 × 2` matrices exhibiting nontrivial
   fractional column clipping and exact attainment of the `C.osc * δ` cost bound.

## Main declarations

- `Matrix.unregularizedTransportCost`, `Matrix.unregularizedDualValue`,
  `Matrix.unregularizedTransportValue`.
- `Matrix.transportPolytope_nonempty_iff`,
  `Matrix.unregularizedDualValue_le_unregularizedTransportCost`,
  `Matrix.unregularizedDualValue_le_unregularizedTransportValue`,
  `Matrix.exists_isMinOn_unregularizedTransportCost`,
  `Matrix.exists_unregularizedTransportValue_eq_dual`.
- `Matrix.maxEntry`, `Matrix.minEntry`, `Matrix.osc`, `Matrix.sub_le_osc`,
  `Matrix.osc_le_of_bounds`, `Matrix.osc_le_one_of_mem_Icc`, `Matrix.osc_const`,
  `Matrix.osc_transpose`.
- `Matrix.clipScale`, `Matrix.rowFeasibleRepair`,
  `Matrix.rowFeasibleRepair_eq_self_of_colSum_eq`, `Matrix.rowFeasibleRepair_nonneg`,
  `Matrix.rowFeasibleRepair_mem_transportPolytope`,
  `Matrix.abs_unregularizedTransportCost_rowFeasibleRepair_sub_le`,
  `Matrix.unregularizedTransportCost_rowFeasibleRepair_sub_le`,
  `Matrix.unregularizedTransportCost_rowFeasibleRepair_le_of_osc_le`.
- `Matrix.roundPlan`, `Matrix.roundPlan_mem_transportPolytope`,
  `Matrix.abs_unregularizedTransportCost_roundPlan_sub_le`.
- `Matrix.exists_rowFeasibleRepair_nontrivial_witness`,
  `Matrix.exists_rowFeasibleRepair_osc_sharp_witness`,
  `Matrix.exists_roundPlan_nontrivial_witness`.

## References

* Samuel J. K. Chin, Maximilian Schiffer, *Annealed Sinkhorn with Momentum: Certified
  Unregularized Optimal Transport in Linear Memory*, arXiv:2609.33814 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Unregularized matrix transport cost, dual objective, and strong duality -/

section UnregularizedDuality
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The unregularized discrete optimal transport cost `⟨C, P⟩ = ∑ i, ∑ j, C i j * P i j` of a
plan matrix `P` against a cost matrix `C`. -/
def unregularizedTransportCost (C P : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, C i j * P i j

theorem unregularizedTransportCost_def (C P : Matrix ι κ ℝ) :
    C.unregularizedTransportCost P = ∑ i, ∑ j, C i j * P i j := rfl

/-- `Matrix.unregularizedTransportCost` coincides with the real Frobenius inner product
`⟪C, P⟫_ℝ`. -/
theorem unregularizedTransportCost_eq_inner (C P : Matrix ι κ ℝ) :
    C.unregularizedTransportCost P = ⟪C, P⟫_ℝ := (frobenius_real_inner_eq_sum_mul C P).symm

@[simp, grind =] theorem unregularizedTransportCost_zero_left (P : Matrix ι κ ℝ) :
    (0 : Matrix ι κ ℝ).unregularizedTransportCost P = 0 := by simp [unregularizedTransportCost_def]

@[simp, grind =] theorem unregularizedTransportCost_zero_right (C : Matrix ι κ ℝ) :
    C.unregularizedTransportCost 0 = 0 := by simp [unregularizedTransportCost_def]

/-- Linearity of `Matrix.unregularizedTransportCost` in the plan argument under matrix addition. -/
theorem unregularizedTransportCost_add (C P Q : Matrix ι κ ℝ) :
    C.unregularizedTransportCost (P + Q) =
      C.unregularizedTransportCost P + C.unregularizedTransportCost Q := by
  simp only [unregularizedTransportCost_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `Matrix.unregularizedTransportCost` in the cost argument under matrix addition. -/
theorem add_unregularizedTransportCost (C H P : Matrix ι κ ℝ) :
    (C + H).unregularizedTransportCost P =
      C.unregularizedTransportCost P + H.unregularizedTransportCost P := by
  simp only [unregularizedTransportCost_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `Matrix.unregularizedTransportCost` in the plan argument under subtraction. -/
theorem unregularizedTransportCost_sub (C P Q : Matrix ι κ ℝ) :
    C.unregularizedTransportCost (P - Q) =
      C.unregularizedTransportCost P - C.unregularizedTransportCost Q := by
  simp only [unregularizedTransportCost_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `Matrix.unregularizedTransportCost` in the plan argument. -/
theorem unregularizedTransportCost_smul (C : Matrix ι κ ℝ) (a : ℝ) (P : Matrix ι κ ℝ) :
    C.unregularizedTransportCost (a • P) = a * C.unregularizedTransportCost P := by
  simp only [unregularizedTransportCost_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem unregularizedTransportCost_transpose (C P : Matrix ι κ ℝ) :
    Cᵀ.unregularizedTransportCost Pᵀ = C.unregularizedTransportCost P := by
  simp only [unregularizedTransportCost_def, transpose_apply]; exact Finset.sum_comm

/-- For a fixed cost matrix `C`, the linear functional `C.unregularizedTransportCost` is
continuous. -/
theorem continuous_unregularizedTransportCost (C : Matrix ι κ ℝ) :
    Continuous C.unregularizedTransportCost := by
  rw [funext (unregularizedTransportCost_def C)]; fun_prop

/-- Bridge between `Matrix.unregularizedTransportCost` and `TauCeti.TransportMatrix.cost` on
`TauCeti.RealPlans`. -/
theorem unregularizedTransportCost_ofRealFun (C : Matrix ι κ ℝ) {μ : PMF ι} {ν : PMF κ}
    {f : ι × κ → ℝ} (hf : f ∈ TauCeti.RealPlans μ ν) :
    C.unregularizedTransportCost (of fun i j ↦ f (i, j)) =
      (TauCeti.TransportMatrix.ofRealFun hf).cost (fun q ↦ C q.1 q.2) := by
  rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type, unregularizedTransportCost_def]
  simp only [of_apply]

/-- Bridge expressing `TauCeti.TransportMatrix.cost` via `Matrix.unregularizedTransportCost` on the
real entries of a `TauCeti.TransportMatrix`. -/
theorem unregularizedTransportCost_toRealFun (C : Matrix ι κ ℝ) {μ : PMF ι} {ν : PMF κ}
    (A : TauCeti.TransportMatrix μ ν) :
    C.unregularizedTransportCost (of fun i j ↦ A.toRealFun (i, j)) =
      A.cost (fun q ↦ C q.1 q.2) := by
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type, unregularizedTransportCost_def]
  simp only [of_apply]

/-- The unregularized Kantorovich dual objective `⟨r, f⟩ + ⟨c, g⟩` evaluated at row potential `f`
and column potential `g` against marginals `r` and `c`. -/
def unregularizedDualValue (r : ι → ℝ) (c : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  ∑ i, r i * f i + ∑ j, c j * g j

theorem unregularizedDualValue_def (r : ι → ℝ) (c : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    unregularizedDualValue r c f g = ∑ i, r i * f i + ∑ j, c j * g j := rfl

/-- When `r` and `c` have equal total mass, opposite constant shifts `f + a` and `g - a` leave
`Matrix.unregularizedDualValue` unchanged. -/
theorem unregularizedDualValue_add_const_sub_const {r : ι → ℝ} {c : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c j) (f : ι → ℝ) (g : κ → ℝ) (a : ℝ) :
    unregularizedDualValue r c (fun i ↦ f i + a) (fun j ↦ g j - a) =
      unregularizedDualValue r c f g := by
  simp only [unregularizedDualValue_def, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]; ring

/-- Bridge identifying `Matrix.unregularizedDualValue` on probability mass functions with
`TauCeti.finiteDualValue`. -/
theorem unregularizedDualValue_toReal_eq_finiteDualValue (μ : PMF ι) (ν : PMF κ)
    (f : ι → ℝ) (g : κ → ℝ) :
    unregularizedDualValue (fun i ↦ (μ i).toReal) (fun j ↦ (ν j).toReal) f g =
      TauCeti.finiteDualValue μ ν f g := by
  rw [unregularizedDualValue_def, TauCeti.finiteDualValue_def]

/-- The optimal primal value `p★(C, r, c) = inf {⟨C, P⟩ | P ∈ Π(r, c)}` of the unregularized
discrete optimal transport problem. -/
def unregularizedTransportValue (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : ℝ :=
  sInf (C.unregularizedTransportCost '' transportPolytope r c)

theorem unregularizedTransportValue_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    C.unregularizedTransportValue r c =
      sInf (C.unregularizedTransportCost '' transportPolytope r c) := rfl

private theorem transportPolytope_eq_setOf (r : ι → ℝ) (c : κ → ℝ) :
    transportPolytope r c = {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P r c} := by
  ext P; exact mem_transportPolytope

/-- The transport polytope `Matrix.transportPolytope r c` is compact in `Matrix ι κ ℝ`. -/
theorem isCompact_transportPolytope (r : ι → ℝ) (c : κ → ℝ) :
    IsCompact (transportPolytope r c) := by
  rw [transportPolytope_eq_setOf]; exact isCompact_setOf_nonneg_hasMarginals r c

/-- The transport polytope `Matrix.transportPolytope r c` is convex in `Matrix ι κ ℝ`. -/
theorem convex_transportPolytope (r : ι → ℝ) (c : κ → ℝ) : Convex ℝ (transportPolytope r c) := by
  rw [transportPolytope_eq_setOf]; exact convex_setOf_nonneg_hasMarginals r c

/-- Nonnegative marginals `r` and `c` of equal total mass have a nonempty transport polytope. -/
theorem transportPolytope_nonempty_of_nonneg {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) :
    (transportPolytope r c).Nonempty := by
  by_cases hpos : 0 < ∑ i, r i
  · let P : Matrix ι κ ℝ := fun i j ↦ r i * (c j * (∑ k, r k)⁻¹)
    refine ⟨P, ?_⟩
    rw [mem_transportPolytope]
    exact ⟨fun i j ↦ mul_nonneg (hr i) (mul_nonneg (hc j) (inv_nonneg.2 hpos.le)),
      hasMarginals_mul_mul_inv hmass hpos.ne'⟩
  · have hr_sum : ∑ i, r i = 0 := le_antisymm (not_lt.1 hpos) (Finset.sum_nonneg fun i _ ↦ hr i)
    have hc_sum : ∑ j, c j = 0 := hmass.symm.trans hr_sum
    have hr0 (i : ι) : r i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hr k).1 hr_sum i (Finset.mem_univ i)
    have hc0 (j : κ) : c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).1 hc_sum j (Finset.mem_univ j)
    refine ⟨0, ?_⟩
    rw [mem_transportPolytope, hasMarginals_def]
    exact ⟨fun _ _ ↦ le_rfl, ⟨fun i ↦ by simp [hr0 i], fun j ↦ by simp [hc0 j]⟩⟩

/-- Exact characterization of when `Matrix.transportPolytope r c` is nonempty: `r` and `c` are
entrywise nonnegative and have the same total mass. -/
theorem transportPolytope_nonempty_iff {r : ι → ℝ} {c : κ → ℝ} :
    (transportPolytope r c).Nonempty ↔
      (∀ i, 0 ≤ r i) ∧ (∀ j, 0 ≤ c j) ∧ ∑ i, r i = ∑ j, c j := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨hr, hc, hmass⟩ ↦ transportPolytope_nonempty_of_nonneg hr hc hmass⟩
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  obtain ⟨hPr, hPc⟩ := (hasMarginals_def P r c).1 hPm
  exact ⟨fun i ↦ hPr i ▸ Finset.sum_nonneg fun j _ ↦ hP0 i j,
    fun j ↦ hPc j ▸ Finset.sum_nonneg fun i _ ↦ hP0 i j, hPm.sum_eq⟩

private theorem bddBelow_image_unregularizedTransportCost (C : Matrix ι κ ℝ) (r : ι → ℝ)
    (c : κ → ℝ) : BddBelow (C.unregularizedTransportCost '' transportPolytope r c) :=
  ((isCompact_transportPolytope r c).image (continuous_unregularizedTransportCost C)).bddBelow

/-- If `P ∈ transportPolytope r c` minimizes `C.unregularizedTransportCost` on the polytope, its
cost equals `C.unregularizedTransportValue r c`. -/
theorem unregularizedTransportValue_eq_of_isMinOn {C P : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hP : P ∈ transportPolytope r c)
    (hmin : IsMinOn C.unregularizedTransportCost (transportPolytope r c) P) :
    C.unregularizedTransportValue r c = C.unregularizedTransportCost P :=
  IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.1 hmin Q hQ⟩

/-- Every feasible transport plan `P ∈ transportPolytope r c` upper-bounds the optimal primal
value `C.unregularizedTransportValue r c`. -/
theorem unregularizedTransportValue_le_unregularizedTransportCost (C : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ transportPolytope r c) :
    C.unregularizedTransportValue r c ≤ C.unregularizedTransportCost P :=
  csInf_le (bddBelow_image_unregularizedTransportCost C r c) ⟨P, hP, rfl⟩

/-- **Weak Kantorovich duality (plan form).** Every dual-feasible potential pair `(f, g)`
satisfying `f i + g j ≤ C i j` lower-bounds the cost of every plan `P ∈ transportPolytope r c`. -/
theorem unregularizedDualValue_le_unregularizedTransportCost {C P : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {f : ι → ℝ} {g : κ → ℝ}
    (hP : P ∈ transportPolytope r c) (hfg : ∀ i j, f i + g j ≤ C i j) :
    unregularizedDualValue r c f g ≤ C.unregularizedTransportCost P := by
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  rw [unregularizedDualValue_def, ← hPm.sum_sum_mul_add f g, unregularizedTransportCost_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc P i j * (f i + g j)
      ≤ P i j * C i j := mul_le_mul_of_nonneg_left (hfg i j) (hP0 i j)
    _ = C i j * P i j := mul_comm _ _

/-- **Weak Kantorovich duality (value form on nonempty polytopes).** Whenever
`transportPolytope r c` is nonempty, every dual-feasible pair `(f, g)` lower-bounds
`C.unregularizedTransportValue r c`. -/
theorem unregularizedDualValue_le_unregularizedTransportValue_of_nonempty {C : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {f : ι → ℝ} {g : κ → ℝ}
    (hne : (transportPolytope r c).Nonempty) (hfg : ∀ i j, f i + g j ≤ C i j) :
    unregularizedDualValue r c f g ≤ C.unregularizedTransportValue r c :=
  le_csInf (hne.image _) <| by
    rintro _ ⟨P, hP, rfl⟩; exact unregularizedDualValue_le_unregularizedTransportCost hP hfg

/-- **Weak Kantorovich duality (value form).** For nonnegative marginals `r` and `c` of equal
total mass, every dual-feasible pair `(f, g)` satisfies
`unregularizedDualValue r c f g ≤ C.unregularizedTransportValue r c`. -/
theorem unregularizedDualValue_le_unregularizedTransportValue {C : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {f : ι → ℝ} {g : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j)
    (hfg : ∀ i j, f i + g j ≤ C i j) :
    unregularizedDualValue r c f g ≤ C.unregularizedTransportValue r c :=
  unregularizedDualValue_le_unregularizedTransportValue_of_nonempty
    (transportPolytope_nonempty_of_nonneg hr hc hmass) hfg

/-- **Primal attainment on nonempty polytopes.** Whenever `transportPolytope r c` is nonempty,
`C.unregularizedTransportCost` attains its minimum on `transportPolytope r c`. -/
theorem exists_isMinOn_unregularizedTransportCost_of_nonempty (C : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hne : (transportPolytope r c).Nonempty) :
    ∃ P ∈ transportPolytope r c,
      IsMinOn C.unregularizedTransportCost (transportPolytope r c) P :=
  (isCompact_transportPolytope r c).exists_isMinOn hne
    (continuous_unregularizedTransportCost C).continuousOn

/-- **Primal attainment.** For nonnegative marginals `r` and `c` of equal total mass, there exists
an optimal plan `P ∈ transportPolytope r c` minimizing `C.unregularizedTransportCost`. -/
theorem exists_isMinOn_unregularizedTransportCost (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) :
    ∃ P ∈ transportPolytope r c,
      IsMinOn C.unregularizedTransportCost (transportPolytope r c) P :=
  exists_isMinOn_unregularizedTransportCost_of_nonempty C
    (transportPolytope_nonempty_of_nonneg hr hc hmass)

/-- **Strong Kantorovich duality for unregularized matrix optimal transport.** For arbitrary
nonnegative marginals `r` and `c` with equal total mass `∑ i, r i = ∑ j, c j` (including zero
total mass), there exist an optimal plan `P ∈ transportPolytope r c` and dual-feasible potentials
`f : ι → ℝ`, `g : κ → ℝ` (`f i + g j ≤ C i j`) attaining the common primal-dual value. -/
theorem exists_unregularizedTransportValue_eq_dual (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) :
    ∃ (P : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ),
      P ∈ transportPolytope r c ∧
      IsMinOn C.unregularizedTransportCost (transportPolytope r c) P ∧
      (∀ i j, f i + g j ≤ C i j) ∧
      C.unregularizedTransportValue r c = unregularizedDualValue r c f g ∧
      C.unregularizedTransportCost P = unregularizedDualValue r c f g := by
  set m : ℝ := ∑ i, r i
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ ↦ hr i
  rcases hm0.eq_or_lt with hm_zero | hm_pos
  · have hr_sum : ∑ i, r i = 0 := hm_zero.symm
    have hc_sum : ∑ j, c j = 0 := hmass.symm.trans hr_sum
    have hr0 (i : ι) : r i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hr k).1 hr_sum i (Finset.mem_univ i)
    have hc0 (j : κ) : c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).1 hc_sum j (Finset.mem_univ j)
    have h0mem : (0 : Matrix ι κ ℝ) ∈ transportPolytope r c := by
      rw [mem_transportPolytope, hasMarginals_def]
      exact ⟨fun _ _ ↦ le_rfl, ⟨fun i ↦ by simp [hr0 i], fun j ↦ by simp [hc0 j]⟩⟩
    let M : ℝ := ∑ i, ∑ j, |C i j|
    have hfeas : ∀ i j, (-M : ℝ) + (0 : ℝ) ≤ C i j := fun i j ↦ by
      have h1 : |C i j| ≤ ∑ j', |C i j'| :=
        Finset.single_le_sum (f := fun j' ↦ |C i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j', |C i j'| ≤ M :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j', |C i' j'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (C i j)]
    have hdual0 : unregularizedDualValue r c (fun _ ↦ -M) (fun _ ↦ 0) = 0 := by
      simp [unregularizedDualValue_def, hr0, hc0]
    have hmin0 : IsMinOn C.unregularizedTransportCost (transportPolytope r c) 0 := by
      refine isMinOn_iff.2 fun Q hQ ↦ ?_
      have hle := unregularizedDualValue_le_unregularizedTransportCost hQ hfeas
      rwa [hdual0, ← unregularizedTransportCost_zero_right C] at hle
    exact ⟨0, fun _ ↦ -M, fun _ ↦ 0, h0mem, hmin0, hfeas,
      (unregularizedTransportValue_eq_of_isMinOn h0mem hmin0).trans
        ((unregularizedTransportCost_zero_right C).trans hdual0.symm),
      (unregularizedTransportCost_zero_right C).trans hdual0.symm⟩
  · have hμ_sum : ∑ i, ENNReal.ofReal (r i / m) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hr i) hm_pos.le,
        ← Finset.sum_div, div_self hm_pos.ne', ENNReal.ofReal_one]
    have hν_sum : ∑ j, ENNReal.ofReal (c j / m) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hc j) hm_pos.le,
        ← Finset.sum_div, ← hmass, div_self hm_pos.ne', ENNReal.ofReal_one]
    let μ : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (r i / m)) hμ_sum
    let ν : PMF κ := PMF.ofFintype (fun j ↦ ENNReal.ofReal (c j / m)) hν_sum
    have hμ_toReal (i : ι) : (μ i).toReal = r i / m :=
      ENNReal.toReal_ofReal (div_nonneg (hr i) hm_pos.le)
    have hν_toReal (j : κ) : (ν j).toReal = c j / m :=
      ENNReal.toReal_ofReal (div_nonneg (hc j) hm_pos.le)
    obtain ⟨A, f, g, -, hfeas, hAd⟩ :=
      TauCeti.exists_cost_eq_finiteDualValue (fun q : ι × κ ↦ C q.1 q.2) μ ν
    let P : Matrix ι κ ℝ := of fun i j ↦ m * A.toRealFun (i, j)
    have hPmem : P ∈ transportPolytope r c := by
      rw [mem_transportPolytope, hasMarginals_def]
      refine ⟨fun i j ↦ mul_nonneg hm_pos.le (A.toRealFun_nonneg (i, j)), ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · simp only [P, of_apply, ← Finset.mul_sum, A.sum_toRealFun_row, hμ_toReal]
        exact mul_div_cancel₀ (r i) hm_pos.ne'
      · simp only [P, of_apply, ← Finset.mul_sum, A.sum_toRealFun_col, hν_toReal]
        exact mul_div_cancel₀ (c j) hm_pos.ne'
    have hPcost : C.unregularizedTransportCost P = m * A.cost (fun q ↦ C q.1 q.2) := by
      rw [show P = m • of fun i j ↦ A.toRealFun (i, j) by ext i j; simp [P],
        unregularizedTransportCost_smul, unregularizedTransportCost_toRealFun]
    have hfg_val : unregularizedDualValue r c f g = m * TauCeti.finiteDualValue μ ν f g := by
      rw [unregularizedDualValue_def, TauCeti.finiteDualValue_def, mul_add, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hμ_toReal, ← mul_assoc, mul_div_cancel₀ (r i) hm_pos.ne']
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hν_toReal, ← mul_assoc, mul_div_cancel₀ (c j) hm_pos.ne']
    have hP_eq_dual : C.unregularizedTransportCost P = unregularizedDualValue r c f g := by
      rw [hPcost, hfg_val, hAd]
    have hPmin : IsMinOn C.unregularizedTransportCost (transportPolytope r c) P := by
      refine isMinOn_iff.2 fun Q hQ ↦ ?_
      rw [hP_eq_dual]
      exact unregularizedDualValue_le_unregularizedTransportCost hQ hfeas
    exact ⟨P, f, g, hPmem, hPmin, hfeas,
      (unregularizedTransportValue_eq_of_isMinOn hPmem hPmin).trans hP_eq_dual, hP_eq_dual⟩

end UnregularizedDuality

/-! ### 2. Matrix extremal entries and oscillation on nonempty finite grids -/

section Oscillation
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- Maximum entry `max_{i, j} C i j` of a real matrix on a nonempty finite grid. -/
def maxEntry (C : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × κ ↦ C p.1 p.2

theorem maxEntry_def (C : Matrix ι κ ℝ) :
    C.maxEntry = Finset.univ.sup' Finset.univ_nonempty fun p : ι × κ ↦ C p.1 p.2 := rfl

/-- Minimum entry `min_{i, j} C i j` of a real matrix on a nonempty finite grid. -/
def minEntry (C : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : ι × κ ↦ C p.1 p.2

theorem minEntry_def (C : Matrix ι κ ℝ) :
    C.minEntry = Finset.univ.inf' Finset.univ_nonempty fun p : ι × κ ↦ C p.1 p.2 := rfl

/-- Oscillation `max_{i, j} C i j - min_{i, j} C i j` of a real matrix on a nonempty finite
grid. -/
def osc (C : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2) -
    Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2)

theorem osc_def (C : Matrix ι κ ℝ) :
    C.osc = Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2) -
      Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ C p.1 p.2) := rfl

theorem osc_eq_maxEntry_sub_minEntry (C : Matrix ι κ ℝ) : C.osc = C.maxEntry - C.minEntry := rfl

/-- Every entry of `C` is at most `C.maxEntry`. -/
theorem le_max_entry (C : Matrix ι κ ℝ) (i : ι) (j : κ) : C i j ≤ C.maxEntry :=
  Finset.le_sup' (f := fun p : ι × κ ↦ C p.1 p.2) (Finset.mem_univ (i, j))

/-- Every entry of `C` is at least `C.minEntry`. -/
theorem min_entry_le (C : Matrix ι κ ℝ) (i : ι) (j : κ) : C.minEntry ≤ C i j :=
  Finset.inf'_le (f := fun p : ι × κ ↦ C p.1 p.2) (Finset.mem_univ (i, j))

/-- Any pairwise entry difference `C i j - C i' j'` is bounded above by `C.osc`. -/
theorem sub_le_osc (C : Matrix ι κ ℝ) (i i' : ι) (j j' : κ) : C i j - C i' j' ≤ C.osc := by
  rw [osc_eq_maxEntry_sub_minEntry]; exact sub_le_sub (C.le_max_entry i j) (C.min_entry_le i' j')

/-- Any pairwise absolute entry difference `|C i j - C i' j'|` is bounded by `C.osc`. -/
theorem abs_sub_le_osc (C : Matrix ι κ ℝ) (i i' : ι) (j j' : κ) : |C i j - C i' j'| ≤ C.osc :=
  abs_sub_le_iff.2 ⟨C.sub_le_osc i i' j j', C.sub_le_osc i' i j' j⟩

/-- The oscillation of any matrix on a nonempty finite grid is nonnegative. -/
theorem osc_nonneg (C : Matrix ι κ ℝ) : 0 ≤ C.osc := by
  obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨j⟩ := ‹Nonempty κ›; simpa using C.sub_le_osc i i j j

/-- If all entries of `C` lie in `[m, M]`, then `C.osc ≤ M - m`. -/
theorem osc_le_of_bounds {C : Matrix ι κ ℝ} {m M : ℝ}
    (hm : ∀ i j, m ≤ C i j) (hM : ∀ i j, C i j ≤ M) : C.osc ≤ M - m := by
  rw [osc_def]
  exact sub_le_sub (Finset.sup'_le _ _ fun p _ ↦ hM p.1 p.2)
    (Finset.le_inf' _ _ fun p _ ↦ hm p.1 p.2)

/-- If all entries of `C` lie in `[0, 1]`, then `C.osc ≤ 1`. -/
theorem osc_le_one_of_mem_Icc {C : Matrix ι κ ℝ} (hC : ∀ i j, C i j ∈ Set.Icc (0 : ℝ) 1) :
    C.osc ≤ 1 := by simpa using osc_le_of_bounds (fun i j ↦ (hC i j).1) (fun i j ↦ (hC i j).2)

/-- Every constant matrix has zero oscillation. -/
theorem osc_const (a : ℝ) : (of fun (_ : ι) (_ : κ) ↦ a).osc = 0 := by
  refine le_antisymm ?_ (osc_nonneg _)
  have h := osc_le_of_bounds (C := of fun (_ : ι) (_ : κ) ↦ a) (m := a) (M := a)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  simpa using h

@[simp, grind =] theorem osc_zero : (0 : Matrix ι κ ℝ).osc = 0 := by
  refine le_antisymm ?_ (osc_nonneg _)
  have h := osc_le_of_bounds (C := (0 : Matrix ι κ ℝ)) (m := 0) (M := 0)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  simpa using h

/-- Transposing a matrix preserves its oscillation. -/
@[simp, grind =] theorem osc_transpose (C : Matrix ι κ ℝ) : Cᵀ.osc = C.osc := by
  refine le_antisymm ?_ ?_
  · rw [osc_eq_maxEntry_sub_minEntry C]
    exact osc_le_of_bounds (fun j i ↦ C.min_entry_le i j) (fun j i ↦ C.le_max_entry i j)
  · rw [osc_eq_maxEntry_sub_minEntry Cᵀ]
    exact osc_le_of_bounds (fun i j ↦ Cᵀ.min_entry_le j i) (fun i j ↦ Cᵀ.le_max_entry j i)
end Oscillation

/-! ### 3. One-sided row-preserving column-marginal repair (`Matrix.rowFeasibleRepair`) -/

section OneSidedRepair
variable {ι κ : Type*} [Fintype ι]

/-- Guarded column-clipping factor `min 1 (c j / ∑ i, Z i j)` (evaluating to `0` when column `j`
of `Z` has zero sum). -/
def clipScale (Z : Matrix ι κ ℝ) (c : κ → ℝ) (j : κ) : ℝ :=
  if ∑ i, Z i j = 0 then 0 else min 1 (c j / ∑ i, Z i j)

theorem clipScale_def (Z : Matrix ι κ ℝ) (c : κ → ℝ) (j : κ) :
    Z.clipScale c j = if ∑ i, Z i j = 0 then 0 else min 1 (c j / ∑ i, Z i j) := rfl

private theorem clipScale_nonneg {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j) (j : κ) : 0 ≤ Z.clipScale c j := by
  rw [clipScale_def]; split_ifs with hs
  · exact le_rfl
  · have hs_pos : 0 < ∑ i, Z i j := (Finset.sum_nonneg fun i _ ↦ hZ i j).lt_of_ne' hs
    exact le_min zero_le_one (div_nonneg (hc j) hs_pos.le)

private theorem clipScale_le_one (Z : Matrix ι κ ℝ) (c : κ → ℝ) (j : κ) : Z.clipScale c j ≤ 1 := by
  rw [clipScale_def]; split_ifs; exacts [zero_le_one, min_le_left 1 _]

private theorem sum_mul_clipScale_eq_min {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j) (j : κ) :
    ∑ i, Z i j * Z.clipScale c j = min (∑ i, Z i j) (c j) := by
  rw [← Finset.sum_mul, clipScale_def]; split_ifs with hs
  · rw [hs, mul_zero, min_eq_left (hc j)]
  · have hs_nonneg : 0 ≤ ∑ i, Z i j := Finset.sum_nonneg fun i _ ↦ hZ i j
    rw [mul_min_of_nonneg _ _ hs_nonneg, mul_one, mul_div_cancel₀ _ hs]

variable [Fintype κ]

/-- One-sided Altschuler–Niles-Weed–Rigollet column-marginal repair of `Z` toward target column
marginal `c`, preserving all row sums of `Z`. Guarded to return `Z` directly when the column
total-variation residual `δ = (1 / 2) * ∑ j, |(∑ i, Z i j) - c j|` vanishes. -/
def rowFeasibleRepair (Z : Matrix ι κ ℝ) (c : κ → ℝ) : Matrix ι κ ℝ :=
  let Ztilde : Matrix ι κ ℝ := of fun i j ↦ Z i j * Z.clipScale c j
  let p : ι → ℝ := fun i ↦ (∑ j, Z i j) - ∑ j, Ztilde i j
  let q : κ → ℝ := fun j ↦ c j - ∑ i, Ztilde i j
  let δ : ℝ := (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|
  if δ = 0 then Z else of fun i j ↦ Ztilde i j + p i * q j / δ

theorem rowFeasibleRepair_def (Z : Matrix ι κ ℝ) (c : κ → ℝ) :
    Z.rowFeasibleRepair c =
      let Ztilde : Matrix ι κ ℝ := of fun i j ↦ Z i j * Z.clipScale c j
      let p : ι → ℝ := fun i ↦ (∑ j, Z i j) - ∑ j, Ztilde i j
      let q : κ → ℝ := fun j ↦ c j - ∑ i, Ztilde i j
      let δ : ℝ := (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|
      if δ = 0 then Z else of fun i j ↦ Ztilde i j + p i * q j / δ := rfl

private theorem two_mul_min_eq_add_sub_abs (a b : ℝ) : 2 * min a b = a + b - |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private theorem colSum_eq_of_tv_eq_zero {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (h0 : (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| = 0) (j : κ) : ∑ i, Z i j = c j := by
  have hsum : ∑ j', |(∑ i, Z i j') - c j'| = 0 := by linarith
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ abs_nonneg ((∑ i, Z i j') - c j')).1
    hsum j (Finset.mem_univ j)
  exact sub_eq_zero.1 (abs_eq_zero.1 hj)

/-- If the column sums of `Z` already equal `c`, then `Z.rowFeasibleRepair c = Z`. -/
theorem rowFeasibleRepair_eq_self_of_colSum_eq {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (hcol : ∀ j, ∑ i, Z i j = c j) : Z.rowFeasibleRepair c = Z := by
  rw [rowFeasibleRepair_def]; dsimp only
  have hδ : (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| = 0 := by simp [hcol]
  simp only [hδ, ↓reduceIte]

/-- For any entrywise nonnegative matrix `Z` and nonnegative target vector `c`, every entry of
`Z.rowFeasibleRepair c` is nonnegative. -/
theorem rowFeasibleRepair_nonneg {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    0 ≤ Z.rowFeasibleRepair c i j := by
  rw [rowFeasibleRepair_def]; dsimp only
  set δ : ℝ := (1 / 2 : ℝ) * ∑ j', |(∑ i', Z i' j') - c j'|
  split_ifs with hδ
  · exact hZ i j
  · have hδ_pos : 0 < δ :=
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).lt_of_ne' hδ
    rw [of_apply]
    have hZt_nonneg : 0 ≤ Z i j * Z.clipScale c j :=
      mul_nonneg (hZ i j) (clipScale_nonneg hZ hc j)
    have hp_nonneg : 0 ≤ (∑ j', Z i j') - ∑ j', Z i j' * Z.clipScale c j' := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun j' _ ↦
        sub_nonneg.2 (mul_le_of_le_one_right (hZ i j') (Z.clipScale_le_one c j'))
    have hq_nonneg : 0 ≤ c j - ∑ i', Z i' j * Z.clipScale c j := by
      rw [sum_mul_clipScale_eq_min hZ hc j]; exact sub_nonneg.2 (min_le_right _ _)
    exact add_nonneg hZt_nonneg (div_nonneg (mul_nonneg hp_nonneg hq_nonneg) hδ_pos.le)

private theorem sum_rowDeficit_and_colDeficit_eq {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, (∑ j, Z i j) = ∑ j, c j) :
    (∑ i, ((∑ j, Z i j) - ∑ j, Z i j * Z.clipScale c j)) =
        (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| ∧
      (∑ j, (c j - ∑ i, Z i j * Z.clipScale c j)) =
        (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| := by
  have hcol_tot : ∑ j, (∑ i, Z i j) = ∑ j, c j := Finset.sum_comm.trans hmass
  have hmin_sum : 2 * ∑ j, min (∑ i, Z i j) (c j) =
      (∑ j, (∑ i, Z i j)) + (∑ j, c j) - ∑ j, |(∑ i, Z i j) - c j| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ two_mul_min_eq_add_sub_abs (∑ i, Z i j) (c j)
  have hZt_tot : ∑ i, ∑ j, Z i j * Z.clipScale c j = ∑ j, min (∑ i, Z i j) (c j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ sum_mul_clipScale_eq_min hZ hc j
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_sub_distrib, hmass, hZt_tot]; linarith
  · simp_rw [sum_mul_clipScale_eq_min hZ hc]; rw [Finset.sum_sub_distrib]; linarith

/-- **Exact feasibility of one-sided column repair.** For any nonnegative matrix `Z` and
nonnegative vector `c` of equal total mass `∑ i, (∑ j, Z i j) = ∑ j, c j`, the repaired matrix
`Z.rowFeasibleRepair c` belongs to `Matrix.transportPolytope (fun i ↦ ∑ j, Z i j) c`. -/
theorem rowFeasibleRepair_mem_transportPolytope {Z : Matrix ι κ ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, (∑ j, Z i j) = ∑ j, c j) :
    Z.rowFeasibleRepair c ∈ transportPolytope (fun i ↦ ∑ j, Z i j) c := by
  rw [mem_transportPolytope, hasMarginals_def]
  refine ⟨rowFeasibleRepair_nonneg hZ hc, ?_⟩
  set δ : ℝ := (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|
  by_cases hδ : δ = 0
  · have hcol : ∀ j, ∑ i, Z i j = c j := colSum_eq_of_tv_eq_zero hδ
    rw [rowFeasibleRepair_eq_self_of_colSum_eq hcol]
    exact ⟨fun _ ↦ rfl, hcol⟩
  · obtain ⟨hp_sum, hq_sum⟩ := sum_rowDeficit_and_colDeficit_eq hZ hc hmass
    let p : ι → ℝ := fun i ↦ (∑ j', Z i j') - ∑ j', Z i j' * Z.clipScale c j'
    let q : κ → ℝ := fun j ↦ c j - ∑ i', Z i' j * Z.clipScale c j
    have hrep : Z.rowFeasibleRepair c =
        of fun i j ↦ Z i j * Z.clipScale c j + p i * q j / δ := by
      rw [rowFeasibleRepair_def]; dsimp only
      simp only [show (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| = δ from rfl, hδ, ↓reduceIte]; rfl
    rw [hrep]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [of_apply, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [← Finset.mul_sum Finset.univ q, show ∑ x, q x = δ from hq_sum,
        mul_div_cancel_right₀ _ hδ]
      dsimp only [p]; ring
    · simp only [of_apply, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [← Finset.sum_mul Finset.univ p, show ∑ x, p x = δ from hp_sum,
        div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hδ, one_mul]
      dsimp only [q]; ring

/-- Row-prescribed specialization of `Matrix.rowFeasibleRepair_mem_transportPolytope`: if `Z ≥ 0`
already has row sums `r` and `∑ i, r i = ∑ j, c j` with `c ≥ 0`, then `Z.rowFeasibleRepair c` lies
in `Matrix.transportPolytope r c`. -/
theorem rowFeasibleRepair_mem_transportPolytope_of_rowSum_eq {Z : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j)
    (hrow : ∀ i, ∑ j, Z i j = r i) (hmass : ∑ i, r i = ∑ j, c j) :
    Z.rowFeasibleRepair c ∈ transportPolytope r c := by
  have hr_eq : (fun i ↦ ∑ j, Z i j) = r := funext hrow
  rw [← hr_eq]; exact rowFeasibleRepair_mem_transportPolytope hZ hc (by simpa [hr_eq] using hmass)

section RepairCostBounds
variable [Nonempty ι] [Nonempty κ]

private theorem minEntry_mul_le_and_le_maxEntry_mul (C M : Matrix ι κ ℝ)
    (hM : ∀ i j, 0 ≤ M i j) :
    C.minEntry * (∑ i, ∑ j, M i j) ≤ C.unregularizedTransportCost M ∧
      C.unregularizedTransportCost M ≤ C.maxEntry * (∑ i, ∑ j, M i j) := by
  rw [unregularizedTransportCost_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (C.min_entry_le i j) (hM i j)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (C.le_max_entry i j) (hM i j)

/-- **Two-sided oscillation bound for one-sided column repair.** On a nonempty finite grid,
repairing a nonnegative matrix `Z` to target column marginal `c ≥ 0` of equal total mass changes
`C.unregularizedTransportCost` by at most `C.osc * ((1 / 2) * ∑ j, |(∑ i, Z i j) - c j|)`. -/
theorem abs_unregularizedTransportCost_rowFeasibleRepair_sub_le (C : Matrix ι κ ℝ)
    {Z : Matrix ι κ ℝ} {c : κ → ℝ} (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, (∑ j, Z i j) = ∑ j, c j) :
    |C.unregularizedTransportCost (Z.rowFeasibleRepair c) - C.unregularizedTransportCost Z| ≤
      C.osc * ((1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by
  set δ : ℝ := (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|
  by_cases hδ : δ = 0
  · have hcol : ∀ j, ∑ i, Z i j = c j := colSum_eq_of_tv_eq_zero hδ
    rw [rowFeasibleRepair_eq_self_of_colSum_eq hcol, hδ, sub_self, abs_zero, mul_zero]
  · have hδ_pos : 0 < δ :=
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).lt_of_ne' hδ
    obtain ⟨hp_sum, hq_sum⟩ := sum_rowDeficit_and_colDeficit_eq hZ hc hmass
    let p : ι → ℝ := fun i ↦ (∑ j', Z i j') - ∑ j', Z i j' * Z.clipScale c j'
    let q : κ → ℝ := fun j ↦ c j - ∑ i', Z i' j * Z.clipScale c j
    let R : Matrix ι κ ℝ := of fun i j ↦ Z i j - Z i j * Z.clipScale c j
    let T : Matrix ι κ ℝ := of fun i j ↦ p i * q j / δ
    have hR0 (i : ι) (j : κ) : 0 ≤ R i j :=
      sub_nonneg.2 (mul_le_of_le_one_right (hZ i j) (Z.clipScale_le_one c j))
    have hT0 (i : ι) (j : κ) : 0 ≤ T i j := by
      dsimp only [T, p, q, of_apply]
      have hp0 : 0 ≤ (∑ j', Z i j') - ∑ j', Z i j' * Z.clipScale c j' := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_nonneg fun j' _ ↦ hR0 i j'
      have hq0 : 0 ≤ c j - ∑ i', Z i' j * Z.clipScale c j := by
        rw [sum_mul_clipScale_eq_min hZ hc j]; exact sub_nonneg.2 (min_le_right _ _)
      exact div_nonneg (mul_nonneg hp0 hq0) hδ_pos.le
    have hR_mass : ∑ i, ∑ j, R i j = δ := by
      calc ∑ i, ∑ j, R i j
          = ∑ i, ((∑ j, Z i j) - ∑ j, Z i j * Z.clipScale c j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _
        _ = δ := hp_sum
    have hT_mass : ∑ i, ∑ j, T i j = δ := by
      simp only [T, of_apply, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [show ∑ x, q x = δ from hq_sum, show ∑ x, p x = δ from hp_sum,
        mul_div_cancel_right₀ _ hδ]
    have hdiff_eq : Z.rowFeasibleRepair c - Z = T - R := by
      ext i j; rw [rowFeasibleRepair_def]; dsimp only [T, R, p, q]
      simp only [show (1 / 2 : ℝ) * ∑ j', |(∑ i', Z i' j') - c j'| = δ from rfl, hδ, ↓reduceIte,
        Matrix.sub_apply, of_apply]
      ring
    obtain ⟨hT_lb, hT_ub⟩ := minEntry_mul_le_and_le_maxEntry_mul C T hT0
    obtain ⟨hR_lb, hR_ub⟩ := minEntry_mul_le_and_le_maxEntry_mul C R hR0
    rw [hT_mass] at hT_lb hT_ub; rw [hR_mass] at hR_lb hR_ub
    rw [← unregularizedTransportCost_sub, hdiff_eq, unregularizedTransportCost_sub,
      osc_eq_maxEntry_sub_minEntry, abs_le]
    constructor <;> linarith

/-- One-sided upper bound on the transport cost increase of `Matrix.rowFeasibleRepair`. -/
theorem unregularizedTransportCost_rowFeasibleRepair_sub_le (C : Matrix ι κ ℝ)
    {Z : Matrix ι κ ℝ} {c : κ → ℝ} (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, (∑ j, Z i j) = ∑ j, c j) :
    C.unregularizedTransportCost (Z.rowFeasibleRepair c) - C.unregularizedTransportCost Z ≤
      C.osc * ((1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) :=
  (le_abs_self _).trans (abs_unregularizedTransportCost_rowFeasibleRepair_sub_le C hZ hc hmass)

/-- For any upper bound `Ω ≥ C.osc`, the cost of the repaired plan `Z.rowFeasibleRepair c` is at
most `C.unregularizedTransportCost Z + Ω * ((1 / 2) * ∑ j, |(∑ i, Z i j) - c j|)`. -/
theorem unregularizedTransportCost_rowFeasibleRepair_le_of_osc_le {C : Matrix ι κ ℝ}
    {Z : Matrix ι κ ℝ} {c : κ → ℝ} {Ω : ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, (∑ j, Z i j) = ∑ j, c j) (hΩ : C.osc ≤ Ω) :
    C.unregularizedTransportCost (Z.rowFeasibleRepair c) ≤
      C.unregularizedTransportCost Z + Ω * ((1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by
  have hδ0 : 0 ≤ (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hstep := unregularizedTransportCost_rowFeasibleRepair_sub_le C hZ hc hmass
  linarith [mul_le_mul_of_nonneg_right hΩ hδ0]

end RepairCostBounds
end OneSidedRepair

/-! ### 4. Two-sided marginal rounding (`Matrix.roundPlan`) -/

section TwoSidedRounding
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Two-sided marginal rounding of a matrix `Z` to row marginal `r` and column marginal `c`:
first repairs the rows via `(Zᵀ.rowFeasibleRepair r)ᵀ` (preserving column sums of `Z`), and then
repairs the columns toward `c`. -/
def roundPlan (Z : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : Matrix ι κ ℝ :=
  ((Zᵀ.rowFeasibleRepair r)ᵀ).rowFeasibleRepair c

theorem roundPlan_def (Z : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Z.roundPlan r c = ((Zᵀ.rowFeasibleRepair r)ᵀ).rowFeasibleRepair c := rfl

/-- When `Z` already has row sums equal to `r`, `Z.roundPlan r c` coincides with the one-sided
column repair `Z.rowFeasibleRepair c`. -/
theorem roundPlan_eq_rowFeasibleRepair_of_rowSum_eq {Z : Matrix ι κ ℝ} {r : ι → ℝ} (c : κ → ℝ)
    (hrow : ∀ i, ∑ j, Z i j = r i) : Z.roundPlan r c = Z.rowFeasibleRepair c := by
  rw [roundPlan_def, rowFeasibleRepair_eq_self_of_colSum_eq (Z := Zᵀ) hrow, transpose_transpose]

/-- Every already-feasible plan `Z ∈ transportPolytope r c` is a fixed point of
`Matrix.roundPlan`. -/
theorem roundPlan_eq_self_of_mem_transportPolytope {Z : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hZ : Z ∈ transportPolytope r c) : Z.roundPlan r c = Z := by
  obtain ⟨hrow, hcol⟩ := (hasMarginals_def Z r c).1 (mem_transportPolytope.1 hZ).2
  rw [roundPlan_eq_rowFeasibleRepair_of_rowSum_eq c hrow,
    rowFeasibleRepair_eq_self_of_colSum_eq hcol]

/-- Entrywise nonnegativity of `Z.roundPlan r c` for nonnegative `Z`, `r`, and `c`. -/
theorem roundPlan_nonneg {Z : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    0 ≤ Z.roundPlan r c i j :=
  rowFeasibleRepair_nonneg
    (fun i' j' ↦ rowFeasibleRepair_nonneg (fun k l ↦ hZ l k) hr j' i') hc i j

/-- **Exact two-sided feasibility of `Matrix.roundPlan`.** For any nonnegative matrix `Z` and
nonnegative marginals `r`, `c` with `∑ i, r i = ∑ j, c j` and `∑ i, ∑ j, Z i j = ∑ i, r i`, the
rounded matrix `Z.roundPlan r c` belongs to `Matrix.transportPolytope r c`. -/
theorem roundPlan_mem_transportPolytope {Z : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (hZmass : ∑ i, ∑ j, Z i j = ∑ i, r i) :
    Z.roundPlan r c ∈ transportPolytope r c := by
  have hZT_mass : ∑ j, ∑ i, Zᵀ j i = ∑ i, r i := Finset.sum_comm.trans hZmass
  have h1 := rowFeasibleRepair_mem_transportPolytope (Z := Zᵀ) (fun j i ↦ hZ i j) hr hZT_mass
  obtain ⟨h1_nonneg, h1_marg⟩ := mem_transportPolytope.1 h1
  obtain ⟨-, h1_col⟩ := (hasMarginals_def _ _ _).1 h1_marg
  rw [roundPlan_def]
  exact rowFeasibleRepair_mem_transportPolytope_of_rowSum_eq
    (fun i j ↦ h1_nonneg j i) hc (fun i ↦ h1_col i) hmass

section RoundPlanCostBounds
variable [Nonempty ι] [Nonempty κ]

/-- **Sharp oscillation cost error bound for two-sided plan rounding.** Because the initial row
repair preserves all column sums of `Z`, rounding `Z ≥ 0` into `Matrix.transportPolytope r c`
changes `C.unregularizedTransportCost` by at most `C.osc` times the sum of the half-`ℓ₁` row and
column marginal residuals of `Z`. -/
theorem abs_unregularizedTransportCost_roundPlan_sub_le (C : Matrix ι κ ℝ)
    {Z : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (hZmass : ∑ i, ∑ j, Z i j = ∑ i, r i) :
    |C.unregularizedTransportCost (Z.roundPlan r c) - C.unregularizedTransportCost Z| ≤
      C.osc * ((1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i| +
        (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by
  have hZT_mass : ∑ j, ∑ i, Zᵀ j i = ∑ i, r i := Finset.sum_comm.trans hZmass
  set Z₁ : Matrix ι κ ℝ := (Zᵀ.rowFeasibleRepair r)ᵀ
  have h1_mem := rowFeasibleRepair_mem_transportPolytope (Z := Zᵀ) (fun j i ↦ hZ i j) hr hZT_mass
  obtain ⟨h1_nonneg, h1_marg⟩ := mem_transportPolytope.1 h1_mem
  obtain ⟨h1_row, h1_col⟩ := (hasMarginals_def _ _ _).1 h1_marg
  have hZ₁_nonneg (i : ι) (j : κ) : 0 ≤ Z₁ i j := h1_nonneg j i
  have hZ₁_col (j : κ) : ∑ i, Z₁ i j = ∑ i, Z i j := h1_row j
  have hZ₁_mass : ∑ i, ∑ j, Z₁ i j = ∑ j, c j :=
    (Finset.sum_congr rfl fun i _ ↦ h1_col i).trans hmass
  have hstep1 : |C.unregularizedTransportCost Z₁ - C.unregularizedTransportCost Z| ≤
      C.osc * ((1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i|) := by
    rw [← unregularizedTransportCost_transpose C Z₁, ← unregularizedTransportCost_transpose C Z]
    have htr := abs_unregularizedTransportCost_rowFeasibleRepair_sub_le Cᵀ
      (Z := Zᵀ) (fun j i ↦ hZ i j) hr hZT_mass
    simpa only [Z₁, transpose_transpose, osc_transpose, transpose_apply] using htr
  have hstep2 : |C.unregularizedTransportCost (Z.roundPlan r c) - C.unregularizedTransportCost Z₁| ≤
      C.osc * ((1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by
    rw [roundPlan_def]
    simpa only [hZ₁_col] using
      abs_unregularizedTransportCost_rowFeasibleRepair_sub_le C hZ₁_nonneg hc hZ₁_mass
  calc |C.unregularizedTransportCost (Z.roundPlan r c) - C.unregularizedTransportCost Z|
      = |(C.unregularizedTransportCost (Z.roundPlan r c) - C.unregularizedTransportCost Z₁) +
          (C.unregularizedTransportCost Z₁ - C.unregularizedTransportCost Z)| := by ring_nf
    _ ≤ |C.unregularizedTransportCost (Z.roundPlan r c) - C.unregularizedTransportCost Z₁| +
          |C.unregularizedTransportCost Z₁ - C.unregularizedTransportCost Z| := abs_add_le _ _
    _ ≤ C.osc * ((1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) +
          C.osc * ((1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i|) := add_le_add hstep2 hstep1
    _ = C.osc * ((1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i| +
          (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by ring

/-- One-sided upper bound on the transport cost increase of `Matrix.roundPlan`. -/
theorem unregularizedTransportCost_roundPlan_sub_le (C : Matrix ι κ ℝ)
    {Z : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (hZmass : ∑ i, ∑ j, Z i j = ∑ i, r i) :
    C.unregularizedTransportCost (Z.roundPlan r c) - C.unregularizedTransportCost Z ≤
      C.osc * ((1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i| +
        (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) :=
  (le_abs_self _).trans
    (abs_unregularizedTransportCost_roundPlan_sub_le C hZ hr hc hmass hZmass)

/-- Upper bound on `C.unregularizedTransportCost (Z.roundPlan r c)` for any `Ω ≥ C.osc`. -/
theorem unregularizedTransportCost_roundPlan_le_of_osc_le {C : Matrix ι κ ℝ}
    {Z : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {Ω : ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (hZmass : ∑ i, ∑ j, Z i j = ∑ i, r i) (hΩ : C.osc ≤ Ω) :
    C.unregularizedTransportCost (Z.roundPlan r c) ≤
      C.unregularizedTransportCost Z +
        Ω * ((1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i| +
          (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by
  have hres0 : 0 ≤ (1 / 2 : ℝ) * ∑ i, |(∑ j, Z i j) - r i| +
      (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| :=
    add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hstep := unregularizedTransportCost_roundPlan_sub_le C hZ hr hc hmass hZmass
  linarith [mul_le_mul_of_nonneg_right hΩ hres0]

end RoundPlanCostBounds
end TwoSidedRounding

/-! ### 5. Explicit `2 × 2` non-vacuity and oscillation-sharpness witnesses -/

section Witnesses

private def witnessPlan : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j ↦ if i = 0 then (if j = 0 then (1 / 2 : ℝ) else 0) else (1 / 4 : ℝ)

private def witnessCost : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun _ j ↦ if j = 0 then (0 : ℝ) else 1

private def witnessUnif : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)

private theorem witnessPlan_nonneg (i j : Fin 2) : 0 ≤ witnessPlan i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessPlan]

private theorem witnessPlan_rowSum (i : Fin 2) : ∑ j : Fin 2, witnessPlan i j = witnessUnif i := by
  fin_cases i <;> norm_num [witnessPlan, witnessUnif, Fin.sum_univ_two]

private theorem witnessPlan_delta :
    (1 / 2 : ℝ) * ∑ j : Fin 2, |(∑ i : Fin 2, witnessPlan i j) - witnessUnif j| = 1 / 4 := by
  norm_num [witnessPlan, witnessUnif, Fin.sum_univ_two]

private theorem witnessCost_osc : witnessCost.osc = 1 := by
  refine le_antisymm ?_ ?_
  · exact osc_le_one_of_mem_Icc fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [witnessCost]
  · have h := witnessCost.sub_le_osc 0 0 1 0
    simpa [witnessCost] using h

/-- **Nontrivial `2 × 2` one-sided repair witness.** There exist a nonnegative `2 × 2` matrix `Z`
and strictly positive uniform target marginals `(r, c)` of mass `1` such that `Z` is row-feasible
(`Z 1 = r`) but column-infeasible (`Z ∉ transportPolytope r c`, `δ = 1 / 4 > 0`), has fractional
column clipping `0 < Z.clipScale c 0 < 1`, and repairs via `Z.rowFeasibleRepair c` into
`transportPolytope r c`. -/
theorem exists_rowFeasibleRepair_nontrivial_witness :
    ∃ (Z : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ),
      (∀ i j, 0 ≤ Z i j) ∧ (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧
      (∀ i, ∑ j, Z i j = r i) ∧ ∑ i, r i = ∑ j, c j ∧
      Z ∉ transportPolytope r c ∧
      0 < (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| ∧
      0 < Z.clipScale c 0 ∧ Z.clipScale c 0 < 1 ∧
      Z.rowFeasibleRepair c ∈ transportPolytope r c := by
  refine ⟨witnessPlan, witnessUnif, witnessUnif, witnessPlan_nonneg,
    fun _ ↦ by simp [witnessUnif], fun _ ↦ by simp [witnessUnif],
    witnessPlan_rowSum, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hcol := ((hasMarginals_def _ _ _).1 (mem_transportPolytope.1 hmem).2).2 0
    norm_num [witnessPlan, witnessUnif, Fin.sum_univ_two] at hcol
  · rw [witnessPlan_delta]; norm_num
  · norm_num [clipScale_def, witnessPlan, witnessUnif, Fin.sum_univ_two]
  · norm_num [clipScale_def, witnessPlan, witnessUnif, Fin.sum_univ_two]
  · exact rowFeasibleRepair_mem_transportPolytope_of_rowSum_eq
      witnessPlan_nonneg (fun _ ↦ by simp [witnessUnif]) witnessPlan_rowSum rfl

/-- **Sharpness of the `C.osc * δ` cost bound for `Matrix.rowFeasibleRepair`.** There exist a
cost matrix `C`, a nonnegative matrix `Z`, and a nonnegative column marginal `c` on `Fin 2` with
`C.osc > 0` and `δ = (1 / 2) * ∑ j, |(∑ i, Z i j) - c j| > 0` for which
`C.unregularizedTransportCost (Z.rowFeasibleRepair c) - C.unregularizedTransportCost Z` equals
`C.osc * δ` with exact equality. -/
theorem exists_rowFeasibleRepair_osc_sharp_witness :
    ∃ (C Z : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ),
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, 0 ≤ c j) ∧ (∑ i, ∑ j, Z i j = ∑ j, c j) ∧
      0 < C.osc ∧ 0 < (1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j| ∧
      Z.rowFeasibleRepair c ∈ transportPolytope (fun i ↦ ∑ j, Z i j) c ∧
      C.unregularizedTransportCost (Z.rowFeasibleRepair c) - C.unregularizedTransportCost Z =
        C.osc * ((1 / 2 : ℝ) * ∑ j, |(∑ i, Z i j) - c j|) := by
  have hmass : ∑ i : Fin 2, ∑ j : Fin 2, witnessPlan i j = ∑ j : Fin 2, witnessUnif j :=
    Finset.sum_congr rfl fun i _ ↦ witnessPlan_rowSum i
  refine ⟨witnessCost, witnessPlan, witnessUnif, witnessPlan_nonneg,
    fun _ ↦ by simp [witnessUnif], hmass, ?_, ?_,
    rowFeasibleRepair_mem_transportPolytope witnessPlan_nonneg
      (fun _ ↦ by simp [witnessUnif]) hmass, ?_⟩
  · rw [witnessCost_osc]; exact zero_lt_one
  · rw [witnessPlan_delta]; norm_num
  · rw [witnessCost_osc, witnessPlan_delta, unregularizedTransportCost_def,
      unregularizedTransportCost_def, rowFeasibleRepair_def]
    norm_num [clipScale_def, witnessCost, witnessPlan, witnessUnif, Fin.sum_univ_two]

/-- **Nontrivial `2 × 2` two-sided rounding witness.** There exist a nonnegative `2 × 2` matrix `Z`
and positive marginals `(r, c)` of equal total mass `1` such that `Z` violates both row and column
marginals (`∑ i, |∑ j, Z i j - r i| > 0` and `∑ j, |∑ i, Z i j - c j| > 0`) and
`Z.roundPlan r c ∈ transportPolytope r c`. -/
theorem exists_roundPlan_nontrivial_witness :
    ∃ (Z : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ),
      (∀ i j, 0 ≤ Z i j) ∧ (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧
      ∑ i, r i = ∑ j, c j ∧ (∑ i, ∑ j, Z i j = ∑ i, r i) ∧
      0 < ∑ i, |(∑ j, Z i j) - r i| ∧ 0 < ∑ j, |(∑ i, Z i j) - c j| ∧
      Z.roundPlan r c ∈ transportPolytope r c := by
  let Z : Matrix (Fin 2) (Fin 2) ℝ :=
    of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 0) else 0
  have hZ0 (i j : Fin 2) : 0 ≤ Z i j := by fin_cases i <;> fin_cases j <;> norm_num [Z]
  have hZmass : ∑ i : Fin 2, ∑ j : Fin 2, Z i j = ∑ i : Fin 2, witnessUnif i := by
    norm_num [Z, witnessUnif, Fin.sum_univ_two]
  refine ⟨Z, witnessUnif, witnessUnif, hZ0, fun _ ↦ by simp [witnessUnif],
    fun _ ↦ by simp [witnessUnif], rfl, hZmass, ?_, ?_,
    roundPlan_mem_transportPolytope hZ0 (fun _ ↦ by simp [witnessUnif])
      (fun _ ↦ by simp [witnessUnif]) rfl hZmass⟩
  · norm_num [Z, witnessUnif, Fin.sum_univ_two]
  · norm_num [Z, witnessUnif, Fin.sum_univ_two]

end Witnesses

end Matrix
