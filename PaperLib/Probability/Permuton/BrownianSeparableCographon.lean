module

public import PaperLib.Combinatorics.DenseGraphLimits.InducedDensity
public import PaperLib.Probability.Permuton.BrownianSeparableSamples

import Mathlib.Analysis.PSeries

/-!
# Sampled Cographon Functionals and Limits of the Brownian Separable Cographon

Homogeneous-cut functionals on finite graphs and the unit-interval graphon space, together with
almost-sure cographon functional limits of the biased Brownian separable cographon
`brownianSeparableGraphonClass e S` indexed by `p : unitInterval`:

1. `SimpleGraph.maxHomogeneousCutSide`, `ProbabilityTheory.cographDescentDensity`, and
   `ProbabilityTheory.cographSplitDensity` on `TauCeti.DenseGraphLimits.GraphonSpaceI`.
2. Almost-sure identity relating `cographDescentDensity n (brownianSeparableGraphonClass e S)`
   to the expected descent count of `brownianSeparablePermuton e S`.
3. Almost-sure convergence `cographDescentDensity (n + 2) (brownianSeparableGraphonClass e S) →
   1 - p` and `cographSplitDensity (n + 1) (brownianSeparableGraphonClass e S) → 0`.

All results are proved under standard Lean axioms.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

/-! ### 1. Homogeneous Cuts on Finite Graphs and Sampled Cographon Functionals -/

namespace SimpleGraph

/-- The maximum balanced side size `min |B| (n - |B|)` over all homogeneous vertex cuts
`B ⊆ Fin n` of `H : SimpleGraph (Fin n)` (cuts in which either no edges or all edges cross
between `B` and `Bᶜ`). -/
def maxHomogeneousCutSide {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter fun B ↦
    (∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y) ∨ (∀ x ∈ B, ∀ y ∉ B, H.Adj x y)).sup
      fun B ↦ min B.card (n - B.card)

/-- Explicit `Finset.sup` formula for `H.maxHomogeneousCutSide` under `[DecidableRel H.Adj]`. -/
theorem maxHomogeneousCutSide_eq_sup {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    H.maxHomogeneousCutSide = ((Finset.univ : Finset (Finset (Fin n))).filter fun B ↦
      (∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y) ∨ (∀ x ∈ B, ∀ y ∉ B, H.Adj x y)).sup
        fun B ↦ min B.card (n - B.card) := by
  unfold maxHomogeneousCutSide; congr 1; ext B; simp

/-- Definitional unfolding of `SimpleGraph.maxHomogeneousCutSide`. -/
theorem maxHomogeneousCutSide_def {n : ℕ} (H : SimpleGraph (Fin n)) :
    H.maxHomogeneousCutSide = by
      classical
      exact ((Finset.univ : Finset (Finset (Fin n))).filter fun B ↦
        (∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y) ∨ (∀ x ∈ B, ∀ y ∉ B, H.Adj x y)).sup
          fun B ↦ min B.card (n - B.card) := by classical exact maxHomogeneousCutSide_eq_sup H

/-- Every homogeneous cut `B ⊆ Fin n` bounds `H.maxHomogeneousCutSide` from below. -/
theorem le_maxHomogeneousCutSide_of_isHomogeneousCut {n : ℕ} {H : SimpleGraph (Fin n)}
    {B : Finset (Fin n)}
    (hB : (∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y) ∨ (∀ x ∈ B, ∀ y ∉ B, H.Adj x y)) :
    min B.card (n - B.card) ≤ H.maxHomogeneousCutSide := by
  classical
  rw [maxHomogeneousCutSide_eq_sup]
  exact Finset.le_sup (f := fun C : Finset (Fin n) ↦ min C.card (n - C.card))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)

/-- There exists a homogeneous cut `B ⊆ Fin n` attaining `H.maxHomogeneousCutSide`. -/
theorem exists_eq_maxHomogeneousCutSide {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃ B : Finset (Fin n),
      ((∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y) ∨ (∀ x ∈ B, ∀ y ∉ B, H.Adj x y)) ∧
      H.maxHomogeneousCutSide = min B.card (n - B.card) := by
  classical
  rw [maxHomogeneousCutSide_eq_sup]
  obtain ⟨B, hB, heq⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset (Finset (Fin n))).filter fun B ↦
      (∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y) ∨ (∀ x ∈ B, ∀ y ∉ B, H.Adj x y))
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩⟩
    fun C : Finset (Fin n) ↦ min C.card (n - C.card)
  exact ⟨B, (Finset.mem_filter.mp hB).2, heq⟩

/-- `H.maxHomogeneousCutSide` never exceeds `n`. -/
theorem maxHomogeneousCutSide_le {n : ℕ} (H : SimpleGraph (Fin n)) :
    H.maxHomogeneousCutSide ≤ n := by
  classical
  rw [maxHomogeneousCutSide_eq_sup]
  exact Finset.sup_le fun B _ ↦ (min_le_right _ _).trans (Nat.sub_le n B.card)

end SimpleGraph

namespace ProbabilityTheory

private lemma inv_sum_indHom_nonneg {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (f : SimpleGraph (Fin n) → ℕ)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    0 ≤ d * ∑ H : SimpleGraph (Fin n),
      (f H : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W :=
  mul_nonneg hd (Finset.sum_nonneg fun H _ ↦
    mul_nonneg (Nat.cast_nonneg _) (TauCeti.DenseGraphLimits.indHomDensityOnSpace_nonneg H W))

private lemma inv_sum_indHom_le_one {n m : ℕ} (hm : 0 < m) {f : SimpleGraph (Fin n) → ℕ}
    (hf : ∀ H, f H ≤ m) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    (m : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
      (f H : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W ≤ 1 := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum : ∑ H : SimpleGraph (Fin n),
      (f H : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W ≤ m :=
    (Finset.sum_le_sum fun H _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf H))
      (TauCeti.DenseGraphLimits.indHomDensityOnSpace_nonneg H W)).trans_eq <| by
      rw [← Finset.mul_sum, TauCeti.DenseGraphLimits.sum_indHomDensityOnSpace_eq_one, mul_one]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel₀ hpos.ne')

private lemma continuous_inv_sum_indHom {n : ℕ} (c : ℝ) (f : SimpleGraph (Fin n) → ℕ) :
    Continuous (fun W : TauCeti.DenseGraphLimits.GraphonSpaceI ↦
      c * ∑ H : SimpleGraph (Fin n),
        (f H : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W) :=
  continuous_const.mul (continuous_finsetSum _ fun H _ ↦
    continuous_const.mul (TauCeti.DenseGraphLimits.continuous_indHomDensityOnSpace H))

/-- The sampled `n`-vertex cograph descent density functional on the unit-interval graphon space
`TauCeti.DenseGraphLimits.GraphonSpaceI` (`0` for `n ≤ 1`). -/
def cographDescentDensity (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : ℝ :=
  if 1 < n then ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
    ((n - 1 - H.cographZeroCount : ℕ) : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W
  else 0

/-- Definitional unfolding of `cographDescentDensity`. -/
theorem cographDescentDensity_def (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographDescentDensity n W = if 1 < n then ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
      ((n - 1 - H.cographZeroCount : ℕ) : ℝ) *
        TauCeti.DenseGraphLimits.indHomDensityOnSpace H W else 0 := by rfl

@[simp] theorem cographDescentDensity_of_le_one {n : ℕ} (hn : n ≤ 1)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : cographDescentDensity n W = 0 := by
  rw [cographDescentDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)]

theorem cographDescentDensity_of_one_lt {n : ℕ} (hn : 1 < n)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographDescentDensity n W = ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
      ((n - 1 - H.cographZeroCount : ℕ) : ℝ) *
        TauCeti.DenseGraphLimits.indHomDensityOnSpace H W := by
  rw [cographDescentDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- `cographDescentDensity n W` is nonnegative for all `n` and `W`. -/
theorem cographDescentDensity_nonneg (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    0 ≤ cographDescentDensity n W := by
  rw [cographDescentDensity_def]; split_ifs
  exacts [inv_sum_indHom_nonneg _ (by positivity) _ W, le_rfl]

/-- `cographDescentDensity n W` is bounded above by `1` for all `n` and `W`. -/
theorem cographDescentDensity_le_one (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographDescentDensity n W ≤ 1 := by
  rw [cographDescentDensity_def]; split_ifs
  exacts [inv_sum_indHom_le_one (by omega) (fun _ ↦ Nat.sub_le _ _) W, zero_le_one]

/-- For every `n : ℕ`, `cographDescentDensity n` is continuous on `GraphonSpaceI`. -/
theorem continuous_cographDescentDensity (n : ℕ) : Continuous (cographDescentDensity n) := by
  by_cases hn : 1 < n
  · simpa only [funext (cographDescentDensity_of_one_lt hn)] using continuous_inv_sum_indHom _ _
  · simpa only [funext (cographDescentDensity_of_le_one (not_lt.mp hn))] using continuous_const

/-- The sampled `n`-vertex balanced homogeneous-cut density functional on
`TauCeti.DenseGraphLimits.GraphonSpaceI` (`0` for `n = 0`). -/
def cographSplitDensity (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
    (H.maxHomogeneousCutSide : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W

/-- Definitional unfolding of `cographSplitDensity`. -/
theorem cographSplitDensity_def (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographSplitDensity n W = if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
      (H.maxHomogeneousCutSide : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W := by rfl

@[simp] theorem cographSplitDensity_zero (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographSplitDensity 0 W = 0 := by
  rw [cographSplitDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem cographSplitDensity_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographSplitDensity n W = (n : ℝ)⁻¹ * ∑ H : SimpleGraph (Fin n),
      (H.maxHomogeneousCutSide : ℝ) * TauCeti.DenseGraphLimits.indHomDensityOnSpace H W := by
  rw [cographSplitDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- `cographSplitDensity n W` is nonnegative for all `n` and `W`. -/
theorem cographSplitDensity_nonneg (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    0 ≤ cographSplitDensity n W := by
  rw [cographSplitDensity_def]; split_ifs
  exacts [le_rfl, inv_sum_indHom_nonneg _ (by positivity) _ W]

/-- `cographSplitDensity n W` is bounded above by `1` for all `n` and `W`. -/
theorem cographSplitDensity_le_one (n : ℕ) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    cographSplitDensity n W ≤ 1 := by
  rw [cographSplitDensity_def]; split_ifs with hn
  exacts [zero_le_one, inv_sum_indHom_le_one (Nat.pos_of_ne_zero hn)
    SimpleGraph.maxHomogeneousCutSide_le W]

/-- For every `n : ℕ`, `cographSplitDensity n` is continuous on `GraphonSpaceI`. -/
theorem continuous_cographSplitDensity (n : ℕ) : Continuous (cographSplitDensity n) := by
  by_cases hn : n = 0
  · subst hn; simpa only [funext cographSplitDensity_zero] using continuous_const
  · simpa only [funext (cographSplitDensity_of_ne_zero hn)] using continuous_inv_sum_indHom _ _

/-! ### 2. Cographon Functional Identities and Almost-Sure Convergence -/

private lemma measurable_of_countable_domain {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α] (f : α → β) :
    Measurable f := fun A _ ↦ by
  rw [show f ⁻¹' A = ⋃ x ∈ f ⁻¹' A, ({x} : Set α) by ext x; simp]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦ measurableSet_singleton x

private def sampledInversionGraph (e : C(I, ℝ)) (S : ℕ → Bool) {n : ℕ}
    (x : Fin n → I) : SimpleGraph (Fin n) where
  Adj i j := (x i < x j ∧ brownianSeparableRel e S (x j : ℝ) (x i : ℝ)) ∨
    (x j < x i ∧ brownianSeparableRel e S (x i : ℝ) (x j : ℝ))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

private lemma indHomIntegrand_brownianSeparableGraphon {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableEq (SimpleGraph (Fin n))] (e : C(I, ℝ)) (S : ℕ → Bool) (x : Fin n → I) :
    TauCeti.DenseGraphLimits.indHomIntegrand H (brownianSeparableGraphon e S) x =
      if H = sampledInversionGraph e S x then 1 else 0 := by
  classical
  rw [TauCeti.DenseGraphLimits.indHomIntegrand_eq_prod_edgeFinset_top]
  by_cases hH : H = sampledInversionGraph e S x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hH h]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    induction s using Sym2.ind with | _ i j =>
      rw [TauCeti.DenseGraphLimits.edgeFactor_mk, brownianSeparableGraphon_apply]
      have hadj : s(i, j) ∈ H.edgeFinset ↔ (sampledInversionGraph e S x).Adj i j := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hH]
      dsimp only [sampledInversionGraph] at hadj ⊢; split_ifs <;> simp_all
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hH]
    obtain ⟨i, j, hdiff⟩ : ∃ i j : Fin n, H.Adj i j ≠ (sampledInversionGraph e S x).Adj i j := by
      by_contra hall; push Not at hall
      exact hH (SimpleGraph.ext (funext fun i ↦ funext fun j ↦ propext (iff_of_eq (hall i j))))
    have hij : i ≠ j := fun heq ↦ by subst heq; simp [SimpleGraph.irrefl] at hdiff
    refine Finset.prod_eq_zero (i := s(i, j)) (by simp [hij]) ?_
    rw [TauCeti.DenseGraphLimits.edgeFactor_mk, brownianSeparableGraphon_apply]
    have hadj : s(i, j) ∈ H.edgeFinset ↔ H.Adj i j := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp only [sampledInversionGraph] at hdiff; split_ifs <;> simp_all

private lemma sum_mul_indHomDensityOnSpace_brownianSeparableGraphonClass {n : ℕ}
    (f : SimpleGraph (Fin n) → ℝ) (e : C(I, ℝ)) (S : ℕ → Bool) :
    (∑ H : SimpleGraph (Fin n), f H *
      TauCeti.DenseGraphLimits.indHomDensityOnSpace H (brownianSeparableGraphonClass e S)) =
      ∫ x : Fin n → I, f (sampledInversionGraph e S x)
        ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)) := by
  classical
  simp_rw [brownianSeparableGraphonClass_def, TauCeti.DenseGraphLimits.indHomDensityOnSpace_mk,
    TauCeti.DenseGraphLimits.indHomDensity_def, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun H _ ↦
    (TauCeti.DenseGraphLimits.integrable_indHomIntegrand H
      (brownianSeparableGraphon e S)).const_mul (f H)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp_rw [indHomIntegrand_brownianSeparableGraphon]
  rw [Finset.sum_eq_single (sampledInversionGraph e S x) (fun H _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- **Sampled cograph descent identity for the Brownian cographon**: for every `p : unitInterval`
and `n ≥ 1`, `brownianSeparableProductMeasure p`-almost surely `cographDescentDensity n` at
`brownianSeparableGraphonClass e S` equals the normalized expected descent count under
`(brownianSeparablePermuton e S).sampledPermLaw n hn`. -/
theorem ae_cographDescentDensity_brownianSeparableGraphonClass (p : unitInterval)
    {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      cographDescentDensity n (brownianSeparableGraphonClass ω.1 ω.2) =
        ((n - 1 : ℕ) : ℝ)⁻¹ * ∫ π, (π.des : ℝ)
          ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn) := by
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    exact Filter.Eventually.of_forall fun _ ↦ by simp
  · push Not at hn1; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    filter_upwards [ae_cartesian_inducedPatternPerm_brownianSeparable p m] with ω ⟨hR, hae_x⟩
    let φ := orderLevelFun (brownianSeparableRel ω.1 ω.2)
    have hφ_meas : Measurable φ := measurable_orderLevelFun hR.measurableSet
    rw [cographDescentDensity_of_one_lt hn1,
      sum_mul_indHomDensityOnSpace_brownianSeparableGraphonClass]; congr 1
    have hcoem : Measurable (fun x : Fin (m + 1) → I ↦ fun i ↦ (x i : ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i)
    have hcoe_map : (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)).map
        (fun x : Fin (m + 1) → I ↦ fun i ↦ (x i : ℝ)) =
        Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure := by
      have h1 : (volume : Measure I).map (Subtype.val : I → ℝ) = unitUniformMeasure :=
        unitInterval.measurePreserving_subtypeVal.map_eq.trans unitUniformMeasure_def.symm
      simpa only [h1] using Measure.pi_map_pi (μ := fun _ : Fin (m + 1) ↦ (volume : Measure I))
        (fun _ ↦ measurable_subtypeVal.aemeasurable)
    have htu : Measurable (fun y : Fin (m + 1) → ℝ ↦ fun i ↦ (y i, φ (y i))) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
        (hφ_meas.comp (measurable_pi_apply i))
    have hdes_meas : Measurable (fun π : PatternPerm ↦ (π.des : ℝ)) :=
      measurable_of_countable_domain _
    have hstep12 : ∫ π, (π.des : ℝ)
          ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) hn) =
        ∫ x : Fin (m + 1) → I,
          ((inducedPatternPerm hn fun i ↦ ((x i : ℝ), φ (x i : ℝ))).des : ℝ)
          ∂(Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)) := by
      rw [sampledPermLaw_brownianSeparablePermuton_eq_map hn hR,
        integral_map ((measurable_inducedPatternPerm hn).comp htu).aemeasurable
          hdes_meas.aestronglyMeasurable, ← hcoe_map]
      exact integral_map hcoem.aemeasurable
        (hdes_meas.comp ((measurable_inducedPatternPerm hn).comp htu)).aestronglyMeasurable
    rw [hstep12]
    refine integral_congr_ae ?_
    filter_upwards [hae_x] with x ⟨hx_inj, hφ_inj, hpair, hsep⟩
    let π := inducedPatternPerm hn (fun i ↦ ((x i : ℝ), φ (x i : ℝ)))
    have hsz : π.size = m + 1 := size_inducedPatternPerm hn _
    obtain ⟨τ, hmono_y, hord⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hn
      ((isDistinctCoords_def _).mpr ⟨fun a b hab ↦ hx_inj (Subtype.coe_inj.mp hab), hφ_inj⟩)
      hsz).mp rfl
    have hmono_x : StrictMono (x ∘ τ) := fun a b hab ↦ Subtype.coe_lt_coe.mp (hmono_y hab)
    have hiso_π : Nonempty (π.inversionGraph ≃g sampledInversionGraph ω.1 ω.2 x) :=
      ⟨{ toEquiv := (finCongr hsz).trans τ
         map_rel_iff' := fun {a b} ↦ by
          rw [PatternPerm.inversionGraph_adj]; dsimp only [sampledInversionGraph]
          let a' : Fin (m + 1) := a.cast hsz; let b' : Fin (m + 1) := b.cast hsz
          change (x (τ a') < x (τ b') ∧
              brownianSeparableRel ω.1 ω.2 (x (τ b') : ℝ) (x (τ a') : ℝ)) ∨
            (x (τ b') < x (τ a') ∧
              brownianSeparableRel ω.1 ω.2 (x (τ a') : ℝ) (x (τ b') : ℝ)) ↔
            a < b ∧ π.perm b < π.perm a ∨ b < a ∧ π.perm a < π.perm b
          by_cases hab : a' = b'
          · rw [hab]
            simp [show a = b from Fin.ext (by simpa [a', b'] using congrArg Fin.val hab)]
          · have hne_τ : τ a' ≠ τ b' := τ.injective.ne hab
            have h1 := (hord b' a').trans (hpair (τ b') (τ a') hne_τ.symm).symm
            have h2 := (hord a' b').trans (hpair (τ a') (τ b') hne_τ).symm
            dsimp only at h1 h2
            rw [congrArg π.perm (Fin.ext rfl : a'.cast hsz.symm = a),
              congrArg π.perm (Fin.ext rfl : b'.cast hsz.symm = b)] at h1 h2
            have hlt1 : x (τ a') < x (τ b') ↔ a < b :=
              (hmono_x.lt_iff_lt (a := a') (b := b')).trans
                (by simp only [a', b', Fin.lt_def, Fin.val_cast])
            have hlt2 : x (τ b') < x (τ a') ↔ b < a :=
              (hmono_x.lt_iff_lt (a := b') (b := a')).trans
                (by simp only [a', b', Fin.lt_def, Fin.val_cast])
            rw [← h1, ← h2, hlt1, hlt2] }⟩
    have := π.des_le_pred
    rw [SimpleGraph.cographZeroCount_eq_sub_des_of_isSeparablePerm hsep hiso_π, hsz]
    exact congrArg Nat.cast (by omega : m + 1 - 1 - (m + 1 - 1 - π.des) = π.des)

private lemma integrable_des_and_jensen4 {ν : Measure PatternPerm} [IsProbabilityMeasure ν]
    {c : ℝ} {M : ℕ} (hsupp : ν (PatternPerm.permsOfSize M : Set PatternPerm)ᶜ = 0) :
    Integrable (fun π : PatternPerm ↦ (π.des : ℝ)) ν ∧
      (∫ π, ((π.des : ℝ) - c) ∂ν) ^ 4 ≤ ∫ π, ((π.des : ℝ) - c) ^ 4 ∂ν := by
  let Z : PatternPerm → ℝ := fun π ↦ (min π.des M : ℝ) - c
  have hZ_ae : (fun π : PatternPerm ↦ (π.des : ℝ) - c) =ᵐ[ν] Z := by
    filter_upwards [ae_iff.mpr hsupp] with π hπ
    have := PatternPerm.mem_permsOfSize.mp hπ; have := π.des_le_pred
    dsimp [Z]; rw [min_eq_left (Nat.cast_le.mpr (by omega))]
  have hZ_int : ∀ d : ℕ, Integrable (fun π ↦ Z π ^ d) ν := fun d ↦
    Integrable.of_bound ((measurable_of_countable_domain Z).pow_const d).aestronglyMeasurable
      (((M : ℝ) + |c|) ^ d) (Filter.Eventually.of_forall fun π ↦ by
        rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ d
        change |(min π.des M : ℝ) - c| ≤ (M : ℝ) + |c|
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        exact min_le_right _ _)
  have hsq : ∀ (f : PatternPerm → ℝ), Integrable f ν → Integrable (fun π ↦ f π ^ 2) ν →
      (∫ π, f π ∂ν) ^ 2 ≤ ∫ π, f π ^ 2 ∂ν := fun f hf hf2 ↦ by
    have hnn : 0 ≤ ∫ π, (f π - ∫ y, f y ∂ν) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hlin : ∫ π, (f π ^ 2 - (2 * ∫ y, f y ∂ν) * f π + (∫ y, f y ∂ν) ^ 2) ∂ν =
        (∫ π, f π ^ 2 ∂ν) - (2 * ∫ y, f y ∂ν) * (∫ π, f π ∂ν) + (∫ y, f y ∂ν) ^ 2 := by
      rw [integral_add (hf2.sub (hf.const_mul _)) (integrable_const _)
          (f := fun π ↦ f π ^ 2 - (2 * ∫ y, f y ∂ν) * f π) (g := fun _ ↦ (∫ y, f y ∂ν) ^ 2),
        integral_sub hf2 (hf.const_mul _) (f := fun π ↦ f π ^ 2)
          (g := fun π ↦ (2 * ∫ y, f y ∂ν) * f π),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [show ∫ π, (f π - ∫ y, f y ∂ν) ^ 2 ∂ν =
        (∫ π, f π ^ 2 ∂ν) - (2 * ∫ y, f y ∂ν) * (∫ π, f π ∂ν) + (∫ y, f y ∂ν) ^ 2 from
      (integral_congr_ae (Filter.Eventually.of_forall fun π ↦ by ring)).trans hlin] at hnn
    nlinarith
  have hm1 := hsq Z (by simpa using hZ_int 1) (hZ_int 2)
  have hm2 := hsq (fun π ↦ Z π ^ 2) (hZ_int 2)
    ((hZ_int 4).congr (Filter.Eventually.of_forall fun π ↦ by ring))
  rw [show (fun π ↦ (Z π ^ 2) ^ 2) = fun π ↦ Z π ^ 4 by ext π; ring] at hm2
  refine ⟨(((hZ_int 1).congr (hZ_ae.symm.mono fun π hπ ↦ by simpa only [pow_one] using hπ)).add
    (integrable_const c)).congr (Filter.Eventually.of_forall fun π ↦ sub_add_cancel _ _), ?_⟩
  rw [integral_congr_ae hZ_ae, integral_congr_ae (hZ_ae.mono fun π hπ ↦ congrArg (· ^ 4) hπ)]
  linarith [pow_le_pow_left₀ (sq_nonneg (∫ π, Z π ∂ν)) hm1 2,
    show ((∫ π, Z π ∂ν) ^ 2) ^ 2 = (∫ π, Z π ∂ν) ^ 4 by ring]

/-- **Almost-sure convergence of `cographDescentDensity` on the Brownian cographon**: for every
`p : unitInterval`, `cographDescentDensity (n + 2) (brownianSeparableGraphonClass e S)` converges
almost surely to `1 - p` as `n → ∞`. -/
theorem ae_tendsto_cographDescentDensity_brownianSeparable (p : unitInterval) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      Tendsto (fun n ↦ cographDescentDensity (n + 2) (brownianSeparableGraphonClass ω.1 ω.2))
        atTop (𝓝 (1 - (p : ℝ))) := by
  let μ := brownianSeparableProductMeasure p; let r : ℝ := 1 - (p : ℝ)
  let D : ℕ → C(I, ℝ) × (ℕ → Bool) → ℝ :=
    fun k ω ↦ cographDescentDensity (k + 2) (brownianSeparableGraphonClass ω.1 ω.2)
  have hD_meas : ∀ k, Measurable (D k) := fun k ↦
    (continuous_cographDescentDensity (k + 2)).measurable.comp
      measurable_brownianSeparableGraphonClass
  have hD_int4 : ∀ k, Integrable (fun ω ↦ (D k ω - r) ^ 4) μ := fun k ↦
    Integrable.of_bound (((hD_meas k).sub measurable_const).pow_const 4).aestronglyMeasurable
      (2 ^ 4) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        have := cographDescentDensity_nonneg (k + 2) (brownianSeparableGraphonClass ω.1 ω.2)
        have := cographDescentDensity_le_one (k + 2) (brownianSeparableGraphonClass ω.1 ω.2)
        have : 0 ≤ r := sub_nonneg.mpr p.property.2; have : r ≤ 1 := by
            dsimp [r]; linarith [p.property.1]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by dsimp [D]; linarith, by dsimp [D]; linarith⟩) 4)
  have hbound_k : ∀ k : ℕ, ∫ ω, (D k ω - r) ^ 4 ∂μ ≤ 3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hae_le : (fun ω ↦ (D k ω - r) ^ 4) ≤ᵐ[μ] fun ω ↦
        ((k + 1 : ℕ) : ℝ)⁻¹ ^ 4 * ∫ π, ((π.des : ℝ) - ((k + 1 : ℕ) : ℝ) * r) ^ 4
          ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (k + 2) (by omega)) := by
      filter_upwards [ae_cographDescentDensity_brownianSeparableGraphonClass p
        (n := k + 2) (by omega)] with ω hω
      let ν := (brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (k + 2) (by omega)
      obtain ⟨hint_des, hj4⟩ := integrable_des_and_jensen4
        (Permuton.sampledPermLaw_mem_permsOfSize _ (k + 2) (by omega))
        (c := ((k + 1 : ℕ) : ℝ) * r)
      rw [show D k ω - r = ((k + 1 : ℕ) : ℝ)⁻¹ * ∫ π, ((π.des : ℝ) - ((k + 1 : ℕ) : ℝ) * r) ∂ν
        by dsimp [D]; rw [hω, show k + 2 - 1 = k + 1 by omega,
          integral_sub hint_des (integrable_const _), integral_const, probReal_univ, one_smul,
          mul_sub, inv_mul_cancel_left₀ hk_pos.ne'], mul_pow]
      exact mul_le_mul_of_nonneg_left hj4 (by positivity)
    have h4m := integral_sampledPermLaw_des_fourthMoment_le_brownianSeparablePermuton p
      (n := k + 2) (by omega)
    rw [show ((k + 2 : ℕ) - 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at h4m
    calc ∫ ω, (D k ω - r) ^ 4 ∂μ
        ≤ ∫ ω, ((k + 1 : ℕ) : ℝ)⁻¹ ^ 4 * ∫ π, ((π.des : ℝ) - ((k + 1 : ℕ) : ℝ) * r) ^ 4
            ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (k + 2) (by omega)) ∂μ :=
          integral_mono_ae (hD_int4 k)
            ((integrable_integral_sampledPermLaw_brownianSeparablePermuton p
              (n := k + 2) (by omega) _).const_mul _) hae_le
      _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ ^ 4 * (3 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h4m (by positivity)
      _ = 3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
  have hlint_lt : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal ((D k ω - r) ^ 4)) ∂μ < ⊤ := by
    rw [lintegral_tsum (f := fun k ω ↦ ENNReal.ofReal ((D k ω - r) ^ 4)) fun k ↦
      (ENNReal.measurable_ofReal.comp
        (((hD_meas k).sub measurable_const).pow_const 4)).aemeasurable]
    refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) (lt_top_iff_ne_top.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp
        (((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
          (add_left_injective 1)).mul_left 3) : Summable fun k : ℕ ↦
          (⟨3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹, by positivity⟩ : ℝ≥0))))
    rw [← ofReal_integral_eq_lintegral_ofReal (hD_int4 k)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    exact (ENNReal.ofReal_le_ofReal (hbound_k k)).trans_eq
      (by rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl)
  filter_upwards [ae_lt_top (Measurable.tsum fun k ↦
    ENNReal.measurable_ofReal.comp (((hD_meas k).sub measurable_const).pow_const 4))
    hlint_lt.ne] with ω hω
  have htend4 := (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    convert hω.ne with k
    exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm))).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend4 ⊢; intro ε hε
  obtain ⟨N, hN⟩ := htend4 (ε ^ 4) (pow_pos hε 4); refine ⟨N, fun k hk ↦ ?_⟩
  have hk4 : (D k ω - r) ^ 4 < ε ^ 4 := by
    have h := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
  rw [Real.dist_eq]; refine lt_of_pow_lt_pow_left₀ 4 hε.le ?_
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma maxHomogeneousCutSide_sampledInversionGraph_le {k : ℕ}
    {e : C(I, ℝ)} {S : ℕ → Bool} {δ t₁ m₁ t₂ m₂ : ℝ} (hm₁δ : m₁ < δ) (hm₂δ : m₂ < δ)
    (hc₁ : ∀ u ∈ Set.Ioo t₁ m₁, ∀ v ∈ Set.Ioo m₁ (1 - δ), brownianSeparableRel e S u v)
    (hc₂ : ∀ u ∈ Set.Ioo t₂ m₂, ∀ v ∈ Set.Ioo m₂ (1 - δ), brownianSeparableRel e S v u)
    (x : Fin k → I) :
    ((sampledInversionGraph e S x).maxHomogeneousCutSide : ℝ) ≤
      (if ∀ i : Fin k, (x i : ℝ) ∉ Set.Ioo t₁ m₁ then (k : ℝ) else 0) +
      (if ∀ i : Fin k, (x i : ℝ) ∉ Set.Ioo t₂ m₂ then (k : ℝ) else 0) +
      ∑ i : Fin k, (if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) := by
  classical
  have hsum_nn : 0 ≤ ∑ i : Fin k, (if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hk_le : ((sampledInversionGraph e S x).maxHomogeneousCutSide : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (sampledInversionGraph e S x).maxHomogeneousCutSide_le
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · linarith
  · push Not at h1 h2; obtain ⟨i₁, hi₁⟩ := h1; obtain ⟨i₂, hi₂⟩ := h2
    let G := sampledInversionGraph e S x
    let M := (Finset.univ : Finset (Fin k)).filter fun j ↦ (x j : ℝ) ∈ Set.Ioo δ (1 - δ)
    have hadj₁ : ∀ j ∈ M, ¬ G.Adj i₁ j := fun j hj ↦ by
      have hxj := (Finset.mem_filter.mp hj).2
      have hlt : x i₁ < x j := Subtype.coe_lt_coe.mp (hi₁.2.trans (hm₁δ.trans hxj.1))
      have hrel := hc₁ (x i₁ : ℝ) hi₁ (x j : ℝ) ⟨hm₁δ.trans hxj.1, hxj.2⟩
      rintro (⟨_, hyx⟩ | ⟨hgt, _⟩); exacts [asymm_brownianSeparableRel hrel hyx, hlt.not_gt hgt]
    have hadj₂ : ∀ j ∈ M, G.Adj i₂ j := fun j hj ↦
      have hxj := (Finset.mem_filter.mp hj).2
      Or.inl ⟨Subtype.coe_lt_coe.mp (hi₂.2.trans (hm₂δ.trans hxj.1)),
        hc₂ (x i₂ : ℝ) hi₂ (x j : ℝ) ⟨hm₂δ.trans hxj.1, hxj.2⟩⟩
    obtain ⟨B, hB_cut, hB_eq⟩ := G.exists_eq_maxHomogeneousCutSide
    have hmin_bound : ∀ {P : Prop}, (P → ∀ j ∈ M, j ∈ B) → (¬ P → ∀ j ∈ B, j ∈ Mᶜ) →
        min B.card (k - B.card) ≤ (Mᶜ).card := fun {P} hT hF ↦ by
      by_cases hP : P
      · rw [Finset.card_compl, Fintype.card_fin]
        exact (min_le_right _ _).trans (Nat.sub_le_sub_left (Finset.card_le_card (hT hP)) k)
      · exact (min_le_left _ _).trans (Finset.card_le_card (hF hP))
    have hmin_le : min B.card (k - B.card) ≤ (Mᶜ).card := by
      rcases hB_cut with h0 | h1_cut
      · exact hmin_bound (fun hi₂B j hj ↦ by by_contra hjB; exact h0 i₂ hi₂B j hjB (hadj₂ j hj))
          (fun hi₂B j hjB ↦ Finset.mem_compl.mpr fun hjM ↦ h0 j hjB i₂ hi₂B (hadj₂ j hjM).symm)
      · exact hmin_bound
          (fun hi₁B j hj ↦ by by_contra hjB; exact hadj₁ j hj (h1_cut i₁ hi₁B j hjB))
          (fun hi₁B j hjB ↦ Finset.mem_compl.mpr fun hjM ↦
            hadj₁ j hjM (h1_cut j hjB i₁ hi₁B).symm)
    have hMc_eq : ((Mᶜ).card : ℝ) =
        ∑ i : Fin k, (if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) := by
      rw [show Mᶜ = Finset.univ.filter (fun j : Fin k ↦ (x j : ℝ) ∉ Set.Ioo δ (1 - δ)) by
        ext j; simp [M], Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : (x j : ℝ) ∈ Set.Ioo δ (1 - δ) <;> simp [h]
    rw [← hMc_eq, hB_eq]; exact (Nat.cast_le (α := ℝ)).mpr hmin_le |>.trans_eq (by ring)

private lemma unitInterval_real_compl_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (volume : Measure I).real {u : I | (u : ℝ) ∉ Set.Ioo a b} = 1 - (b - a) := by
  rw [show {u : I | (u : ℝ) ∉ Set.Ioo a b} =
      (Set.Ioo (⟨a, ha, hab.le.trans hb⟩ : I) ⟨b, ha.trans hab.le, hb⟩)ᶜ by ext u; rfl,
    measureReal_compl measurableSet_Ioo, probReal_univ, measureReal_def,
    unitInterval.volume_Ioo, ENNReal.toReal_ofReal (by dsimp; linarith)]

private lemma integrable_and_integral_miss_Ioo (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    let μIk := Measure.pi fun _ : Fin k ↦ (volume : Measure I)
    Integrable (fun x : Fin k → I ↦ if ∀ i, (x i : ℝ) ∉ Set.Ioo a b then (k : ℝ) else 0) μIk ∧
    ∫ x : Fin k → I, (if ∀ i, (x i : ℝ) ∉ Set.Ioo a b then (k : ℝ) else 0) ∂μIk =
      (k : ℝ) * (1 - (b - a)) ^ k := by
  let S_ab : Set (Fin k → I) := Set.univ.pi fun _ ↦ {u : I | (u : ℝ) ∉ Set.Ioo a b}
  have hS : MeasurableSet S_ab :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_Ioo.preimage measurable_subtypeVal).compl
  rw [show (fun x : Fin k → I ↦ if ∀ i, (x i : ℝ) ∉ Set.Ioo a b then (k : ℝ) else 0) =
      S_ab.indicator (fun _ ↦ (k : ℝ)) from funext fun x ↦ by
    by_cases hx : ∀ i, (x i : ℝ) ∉ Set.Ioo a b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Set.indicator_of_mem fun i _ ↦ hx i]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        Set.indicator_of_notMem fun (h : x ∈ S_ab) ↦ hx fun i ↦ h i (Set.mem_univ i)]]
  refine ⟨(integrable_const (k : ℝ)).indicator hS, ?_⟩
  rw [integral_indicator_const (k : ℝ) hS, smul_eq_mul, mul_comm, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def, unitInterval_real_compl_Ioo ha hab hb]; simp

private lemma integrable_and_integral_tail_Ioo {k : ℕ} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : 2 * δ < 1)
    (i : Fin k) :
    let μIk := Measure.pi fun _ : Fin k ↦ (volume : Measure I)
    Integrable (fun x : Fin k → I ↦ if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) μIk ∧
    ∫ x : Fin k → I, (if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) ∂μIk = 2 * δ := by
  let T_i : Set (Fin k → I) := {x | (x i : ℝ) ∉ Set.Ioo δ (1 - δ)}
  have hTi : MeasurableSet T_i :=
    (measurableSet_Ioo.preimage (measurable_subtypeVal.comp (measurable_pi_apply i))).compl
  rw [show (fun x : Fin k → I ↦ if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) =
      T_i.indicator (fun _ ↦ (1 : ℝ)) from funext fun x ↦ by
    by_cases hx : (x i : ℝ) ∈ Set.Ioo δ (1 - δ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Set.indicator_of_notMem (not_not.mpr hx)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, Set.indicator_of_mem hx]]
  refine ⟨(integrable_const (1 : ℝ)).indicator hTi, ?_⟩
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ (volume : Measure I)) i
  have hT_pre : (Measure.pi fun _ : Fin k ↦ (volume : Measure I)).real T_i =
      (volume : Measure I).real {u : I | (u : ℝ) ∉ Set.Ioo δ (1 - δ)} := by
    rw [show T_i = (fun x : Fin k → I ↦ x i) ⁻¹' (Subtype.val ⁻¹' Set.Ioo δ (1 - δ))ᶜ from rfl,
      ← map_measureReal_apply hmp.measurable
        (measurableSet_Ioo.preimage measurable_subtypeVal).compl, hmp.map_eq]; rfl
  rw [integral_indicator_const (1 : ℝ) hTi, smul_eq_mul, mul_one, hT_pre,
    unitInterval_real_compl_Ioo hδ₀ (by linarith) (by linarith)]; ring

/-- **Almost-sure vanishing of `cographSplitDensity` on the Brownian cographon**: for `0 < p < 1`,
`cographSplitDensity (n + 1) (brownianSeparableGraphonClass e S)` converges almost surely to `0`
as `n → ∞`. -/
theorem ae_tendsto_cographSplitDensity_brownianSeparable {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      Tendsto (fun n ↦ cographSplitDensity (n + 1) (brownianSeparableGraphonClass ω.1 ω.2))
        atTop (𝓝 0) := by
  have hae_q : ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      ∀ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 4 →
        (∃ t₁ m₁ : ℝ, 0 ≤ t₁ ∧ t₁ < m₁ ∧ m₁ < (q : ℝ) ∧
          ∀ u ∈ Set.Ioo t₁ m₁, ∀ v ∈ Set.Ioo m₁ (1 - (q : ℝ)),
            brownianSeparableRel ω.1 ω.2 u v) ∧
        (∃ t₂ m₂ : ℝ, 0 ≤ t₂ ∧ t₂ < m₂ ∧ m₂ < (q : ℝ) ∧
          ∀ u ∈ Set.Ioo t₂ m₂, ∀ v ∈ Set.Ioo m₂ (1 - (q : ℝ)),
            brownianSeparableRel ω.1 ω.2 v u) := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 4
    · filter_upwards [ae_exists_corner_corridor_brownianSeparable hp₀ hp₁ hq.1 (by linarith) true,
        ae_exists_corner_corridor_brownianSeparable hp₀ hp₁ hq.1 (by linarith) false] with
        ω h1 h2 _ using ⟨by simpa using h1, by simpa using h2⟩
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hq
  filter_upwards [hae_q] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨q, hq₀, hq_hi⟩ :=
    exists_rat_btwn (lt_min (half_pos (half_pos hε)) (by norm_num : (0 : ℝ) < 1 / 4))
  let δ : ℝ := (q : ℝ)
  have hδ₀ : 0 < δ := hq₀; have hδ_quarter : δ < 1 / 4 := hq_hi.trans_le (min_le_right _ _)
  have h2δ_ε : 2 * δ < ε / 2 := by dsimp [δ]; linarith [hq_hi.trans_le (min_le_left _ _)]
  obtain ⟨⟨t₁, m₁, ht₁0, ht₁m₁, hm₁δ, hc₁⟩, ⟨t₂, m₂, ht₂0, ht₂m₂, hm₂δ, hc₂⟩⟩ :=
    hω q ⟨hδ₀, hδ_quarter⟩
  let r₁ : ℝ := 1 - (m₁ - t₁); let r₂ : ℝ := 1 - (m₂ - t₂)
  have hr₁_0 : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr₂_0 : 0 ≤ r₂ := by dsimp [r₂]; linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_0
    (by dsimp [r₁]; linarith)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr₂_0
    (by dsimp [r₂]; linarith)) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let k := n + 1; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let μIk := Measure.pi fun _ : Fin k ↦ (volume : Measure I)
  obtain ⟨hint₁, hval₁⟩ := integrable_and_integral_miss_Ioo k ht₁0 ht₁m₁ (by linarith)
  obtain ⟨hint₂, hval₂⟩ := integrable_and_integral_miss_Ioo k ht₂0 ht₂m₂ (by linarith)
  have htail_i : ∀ i : Fin k,
      Integrable (fun x : Fin k → I ↦ if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) μIk ∧
      ∫ x : Fin k → I, (if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) ∂μIk = 2 * δ :=
    integrable_and_integral_tail_Ioo hδ₀.le (by linarith)
  have hint₃ : Integrable (fun x : Fin k → I ↦
      ∑ i : Fin k, if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) μIk :=
    integrable_finsetSum _ fun i _ ↦ (htail_i i).1
  have hval₃ : ∫ x : Fin k → I,
      (∑ i : Fin k, if (x i : ℝ) ∈ Set.Ioo δ (1 - δ) then (0 : ℝ) else 1) ∂μIk =
      (k : ℝ) * (2 * δ) := by
    rw [integral_finsetSum _ fun i _ ↦ (htail_i i).1,
      Finset.sum_congr rfl fun i _ ↦ (htail_i i).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hcut_int : Integrable (fun x : Fin k → I ↦
      ((sampledInversionGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ)) μIk := by
    classical
    rw [show (fun x : Fin k → I ↦
        ((sampledInversionGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ)) =
        fun x ↦ ∑ H : SimpleGraph (Fin k), (H.maxHomogeneousCutSide : ℝ) *
          TauCeti.DenseGraphLimits.indHomIntegrand H (brownianSeparableGraphon ω.1 ω.2) x by
      ext x; simp_rw [indHomIntegrand_brownianSeparableGraphon]
      rw [Finset.sum_eq_single (sampledInversionGraph ω.1 ω.2 x)
        (fun H _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp]
    exact integrable_finsetSum _ fun H _ ↦
      (TauCeti.DenseGraphLimits.integrable_indHomIntegrand H
        (brownianSeparableGraphon ω.1 ω.2)).const_mul _
  have hsplit_le : cographSplitDensity k (brownianSeparableGraphonClass ω.1 ω.2) ≤
      r₁ ^ k + r₂ ^ k + 2 * δ := by
    rw [cographSplitDensity_of_ne_zero (Nat.succ_ne_zero n),
      sum_mul_indHomDensityOnSpace_brownianSeparableGraphonClass]
    have hint_le : ∫ x : Fin k → I,
        ((sampledInversionGraph ω.1 ω.2 x).maxHomogeneousCutSide : ℝ) ∂μIk ≤
        (k : ℝ) * r₁ ^ k + ((k : ℝ) * r₂ ^ k + (k : ℝ) * (2 * δ)) :=
      (integral_mono hcut_int (hint₁.add (hint₂.add hint₃))
        (fun x ↦ (maxHomogeneousCutSide_sampledInversionGraph_le hm₁δ hm₂δ hc₁ hc₂ x).trans_eq
          (add_assoc _ _ _))).trans_eq
        ((integral_add hint₁ (hint₂.add hint₃)).trans
          (congrArg (_ + ·) ((integral_add hint₂ hint₃).trans (by rw [hval₂, hval₃]))
            |>.trans (by rw [hval₁])))
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by field_simp; ring)
  have hr₁_lt : r₁ ^ k < ε / 4 := by
    have h := hN₁ k ((le_max_left _ _).trans (hn.trans (Nat.le_succ n)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr₁_0 k)] at h
  have hr₂_lt : r₂ ^ k < ε / 4 := by
    have h := hN₂ k ((le_max_right _ _).trans (hn.trans (Nat.le_succ n)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr₂_0 k)] at h
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (cographSplitDensity_nonneg k (brownianSeparableGraphonClass ω.1 ω.2))]
  linarith

end ProbabilityTheory
