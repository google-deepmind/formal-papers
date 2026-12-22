module

public import PaperLib.Analysis.PDE.ParabolicParametrix.DomainLinearPieces

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HalfSpaceDirichlet
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Variable-Coefficient & Frozen-Coefficient Parabolic Dirichlet Solver on Smooth Bounded Domains

Constructs global `ParabolicC2HolderSpace (1 / 2)` solutions to the homogeneous initial-Dirichlet
problem on an arbitrary smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`), solving

* `(∂ₜ - aⁱʲ(x, t) D²_{ij} - bⁱ(x, t) D_i - c(x, t)) w = f` on `closure Q × [0, τ]`,
* `w(·, 0) = 0` on `ℝⁿ`,
* `w = 0` on `frontier Q × [0, τ]`,
* `‖w‖ ≤ C * ‖f‖`,

for every `0 < τ ≤ τ_var` and every `f ∈ C_b^{1/2,1/4}(ℝⁿ × [0, τ])` satisfying `f(x, 0) = 0`
on `frontier Q`.

## Main declarations

* `TauCeti.PDE.exists_domain_dirichlet_solver_var`: variable-coefficient `(a, b, c)` Dirichlet
  solver on `Q × [0, τ]` for `0 < τ ≤ τ_var`.
* `TauCeti.PDE.exists_domain_dirichlet_solver_frozen`: specialization to time-independent smooth
  coefficients `a₀` on `U_init ⊇ closure Q` (`b = 0, c = 0, τ_max = 1`).
* `TauCeti.PDE.exists_domain_dirichlet_solver_unitBall_fin1_witness`: proved in Lean with standard
  axioms, positive witness on
  the 1D unit ball.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology Finset ParabolicSpaceTime ParabolicC2HolderSpace
  PaperLib.Analysis.PDE.ParabolicParametrix
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private lemma half_pos_nn : (0 : ℝ≥0) < 1 / 2 := by norm_num

private lemma half_lt_one_nn : (1 / 2 : ℝ≥0) < 1 := by norm_num

private lemma half_le_one_nn : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num

private lemma norm_mulCLM_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
    rw [one_mul]; exact norm_mul_le a b

private lemma matrix_toQuadraticForm'_eq_sum (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    M.toQuadraticForm' ξ = ∑ i : Fin n, ∑ j : Fin n, M i j * ξ i * ξ j := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Section 3: Variable-coefficient parabolic Dirichlet solver -/

section VariableCoeffSolver

private lemma bcf_sum_apply {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    {ι : Type*} (s : Finset ι) (f : ι → X →ᵇ Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]

private lemma var_neumann_solve {Q : Set (EuclideanSpace ℝ (Fin n))}
    {τ τ_max : ℝ} (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    {C_P : ℝ} (hCP_nn : 0 ≤ C_P)
    (hstep : ∀ g : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ,
      (∀ x (hx : x ∈ frontier Q),
        g ⟨slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩,
          by simpa [space_slabMk] using frontier_subset_closure hx⟩ = 0) →
      ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        (∀ x, u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (slabMk x t) = 0) ∧
        ‖u‖ ≤ C_P * ‖g‖ ∧
        ‖resQSlabL (euclideanParabolicOperatorL half_le_one_nn
          (fun i j ↦ restrictSlabHolder hτ_tmax (a i j))
          (fun i ↦ restrictSlabHolder hτ_tmax (b i))
          (restrictSlabHolder hτ_tmax c) u) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖)
    (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hf0 : ∀ x ∈ frontier Q, f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        timeDerivL w (slabMk x t) -
          (∑ i : Fin n, ∑ j : Fin n,
              a i j (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ_tmax⟩) *
                spatialSecondFDerivL w (slabMk x t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i : Fin n,
              b i (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ_tmax⟩) *
                spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
            c (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ_tmax⟩) * w (slabMk x t)) =
          f (slabMk x t)) ∧
      ‖w‖ ≤ 2 * (C_P + 1) * ‖f‖ := by
  classical
  let L := euclideanParabolicOperatorL (ht := hτ) half_le_one_nn
    (fun i j ↦ restrictSlabHolder hτ_tmax (a i j))
    (fun i ↦ restrictSlabHolder hτ_tmax (b i))
    (restrictSlabHolder hτ_tmax c)
  let fQ : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ := resQSlabL f
  have hfQ_zero : ∀ x (hx : x ∈ frontier Q),
      fQ ⟨slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩,
        by simpa [space_slabMk] using frontier_subset_closure hx⟩ = 0 := fun x hx ↦ by
    rw [resQSlabL_apply]; exact hf0 x hx
  have hstep_next : ∀ g : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ,
      (∀ x (hx : x ∈ frontier Q),
        g ⟨slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩,
          by simpa [space_slabMk] using frontier_subset_closure hx⟩ = 0) →
      ∃ p : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ ×
          HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ,
        (∀ x, p.1 (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, p.1 (slabMk x t) = 0) ∧
        ‖p.1‖ ≤ C_P * ‖g‖ ∧ p.2 = g - resQSlabL (L p.1) ∧ ‖p.2‖ ≤ (1 / 2 : ℝ) * ‖g‖ ∧
        (∀ x (hx : x ∈ frontier Q),
          p.2 ⟨slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩,
            by simpa [space_slabMk] using frontier_subset_closure hx⟩ = 0) := fun g hg0 ↦ by
    obtain ⟨u, hu_init, hu_bdy, hu_norm, hres⟩ := hstep g hg0
    refine ⟨(u, g - resQSlabL (L u)), hu_init, hu_bdy, hu_norm, rfl, ?_, fun x hx ↦ ?_⟩
    · rw [norm_sub_rev]; exact hres
    · rw [HolderSpace.sub_apply, hg0 x hx, zero_sub, neg_eq_zero, resQSlabL_apply,
        euclideanParabolicOperatorL_apply]
      have hzero : (fun y ↦ u (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) = Function.const _ 0 :=
        funext hu_init
      have hd10 : ∀ i, spatialFDerivL u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)
          (EuclideanSpace.single i 1) = 0 := fun i ↦ by
        rw [← u.fderiv_eq ⟨0, left_mem_Icc.mpr hτ.le⟩ x, hzero]; simp
      have hd20 : ∀ i l, spatialSecondFDerivL u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) = 0 := fun i l ↦ by
        rw [← u.fderiv_fderiv_eq ⟨0, left_mem_Icc.mpr hτ.le⟩ x, hzero]; simp
      simp [timeDerivL_eq_zero_of_const_zero hτ u (hu_bdy x hx) ⟨0, left_mem_Icc.mpr hτ.le⟩,
        hd10, hd20, hu_init x]
  let seq : ℕ → {p : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ ×
      HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ //
    (∀ x, p.1 (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
    (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, p.1 (slabMk x t) = 0) ∧
    (∀ x (hx : x ∈ frontier Q),
      p.2 ⟨slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩,
        by simpa [space_slabMk] using frontier_subset_closure hx⟩ = 0)} :=
    Nat.rec ⟨((0 : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ), fQ),
      fun _ ↦ by simp,
      fun _ _ _ ↦ by simp, hfQ_zero⟩ fun _ prev ↦
      let h := hstep_next prev.val.2 prev.property.2.2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2.2.2⟩
  let uSeq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
    fun m ↦ (seq (m + 1)).val.1
  let rSeq : ℕ → HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ := fun m ↦ (seq m).val.2
  have hr_bound : ∀ m, ‖rSeq m‖ ≤ (1 / 2 : ℝ) ^ m * ‖f‖ := fun m ↦ by
    induction m with
    | zero => simpa [rSeq, seq] using norm_resQSlabL_le f
    | succ k ih =>
        have hk := (hstep_next (seq k).val.2 (seq k).property.2.2).choose_spec.2.2.2.2.1
        change ‖rSeq (k + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖f‖
        calc ‖rSeq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖rSeq k‖ := hk
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖f‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖f‖ := by ring
  have hu_bound : ∀ m, ‖uSeq m‖ ≤ C_P * (1 / 2 : ℝ) ^ m * ‖f‖ := fun m ↦ by
    have hm := (hstep_next (seq m).val.2 (seq m).property.2.2).choose_spec.2.2.1
    change ‖((hstep_next (seq m).val.2 (seq m).property.2.2).choose).1‖ ≤ C_P * ‖rSeq m‖ at hm
    have hchoose : uSeq m = ((hstep_next (seq m).val.2 (seq m).property.2.2).choose).1 := rfl
    rw [hchoose]
    exact hm.trans ((mul_le_mul_of_nonneg_left (hr_bound m) hCP_nn).trans_eq (by ring))
  have hgeom : Summable (fun m : ℕ ↦ C_P * (1 / 2 : ℝ) ^ m * ‖f‖) :=
    ((summable_geometric_two).mul_left C_P).mul_right ‖f‖
  have hu_norm_sum : Summable (fun m : ℕ ↦ ‖uSeq m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_bound hgeom
  have hu_summable : Summable uSeq := Summable.of_norm_bounded hgeom hu_bound
  let w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ := ∑' m, uSeq m
  refine ⟨w, fun x ↦ ?_, fun x hx t ↦ ?_, fun x hx t ↦ ?_, ?_⟩
  · let ev : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)).comp
        (valueL (α := (1 / 2 : ℝ≥0)) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (hab := hτ))
    change ev w = 0
    rw [ev.map_tsum hu_summable]
    simp [ev, uSeq, (seq _).property.1 x]
  · let ev : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ (slabMk x t)).comp
        (valueL (α := (1 / 2 : ℝ≥0)) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (hab := hτ))
    change ev w = 0
    rw [ev.map_tsum hu_summable]
    simp [ev, uSeq, (seq _).property.2.1 x hx t]
  · have hLw_sum : HasSum (fun m ↦ resQSlabL (Q := Q) (L (uSeq m))) (resQSlabL (Q := Q) (L w)) :=
      ((resQSlabL (Q := Q)).comp L).hasSum hu_summable.hasSum
    have htele : ∀ N, ∑ m ∈ Finset.range N, resQSlabL (Q := Q) (L (uSeq m)) = fQ - rSeq N :=
      fun N ↦ by
      have hstep_eq : ∀ m, resQSlabL (Q := Q) (L (uSeq m)) = rSeq m - rSeq (m + 1) := fun m ↦ by
        have heq := (hstep_next (seq m).val.2 (seq m).property.2.2).choose_spec.2.2.2.1
        change rSeq (m + 1) = rSeq m - resQSlabL (L (uSeq m)) at heq
        rw [heq]; abel
      simp_rw [hstep_eq]
      exact Finset.sum_range_sub' rSeq N
    have hr_tend : Tendsto (fun N ↦ fQ - rSeq N) atTop (𝓝 fQ) := by
      have hr0 : Tendsto rSeq atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ‖f‖) atTop (𝓝 0) := by
          have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using h0.mul_const ‖f‖
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
          (fun m ↦ norm_nonneg _) hr_bound
      simpa using tendsto_const_nhds.sub hr0
    have hL_tend : Tendsto (fun N ↦ fQ - rSeq N) atTop (𝓝 (resQSlabL (Q := Q) (L w))) := by
      simp_rw [← htele]; exact hLw_sum.tendsto_sum_nat
    have hp := congrArg (fun φ : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ ↦
        φ ⟨slabMk x t, by simpa [space_slabMk] using hx⟩) (tendsto_nhds_unique hL_tend hr_tend)
    rw [resQSlabL_apply, resQSlabL_apply] at hp
    simpa [L, euclideanParabolicOperatorL_apply, restrictSlabHolder_apply] using hp
  · have t1 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, valueL (uSeq m)‖) atTop
        (𝓝 ‖valueL w‖) :=
      (continuous_norm.tendsto (valueL w)).comp
        (valueL.hasSum hu_summable.hasSum).tendsto_sum_nat
    have t2 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, spatialFDerivL (uSeq m)‖) atTop
        (𝓝 ‖spatialFDerivL w‖) :=
      (continuous_norm.tendsto (spatialFDerivL w)).comp
        (spatialFDerivL.hasSum hu_summable.hasSum).tendsto_sum_nat
    have t3 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, spatialSecondFDerivL (uSeq m)‖) atTop
        (𝓝 ‖spatialSecondFDerivL w‖) :=
      (continuous_norm.tendsto (spatialSecondFDerivL w)).comp
        (spatialSecondFDerivL.hasSum hu_summable.hasSum).tendsto_sum_nat
    have t4 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, timeDerivL (uSeq m)‖) atTop
        (𝓝 ‖timeDerivL w‖) :=
      (continuous_norm.tendsto (timeDerivL w)).comp
        (timeDerivL.hasSum hu_summable.hasSum).tendsto_sum_nat
    have h_tend := (t1.add t2).add (t3.add t4)
    have hw_bd : ‖w‖ ≤ 2 * C_P * ‖f‖ := by
      rw [ParabolicC2HolderSpace.norm_eq w]
      refine le_of_tendsto h_tend (Eventually.of_forall fun N ↦ ?_)
      have h_sum_le :
          ‖∑ m ∈ Finset.range N, valueL (uSeq m)‖ +
            ‖∑ m ∈ Finset.range N, spatialFDerivL (uSeq m)‖ +
            (‖∑ m ∈ Finset.range N, spatialSecondFDerivL (uSeq m)‖ +
              ‖∑ m ∈ Finset.range N, timeDerivL (uSeq m)‖) ≤
            ∑ m ∈ Finset.range N, ‖uSeq m‖ := by
        have h1 := norm_sum_le (Finset.range N) fun m ↦ valueL (uSeq m)
        have h2 := norm_sum_le (Finset.range N) fun m ↦ spatialFDerivL (uSeq m)
        have h3 := norm_sum_le (Finset.range N) fun m ↦ spatialSecondFDerivL (uSeq m)
        have h4 := norm_sum_le (Finset.range N) fun m ↦ timeDerivL (uSeq m)
        have hsum : (∑ m ∈ Finset.range N, ‖valueL (uSeq m)‖) +
            (∑ m ∈ Finset.range N, ‖spatialFDerivL (uSeq m)‖) +
            ((∑ m ∈ Finset.range N, ‖spatialSecondFDerivL (uSeq m)‖) +
              (∑ m ∈ Finset.range N, ‖timeDerivL (uSeq m)‖)) =
            ∑ m ∈ Finset.range N, ‖uSeq m‖ := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ (ParabolicC2HolderSpace.norm_eq (uSeq m)).symm
        linarith
      have h_cmp : ∑ m ∈ Finset.range N, ‖uSeq m‖ ≤
          ∑ m ∈ Finset.range N, C_P * (1 / 2 : ℝ) ^ m * ‖f‖ :=
        Finset.sum_le_sum fun m _ ↦ hu_bound m
      have h_val : (∑ m ∈ Finset.range N, C_P * (1 / 2 : ℝ) ^ m * ‖f‖) ≤ 2 * C_P * ‖f‖ := by
        calc ∑ m ∈ Finset.range N, C_P * (1 / 2 : ℝ) ^ m * ‖f‖
            = C_P * ‖f‖ * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ C_P * ‖f‖ * 2 := by
              gcongr
              exact (summable_geometric_two.sum_le_tsum (Finset.range N)
                (fun _ _ ↦ by positivity)).trans_eq tsum_geometric_two
          _ = 2 * C_P * ‖f‖ := by ring
      exact (h_sum_le.trans h_cmp).trans h_val
    exact hw_bd.trans (by nlinarith [norm_nonneg f])

private lemma rpow_half_inv_sixteen {c : ℝ} (hc : 0 ≤ c) :
    (1 / (16 * (c + 1) ^ 2)) ^ (1 / 2 : ℝ) = 1 / (4 * (c + 1)) := by
  rw [one_div, one_div, Real.inv_rpow (by positivity),
    show 16 * (c + 1) ^ 2 = (4 * (c + 1)) ^ 2 by ring,
    ← Real.rpow_two (4 * (c + 1)), ← Real.rpow_mul (by positivity)]
  norm_num

private lemma rpow_quarter_inv_256 {c : ℝ} (hc : 0 ≤ c) :
    (1 / (256 * (c + 1) ^ 4)) ^ (1 / 4 : ℝ) = 1 / (4 * (c + 1)) := by
  rw [one_div, one_div, Real.inv_rpow (by positivity),
    show 256 * (c + 1) ^ 4 = (4 * (c + 1)) ^ 4 by ring,
    ← Real.rpow_natCast (4 * (c + 1)) 4, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma domain_bdry_piece_step {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q)
    {lam Lam τ_max τ r : ℝ} (hτ_max_le : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max) (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    {hrr : r ≤ cov.rMax} (P_part : ScaleLatticePartition hn cov r hr hrr)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      IsUniformlyParabolicMatrix lam Lam (Matrix.of fun i j ↦ a i j (slabMk x t)))
    {C_pb K_fwd K_inv M_ψ : ℝ} (hCpb1 : 1 ≤ C_pb) (hKfwd1 : 1 ≤ K_fwd)
    (hKinv1 : 1 ≤ K_inv) (hMψ1 : 1 ≤ M_ψ)
    (hcov_pb : ∀ k (hk : k ∈ cov.idx) {τ' : ℝ} (hτ' : 0 < τ')
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ'),
      ∃ (h₁ : (0 : ℝ≥0) < 1 / 2) (h₂ : (1 / 2 : ℝ≥0) < 1),
        ‖compSmoothC2 h₁ h₂ (cov.fwdMap k hk)
          (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ' v‖ ≤ C_pb * ‖v‖)
    (hcov_derivs : ∀ k (hk : k ∈ cov.idx),
      (∀ x, ‖fderiv ℝ (cov.fwdMap k hk) x‖ ≤ K_fwd) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) x‖ ≤ K_fwd) ∧
      (∀ a' b', ‖fderiv ℝ (cov.fwdMap k hk) a' - fderiv ℝ (cov.fwdMap k hk) b'‖ ≤
        K_fwd * ‖a' - b'‖) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) b'‖ ≤ K_fwd * ‖a' - b'‖) ∧
      (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ K_inv * ‖y₁ - y₂‖) ∧
      (∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b'‖ ≤
        M_ψ * ‖a' - b'‖ ^ ((1 / 2 : ℝ≥0) : ℝ)))
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    {C_hs C_piece : ℝ} (hChs_pos : 0 < C_hs)
    (hChs_piece : C_hs * ((1 + 2 * M_ψ) * K_inv) ≤ C_piece)
    (hChs : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        IsUniformlyParabolicMatrix (lam / cov.bndK ^ 2) (Lam * cov.bndJ ^ 2) A →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, w (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', w (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL w (slabMk y t) -
                ∑ i, ∑ j, A i j *
                  spatialSecondFDerivL w (slabMk y t)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                f (slabMk y t)) ∧
            ‖w‖ ≤ C_hs * ‖f‖)
    {K_bdry_tau K_bdry_sup : ℝ} (hKbt_nn : 0 ≤ K_bdry_tau) (hKbs_nn : 0 ≤ K_bdry_sup)
    (hKbt_eq :
      (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n *
            ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
            (K_fwd + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) +
          (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
          C_pb = K_bdry_tau)
    (hKbs_eq :
      (n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
          C_pb = K_bdry_sup)
    (g : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ)
    (g_glob : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_glob_n : ‖g_glob‖ ≤ ‖g‖)
    (hg_glob0 : ∀ x ∈ frontier Q, g_glob (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (j : Fin n → ℤ) (hj : j ∈ P_part.bdryIdx) :
    ∃ u_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (slabMk x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        (∀ p : QSlab Q τ,
          (euclideanParabolicOperatorL half_le_one_nn
              (fun i l ↦ restrictSlabHolder hτ_tmax (a i l))
              (fun i ↦ restrictSlabHolder hτ_tmax (b i))
              (restrictSlabHolder hτ_tmax c) u_j -
            valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) * g_glob) p.val =
          err_j p.val) ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
            K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ := by
  have hτ1 : τ ≤ 1 := hτ_tmax.trans hτ_max_le
  have hj_u : j ∈ P_part.intIdx ∪ P_part.bdryIdx := Finset.mem_union_right _ hj
  let k := P_part.chartK j
  have hk := P_part.k_sel_mem j hj
  have hkbd := hcov_derivs k hk
  let C := cov.chart k hk
  let p_j := P_part.witPt j
  have hpj_b2 : p_j ∈ ball k (2 * cov.rad k) := P_part.bdry_ball_sub j hj
    (mem_closedBall.mpr (by
      rw [dist_eq_norm]
      have hsq_nn : 0 ≤ r * Real.sqrt n := by positivity
      exact (P_part.p_pt_dist j hj_u).trans (by linarith)))
  have hpj_b4 : p_j ∈ ball k (4 * cov.rad k) :=
    ball_subset_ball (by linarith [cov.rad_pos k hk]) hpj_b2
  have hy_j : C.e p_j ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
    ball_subset_closedBall (ball_subset_ball (by linarith [C.hR])
      (cov.ball4_maps_halfR k hk hpj_b4))
  let A_0 := Matrix.of fun i l ↦
    a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)
  let A_flat := Matrix.of fun m q ↦ ∑ i : Fin n, ∑ l : Fin n,
    chartJ C (C.e p_j) m i * A_0 i l * chartJ C (C.e p_j) q l
  have hAflat_par := isUniformlyParabolicMatrix_chartFrozen cov k hk hy_j
    (ha_par p_j (P_part.p_pt_mem_cl j hj_u)
      ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)
  have hinv_lip : LipschitzWith ⟨K_inv, by linarith only [hKinv1]⟩ (cov.invMap k hk) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hkbd.2.2.2.2.1 y₁ y₂
  let g_tilde := bdryChartForcing cov k hk hτ hinv_lip (by linarith only [hMψ1])
    hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.2 g_glob
  obtain ⟨v_j, hv_init, hv_bdy, hv_pde, hv_norm⟩ :=
    hChs hτ hτ1 A_flat hAflat_par g_tilde
      (bdryChartForcing_vanishes_bdy_zero cov k hk hτ hinv_lip (by linarith only [hMψ1])
        hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.2 g_glob hg_glob0)
  have hv_n : ‖v_j‖ ≤ C_piece * ‖g‖ := by
    have hgf := norm_bdryChartForcing_le cov k hk hτ
      (by exact_mod_cast hKinv1 : (1 : ℝ≥0) ≤ ⟨K_inv, by linarith only [hKinv1]⟩)
      hinv_lip hMψ1 hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.2 g_glob
    calc ‖v_j‖ ≤ C_hs * ‖g_tilde‖ := hv_norm
      _ ≤ C_hs * ((1 + 2 * M_ψ) * K_inv * ‖g_glob‖) :=
          mul_le_mul_of_nonneg_left hgf hChs_pos.le
      _ ≤ C_hs * ((1 + 2 * M_ψ) * K_inv) * ‖g‖ := by
          have hnn : 0 ≤ (1 + 2 * M_ψ) * K_inv :=
            mul_nonneg (by linarith only [hMψ1]) (by linarith only [hKinv1])
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_glob_n hnn)
            hChs_pos.le).trans_eq (mul_assoc _ _ _).symm
      _ ≤ C_piece * ‖g‖ := mul_le_mul_of_nonneg_right hChs_piece (norm_nonneg g)
  obtain ⟨w_j, hw_j_eq⟩ : ∃ w_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ, w_j = compSmoothC2 half_pos_nn half_lt_one_nn
      (cov.fwdMap k hk) (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ
      v_j := ⟨_, rfl⟩
  have hw_n : ‖w_j‖ ≤ C_pb * ‖v_j‖ := by
    obtain ⟨h₁, h₂, hbd⟩ := hcov_pb k hk hτ v_j
    have hcongr : w_j = compSmoothC2 h₁ h₂ (cov.fwdMap k hk)
        (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ v_j := by
      rw [hw_j_eq, Subsingleton.elim half_pos_nn h₁, Subsingleton.elim half_lt_one_nn h₂]
    rwa [hcongr]
  obtain ⟨err_j, herr_supp, herr_eq, herr_n, herr_sup⟩ := bdry_piece_estimate cov k hk
    hKfwd1 hkbd.1 hkbd.2.1 hkbd.2.2.1 hkbd.2.2.2.1 hτ_max_le hτ hτ_tmax
    hr hr1 a b c M_a0 M_b M_c hMa0 hMb hMc ha_bd hb_bd hc_bd
    p_j j (P_part.p_pt_dist j hj_u)
    (P_part.bdry_ball_sub j hj) v_j hv_init (by rw [← hw_j_eq]; exact hw_n) g_glob g_tilde
    (fun x hx t ↦ bdryChartForcing_eq_on_ball cov k hk hτ hinv_lip
      (by linarith only [hMψ1]) hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1
      hkbd.2.2.2.2.2.2.2 g_glob hx t)
    (fun y hy t ↦ by simpa [A_flat, A_0] using hv_pde y hy t)
  obtain ⟨u_j, hu_j_eq⟩ : ∃ u_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ, u_j = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
      half_le_one_nn (domainBumpC2 hτ hr j) w_j := ⟨_, rfl⟩
  refine ⟨u_j, err_j, fun x ↦ ?_, fun x hx t ↦ ?_, ?_, herr_supp, ?_, ?_, ?_⟩
  · rw [hu_j_eq, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', domainBumpC2_apply, hw_j_eq, compSmoothC2_apply,
      slabSpaceMap_slabMk, hv_init, mul_zero]
  · by_cases hmem : x ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)
    · have hx_b2 : x ∈ ball k (2 * cov.rad k) := P_part.bdry_ball_sub j hj hmem
      have hx_b4 : x ∈ ball k (4 * cov.rad k) :=
        ball_subset_ball (by linarith [cov.rad_pos k hk]) hx_b2
      have hy_b : C.e x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
        ball_subset_ball (by linarith [C.hR]) (cov.ball4_maps_halfR k hk hx_b4)
      have hlast : (C.e x) (lastIdx hn) = 0 := by
        have h := (C.symm_mem_frontier_iff (C.e x) hy_b).mp (by
          rwa [C.e.left_inv (cov.ball4_sub_source k hk hx_b4)])
        have hidx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
          Fin.ext (lastIdx_val hn).symm
        rwa [← hidx]
      have hv0' : v_j (slabMk (cov.fwdMap k hk x) t) = 0 := by
        rw [cov.fwdMap_eq k hk (ball_subset_closedBall hx_b2)]; exact hv_bdy (C.e x) hlast t
      rw [hu_j_eq, ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.mul_apply', domainBumpC2_apply, hw_j_eq, compSmoothC2_apply,
        slabSpaceMap_slabMk, hv0', mul_zero]
    · have h0 := (domainBump_zero_outside hr j hmem).1
      rw [hu_j_eq, ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.mul_apply', domainBumpC2_apply, space_slabMk, h0, zero_mul]
  · have h1 := ContinuousLinearMap.norm_compParabolicC2Holder₂_apply_le
      (ContinuousLinearMap.mul ℝ ℝ) (hα := half_le_one_nn) (domainBumpC2 hτ hr j) w_j
    rw [← hu_j_eq] at h1
    have hCpb_nn : 0 ≤ C_pb := by linarith [hCpb1]
    have hw_bd : ‖w_j‖ ≤ C_pb * (C_piece * ‖g‖) :=
      hw_n.trans (mul_le_mul_of_nonneg_left hv_n hCpb_nn)
    have hdb_le := norm_domainBumpC2_le hτ hr j
    have ha2 : 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖domainBumpC2 hτ hr j‖ ≤
        1200 * (1 + 3 * domainBumpBound n r) := by
      calc 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖domainBumpC2 hτ hr j‖
          ≤ 1200 * 1 * ‖domainBumpC2 hτ hr j‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left norm_mulCLM_le (by norm_num)) (norm_nonneg _)
        _ = 1200 * ‖domainBumpC2 hτ hr j‖ := by ring
        _ ≤ 1200 * (1 + 3 * domainBumpBound n r) :=
            mul_le_mul_of_nonneg_left hdb_le (by norm_num)
    have h0_nn : 0 ≤ 1200 * (1 + 3 * domainBumpBound n r) :=
      le_trans (mul_nonneg (by norm_num) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hdb_le (by norm_num))
    exact h1.trans <|
      ((mul_le_mul_of_nonneg_right ha2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hw_bd h0_nn)).trans_eq (by ring)
  · intro p
    have h := herr_eq p
    rwa [← hw_j_eq, ← hu_j_eq] at h
  · rw [hKbt_eq] at herr_n
    have hkb_nn : 0 ≤ (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_fwd))
          hMa0) (Real.rpow_nonneg (by positivity) _)))
        (by linarith [hKfwd1])) (Real.rpow_nonneg hr.le _))
        (mul_nonneg hKbt_nn (Real.rpow_nonneg hτ.le _))
    exact herr_n.trans ((mul_le_mul_of_nonneg_left hv_n hkb_nn).trans
      (le_of_eq (mul_assoc _ _ _).symm))
  · rw [hKbs_eq] at herr_sup
    have hkbs_nn : 0 ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) :=
      mul_nonneg hKbs_nn (Real.rpow_nonneg hτ.le _)
    exact herr_sup.trans ((mul_le_mul_of_nonneg_left hv_n hkbs_nn).trans
      (le_of_eq (mul_assoc _ _ _).symm))

private lemma domain_int_piece_step {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSmoothBoundedDomain Q) (cov : SmoothBoundaryChartCover hn Q)
    {lam Lam τ_max τ r : ℝ} (hτ_max_le : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max) (hr : 0 < r)
    {hrr : r ≤ cov.rMax} (P_part : ScaleLatticePartition hn cov r hr hrr)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      IsUniformlyParabolicMatrix lam Lam (Matrix.of fun i j ↦ a i j (slabMk x t)))
    {C_pb : ℝ} (hCpb1 : 1 ≤ C_pb)
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    {C_piece : ℝ} (hCpiece_pos : 0 < C_piece)
    (hCau_sol : ∀ (A_j : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ) →
      (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i l, ‖A_j i l‖ ≤ M_a0) →
      ∀ (g_glob : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        ∃ v_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, v_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (euclideanParabolicOperatorL half_le_one_nn A_j 0 0) v_j = g_glob ∧
          ‖v_j‖ ≤ C_piece * ‖g_glob‖)
    {K_int_tau K_int_sup : ℝ} (hKit_nn : 0 ≤ K_int_tau) (hKis_nn : 0 ≤ K_int_sup)
    (hKit_eq :
      (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
          M_a0 * (1 + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) =
      K_int_tau)
    (hKis_eq :
      (n : ℝ) ^ 2 * (2 * M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) =
      K_int_sup)
    (g : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ)
    (g_glob : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_glob_n : ‖g_glob‖ ≤ ‖g‖)
    (j : Fin n → ℤ) (hj : j ∈ P_part.intIdx) :
    ∃ u_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (slabMk x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        euclideanParabolicOperatorL (ht := hτ) half_le_one_nn
            (fun i l ↦ restrictSlabHolder hτ_tmax (a i l))
            (fun i ↦ restrictSlabHolder hτ_tmax (b i))
            (restrictSlabHolder hτ_tmax c) u_j -
          valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) * g_glob = err_j ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
          K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ := by
  have hj_u : j ∈ P_part.intIdx ∪ P_part.bdryIdx := Finset.mem_union_left _ hj
  let p_j := P_part.witPt j
  let A_j := fun i l ↦ HolderSpace.const (α := (1 / 2 : ℝ≥0))
    (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩))
  have hAj_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ := fun p ξ ↦ by
    have hq := (isUniformlyParabolicMatrix_iff.mp (ha_par p_j (P_part.p_pt_mem_cl j hj_u)
      ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)).2.2.2 ξ |>.1
    rw [matrix_toQuadraticForm'_eq_sum]
    simpa [A_j, HolderSpace.const_apply] using hq
  have hAj_up : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun p ξ ↦ by
    have hq := (isUniformlyParabolicMatrix_iff.mp (ha_par p_j (P_part.p_pt_mem_cl j hj_u)
      ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)).2.2.2 ξ |>.2
    rw [matrix_toQuadraticForm'_eq_sum]
    simpa [A_j, HolderSpace.const_apply] using hq
  have hAj_bd : ∀ i l, ‖A_j i l‖ ≤ M_a0 := fun i l ↦
    (HolderSpace.norm_const_le _).trans (by
      simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l))
  obtain ⟨v_j, hv0, hv_pde, hv_n0⟩ := hCau_sol A_j hAj_low hAj_up hAj_bd g_glob
  have hv_norm : ‖v_j‖ ≤ C_piece * ‖g‖ :=
    hv_n0.trans (mul_le_mul_of_nonneg_left hg_glob_n hCpiece_pos.le)
  obtain ⟨err_j, herr_supp, herr_eq, herr_n, herr_sup⟩ := int_piece_estimate hτ_max_le
    hτ hτ_tmax hr a b c M_a0 M_b M_c hMa0 hMc ha_bd hb_bd hc_bd p_j j
    (P_part.p_pt_dist j hj_u) v_j hv0 g_glob hv_pde
  let u_j := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ half_le_one_nn
    (domainBumpC2 hτ hr j) v_j
  refine ⟨u_j, err_j, fun x ↦ by simp [u_j, hv0 x], fun x hx t ↦ ?_, ?_, herr_supp,
    herr_eq, ?_, ?_⟩
  · have hnot : x ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) := fun hm ↦
      Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hQ.isOpen)
        hx (P_part.int_ball_sub_Q j hj hm)
    have h0 := (domainBump_zero_outside hr j hnot).1
    dsimp only [u_j]
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', domainBumpC2_apply, space_slabMk, h0, zero_mul]
  · have h1 := ContinuousLinearMap.norm_compParabolicC2Holder₂_apply_le
      (ContinuousLinearMap.mul ℝ ℝ) (hα := half_le_one_nn) (domainBumpC2 hτ hr j) v_j
    have hDB_nn : 0 ≤ domainBumpBound n r := domainBumpBound_nonneg hr
    dsimp only [u_j]
    calc ‖(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ half_le_one_nn
          (domainBumpC2 hτ hr j) v_j‖
        ≤ 1200 * 1 * (1 + 3 * domainBumpBound n r) * (C_piece * ‖g‖) :=
          h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left norm_mulCLM_le
            (by norm_num)) (norm_domainBumpC2_le hτ hr j) (norm_nonneg _) (by norm_num))
            hv_norm (norm_nonneg _) (by positivity))
      _ = 1200 * (1 + 3 * domainBumpBound n r) * 1 * C_piece * ‖g‖ := by ring
      _ ≤ 1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖ := by
          have hnn : 0 ≤ 1200 * (1 + 3 * domainBumpBound n r) := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCpb1 hnn) hCpiece_pos.le)
            (norm_nonneg g)
  · rw [hKit_eq] at herr_n
    have hnn : 0 ≤ (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        K_int_tau * τ ^ (1 / 4 : ℝ) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 2) hMa0)
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hr.le _))
        (mul_nonneg hKit_nn (Real.rpow_nonneg hτ.le _))
    exact herr_n.trans ((mul_le_mul_of_nonneg_left hv_norm hnn).trans_eq (mul_assoc _ _ _).symm)
  · rw [hKis_eq] at herr_sup
    have hnn : 0 ≤ K_int_sup * τ ^ (1 / 4 : ℝ) := mul_nonneg hKis_nn (Real.rpow_nonneg hτ.le _)
    exact herr_sup.trans ((mul_le_mul_of_nonneg_left hv_norm hnn).trans_eq (mul_assoc _ _ _).symm)

private lemma sum_attach_parabolic_norm_le {τ : ℝ} {hτ : 0 < τ} {ι : Type*}
    (s : Finset ι)
    (u : (j : ι) → j ∈ s → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {S : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hS : S = ∑ j ∈ s.attach, u j.val j.property) {M : ℝ} (hbd : ∀ j (hj : j ∈ s), ‖u j hj‖ ≤ M) :
    ‖valueL S‖ + ‖spatialFDerivL S‖ + (‖spatialSecondFDerivL S‖ + ‖timeDerivL S‖) ≤
      (s.card : ℝ) * M := by
  rw [hS, map_sum, map_sum, map_sum, map_sum]
  have ha := norm_sum_le s.attach fun j ↦ valueL (u j.val j.property)
  have hb := norm_sum_le s.attach fun j ↦ spatialFDerivL (u j.val j.property)
  have hc := norm_sum_le s.attach fun j ↦ spatialSecondFDerivL (u j.val j.property)
  have hd := norm_sum_le s.attach fun j ↦ timeDerivL (u j.val j.property)
  have hsum : (∑ j ∈ s.attach, ‖valueL (u j.val j.property)‖) +
      (∑ j ∈ s.attach, ‖spatialFDerivL (u j.val j.property)‖) +
      ((∑ j ∈ s.attach, ‖spatialSecondFDerivL (u j.val j.property)‖) +
        (∑ j ∈ s.attach, ‖timeDerivL (u j.val j.property)‖)) =
      ∑ j ∈ s.attach, ‖u j.val j.property‖ := by
    have hnorm (j : { x // x ∈ s }) :
        ‖valueL (u j.val j.property)‖ + ‖spatialFDerivL (u j.val j.property)‖ +
          (‖spatialSecondFDerivL (u j.val j.property)‖ + ‖timeDerivL (u j.val j.property)‖) =
          ‖u j.val j.property‖ :=
      (ParabolicC2HolderSpace.norm_eq (u j.val j.property)).symm
    simp only [← Finset.sum_add_distrib, hnorm]
  have hsum_bd : (∑ j ∈ s.attach, ‖u j.val j.property‖) ≤ (s.card : ℝ) * M :=
    (Finset.sum_le_sum fun j _ ↦ hbd j.val j.property).trans_eq (by simp)
  exact ((add_le_add (add_le_add ha hb) (add_le_add hc hd)).trans_eq hsum).trans hsum_bd

private lemma domain_neumann_err_bound {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q)
    (N_ov : ℕ) (hNov : ∀ {r : ℝ}, 0 < r → ∀ (J : Finset (Fin n → ℤ))
      (x y : EuclideanSpace ℝ (Fin n)), ‖x - y‖ ≤ r →
      ∃ F : Finset (Fin n → ℤ), F ⊆ J ∧ F.card ≤ N_ov ∧
        ∀ j ∈ J, (x ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ∨
          y ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)) → j ∈ F)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) {hrr : r ≤ cov.rMax}
    (P_part : ScaleLatticePartition hn cov r hr hrr)
    {K_fwd M_a0 C_piece K_int_tau K_int_sup K_bdry_tau K_bdry_sup C_lead C_tau : ℝ}
    (hKfwd1 : 1 ≤ K_fwd) (hMa0 : 0 ≤ M_a0) (hCpiece_pos : 0 < C_piece)
    (hKit_nn : 0 ≤ K_int_tau) (hKis_nn : 0 ≤ K_int_sup)
    (hKbt_nn : 0 ≤ K_bdry_tau) (hKbs_nn : 0 ≤ K_bdry_sup)
    (hClead_eq :
      (N_ov : ℝ) * (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * C_piece +
      (N_ov : ℝ) * (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * C_piece = C_lead)
    (hCtau_eq :
      ((N_ov : ℝ) * K_int_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_int_sup +
        (N_ov : ℝ) * K_bdry_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_bdry_sup) *
        C_piece = C_tau)
    (hClead_r : C_lead * r ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hCtau_tau : C_tau * τ ^ (1 / 4 : ℝ) ≤ 1 / 4)
    (L : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ]
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (g : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ)
    (g_glob : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_glob : ∀ p : QSlab Q τ, g_glob p.val = g p)
    (u_int : (j : Fin n → ℤ) → j ∈ P_part.intIdx →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (err_int : (j : Fin n → ℤ) → j ∈ P_part.intIdx →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hu_int_supp : ∀ j (hj : j ∈ P_part.intIdx) p,
      p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
        err_int j hj p = 0)
    (hu_int_eq : ∀ j (hj : j ∈ P_part.intIdx),
      L (u_int j hj) - valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) * g_glob =
        err_int j hj)
    (hu_int_n : ∀ j (hj : j ∈ P_part.intIdx),
      ‖err_int j hj‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (hu_int_sup : ∀ j (hj : j ∈ P_part.intIdx),
      ‖(err_int j hj).toBoundedContinuousFunction‖ ≤
        K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖)
    (u_bdry : (j : Fin n → ℤ) → j ∈ P_part.bdryIdx →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (err_bdry : (j : Fin n → ℤ) → j ∈ P_part.bdryIdx →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hu_bdry_supp : ∀ j (hj : j ∈ P_part.bdryIdx) p,
      p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
        err_bdry j hj p = 0)
    (hu_bdry_eq : ∀ j (hj : j ∈ P_part.bdryIdx) (p : QSlab Q τ),
      (L (u_bdry j hj) - valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) * g_glob) p.val =
        err_bdry j hj p.val)
    (hu_bdry_n : ∀ j (hj : j ∈ P_part.bdryIdx),
      ‖err_bdry j hj‖ ≤
        ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
          K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (hu_bdry_sup : ∀ j (hj : j ∈ P_part.bdryIdx),
      ‖(err_bdry j hj).toBoundedContinuousFunction‖ ≤
        K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖)
    {U_int U_bdry u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hU_int_eq : U_int = ∑ j ∈ P_part.intIdx.attach, u_int j.val j.property)
    (hU_bdry_eq : U_bdry = ∑ j ∈ P_part.bdryIdx.attach, u_bdry j.val j.property)
    (hu_eq : u = U_int + U_bdry) :
    ‖resQSlabL (L u) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  classical
  let E_int : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ j ∈ P_part.intIdx, if hj : j ∈ P_part.intIdx then err_int j hj else 0
  let E_bdry : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ j ∈ P_part.bdryIdx, if hj : j ∈ P_part.bdryIdx then err_bdry j hj else 0
  have hres_eq : resQSlabL (L u) - g = resQSlabL (E_int + E_bdry) := by
    ext p
    rw [HolderSpace.sub_apply, resQSlabL_apply, resQSlabL_apply]
    have hL_sum : L u =
        (∑ j ∈ P_part.intIdx.attach, L (u_int j.val j.property)) +
          (∑ j ∈ P_part.bdryIdx.attach, L (u_bdry j.val j.property)) := by
      rw [hu_eq, hU_int_eq, hU_bdry_eq, map_add, map_sum, map_sum]
    have hg_part : g p =
        (∑ j ∈ P_part.intIdx.attach,
            (valueHolderL half_le_one_nn (domainBumpC2 hτ hr j.val) * g_glob) p.val) +
          (∑ j ∈ P_part.bdryIdx.attach,
            (valueHolderL half_le_one_nn (domainBumpC2 hτ hr j.val) * g_glob) p.val) := by
      have hsum_bump := P_part.sum_eta_eq_one p.val.val.space p.property
      rw [Finset.sum_union P_part.disjoint_J] at hsum_bump
      have hgp : g_glob p.val = g p := hg_glob p
      simp only [HolderSpace.mul_apply, valueHolderL_apply, domainBumpC2_apply, hgp,
        ← Finset.sum_mul,
        Finset.sum_attach P_part.intIdx (fun j ↦ domainLatticeBump r j p.val.val.space),
        Finset.sum_attach P_part.bdryIdx (fun j ↦ domainLatticeBump r j p.val.val.space),
        ← add_mul, hsum_bump, one_mul]
    rw [hL_sum, HolderSpace.add_apply, HolderSpace.sum_apply, HolderSpace.sum_apply, hg_part]
    have h1 : (∑ j ∈ P_part.intIdx.attach, L (u_int j.val j.property) p.val) -
        (∑ j ∈ P_part.intIdx.attach,
          (valueHolderL half_le_one_nn (domainBumpC2 hτ hr j.val) * g_glob) p.val) =
        E_int p.val := by
      rw [← Finset.sum_sub_distrib]
      simp only [E_int, HolderSpace.sum_apply]
      rw [← Finset.sum_attach P_part.intIdx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.property, ↓reduceDIte, ← hu_int_eq j.val j.property, HolderSpace.sub_apply]
    have h2 : (∑ j ∈ P_part.bdryIdx.attach, L (u_bdry j.val j.property) p.val) -
        (∑ j ∈ P_part.bdryIdx.attach,
          (valueHolderL half_le_one_nn (domainBumpC2 hτ hr j.val) * g_glob) p.val) =
        E_bdry p.val := by
      rw [← Finset.sum_sub_distrib]
      simp only [E_bdry, HolderSpace.sum_apply]
      rw [← Finset.sum_attach P_part.bdryIdx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.property, ↓reduceDIte]
      exact hu_bdry_eq j.val j.property p
    rw [HolderSpace.add_apply, ← h1, ← h2]; ring
  have hMintH : 0 ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
      K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg n) 2) hMa0)
      (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hr.le _))
      (mul_nonneg hKit_nn (Real.rpow_nonneg hτ.le _))) hCpiece_pos.le) (norm_nonneg g)
  have hMintSup : 0 ≤ K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hKis_nn (Real.rpow_nonneg hτ.le _))
      hCpiece_pos.le) (norm_nonneg g)
  have hEint_n := norm_sum_finiteOverlap_le (α := (1 / 2 : ℝ≥0)) hr P_part.intIdx
    (fun j ↦ if hj : j ∈ P_part.intIdx then err_int j hj else 0)
    (fun j ↦ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n))
    (fun j hj p hp ↦ by simp only [hj, ↓reduceDIte]; exact hu_int_supp j hj p hp)
    N_ov (fun x y hxy ↦ hNov hr P_part.intIdx x y hxy)
    (M_H := ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
      K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (M_sup := K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖) hMintH hMintSup
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_int_n j hj)
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_int_sup j hj)
  have hMbdryH : 0 ≤ ((n : ℝ) ^ 4 *
      (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) * K_fwd * r ^ (1 / 2 : ℝ) +
      K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg n) 4)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_fwd)) hMa0)
        (Real.rpow_nonneg (by positivity) _)))
      (by linarith [hKfwd1])) (Real.rpow_nonneg hr.le _))
      (mul_nonneg hKbt_nn (Real.rpow_nonneg hτ.le _))) hCpiece_pos.le) (norm_nonneg g)
  have hMbdrySup : 0 ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hKbs_nn (Real.rpow_nonneg hτ.le _))
      hCpiece_pos.le) (norm_nonneg g)
  have hEbdry_n := norm_sum_finiteOverlap_le (α := (1 / 2 : ℝ≥0)) hr P_part.bdryIdx
    (fun j ↦ if hj : j ∈ P_part.bdryIdx then err_bdry j hj else 0)
    (fun j ↦ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n))
    (fun j hj p hp ↦ by simp only [hj, ↓reduceDIte]; exact hu_bdry_supp j hj p hp)
    N_ov (fun x y hxy ↦ hNov hr P_part.bdryIdx x y hxy)
    (M_H := ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
      K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (M_sup := K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖) hMbdryH hMbdrySup
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_bdry_n j hj)
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_bdry_sup j hj)
  rw [hres_eq]
  calc ‖resQSlabL (E_int + E_bdry)‖ ≤ ‖E_int + E_bdry‖ := norm_resQSlabL_le _
    _ ≤ ‖E_int‖ + ‖E_bdry‖ := norm_add_le _ _
    _ ≤ (C_lead * r ^ (1 / 2 : ℝ) + C_tau * τ ^ (1 / 4 : ℝ)) * ‖g‖ := by
        have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        have hsum := add_le_add hEint_n hEbdry_n
        rw [hcoe] at hsum
        rw [← hClead_eq, ← hCtau_eq]
        exact hsum.trans_eq (by ring)
    _ ≤ (1 / 4 + 1 / 4) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hClead_r hCtau_tau) (norm_nonneg g)
    _ = (1 / 2 : ℝ) * ‖g‖ := by norm_num

private lemma domain_neumann_step {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSmoothBoundedDomain Q) (hQ_ne : Q.Nonempty) (cov : SmoothBoundaryChartCover hn Q)
    (N_ov : ℕ) (hNov : ∀ {r : ℝ}, 0 < r → ∀ (J : Finset (Fin n → ℤ))
      (x y : EuclideanSpace ℝ (Fin n)), ‖x - y‖ ≤ r →
      ∃ F : Finset (Fin n → ℤ), F ⊆ J ∧ F.card ≤ N_ov ∧
        ∀ j ∈ J, (x ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ∨
          y ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)) → j ∈ F)
    {lam Lam τ_max τ r : ℝ} (hτ_max_le : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max) (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    {hrr : r ≤ cov.rMax} (P_part : ScaleLatticePartition hn cov r hr hrr)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      IsUniformlyParabolicMatrix lam Lam (Matrix.of fun i j ↦ a i j (slabMk x t)))
    {C_pb K_fwd K_inv M_ψ : ℝ} (hCpb1 : 1 ≤ C_pb) (hKfwd1 : 1 ≤ K_fwd)
    (hKinv1 : 1 ≤ K_inv) (hMψ1 : 1 ≤ M_ψ)
    (hcov_pb : ∀ k (hk : k ∈ cov.idx) {τ' : ℝ} (hτ' : 0 < τ')
      (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ'),
      ∃ (h₁ : (0 : ℝ≥0) < 1 / 2) (h₂ : (1 / 2 : ℝ≥0) < 1),
        ‖compSmoothC2 h₁ h₂ (cov.fwdMap k hk)
          (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ' v‖ ≤ C_pb * ‖v‖)
    (hcov_derivs : ∀ k (hk : k ∈ cov.idx),
      (∀ x, ‖fderiv ℝ (cov.fwdMap k hk) x‖ ≤ K_fwd) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) x‖ ≤ K_fwd) ∧
      (∀ a' b', ‖fderiv ℝ (cov.fwdMap k hk) a' - fderiv ℝ (cov.fwdMap k hk) b'‖ ≤
        K_fwd * ‖a' - b'‖) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) b'‖ ≤ K_fwd * ‖a' - b'‖) ∧
      (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ K_inv * ‖y₁ - y₂‖) ∧
      (∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b'‖ ≤
        M_ψ * ‖a' - b'‖ ^ ((1 / 2 : ℝ≥0) : ℝ)))
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    {C_hs C_piece : ℝ} (hChs_pos : 0 < C_hs) (hCpiece_pos : 0 < C_piece)
    (hChs_piece : C_hs * ((1 + 2 * M_ψ) * K_inv) ≤ C_piece)
    (hChs : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        IsUniformlyParabolicMatrix (lam / cov.bndK ^ 2) (Lam * cov.bndJ ^ 2) A →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, w (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', w (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL w (slabMk y t) -
                ∑ i, ∑ j, A i j *
                  spatialSecondFDerivL w (slabMk y t)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                f (slabMk y t)) ∧
            ‖w‖ ≤ C_hs * ‖f‖)
    (hCau_sol : ∀ (A_j : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ) →
      (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i l, ‖A_j i l‖ ≤ M_a0) →
      ∀ (g_glob : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        ∃ v_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, v_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (euclideanParabolicOperatorL half_le_one_nn A_j 0 0) v_j = g_glob ∧
          ‖v_j‖ ≤ C_piece * ‖g_glob‖)
    {K_int_tau K_int_sup K_bdry_tau K_bdry_sup C_lead C_tau C_P : ℝ}
    (hKit_nn : 0 ≤ K_int_tau) (hKis_nn : 0 ≤ K_int_sup)
    (hKbt_nn : 0 ≤ K_bdry_tau) (hKbs_nn : 0 ≤ K_bdry_sup)
    (hKit_eq :
      (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
          M_a0 * (1 + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) =
      K_int_tau)
    (hKis_eq :
      (n : ℝ) ^ 2 * (2 * M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) =
      K_int_sup)
    (hKbt_eq :
      (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n *
            ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
            (K_fwd + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) +
          (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
          C_pb = K_bdry_tau)
    (hKbs_eq :
      (n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
          C_pb = K_bdry_sup)
    (hClead_eq :
      (N_ov : ℝ) * (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * C_piece +
      (N_ov : ℝ) * (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * C_piece = C_lead)
    (hCtau_eq :
      ((N_ov : ℝ) * K_int_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_int_sup +
        (N_ov : ℝ) * K_bdry_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_bdry_sup) *
        C_piece = C_tau)
    (hCP_eq : ((P_part.intIdx.card : ℝ) + (P_part.bdryIdx.card : ℝ)) *
      (1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece) = C_P)
    (hClead_r : C_lead * r ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hCtau_tau : C_tau * τ ^ (1 / 4 : ℝ) ≤ 1 / 4)
    (g : HolderSpace (1 / 2 : ℝ≥0) (QSlab Q τ) ℝ)
    (hg0 : ∀ x (hx : x ∈ frontier Q),
      g ⟨slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩,
        by simpa [space_slabMk] using frontier_subset_closure hx⟩ = 0) :
    ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x, u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (slabMk x t) = 0) ∧
      ‖u‖ ≤ C_P * ‖g‖ ∧
      ‖resQSlabL (euclideanParabolicOperatorL half_le_one_nn
        (fun i j ↦ restrictSlabHolder hτ_tmax (a i j))
        (fun i ↦ restrictSlabHolder hτ_tmax (b i))
        (restrictSlabHolder hτ_tmax c) u) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  classical
  let L : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ]
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    euclideanParabolicOperatorL (ht := hτ) half_le_one_nn
      (fun i j ↦ restrictSlabHolder hτ_tmax (a i j))
      (fun i ↦ restrictSlabHolder hτ_tmax (b i))
      (restrictSlabHolder hτ_tmax c)
  let g_glob := mcshaneQSlabExt half_pos_nn half_le_one_nn hQ_ne hτ g
  have hg_glob_n : ‖g_glob‖ ≤ ‖g‖ :=
    norm_mcshaneQSlabExt_le half_pos_nn half_le_one_nn hQ_ne hτ g
  have hg_glob0 : ∀ x ∈ frontier Q, g_glob (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 :=
    fun x hx ↦ by
      rw [mcshaneQSlabExt_apply_mem half_pos_nn half_le_one_nn hQ_ne hτ g
        (by simpa [space_slabMk] using frontier_subset_closure hx)]
      exact hg0 x hx
  have hint_j : ∀ j ∈ P_part.intIdx, ∃ u_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (slabMk x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        L u_j - valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) * g_glob = err_j ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
          K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    fun j hj ↦ domain_int_piece_step hQ cov hτ_max_le hτ hτ_tmax hr P_part a b c ha_par hCpb1
      hMa0 hMc ha_bd hb_bd hc_bd hCpiece_pos hCau_sol hKit_nn hKis_nn hKit_eq hKis_eq
      g g_glob hg_glob_n j hj
  have hbdry_j : ∀ j ∈ P_part.bdryIdx, ∃ u_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (slabMk x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        (∀ p : QSlab Q τ, (L u_j - valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) *
          g_glob) p.val = err_j p.val) ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
            K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    fun j hj ↦ domain_bdry_piece_step cov hτ_max_le hτ hτ_tmax hr hr1 P_part a b c ha_par
      hCpb1 hKfwd1 hKinv1 hMψ1 hcov_pb hcov_derivs hMa0
      ((Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ norm_nonneg (b i)).trans hb_bd)
      hMc ha_bd hb_bd hc_bd hChs_pos hChs_piece hChs hKbt_nn hKbs_nn hKbt_eq hKbs_eq g g_glob
      hg_glob_n hg_glob0 j hj
  choose u_int err_int hu_int using hint_j
  choose u_bdry err_bdry hu_bdry using hbdry_j
  obtain ⟨U_int, hU_int_eq⟩ : ∃ U_int : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      U_int = ∑ j ∈ P_part.intIdx.attach, u_int j.val j.property := ⟨_, rfl⟩
  obtain ⟨U_bdry, hU_bdry_eq⟩ : ∃ U_bdry : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      U_bdry = ∑ j ∈ P_part.bdryIdx.attach, u_bdry j.val j.property := ⟨_, rfl⟩
  obtain ⟨u, hu_eq⟩ : ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ, u = U_int + U_bdry := ⟨_, rfl⟩
  refine ⟨u, fun x ↦ ?_, fun x hx t ↦ ?_, ?_, ?_⟩
  · have h1 : U_int (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
      rw [hU_int_eq, ← ParabolicC2HolderSpace.valueL_apply, map_sum, bcf_sum_apply,
        Finset.sum_eq_zero]
      intro j _; exact (hu_int j.val j.property).1 x
    have h2 : U_bdry (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
      rw [hU_bdry_eq, ← ParabolicC2HolderSpace.valueL_apply, map_sum, bcf_sum_apply,
        Finset.sum_eq_zero]
      intro j _; exact (hu_bdry j.val j.property).1 x
    rw [hu_eq, ParabolicC2HolderSpace.add_apply, h1, h2, add_zero]
  · have h1 : U_int (slabMk x t) = 0 := by
      rw [hU_int_eq, ← ParabolicC2HolderSpace.valueL_apply, map_sum, bcf_sum_apply,
        Finset.sum_eq_zero]
      intro j _; exact (hu_int j.val j.property).2.1 x hx t
    have h2 : U_bdry (slabMk x t) = 0 := by
      rw [hU_bdry_eq, ← ParabolicC2HolderSpace.valueL_apply, map_sum, bcf_sum_apply,
        Finset.sum_eq_zero]
      intro j _; exact (hu_bdry j.val j.property).2.1 x hx t
    rw [hu_eq, ParabolicC2HolderSpace.add_apply, h1, h2, add_zero]
  · have h1 : ‖valueL U_int‖ + ‖spatialFDerivL U_int‖ +
        (‖spatialSecondFDerivL U_int‖ + ‖timeDerivL U_int‖) ≤
        (P_part.intIdx.card : ℝ) *
          (1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖) :=
      sum_attach_parabolic_norm_le P_part.intIdx (fun j hj ↦ u_int j hj) hU_int_eq
        fun j hj ↦ (hu_int j hj).2.2.1
    have h2 : ‖valueL U_bdry‖ + ‖spatialFDerivL U_bdry‖ +
        (‖spatialSecondFDerivL U_bdry‖ + ‖timeDerivL U_bdry‖) ≤
        (P_part.bdryIdx.card : ℝ) *
          (1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖) :=
      sum_attach_parabolic_norm_le P_part.bdryIdx (fun j hj ↦ u_bdry j hj) hU_bdry_eq
        fun j hj ↦ (hu_bdry j hj).2.2.1
    rw [ParabolicC2HolderSpace.norm_eq u, hu_eq, map_add, map_add, map_add, map_add]
    have ha := norm_add_le (valueL U_int) (valueL U_bdry)
    have hb := norm_add_le (spatialFDerivL U_int) (spatialFDerivL U_bdry)
    have hc := norm_add_le (spatialSecondFDerivL U_int) (spatialSecondFDerivL U_bdry)
    have hd := norm_add_le (timeDerivL U_int) (timeDerivL U_bdry)
    have hsep : (‖valueL U_int‖ + ‖valueL U_bdry‖) +
          (‖spatialFDerivL U_int‖ + ‖spatialFDerivL U_bdry‖) +
          ((‖spatialSecondFDerivL U_int‖ + ‖spatialSecondFDerivL U_bdry‖) +
            (‖timeDerivL U_int‖ + ‖timeDerivL U_bdry‖)) =
        (‖valueL U_int‖ + ‖spatialFDerivL U_int‖ +
            (‖spatialSecondFDerivL U_int‖ + ‖timeDerivL U_int‖)) +
          (‖valueL U_bdry‖ + ‖spatialFDerivL U_bdry‖ +
            (‖spatialSecondFDerivL U_bdry‖ + ‖timeDerivL U_bdry‖)) := by
      rw [add_add_add_comm ‖valueL U_int‖ ‖valueL U_bdry‖,
        add_add_add_comm ‖spatialSecondFDerivL U_int‖ ‖spatialSecondFDerivL U_bdry‖,
        add_add_add_comm (‖valueL U_int‖ + ‖spatialFDerivL U_int‖)
          (‖valueL U_bdry‖ + ‖spatialFDerivL U_bdry‖)]
    calc ‖valueL U_int + valueL U_bdry‖ + ‖spatialFDerivL U_int + spatialFDerivL U_bdry‖ +
          (‖spatialSecondFDerivL U_int + spatialSecondFDerivL U_bdry‖ +
            ‖timeDerivL U_int + timeDerivL U_bdry‖)
        ≤ (‖valueL U_int‖ + ‖valueL U_bdry‖) +
            (‖spatialFDerivL U_int‖ + ‖spatialFDerivL U_bdry‖) +
            ((‖spatialSecondFDerivL U_int‖ + ‖spatialSecondFDerivL U_bdry‖) +
              (‖timeDerivL U_int‖ + ‖timeDerivL U_bdry‖)) :=
          add_le_add (add_le_add ha hb) (add_le_add hc hd)
      _ = (‖valueL U_int‖ + ‖spatialFDerivL U_int‖ +
            (‖spatialSecondFDerivL U_int‖ + ‖timeDerivL U_int‖)) +
          (‖valueL U_bdry‖ + ‖spatialFDerivL U_bdry‖ +
            (‖spatialSecondFDerivL U_bdry‖ + ‖timeDerivL U_bdry‖)) := hsep
      _ ≤ (P_part.intIdx.card : ℝ) *
            (1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖) +
          (P_part.bdryIdx.card : ℝ) *
            (1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece * ‖g‖) := add_le_add h1 h2
      _ = C_P * ‖g‖ := by rw [← hCP_eq, ← add_mul, ← mul_assoc]
  · exact domain_neumann_err_bound cov N_ov hNov hτ hr P_part hKfwd1 hMa0 hCpiece_pos
      hKit_nn hKis_nn hKbt_nn hKbs_nn hClead_eq hCtau_eq hClead_r hCtau_tau L g g_glob
      (fun p ↦ mcshaneQSlabExt_apply_mem half_pos_nn half_le_one_nn hQ_ne hτ g p.property)
      (fun j hj ↦ u_int j hj) (fun j hj ↦ err_int j hj)
      (fun j hj p hp ↦ (hu_int j hj).2.2.2.1 p hp)
      (fun j hj ↦ (hu_int j hj).2.2.2.2.1)
      (fun j hj ↦ (hu_int j hj).2.2.2.2.2.1)
      (fun j hj ↦ (hu_int j hj).2.2.2.2.2.2)
      (fun j hj ↦ u_bdry j hj) (fun j hj ↦ err_bdry j hj)
      (fun j hj p hp ↦ (hu_bdry j hj).2.2.2.1 p hp)
      (fun j hj p ↦ (hu_bdry j hj).2.2.2.2.1 p)
      (fun j hj ↦ (hu_bdry j hj).2.2.2.2.2.1)
      (fun j hj ↦ (hu_bdry j hj).2.2.2.2.2.2)
      hU_int_eq hU_bdry_eq hu_eq

/-- **Variable-coefficient parabolic Dirichlet solver on smooth bounded domains** `Q ⊂ ℝⁿ`
(`0 < n`, `0 < τ_max ≤ 1`): for `(lam, Lam)`-uniformly parabolic `a` on `closure Q × [0, τ_max]`
and lower-order Hölder coefficients `(b, c)`, produces `(τ_var, C_var)` (`0 < τ_var ≤ τ_max`,
`0 < C_var`) such that for every `0 < τ ≤ τ_var` and `f ∈ C_b^{1/2,1/4}(ℝⁿ × [0, τ])` vanishing
on `frontier Q × {0}`, there exists `w ∈ ParabolicC2HolderSpace (1 / 2) ℝⁿ ℝ hτ` solving
`(∂ₜ - aⁱʲ D²_{ij} - bⁱ D_i - c) w = f` on `closure Q × [0, τ]` with `w(·, 0) = 0`,
`w|_{frontier Q × [0, τ]} = 0`, and `‖w‖ ≤ C_var * ‖f‖`. -/
theorem exists_domain_dirichlet_solver_var (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {lam Lam τ_max : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hτ_max_pos : 0 < τ_max) (hτ_max_le : τ_max ≤ 1)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      IsUniformlyParabolicMatrix lam Lam (Matrix.of fun i j ↦ a i j (slabMk x t))) :
    ∃ (τ_var : ℝ), 0 < τ_var ∧ ∃ (hτ_var_le : τ_var ≤ τ_max) (C_var : ℝ), 0 < C_var ∧
      ∀ {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_var)
        (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ x ∈ frontier Q, f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
          (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            timeDerivL w (slabMk x t) -
              (∑ i : Fin n, ∑ j : Fin n,
                  a i j (slabMk x ⟨t.val, t.property.1, t.property.2.trans
                      (hτ_le.trans hτ_var_le)⟩) *
                    spatialSecondFDerivL w (slabMk x t)
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                ∑ i : Fin n,
                  b i (slabMk x ⟨t.val, t.property.1, t.property.2.trans (hτ_le.trans hτ_var_le)⟩) *
                    spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
                c (slabMk x ⟨t.val, t.property.1, t.property.2.trans (hτ_le.trans hτ_var_le)⟩) *
                  w (slabMk x t)) =
              f (slabMk x t)) ∧
          ‖w‖ ≤ C_var * ‖f‖ := by
  classical
  by_cases hQ_ne : Q.Nonempty
  · obtain ⟨cov⟩ := exists_smoothBoundaryChartCover hn hQ
    obtain ⟨N_ov, _, hNov⟩ := exists_latticeBall_overlap_bound n
    obtain ⟨C_pb, K_fwd, K_inv, M_ψ, hCpb1, hKfwd1, hKinv1, hMψ1, hcov_bd⟩ :=
      exists_cover_pullback_bounds cov
    let M_a0 : ℝ := max 1 (∑ i : Fin n, ∑ j : Fin n, ‖a i j‖)
    let M_b : ℝ := ∑ i : Fin n, ‖b i‖
    let M_c : ℝ := ‖c‖
    have hMa0 : 0 ≤ M_a0 := by positivity
    have hMc : 0 ≤ M_c := norm_nonneg _
    have ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0 := fun i j ↦
      ((Finset.single_le_sum (fun j' _ ↦ norm_nonneg (a i j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ norm_nonneg (a i' j'))
          (Finset.mem_univ i))).trans (le_max_right _ _)
    obtain ⟨C_cau, hCcau_pos, hCcau⟩ := exists_norm_euclideanCauchyDataCLE_symm_le (ι := Fin n)
      half_pos_nn half_lt_one_nn hlam Lam hMa0 zero_le_one
    have hlam_b : 0 < lam / cov.bndK ^ 2 :=
      div_pos hlam (sq_pos_of_pos (by linarith [cov.one_le_M_K]))
    have hle_b : lam / cov.bndK ^ 2 ≤ Lam * cov.bndJ ^ 2 := by
      have h1 : lam / cov.bndK ^ 2 ≤ lam := div_le_self hlam.le (by nlinarith [cov.one_le_M_K])
      have h2 : Lam ≤ Lam * cov.bndJ ^ 2 :=
        le_mul_of_one_le_right (hlam.le.trans hLam) (by nlinarith [cov.one_le_M_J])
      exact h1.trans (hLam.trans h2)
    obtain ⟨C_hs, hChs_pos, hChs⟩ := exists_halfSpace_dirichlet_const hn
      half_pos_nn half_lt_one_nn hlam_b hle_b
    let C_piece : ℝ := max C_cau (C_hs * ((1 + 2 * M_ψ) * K_inv))
    have hCpiece_pos : 0 < C_piece := lt_of_lt_of_le hCcau_pos (le_max_left _ _)
    let C_lead : ℝ :=
      (N_ov : ℝ) * (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * C_piece +
      (N_ov : ℝ) * (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * C_piece
    have hClead_nn : 0 ≤ C_lead := by positivity
    let r : ℝ := min cov.rMax (min (1 / (3 * Real.sqrt n + 1)) (1 / (16 * (C_lead + 1) ^ 2)))
    have hr : 0 < r := by
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hrm : 0 < cov.rMax := cov.r_max_pos
      positivity
    have hrr : r ≤ cov.rMax := min_le_left _ _
    have hr1 : 3 * r * Real.sqrt n ≤ 1 := by
      have h1 : r ≤ 1 / (3 * Real.sqrt n + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      calc 3 * r * Real.sqrt n ≤ 3 * (1 / (3 * Real.sqrt n + 1)) * Real.sqrt n := by gcongr
        _ = (3 * Real.sqrt n) / (3 * Real.sqrt n + 1) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hClead_r : C_lead * r ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
      have h1 : r ≤ 1 / (16 * (C_lead + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      have hpow : r ^ (1 / 2 : ℝ) ≤ (1 / (16 * (C_lead + 1) ^ 2)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hr.le h1 (by norm_num)
      rw [rpow_half_inv_sixteen hClead_nn] at hpow
      calc C_lead * r ^ (1 / 2 : ℝ) ≤ C_lead * (1 / (4 * (C_lead + 1))) :=
            mul_le_mul_of_nonneg_left hpow hClead_nn
        _ = (1 / 4) * (C_lead / (C_lead + 1)) := by field_simp
        _ ≤ (1 / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = 1 / 4 := mul_one _
    obtain ⟨P_part⟩ := exists_scaleLatticePartition hn hQ cov r hr hrr
    have hDB_nn : 0 ≤ domainBumpBound n r := domainBumpBound_nonneg hr
    have hB_nn : 0 ≤ domainLatticeBumpConst n := by linarith [one_le_domainLatticeBumpConst n]
    let K_int_tau : ℝ :=
      (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
          M_a0 * (1 + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)
    let K_int_sup : ℝ :=
      (n : ℝ) ^ 2 * (2 * M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)
    let K_bdry_tau : ℝ :=
      (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n *
            ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
            (K_fwd + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) +
          (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) * C_pb
    let K_bdry_sup : ℝ :=
      (n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) * C_pb
    have hKit_nn : 0 ≤ K_int_tau := by positivity
    have hKis_nn : 0 ≤ K_int_sup := by positivity
    have hKbt_nn : 0 ≤ K_bdry_tau := by positivity
    have hKbs_nn : 0 ≤ K_bdry_sup := by positivity
    let C_tau : ℝ :=
      ((N_ov : ℝ) * K_int_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_int_sup +
        (N_ov : ℝ) * K_bdry_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_bdry_sup) *
        C_piece
    let τ_var : ℝ := min τ_max (1 / (256 * (C_tau + 1) ^ 4))
    have hCtau_nn : 0 ≤ C_tau := by positivity
    have hτ_var_pos : 0 < τ_var := lt_min hτ_max_pos (by positivity)
    have hτ_var_le : τ_var ≤ τ_max := min_le_left _ _
    let C_P : ℝ := ((P_part.intIdx.card : ℝ) + (P_part.bdryIdx.card : ℝ)) *
      (1200 * (1 + 3 * domainBumpBound n r) * C_pb * C_piece)
    have hCP_nn : 0 ≤ C_P := by positivity
    refine ⟨τ_var, hτ_var_pos, hτ_var_le, 2 * (C_P + 1), by positivity, ?_⟩
    intro τ hτ hτ_le f hf0
    have hτ_tmax : τ ≤ τ_max := hτ_le.trans hτ_var_le
    have hτ1 : τ ≤ 1 := hτ_tmax.trans hτ_max_le
    have hCtau_tau : C_tau * τ ^ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have h1 : τ ≤ 1 / (256 * (C_tau + 1) ^ 4) := hτ_le.trans (min_le_right _ _)
      have hpow : τ ^ (1 / 4 : ℝ) ≤ (1 / (256 * (C_tau + 1) ^ 4)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hτ.le h1 (by norm_num)
      rw [rpow_quarter_inv_256 hCtau_nn] at hpow
      calc C_tau * τ ^ (1 / 4 : ℝ) ≤ C_tau * (1 / (4 * (C_tau + 1))) :=
            mul_le_mul_of_nonneg_left hpow hCtau_nn
        _ = (1 / 4) * (C_tau / (C_tau + 1)) := by field_simp
        _ ≤ (1 / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = 1 / 4 := mul_one _
    have hCau_sol : ∀ (A_j : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
          (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
          (Matrix.of fun i l ↦ A_j i l p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i l, ‖A_j i l‖ ≤ M_a0) →
        ∀ (g_glob : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
          ∃ v_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ x, v_j (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            (euclideanParabolicOperatorL half_le_one_nn A_j 0 0) v_j = g_glob ∧
            ‖v_j‖ ≤ C_piece * ‖g_glob‖ := fun A_j hAj_low hAj_up hAj_bd g_glob ↦ by
      obtain ⟨v_j, hv_j_eq⟩ : ∃ v_j : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
          (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          v_j = (euclideanCauchyDataCLE hτ half_pos_nn half_lt_one_nn A_j 0 0 hlam
            hAj_low).symm (g_glob, 0) := ⟨_, rfl⟩
      have hv_eq := (euclideanCauchyDataCLE_symm_eq_iff hτ half_pos_nn half_lt_one_nn A_j 0 0
        hlam hAj_low g_glob 0 v_j).mp hv_j_eq.symm
      refine ⟨v_j, fun x ↦ ?_, hv_eq.1, ?_⟩
      · simpa [spatialTraceL_apply] using
          congrArg (fun φ : CkHolderSpace 2 (1 / 2 : ℝ≥0) _ ℝ ↦ φ x) hv_eq.2
      · have h1 := (hCcau hτ (by linarith : τ - 0 ≤ 1) A_j 0 0 hAj_low hAj_up hAj_bd
          (fun _ ↦ by simpa using hMa0) (by simpa using hMa0)).1 g_glob 0
        simp only [norm_zero, add_zero] at h1
        rw [← hv_j_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_max_left C_cau (C_hs * ((1 + 2 * M_ψ) * K_inv))) (norm_nonneg _))
    refine var_neumann_solve hτ hτ_tmax a b c hCP_nn (fun g hg0 ↦
      domain_neumann_step hQ hQ_ne cov N_ov (fun {r0} hr' J x y hxy ↦ hNov hr' J x y hxy)
        hτ_max_le hτ hτ_tmax hr hr1 P_part a b c ha_par hCpb1 hKfwd1 hKinv1 hMψ1
        (fun k hk {τ0} hτ' v ↦ ⟨_, _, (hcov_bd k hk).1 hτ' v⟩)
        (fun k hk ↦ (hcov_bd k hk).2) hMa0 hMc ha_bd
        (Finset.sum_le_sum fun _ _ ↦ le_rfl) le_rfl hChs_pos hCpiece_pos
        (le_max_right _ _) hChs hCau_sol hKit_nn hKis_nn hKbt_nn hKbs_nn
        rfl rfl rfl rfl rfl rfl rfl hClead_r hCtau_tau g hg0) f hf0
  · have hQ_emp : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hQ_ne
    refine ⟨τ_max, hτ_max_pos, le_rfl, 1, zero_lt_one, fun {τ} hτ _ f _ ↦ ⟨0, ?_, ?_, ?_, ?_⟩⟩
    · intro x; simp
    · intro x hx _; simp [hQ_emp] at hx
    · intro x hx _; simp [hQ_emp] at hx
    · simp

end VariableCoeffSolver

/-! ### Section 4: Frozen-coefficient specialization and 1D witness -/

section FrozenCoeffAndWitness

/-- **Frozen-coefficient parabolic Dirichlet solver on smooth bounded domains** `Q ⊂ ℝⁿ`
(`0 < n`): specializes `exists_domain_dirichlet_solver_var` to time-independent smooth
coefficients `a₀ : ℝⁿ → Mat n` defined on an open neighborhood `U_init ⊇ closure Q`. -/
theorem exists_domain_dirichlet_solver_frozen (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {U_init : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_init) (hcl : closure Q ⊆ U_init)
    (a₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ha₀_sm : ∀ x ∈ U_init, ∀ i j, ContDiffAt ℝ 1 (fun y ↦ a₀ y i j) x)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha₀_par : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam Lam (a₀ x)) :
    ∃ τ_lin > 0, τ_lin ≤ 1 ∧ ∃ C_lin > 0,
      ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ_lin →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
          (∀ x ∈ frontier Q, f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
            (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
              timeDerivL w (slabMk x t) -
                ∑ i : Fin n, ∑ j : Fin n,
                  a₀ x i j * spatialSecondFDerivL w (slabMk x t)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                f (slabMk x t)) ∧
            ‖w‖ ≤ C_lin * ‖f‖ := by
  have h_lift : ∀ i j : Fin n,
      ∃ φ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ,
        ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) 1, φ (slabMk x t) = a₀ x i j := fun i j ↦ by
    have hcd : ContDiffOn ℝ 1 (fun y ↦ a₀ y i j) U_init := fun x hx ↦
      (ha₀_sm x hx i j).contDiffWithinAt
    obtain ⟨g, hg_cd, hg_cs, _, _, hg_eq⟩ :=
      hcd.exists_contDiff_eventuallyEq_on_isCompact hQ.isCompact_closure hU hcl
    obtain ⟨M₀, hM₀⟩ := hg_cs.exists_bound_of_continuous hg_cd.continuous
    obtain ⟨L₀, hL₀⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg_cs hg_cd one_ne_zero
    let M : ℝ := max 0 M₀
    let L : ℝ := max 0 (L₀ : ℝ)
    have hbd : ∀ x, |g x| ≤ M := fun x ↦ by
      rw [← Real.norm_eq_abs]; exact (hM₀ x).trans (le_max_right _ _)
    have hlip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖ := fun x y ↦ by
      rw [← Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm]
      exact (hL₀.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    refine ⟨mkRealHolder half_pos_nn (fun p ↦ g p.val.space) (by positivity)
      (fun p ↦ hbd p.val.space)
      (spatialLip_holder_bound half_pos_nn half_le_one_nn g (le_max_left 0 M₀) hbd hlip),
      fun x hx t ↦ ?_⟩
    simp only [mkRealHolder_apply, space_slabMk]
    exact (hg_eq x hx).eq_of_nhds
  choose a ha_eq using h_lift
  obtain ⟨τ_lin, hτ_pos, hτ_le1, C_lin, hClin_pos, hvar⟩ :=
    exists_domain_dirichlet_solver_var hn hQ hlam hLam zero_lt_one le_rfl a 0 0
      (fun x hx t ↦ by
        have hmat : (Matrix.of fun i j ↦ a i j (slabMk x t)) = a₀ x := by
          ext i j; simp [ha_eq i j x hx t]
        rw [hmat]; exact ha₀_par x hx)
  refine ⟨τ_lin, hτ_pos, hτ_le1, C_lin, hClin_pos, fun {τ} hτ hτ_le f hf0 ↦ ?_⟩
  obtain ⟨w, hw0, hwb, hwpde, hwn⟩ := hvar hτ hτ_le f hf0
  refine ⟨w, hw0, hwb, fun x hx t ↦ ?_, hwn⟩
  have h1 := hwpde x hx t
  simp only [Pi.zero_apply, HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero] at h1
  have ha_x : ∀ i j, a i j (slabMk x ⟨t.val, t.property.1, t.property.2.trans
      (hτ_le.trans hτ_le1)⟩) = a₀ x i j :=
    fun i j ↦ ha_eq i j x hx _
  simpa only [ha_x] using h1

/-- **Under standard Lean axioms, active witness** on the 1D unit ball `B₁(0) ⊂ ℝ¹`: solves the
homogeneous
initial-Dirichlet heat equation `(∂ₜ - ∂ₓₓ) w = t` with `w(·, 0) = 0`, `w|_{±1} = 0`, and
verifies `w ≠ 0`. -/
theorem exists_domain_dirichlet_solver_unitBall_fin1_witness :
    ∃ (τ : ℝ) (hτ : 0 < τ)
      (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 1)) ℝ hτ),
      (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
        ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t : Icc (0 : ℝ) τ,
        timeDerivL w (slabMk x t) -
          spatialSecondFDerivL w (slabMk x t)
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = t.val) ∧
      w ≠ 0 := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  have hQ : IsSmoothBoundedDomain Q := isSmoothBoundedDomain_ball 0 zero_lt_one
  have hpar : ∀ _x ∈ closure Q,
      IsUniformlyParabolicMatrix (1 : ℝ) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun _ _ ↦ by
    simpa using isUniformlyParabolicMatrix_smul_one (n := 1) (c := 1) zero_lt_one le_rfl le_rfl
  obtain ⟨τ_lin, hτ_pos, hτ_le1, C_lin, _, hsol⟩ := exists_domain_dirichlet_solver_frozen
    (n := 1) Nat.zero_lt_one hQ isOpen_univ (subset_univ _) (fun _ ↦ 1)
    (fun _ _ _ _ ↦ contDiffAt_const) zero_lt_one le_rfl hpar
  let f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin 1)) 0 τ_lin) ℝ :=
    mkRealHolder half_pos_nn (fun p ↦ p.val.time) zero_le_one
      (fun p ↦ by
        rw [abs_of_nonneg (mem_slab.mp p.property).1]
        exact (mem_slab.mp p.property).2.trans hτ_le1)
      (fun p q ↦ by
        have hdt : |p.val.time - q.val.time| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(mem_slab.mp p.property).1,
              (mem_slab.mp p.property).2,
            (mem_slab.mp q.property).1, (mem_slab.mp q.property).2]
        have h1 : |p.val.time - q.val.time| ≤ |p.val.time - q.val.time| ^ (1 / 4 : ℝ) := by
          rcases eq_or_lt_of_le (abs_nonneg (p.val.time - q.val.time)) with h0 | hpos
          · rw [← h0]; norm_num
          · conv_lhs => rw [← Real.rpow_one |p.val.time - q.val.time|]
            exact Real.rpow_le_rpow_of_exponent_ge hpos hdt (by norm_num)
        have h2 : |p.val.time - q.val.time| ^ (1 / 4 : ℝ) =
            (Real.sqrt |p.val.time - q.val.time|) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; norm_num
        have h3 : Real.sqrt |p.val.time - q.val.time| ≤ dist p q := by
          rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_eq_norm]
          linarith [norm_nonneg (p.val.space - q.val.space)]
        exact (h1.trans_eq h2).trans (by
          rw [one_mul]; exact Real.rpow_le_rpow (Real.sqrt_nonneg _) h3 (by norm_num)))
  obtain ⟨w, hw0, hwb, hwpde, -⟩ := hsol hτ_pos le_rfl f fun x _ ↦ by
    simp [f, time_slabMk]
  refine ⟨τ_lin, hτ_pos, w, hw0, hwb, fun x hx t ↦ ?_, fun hzero ↦ ?_⟩
  · have hx_cl : x ∈ closure Q := by
      simpa [Q, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero] using hx
    simpa [f, time_slabMk] using hwpde x hx_cl t
  · have h0 := hwpde 0 (subset_closure (mem_ball_self zero_lt_one)) ⟨τ_lin, hτ_pos.le, le_rfl⟩
    simp [hzero, f, time_slabMk] at h0
    linarith [hτ_pos]

end FrozenCoeffAndWitness

end TauCeti.PDE

end
