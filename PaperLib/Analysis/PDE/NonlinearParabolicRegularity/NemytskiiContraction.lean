/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.Analysis.PDE.NonlinearParabolicRegularity.NemytskiiOperator

import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Global Cutoff Nemytskii Contraction Operator in Parabolic Hölder Spaces

Constructs quantitative `HolderSpace α` (`α ∈ (0, 1]`) Hadamard Fundamental Theorem of Calculus
contraction estimates and tube-closeness bounds for the localized cutoff Nemytskii residual
operator `nemNGlob` around an arbitrary smooth reference function `P` and initial datum `u₀`,
together with the `C^{2, 1/2}` compatibility-polynomial specialization
(`exists_nemytskii_contraction_data`).

## Main definitions

* `PaperLib.Analysis.PDE.Parabolic.JetMapLipBound`: uniform and Lipschitz bounds on a set `K`.
* `PaperLib.Analysis.PDE.Parabolic.NemytskiiJetLipBounds`: uniform and Lipschitz bounds on the
  jet tube for `nemPhi' F` and its partial derivatives.
* `PaperLib.Analysis.PDE.Parabolic.ParabolicJetTubeBounds`: parabolic `2`-jet tube bounds around
  a general reference function `P` and initial datum `u₀`.

## Main results

* `PaperLib.Analysis.PDE.Parabolic.nemNGlob_u_dist_le`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_yr_mem`
* `PaperLib.Analysis.PDE.Parabolic.nemNGlob_t1_t2_bound`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_t3_bound`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_integrand_bound`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_ftc_pointwise`
* `PaperLib.Analysis.PDE.Parabolic.nemNGlob_contraction_le`
* `PaperLib.Analysis.PDE.Parabolic.nemNGlob_exists_J0_of`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_u_mem_of_norm`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_tube_closeness`
* `PaperLib.Analysis.PDE.Parabolic.exists_nemytskii_contraction_data`

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Springer, 1995,
  DOI: `10.1007/978-3-0348-0557-5`.
* J. W. Prüss and G. Simonett, *Moving Interfaces and Quasilinear Parabolic Evolution Equations*,
  Birkhäuser, 2016, DOI: `10.1007/978-3-319-27698-4`.
* H. Amann, "Quasilinear parabolic problems via maximal regularity", *Adv. Differential Equations*
  **10** (2005), 1081–1110, DOI: `10.57262/ade/1355867805`.
* L. Wang, "On the regularity theory of fully nonlinear parabolic equations: I", *Comm. Pure Appl.
  Math.* **45** (1992), 27–76, DOI: `10.1002/cpa.3160450103`.
* M. G. Crandall, M. Kocan, and A. Święch, "$L^p$-theory for fully nonlinear uniformly parabolic
  equations", *Comm. Partial Differential Equations* **25** (2000), 1997–2053,
  DOI: `10.1080/03605300008821576`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.Parabolic

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

private local instance instNormedAddCommGroupMatFun :
    NormedAddCommGroup (Fin n → Fin n → ℝ) := Pi.normedAddCommGroup

private local instance instNormedSpaceMatFun :
    NormedSpace ℝ (Fin n → Fin n → ℝ) := Pi.normedSpace

/-! ### Section 1: Jet Lipschitz/tube structures and spatial slab-lift norm bound -/

section BoundsAndTube

/-- Uniform norm bound `M` and Lipschitz constant `L` for a map `H : V → W` on a set `K`. -/
@[ext] structure JetMapLipBound {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (K : Set V) (H : V → W) : Type where
  /-- Uniform norm bound on `K`. -/
  M : ℝ
  /-- Lipschitz constant on `K`. -/
  L : ℝ
  /-- Nonnegativity of `M`. -/
  hM : 0 ≤ M
  /-- Nonnegativity of `L`. -/
  hL : 0 ≤ L
  /-- Pointwise bound on `K`. -/
  bd : ∀ q ∈ K, ‖H q‖ ≤ M
  /-- Lipschitz bound on `K`. -/
  lip : ∀ q₁ ∈ K, ∀ q₂ ∈ K, ‖H q₁ - H q₂‖ ≤ L * ‖q₁ - q₂‖

/-- Uniform and Lipschitz bounds on `toJet4' '' K_tube` for `nemPhi' F` and its first and second
jet partial derivatives. -/
@[ext] structure NemytskiiJetLipBounds (n : ℕ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)) : Type where
  /-- Bounds for `nemPhi' F`. -/
  phi : JetMapLipBound (toJet4' '' K_tube) (nemPhi' F)
  /-- Bounds for `nemDFZ F`. -/
  dfZ : JetMapLipBound (toJet4' '' K_tube) (nemDFZ F)
  /-- Bounds for `nemDFP F`. -/
  dfP : JetMapLipBound (toJet4' '' K_tube) (nemDFP F)
  /-- Bounds for `nemDFR F`. -/
  dfR : JetMapLipBound (toJet4' '' K_tube) (nemDFR F)
  /-- Bounds for `nemD2FR F`. -/
  d2fR : JetMapLipBound (toJet4' '' K_tube) (nemD2FR F)

/-- Parabolic `2`-jet tube specification around an initial datum `u₀` and reference function `P`
on a spatial collar `K₁` and time interval `[a, b]`. -/
@[ext] structure ParabolicJetTubeBounds {n : ℕ} (α : ℝ≥0)
    (K₁ : Set (EuclideanSpace ℝ (Fin n)))
    (K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (Ω'_jet : Set (Jet4' n))
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {a b : ℝ} (hab : a < b) : Type where
  /-- Perturbation norm radius in `ParabolicC2HolderSpace`. -/
  rJet : ℝ
  /-- Jet tube closeness radius. -/
  δ : ℝ
  /-- Norm bound on the initial-jet lift `j0Of`. -/
  cJ0 : ℝ
  /-- Spatial-only `2`-jet lift of `u₀`. -/
  j0Of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
    (Jet4' n)
  /-- Reference jet increment `J²P - J²u₀`. -/
  dJOf : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
    (Jet4' n)
  /-- Formula for `j0Of`. -/
  hJ0_eq : ∀ p, j0Of p = nemJ0' u₀ (ParabolicSpaceTime.space p.val.val)
  /-- Norm bound `‖j0Of‖ ≤ cJ0`. -/
  hJ0_norm : ‖j0Of‖ ≤ cJ0
  /-- Formula for `dJOf`. -/
  hdJ_eq : ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
    dJOf p =
      (0, P p.val.val.space p.val.val.time - u₀ p.val.val.space,
        gradient (fun y ↦ P y p.val.val.time) p.val.val.space - gradient u₀ p.val.val.space,
        fun i j ↦ hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space i j -
          hessianMatrix u₀ p.val.val.space i j)
  /-- Closeness of the reference `2`-jet `parJet2 P` to the initial `2`-jet on `K₁ × [a, b]`. -/
  hP_jet_close : ∀ x ∈ K₁, ∀ t ∈ Icc a b,
    dist (parJet2 P (x, t)) (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ δ
  /-- Star-convexity of `K_tube` on the `2 * δ`-ball around the initial `2`-jet. -/
  hstar_tube : ∀ x ∈ K₁, ∀ q,
    dist q (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ 2 * δ →
    ∀ r ∈ Icc (0 : ℝ) 1,
      (1 - r) • (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) + r • q ∈ K_tube
  /-- Tube containment in `Ω'_jet`. -/
  hK'_sub : toJet4' '' K_tube ⊆ Ω'_jet
  /-- Relation `rJet = δ / (2 + n ^ 2)`. -/
  hr_eq : rJet = δ / (2 + (n : ℝ) ^ 2)

private lemma dist_matrix_le_sum_abs (A B : Mat n) :
    dist A B ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j| := by
  have hS : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [dist_eq_norm]; refine (Matrix.norm_le_iff hS).mpr fun i j ↦ ?_; rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k ↦ ∑ l : Fin n, |A k l - B k l|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

private lemma ofJet4'_add_three_hess (A B C : Fin n → Fin n → ℝ) :
    Matrix.of (A + (B - A) + C) = Matrix.of B + Matrix.of C := by
  ext i j
  change A i j + (B i j - A i j) + C i j = B i j + C i j
  rw [add_sub_cancel]

/-- Distance from the perturbed `2`-jet `U_seg p` to `parJet2 P p` is bounded by `tube.δ`
whenever `‖w_s‖ ≤ tube.rJet`. -/
theorem nemNGlob_u_dist_le {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {Ω'_jet : Set (Jet4' n)}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a b : ℝ} {hab : a < b}
    (tube : ParabolicJetTubeBounds α K₁ K_tube Ω'_jet u₀ P hab)
    (w_s : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hw_s_norm : ‖w_s‖ ≤ tube.rJet)
    (U_seg : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hUseg_eq : U_seg = tube.j0Of + tube.dJOf + nemWjet hα w_s)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}) :
    dist (ofJet4' (U_seg p)) (parJet2 P (p.val.val.space, p.val.val.time)) ≤ tube.δ := by
  have hU_p_eq : ofJet4' (U_seg p) =
      (p.val.val.space, P p.val.val.space p.val.val.time + w_s p.val,
        gradient (fun y ↦ P y p.val.val.time) p.val.val.space +
          dualSymmCLM n (spatialFDerivL w_s p.val),
        hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space +
          Matrix.of (hessOfCLM' n (spatialSecondFDerivL w_s p.val))) := by
    rw [hUseg_eq, HolderSpace.add_apply, HolderSpace.add_apply, tube.hJ0_eq, tube.hdJ_eq,
      nemWjet_apply (K₁ := K₁) w_s p, nemJ0'_def, toJet4'_def, ofJet4'_def]
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel]
    · simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel]
    · exact ofJet4'_add_three_hess _ _ _
  obtain ⟨h0, h1', _, h2_sum⟩ := l1_jet_bounds' w_s p.val
  have hmat_n : dist
      (hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space +
        Matrix.of (hessOfCLM' n (spatialSecondFDerivL w_s p.val)))
      (hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space) ≤
      (n : ℝ) ^ 2 * ‖w_s‖ := by
    have hm := dist_matrix_le_sum_abs
      (hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space +
        Matrix.of (hessOfCLM' n (spatialSecondFDerivL w_s p.val)))
      (hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space)
    exact hm.trans (by
      have hsub_hess : ∀ i j, |(hessianMatrix (fun y ↦ P y p.val.val.time)
            p.val.val.space + Matrix.of (hessOfCLM' n (spatialSecondFDerivL w_s p.val))) i j -
            hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space i j| =
          |hessOfCLM' n (spatialSecondFDerivL w_s p.val) i j| := fun i j ↦ by
        rw [Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left]
      simp_rw [hsub_hess]; exact h2_sum)
  have hbw : ‖w_s‖ ≤ (2 + (n : ℝ) ^ 2) * ‖w_s‖ :=
    le_mul_of_one_le_left (norm_nonneg w_s) (by linarith only [sq_nonneg (n : ℝ)])
  have hbw2 : (n : ℝ) ^ 2 * ‖w_s‖ ≤ (2 + (n : ℝ) ^ 2) * ‖w_s‖ :=
    mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg w_s)
  rw [hU_p_eq, parJet2_apply, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self]
  have hmax : max (0 : ℝ) (max (dist (P p.val.val.space p.val.val.time + w_s p.val)
        (P p.val.val.space p.val.val.time))
      (max (dist (gradient (fun y ↦ P y p.val.val.time) p.val.val.space +
          dualSymmCLM n (spatialFDerivL w_s p.val))
        (gradient (fun y ↦ P y p.val.val.time) p.val.val.space))
      (dist (hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space +
          Matrix.of (hessOfCLM' n (spatialSecondFDerivL w_s p.val)))
        (hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space)))) ≤
      (2 + (n : ℝ) ^ 2) * ‖w_s‖ := by
    refine max_le (by positivity) (max_le ?_ (max_le ?_ (hmat_n.trans hbw2)))
    · rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]; exact h0.trans hbw
    · rw [dist_eq_norm, add_sub_cancel_left]; exact h1'.trans hbw
  have h_le_r : (2 + (n : ℝ) ^ 2) * ‖w_s‖ ≤ (2 + (n : ℝ) ^ 2) * tube.rJet :=
    mul_le_mul_of_nonneg_left hw_s_norm (by positivity)
  have h2n_ne : (2 + (n : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
  exact hmax.trans (h_le_r.trans_eq (by rw [tube.hr_eq]; exact mul_div_cancel₀ tube.δ h2n_ne))

/-- Every convex combination `(1 - r) • j0Of + r • U_seg` (`r ∈ [0, 1]`) stays in
`toJet4' '' K_tube`. -/
theorem nemNGlob_yr_mem {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {Ω'_jet : Set (Jet4' n)}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a b : ℝ} {hab : a < b}
    (tube : ParabolicJetTubeBounds α K₁ K_tube Ω'_jet u₀ P hab)
    (w_s : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hw_s_norm : ‖w_s‖ ≤ tube.rJet)
    (U_seg : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hUseg_eq : U_seg = tube.j0Of + tube.dJOf + nemWjet hα w_s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}) :
    ((1 - r) • tube.j0Of + r • U_seg) p ∈ toJet4' '' K_tube := by
  have hpt : p.val.val.time ∈ Icc a b := mem_slab.mp p.val.property
  have hU_dist_P := nemNGlob_u_dist_le hα tube w_s hw_s_norm U_seg hUseg_eq p
  have hU_dist : dist (ofJet4' (U_seg p))
      (p.val.val.space, u₀ p.val.val.space, gradient u₀ p.val.val.space,
        hessianMatrix u₀ p.val.val.space) ≤
      2 * tube.δ :=
    (dist_triangle _ _ _).trans
      ((add_le_add hU_dist_P (tube.hP_jet_close _ p.property p.val.val.time hpt)).trans_eq
        (two_mul tube.δ).symm)
  refine ⟨(1 - r) • (p.val.val.space, u₀ p.val.val.space, gradient u₀ p.val.val.space,
      hessianMatrix u₀ p.val.val.space) + r • ofJet4' (U_seg p),
    tube.hstar_tube _ p.property _ hU_dist r hr, ?_⟩
  rw [HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.smul_apply, tube.hJ0_eq,
    nemJ0'_def, toJet4'_def, ofJet4'_def]
  simp only [toJet4'_def, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext (by simp [sub_smul]) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (1 - r) * u₀ p.val.val.space + r * (U_seg p).2.1 =
      (1 - r) * u₀ p.val.val.space + r * (U_seg p).2.1; rfl
  · ext i; simp [sub_smul, smul_eq_mul]
  · funext i j; rfl

end BoundsAndTube

/-! ### Section 2: General `C^{0, α}` Hadamard FTC decomposition and contraction estimates -/

section HadamardContraction

private lemma convex_seg_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w₁ w₂ : E} (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    ‖(1 - s) • w₂ + s • w₁‖ ≤ r := by
  calc ‖(1 - s) • w₂ + s • w₁‖ ≤ ‖(1 - s) • w₂‖ + ‖s • w₁‖ := norm_add_le _ _
    _ = (1 - s) * ‖w₂‖ + s * ‖w₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hs.2]),
          Real.norm_of_nonneg hs.1]
    _ ≤ (1 - s) * r + s * r := add_le_add
        (mul_le_mul_of_nonneg_left hw₂ (by linarith only [hs.2]))
        (mul_le_mul_of_nonneg_left hw₁ hs.1)
    _ = r := by ring

/-- `HolderSpace α` estimate for the zero- and first-order derivative terms in the Hadamard FTC
linearization difference around `U_seg`. -/
theorem nemNGlob_t1_t2_bound {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (dfZ_bd : JetMapLipBound (toJet4' '' K_tube) (nemDFZ F))
    (dfP_bd : JetMapLipBound (toJet4' '' K_tube) (nemDFP F))
    {a b : ℝ} {hab : a < b} {C_U_max B_low : ℝ}
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (U_seg : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hUseg_mem : ∀ p, U_seg p ∈ toJet4' '' K_tube)
    (hUseg_norm : ‖U_seg‖ ≤ C_U_max)
    (hΔw_abs : ‖valueHolderL hα1 (w₁ - w₂)‖ + ‖spatialFDerivHolderL hα1 (w₁ - w₂)‖ ≤
      B_low * ‖w₁ - w₂‖) :
    ∃ t12 : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} ℝ,
      (∀ p, t12 p = nemDFZ F (U_seg p) * (w₁ - w₂) p.val +
        nemDFP F (U_seg p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val))) ∧
      ‖t12‖ ≤ ((dfZ_bd.M + dfZ_bd.L * C_U_max) + (dfP_bd.M + dfP_bd.L * C_U_max)) *
        B_low * ‖w₁ - w₂‖ := by
  have hCU_nn : 0 ≤ C_U_max := (norm_nonneg U_seg).trans hUseg_norm
  let Δw := w₁ - w₂
  let Z_hs := holderComp hα dfZ_bd.hL dfZ_bd.bd dfZ_bd.lip U_seg hUseg_mem
  let P_hs := holderComp hα dfP_bd.hL dfP_bd.bd dfP_bd.lip U_seg hUseg_mem
  let t1 := (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ Z_hs (nemRestS (valueHolderL hα1 Δw))
  let t2 := (ContinuousLinearMap.id ℝ (Euc n →L[ℝ] ℝ)).compHolder₂ P_hs
    (HolderSpace.compLeftL (dualSymmCLM n) (nemRestS (spatialFDerivHolderL hα1 Δw)))
  have ht1_norm : ‖t1‖ ≤ (dfZ_bd.M + dfZ_bd.L * C_U_max) * ‖valueHolderL hα1 Δw‖ := by
    have hZ_norm : ‖Z_hs‖ ≤ dfZ_bd.M + dfZ_bd.L * C_U_max :=
      (norm_holderComp_le hα dfZ_bd.hM dfZ_bd.hL _ _ _ _).trans (by gcongr; exact dfZ_bd.hL)
    calc ‖t1‖ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖Z_hs‖ * ‖nemRestS (valueHolderL hα1 Δw)‖ :=
          ContinuousLinearMap.norm_compHolder₂_apply_le _ _ _
      _ ≤ 1 * (dfZ_bd.M + dfZ_bd.L * C_U_max) * ‖valueHolderL hα1 Δw‖ :=
          mul_le_mul
            (mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hZ_norm (norm_nonneg _) zero_le_one)
            (nemRestS_norm_le _) (norm_nonneg _)
            (mul_nonneg zero_le_one (add_nonneg dfZ_bd.hM (mul_nonneg dfZ_bd.hL hCU_nn)))
      _ = (dfZ_bd.M + dfZ_bd.L * C_U_max) * ‖valueHolderL hα1 Δw‖ := by rw [one_mul]
  have ht2_norm : ‖t2‖ ≤ (dfP_bd.M + dfP_bd.L * C_U_max) * ‖spatialFDerivHolderL hα1 Δw‖ :=
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _).trans (mul_le_mul
      ((norm_holderComp_le hα dfP_bd.hM dfP_bd.hL _ _ _ _).trans (by gcongr; exact dfP_bd.hL))
      (((HolderSpace.compLeftL _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        ((HolderSpace.norm_compLeftL_le _).trans (norm_dualSymmCLM_le n))).trans
        (nemRestS_norm_le _))) (norm_nonneg _)
      (add_nonneg dfP_bd.hM (mul_nonneg dfP_bd.hL hCU_nn)))
  refine ⟨t1 + t2, fun p ↦ ?_, ?_⟩
  · have ht1_p : t1 p = nemDFZ F (U_seg p) * Δw p.val := by
      dsimp only [t1]; rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
        holderComp_apply, nemRestS_apply, valueHolderL_apply]
    have ht2_p : t2 p = nemDFP F (U_seg p) (dualSymmCLM n (spatialFDerivL Δw p.val)) := by
      dsimp only [t2]; rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
        holderComp_apply, HolderSpace.compLeftL_apply, nemRestS_apply, spatialFDerivHolderL_apply]
    rw [HolderSpace.add_apply, ht1_p, ht2_p]
  · have hZ_nn : 0 ≤ dfZ_bd.M + dfZ_bd.L * C_U_max :=
      add_nonneg dfZ_bd.hM (mul_nonneg dfZ_bd.hL hCU_nn)
    have hP_nn : 0 ≤ dfP_bd.M + dfP_bd.L * C_U_max :=
      add_nonneg dfP_bd.hM (mul_nonneg dfP_bd.hL hCU_nn)
    have hsum_nn := add_nonneg hZ_nn hP_nn
    let nv := ‖valueHolderL hα1 Δw‖
    let np := ‖spatialFDerivHolderL hα1 Δw‖
    have h12_sum : (dfZ_bd.M + dfZ_bd.L * C_U_max) * nv +
        (dfP_bd.M + dfP_bd.L * C_U_max) * np ≤
        ((dfZ_bd.M + dfZ_bd.L * C_U_max) + (dfP_bd.M + dfP_bd.L * C_U_max)) * (nv + np) := by
      have h1 : (dfZ_bd.M + dfZ_bd.L * C_U_max) * nv ≤
          (dfZ_bd.M + dfZ_bd.L * C_U_max) * (nv + np) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hZ_nn
      have h2 : (dfP_bd.M + dfP_bd.L * C_U_max) * np ≤
          (dfP_bd.M + dfP_bd.L * C_U_max) * (nv + np) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hP_nn
      linarith only [h1, h2]
    calc ‖t1 + t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_add_le _ _
      _ ≤ (dfZ_bd.M + dfZ_bd.L * C_U_max) * nv + (dfP_bd.M + dfP_bd.L * C_U_max) * np :=
          add_le_add ht1_norm ht2_norm
      _ ≤ ((dfZ_bd.M + dfZ_bd.L * C_U_max) + (dfP_bd.M + dfP_bd.L * C_U_max)) * (nv + np) :=
          h12_sum
      _ ≤ ((dfZ_bd.M + dfZ_bd.L * C_U_max) + (dfP_bd.M + dfP_bd.L * C_U_max)) *
            (B_low * ‖Δw‖) :=
          mul_le_mul_of_nonneg_left (by simpa only [Δw] using hΔw_abs) hsum_nn
      _ = ((dfZ_bd.M + dfZ_bd.L * C_U_max) + (dfP_bd.M + dfP_bd.L * C_U_max)) *
            B_low * ‖w₁ - w₂‖ := by dsimp only [Δw]; ring

/-- `HolderSpace α` estimate for the second-order Hessian difference term
`(nemDFR F (U_seg p) - nemDFR F (tube.j0Of p)) (D²(w₁ - w₂) p)` via Hadamard FTC along
`(1 - r) • tube.j0Of + r • U_seg`. -/
theorem nemNGlob_t3_bound {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {Ω'_jet : Set (Jet4' n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a b : ℝ} {hab : a < b}
    (hΩ_open : IsOpen Ω'_jet) (hΦ'_sm : ContDiffOn ℝ ∞ (nemPhi' F) Ω'_jet)
    (d2fR_bd : JetMapLipBound (toJet4' '' K_tube) (nemD2FR F))
    (tube : ParabolicJetTubeBounds α K₁ K_tube Ω'_jet u₀ P hab)
    {C_U_max C_DFR B_dev : ℝ} (hBdev_nn : 0 ≤ B_dev)
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hw₁_r : ‖w₁‖ ≤ tube.rJet) (hw₂_r : ‖w₂‖ ≤ tube.rJet)
    (U_seg : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hUseg_eq : U_seg = tube.j0Of + tube.dJOf + nemWjet hα1 ((1 - s) • w₂ + s • w₁))
    (hUseg_norm : ‖U_seg‖ ≤ C_U_max)
    (hUseg_dev : ‖U_seg - tube.j0Of‖ ≤ B_dev)
    (hCDFR : C_DFR = d2fR_bd.M + d2fR_bd.L * (tube.cJ0 + C_U_max)) :
    ∃ t3 : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} ℝ,
      (∀ p, t3 p = (nemDFR F (U_seg p) - nemDFR F (tube.j0Of p))
        (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))) ∧
      ‖t3‖ ≤ 2 * C_DFR * B_dev * ‖w₁ - w₂‖ := by
  have hCJ0_nn : 0 ≤ tube.cJ0 := (norm_nonneg tube.j0Of).trans tube.hJ0_norm
  have hCU_nn : 0 ≤ C_U_max := (norm_nonneg U_seg).trans hUseg_norm
  have hCDFR_nn : 0 ≤ C_DFR := by
    rw [hCDFR]; exact add_nonneg d2fR_bd.hM (mul_nonneg d2fR_bd.hL (add_nonneg hCJ0_nn hCU_nn))
  have hw_seg_norm : ‖(1 - s) • w₂ + s • w₁‖ ≤ tube.rJet :=
    convex_seg_norm_le hs hw₁_r hw₂_r
  have hDFR_cd1 : ContDiffOn ℝ 1 (nemDFR F) Ω'_jet :=
    (((ContinuousLinearMap.compL ℝ (Fin n → Fin n → ℝ) (Jet4' n) ℝ).flip
      (injR' n)).contDiff.comp_contDiffOn
      (fun q hq ↦ ((hΦ'_sm.contDiffAt (hΩ_open.mem_nhds hq)).of_le
        (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ (3 : ℕ) (nemPhi' F) q).fderiv_right
        (m := 2) (by decide) |>.contDiffWithinAt)).of_le (by norm_num)
  let Δw := w₁ - w₂
  let Y_r : ℝ → HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n) :=
    fun r ↦ (1 - r) • tube.j0Of + r • U_seg
  have hY_r_def : ∀ r p, Y_r r p = (1 - r) • tube.j0Of p + r • U_seg p := fun r p ↦ by
    dsimp only [Y_r]; rw [HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.smul_apply]
  have hYr_mem : ∀ r ∈ Icc (0 : ℝ) 1,
      ∀ p : {p : slab (E := Euc n) a b | p.val.space ∈ K₁}, Y_r r p ∈ toJet4' '' K_tube :=
    fun r hr p ↦ nemNGlob_yr_mem hα1 tube ((1 - s) • w₂ + s • w₁) hw_seg_norm U_seg
      hUseg_eq hr p
  have hYr_norm : ∀ r ∈ Icc (0 : ℝ) 1, ‖Y_r r‖ ≤ tube.cJ0 + C_U_max := fun r hr ↦ by
    calc ‖Y_r r‖ ≤ ‖(1 - r) • tube.j0Of‖ + ‖r • U_seg‖ := norm_add_le _ _
      _ = (1 - r) * ‖tube.j0Of‖ + r * ‖U_seg‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hr.2]),
            Real.norm_of_nonneg hr.1]
      _ ≤ (1 - r) * tube.cJ0 + r * C_U_max := add_le_add
          (mul_le_mul_of_nonneg_left tube.hJ0_norm (by linarith only [hr.2]))
          (mul_le_mul_of_nonneg_left hUseg_norm hr.1)
      _ ≤ 1 * tube.cJ0 + 1 * C_U_max := add_le_add
          (mul_le_mul_of_nonneg_right (by linarith only [hr.1]) hCJ0_nn)
          (mul_le_mul_of_nonneg_right hr.2 hCU_nn)
      _ = tube.cJ0 + C_U_max := by ring
  let k_r : ℝ → {p : slab (E := Euc n) a b | p.val.space ∈ K₁} → ℝ := fun r p ↦
    nemD2FR F (Y_r r p) (U_seg p - tube.j0Of p) (hessOfCLM' n (spatialSecondFDerivL Δw p.val))
  have hk_r_eq : ∀ r p, k_r r p =
      fderiv ℝ (nemDFR F) ((1 - r) • tube.j0Of p + r • U_seg p) (U_seg p - tube.j0Of p)
        (hessOfCLM' n (spatialSecondFDerivL Δw p.val)) := fun r p ↦ by
    dsimp only [k_r]; rw [hY_r_def, nemD2FR_def]
  have hDFR_fderiv_cont : ∀ p : {p : slab (E := Euc n) a b | p.val.space ∈ K₁},
      ContinuousOn (fun r ↦ fderiv ℝ (nemDFR F) ((1 - r) • tube.j0Of p + r • U_seg p)
        (U_seg p - tube.j0Of p)) (Icc (0 : ℝ) 1) := fun p ↦
    ((hDFR_cd1.continuousOn_fderiv_of_isOpen hΩ_open le_rfl).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
      (fun r hr ↦ tube.hK'_sub (hYr_mem r hr p))).clm_apply continuousOn_const
  have hk_int : ∀ p : {p : slab (E := Euc n) a b | p.val.space ∈ K₁},
      (nemDFR F (U_seg p) - nemDFR F (tube.j0Of p))
        (hessOfCLM' n (spatialSecondFDerivL Δw p.val)) =
        ∫ r in (0 : ℝ)..1, k_r r p := fun p ↦ by
    have hseg_r : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • tube.j0Of p + r • U_seg p ∈ Ω'_jet :=
      fun r hr ↦ tube.hK'_sub (hYr_mem r hr p)
    rw [hadamard_ftc_sub hΩ_open hDFR_cd1 hseg_r]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ
      (hessOfCLM' n (spatialSecondFDerivL Δw p.val))).intervalIntegral_comp_comm
      ((hDFR_fderiv_cont p).intervalIntegrable_of_Icc zero_le_one) (μ := MeasureTheory.volume)
    rw [ContinuousLinearMap.apply_apply] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun r _ ↦ (hk_r_eq r p).symm
  let B_k : ℝ := C_DFR * B_dev * ‖Δw‖
  have hBk_nn : 0 ≤ B_k := mul_nonneg (mul_nonneg hCDFR_nn hBdev_nn) (norm_nonneg _)
  have hk_bound : ∀ r ∈ Icc (0 : ℝ) 1,
      ∃ K_r : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} ℝ,
        (∀ p, K_r p = k_r r p) ∧ ‖K_r‖ ≤ B_k := fun r hr ↦ by
    obtain ⟨K_r, hK_eq, hK_norm⟩ := nemNGlob_hk_bound hα d2fR_bd.hM d2fR_bd.hL hCDFR_nn
      hBdev_nn d2fR_bd.bd d2fR_bd.lip tube.j0Of U_seg (Y_r r)
      (hYr_mem r hr) (hYr_norm r hr) hUseg_dev hCDFR Δw
    exact ⟨K_r, hK_eq, hK_norm⟩
  obtain ⟨t3, ht3_eq, ht3_norm⟩ := holderSpace_intervalIntegral hα (g := k_r) (M := B_k)
    (H := B_k) hBk_nn hBk_nn (fun p ↦ by
      have hcont := ((ContinuousLinearMap.apply ℝ ℝ
        (hessOfCLM' n (spatialSecondFDerivL Δw p.val))).continuous.comp_continuousOn
        (hDFR_fderiv_cont p))
      exact hcont.congr fun r _ ↦ hk_r_eq r p)
    (fun r hr p ↦ by
      obtain ⟨K_r, hK_eq, hK_norm⟩ := hk_bound r hr
      rw [← hK_eq p, ← Real.norm_eq_abs]; exact (K_r.norm_apply_le p).trans hK_norm)
    (fun r hr p q ↦ by
      obtain ⟨K_r, hK_eq, hK_norm⟩ := hk_bound r hr
      change |k_r r p - k_r r q| ≤ B_k * dist p q ^ (α : ℝ)
      rw [← hK_eq p, ← hK_eq q, ← Real.norm_eq_abs]
      exact (holderSpace_sub_le K_r p q).trans
        (mul_le_mul_of_nonneg_right hK_norm (Real.rpow_nonneg dist_nonneg _)))
  refine ⟨t3, fun p ↦ (ht3_eq p).trans (hk_int p).symm, ?_⟩
  exact ht3_norm.trans_eq (by dsimp only [B_k, Δw]; ring)

/-- Combined `HolderSpace α` estimate for the full Hadamard FTC integrand along the segment
`(1 - s) • w₂ + s • w₁`. -/
theorem nemNGlob_integrand_bound {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {Ω'_jet : Set (Jet4' n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a b : ℝ} {hab : a < b}
    (hΩ_open : IsOpen Ω'_jet) (hΦ'_sm : ContDiffOn ℝ ∞ (nemPhi' F) Ω'_jet)
    (jbounds : NemytskiiJetLipBounds n F K_tube)
    (tube : ParabolicJetTubeBounds α K₁ K_tube Ω'_jet u₀ P hab)
    {C_U_max C_DFR B_low B_dev C_int : ℝ} (hBdev_nn : 0 ≤ B_dev)
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hw₁_r : ‖w₁‖ ≤ tube.rJet) (hw₂_r : ‖w₂‖ ≤ tube.rJet)
    (U_seg : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hUseg_eq : U_seg = tube.j0Of + tube.dJOf + nemWjet hα1 ((1 - s) • w₂ + s • w₁))
    (hUseg_norm : ‖U_seg‖ ≤ C_U_max)
    (hUseg_dev : ‖U_seg - tube.j0Of‖ ≤ B_dev)
    (hΔw_abs : ‖valueHolderL hα1 (w₁ - w₂)‖ + ‖spatialFDerivHolderL hα1 (w₁ - w₂)‖ ≤
      B_low * ‖w₁ - w₂‖)
    (hCDFR : C_DFR = jbounds.d2fR.M + jbounds.d2fR.L * (tube.cJ0 + C_U_max))
    (hCint : C_int = (jbounds.dfZ.M + jbounds.dfZ.L * C_U_max +
      (jbounds.dfP.M + jbounds.dfP.L * C_U_max)) * B_low + 2 * C_DFR * B_dev) :
    ∃ G_s : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} ℝ,
      (∀ p, G_s p = nemDFZ F (U_seg p) * (w₁ - w₂) p.val +
        nemDFP F (U_seg p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)) +
        (nemDFR F (U_seg p) - nemDFR F (tube.j0Of p))
          (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))) ∧
      ‖G_s‖ ≤ C_int * ‖w₁ - w₂‖ := by
  have hw_seg_norm : ‖(1 - s) • w₂ + s • w₁‖ ≤ tube.rJet :=
    convex_seg_norm_le hs hw₁_r hw₂_r
  have hUseg_mem : ∀ p, U_seg p ∈ toJet4' '' K_tube := fun p ↦ by
    have hm := nemNGlob_yr_mem hα1 tube ((1 - s) • w₂ + s • w₁) hw_seg_norm U_seg
      hUseg_eq (right_mem_Icc.mpr zero_le_one) p
    simpa only [sub_self, zero_smul, one_smul, zero_add] using hm
  obtain ⟨t12, ht12_eq, ht12_norm⟩ := nemNGlob_t1_t2_bound hα hα1 jbounds.dfZ jbounds.dfP
    w₁ w₂ U_seg hUseg_mem hUseg_norm hΔw_abs
  obtain ⟨t3, ht3_eq, ht3_norm⟩ := nemNGlob_t3_bound hα hα1 hΩ_open hΦ'_sm jbounds.d2fR tube
    hBdev_nn w₁ w₂ hw₁_r hw₂_r U_seg hs hUseg_eq hUseg_norm hUseg_dev hCDFR
  refine ⟨t12 + t3, fun p ↦ ?_, ?_⟩
  · rw [HolderSpace.add_apply, ht12_eq p, ht3_eq p]
  · exact (norm_add_le _ _).trans ((add_le_add ht12_norm ht3_norm).trans_eq (by rw [hCint]; ring))

private lemma nemNGlob_hhsub {n : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (w₁ w₂ : ParabolicC2HolderSpace α (Euc n) ℝ hab)
    (p : slab (E := Euc n) a b) :
    hessOfCLM' n (spatialSecondFDerivL w₁ p) - hessOfCLM' n (spatialSecondFDerivL w₂ p) =
      hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p) := by
  have hm := (spatialSecondFDerivL (α := α) (E := Euc n) (F := ℝ) (hab := hab)).map_sub w₁ w₂
  funext i j
  have hp : spatialSecondFDerivL (w₁ - w₂) p =
      spatialSecondFDerivL w₁ p - spatialSecondFDerivL w₂ p := by
    have h1 := congrArg (fun f ↦ f p) hm
    rwa [HolderSpace.sub_apply] at h1
  have h2 := congrArg (fun L ↦ L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hp
  rw [Pi.sub_apply, Pi.sub_apply, hessOfCLM'_apply, hessOfCLM'_apply, hessOfCLM'_apply]
  rw [_root_.sub_apply, _root_.sub_apply] at h2
  exact h2.symm

/-- Pointwise Hadamard FTC representation for the difference of un-cutoff Nemytskii residuals
evaluated at `w₁` and `w₂`. -/
theorem nemNGlob_ftc_pointwise {n : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {Ω'_jet : Set (Jet4' n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a b : ℝ} {hab : a < b}
    (hΩ_open : IsOpen Ω'_jet) (hΦ'_3 : ContDiffOn ℝ 3 (nemPhi' F) Ω'_jet)
    (hK'_sub : toJet4' '' K_tube ⊆ Ω'_jet)
    (J0_of U₁ U₂ :
      HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} (Jet4' n))
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hU_sub : U₁ - U₂ = nemWjet hα1 (K₁ := K₁) (w₁ - w₂))
    (U_seg : ℝ →
      HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} (Jet4' n))
    (hUseg_p : ∀ s p, U_seg s p = (1 - s) • U₂ p + s • U₁ p)
    (hUseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, U_seg s p ∈ toJet4' '' K_tube)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}) :
    (nemPhi' F (U₁ p) - nemPhi' F (U₂ p)) -
    (nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL w₁ p.val)) -
     nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL w₂ p.val))) =
    ∫ s in (0 : ℝ)..1,
      (nemDFZ F (U_seg s p) * (w₁ - w₂) p.val +
        nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)) +
        (nemDFR F (U_seg s p) - nemDFR F (J0_of p))
          (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))) := by
  let Δw := w₁ - w₂
  have hsub_R : nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL w₁ p.val)) -
      nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL w₂ p.val)) =
      nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL Δw p.val)) := by
    rw [← ContinuousLinearMap.map_sub]
    exact congrArg (nemDFR F (J0_of p)) (nemNGlob_hhsub w₁ w₂ p.val)
  rw [hsub_R]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • U₂ p + s • U₁ p ∈ Ω'_jet := fun s hs ↦ by
    rw [← hUseg_p s p]; exact hK'_sub (hUseg_mem s hs p)
  have hftc := hadamard_ftc_sub hΩ_open (hΦ'_3.of_le (by norm_num)) hseg
  have hU_diff : U₁ p - U₂ p = (0, Δw p.val, dualSymmCLM n (spatialFDerivL Δw p.val),
      hessOfCLM' n (spatialSecondFDerivL Δw p.val)) := by
    calc U₁ p - U₂ p = (U₁ - U₂) p := (HolderSpace.sub_apply U₁ U₂ p).symm
      _ = nemWjet hα1 (K₁ := K₁) Δw p := by rw [hU_sub]
      _ = _ := nemWjet_apply (K₁ := K₁) Δw p
  have hsplit_fd : ∀ s : ℝ, fderiv ℝ (nemPhi' F) (U_seg s p) (U₁ p - U₂ p) =
      nemDFZ F (U_seg s p) * Δw p.val +
        nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL Δw p.val)) +
        nemDFR F (U_seg s p) (hessOfCLM' n (spatialSecondFDerivL Δw p.val)) := fun s ↦ by
    rw [hU_diff]
    exact nemDF_split_fderiv F (U_seg s p) (Δw p.val)
      (dualSymmCLM n (spatialFDerivL Δw p.val)) (hessOfCLM' n (spatialSecondFDerivL Δw p.val))
  let cR : ℝ := nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL Δw p.val))
  have hconst_int : cR = ∫ _s in (0 : ℝ)..1, cR := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have hPhi_cd1 : ContDiffOn ℝ 1 (nemPhi' F) Ω'_jet := hΦ'_3.of_le (by norm_num)
  have hline_cont : Continuous (fun s : ℝ ↦ (1 - s) • U₂ p + s • U₁ p) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hfd_cont : ContinuousOn (fun s ↦ fderiv ℝ (nemPhi' F) ((1 - s) • U₂ p + s • U₁ p))
      (Icc (0 : ℝ) 1) :=
    (hPhi_cd1.continuousOn_fderiv_of_isOpen hΩ_open le_rfl).comp hline_cont.continuousOn hseg
  have hint_fd : IntervalIntegrable
      (fun s ↦ fderiv ℝ (nemPhi' F) ((1 - s) • U₂ p + s • U₁ p) (U₁ p - U₂ p))
      MeasureTheory.volume 0 1 :=
    (hfd_cont.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  rw [hftc]
  conv_lhs =>
    rhs
    rw [show nemDFR F (J0_of p) (hessOfCLM' n (spatialSecondFDerivL Δw p.val)) = cR from rfl,
      hconst_int]
  rw [← intervalIntegral.integral_sub hint_fd intervalIntegrable_const]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← hUseg_p s p, hsplit_fd s]
  dsimp only [cR]
  rw [_root_.sub_apply]
  dsimp only [Δw]
  ring

private lemma nemNGlob_sub_sub {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a1 a2 b1 b2 c : HolderSpace α X ℝ) (p : X) :
    ((a1 - b1 - c) - (a2 - b2 - c)) p = (a1 p - a2 p) - (b1 p - b2 p) := by
  simp only [HolderSpace.sub_apply]; ring

private lemma nemNGlob_contraction_rdiff {n : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {K₁ : Set (Euc n)} {K_tube : Set (Jet4 n)} {Ω'_jet : Set (Jet4' n)}
    {F : Euc n → ℝ → Euc n → Mat n → ℝ}
    (hΩ_open : IsOpen Ω'_jet) (hΦ'_3 : ContDiffOn ℝ 3 (nemPhi' F) Ω'_jet)
    (hK'_sub : toJet4' '' K_tube ⊆ Ω'_jet)
    {a b : ℝ} {hab : a < b}
    (J0_of U₁ U₂ :
      HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n))
    (w₁ w₂ : ParabolicC2HolderSpace α (Euc n) ℝ hab)
    (U_seg : ℝ →
      HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n))
    (hUseg_p : ∀ s p, U_seg s p = (1 - s) • U₂ p + s • U₁ p)
    (hUseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, U_seg s p ∈ toJet4' '' K_tube)
    {B_g : ℝ} (hBg_nn : 0 ≤ B_g)
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ G_s : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} ℝ,
        (∀ p, G_s p = nemDFZ F (U_seg s p) * (w₁ - w₂) p.val +
          nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)) +
          (nemDFR F (U_seg s p) - nemDFR F (J0_of p))
            (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))) ∧
        ‖G_s‖ ≤ B_g) :
    ∃ R_diff : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} ℝ,
      (∀ p, R_diff p = ∫ s in (0 : ℝ)..1,
        (nemDFZ F (U_seg s p) * (w₁ - w₂) p.val +
          nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)) +
          (nemDFR F (U_seg s p) - nemDFR F (J0_of p))
            (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val)))) ∧
      ‖R_diff‖ ≤ B_g + B_g := by
  let g_int : ℝ → {p : slab (E := Euc n) a b | p.val.space ∈ K₁} → ℝ := fun s p ↦
    nemDFZ F (U_seg s p) * (w₁ - w₂) p.val +
      nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)) +
      (nemDFR F (U_seg s p) - nemDFR F (J0_of p))
        (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))
  exact holderSpace_intervalIntegral hα (g := g_int)
    (M := B_g) (H := B_g) hBg_nn hBg_nn (fun p ↦ by
      have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • U₂ p + s • U₁ p ∈ Ω'_jet := fun s hs ↦ by
        rw [← hUseg_p s p]; exact hK'_sub (hUseg_mem s hs p)
      have hfd_cont : ContinuousOn (fun s ↦ fderiv ℝ (nemPhi' F) ((1 - s) • U₂ p + s • U₁ p))
          (Icc (0 : ℝ) 1) :=
        ((hΦ'_3.of_le (by norm_num)).continuousOn_fderiv_of_isOpen hΩ_open le_rfl).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousOn hseg
      have h1 : ContinuousOn (fun s ↦ nemDFZ F (U_seg s p) * (w₁ - w₂) p.val) (Icc (0 : ℝ) 1) := by
        simp_rw [hUseg_p]
        exact (hfd_cont.clm_apply continuousOn_const).mul continuousOn_const
      have h2 : ContinuousOn
          (fun s ↦ nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)))
          (Icc (0 : ℝ) 1) := by
        simp_rw [hUseg_p]
        exact (((ContinuousLinearMap.compL ℝ (Euc n) (Jet4' n) ℝ).flip
          (injP' n)).continuous.comp_continuousOn hfd_cont).clm_apply continuousOn_const
      have h3 : ContinuousOn (fun s ↦ (nemDFR F (U_seg s p) - nemDFR F (J0_of p))
          (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))) (Icc (0 : ℝ) 1) := by
        simp_rw [hUseg_p]
        exact ((((ContinuousLinearMap.compL ℝ (Fin n → Fin n → ℝ) (Jet4' n) ℝ).flip
          (injR' n)).continuous.comp_continuousOn hfd_cont).sub
          continuousOn_const).clm_apply continuousOn_const
      exact (h1.add h2).add h3)
    (fun s hs p ↦ by
      obtain ⟨G_s, hG_eq, hG_norm⟩ := hg_bound s hs
      have h_abs : |g_int s p| = ‖G_s p‖ := by rw [hG_eq p, Real.norm_eq_abs]
      exact h_abs ▸ (G_s.norm_apply_le p).trans hG_norm)
    (fun s hs p q ↦ by
      obtain ⟨G_s, hG_eq, hG_norm⟩ := hg_bound s hs
      have h_abs : |g_int s p - g_int s q| = ‖G_s p - G_s q‖ := by
        rw [hG_eq p, hG_eq q, Real.norm_eq_abs]
      exact h_abs ▸ (holderSpace_sub_le G_s p q).trans
        (mul_le_mul_of_nonneg_right hG_norm (Real.rpow_nonneg dist_nonneg _)))

/-- General `C^{0, α}` (`0 < α ≤ 1`) contraction estimate for `nemNGlob` around an arbitrary
reference function `P` on `[0, τ]` (`0 < τ ≤ 1`). -/
theorem nemNGlob_contraction_le {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {Ω'_jet : Set (Jet4' n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ_open : IsOpen Ω'_jet) (hΦ'_sm : ContDiffOn ℝ ∞ (nemPhi' F) Ω'_jet)
    (jbounds : NemytskiiJetLipBounds n F K_tube)
    {τ : ℝ} (hτ : 0 < τ) (hτ_le1 : τ ≤ 1)
    (tube : ParabolicJetTubeBounds α K₁ K_tube Ω'_jet u₀ P hτ)
    (hJ0_mem : ∀ p, tube.j0Of p ∈ toJet4' '' K_tube)
    {M_dJ C_θ : ℝ} (hMdJ : 0 ≤ M_dJ)
    (hdJ_norm : ‖tube.dJOf‖ ≤ M_dJ * τ ^ ((1 - (α : ℝ)) / 2))
    (θ_supp : supportedHolderSubmodule (Y := ℝ) α
      {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁})
    (hθ_norm : ‖θ_supp‖ ≤ C_θ)
    (hU_mem : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ‖w‖ ≤ tube.rJet →
      ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁},
        ((tube.j0Of + tube.dJOf + nemWjet hα1 w : HolderSpace α
          {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁} (Jet4' n)) p) ∈
        toJet4' '' K_tube)
    {R C_interp C_jet : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hRr : R ≤ tube.rJet)
    (hCinterp : 0 ≤ C_interp) (hCjet : 0 ≤ C_jet)
    (hinterp : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
      ‖valueHolderL hα1 w‖ + ‖spatialFDerivHolderL hα1 w‖ ≤
        C_interp * τ ^ ((1 - (α : ℝ)) / 2) * ‖w‖)
    (hjet_bd : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
      ‖nemWjet hα1 (K₁ := K₁) w‖ ≤ C_jet * ‖w‖)
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw₁_0 : ∀ x, w₁ (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hw₂_0 : ∀ x, w₂ (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hw₁_R : ‖w₁‖ ≤ R) (hw₂_R : ‖w₂‖ ≤ R)
    (C_U_max C_DFR C_dev C_int C_N : ℝ)
    (hCU : C_U_max = tube.cJ0 + M_dJ + C_jet)
    (hCDFR : C_DFR = jbounds.d2fR.M + jbounds.d2fR.L * (tube.cJ0 + C_U_max))
    (hCdev : C_dev = M_dJ + C_jet)
    (hCint : C_int = (jbounds.dfZ.M + jbounds.dfZ.L * C_U_max +
      (jbounds.dfP.M + jbounds.dfP.L * C_U_max)) * C_interp + 2 * C_DFR * C_dev)
    (hCN : C_N = 2 * C_θ * C_int) :
    ‖nemNGlob hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL jbounds.dfR.bd
        jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₁ -
      nemNGlob hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL jbounds.dfR.bd
        jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₂‖ ≤
      C_N * (τ ^ ((1 - (α : ℝ)) / 2) + R) * ‖w₁ - w₂‖ := by
  have hCJ0_nn : 0 ≤ tube.cJ0 := (norm_nonneg tube.j0Of).trans tube.hJ0_norm
  have hΦ'_3 : ContDiffOn ℝ 3 (nemPhi' F) Ω'_jet := hΦ'_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hw₁_r : ‖w₁‖ ≤ tube.rJet := hw₁_R.trans hRr
  have hw₂_r : ‖w₂‖ ≤ tube.rJet := hw₂_R.trans hRr
  have hexp_nn : 0 ≤ (1 - (α : ℝ)) / 2 := by
    have hαr : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
    linarith only [hαr]
  have hrpow_le1 : τ ^ ((1 - (α : ℝ)) / 2) ≤ 1 := Real.rpow_le_one hτ.le hτ_le1 hexp_nn
  have hrpow_nn : 0 ≤ τ ^ ((1 - (α : ℝ)) / 2) := Real.rpow_nonneg hτ.le _
  let U₁ := tube.j0Of + tube.dJOf + nemWjet hα1 w₁
  let U₂ := tube.j0Of + tube.dJOf + nemWjet hα1 w₂
  let dfR_c := holderComp hα jbounds.dfR.hL jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem
  let w2_1 := HolderSpace.compLeftL (hessOfCLM' n)
    (nemRestS (K₁ := K₁) (a := 0) (b := τ) (Y := Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
      (spatialSecondFDerivL w₁))
  let w2_2 := HolderSpace.compLeftL (hessOfCLM' n)
    (nemRestS (K₁ := K₁) (a := 0) (b := τ) (Y := Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
      (spatialSecondFDerivL w₂))
  let g₁ := holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip U₁
      (hU_mem w₁ hw₁_r) -
    (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_c w2_1 -
    holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip tube.j0Of hJ0_mem
  let g₂ := holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip U₂
      (hU_mem w₂ hw₂_r) -
    (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_c w2_2 -
    holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip tube.j0Of hJ0_mem
  have hN1 : nemNGlob hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL
      jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₁ =
      ↑(((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) g₁) :=
    nemNGlob_of_norm_le hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL
      jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₁ hw₁_r
  have hN2 : nemNGlob hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL
      jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₂ =
      ↑(((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) g₂) :=
    nemNGlob_of_norm_le hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL
      jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₂ hw₂_r
  have hΔw0 : ∀ x, (w₁ - w₂) (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := fun x ↦ by
    have hm : valueL (w₁ - w₂) = valueL w₁ - valueL w₂ := map_sub valueL w₁ w₂
    have hm_at := congrArg (fun f ↦ f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)) hm
    rw [valueL_apply, _root_.sub_apply, valueL_apply, valueL_apply,
      hw₁_0 x, hw₂_0 x, sub_zero] at hm_at
    exact hm_at
  have hΔw_abs : ‖valueHolderL hα1 (w₁ - w₂)‖ + ‖spatialFDerivHolderL hα1 (w₁ - w₂)‖ ≤
      (C_interp * τ ^ ((1 - (α : ℝ)) / 2)) * ‖w₁ - w₂‖ :=
    hinterp (w₁ - w₂) hΔw0
  let U_seg : ℝ → HolderSpace α {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁}
      (Jet4' n) := fun s ↦ (1 - s) • U₂ + s • U₁
  have hUseg_p : ∀ s p, U_seg s p = (1 - s) • U₂ p + s • U₁ p := fun s p ↦ by
    dsimp only [U_seg]; rw [HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.smul_apply]
  have hw_seg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 - s) • w₂ + s • w₁‖ ≤ tube.rJet := fun s hs ↦
    convex_seg_norm_le hs hw₁_r hw₂_r
  have hUseg_eq_w : ∀ s : ℝ,
      U_seg s = tube.j0Of + tube.dJOf + nemWjet hα1 ((1 - s) • w₂ + s • w₁) := fun s ↦ by
    dsimp only [U_seg, U₁, U₂]
    rw [nemWjet_add, nemWjet_smul, nemWjet_smul, smul_add, smul_add]
    have hJ : (1 - s) • (tube.j0Of + tube.dJOf) + s • (tube.j0Of + tube.dJOf) =
        tube.j0Of + tube.dJOf := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - s) • tube.j0Of + (1 - s) • tube.dJOf + (1 - s) • nemWjet hα1 w₂ +
          s • (tube.j0Of + tube.dJOf + nemWjet hα1 w₁)
        = ((1 - s) • (tube.j0Of + tube.dJOf) + s • (tube.j0Of + tube.dJOf)) +
          ((1 - s) • nemWjet hα1 w₂ + s • nemWjet hα1 w₁) := by
          rw [smul_add (1 - s) tube.j0Of tube.dJOf, smul_add s (tube.j0Of + tube.dJOf)]; abel
      _ = tube.j0Of + tube.dJOf + ((1 - s) • nemWjet hα1 w₂ + s • nemWjet hα1 w₁) := by
          rw [hJ]
  have hUseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁},
      U_seg s p ∈ toJet4' '' K_tube := fun s hs p ↦ by
    rw [hUseg_eq_w s]; exact hU_mem _ (hw_seg_norm s hs) p
  have hUseg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖U_seg s‖ ≤ C_U_max := fun s hs ↦ by
    have hU_bd : ∀ w : ParabolicC2HolderSpace α (Euc n) ℝ hτ,
        (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) → ‖w‖ ≤ R →
        ‖tube.j0Of + tube.dJOf + nemWjet hα1 w‖ ≤ C_U_max := fun w hw0 hwR ↦ by
      have hd_bd : ‖tube.dJOf‖ ≤ M_dJ :=
        hdJ_norm.trans ((mul_le_mul_of_nonneg_left hrpow_le1 hMdJ).trans_eq (mul_one M_dJ))
      have hw_bd : ‖nemWjet hα1 (K₁ := K₁) w‖ ≤ C_jet :=
        (hjet_bd w hw0).trans ((mul_le_mul_of_nonneg_left (hwR.trans hR1) hCjet).trans_eq
          (mul_one C_jet))
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hw_bd)).trans (by
        rw [hCU]; linarith only [tube.hJ0_norm, hd_bd])
    have hs1 : 0 ≤ 1 - s := by linarith only [hs.2]
    have h1 := norm_add_le ((1 - s) • U₂) (s • U₁)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs.1] at h1
    exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_left (hU_bd w₂ hw₂_0 hw₂_R) hs1)
      (mul_le_mul_of_nonneg_left (hU_bd w₁ hw₁_0 hw₁_R) hs.1)).trans_eq (by ring))
  have hUseg_dev : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖U_seg s - tube.j0Of‖ ≤ C_dev * (τ ^ ((1 - (α : ℝ)) / 2) + R) := fun s hs ↦ by
    have hw_b : ∀ w : ParabolicC2HolderSpace α (Euc n) ℝ hτ,
        (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) → ‖w‖ ≤ R →
        ‖tube.dJOf + nemWjet hα1 w‖ ≤ C_dev * (τ ^ ((1 - (α : ℝ)) / 2) + R) := fun w hw0 hwR ↦ by
      have h1 : ‖tube.dJOf‖ ≤ M_dJ * (τ ^ ((1 - (α : ℝ)) / 2) + R) :=
        hdJ_norm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR0) hMdJ)
      have h2 : ‖nemWjet hα1 (K₁ := K₁) w‖ ≤ C_jet * (τ ^ ((1 - (α : ℝ)) / 2) + R) :=
        (hjet_bd w hw0).trans (mul_le_mul_of_nonneg_left
          (hwR.trans (le_add_of_nonneg_left hrpow_nn)) hCjet)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [hCdev]; ring))
    have heq : U_seg s - tube.j0Of =
        (1 - s) • (tube.dJOf + nemWjet hα1 w₂) + s • (tube.dJOf + nemWjet hα1 w₁) := by
      dsimp only [U_seg, U₁, U₂]; module
    rw [heq]; refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hs.2]),
      Real.norm_of_nonneg hs.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hw_b w₂ hw₂_0 hw₂_R) (by linarith only [hs.2]))
      (mul_le_mul_of_nonneg_left (hw_b w₁ hw₁_0 hw₁_R) hs.1)).trans_eq (by ring)
  let g_int : ℝ → {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} → ℝ := fun s p ↦
    nemDFZ F (U_seg s p) * (w₁ - w₂) p.val +
      nemDFP F (U_seg s p) (dualSymmCLM n (spatialFDerivL (w₁ - w₂) p.val)) +
      (nemDFR F (U_seg s p) - nemDFR F (tube.j0Of p))
        (hessOfCLM' n (spatialSecondFDerivL (w₁ - w₂) p.val))
  have hftc_R : ∀ p : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁},
      (holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip U₁ (hU_mem w₁ hw₁_r) p -
       holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip U₂ (hU_mem w₂ hw₂_r) p) -
      ((ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_c w2_1 p -
       (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_c w2_2 p) =
      ∫ s in (0 : ℝ)..1, g_int s p := fun p ↦ by
    dsimp only [dfR_c, w2_1, w2_2]
    simp only [holderComp_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.id_apply, HolderSpace.compLeftL_apply, nemRestS_apply]
    exact nemNGlob_ftc_pointwise hα1 hΩ_open hΦ'_3 tube.hK'_sub tube.j0Of U₁ U₂ w₁ w₂
      (by dsimp only [U₁, U₂]; rw [nemWjet_sub]; abel) U_seg hUseg_p hUseg_mem p
  have hCU_nn : 0 ≤ C_U_max := by rw [hCU]; positivity
  have hCDFR_nn : 0 ≤ C_DFR := by
    rw [hCDFR]
    exact add_nonneg jbounds.d2fR.hM (mul_nonneg jbounds.d2fR.hL (add_nonneg hCJ0_nn hCU_nn))
  have hCdev_nn : 0 ≤ C_dev := by rw [hCdev]; exact add_nonneg hMdJ hCjet
  have hCint_nn : 0 ≤ C_int := by
    rw [hCint]
    exact add_nonneg
      (mul_nonneg (add_nonneg (add_nonneg jbounds.dfZ.hM (mul_nonneg jbounds.dfZ.hL hCU_nn))
        (add_nonneg jbounds.dfP.hM (mul_nonneg jbounds.dfP.hL hCU_nn))) hCinterp)
      (mul_nonneg (mul_nonneg zero_le_two hCDFR_nn) hCdev_nn)
  have hg_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ G_s : HolderSpace α {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} ℝ,
        (∀ p, G_s p = g_int s p) ∧
        ‖G_s‖ ≤ C_int * (τ ^ ((1 - (α : ℝ)) / 2) + R) * ‖w₁ - w₂‖ := fun s hs ↦ by
    let B_low := C_interp * τ ^ ((1 - (α : ℝ)) / 2)
    let B_dev := C_dev * (τ ^ ((1 - (α : ℝ)) / 2) + R)
    let C_int_s := (jbounds.dfZ.M + jbounds.dfZ.L * C_U_max +
      (jbounds.dfP.M + jbounds.dfP.L * C_U_max)) * B_low + 2 * C_DFR * B_dev
    obtain ⟨G_s, hG_eq, hG_norm⟩ := nemNGlob_integrand_bound hα hα1 hΩ_open hΦ'_sm jbounds tube
      (mul_nonneg hCdev_nn (add_nonneg hrpow_nn hR0))
      w₁ w₂ hw₁_r hw₂_r (U_seg s) hs (hUseg_eq_w s) (hUseg_norm s hs) (hUseg_dev s hs)
      hΔw_abs hCDFR (rfl : C_int_s = _)
    have hcoeff : C_int_s ≤ C_int * (τ ^ ((1 - (α : ℝ)) / 2) + R) := by
      have h12_nn : 0 ≤ jbounds.dfZ.M + jbounds.dfZ.L * C_U_max +
          (jbounds.dfP.M + jbounds.dfP.L * C_U_max) :=
        add_nonneg (add_nonneg jbounds.dfZ.hM (mul_nonneg jbounds.dfZ.hL hCU_nn))
          (add_nonneg jbounds.dfP.hM (mul_nonneg jbounds.dfP.hL hCU_nn))
      have hle : (jbounds.dfZ.M + jbounds.dfZ.L * C_U_max +
          (jbounds.dfP.M + jbounds.dfP.L * C_U_max)) * (C_interp * τ ^ ((1 - (α : ℝ)) / 2)) ≤
          (jbounds.dfZ.M + jbounds.dfZ.L * C_U_max +
          (jbounds.dfP.M + jbounds.dfP.L * C_U_max)) *
          (C_interp * (τ ^ ((1 - (α : ℝ)) / 2) + R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR0) hCinterp)
          h12_nn
      dsimp only [C_int_s, B_low, B_dev]
      rw [hCint]
      linarith only [hle]
    exact ⟨G_s, hG_eq, hG_norm.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))⟩
  let B_g : ℝ := C_int * (τ ^ ((1 - (α : ℝ)) / 2) + R) * ‖w₁ - w₂‖
  have hBg_nn : 0 ≤ B_g := mul_nonneg (mul_nonneg hCint_nn
    (add_nonneg hrpow_nn hR0)) (norm_nonneg _)
  obtain ⟨R_diff, hRdiff_eq, hRdiff_norm⟩ := nemNGlob_contraction_rdiff hα hΩ_open hΦ'_3
    tube.hK'_sub tube.j0Of U₁ U₂ w₁ w₂ U_seg hUseg_p hUseg_mem hBg_nn hg_bound
  have hR_eq : g₁ - g₂ = R_diff := HolderSpace.ext fun p ↦ by
    have h1 := nemNGlob_sub_sub
      (holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip U₁ (hU_mem w₁ hw₁_r))
      (holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip U₂ (hU_mem w₂ hw₂_r))
      ((ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_c w2_1)
      ((ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_c w2_2)
      (holderComp hα jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip tube.j0Of hJ0_mem) p
    exact h1.trans ((hftc_R p).trans (hRdiff_eq p).symm)
  have hN_sub_glob :
      nemNGlob hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL
        jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₁ -
      nemNGlob hα hα1 jbounds.phi.hL jbounds.phi.bd jbounds.phi.lip jbounds.dfR.hL
        jbounds.dfR.bd jbounds.dfR.lip tube.j0Of hJ0_mem tube.dJOf θ_supp hU_mem w₂ =
      (((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) R_diff :
        HolderSpace α (slab (E := Euc n) 0 τ) ℝ) := by
    rw [hN1, hN2, ← Submodule.coe_sub,
      ← map_sub ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) g₁ g₂, hR_eq]
  rw [hN_sub_glob, Submodule.norm_coe]
  have hE_le := ContinuousLinearMap.norm_compHolder₂ExtendByZero_le (ContinuousLinearMap.mul ℝ ℝ)
    θ_supp
  have hRdiff_2 : ‖R_diff‖ ≤ 2 * B_g := hRdiff_norm.trans_eq (two_mul B_g).symm
  calc ‖((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) R_diff‖
      ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp‖ * ‖R_diff‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖θ_supp‖) * (2 * B_g) :=
        mul_le_mul hE_le hRdiff_2 (norm_nonneg _) (by positivity)
    _ ≤ (1 * C_θ) * (2 * B_g) := mul_le_mul_of_nonneg_right
        (mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hθ_norm (norm_nonneg _) zero_le_one)
        (by positivity)
    _ = C_N * (τ ^ ((1 - (α : ℝ)) / 2) + R) * ‖w₁ - w₂‖ := by rw [hCN]; dsimp only [B_g]; ring

end HadamardContraction

/-! ### Section 3: Tube closeness, initial-jet lifting, and `C^{2, 1/2}` continuation data -/

section TubeClosenessAndCompatOne

private lemma grad_hess_add_w_eq_alpha {α : ℝ≥0} {P : Euc n → ℝ} {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace α (Euc n) ℝ hab)
    (t : Icc a b) (x : Euc n) (hP : ContDiffAt ℝ 2 P x) :
    gradient (fun y ↦ P y + w (slabMk y t)) x =
      gradient P x + dualSymmCLM n (spatialFDerivL w (slabMk x t)) ∧
    hessianMatrix (fun y ↦ P y + w (slabMk y t)) x =
      hessianMatrix P x + Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) := by
  have hw_cd : ContDiffAt ℝ 2 (fun y ↦ w (slabMk y t)) x := by
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨fun y ↦ spatialFDerivL w (slabMk y t),
        ⟨univ, univ_mem, fun y _ ↦ w.hasSpatialFDerivAt t y⟩, ?_⟩
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
      ⟨fun y ↦ spatialSecondFDerivL w (slabMk y t),
        ⟨univ, univ_mem, fun y _ ↦ w.hasSpatialSecondFDerivAt t y⟩, ?_⟩
    have hcont : Continuous (fun y : Euc n ↦ spatialSecondFDerivL w (slabMk y t)) := by
      simp_rw [← spatialSlice_apply t]
      exact (spatialSecondFDerivL w).continuous.comp (spatialSlice t).continuous
    exact contDiffAt_zero.mpr ⟨univ, univ_mem, hcont.continuousOn⟩
  refine ⟨?_, ?_⟩
  · have h2 : dualSymmCLM n (spatialFDerivL w (slabMk x t)) =
        gradient (fun y ↦ w (slabMk y t)) x := by
      rw [dualSymmCLM_apply]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
      simp [toDual_gradient, w.fderiv_eq t x]
    rw [h2]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
    simp only [map_add, toDual_gradient]
    exact fderiv_add (hP.differentiableAt (by decide)) (hw_cd.differentiableAt (by decide))
  · have h2 : Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) =
        hessianMatrix (fun y ↦ w (slabMk y t)) x := by
      ext i j; simp [hessOfCLM'_apply, hessianMatrix_apply, w.fderiv_fderiv_eq t x]
    change hessianMatrix (P + fun y ↦ w (slabMk y t)) x = _
    rw [hessianMatrix_add hP hw_cd, h2]

/-- Closeness of the `2`-jet of `u = restrictL ... P_glob1 + w` to `K_tube` and the `ε_jet`-ball
around `u₀` for arbitrary `α ∈ (0, 1]` and smooth reference `P`. -/
theorem nemNGlob_tube_closeness {n : ℕ} {α : ℝ≥0}
    {Q K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θ_Q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ_one : closure Q ⊆ interior (θ_Q ⁻¹' {1}))
    (hts_sub_K₁ : tsupport θ_Q ⊆ K₁)
    {P_glob1 : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one}
    (hP_glob1_eq_W : ∀ x ∈ interior (θ_Q ⁻¹' {1}), ∀ t : Icc (0 : ℝ) 1,
      P_glob1 (slabMk x t) = P x t.val)
    {τ₁ δ ε_jet r_jet : ℝ} (hδ_pos : 0 < δ) (hδ_eps : 2 * δ ≤ ε_jet)
    (hr_eq : r_jet = δ / (2 + (n : ℝ) ^ 2))
    (hP_cd : ∀ x ∈ closure Q, ∀ t ∈ Icc (0 : ℝ) τ₁, ContDiffAt ℝ 2 (fun y ↦ P y t) x)
    (hP_jet_close : ∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁,
      dist (parJet2 P (x, t)) (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ δ)
    (hP_tube : ∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ z p R,
      |z - P x t| + ‖p - gradient (fun y ↦ P y t) x‖ +
          ∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P y t) x i j| ≤ δ →
        (x, z, p, R) ∈ K_tube)
    {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ τ₁) (hτ_le1 : τ ≤ 1)
    {R : ℝ} (hRr : R ≤ r_jet)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) (hwR : ‖w‖ ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Q) (t : Icc (0 : ℝ) τ) :
    let u := restrictL le_rfl hτ_le1 hτ P_glob1 + w
    (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
      hessianMatrix (fun y ↦ u (slabMk y t)) x) ∈ K_tube ∧
    dist
      (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
        hessianMatrix (fun y ↦ u (slabMk y t)) x)
      (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ ε_jet := by
  intro u
  have hw_r : ‖w‖ ≤ r_jet := hwR.trans hRr
  have hx_W : x ∈ interior (θ_Q ⁻¹' {1}) := hθ_one hx
  have hx_K1 : x ∈ K₁ := hts_sub_K₁ (subset_tsupport θ_Q
    (by simp [Function.mem_support, show θ_Q x = 1 from interior_subset hx_W]))
  have hev_u : (fun y ↦ u (slabMk y t)) =ᶠ[𝓝 x] fun y ↦ P y t.val + w (slabMk y t) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx_W) fun y hy ↦ by
      dsimp only [u]; rw [ParabolicC2HolderSpace.add_apply, restrictL_apply]
      simpa [inclusion_slabMk] using congrArg (· + w (slabMk y t))
        (hP_glob1_eq_W y hy ⟨t.val, ⟨t.property.1, t.property.2.trans hτ_le1⟩⟩)
  have hpt1 : t.val ∈ Icc (0 : ℝ) τ₁ := ⟨t.property.1, t.property.2.trans hτ₁⟩
  obtain ⟨hgrad_add, hhess_add⟩ := grad_hess_add_w_eq_alpha w t x (hP_cd x hx t.val hpt1)
  have hgrad_u : gradient (fun y ↦ u (slabMk y t)) x =
      gradient (fun y ↦ P y t.val) x + dualSymmCLM n (spatialFDerivL w (slabMk x t)) := by
    rw [← hgrad_add]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
    simpa only [toDual_gradient] using hev_u.fderiv_eq
  have hhess_u : hessianMatrix (fun y ↦ u (slabMk y t)) x =
      hessianMatrix (fun y ↦ P y t.val) x +
        Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) := by
    rw [← hhess_add]; ext i j; simp only [hessianMatrix_apply]; rw [hev_u.fderiv.fderiv_eq]
  obtain ⟨h0, h1, _, h2⟩ := l1_jet_bounds' w (slabMk x t)
  have hsum_bd : |u (slabMk x t) - P x t.val| +
      ‖gradient (fun y ↦ u (slabMk y t)) x - gradient (fun y ↦ P y t.val) x‖ +
      (∑ i, ∑ j, |hessianMatrix (fun y ↦ u (slabMk y t)) x i j -
        hessianMatrix (fun y ↦ P y t.val) x i j|) ≤ δ := by
    rw [hev_u.eq_of_nhds, hgrad_u, hhess_u]
    simp only [add_sub_cancel_left, Matrix.add_apply, Matrix.of_apply]
    calc |w (slabMk x t)| + ‖dualSymmCLM n (spatialFDerivL w (slabMk x t))‖ +
          ∑ i, ∑ j, |hessOfCLM' n (spatialSecondFDerivL w (slabMk x t)) i j|
        ≤ (2 + (n : ℝ) ^ 2) * ‖w‖ :=
          (add_le_add (add_le_add h0 h1) h2).trans_eq (by ring)
      _ ≤ (2 + (n : ℝ) ^ 2) * r_jet := mul_le_mul_of_nonneg_left hw_r (by positivity)
      _ = δ := by rw [hr_eq]; field_simp [(by positivity : (0 : ℝ) < 2 + (n : ℝ) ^ 2).ne']
  have hd_P1 : dist (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
      hessianMatrix (fun y ↦ u (slabMk y t)) x) (parJet2 P (x, t.val)) ≤ δ := by
    rw [parJet2_apply]
    have hS_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        |hessianMatrix (fun y ↦ u (slabMk y t)) x i j - hessianMatrix (fun y ↦ P y t.val) x i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmat := dist_matrix_le_sum_abs (hessianMatrix (fun y ↦ u (slabMk y t)) x)
      (hessianMatrix (fun y ↦ P y t.val) x)
    have hz_nn := abs_nonneg (u (slabMk x t) - P x t.val)
    have hp_nn := norm_nonneg
      (gradient (fun y ↦ u (slabMk y t)) x - gradient (fun y ↦ P y t.val) x)
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, dist_eq_norm]
    exact max_le hδ_pos.le (max_le (by linarith only [hz_nn, hp_nn, hS_nn, hsum_bd])
      (max_le (by linarith only [hz_nn, hp_nn, hS_nn, hsum_bd])
        (hmat.trans (by linarith only [hz_nn, hp_nn, hS_nn, hsum_bd]))))
  exact ⟨hP_tube x hx_K1 t.val hpt1 _ _ _ hsum_bd, (dist_triangle _ _ _).trans
    ((add_le_add hd_P1 (hP_jet_close x hx_K1 t.val hpt1)).trans (by linarith only [hδ_eps]))⟩

/-- Constructs the uniform `HolderSpace α` lift `J0_of` of the initial `2`-jet `nemJ0' u₀` on
`{p : slab 0 τ | p.space ∈ K₁}` for arbitrary `0 < α ≤ 1`. -/
theorem nemNGlob_exists_J0_of {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {U_init U_ok K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU_ok : IsOpen U_ok) (hU_ok_sub : U_ok ⊆ U_init)
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hK₁_comp : IsCompact K₁) (hK₁_sub : K₁ ⊆ U_ok)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hstar_tube : ∀ x ∈ K₁, ∀ q, dist q (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ 2 * δ →
      ∀ r ∈ Icc (0 : ℝ) 1,
        (1 - r) • (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) + r • q ∈ K_tube) :
    ∃ (C_J0 : ℝ) (J0_of : ∀ {τ : ℝ},
        HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁} (Jet4' n)),
      0 ≤ C_J0 ∧
      (∀ {τ : ℝ} (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁}),
        J0_of p = nemJ0' u₀ (ParabolicSpaceTime.space p.val.val)) ∧
      (∀ {τ : ℝ}, ‖J0_of (τ := τ)‖ ≤ C_J0) ∧
      (∀ {τ : ℝ} (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁}),
        J0_of p ∈ toJet4' '' K_tube) := by
  let J₀' := nemJ0' u₀
  have hJ₀'_cd : ContDiffOn ℝ 1 J₀' U_ok := fun x hx ↦ by
    have hu := hu₀_sm x (hU_ok_sub hx)
    have hgrad : (fun y ↦ gradient u₀ y) = fun y ↦ dualSymmCLM n (fderiv ℝ u₀ y) := funext fun y ↦
      by rw [dualSymmCLM_apply]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
         simp [toDual_gradient]
    have hhess : (fun y i j ↦ hessianMatrix u₀ y i j) =
        fun y ↦ hessOfCLM' n (fderiv ℝ (fderiv ℝ u₀) y) := funext fun y ↦ by
      ext i j; simp [hessianMatrix_apply]
    have hcd_g : ContDiffAt ℝ 1 (fun y ↦ gradient u₀ y) x := by
      rw [hgrad]; exact (dualSymmCLM n).contDiff.contDiffAt.comp x
        ((hu.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ (2 : ℕ) u₀ x).fderiv_right
          (m := 1) (by decide))
    have hcd_h : ContDiffAt ℝ 1 (fun y i j ↦ hessianMatrix u₀ y i j) x := by
      rw [hhess]; exact (hessOfCLM' n).contDiff.contDiffAt.comp x
        (((hu.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ (3 : ℕ) u₀ x).fderiv_right
          (m := 2) (by decide)).fderiv_right (m := 1) (by decide))
    exact (contDiffAt_id.prodMk ((hu.of_le (WithTop.coe_le_coe.mpr le_top)).prodMk
      (hcd_g.prodMk hcd_h))).contDiffWithinAt
  obtain ⟨M_J0, L_J0, hMJ0_nn, hLJ0_nn, hJ0_bd, hJ0_lip⟩ :=
    exists_norm_lip_of_contDiffOn_isCompact hU_ok hK₁_comp hK₁_sub hJ₀'_cd
  let C_J0 : ℝ := M_J0 + (2 * M_J0 + L_J0)
  have hα_le1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  let J0_of : ∀ {τ : ℝ},
      HolderSpace α {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} (Jet4' n) :=
    fun {τ} ↦ mkHolderSpace hα (show (0 : ℝ) ≤ 2 * M_J0 + L_J0 by positivity)
      (fun p ↦ hJ0_bd _ p.property) fun p q ↦ by
      have hdpq := dist_space_le p.val.val q.val.val
      by_cases hd1 : dist p q ≤ 1
      · have h1 : dist p q ≤ dist p q ^ (α : ℝ) := by
          by_cases hd0 : dist p q = 0
          · rw [hd0, Real.zero_rpow (NNReal.coe_pos.mpr hα).ne']
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
              (lt_of_le_of_ne dist_nonneg (Ne.symm hd0)) hd1 hα_le1
        have hlip_le : ‖J₀' p.val.val.space - J₀' q.val.val.space‖ ≤ L_J0 * dist p q :=
          (hJ0_lip _ p.property _ q.property).trans (by
            rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hdpq hLJ0_nn)
        exact hlip_le.trans
          (mul_le_mul (by linarith only [hMJ0_nn]) h1 dist_nonneg (by positivity))
      · push Not at hd1
        have h1 : ‖J₀' p.val.val.space - J₀' q.val.val.space‖ ≤ 2 * M_J0 :=
          (norm_sub_le _ _).trans (by linarith [hJ0_bd _ p.property, hJ0_bd _ q.property])
        exact (h1.trans (by linarith : 2 * M_J0 ≤ (2 * M_J0 + L_J0) * 1)).trans
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hd1.le α.coe_nonneg) (by positivity))
  have hJ0_of_eq : ∀ {τ : ℝ} (p : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁}),
      J0_of p = J₀' p.val.val.space := fun p ↦ mkHolderSpace_apply hα _ _ _ p
  refine ⟨C_J0, J0_of, by dsimp only [C_J0]; positivity, hJ0_of_eq, fun {τ} ↦
    norm_mkHolderSpace_le hα hMJ0_nn (show (0 : ℝ) ≤ 2 * M_J0 + L_J0 by positivity) _ _,
    fun p ↦ ?_⟩
  rw [hJ0_of_eq]
  have hmem := hstar_tube p.val.val.space p.property
    (p.val.val.space, u₀ p.val.val.space, gradient u₀ p.val.val.space,
      hessianMatrix u₀ p.val.val.space)
    (by rw [dist_self]; exact mul_nonneg zero_le_two hδ_pos.le)
    0 (left_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hmem; exact ⟨_, hmem, rfl⟩

/-- Tube membership `(J0_of + dJ_of + nemWjet hα1 w) p ∈ toJet4' '' K_tube` for `‖w‖ ≤ r_jet`
around an arbitrary reference function `P` and arbitrary `α ≤ 1`. -/
theorem nemNGlob_u_mem_of_norm {n : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r_jet τ₁ δ : ℝ}
    (hr_eq : r_jet = δ / (2 + (n : ℝ) ^ 2))
    (hP_tube : ∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ z p R,
      |z - P x t| + ‖p - gradient (fun y ↦ P y t) x‖ +
          ∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P y t) x i j| ≤ δ →
        (x, z, p, R) ∈ K_tube)
    {τ : ℝ} {hτ : 0 < τ} (hτ₁ : τ ≤ τ₁)
    (J0_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁}
      (Jet4' n))
    (hJ0_of_eq : ∀ p, J0_of p = nemJ0' u₀ (ParabolicSpaceTime.space p.val.val))
    (dJ_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁}
      (Jet4' n))
    (hdJ_eq : ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁},
      dJ_of p =
        (0, P p.val.val.space p.val.val.time - u₀ p.val.val.space,
          gradient (fun y ↦ P y p.val.val.time) p.val.val.space - gradient u₀ p.val.val.space,
          fun i j ↦ hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space i j -
            hessianMatrix u₀ p.val.val.space i j))
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) (hw : ‖w‖ ≤ r_jet)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁}) :
    ((J0_of + dJ_of + nemWjet hα1 w :
      HolderSpace α
        {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁} (Jet4' n)) p) ∈
    toJet4' '' K_tube := by
  have hpt1 : p.val.val.time ∈ Icc (0 : ℝ) τ₁ :=
    ⟨(mem_slab.mp p.val.property).1, (mem_slab.mp p.val.property).2.trans hτ₁⟩
  have hU_eq : ofJet4' ((J0_of + dJ_of + nemWjet hα1 w :
        HolderSpace α {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} (Jet4' n)) p) =
      (p.val.val.space, P p.val.val.space p.val.val.time + w p.val,
        gradient (fun y ↦ P y p.val.val.time) p.val.val.space +
          dualSymmCLM n (spatialFDerivL w p.val),
        hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space +
          Matrix.of (hessOfCLM' n (spatialSecondFDerivL w p.val))) := by
    rw [HolderSpace.add_apply, HolderSpace.add_apply, hJ0_of_eq p,
      hdJ_eq p, nemWjet_apply (K₁ := K₁) w p, nemJ0'_def, toJet4'_def, ofJet4'_def]
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel]
    · simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel]
    · exact ofJet4'_add_three_hess _ _ _
  refine ⟨ofJet4' _, ?_, toJet4'_ofJet4' _⟩
  · rw [hU_eq]; refine hP_tube _ p.property p.val.val.time hpt1 _ _ _ ?_
    obtain ⟨h0, h1, _, h2⟩ := l1_jet_bounds' w p.val
    rw [add_sub_cancel_left, add_sub_cancel_left]
    simp only [Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left]
    have hrj : (2 + (n : ℝ) ^ 2) * r_jet = δ := by
      rw [hr_eq]; exact mul_div_cancel₀ δ (by positivity)
    exact ((add_le_add (add_le_add h0 h1) h2).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq hrj)

/-- Global cutoff Nemytskii operator, compact jet tube, compatibility polynomial lift, and
quantitative `HolderSpace (1 / 2)` residual and Hadamard FTC contraction bounds. -/
theorem exists_nemytskii_contraction_data
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε_jet : ℝ}
    (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hε_jet : 0 < ε_jet) :
    ∃ (τ₁ r_jet M_res C_N : ℝ)
      (K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ))
      (W_Q : Set (EuclideanSpace ℝ (Fin n)))
      (P₁_glob1 : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one)
      (N_glob : ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ₁ →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →
        HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      0 < τ₁ ∧ τ₁ ≤ 1 ∧ 0 < r_jet ∧ 0 ≤ M_res ∧ 0 ≤ C_N ∧
      IsCompact K_tube ∧ K_tube ⊆ Ω_jet ∧
      IsOpen W_Q ∧ closure Q ⊆ W_Q ∧
      (∀ x ∈ W_Q, ∀ t : Icc (0 : ℝ) 1,
        P₁_glob1 (slabMk x t) = nlCompatPoly F u₀ 1 x t.val) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) 1, P₁_glob1 (slabMk x t) = g x) ∧
      (∀ {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ τ₁)
        (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ((∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          ∀ x, N_glob hτ hτ₁ w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        ((∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          ∀ x ∈ frontier Q,
            N_glob hτ hτ₁ w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (‖w‖ ≤ r_jet → ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
          N_glob hτ hτ₁ w (slabMk x t) =
            F x (nlCompatPoly F u₀ 1 x t.val + w (slabMk x t))
              (gradient (fun y ↦ nlCompatPoly F u₀ 1 y t.val + w (slabMk y t)) x)
              (hessianMatrix (fun y ↦ nlCompatPoly F u₀ 1 y t.val + w (slabMk y t)) x) -
            (∑ i, ∑ j,
              matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x) i j *
                spatialSecondFDerivL w (slabMk x t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
            deriv (nlCompatPoly F u₀ 1 x) t.val)) ∧
      (∀ {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ τ₁),
        ‖N_glob hτ hτ₁ 0‖ ≤ M_res * τ ^ (3 / 4 : ℝ)) ∧
      (∀ {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ τ₁) {R : ℝ}, 0 ≤ R → R ≤ 1 → R ≤ r_jet →
        ∀ w₁ w₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, w₁ (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          (∀ x, w₂ (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          ‖w₁‖ ≤ R → ‖w₂‖ ≤ R →
          ‖N_glob hτ hτ₁ w₁ - N_glob hτ hτ₁ w₂‖ ≤
            C_N * (τ ^ (1 / 4 : ℝ) + R) * ‖w₁ - w₂‖) ∧
      (∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ₁ → ∀ (hτ_le1 : τ ≤ 1) {R : ℝ}, 0 ≤ R → R ≤ r_jet →
        ∀ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          ‖w‖ ≤ R →
          ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            let u := restrictL le_rfl hτ_le1 hτ P₁_glob1 + w
            (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
              hessianMatrix (fun y ↦ u (slabMk y t)) x) ∈ K_tube ∧
            dist
              (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
                hessianMatrix (fun y ↦ u (slabMk y t)) x)
              (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ ε_jet) := by
  classical
  obtain ⟨U_ok, K₁, K_tube, θ_Q, θ_holder, P₁_glob1, τ₁, δ, M_P, C_θ,
    hU_ok, hU_ok_sub, hcl_ok, hU_ok_jet, hK₁_comp, hK₁_sub, hθ_one, hts_sub_K₁,
    hK_tube_comp, hK_tube_sub, hτ₁_pos, hτ₁_le1, hδ_pos, hδ_eps, hMP_nn, hCθ_nn,
    hθ_holder_eq, hθ_holder_norm, hP₁_glob1_eq_W, hP₁_glob1_bdy,
    hP₁_jet_close, hP₁_tube, hstar_tube, hres_bd, hjet_bd⟩ :=
    exists_compat_collar_and_tube hQ hΩ hF_sm hU_init hcl_init hu₀_sm hcompat hjet_init hε_jet
  let P₁ := nlCompatPoly F u₀ 1
  let r_jet : ℝ := δ / (2 + (n : ℝ) ^ 2)
  have hr_jet_pos : 0 < r_jet := div_pos hδ_pos (by positivity)
  let Ω'_jet : Set (Jet4' n) := ofJet4' ⁻¹' Ω_jet
  have hΩ' : IsOpen Ω'_jet := hΩ.preimage (contDiff_ofJet4' n).continuous
  have hK'_comp : IsCompact (toJet4' '' K_tube) :=
    hK_tube_comp.image (contDiff_toJet4' n).continuous
  have hK'_sub : toJet4' '' K_tube ⊆ Ω'_jet := by rintro _ ⟨q, hq, rfl⟩; exact hK_tube_sub hq
  have hΦ'_sm : ContDiffOn ℝ ∞ (nemPhi' F) Ω'_jet :=
    hF_sm.comp (contDiff_ofJet4' n).contDiffOn fun _ hq ↦ hq
  have hΦ'_3 : ContDiffOn ℝ 3 (nemPhi' F) Ω'_jet := hΦ'_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΦ'_fd : ContDiffOn ℝ 2 (fderiv ℝ (nemPhi' F)) Ω'_jet := fun q hq ↦
    ((hΦ'_sm.contDiffAt (hΩ'.mem_nhds hq)).of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffAt ℝ (3 : ℕ) (nemPhi' F) q).fderiv_right (m := 2) (by decide) |>.contDiffWithinAt
  have hDFR_cd2 : ContDiffOn ℝ 2 (nemDFR F) Ω'_jet :=
    ((ContinuousLinearMap.compL ℝ (Fin n → Fin n → ℝ) (Jet4' n) ℝ).flip (injR' n)).contDiff
      |>.comp_contDiffOn hΦ'_fd
  obtain ⟨M_Φ, L_Φ, hMΦ_nn, hLΦ_nn, hΦ_bd, hΦ_lip⟩ := exists_norm_lip_of_contDiffOn_isCompact hΩ'
    hK'_comp hK'_sub (hΦ'_3.of_le (by norm_num))
  obtain ⟨M_Z, L_Z, hMZ_nn, hLZ_nn, hZ_bd, hZ_lip⟩ := exists_norm_lip_of_contDiffOn_isCompact hΩ'
    hK'_comp hK'_sub ((hΦ'_fd.clm_apply (contDiffOn_const (c := injZ' n 1))).of_le (by norm_num))
  obtain ⟨M_P_op, L_P_op, hMPop_nn, hLPop_nn, hP_bd, hP_lip⟩ :=
    exists_norm_lip_of_contDiffOn_isCompact hΩ' hK'_comp hK'_sub
      (((ContinuousLinearMap.compL ℝ (Euc n) (Jet4' n) ℝ).flip (injP' n)).contDiff.comp_contDiffOn
        (hΦ'_fd.of_le (by norm_num)))
  obtain ⟨M_R, L_R, hMR_nn, hLR_nn, hR_bd, hR_lip⟩ := exists_norm_lip_of_contDiffOn_isCompact hΩ'
    hK'_comp hK'_sub (hDFR_cd2.of_le (by norm_num))
  obtain ⟨M_DR, L_DR, hMDR_nn, hLDR_nn, hDR_bd, hDR_lip⟩ :=
    exists_norm_lip_of_contDiffOn_isCompact hΩ' hK'_comp hK'_sub fun q hq ↦
      ((hDFR_cd2.contDiffAt (hΩ'.mem_nhds hq)).fderiv_right (m := 1) (by decide)).contDiffWithinAt
  let jbounds : NemytskiiJetLipBounds n F K_tube :=
    { phi := ⟨M_Φ, L_Φ, hMΦ_nn, hLΦ_nn, hΦ_bd, hΦ_lip⟩
      dfZ := ⟨M_Z, L_Z, hMZ_nn, hLZ_nn, hZ_bd, hZ_lip⟩
      dfP := ⟨M_P_op, L_P_op, hMPop_nn, hLPop_nn, hP_bd, hP_lip⟩
      dfR := ⟨M_R, L_R, hMR_nn, hLR_nn, hR_bd, hR_lip⟩
      d2fR := ⟨M_DR, L_DR, hMDR_nn, hLDR_nn, hDR_bd, hDR_lip⟩ }
  have h12_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have h12_le1 : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨C_J0, J0_of, hCJ0_nn, hJ0_of_eq, hJ0_of_norm, hJ0_of_mem⟩ :=
    nemNGlob_exists_J0_of h12_pos h12_le1 hU_ok hU_ok_sub hu₀_sm hK₁_comp hK₁_sub hδ_pos hstar_tube
  let θ_supp : ∀ {τ : ℝ},
      supportedHolderSubmodule (Y := ℝ) (1 / 2 : ℝ≥0)
        {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} :=
    fun {τ} ↦ ⟨HolderSpace.compSlabSpaceL (a := 0) (b := τ) θ_holder,
      mem_supportedHolderSubmodule_iff.mpr fun p hp ↦ by
        rw [HolderSpace.compSlabSpaceL_apply, hθ_holder_eq]
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hp (hts_sub_K₁ h)⟩
  have hθ_supp_norm : ∀ {τ : ℝ}, ‖θ_supp (τ := τ)‖ ≤ C_θ := fun {τ} ↦
    (HolderSpace.norm_compSlabSpaceL_apply_le θ_holder).trans (by linarith [hθ_holder_norm])
  let dJ_of : ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₁ →
      HolderSpace (1 / 2 : ℝ≥0) {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} (Jet4' n) :=
    fun hτ hτ₁ ↦ (hjet_bd hτ hτ₁).choose
  have hU_mem_of_norm : ∀ {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ τ₁)
      (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (Euc n) ℝ hτ), ‖w‖ ≤ r_jet →
      ∀ p : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁},
        ((J0_of (τ := τ) + dJ_of hτ hτ₁ + nemWjet h12_le1 w :
          HolderSpace (1 / 2 : ℝ≥0) {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} (Jet4' n)) p) ∈
        toJet4' '' K_tube := fun {τ} hτ hτ₁ w hw p ↦
    nemNGlob_u_mem_of_norm h12_le1 rfl hP₁_tube hτ₁ (J0_of (τ := τ)) hJ0_of_eq (dJ_of hτ hτ₁)
      (fun p' ↦ (hjet_bd hτ hτ₁).choose_spec.1 p') w hw p
  let N_glob : ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ₁ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (Euc n) ℝ hτ →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := Euc n) 0 τ) ℝ :=
    fun hτ hτ₁ w ↦ nemNGlob h12_pos h12_le1 hLΦ_nn hΦ_bd hΦ_lip hLR_nn hR_bd hR_lip
      (J0_of (τ := _)) (hJ0_of_mem (τ := _)) (dJ_of hτ hτ₁) (θ_supp (τ := _))
      (hU_mem_of_norm hτ hτ₁) w
  let C_U_max := C_J0 + M_P + 25
  let C_DFR := M_DR + L_DR * (C_J0 + C_U_max)
  let C_dev := M_P + 25
  let C_int := (M_Z + L_Z * C_U_max + (M_P_op + L_P_op * C_U_max)) * 24 + 2 * C_DFR * C_dev
  have hCU_nn : 0 ≤ C_U_max := add_nonneg (add_nonneg hCJ0_nn hMP_nn) (by norm_num)
  have hCDFR_nn : 0 ≤ C_DFR :=
    add_nonneg hMDR_nn (mul_nonneg hLDR_nn (add_nonneg hCJ0_nn hCU_nn))
  have hCdev_nn : 0 ≤ C_dev := add_nonneg hMP_nn (by norm_num)
  have hCint_nn : 0 ≤ C_int := add_nonneg
    (mul_nonneg (add_nonneg (add_nonneg hMZ_nn (mul_nonneg hLZ_nn hCU_nn))
      (add_nonneg hMPop_nn (mul_nonneg hLPop_nn hCU_nn))) (by norm_num))
    (mul_nonneg (mul_nonneg zero_le_two hCDFR_nn) hCdev_nn)
  refine ⟨τ₁, r_jet, C_θ * M_P, 2 * C_θ * C_int, K_tube, interior (θ_Q ⁻¹' {1}), P₁_glob1, N_glob,
    hτ₁_pos, hτ₁_le1, hr_jet_pos, mul_nonneg hCθ_nn hMP_nn,
    mul_nonneg (mul_nonneg zero_le_two hCθ_nn) hCint_nn,
    hK_tube_comp, hK_tube_sub, isOpen_interior, hθ_one, hP₁_glob1_eq_W, hP₁_glob1_bdy,
    ?_, ?_, ?_, ?_⟩
  · intro τ hτ hτ₁ w
    have hval0 : (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∀ x, N_glob hτ hτ₁ w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := fun hw0 x ↦
      nemNGlob_zero_init h12_pos h12_le1 hLΦ_nn hΦ_bd hΦ_lip hLR_nn hR_bd hR_lip
        (J0_of (τ := τ)) (hJ0_of_eq (τ := τ)) (hJ0_of_mem (τ := τ))
        (dJ_of hτ hτ₁) (fun p ↦ (hjet_bd hτ hτ₁).choose_spec.1 p) (θ_supp (τ := τ))
        (hU_mem_of_norm hτ hτ₁) ⟨0, left_mem_Icc.mpr hτ.le⟩
        (fun y ↦ nlCompatPoly_at_zero F u₀ 1 y) w hw0 x
    refine ⟨hval0, fun hw0 x _ ↦ hval0 hw0 x, fun hw x hx t ↦ ?_⟩
    have hx_W : x ∈ interior (θ_Q ⁻¹' {1}) := hθ_one hx
    have hx_Q1 : θ_Q x = 1 := interior_subset hx_W
    have hx_K1 : x ∈ K₁ := hts_sub_K₁ (subset_tsupport θ_Q
      (by rw [Function.mem_support, hx_Q1]; exact one_ne_zero))
    have hθ_val : ((θ_supp (τ := τ) :
        HolderSpace (1 / 2 : ℝ≥0) (slab (E := Euc n) 0 τ) ℝ)) (slabMk x t) = 1 := by
      change (HolderSpace.compSlabSpaceL (a := 0) (b := τ) θ_holder) (slabMk x t) = 1
      rw [HolderSpace.compSlabSpaceL_apply, space_slabMk, hθ_holder_eq, hx_Q1]
    have hP_cd : ContDiffAt ℝ 2 (fun y ↦ nlCompatPoly F u₀ 1 y t.val) x :=
      ((contDiffAt_nlCompatPoly hΩ hF_sm (hu₀_sm x (hU_ok_sub (hcl_ok hx)))
        (hU_ok_jet x (hcl_ok hx)) 1 t.val).of_le (WithTop.coe_le_coe.mpr le_top)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    simpa only [deriv_nlCompatPoly_one_eq] using
      nemNGlob_pointwise_pde_eq h12_pos h12_le1 hΦ'_sm hLΦ_nn hΦ_bd hΦ_lip hLR_nn hR_bd hR_lip
        (J0_of (τ := τ)) (hJ0_of_eq (τ := τ)) (hJ0_of_mem (τ := τ))
        (dJ_of hτ hτ₁) (fun p ↦ (hjet_bd hτ hτ₁).choose_spec.1 p) (θ_supp (τ := τ))
        (hU_mem_of_norm hτ hτ₁) hΩ' w hw hx_K1 (hU_ok_jet x (hcl_ok hx)) hP_cd hθ_val
  · intro τ hτ hτ₁
    exact (nemNGlob_zero_norm_le h12_pos h12_le1 hLΦ_nn hΦ_bd hΦ_lip hLR_nn hR_bd hR_lip
      (J0_of (τ := τ)) (hJ0_of_eq (τ := τ)) (hJ0_of_mem (τ := τ))
      (dJ_of hτ hτ₁) (fun p ↦ (hjet_bd hτ hτ₁).choose_spec.1 p) (θ_supp (τ := τ))
      (hθ_supp_norm (τ := τ)) (hU_mem_of_norm hτ hτ₁) hr_jet_pos (hres_bd hτ hτ₁).choose
      (fun p ↦ by simpa only [deriv_nlCompatPoly_one_eq] using (hres_bd hτ hτ₁).choose_spec.1 p)
      (hres_bd hτ hτ₁).choose_spec.2).trans_eq (by ring)
  · intro τ hτ hτ₁ R hR0 hR1 hRr w₁ w₂ hw₁_0 hw₂_0 hw₁_R hw₂_R
    have hτ_le1 : τ ≤ 1 := hτ₁.trans hτ₁_le1
    let tube : ParabolicJetTubeBounds (1 / 2 : ℝ≥0) K₁ K_tube Ω'_jet u₀ P₁ hτ :=
      ⟨r_jet, δ, C_J0, J0_of (τ := τ), dJ_of hτ hτ₁, hJ0_of_eq (τ := τ), hJ0_of_norm (τ := τ),
        (hjet_bd hτ hτ₁).choose_spec.1,
        fun x hx t ht ↦ hP₁_jet_close x hx t ⟨ht.1, ht.2.trans hτ₁⟩, hstar_tube, hK'_sub, rfl⟩
    have hdJ_14 : ‖tube.dJOf‖ ≤ M_P * τ ^ ((1 - ((1 / 2 : ℝ≥0) : ℝ)) / 2) :=
      (hjet_bd hτ hτ₁).choose_spec.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hτ hτ_le1 (by norm_num)) hMP_nn)
    have hhalf_eq : (1 - ((1 / 2 : ℝ≥0) : ℝ)) / 2 = (1 / 4 : ℝ) := by norm_num
    simpa only [hhalf_eq] using nemNGlob_contraction_le h12_pos h12_le1 hΩ' hΦ'_sm jbounds hτ
      hτ_le1 tube (hJ0_of_mem (τ := τ)) hMP_nn hdJ_14 (θ_supp (τ := τ))
      (hθ_supp_norm (τ := τ)) (hU_mem_of_norm hτ hτ₁) hR0 hR1 hRr (by norm_num) (by norm_num)
      (fun w hw0 ↦
        (norm_valueHolderL_add_spatialFDerivHolderL_le_rpow_of_zero_init h12_le1 hτ hτ_le1 w hw0).2)
      (fun w hw0 ↦ nemWjet_norm_le_uniform hτ_le1 w hw0)
      w₁ w₂ hw₁_0 hw₂_0 hw₁_R hw₂_R C_U_max C_DFR C_dev C_int (2 * C_θ * C_int)
      rfl rfl rfl rfl rfl
  · intro τ hτ hτ₁ hτ_le1 R _ hRr w hwR x hx t
    exact nemNGlob_tube_closeness hθ_one hts_sub_K₁ hP₁_glob1_eq_W hδ_pos hδ_eps rfl
      (fun y hy s _ ↦ ((contDiffAt_nlCompatPoly hΩ hF_sm (hu₀_sm y (hU_ok_sub (hcl_ok hy)))
        (hU_ok_jet y (hcl_ok hy)) 1 s).of_le (WithTop.coe_le_coe.mpr le_top)).comp y
        (contDiffAt_id.prodMk contDiffAt_const))
      hP₁_jet_close hP₁_tube hτ hτ₁ hτ_le1 hRr w hwR hx t

end TubeClosenessAndCompatOne

end PaperLib.Analysis.PDE.Parabolic

end
