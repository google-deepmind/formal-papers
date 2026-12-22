module

public import PaperLib.Analysis.PDE.NonlinearParabolicRegularity.NemytskiiContraction

/-!
# Short-Time `C^{2, 1/2}` Nonlinear Parabolic Continuation from Linear Solvability

Runs a telescoping Picard iteration using a right-inverse linear parabolic solver `hlin` and the
global cutoff Nemytskii contraction operator (`NemytskiiContraction`) to prove short-time
`ParabolicC2HolderSpace (1 / 2)` existence (`exists_shortTime_c2alpha_of_linear_solver`).

## Main declarations

* `TauCeti.PDE.exists_shortTime_c2alpha_of_linear_solver`
* `TauCeti.PDE.shortTime_c2alpha_fin2_witness`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology ParabolicSpaceTime ParabolicC2HolderSpace TauCeti
open PaperLib.Analysis.PDE.Parabolic
open PaperLib.Analysis.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private def toJet4' (q : Jet4 n) : Jet4' n := (q.1, q.2.1, q.2.2.1, fun i j ↦ q.2.2.2 i j)

private def ofJet4' (q : Jet4' n) : Jet4 n := (q.1, q.2.1, q.2.2.1, Matrix.of q.2.2.2)

private lemma contDiff_ofJet4' (n : ℕ) : ContDiff ℝ ∞ (ofJet4' (n := n)) := by
  let ofMat : (Fin n → Fin n → ℝ) →L[ℝ] Mat n :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (ofMat.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))

private lemma contDiff_toJet4' (n : ℕ) : ContDiff ℝ ∞ (toJet4' (n := n)) := by
  let entry : Fin n → Fin n → Mat n →L[ℝ] ℝ := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
        (entry i j).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))


/-! ### Section 2: Uniform parabolicity radius on the 2-jet tube -/

section ParabolicityRadius

private lemma isUniformlyParabolicMatrix_of_close' (hn : 0 < n) {lam₀ Lam₀ : ℝ}
    {A B : Mat n} (hB : IsUniformlyParabolicMatrix lam₀ Lam₀ B) (hA_symm : A.IsSymm)
    (hclose : ∀ i j, |A i j - B i j| ≤ min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ))) :
    IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀) A := by
  have hB_bilin := (isUniformlyParabolicMatrix_iff (A := B)).mp hB
  rw [isUniformlyParabolicMatrix_iff]
  refine ⟨by linarith [hB_bilin.1], by linarith [hB_bilin.1, hB_bilin.2.1], hA_symm, fun ξ ↦ ?_⟩
  have herr : |∑ i, ∑ j, (A i j - B i j) * ξ i * ξ j| ≤
      min (lam₀ / 2) Lam₀ * ‖ξ‖ ^ 2 := by
    have hxi : ∀ i : Fin n, |ξ i| ≤ ‖ξ‖ := fun i ↦ PiLp.norm_apply_le ξ i
    calc |∑ i, ∑ j, (A i j - B i j) * ξ i * ξ j|
        ≤ ∑ i : Fin n, ∑ j : Fin n, |(A i j - B i j) * ξ i * ξ j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
            (min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ)) * ‖ξ‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hmin_nn : 0 ≤ min (lam₀ / 2) Lam₀ :=
            le_min (by linarith [hB_bilin.1]) (by linarith [hB_bilin.1, hB_bilin.2.1])
          calc |A i j - B i j| * |ξ i| * |ξ j|
              ≤ (min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ))) * ‖ξ‖ * ‖ξ‖ := by
                refine mul_le_mul (mul_le_mul (hclose i j) (hxi i) (abs_nonneg _) (by positivity))
                  (hxi j) (abs_nonneg _) (by positivity)
            _ = min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ)) * ‖ξ‖ ^ 2 := by ring
      _ = min (lam₀ / 2) Lam₀ * ‖ξ‖ ^ 2 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hn_ne]
  have hsum_eq : (∑ i, ∑ j, A i j * ξ i * ξ j) =
      (∑ i, ∑ j, B i j * ξ i * ξ j) + ∑ i, ∑ j, (A i j - B i j) * ξ i * ξ j := by
    simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hB_bd := hB_bilin.2.2.2 ξ
  have habs := abs_le.mp herr
  have hmin1 : min (lam₀ / 2) Lam₀ ≤ lam₀ / 2 := min_le_left _ _
  have hmin2 : min (lam₀ / 2) Lam₀ ≤ Lam₀ := min_le_right _ _
  have hnorm_sq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
  constructor <;> nlinarith [hB_bd.1, hB_bd.2, habs.1, habs.2]

private lemma exists_parabolic_close_radius
    {Q U_init : Set (Euc n)} {Ω_jet : Set (Jet4 n)}
    {F : Euc n → ℝ → Euc n → Mat n → ℝ} {u₀ : Euc n → ℝ} {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : Jet4 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_symm : ∀ x z p (R : Mat n), (x, z, p, R) ∈ Ω_jet →
      (matrixPartialDeriv (F x z p) R).IsSymm)
    (hcl_init : closure Q ⊆ U_init)
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x))) :
    ∃ r_par > 0, ∀ x ∈ closure Q, ∀ q : Jet4 n,
      dist q (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ r_par →
      q ∈ Ω_jet ∧ IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
        (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2) := by
  let J₀ : Euc n → Jet4 n := fun x ↦ (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
  have hJ₀_cont : ContinuousOn J₀ (closure Q) := fun x hx ↦ by
    have hu := hu₀_sm x (hcl_init hx)
    have hgrad : ContinuousAt (gradient u₀) x := by
      have heq : gradient u₀ = fun y ↦
          (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ u₀ y) := by
        funext y; apply (InnerProductSpace.toDual ℝ (Euc n)).injective; simp [toDual_gradient]
      rw [heq]; exact (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.continuousAt.comp
        ((hu.of_le (WithTop.coe_le_coe.mpr le_top) :
          ContDiffAt ℝ (1 : ℕ) u₀ x).fderiv_right (m := 0) (by decide)).continuousAt
    have hhess : ContinuousAt (hessianMatrix u₀) x := by
      have heq : hessianMatrix u₀ = fun y ↦ Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        ext y i j; exact hessianMatrix_apply u₀ y i j
      rw [heq]; exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        ((((hu.of_le (WithTop.coe_le_coe.mpr le_top) :
          ContDiffAt ℝ (2 : ℕ) u₀ x).fderiv_right (m := 1) (by decide)).fderiv_right
          (m := 0) (by decide)).continuousAt.clm_apply
          continuousAt_const).clm_apply continuousAt_const
    exact (continuousAt_id.prodMk (hu.continuousAt.prodMk (hgrad.prodMk hhess))).continuousWithinAt
  have hK₀_comp : IsCompact (J₀ '' closure Q) := hQ.isCompact_closure.image_of_continuousOn hJ₀_cont
  have hK₀_sub : J₀ '' closure Q ⊆ Ω_jet := by rintro _ ⟨x, hx, rfl⟩; exact hjet_init x hx
  obtain ⟨ε_p, hεp_pos, hthick_p⟩ := hK₀_comp.exists_thickening_subset_open hΩ hK₀_sub
  let K_p : Set (Jet4 n) := Metric.cthickening (ε_p / 2) (J₀ '' closure Q)
  have hKp_comp : IsCompact K_p :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      hK₀_comp.isBounded.cthickening
  have hKp_sub : K_p ⊆ Ω_jet := fun q hq ↦
    hthick_p (Metric.cthickening_subset_thickening' hεp_pos (by linarith) _ hq)
  let Ω'_jet : Set (Jet4' n) := ofJet4' ⁻¹' Ω_jet
  have hΩ' : IsOpen Ω'_jet := hΩ.preimage (contDiff_ofJet4' n).continuous
  let Φ' : Jet4' n → ℝ := fun q' ↦ F q'.1 q'.2.1 q'.2.2.1 (Matrix.of q'.2.2.2)
  have hΦ'_sm : ContDiffOn ℝ ∞ Φ' Ω'_jet :=
    hF_sm.comp (contDiff_ofJet4' n).contDiffOn fun q hq ↦ hq
  let singleFn : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j a b ↦
    if a = i ∧ b = j then 1 else 0
  let a_op : Jet4 n → Mat n := fun q ↦ matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2
  have ha_cont : ContinuousOn a_op K_p := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    fun q hq ↦ by
      have hq' : toJet4' q ∈ Ω'_jet := hKp_sub hq
      have hΦ'_cd : ContDiffAt ℝ 2 Φ' (toJet4' q) :=
        (hΦ'_sm.contDiffAt (hΩ'.mem_nhds hq')).of_le (WithTop.coe_le_coe.mpr le_top)
      have heq : (fun r : Jet4 n ↦ a_op r i j) =ᶠ[𝓝 q]
          fun r ↦ fderiv ℝ Φ' (toJet4' r) (0, 0, 0, singleFn i j) :=
        Filter.eventually_of_mem
          (ContinuousAt.preimage_mem_nhds (contDiff_toJet4' n).continuous.continuousAt
            (hΩ'.mem_nhds hq')) fun r hr ↦ by
          have hdiff : DifferentiableAt ℝ Φ' (toJet4' r) :=
            (hΦ'_sm.contDiffAt (hΩ'.mem_nhds hr)).differentiableAt (by simp)
          have hmul := matrixPartialDeriv_mul_eq_fderiv' hdiff (singleFn i j)
          rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦
              by simp [singleFn, ha]) (by simp),
            Finset.sum_eq_single j (fun b _ hb ↦ by simp [singleFn, hb]) (by simp)] at hmul
          have hsingle : singleFn i j i j = 1 := by simp [singleFn]
          rw [hsingle, mul_one] at hmul
          exact hmul
      exact ((((hΦ'_cd.fderiv_right (m := 1) (by decide)).continuousAt.comp
        (contDiff_toJet4' n).continuous.continuousAt).clm_apply
        continuousAt_const).congr heq.symm).continuousWithinAt
  let tol : ℝ := min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ))
  have htol_pos : 0 < tol := div_pos (lt_min (by positivity) (by linarith)) (by positivity)
  obtain ⟨δ_p, hδp_pos, hδp_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hKp_comp.uniformContinuousOn_of_continuous ha_cont)
      tol htol_pos
  refine ⟨min (ε_p / 2) (δ_p / 2), lt_min (by positivity) (by positivity), fun x hx q hq ↦ ?_⟩
  have hq_Kp : q ∈ K_p := Metric.mem_cthickening_iff.mpr
    ((Metric.infEDist_le_edist_of_mem (⟨x, hx, rfl⟩ : J₀ x ∈ J₀ '' closure Q)).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hq.trans (min_le_left _ _))))
  have hJ0_Kp : J₀ x ∈ K_p := Metric.self_subset_cthickening (J₀ '' closure Q) ⟨x, hx, rfl⟩
  have hq_Ω : q ∈ Ω_jet := hKp_sub hq_Kp
  refine ⟨hq_Ω, isUniformlyParabolicMatrix_of_close' hn (hpar_init x hx)
    (hF_symm q.1 q.2.1 q.2.2.1 q.2.2.2 hq_Ω) fun i j ↦ ?_⟩
  have hd_lt : dist q (J₀ x) < δ_p := lt_of_le_of_lt (hq.trans (min_le_right _ _)) (by linarith)
  have hna := (hδp_uc q hq_Kp (J₀ x) hJ0_Kp hd_lt).le
  rw [dist_eq_norm] at hna
  exact (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (a_op q - a_op (J₀ x)) :
    |a_op q i j - a_op (J₀ x) i j| ≤ ‖a_op q - a_op (J₀ x)‖).trans hna

end ParabolicityRadius

/-! ### Section 3: Short-time `C^{2, 1/2}` continuation from linear solvability -/

section ShortTimeExistence

/-- Short-time `C^{2, 1/2}` existence on `closure Q × [0, τ]` for nonlinear parabolic equations,
given a right-inverse linear solver `hlin` for the initial-time linearization. -/
theorem exists_shortTime_c2alpha_of_linear_solver
    {n : ℕ} {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_symm : ∀ x z p (R : Matrix (Fin n) (Fin n) ℝ),
      (x, z, p, R) ∈ Ω_jet → (matrixPartialDeriv (F x z p) R).IsSymm)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)))
    (hlin : ∃ τ_lin > 0, τ_lin ≤ 1 ∧ ∃ C_lin > 0,
      ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ_lin →
        ∀ f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          (∀ x ∈ frontier Q, f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
            (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
              timeDerivL w (slabMk x t) -
                ∑ i, ∑ j, matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x) i j *
                  spatialSecondFDerivL w (slabMk x t)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                f (slabMk x t)) ∧
            ‖w‖ ≤ C_lin * ‖f‖)
    {ε_jet : ℝ} (hε_jet : 0 < ε_jet) :
    ∃ (τ : ℝ) (hτ : 0 < τ), τ ≤ 1 ∧
      ∃ K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ),
        IsCompact K_tube ∧ K_tube ⊆ Ω_jet ∧
        ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x ∈ closure Q, u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = u₀ x) ∧
          (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (slabMk x t) = g x) ∧
          (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
              hessianMatrix (fun y ↦ u (slabMk y t)) x) ∈ K_tube) ∧
          (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            timeDerivL u (slabMk x t) =
              F x (u (slabMk x t)) (gradient (fun y ↦ u (slabMk y t)) x)
                (hessianMatrix (fun y ↦ u (slabMk y t)) x)) ∧
          (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
              (matrixPartialDeriv
                (F x (u (slabMk x t)) (gradient (fun y ↦ u (slabMk y t)) x))
                (hessianMatrix (fun y ↦ u (slabMk y t)) x))) ∧
          (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            dist
              (x, u (slabMk x t), gradient (fun y ↦ u (slabMk y t)) x,
                hessianMatrix (fun y ↦ u (slabMk y t)) x)
              (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ ε_jet) := by
  classical
  obtain ⟨r_par, hrpar_pos, hrpar⟩ := exists_parabolic_close_radius hn hQ hΩ hF_sm hF_symm
    hcl_init hu₀_sm hjet_init hlam hLam hpar_init
  let ε_use : ℝ := min ε_jet r_par
  have hε_use_pos : 0 < ε_use := lt_min hε_jet hrpar_pos
  obtain ⟨τ₁, r_jet, M_res, C_N, K_tube, W_Q, P₁_glob1, N_glob,
    hτ₁_pos, hτ₁_le1, hr_jet_pos, hMres_nn, hCN_nn, hK_tube_comp, hK_tube_sub,
    hW_open, hcl_W, hP1_W, hP1_bdy, hN_eq, hN_zero, hN_lip, hU_tube⟩ :=
    exists_nemytskii_contraction_data hQ hΩ hF_sm hU_init hcl_init hu₀_sm hcompat hjet_init
      hε_use_pos
  obtain ⟨τ_lin, hτ_lin_pos, hτ_lin_le1, C_lin, hClin_pos, hsolve⟩ := hlin
  let R : ℝ := min (min 1 r_jet) (1 / (4 * C_lin * (C_N + 1)))
  have hR_pos : 0 < R := lt_min (lt_min one_pos hr_jet_pos) (by positivity)
  have hR_le1 : R ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hR_rjet : R ≤ r_jet := (min_le_left _ _).trans (min_le_right _ _)
  let c1 : ℝ := 1 / (4 * C_lin * (C_N + 1))
  let c2 : ℝ := R / (2 * C_lin * (M_res + 1))
  have hc1_pos : 0 < c1 := by positivity
  have hc2_pos : 0 < c2 := by positivity
  have hc1_bd : C_lin * C_N * c1 ≤ 1 / 4 := by
    dsimp only [c1]
    rw [show C_lin * C_N * (1 / (4 * C_lin * (C_N + 1))) = (C_N / (C_N + 1)) * (1 / 4) by
      field_simp [hClin_pos.ne']]
    exact mul_le_of_le_one_left (by norm_num) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hR_contr : C_lin * C_N * R ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hc1_bd
  let τ : ℝ := min (min τ_lin τ₁) (min (c1 ^ (4 : ℕ)) (c2 ^ (4 / 3 : ℝ)))
  have hτ_pos : 0 < τ := lt_min (lt_min hτ_lin_pos hτ₁_pos)
    (lt_min (pow_pos hc1_pos 4) (Real.rpow_pos_of_pos hc2_pos _))
  have hτ_lin : τ ≤ τ_lin := (min_le_left _ _).trans (min_le_left _ _)
  have hτ₁ : τ ≤ τ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_le1 : τ ≤ 1 := hτ₁.trans hτ₁_le1
  have hτ_14 : C_lin * C_N * τ ^ (1 / 4 : ℝ) ≤ 1 / 4 := by
    have hτ_c1 : τ ≤ c1 ^ (4 : ℕ) := (min_le_right _ _).trans (min_le_left _ _)
    have hrpow : τ ^ (1 / 4 : ℝ) ≤ c1 := by
      calc τ ^ (1 / 4 : ℝ) ≤ (c1 ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hτ_pos.le hτ_c1 (by norm_num)
        _ = (c1 ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by norm_cast
        _ = c1 := by rw [← Real.rpow_mul hc1_pos.le]; norm_num
    exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans hc1_bd
  have hcontr : C_lin * C_N * (τ ^ (1 / 4 : ℝ) + R) ≤ 1 / 2 := by linarith [hτ_14, hR_contr]
  have hinit_bd : C_lin * (M_res * τ ^ (3 / 4 : ℝ)) ≤ R / 2 := by
    have hrpow : τ ^ (3 / 4 : ℝ) ≤ c2 :=
      (Real.rpow_le_rpow hτ_pos.le
        ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)).trans
        (by rw [← Real.rpow_mul hc2_pos.le]; norm_num)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hMres_nn)
      hClin_pos.le).trans ?_
    dsimp only [c2]
    rw [show C_lin * (M_res * (R / (2 * C_lin * (M_res + 1)))) =
        (M_res / (M_res + 1)) * (R / 2) by field_simp [hClin_pos.ne']]
    exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  -- Linear operator `L_op w x t := ∂_t w - a₀ : D²w` on `closure Q × [0, τ]`.
  let L_op : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos →
      EuclideanSpace ℝ (Fin n) → Icc (0 : ℝ) τ → ℝ :=
    fun w x t ↦ timeDerivL w (slabMk x t) -
      ∑ i, ∑ j, matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x) i j *
        spatialSecondFDerivL w (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hL_add : ∀ w₁ w₂ x t, L_op (w₁ + w₂) x t = L_op w₁ x t + L_op w₂ x t := fun w₁ w₂ x t ↦ by
    dsimp only [L_op]; simp only [map_add, HolderSpace.add_apply, _root_.add_apply,
      mul_add, Finset.sum_add_distrib]; ring
  let t0 : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ_pos.le⟩
  let pNorm : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos → ℝ :=
    fun w ↦ ‖valueL w‖ + ‖spatialFDerivL w‖ + (‖spatialSecondFDerivL w‖ + ‖timeDerivL w‖)
  have hseq_ex : ∃ w_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos,
      (∀ k x, w_seq k (slabMk x t0) = 0) ∧
      (∀ k, ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w_seq k (slabMk x t) = 0) ∧
      (∀ k, pNorm (w_seq k) ≤ R) ∧
      CauchySeq w_seq ∧
      (∀ k, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        L_op (w_seq (k + 1)) x t = N_glob hτ_pos hτ₁ (w_seq k) (slabMk x t)) := by
    let Inv (k : ℕ) (p :
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos ×
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos) : Prop :=
      (∀ x, p.1 (slabMk x t0) = 0) ∧ (∀ x, p.2 (slabMk x t0) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, p.1 (slabMk x t) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, p.2 (slabMk x t) = 0) ∧
      pNorm p.1 ≤ R ∧ pNorm p.2 ≤ R * (1 - (1 / 2 : ℝ) ^ (k + 1)) ∧
      pNorm (p.2 - p.1) ≤ (R / 2) * (1 / 2 : ℝ) ^ k ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, L_op p.2 x t = N_glob hτ_pos hτ₁ p.1 (slabMk x t))
    have hstep0 : ∃ p, Inv 0 p := by
      obtain ⟨w₁, hw₁_0, hw₁_bdy, hw₁_pde, hw₁_bd⟩ := hsolve hτ_pos hτ_lin (N_glob hτ_pos hτ₁ 0)
        ((hN_eq hτ_pos hτ₁ 0).2.1 (fun _ ↦ by simp))
      have hw₁_R2 : pNorm w₁ ≤ R / 2 := by
        dsimp only [pNorm]
        rw [← ParabolicC2HolderSpace.norm_eq]
        exact hw₁_bd.trans ((mul_le_mul_of_nonneg_left (hN_zero hτ_pos hτ₁) hClin_pos.le).trans
          hinit_bd)
      refine ⟨(0, w₁), fun _ ↦ by simp, hw₁_0, fun _ _ _ ↦ by simp, hw₁_bdy,
        by dsimp only [pNorm]; rw [← ParabolicC2HolderSpace.norm_eq, norm_zero]; exact hR_pos.le,
        by linarith, by simpa only [sub_zero, pow_zero, mul_one] using hw₁_R2,
        fun x hx t ↦ hw₁_pde x hx t⟩
    have hstep : ∀ k, ∀ x : {p // Inv k p}, ∃ p', Inv (k + 1) p' ∧ p'.1 = x.val.2 := by
      intro k x
      obtain ⟨hwp0, hwc0, _, hwcb, hwpR_p, hwcR, hdiff_p, hpde⟩ := x.property
      have hwpR : ‖x.val.1‖ ≤ R := by rw [ParabolicC2HolderSpace.norm_eq]; exact hwpR_p
      have hdiff : ‖x.val.2 - x.val.1‖ ≤ (R / 2) * (1 / 2 : ℝ) ^ k := by
        rw [ParabolicC2HolderSpace.norm_eq]; exact hdiff_p
      have hwcR_p : pNorm x.val.2 ≤ R := hwcR.trans (mul_le_of_le_one_right hR_pos.le
        (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]))
      have hwcR_le : ‖x.val.2‖ ≤ R := by rw [ParabolicC2HolderSpace.norm_eq]; exact hwcR_p
      have hf0 : ∀ z ∈ frontier Q,
          (N_glob hτ_pos hτ₁ x.val.2 - N_glob hτ_pos hτ₁ x.val.1) (slabMk z t0) = 0 :=
        fun z hz ↦ by
          rw [HolderSpace.sub_apply, (hN_eq hτ_pos hτ₁ x.val.2).2.1 hwc0 z hz,
            (hN_eq hτ_pos hτ₁ x.val.1).2.1 hwp0 z hz, sub_self]
      let f_diff := N_glob hτ_pos hτ₁ x.val.2 - N_glob hτ_pos hτ₁ x.val.1
      obtain ⟨Δw, hΔ0, hΔbdy, hΔpde, hΔnorm⟩ := hsolve hτ_pos hτ_lin f_diff hf0
      have hΔ_bd : ‖Δw‖ ≤ (R / 2) * (1 / 2 : ℝ) ^ (k + 1) := by
        have hlip : ‖f_diff‖ ≤ C_N * (τ ^ (1 / 4 : ℝ) + R) * ‖x.val.2 - x.val.1‖ :=
          hN_lip hτ_pos hτ₁ hR_pos.le hR_le1 hR_rjet x.val.2 x.val.1 hwc0 hwp0 hwcR_le hwpR
        calc ‖Δw‖ ≤ C_lin * ‖f_diff‖ := hΔnorm
          _ ≤ C_lin * (C_N * (τ ^ (1 / 4 : ℝ) + R) * ‖x.val.2 - x.val.1‖) :=
              mul_le_mul_of_nonneg_left hlip hClin_pos.le
          _ = (C_lin * C_N * (τ ^ (1 / 4 : ℝ) + R)) * ‖x.val.2 - x.val.1‖ := by ring
          _ ≤ (1 / 2) * ((R / 2) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul hcontr hdiff (norm_nonneg _) (by norm_num)
          _ = (R / 2) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have hΔ_p : pNorm Δw ≤ (R / 2) * (1 / 2 : ℝ) ^ (k + 1) := by
        dsimp only [pNorm]; rw [← ParabolicC2HolderSpace.norm_eq]; exact hΔ_bd
      have hsum_p : pNorm (x.val.2 + Δw) ≤ R * (1 - (1 / 2 : ℝ) ^ (k + 1 + 1)) := by
        have htri : pNorm (x.val.2 + Δw) ≤ pNorm x.val.2 + pNorm Δw := by
          dsimp only [pNorm]
          linarith [map_add valueL x.val.2 Δw ▸ norm_add_le (valueL x.val.2) (valueL Δw),
            map_add spatialFDerivL x.val.2 Δw ▸
              norm_add_le (spatialFDerivL x.val.2) (spatialFDerivL Δw),
            map_add spatialSecondFDerivL x.val.2 Δw ▸
              norm_add_le (spatialSecondFDerivL x.val.2) (spatialSecondFDerivL Δw),
            map_add timeDerivL x.val.2 Δw ▸ norm_add_le (timeDerivL x.val.2) (timeDerivL Δw)]
        exact htri.trans
          ((add_le_add hwcR hΔ_p).trans (le_of_eq (by rw [pow_succ, pow_succ]; ring)))
      refine ⟨(x.val.2, x.val.2 + Δw), ⟨hwc0,
        fun z ↦ by rw [ParabolicC2HolderSpace.add_apply, hwc0 z, hΔ0 z, add_zero],
        hwcb, fun z hz t ↦ by rw [ParabolicC2HolderSpace.add_apply, hwcb z hz t, hΔbdy z hz t,
          add_zero],
        by dsimp only; exact hwcR_p, by dsimp only; exact hsum_p,
        by dsimp only; rw [add_sub_cancel_left]; exact hΔ_p,
        fun z hz t ↦ by
          rw [hL_add, hpde z hz t]; dsimp only [L_op]
          rw [hΔpde z hz t, HolderSpace.sub_apply]; ring⟩, rfl⟩
    let step (k : ℕ) (x : {p // Inv k p}) : {p // Inv (k + 1) p} :=
      ⟨(hstep k x).choose, (hstep k x).choose_spec.1⟩
    have hstep_fst : ∀ k (x : {p // Inv k p}), (step k x).val.1 = x.val.2 := fun k x ↦
      (hstep k x).choose_spec.2
    let seq : (k : ℕ) → {p // Inv k p} := Nat.rec ⟨hstep0.choose, hstep0.choose_spec⟩ step
    refine ⟨fun k ↦ (seq k).val.2, fun k x ↦ (seq k).property.2.1 x, fun k x hx t ↦
        (seq k).property.2.2.2.1 x hx t,
      fun k ↦ (seq k).property.2.2.2.2.2.1.trans (mul_le_of_le_one_right hR_pos.le
        (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)])), ?_,
      fun k x hx t ↦ by
        have h7 := (seq (k + 1)).property.2.2.2.2.2.2.2 x hx t
        rwa [hstep_fst k (seq k)] at h7⟩
    refine cauchySeq_of_le_geometric (1 / 2) (R / 2) (by norm_num) fun k ↦ ?_
    rw [dist_comm, dist_eq_norm, ParabolicC2HolderSpace.norm_eq]
    have h7 := (seq (k + 1)).property.2.2.2.2.2.2.1; rw [hstep_fst k (seq k)] at h7
    exact h7.trans (by
      have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      nlinarith [hR_pos])
  obtain ⟨w_seq, hw_0, hw_bdy, hw_pnorm, hw_cauchy, hw_pde⟩ := hseq_ex
  obtain ⟨w_star, hw_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hw_star_R : ‖w_star‖ ≤ R := by
    have hmem : ∀ k, w_seq k ∈ Metric.closedBall (0 : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos) R := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ParabolicC2HolderSpace.norm_eq]
      exact hw_pnorm k
    have hlim :=
      Metric.isClosed_closedBall.mem_of_tendsto hw_tend (Filter.Eventually.of_forall hmem)
    rwa [Metric.mem_closedBall, dist_zero_right] at hlim
  have hw_eval_cont : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      Continuous (fun w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos ↦ w p) := fun p ↦
    (continuous_apply p).comp (BoundedContinuousFunction.continuous_coe.comp valueL.continuous)
  have hw_star_0 : ∀ x, w_star (slabMk x t0) = 0 := fun x ↦
    (tendsto_const_nhds_iff.mp <|
      ((hw_eval_cont (slabMk x t0)).continuousAt.tendsto.comp hw_tend).congr
        fun k ↦ hw_0 k x).symm
  have hw_star_bdy : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w_star (slabMk x t) = 0 :=
    fun x hx t ↦ (tendsto_const_nhds_iff.mp <|
      ((hw_eval_cont (slabMk x t)).continuousAt.tendsto.comp hw_tend).congr
        fun k ↦ hw_bdy k x hx t).symm
  have hw_star_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      L_op w_star x t = N_glob hτ_pos hτ₁ w_star (slabMk x t) := fun x hx t ↦ by
    have hL_cont : Continuous (fun w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ_pos ↦ L_op w x t) :=
      continuous_L_op hτ_pos _ (slabMk x t)
    have hL_tend : Tendsto (fun k ↦ L_op (w_seq (k + 1)) x t) atTop (𝓝 (L_op w_star x t)) :=
      hL_cont.continuousAt.tendsto.comp (hw_tend.comp (tendsto_add_atTop_nat 1))
    have hN_tend : Tendsto (fun k ↦ N_glob hτ_pos hτ₁ (w_seq k) (slabMk x t)) atTop
        (𝓝 (N_glob hτ_pos hτ₁ w_star (slabMk x t))) := by
      rw [Metric.tendsto_atTop] at hw_tend ⊢
      intro ε hε
      let K_lip : ℝ := C_N * (τ ^ (1 / 4 : ℝ) + R) + 1
      have hK_pos : 0 < K_lip := by positivity
      obtain ⟨N₀, hN₀⟩ := hw_tend (ε / K_lip) (div_pos hε hK_pos)
      refine ⟨N₀, fun k hk ↦ ?_⟩
      have hkR : ‖w_seq k‖ ≤ R := by rw [ParabolicC2HolderSpace.norm_eq]; exact hw_pnorm k
      have hlip := hN_lip hτ_pos hτ₁ hR_pos.le hR_le1 hR_rjet (w_seq k) w_star
        (hw_0 k) hw_star_0 hkR hw_star_R
      have hpt : dist (N_glob hτ_pos hτ₁ (w_seq k) (slabMk x t))
          (N_glob hτ_pos hτ₁ w_star (slabMk x t)) ≤
          ‖N_glob hτ_pos hτ₁ (w_seq k) - N_glob hτ_pos hτ₁ w_star‖ := by
        rw [dist_eq_norm, ← HolderSpace.sub_apply]
        exact (N_glob hτ_pos hτ₁ (w_seq k) - N_glob hτ_pos hτ₁ w_star).norm_apply_le _
      have hkw : ‖w_seq k - w_star‖ < ε / K_lip := by
        have h := hN₀ k hk
        rw [dist_eq_norm, ParabolicC2HolderSpace.norm_eq] at h
        rw [ParabolicC2HolderSpace.norm_eq]; exact h
      calc dist (N_glob hτ_pos hτ₁ (w_seq k) (slabMk x t))
            (N_glob hτ_pos hτ₁ w_star (slabMk x t))
          ≤ C_N * (τ ^ (1 / 4 : ℝ) + R) * ‖w_seq k - w_star‖ := le_trans hpt hlip
        _ ≤ K_lip * ‖w_seq k - w_star‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < K_lip * (ε / K_lip) := mul_lt_mul_of_pos_left hkw hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact tendsto_nhds_unique (hL_tend.congr fun k ↦ hw_pde k x hx t) hN_tend
  -- Set `u = restrictL ... P₁_glob1 + w_star` and verify all conclusions.
  let u := restrictL le_rfl hτ_le1 hτ_pos P₁_glob1 + w_star
  refine ⟨τ, hτ_pos, hτ_le1, K_tube, hK_tube_comp, hK_tube_sub, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [u]; rw [ParabolicC2HolderSpace.add_apply, restrictL_apply, inclusion_slabMk,
      hw_star_0 x, add_zero, hP1_W x (hcl_W hx) _]; exact nlCompatPoly_at_zero F u₀ 1 x
  · intro x hx t
    dsimp only [u]; rw [ParabolicC2HolderSpace.add_apply, restrictL_apply, inclusion_slabMk,
      hw_star_bdy x hx t, add_zero]; exact hP1_bdy x hx _
  · intro x hx t
    exact (hU_tube hτ_pos hτ₁ hτ_le1 hR_pos.le hR_rjet w_star hw_star_R x hx t).1
  · intro x hx t
    have hx_W : x ∈ W_Q := hcl_W hx
    have hev_u : (fun y ↦ u (slabMk y t)) =ᶠ[𝓝 x]
        fun y ↦ nlCompatPoly F u₀ 1 y t.val + w_star (slabMk y t) := by
      filter_upwards [hW_open.mem_nhds hx_W] with y hy
      dsimp only [u]
      rw [ParabolicC2HolderSpace.add_apply, restrictL_apply, inclusion_slabMk, hP1_W y hy _]
    have hu_val : u (slabMk x t) = nlCompatPoly F u₀ 1 x t.val + w_star (slabMk x t) :=
      hev_u.eq_of_nhds
    have hgrad_u : gradient (fun y ↦ u (slabMk y t)) x =
        gradient (fun y ↦ nlCompatPoly F u₀ 1 y t.val + w_star (slabMk y t)) x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      simp only [toDual_gradient]; exact hev_u.fderiv_eq
    have hhess_u : hessianMatrix (fun y ↦ u (slabMk y t)) x =
        hessianMatrix (fun y ↦ nlCompatPoly F u₀ 1 y t.val + w_star (slabMk y t)) x := by
      ext i j; simp only [hessianMatrix_apply]; rw [hev_u.fderiv.fderiv_eq]
    have hdt_P1 : timeDerivL (restrictL le_rfl hτ_le1 hτ_pos P₁_glob1) (slabMk x t) =
        deriv (nlCompatPoly F u₀ 1 x) t.val := by
      let t1 : Icc (0 : ℝ) 1 := ⟨t.val, ⟨t.property.1, t.property.2.trans hτ_le1⟩⟩
      have hderiv_at : HasDerivWithinAt (timeExtension zero_le_one P₁_glob1 x)
          (deriv (nlCompatPoly F u₀ 1 x) t.val) (Icc 0 1) t.val := by
        have hd : HasDerivAt (nlCompatPoly F u₀ 1 x) (deriv
            (nlCompatPoly F u₀ 1 x) t.val) t.val := by
          rw [deriv_nlCompatPoly_one_eq, show nlCompatPoly F u₀ 1 x =
              fun s : ℝ ↦ u₀ x + s * F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x) from
            funext fun s ↦ by rw [nlCompatPoly_one, nlOp_apply]]
          simpa using ((hasDerivAt_id t.val).mul_const
            (F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x))).const_add (u₀ x)
        refine hd.hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) t1.property
        rw [timeExtension_of_mem zero_le_one P₁_glob1 x ⟨s, hs⟩]; exact hP1_W x hx_W ⟨s, hs⟩
      rw [timeDerivL_restrictL, inclusion_slabMk, ← P₁_glob1.derivWithin_eq x t1]
      exact hderiv_at.derivWithin (uniqueDiffOn_Icc zero_lt_one t.val t1.property)
    dsimp only [u]; rw [map_add, HolderSpace.add_apply, hdt_P1]
    have hpde := hw_star_pde x hx t; dsimp only [L_op] at hpde
    rw [(hN_eq hτ_pos hτ₁ w_star).2.2 (hw_star_R.trans hR_rjet) x hx t] at hpde
    rw [hu_val, hgrad_u, hhess_u]; linarith
  · intro x hx t
    have hd := (hU_tube hτ_pos hτ₁ hτ_le1 hR_pos.le hR_rjet w_star hw_star_R x hx t).2
    exact (hrpar x hx _ (hd.trans (min_le_right _ _))).2
  · intro x hx t
    have hd := (hU_tube hτ_pos hτ₁ hτ_le1 hR_pos.le hR_rjet w_star hw_star_R x hx t).2
    exact hd.trans (min_le_left _ _)

end ShortTimeExistence

/-! ### Section 4: Under standard Lean axioms, two-dimensional positive witness -/

section Witness

/-- Under standard Lean axioms, two-dimensional positive witness on `B(0, 1) ⊂ ℝ²`: for the
nonlinear
reaction-diffusion operator `F(x, z, p, R) = Matrix.trace R + z² + (4 - (1 - ‖x‖²)²)` with
compatible initial datum `u₀(x) = 1 - ‖x‖²` and `g = 0`, all structural, smoothness, symmetry,
compatibility, and uniform parabolicity hypotheses of `exists_shortTime_c2alpha_of_linear_solver`
hold, yielding a short-time `ParabolicC2HolderSpace (1 / 2)` solution `u` with `u(0, 0) = 1 ≠ 0`
from any linear solver `hlin`. -/
theorem shortTime_c2alpha_fin2_witness
    (hlin :
      let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
      let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
          Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
        fun x z _ R ↦ Matrix.trace R + z ^ 2 + (4 - (1 - ‖x‖ ^ 2) ^ 2)
      let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
      ∃ τ_lin > 0, τ_lin ≤ 1 ∧ ∃ C_lin > 0,
        ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ_lin →
          ∀ f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin 2)) 0 τ) ℝ,
            (∀ x ∈ frontier Q, f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
            ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ hτ,
              (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
              (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
              (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
                timeDerivL w (slabMk x t) -
                  ∑ i, ∑ j, matrixPartialDeriv (F x (u₀ x) (gradient u₀ x))
                    (hessianMatrix u₀ x) i j *
                    spatialSecondFDerivL w (slabMk x t)
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                  f (slabMk x t)) ∧
              ‖w‖ ≤ C_lin * ‖f‖) :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun x z _ R ↦ Matrix.trace R + z ^ 2 + (4 - (1 - ‖x‖ ^ 2) ^ 2)
    ∃ (τ : ℝ) (hτ : 0 < τ),
      ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ hτ,
        u (slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩) = 1 ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (slabMk x t) = 0) ∧
        (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
          timeDerivL u (slabMk x t) =
            F x (u (slabMk x t)) (gradient (fun y ↦ u (slabMk y t)) x)
              (hessianMatrix (fun y ↦ u (slabMk y t)) x)) := by
  intro Q F
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hQ : IsSmoothBoundedDomain Q :=
    isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ×
      EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      Set.univ := by
    let diagEntry : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := fun i ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hnorm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ×
        EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦ ‖q.1‖ ^ 2) := by
      rw [show (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ×
          Matrix (Fin 2) (Fin 2) ℝ ↦ ‖q.1‖ ^ 2) = fun q ↦ inner ℝ q.1 q.1 from
        funext fun q ↦ (real_inner_self_eq_norm_sq q.1).symm]
      exact contDiff_fst.inner ℝ contDiff_fst
    exact (((ContDiff.sum fun i _ ↦ (diagEntry i).contDiff.comp (contDiff_snd.comp
      (contDiff_snd.comp contDiff_snd))).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
      (contDiff_const.sub ((contDiff_const.sub hnorm).pow 2))).contDiffOn
  have hmpd_one : ∀ x z p R, matrixPartialDeriv (F x z p) R = 1 := fun x z p R ↦ by
    rw [show F x z p = fun R' ↦ (∑ i : Fin 2, R' i i) + (z ^ 2 + (4 - (1 - ‖x‖ ^ 2) ^ 2)) from
      funext fun R' ↦ by dsimp only [F, Matrix.trace, Matrix.diag_apply]; ring,
      matrixPartialDeriv_trace_add_const]
  have hu₀_fn : u₀ = fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - inner ℝ y y :=
    funext fun y ↦ by simp [u₀]
  have hu₀_sm : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ ∞ u₀ x :=
    fun x _ ↦ by
      rw [hu₀_fn]; exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).contDiffAt
  have hstat : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x) = 0 := fun x _ ↦ by
    have hfd1 : fderiv ℝ u₀ = fun y ↦ (-2 : ℝ) • InnerProductSpace.toDual ℝ _ y := funext fun y ↦ by
      have h1 := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_sub (1 : ℝ)
      rw [show (fun x ↦ 1 - inner ℝ (id x) (id x)) = u₀ from hu₀_fn.symm] at h1
      exact (h1.congr_fderiv (by ext v; simp [real_inner_comm]; ring)).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ u₀) x = (-2 : ℝ) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap := by
      rw [hfd1]; exact ((-2 : ℝ) • (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap).hasFDerivAt.fderiv
    have hhess : ∀ i : Fin 2, hessianMatrix u₀ x i i = -2 := fun i ↦ by
      rw [hessianMatrix_apply, hfd2]; simp
    dsimp only [F, Matrix.trace, Matrix.diag_apply]
    rw [Fin.sum_univ_two, hhess 0, hhess 1]; dsimp only [u₀]; ring
  have hcompat : SatisfiesNonlinearParabolicCompatibility Q Set.univ F (fun _ ↦ 0) u₀ :=
    satisfiesNonlinearParabolicCompatibility_stationary (U := Set.univ) (Q := Q)
      (fun x _ ↦ hu₀_sm x (mem_univ _))
      (fun x hx ↦ by
        have hfr : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := hx.2
        rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
          mem_sphere_zero_iff_norm] at hfr; simp [u₀, hfr])
      (fun x _ ↦ Filter.Eventually.of_forall fun y ↦ hstat y (mem_univ _))
  obtain ⟨τ, hτ, _, _, _, _, u, hu0, hub, _, hpde, _, _⟩ :=
    exists_shortTime_c2alpha_of_linear_solver (n := 2) (by decide) hQ isOpen_univ hF_sm
      (fun x z p R _ ↦ by rw [hmpd_one x z p R]; exact Matrix.isSymm_one)
      isOpen_univ (subset_univ _) hu₀_sm hcompat
      (fun _ _ ↦ mem_univ _) zero_lt_one le_rfl
      (fun x _ ↦ by
        rw [hmpd_one x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x)]
        exact isUniformlyParabolicMatrix_one)
      hlin one_pos
  exact ⟨τ, hτ, u, by simpa [u₀] using hu0 0 (subset_closure (by simp [Q])), hub, hpde⟩
end Witness
end TauCeti.PDE
end
