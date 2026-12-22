module

public import PaperLib.Optimization.ADMM.Convergence

/-!
# Alternating Direction Method of Multipliers: Pointwise Convergence

Pointwise residual, objective, and dual multiplier convergence theory for exact ADMM trajectories
(`∀ k, e (k + 1) = 0`) at a saddle point `(xStar, zStar, lamStar)` on real inner product and
finite-dimensional Hilbert spaces, following Boyd et al. Section 3.2:

- **Residual--difference inner-product nonpositivity and Lyapunov descent**:
  `ADMM.admm_exact_step_residual_inner_nonpos`, `ADMM.admmLyapunovEnergy_exact_step_zero_le`,
  `ADMM.admmLyapunovEnergy_exact_step_le`, `ADMM.admmLyapunovEnergy_exact_antitone`, and
  `ADMM.admmLyapunovEnergy_exact_tendsto` (valid on arbitrary inner product spaces without
  finite-dimensionality).
- **Pointwise residual and objective convergence**: `ADMM.exact_admm_residual_tendsto_zero` and
  `ADMM.exact_admm_objective_tendsto` (showing `A (x k) + B (z k) - c → 0`,
  `B (z (k + 1) - z k) → 0`, uniform Lyapunov boundedness, convergence of every saddle-point
  Lyapunov sequence, `∀ k, g (z (k + 1)) ≠ ⊤`, and `f (x k) + (g (z k)).toReal → f xStar +
  (g zStar).toReal` without `[FiniteDimensional ℝ H₃]`).
- **Dual cluster-point optimality and finite-dimensional dual convergence**:
  `ADMM.isAdmmSaddlePoint_of_lam_subseq` (without `[FiniteDimensional ℝ H₃]`),
  `ADMM.exists_isAdmmSaddlePoint_tendsto_lam` (via compactness of closed balls in finite-dimensional
  `H₃` and Opial difference cancellation `V_k(μ₁) - V_k(μ₂)`), and the unified theorem
  `ADMM.exact_admm_pointwise_convergence`.
- **Concrete witnesses**: `ADMM.quadIci_saddle_dual_eq`,
  `ADMM.quadIci_exact_admm_pointwise_witness`, and `ADMM.euclideanTwo_exact_admm_pointwise_witness`
  (non-scalar witness on `EuclideanSpace ℝ (Fin 2)`).

## Main declarations

- `ADMM.admm_exact_step_residual_inner_nonpos`, `ADMM.admmLyapunovEnergy_exact_step_zero_le`,
  `ADMM.admmLyapunovEnergy_exact_step_le`, `ADMM.admmLyapunovEnergy_exact_antitone`,
  `ADMM.admmLyapunovEnergy_exact_tendsto`.
- `ADMM.exact_admm_residual_tendsto_zero`, `ADMM.exact_admm_objective_tendsto`.
- `ADMM.isAdmmSaddlePoint_of_lam_subseq`, `ADMM.exists_isAdmmSaddlePoint_tendsto_lam`,
  `ADMM.exact_admm_pointwise_convergence`.
- `ADMM.quadIci_saddle_dual_eq`, `ADMM.quadIci_exact_admm_pointwise_witness`,
  `ADMM.euclideanTwo_exact_admm_pointwise_witness`.
-/

open scoped InnerProductSpace

namespace ADMM

public section

/-! ### Residual inner-product nonpositivity and Lyapunov descent -/

section ResidualInner

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- **Consecutive `z`-step inner-product nonpositivity for exact ADMM**: along an exact ADMM
trajectory (`∀ k, e (k + 1) = 0`) with `0 < ρ` and proper convex-epigraph `g`, summing the
`z`-subproblem variational inequalities at steps `k + 1` and `k` gives
`⟪A (x (k + 2)) + B (z (k + 2)) - c, B (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0` for every `k : ℕ`. -/
theorem admm_exact_step_residual_inner_nonpos {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0) (k : ℕ) :
    ⟪A (x (k + 2)) + B (z (k + 2)) - c, B (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0 := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hz1_eq : z (k + 1) = zTilde (k + 1) := by
    rw [htraj.z_succ_eq k, he k, add_zero]
  have hz2_eq : z (k + 2) = zTilde (k + 2) := by
    rw [htraj.z_succ_eq (k + 1), he (k + 1), add_zero]
  have hz1_top : g (z (k + 1)) ≠ ⊤ := by
    rw [hz1_eq]
    exact htraj.zTilde_ne_top hz₀ k
  have hz2_top : g (z (k + 2)) ≠ ⊤ := by
    rw [hz2_eq]
    exact htraj.zTilde_ne_top hz₀ (k + 1)
  have h1 := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin (k + 1)) hz1_top
  have h2 := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hz2_top
  have hlam2 :
      lam (k + 1) + ρ • (A (x (k + 1 + 1)) + B (z (k + 2)) - c) = lam (k + 2) :=
    (htraj.lam_succ_eq (k + 1)).symm
  have hlam1 : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = lam (k + 1) :=
    (htraj.lam_succ_eq k).symm
  rw [← hz2_eq, hlam2, show B (z (k + 1) - z (k + 2)) =
    -B (z (k + 2) - z (k + 1)) by rw [map_sub, map_sub, neg_sub], inner_neg_right] at h1
  rw [← hz1_eq, hlam1] at h2
  have hsum : 0 ≤ ⟪lam (k + 1) - lam (k + 2), B (z (k + 2) - z (k + 1))⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hlam_diff : lam (k + 1) - lam (k + 2) = -(ρ • (A (x (k + 2)) + B (z (k + 2)) - c)) := by
    rw [htraj.lam_succ_eq (k + 1)]
    abel
  rw [hlam_diff, inner_neg_left, real_inner_smul_left] at hsum
  have hmul : ρ * ⟪A (x (k + 2)) + B (z (k + 2)) - c, B (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0 := by
    linarith
  exact nonpos_of_mul_nonpos_right hmul hρ

end ResidualInner

section PointwiseInnerProduct

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private lemma lagrangian_gap_nonneg_of_saddle {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    (xBar : H₁) {zBar : H₂} (hzBar_top : g zBar ≠ ⊤) :
    0 ≤ f xBar + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
      (f xStar + (g zStar).toReal) := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hle := (isAdmmSaddlePoint_iff.mp hsad).2 xBar zBar
  rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def,
    ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
    ← EReal.coe_toReal hzBar_top (hg_bot zBar)] at hle
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

private lemma admmLyapunovEnergy_exact_raw_succ_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ)
    (m : ℕ) :
    admmLyapunovEnergy B ρ zStar μ (z (m + 1)) (lam (m + 1)) +
        ρ * ‖A (x (m + 1)) + B (z m) - c‖ ^ 2 ≤
      admmLyapunovEnergy B ρ zStar μ (z m) (lam m) := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hzm_eq : z (m + 1) = zTilde (m + 1) := by
    rw [htraj.z_succ_eq m, he m, add_zero]
  have hz_top : g (z (m + 1)) ≠ ⊤ := by
    rw [hzm_eq]
    exact htraj.zTilde_ne_top hpf.2.2.2.1 m
  have hnonneg := lagrangian_gap_nonneg_of_saddle hg_bot ⟨z₀, hz₀⟩ hsad (x (m + 1)) hz_top
  have hvar := admm_step_variational_le hρ hf hg_conv hg_bot htraj
    hpf.2.2.2.2 hpf.2.2.2.1 μ m
  rw [← hzm_eq, he m, map_zero, inner_zero_right, add_zero] at hvar
  have hV_diff : (1 / (2 * ρ)) * (‖lam m - μ‖ ^ 2 - ‖lam (m + 1) - μ‖ ^ 2) +
      (ρ / 2) * (‖B (z m - zStar)‖ ^ 2 - ‖B (z (m + 1) - zStar)‖ ^ 2) -
      (ρ / 2) * ‖A (x (m + 1)) + B (z m) - c‖ ^ 2 =
      (1 / 2) * (admmLyapunovEnergy B ρ zStar μ (z m) (lam m) -
        admmLyapunovEnergy B ρ zStar μ (z (m + 1)) (lam (m + 1)) -
        ρ * ‖A (x (m + 1)) + B (z m) - c‖ ^ 2) := by
    rw [admmLyapunovEnergy_def, admmLyapunovEnergy_def]
    ring
  rw [hV_diff] at hvar
  linarith

/-- **Initial-step Lyapunov monotonicity for exact ADMM**: at step `0`, for any saddle point
`(xStar, zStar, μ)`, `admmLyapunovEnergy B ρ zStar μ (z 1) (lam 1) ≤
admmLyapunovEnergy B ρ zStar μ (z 0) (lam 0)`. -/
theorem admmLyapunovEnergy_exact_step_zero_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ) :
    admmLyapunovEnergy B ρ zStar μ (z 1) (lam 1) ≤
      admmLyapunovEnergy B ρ zStar μ (z 0) (lam 0) := by
  have hraw := admmLyapunovEnergy_exact_raw_succ_le hρ hf hg_conv hg_bot hg_dom htraj he hsad 0
  have hnonneg : 0 ≤ ρ * ‖A (x 1) + B (z 0) - c‖ ^ 2 := by positivity
  linarith

/-- **One-step Lyapunov descent with squared primal residual and step difference**: for every
`k : ℕ` (`k + 1` step) along an exact ADMM trajectory and any saddle point `(xStar, zStar, μ)`,
`admmLyapunovEnergy B ρ zStar μ (z (k + 2)) (lam (k + 2)) + ρ * ‖A (x (k + 2)) + B (z (k + 2)) -
c‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤ admmLyapunovEnergy B ρ zStar μ (z (k + 1))
(lam (k + 1))`. -/
theorem admmLyapunovEnergy_exact_step_le {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ) (k : ℕ) :
    admmLyapunovEnergy B ρ zStar μ (z (k + 2)) (lam (k + 2)) +
        ρ * ‖A (x (k + 2)) + B (z (k + 2)) - c‖ ^ 2 +
        ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤
      admmLyapunovEnergy B ρ zStar μ (z (k + 1)) (lam (k + 1)) := by
  have hraw :=
    admmLyapunovEnergy_exact_raw_succ_le hρ hf hg_conv hg_bot hg_dom htraj he hsad (k + 1)
  have hinner := admm_exact_step_residual_inner_nonpos hρ hg_conv hg_bot hg_dom htraj he k
  have hsplit : A (x (k + 2)) + B (z (k + 1)) - c =
      (A (x (k + 2)) + B (z (k + 2)) - c) - B (z (k + 2) - z (k + 1)) := by
    rw [map_sub]; abel
  rw [hsplit, norm_sub_sq_real] at hraw
  nlinarith

/-- Along an exact ADMM trajectory, the Lyapunov energy sequence relative to any saddle point
`(xStar, zStar, μ)` is antitone (`V (k + 1) ≤ V k` for all `k`). -/
theorem admmLyapunovEnergy_exact_antitone {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ) :
    Antitone (fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hraw := admmLyapunovEnergy_exact_raw_succ_le hρ hf hg_conv hg_bot hg_dom htraj he hsad k
  have hnonneg : 0 ≤ ρ * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by positivity
  linarith

/-- For any saddle point `(xStar, zStar, μ)` along an exact ADMM trajectory, the Lyapunov energy
sequence `k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k)` converges to a real limit. -/
theorem admmLyapunovEnergy_exact_tendsto {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ) :
    ∃ L : ℝ,
      Filter.Tendsto (fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k))
        Filter.atTop (nhds L) := by
  have hanti := admmLyapunovEnergy_exact_antitone hρ hf hg_conv hg_bot hg_dom htraj he hsad
  have hbdd : BddBelow (Set.range fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k)) :=
    ⟨0, Set.forall_mem_range.mpr fun k ↦ admmLyapunovEnergy_nonneg hρ.le B zStar μ (z k) (lam k)⟩
  exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩

/-! ### Pointwise residual and objective convergence -/

/-- **Pointwise residual convergence and Lyapunov stability of exact ADMM** (without
finite-dimensionality on `H₃`):
1. primal residual convergence `A (x k) + B (z k) - c → 0`,
2. successive `B`-step convergence `B (z (k + 1) - z k) → 0`,
3. uniform Lyapunov boundedness `V_k(lamStar) ≤ V_0(lamStar)`, and
4. convergence of `k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k)` for every saddle point
   `(xStar, zStar, μ)`. -/
theorem exact_admm_residual_tendsto_zero {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar) :
    Filter.Tendsto (fun k ↦ A (x k) + B (z k) - c) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ B (z (k + 1) - z k)) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k) ≤
          admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)) ∧
      (∀ μ : H₃,
        IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ →
          ∃ L : ℝ,
            Filter.Tendsto (fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k))
              Filter.atTop (nhds L)) := by
  set V : ℕ → ℝ := fun k ↦ admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)
  set r : ℕ → H₃ := fun k ↦ A (x k) + B (z k) - c
  set d : ℕ → H₃ := fun k ↦ B (z (k + 1) - z k)
  set s : ℕ → ℝ := fun k ↦ ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖d (k + 1)‖ ^ 2
  have hanti := admmLyapunovEnergy_exact_antitone hρ hf hg_conv hg_bot hg_dom htraj he hsad
  have hunif : ∀ k : ℕ, V k ≤ V 0 := fun k ↦ hanti (Nat.zero_le k)
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s k := fun k ↦ by dsimp only [s]; positivity
  have hs_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, s k ≤ V 0 := fun N ↦ by
    have hstep : ∀ k ∈ Finset.range N, s k ≤ V (k + 1) - V (k + 2) := fun k _ ↦ by
      have hle := admmLyapunovEnergy_exact_step_le hρ hf hg_conv hg_bot hg_dom htraj he hsad k
      dsimp only [s, V, r, d]
      linarith
    have hsum := (Finset.sum_le_sum hstep).trans_eq (Finset.sum_range_sub' (fun k ↦ V (k + 1)) N)
    have hVN_nonneg : 0 ≤ V (N + 1) :=
      admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z (N + 1)) (lam (N + 1))
    have hV1 : V 1 ≤ V 0 := hunif 1
    linarith
  have hs_summable : Summable s := summable_of_sum_range_le hs_nonneg hs_sum_le
  have hs_zero : Filter.Tendsto s Filter.atTop (nhds 0) := hs_summable.tendsto_atTop_zero
  have hnorm_sq_zero : ∀ u : ℕ → H₃,
      (∀ k : ℕ, ρ * ‖u k‖ ^ 2 ≤ s k) → Filter.Tendsto u Filter.atTop (nhds 0) := by
    intro u hu
    have hρu : Filter.Tendsto (fun k ↦ ρ * ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_zero
        (fun k ↦ by positivity) hu
    have hu_sq : Filter.Tendsto (fun k ↦ ‖u k‖ ^ 2) Filter.atTop (nhds 0) := by
      have hmul := hρu.const_mul ρ⁻¹
      simpa [hρ.ne'] using hmul
    have hu_norm : Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hu_sq).congr
        (fun k ↦ Real.sqrt_sq (norm_nonneg (u k)))
      simpa using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm
  have hr2_zero : Filter.Tendsto (fun k ↦ r (k + 2)) Filter.atTop (nhds 0) :=
    hnorm_sq_zero (fun k ↦ r (k + 2)) fun k ↦ by
      have hd_nonneg : 0 ≤ ρ * ‖d (k + 1)‖ ^ 2 := by positivity
      dsimp only [s]
      linarith
  have hd1_zero : Filter.Tendsto (fun k ↦ d (k + 1)) Filter.atTop (nhds 0) :=
    hnorm_sq_zero (fun k ↦ d (k + 1)) fun k ↦ by
      have hr_nonneg : 0 ≤ ρ * ‖r (k + 2)‖ ^ 2 := by positivity
      dsimp only [s]
      linarith
  have hr_zero : Filter.Tendsto r Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 2).mp hr2_zero
  have hd_zero : Filter.Tendsto d Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hd1_zero
  exact ⟨hr_zero, hd_zero, hunif, fun μ hsadμ ↦
    admmLyapunovEnergy_exact_tendsto hρ hf hg_conv hg_bot hg_dom htraj he hsadμ⟩

/-- **Pointwise objective convergence of exact ADMM** (without finite-dimensionality on `H₃`):
for every `k : ℕ`, `g (z (k + 1)) ≠ ⊤`, and `f (x k) + (g (z k)).toReal → f xStar +
(g zStar).toReal` (both in `k + 1` and `k` indexing). -/
theorem exact_admm_objective_tendsto {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar) :
    (∀ k : ℕ, g (z (k + 1)) ≠ ⊤) ∧
      Filter.Tendsto (fun k ↦ f (x (k + 1)) + (g (z (k + 1))).toReal)
        Filter.atTop (nhds (f xStar + (g zStar).toReal)) ∧
      Filter.Tendsto (fun k ↦ f (x k) + (g (z k)).toReal)
        Filter.atTop (nhds (f xStar + (g zStar).toReal)) := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  have hz_eq : ∀ k : ℕ, z (k + 1) = zTilde (k + 1) := fun k ↦ by
    rw [htraj.z_succ_eq k, he k, add_zero]
  have hz_ne_top : ∀ k : ℕ, g (z (k + 1)) ≠ ⊤ := fun k ↦ by
    rw [hz_eq k]
    exact htraj.zTilde_ne_top hpf.2.2.2.1 k
  obtain ⟨hr_zero, hd_zero, hunif, _⟩ :=
    exact_admm_residual_tendsto_zero hρ hf hg_conv hg_bot ⟨z₀, hz₀⟩ htraj he hsad
  set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)
  have hV₀_nonneg : 0 ≤ V₀ := admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z 0) (lam 0)
  set M₀ : ℝ := √(2 * ρ) * √V₀
  set r : ℕ → H₃ := fun k ↦ A (x k) + B (z k) - c
  set d : ℕ → H₃ := fun k ↦ B (z (k + 1) - z k)
  set pStar : ℝ := f xStar + (g zStar).toReal
  have hlyap_bdd : ∀ k : ℕ, ‖lam k - lamStar‖ + ρ * ‖B (z k - zStar)‖ ≤ M₀ := fun k ↦ by
    have hcs := norm_add_mul_norm_le_sqrt_admmLyapunovEnergy hρ B zStar lamStar (z k) (lam k)
    have hsqrt : √(admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)) ≤ √V₀ :=
      Real.sqrt_le_sqrt (hunif k)
    exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hgap_lower : ∀ k : ℕ, -⟪lamStar, r (k + 1)⟫_ℝ ≤
      (f (x (k + 1)) + (g (z (k + 1))).toReal) - pStar := fun k ↦ by
    have hnonneg := lagrangian_gap_nonneg_of_saddle hg_bot ⟨z₀, hz₀⟩ hsad
      (x (k + 1)) (hz_ne_top k)
    dsimp only [r, pStar]
    linarith
  have hgap_upper : ∀ k : ℕ, (f (x (k + 1)) + (g (z (k + 1))).toReal) - pStar ≤
      (‖lamStar‖ + M₀ + ρ * ‖d k‖) * ‖r (k + 1)‖ + M₀ * ‖d k‖ := fun k ↦ by
    have hx := subgrad_of_isAdmmXMin hρ hf (htraj.isAdmmXMin k) xStar
    have hz := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hpf.2.2.2.1
    rw [← hz_eq k] at hz
    have hlam_x : lam k + ρ • (A (x (k + 1)) + B (z k) - c) = lam (k + 1) - ρ • d k := by
      rw [htraj.lam_succ_eq k]
      dsimp only [d]
      rw [map_sub]
      module
    have hlam_z : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = lam (k + 1) := by
      rw [htraj.lam_succ_eq k]
    rw [hlam_x] at hx
    rw [hlam_z] at hz
    have hAx_split : A (xStar - x (k + 1)) = B (z (k + 1) - zStar) - r (k + 1) := by
      dsimp only [r]
      rw [map_sub, map_sub, ← hpf.2.2.2.2]
      abel
    have hcomb : (f (x (k + 1)) + (g (z (k + 1))).toReal) - pStar ≤
        ⟪lam (k + 1), -r (k + 1)⟫_ℝ + ρ * ⟪d k, r (k + 1)⟫_ℝ -
          ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := by
      have hadd_dir : ⟪lam (k + 1), A (xStar - x (k + 1))⟫_ℝ +
          ⟪lam (k + 1), B (zStar - z (k + 1))⟫_ℝ = ⟪lam (k + 1), -r (k + 1)⟫_ℝ := by
        rw [← inner_add_right]
        congr 1
        dsimp only [r]
        rw [map_sub, map_sub, ← hpf.2.2.2.2]
        abel
      have hd_inner : ⟪d k, A (xStar - x (k + 1))⟫_ℝ =
          ⟪d k, B (z (k + 1) - zStar)⟫_ℝ - ⟪d k, r (k + 1)⟫_ℝ := by
        rw [hAx_split, inner_sub_right]
      have h1 : ⟪lam (k + 1) - ρ • d k, A (xStar - x (k + 1))⟫_ℝ +
          ⟪lam (k + 1), B (zStar - z (k + 1))⟫_ℝ =
          ⟪lam (k + 1), -r (k + 1)⟫_ℝ + ρ * ⟪d k, r (k + 1)⟫_ℝ -
            ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, hd_inner]
        linarith
      dsimp only [pStar]
      linarith
    have hlam_norm : ‖lam (k + 1)‖ ≤ ‖lamStar‖ + M₀ := by
      have htri : ‖lam (k + 1)‖ ≤ ‖lamStar‖ + ‖lam (k + 1) - lamStar‖ := by
        calc ‖lam (k + 1)‖ = ‖lamStar + (lam (k + 1) - lamStar)‖ := by congr 1; abel
          _ ≤ ‖lamStar‖ + ‖lam (k + 1) - lamStar‖ := norm_add_le _ _
      have hB_nonneg : 0 ≤ ρ * ‖B (z (k + 1) - zStar)‖ := by positivity
      linarith [hlyap_bdd (k + 1)]
    have hBz_norm : ρ * ‖B (z (k + 1) - zStar)‖ ≤ M₀ := by
      have hlam_nonneg : 0 ≤ ‖lam (k + 1) - lamStar‖ := norm_nonneg _
      linarith [hlyap_bdd (k + 1)]
    have hterm1 : ⟪lam (k + 1), -r (k + 1)⟫_ℝ ≤ (‖lamStar‖ + M₀) * ‖r (k + 1)‖ := by
      calc ⟪lam (k + 1), -r (k + 1)⟫_ℝ ≤ ‖lam (k + 1)‖ * ‖-r (k + 1)‖ := real_inner_le_norm _ _
        _ = ‖lam (k + 1)‖ * ‖r (k + 1)‖ := by rw [norm_neg]
        _ ≤ (‖lamStar‖ + M₀) * ‖r (k + 1)‖ := mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg _)
    have hterm2 : ρ * ⟪d k, r (k + 1)⟫_ℝ ≤ ρ * ‖d k‖ * ‖r (k + 1)‖ := by
      have hcs := real_inner_le_norm (d k) (r (k + 1))
      nlinarith [hρ.le]
    have hterm3 : -ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ ≤ M₀ * ‖d k‖ := by
      have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (d k) (B (z (k + 1) - zStar)))
      have hmul : ρ * (-⟪d k, B (z (k + 1) - zStar)⟫_ℝ) ≤
          ρ * (‖d k‖ * ‖B (z (k + 1) - zStar)‖) :=
        mul_le_mul_of_nonneg_left hcs hρ.le
      have hmul2 : ρ * ‖B (z (k + 1) - zStar)‖ * ‖d k‖ ≤ M₀ * ‖d k‖ :=
        mul_le_mul_of_nonneg_right hBz_norm (norm_nonneg _)
      linarith
    calc (f (x (k + 1)) + (g (z (k + 1))).toReal) - pStar
        ≤ ⟪lam (k + 1), -r (k + 1)⟫_ℝ + ρ * ⟪d k, r (k + 1)⟫_ℝ -
            ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := hcomb
      _ ≤ (‖lamStar‖ + M₀) * ‖r (k + 1)‖ + ρ * ‖d k‖ * ‖r (k + 1)‖ + M₀ * ‖d k‖ := by linarith
      _ = (‖lamStar‖ + M₀ + ρ * ‖d k‖) * ‖r (k + 1)‖ + M₀ * ‖d k‖ := by ring
  have hr_succ : Filter.Tendsto (fun k ↦ r (k + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hr_zero
  have hr_norm : Filter.Tendsto (fun k ↦ ‖r (k + 1)‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hr_succ
  have hd_norm : Filter.Tendsto (fun k ↦ ‖d k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hd_zero
  have hlower_zero : Filter.Tendsto (fun k ↦ -⟪lamStar, r (k + 1)⟫_ℝ) Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto (fun k ↦ ⟪lamStar, r (k + 1)⟫_ℝ) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := lamStar)).inner hr_succ
    simpa using hinner.neg
  have hupper_zero : Filter.Tendsto
      (fun k ↦ (‖lamStar‖ + M₀ + ρ * ‖d k‖) * ‖r (k + 1)‖ + M₀ * ‖d k‖)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ ‖lamStar‖ + M₀ + ρ * ‖d k‖)
        Filter.atTop (nhds (‖lamStar‖ + M₀)) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hd_norm))
    have h2 : Filter.Tendsto (fun k ↦ (‖lamStar‖ + M₀ + ρ * ‖d k‖) * ‖r (k + 1)‖)
        Filter.atTop (nhds 0) := by
      simpa using h1.mul hr_norm
    have h3 : Filter.Tendsto (fun k ↦ M₀ * ‖d k‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := M₀)).mul hd_norm
    simpa using h2.add h3
  have hdiff_zero : Filter.Tendsto
      (fun k ↦ (f (x (k + 1)) + (g (z (k + 1))).toReal) - pStar) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_zero hupper_zero hgap_lower hgap_upper
  have hobj_succ : Filter.Tendsto (fun k ↦ f (x (k + 1)) + (g (z (k + 1))).toReal)
      Filter.atTop (nhds pStar) := by
    simpa [sub_add_cancel] using hdiff_zero.add (tendsto_const_nhds (x := pStar))
  have hobj : Filter.Tendsto (fun k ↦ f (x k) + (g (z k)).toReal) Filter.atTop (nhds pStar) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hobj_succ
  exact ⟨hz_ne_top, hobj_succ, hobj⟩

/-! ### Dual cluster-point optimality -/

/-- **Dual cluster-point saddle optimality** (without finite-dimensionality on `H₃`): if a
subsequence `lam ∘ φ` (`StrictMono φ`) converges to `μ : H₃`, then `(xStar, zStar, μ)` is an
`IsAdmmSaddlePoint` of the ADMM Lagrangian. -/
theorem isAdmmSaddlePoint_of_lam_subseq {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : H₃}
    (hlim : Filter.Tendsto (lam ∘ φ) Filter.atTop (nhds μ)) :
    IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) hg_bot
    ⟨xStar, z₀, EReal.coe_ne_top _, hz₀⟩
  refine ⟨fun lam' ↦ ?_, fun x' z' ↦ ?_⟩
  · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_of_feasible _ _ hpf.2.2.2.2]
  · rcases eq_or_ne (g z') ⊤ with hz'_top | hz'_top
    · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def, hz'_top,
        EReal.coe_add_top, EReal.top_add_coe]
      exact le_top
    · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def,
        ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1, ← EReal.coe_toReal hz'_top (hg_bot z')]
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      obtain ⟨hr_zero, hd_zero, hunif, _⟩ :=
        exact_admm_residual_tendsto_zero hρ hf hg_conv hg_bot ⟨z₀, hz₀⟩ htraj he hsad
      obtain ⟨_, hobj_succ, _⟩ :=
        exact_admm_objective_tendsto hρ hf hg_conv hg_bot ⟨z₀, hz₀⟩ htraj he hsad
      set r : ℕ → H₃ := fun k ↦ A (x k) + B (z k) - c
      set d : ℕ → H₃ := fun k ↦ B (z (k + 1) - z k)
      set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)
      have hV₀_nonneg : 0 ≤ V₀ := admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z 0) (lam 0)
      set M₀ : ℝ := √(2 * ρ) * √V₀
      have hBz_norm : ∀ k : ℕ, ρ * ‖B (z k - zStar)‖ ≤ M₀ := fun k ↦ by
        have hcs := norm_add_mul_norm_le_sqrt_admmLyapunovEnergy hρ B zStar lamStar (z k) (lam k)
        have hsqrt : √(admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)) ≤ √V₀ :=
          Real.sqrt_le_sqrt (hunif k)
        have hlam_nonneg : 0 ≤ ‖lam k - lamStar‖ := norm_nonneg _
        linarith [hcs.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))]
      have hstep : ∀ k : ℕ,
          f (x (k + 1)) + (g (z (k + 1))).toReal - (f x' + (g z').toReal) ≤
            ⟪lam (k + 1), (A x' + B z' - c) - r (k + 1)⟫_ℝ -
              ρ * ⟪d k, A (x' - xStar) - r (k + 1)⟫_ℝ -
              ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := fun k ↦ by
        have hz_eq : z (k + 1) = zTilde (k + 1) := by
          rw [htraj.z_succ_eq k, he k, add_zero]
        have hx := subgrad_of_isAdmmXMin hρ hf (htraj.isAdmmXMin k) x'
        have hz := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hz'_top
        rw [← hz_eq] at hz
        have hlam_x : lam k + ρ • (A (x (k + 1)) + B (z k) - c) = lam (k + 1) - ρ • d k := by
          rw [htraj.lam_succ_eq k]
          dsimp only [d]
          rw [map_sub]
          module
        have hlam_z : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = lam (k + 1) := by
          rw [htraj.lam_succ_eq k]
        rw [hlam_x] at hx
        rw [hlam_z] at hz
        have hsum_dir : A (x' - x (k + 1)) + B (z' - z (k + 1)) =
            (A x' + B z' - c) - r (k + 1) := by
          dsimp only [r]
          rw [map_sub, map_sub]
          abel
        have hAx_split : A (x' - x (k + 1)) =
            (A (x' - xStar) - r (k + 1)) + B (z (k + 1) - zStar) := by
          dsimp only [r]
          rw [map_sub, map_sub, map_sub, ← hpf.2.2.2.2]
          abel
        have hinner : ⟪lam (k + 1) - ρ • d k, A (x' - x (k + 1))⟫_ℝ +
            ⟪lam (k + 1), B (z' - z (k + 1))⟫_ℝ =
            ⟪lam (k + 1), (A x' + B z' - c) - r (k + 1)⟫_ℝ -
              ρ * ⟪d k, A (x' - xStar) - r (k + 1)⟫_ℝ -
              ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := by
          have hadd_dir : ⟪lam (k + 1), A (x' - x (k + 1))⟫_ℝ +
              ⟪lam (k + 1), B (z' - z (k + 1))⟫_ℝ =
              ⟪lam (k + 1), (A x' + B z' - c) - r (k + 1)⟫_ℝ := by
            rw [← inner_add_right, hsum_dir]
          rw [inner_sub_left, real_inner_smul_left]
          have hleft : ⟪lam (k + 1), A (x' - x (k + 1))⟫_ℝ -
              ρ * ⟪d k, A (x' - x (k + 1))⟫_ℝ + ⟪lam (k + 1), B (z' - z (k + 1))⟫_ℝ =
              (⟪lam (k + 1), A (x' - x (k + 1))⟫_ℝ + ⟪lam (k + 1), B (z' - z (k + 1))⟫_ℝ) -
                ρ * ⟪d k, A (x' - x (k + 1))⟫_ℝ := by ring
          rw [hleft, hadd_dir, hAx_split, inner_add_right]
          ring
        linarith
      have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ.tendsto_atTop
      have hr_succ : Filter.Tendsto (fun k ↦ r (k + 1)) Filter.atTop (nhds 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr hr_zero
      have hlam_succ_lim :
          Filter.Tendsto (fun j ↦ lam (φ j + 1)) Filter.atTop (nhds μ) := by
        have hstep_lam : (fun j ↦ lam (φ j + 1)) = fun j ↦ lam (φ j) + ρ • r (φ j + 1) := by
          ext j
          exact htraj.lam_succ_eq (φ j)
        rw [hstep_lam]
        simpa using hlim.add ((tendsto_const_nhds (x := ρ)).smul (hr_succ.comp hφ_top))
      have hres_dir_lim : Filter.Tendsto (fun j ↦ (A x' + B z' - c) - r (φ j + 1))
          Filter.atTop (nhds (A x' + B z' - c)) := by
        simpa using tendsto_const_nhds.sub (hr_succ.comp hφ_top)
      have hterm1_lim : Filter.Tendsto (fun j ↦ ⟪lam (φ j + 1), (A x' + B z' - c) - r (φ j + 1)⟫_ℝ)
          Filter.atTop (nhds ⟪μ, A x' + B z' - c⟫_ℝ) :=
        hlam_succ_lim.inner hres_dir_lim
      have hterm2_lim : Filter.Tendsto
          (fun j ↦ ρ * ⟪d (φ j), A (x' - xStar) - r (φ j + 1)⟫_ℝ) Filter.atTop (nhds 0) := by
        have hA_lim : Filter.Tendsto (fun j ↦ A (x' - xStar) - r (φ j + 1))
            Filter.atTop (nhds (A (x' - xStar))) := by
          simpa using tendsto_const_nhds.sub (hr_succ.comp hφ_top)
        have hinner := Filter.Tendsto.inner (𝕜 := ℝ) (hd_zero.comp hφ_top) hA_lim
        simpa using tendsto_const_nhds.mul hinner
      have hterm3_lim : Filter.Tendsto
          (fun j ↦ ρ * ⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ) Filter.atTop (nhds 0) := by
        have hd_norm : Filter.Tendsto (fun j ↦ M₀ * ‖d (φ j)‖) Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_zero_iff_norm_tendsto_zero.mp (hd_zero.comp hφ_top))
        have hneg_norm : Filter.Tendsto (fun j ↦ -(M₀ * ‖d (φ j)‖)) Filter.atTop (nhds 0) := by
          simpa using hd_norm.neg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_norm hd_norm (fun j ↦ ?_) (fun j ↦ ?_)
        · have hcs := abs_real_inner_le_norm (d (φ j)) (B (z (φ j + 1) - zStar))
          have hmul : ρ * |⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ| ≤
              ρ * (‖d (φ j)‖ * ‖B (z (φ j + 1) - zStar)‖) :=
            mul_le_mul_of_nonneg_left hcs hρ.le
          have hmul2 : ρ * ‖B (z (φ j + 1) - zStar)‖ * ‖d (φ j)‖ ≤ M₀ * ‖d (φ j)‖ :=
            mul_le_mul_of_nonneg_right (hBz_norm (φ j + 1)) (norm_nonneg _)
          have hneg : -|⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ| ≤
              ⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ := neg_abs_le _
          have hmul_neg := mul_le_mul_of_nonneg_left hneg hρ.le
          linarith
        · have hcs := real_inner_le_norm (d (φ j)) (B (z (φ j + 1) - zStar))
          have hmul : ρ * ⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ ≤
              ρ * (‖d (φ j)‖ * ‖B (z (φ j + 1) - zStar)‖) :=
            mul_le_mul_of_nonneg_left hcs hρ.le
          have hmul2 : ρ * ‖B (z (φ j + 1) - zStar)‖ * ‖d (φ j)‖ ≤ M₀ * ‖d (φ j)‖ :=
            mul_le_mul_of_nonneg_right (hBz_norm (φ j + 1)) (norm_nonneg _)
          linarith
      have hlhs_lim : Filter.Tendsto
          (fun j ↦ f (x (φ j + 1)) + (g (z (φ j + 1))).toReal - (f x' + (g z').toReal))
          Filter.atTop (nhds (f xStar + (g zStar).toReal - (f x' + (g z').toReal))) :=
        (hobj_succ.comp hφ_top).sub tendsto_const_nhds
      have hrhs_lim : Filter.Tendsto
          (fun j ↦ ⟪lam (φ j + 1), (A x' + B z' - c) - r (φ j + 1)⟫_ℝ -
            ρ * ⟪d (φ j), A (x' - xStar) - r (φ j + 1)⟫_ℝ -
            ρ * ⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ)
          Filter.atTop (nhds ⟪μ, A x' + B z' - c⟫_ℝ) := by
        simpa using (hterm1_lim.sub hterm2_lim).sub hterm3_lim
      have hle := le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun j ↦ hstep (φ j)
      linarith

end PointwiseInnerProduct

/-! ### Finite-dimensional dual convergence and unified pointwise theorem -/

private lemma norm_sub_sq_sub_norm_sub_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u a b : H) :
    ‖u - a‖ ^ 2 - ‖u - b‖ ^ 2 = 2 * ⟪u, b - a⟫_ℝ + ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  have h1 : ⟪a, u⟫_ℝ = ⟪u, a⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪b, u⟫_ℝ = ⟪u, b⟫_ℝ := real_inner_comm _ _
  rw [h1, h2]
  ring

section PointwiseFiniteDim

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [FiniteDimensional ℝ H₃]

/-- **Finite-dimensional dual multiplier convergence for exact ADMM**: assuming
`[FiniteDimensional ℝ H₃]`, there exists `lamLimit : H₃` such that
`(xStar, zStar, lamLimit)` is a saddle point of `admmLagrangian` and `lam k → lamLimit`.
Proved by compactness of closed balls in `H₃`, cluster-point saddle optimality, and Opial
difference cancellation `V_k(μ₁) - V_k(μ₂)` forcing uniqueness of cluster points. -/
theorem exists_isAdmmSaddlePoint_tendsto_lam {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar) :
    ∃ lamLimit : H₃,
      IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamLimit ∧
        Filter.Tendsto lam Filter.atTop (nhds lamLimit) := by
  obtain ⟨_, _, hunif, hV_lim⟩ :=
    exact_admm_residual_tendsto_zero hρ hf hg_conv hg_bot hg_dom htraj he hsad
  set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)
  have hV₀_nonneg : 0 ≤ V₀ := admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z 0) (lam 0)
  set R : ℝ := √(ρ * V₀)
  have hmem_ball : ∀ k : ℕ, lam k ∈ Metric.closedBall lamStar R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hVk := hunif k
    rw [admmLyapunovEnergy_def] at hVk
    have hB_nonneg : 0 ≤ ρ * ‖B (z k - zStar)‖ ^ 2 := by positivity
    have hlam_sq : ‖lam k - lamStar‖ ^ 2 ≤ ρ * V₀ := by
      have h1 : (1 / ρ) * ‖lam k - lamStar‖ ^ 2 ≤ V₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
      rwa [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul] at h2
    calc ‖lam k - lamStar‖ = √(‖lam k - lamStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(ρ * V₀) := Real.sqrt_le_sqrt hlam_sq
  have hcompact : IsCompact (Metric.closedBall lamStar R) := isCompact_closedBall lamStar R
  obtain ⟨lamLimit, _, φ₀, hφ₀, hlim₀⟩ := hcompact.tendsto_subseq hmem_ball
  have hsad_lim : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamLimit :=
    isAdmmSaddlePoint_of_lam_subseq hρ hf hg_conv hg_bot hg_dom htraj he hsad hφ₀ hlim₀
  have hcluster_uniq : ∀ {φ : ℕ → ℕ} {μ : H₃},
      StrictMono φ → Filter.Tendsto (lam ∘ φ) Filter.atTop (nhds μ) → μ = lamLimit := by
    intro φ μ hφ hlim
    have hsad_μ : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar μ :=
      isAdmmSaddlePoint_of_lam_subseq hρ hf hg_conv hg_bot hg_dom htraj he hsad hφ hlim
    obtain ⟨L₁, hL₁⟩ := hV_lim μ hsad_μ
    obtain ⟨L₂, hL₂⟩ := hV_lim lamLimit hsad_lim
    have hdiff_id : ∀ k : ℕ,
        admmLyapunovEnergy B ρ zStar μ (z k) (lam k) -
          admmLyapunovEnergy B ρ zStar lamLimit (z k) (lam k) =
        (1 / ρ) * (2 * ⟪lam k, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2) := fun k ↦ by
      rw [admmLyapunovEnergy_def, admmLyapunovEnergy_def]
      calc (1 / ρ) * ‖lam k - μ‖ ^ 2 + ρ * ‖B (z k - zStar)‖ ^ 2 -
            ((1 / ρ) * ‖lam k - lamLimit‖ ^ 2 + ρ * ‖B (z k - zStar)‖ ^ 2)
          = (1 / ρ) * (‖lam k - μ‖ ^ 2 - ‖lam k - lamLimit‖ ^ 2) := by ring
        _ = (1 / ρ) * (2 * ⟪lam k, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2) := by
            rw [norm_sub_sq_sub_norm_sub_sq]
    have hdiff_lim : Filter.Tendsto
        (fun k ↦ (1 / ρ) * (2 * ⟪lam k, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
        Filter.atTop (nhds (L₁ - L₂)) := by
      have hsub := hL₁.sub hL₂
      simpa only [hdiff_id] using hsub
    have heval_μ : Filter.Tendsto
        (fun j ↦ (1 / ρ) * (2 * ⟪lam (φ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
        Filter.atTop (nhds (-(1 / ρ) * ‖μ - lamLimit‖ ^ 2)) := by
      have hcont : Filter.Tendsto
          (fun j ↦ (1 / ρ) * (2 * ⟪lam (φ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
          Filter.atTop
          (nhds ((1 / ρ) * (2 * ⟪μ, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))) := by
        have hinn := Filter.Tendsto.inner (𝕜 := ℝ) hlim (tendsto_const_nhds (x := lamLimit - μ))
        exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul hinn).add tendsto_const_nhds).sub
          tendsto_const_nhds)
      refine hcont.trans_eq ?_
      congr 1
      have hid := norm_sub_sq_sub_norm_sub_sq μ μ lamLimit
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at hid
      rw [← hid]
      ring
    have heval_lim : Filter.Tendsto
        (fun j ↦ (1 / ρ) * (2 * ⟪lam (φ₀ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
        Filter.atTop (nhds ((1 / ρ) * ‖μ - lamLimit‖ ^ 2)) := by
      have hcont : Filter.Tendsto
          (fun j ↦ (1 / ρ) * (2 * ⟪lam (φ₀ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
          Filter.atTop
          (nhds ((1 / ρ) * (2 * ⟪lamLimit, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))) := by
        have hinn := Filter.Tendsto.inner (𝕜 := ℝ) hlim₀ (tendsto_const_nhds (x := lamLimit - μ))
        exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul hinn).add tendsto_const_nhds).sub
          tendsto_const_nhds)
      refine hcont.trans_eq ?_
      congr 1
      have hid := norm_sub_sq_sub_norm_sub_sq lamLimit μ lamLimit
      rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, norm_sub_rev] at hid
      rw [← hid]
    have h1 : L₁ - L₂ = -(1 / ρ) * ‖μ - lamLimit‖ ^ 2 :=
      tendsto_nhds_unique (hdiff_lim.comp hφ.tendsto_atTop) heval_μ
    have h2 : L₁ - L₂ = (1 / ρ) * ‖μ - lamLimit‖ ^ 2 :=
      tendsto_nhds_unique (hdiff_lim.comp hφ₀.tendsto_atTop) heval_lim
    have hnorm_sq : ‖μ - lamLimit‖ ^ 2 = 0 := by
      have hsum : (1 / ρ) * (2 * ‖μ - lamLimit‖ ^ 2) = 0 := by
        have h0 : -(1 / ρ) * ‖μ - lamLimit‖ ^ 2 = (1 / ρ) * ‖μ - lamLimit‖ ^ 2 := h1.symm.trans h2
        linarith
      have h1ρ : (1 / ρ) ≠ 0 := one_div_ne_zero hρ.ne'
      have h2_sq : 2 * ‖μ - lamLimit‖ ^ 2 = 0 := (mul_eq_zero.mp hsum).resolve_left h1ρ
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  refine ⟨lamLimit, hsad_lim, ?_⟩
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hU_open, hU_mem, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in Filter.atTop, lam k ∉ U := by
    simpa [Filter.Eventually, Filter.Frequently] using hfreq
  obtain ⟨ψ, hψ_mono, hψ_out⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨μ, _, χ, hχ_mono, hχ_lim⟩ :=
    hcompact.tendsto_subseq (fun n ↦ hmem_ball (ψ n))
  have hμ_eq : μ = lamLimit := hcluster_uniq (hψ_mono.comp hχ_mono) hχ_lim
  rw [hμ_eq] at hχ_lim
  have hev : ∀ᶠ n in Filter.atTop, lam (ψ (χ n)) ∈ U := hχ_lim (hU_open.mem_nhds hU_mem)
  obtain ⟨n, hn⟩ := hev.exists
  exact hψ_out (χ n) hn

/-- **Unified pointwise convergence of exact ADMM** (Boyd et al. Section 3.2): in finite-dimensional
dual space `H₃`, along any exact ADMM trajectory (`∀ k, e (k + 1) = 0`) at a saddle point
`(xStar, zStar, lamStar)`:
1. primal residual convergence `A (x k) + B (z k) - c → 0`,
2. successive `B`-step difference convergence `B (z (k + 1) - z k) → 0`,
3. effective-domain feasibility `∀ k, g (z (k + 1)) ≠ ⊤`,
4. objective value convergence `f (x k) + (g (z k)).toReal → f xStar + (g zStar).toReal`, and
5. dual multiplier convergence `∃ lamLimit, IsAdmmSaddlePoint ... xStar zStar lamLimit ∧ lam →
   lamLimit`. -/
theorem exact_admm_pointwise_convergence {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {zTilde z e : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsInexactAdmmTraj f g A B c ρ x zTilde z e lam)
    (he : ∀ k, e (k + 1) = 0)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamStar) :
    Filter.Tendsto (fun k ↦ A (x k) + B (z k) - c) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ B (z (k + 1) - z k)) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, g (z (k + 1)) ≠ ⊤) ∧
      Filter.Tendsto (fun k ↦ f (x k) + (g (z k)).toReal)
        Filter.atTop (nhds (f xStar + (g zStar).toReal)) ∧
      ∃ lamLimit : H₃,
        IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B c xStar zStar lamLimit ∧
          Filter.Tendsto lam Filter.atTop (nhds lamLimit) := by
  obtain ⟨hr_zero, hd_zero, _, _⟩ :=
    exact_admm_residual_tendsto_zero hρ hf hg_conv hg_bot hg_dom htraj he hsad
  obtain ⟨hz_top, _, hobj⟩ :=
    exact_admm_objective_tendsto hρ hf hg_conv hg_bot hg_dom htraj he hsad
  have hlam :=
    exists_isAdmmSaddlePoint_tendsto_lam hρ hf hg_conv hg_bot hg_dom htraj he hsad
  exact ⟨hr_zero, hd_zero, hz_top, hobj, hlam⟩

end PointwiseFiniteDim

/-! ### Concrete pointwise convergence witnesses -/

section Witnesses

private lemma convex_epigraph_charIndicator {H : Type*} [AddCommGroup H] [Module ℝ H]
    {C : Set H} (hC : Convex ℝ C) :
    Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator C p.1 ≤ (p.2 : EReal)} := by
  have hepi :
      {p : H × ℝ | VariationalAnalysis.charIndicator C p.1 ≤ (p.2 : EReal)} =
        C ×ˢ Set.Ici (0 : ℝ) := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hp : p.1 ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hp, EReal.coe_nonneg]
      exact ⟨fun h0 ↦ ⟨hp, h0⟩, fun h ↦ h.2⟩
    · rw [VariationalAnalysis.charIndicator_of_notMem hp]
      exact ⟨fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _), fun h ↦ absurd h.1 hp⟩
  rw [hepi]
  exact hC.prod (convex_Ici 0)

/-- Uniqueness of the dual saddle multiplier at `(1, 1)` on the scalar `quadIci` problem:
any `μ : ℝ` satisfying `IsAdmmSaddlePoint ... 1 1 μ` must equal `-2`. -/
theorem quadIci_saddle_dual_eq {μ : ℝ}
    (hsad : IsAdmmSaddlePoint (fun t : ℝ ↦ ((t ^ 2 : ℝ) : EReal))
      (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) 1 1 μ) :
    μ = -2 := by
  have htest := (isAdmmSaddlePoint_iff.mp hsad).2 (-(μ / 2)) 1
  rw [admmLagrangian_def, admmLagrangian_def,
    VariationalAnalysis.charIndicator_of_mem (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ))] at htest
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, add_zero,
    RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff] at htest
  have hsq : (μ + 2) ^ 2 ≤ 0 := by linarith
  nlinarith

/-- **Concrete pointwise convergence witness on `ℝ`**: instantiating
`exact_admm_pointwise_convergence` on `quadIci_exact_admm_witness` yields an exact trajectory
satisfying `x k - z k → 0`, `z (k + 1) - z k → 0`, `∀ k, g (z (k + 1)) ≠ ⊤`,
`(x k) ^ 2 + (g (z k)).toReal → 1`, and `lam k → -2`. -/
theorem quadIci_exact_admm_pointwise_witness :
    let A := ContinuousLinearMap.id ℝ ℝ
    let B := -ContinuousLinearMap.id ℝ ℝ
    let g := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
    ∃ (x z lam : ℕ → ℝ),
      z 0 = 0 ∧ lam 0 = 0 ∧
      IsInexactAdmmTraj (fun t : ℝ ↦ t ^ 2) g A B 0 1 x z z (fun _ ↦ 0) lam ∧
      Filter.Tendsto (fun k ↦ x k - z k) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ z (k + 1) - z k) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, g (z (k + 1)) ≠ ⊤) ∧
      Filter.Tendsto (fun k ↦ (x k) ^ 2 + (g (z k)).toReal) Filter.atTop (nhds 1) ∧
      Filter.Tendsto lam Filter.atTop (nhds (-2)) := by
  dsimp only
  have hfun : (fun t : ℝ ↦ t ^ 2) = fun u : ℝ ↦ ‖u‖ ^ 2 := by
    ext t; simp [Real.norm_eq_abs]
  obtain ⟨x, z, lam, hz0, hlam0, htraj⟩ := exists_hilbert_exact_admm_traj ℝ
    ⟨1, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici (convex_Ici 1) 0 0
  rw [← hfun] at htraj
  have hconv_f : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]⟩
  have hconv_g := convex_epigraph_charIndicator (convex_Ici (1 : ℝ))
  have hg_dom : ∃ z₀ : ℝ, VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) z₀ ≠ ⊤ :=
    ⟨1, by rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_Ici.mpr le_rfl)]; simp⟩
  obtain ⟨hr, hd, hz_top, hobj, ⟨lamLimit, hsad_lim, hlam_lim⟩⟩ :=
    exact_admm_pointwise_convergence one_pos hconv_f hconv_g
      (VariationalAnalysis.charIndicator_ne_bot _) hg_dom htraj (fun _ ↦ rfl)
      quadIci_isAdmmSaddlePoint
  have hlam_eq : lamLimit = -2 := quadIci_saddle_dual_eq hsad_lim
  have hg1 : (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) 1).toReal = 0 := by
    rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_Ici.mpr le_rfl), EReal.toReal_zero]
  have hr' : Filter.Tendsto (fun k ↦ x k - z k) Filter.atTop (nhds 0) := by
    simpa [sub_eq_add_neg] using hr
  have hd' : Filter.Tendsto (fun k ↦ z (k + 1) - z k) Filter.atTop (nhds 0) := by
    simpa using hd.neg
  have hobj' : Filter.Tendsto (fun k ↦ (x k) ^ 2 +
      (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)) (z k)).toReal)
      Filter.atTop (nhds 1) := by
    simpa [hg1] using hobj
  rw [hlam_eq] at hlam_lim
  exact ⟨x, z, lam, hz0, hlam0, htraj, hr', hd', hz_top, hobj', hlam_lim⟩

/-- **Multi-dimensional pointwise convergence witness on `EuclideanSpace ℝ (Fin 2)`**: for
`f u = ‖u‖ ^ 2` and `g = charIndicator {v | 1 ≤ ⟪v, e₀⟫_ℝ}` (`e₀ = single 0 1`), starting from
`z₀ = 0` and orthogonal dual multiplier `lam₀ = single 1 1`, exact ADMM produces a trajectory
satisfying `x k - z k → 0`, `z (k + 1) - z k → 0`, `∀ k, g (z (k + 1)) ≠ ⊤`,
`‖x k‖ ^ 2 + (g (z k)).toReal → 1`, and `lam k → (-2 : ℝ) • e₀`. -/
theorem euclideanTwo_exact_admm_pointwise_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {v | 1 ≤ ⟪v, e₀⟫_ℝ}
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let B := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let g := VariationalAnalysis.charIndicator C
    ∃ (x z lam : ℕ → EuclideanSpace ℝ (Fin 2)),
      z 0 = 0 ∧ lam 0 = e₁ ∧
      IsInexactAdmmTraj (fun u ↦ ‖u‖ ^ 2) g A B 0 1 x z z (fun _ ↦ 0) lam ∧
      Filter.Tendsto (fun k ↦ x k - z k) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ z (k + 1) - z k) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, g (z (k + 1)) ≠ ⊤) ∧
      Filter.Tendsto (fun k ↦ ‖x k‖ ^ 2 + (g (z k)).toReal) Filter.atTop (nhds 1) ∧
      Filter.Tendsto lam Filter.atTop (nhds ((-2 : ℝ) • e₀)) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {v | 1 ≤ ⟪v, e₀⟫_ℝ}
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hC_ne : C.Nonempty := ⟨e₀, by dsimp only [C]; rw [Set.mem_ofPred_eq, he₀_sq]⟩
  have hC_closed : IsClosed C := by
    have hpre : C = (innerSL ℝ e₀) ⁻¹' Set.Ici (1 : ℝ) := by
      ext v
      simp [C, real_inner_comm]
    rw [hpre]
    exact isClosed_Ici.preimage (innerSL ℝ e₀).continuous
  have hC_conv : Convex ℝ C := by
    have hpre : C = (innerSL ℝ e₀).toLinearMap ⁻¹' Set.Ici (1 : ℝ) := by
      ext v
      simp [C, real_inner_comm]
    rw [hpre]
    exact (convex_Ici (1 : ℝ)).linear_preimage (innerSL ℝ e₀).toLinearMap
  obtain ⟨x, z, lam, hz0, hlam0, htraj⟩ :=
    exists_hilbert_exact_admm_traj (EuclideanSpace ℝ (Fin 2)) hC_ne hC_closed hC_conv 0 e₁
  have hconv_f : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hle : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb])
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (a • u + b • v), mul_nonneg ha hb]⟩
  have hconv_g := convex_epigraph_charIndicator hC_conv
  have hg_dom : ∃ z₀, VariationalAnalysis.charIndicator C z₀ ≠ ⊤ :=
    ⟨e₀, by
      have he₀_mem : e₀ ∈ C := by dsimp only [C]; rw [Set.mem_ofPred_eq, he₀_sq]
      rw [VariationalAnalysis.charIndicator_of_mem he₀_mem]
      simp⟩
  have hsad : IsAdmmSaddlePoint (fun u : EuclideanSpace ℝ (Fin 2) ↦ ((‖u‖ ^ 2 : ℝ) : EReal))
      (VariationalAnalysis.charIndicator C)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 e₀ e₀ ((-2 : ℝ) • e₀) := by
    refine ⟨fun μ ↦ ?_, fun u w ↦ ?_⟩
    · simp [admmLagrangian_def]
    · by_cases hw : w ∈ C
      · have hw_ge : 1 ≤ ⟪w, e₀⟫_ℝ := hw
        have he₀_mem : e₀ ∈ C := by dsimp only [C]; rw [Set.mem_ofPred_eq, he₀_sq]
        rw [admmLagrangian_def, admmLagrangian_def,
          VariationalAnalysis.charIndicator_of_mem he₀_mem,
          VariationalAnalysis.charIndicator_of_mem hw]
        simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, add_zero,
          ← EReal.coe_add, EReal.coe_le_coe_iff, he₀_norm, one_pow, add_neg_cancel,
          inner_zero_right]
        have hsq : ‖u - e₀‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, e₀⟫_ℝ + 1 := by
          rw [norm_sub_sq_real, he₀_norm, one_pow]
        have hinner_eq : ⟪(-2 : ℝ) • e₀, u + -w⟫_ℝ = -2 * ⟪u, e₀⟫_ℝ + 2 * ⟪w, e₀⟫_ℝ := by
          rw [real_inner_smul_left, inner_add_right, inner_neg_right, real_inner_comm e₀ u,
            real_inner_comm e₀ w]
          ring
        linarith [sq_nonneg ‖u - e₀‖]
      · simp only [admmLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hw,
          EReal.coe_add_top, EReal.top_add_coe, le_top]
  obtain ⟨hr, hd, hz_top, hobj, ⟨lamLimit, hsad_lim, hlam_lim⟩⟩ :=
    exact_admm_pointwise_convergence one_pos hconv_f hconv_g
      (VariationalAnalysis.charIndicator_ne_bot _) hg_dom htraj (fun _ ↦ rfl) hsad
  have hlam_eq : lamLimit = (-2 : ℝ) • e₀ := by
    set w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + lamLimit
    have he₀_mem : e₀ ∈ C := by dsimp only [C]; rw [Set.mem_ofPred_eq, he₀_sq]
    have htest := (isAdmmSaddlePoint_iff.mp hsad_lim).2 (e₀ - (1 / 2 : ℝ) • w) e₀
    rw [admmLagrangian_def, admmLagrangian_def,
      VariationalAnalysis.charIndicator_of_mem he₀_mem] at htest
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, add_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff, he₀_norm, one_pow, add_neg_cancel,
      inner_zero_right] at htest
    have hsub : e₀ - (1 / 2 : ℝ) • w + -e₀ = -(1 / 2 : ℝ) • w := by module
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      real_inner_smul_right, he₀_norm, one_pow] at htest
    have hw_sq : ‖w‖ ^ 2 ≤ 0 := by
      have hdot : ⟪(2 : ℝ) • e₀ + lamLimit, w⟫_ℝ = ‖w‖ ^ 2 := by
        dsimp only [w]; exact real_inner_self_eq_norm_sq _
      rw [inner_add_left, real_inner_smul_left] at hdot
      linarith
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw_sq (sq_nonneg _)))
    have hsol : lamLimit = (-2 : ℝ) • e₀ := by
      calc lamLimit = w - (2 : ℝ) • e₀ := by dsimp only [w]; module
        _ = 0 - (2 : ℝ) • e₀ := by rw [hw0]
        _ = (-2 : ℝ) • e₀ := by module
    exact hsol
  have hg_e0 : (VariationalAnalysis.charIndicator C e₀).toReal = 0 := by
    have he₀_mem : e₀ ∈ C := by dsimp only [C]; rw [Set.mem_ofPred_eq, he₀_sq]
    rw [VariationalAnalysis.charIndicator_of_mem he₀_mem, EReal.toReal_zero]
  have hr' : Filter.Tendsto (fun k ↦ x k - z k) Filter.atTop (nhds 0) := by
    simpa [sub_eq_add_neg] using hr
  have hd' : Filter.Tendsto (fun k ↦ z (k + 1) - z k) Filter.atTop (nhds 0) := by
    simpa using hd.neg
  have hobj' : Filter.Tendsto (fun k ↦ ‖x k‖ ^ 2 +
      (VariationalAnalysis.charIndicator C (z k)).toReal) Filter.atTop (nhds 1) := by
    simpa [he₀_norm, hg_e0] using hobj
  rw [hlam_eq] at hlam_lim
  exact ⟨x, z, lam, hz0, hlam0, htraj, hr', hd', hz_top, hobj', hlam_lim⟩

end Witnesses

end

end ADMM
