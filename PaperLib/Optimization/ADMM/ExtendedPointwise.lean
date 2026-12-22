module

public import PaperLib.Optimization.ADMM.ExtendedErgodic
public import PaperLib.Optimization.ADMM.Pointwise

/-!
# Alternating Direction Method of Multipliers: Extended-Real Pointwise Convergence

Pointwise residual, objective, and dual multiplier convergence theory for exact two-block ADMM
trajectories `ADMM.IsExactExtAdmmTraj` where **both** objective terms `f : H₁ → EReal` and
`g : H₂ → EReal` are extended real-valued (in particular allowing hard convex indicator
constraints in both primal blocks), extending `PaperLib.Optimization.ADMM.Pointwise` and
`PaperLib.Optimization.ADMM.ExtendedErgodic` (`ADMM.IsAdmmExtXMin`,
`ADMM.IsExactExtAdmmTraj`, `ADMM.ext_admm_step_variational_le`) to pointwise convergence:

- **Consecutive-step inner-product nonpositivity and Lyapunov descent**:
  `ADMM.ext_admm_step_residual_inner_nonpos`, `ADMM.admmLyapunovEnergy_ext_step_zero_le`,
  `ADMM.admmLyapunovEnergy_ext_step_le`, `ADMM.admmLyapunovEnergy_ext_antitone`, and
  `ADMM.admmLyapunovEnergy_ext_tendsto`.
- **Pointwise residual, objective, and finite-dimensional dual convergence**:
  `ADMM.ext_admm_residual_tendsto_zero`, `ADMM.ext_admm_objective_tendsto`,
  `ADMM.isAdmmSaddlePoint_of_ext_lam_subseq`, `ADMM.exists_isAdmmSaddlePoint_tendsto_ext_lam`,
  and `ADMM.ext_admm_pointwise_convergence`.
- **Concrete two-block constrained trajectory**: an unnamed `example` on
  `EuclideanSpace ℝ (Fin 2)` with proper `EReal` domains on both `f` and `g`.

## Main declarations

- `ADMM.ext_admm_step_residual_inner_nonpos`, `ADMM.admmLyapunovEnergy_ext_step_zero_le`,
  `ADMM.admmLyapunovEnergy_ext_step_le`, `ADMM.admmLyapunovEnergy_ext_antitone`,
  `ADMM.admmLyapunovEnergy_ext_tendsto`.
- `ADMM.ext_admm_residual_tendsto_zero`, `ADMM.ext_admm_objective_tendsto`.
- `ADMM.isAdmmSaddlePoint_of_ext_lam_subseq`, `ADMM.exists_isAdmmSaddlePoint_tendsto_ext_lam`,
  `ADMM.ext_admm_pointwise_convergence`.

## References

* Lei Xie, Hengtao He, Jun Tong, Fan Liu, Shenghui Song, *Sensing Mutual Information for
  Communication Signal with Deterministic Pilots and Random Data Payloads*, arXiv:2601.11149
  (2026) (source licensed under CC BY 4.0).
-/

open scoped InnerProductSpace

namespace ADMM

public section

/-! ### Consecutive-step inner-product nonpositivity and Lyapunov descent -/

section ExtLyapunov

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- **Consecutive `z`-step inner-product nonpositivity for extended-real ADMM**: summing two
consecutive `z`-subproblem inequalities gives
`⟪A (x (k + 2)) + B (z (k + 2)) - c, B (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0`. -/
theorem ext_admm_step_residual_inner_nonpos {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam) (k : ℕ) :
    ⟪A (x (k + 2)) + B (z (k + 2)) - c, B (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0 := by
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hz1_top : g (z (k + 1)) ≠ ⊤ := htraj.z_ne_top hz₀ k
  have hz2_top : g (z (k + 2)) ≠ ⊤ := htraj.z_ne_top hz₀ (k + 1)
  have h1 := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin (k + 1)) hz1_top
  have h2 := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hz2_top
  have hlam2 : lam (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 2)) - c) = lam (k + 2) :=
    (htraj.lam_succ_eq (k + 1)).symm
  have hlam1 : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = lam (k + 1) :=
    (htraj.lam_succ_eq k).symm
  rw [hlam2, show B (z (k + 1) - z (k + 2)) = -B (z (k + 2) - z (k + 1)) by
    rw [map_sub, map_sub, neg_sub], inner_neg_right] at h1
  rw [hlam1] at h2
  have hsum : 0 ≤ ⟪lam (k + 1) - lam (k + 2), B (z (k + 2) - z (k + 1))⟫_ℝ := by
    rw [inner_sub_left]; linarith
  have hlam_diff : lam (k + 1) - lam (k + 2) = -(ρ • (A (x (k + 2)) + B (z (k + 2)) - c)) := by
    rw [htraj.lam_succ_eq (k + 1)]; abel
  rw [hlam_diff, inner_neg_left, real_inner_smul_left] at hsum
  exact nonpos_of_mul_nonpos_right (by linarith) hρ

end ExtLyapunov

section ExtPointwiseInner

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private lemma ext_lagrangian_gap_nonneg_of_saddle {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hf_dom : ∃ x₀, f x₀ ≠ ⊤) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {xBar : H₁} (hxBar_top : f xBar ≠ ⊤) {zBar : H₂} (hzBar_top : g zBar ≠ ⊤) :
    0 ≤ (f xBar).toReal + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
      ((f xStar).toReal + (g zStar).toReal) := by
  obtain ⟨x₀, hx₀⟩ := hf_dom
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨x₀, z₀, hx₀, hz₀⟩
  have hle := (isAdmmSaddlePoint_iff.mp hsad).2 xBar zBar
  rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def,
    ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
    ← EReal.coe_toReal hxBar_top (hf_bot xBar),
    ← EReal.coe_toReal hzBar_top (hg_bot zBar)] at hle
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

private lemma admmLyapunovEnergy_ext_raw_succ_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar μ) (m : ℕ) :
    admmLyapunovEnergy B ρ zStar μ (z (m + 1)) (lam (m + 1)) +
        ρ * ‖A (x (m + 1)) + B (z m) - c‖ ^ 2 ≤
      admmLyapunovEnergy B ρ zStar μ (z m) (lam m) := by
  obtain ⟨x₀, hx₀⟩ := hf_dom
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨x₀, z₀, hx₀, hz₀⟩
  have hx_top : f (x (m + 1)) ≠ ⊤ := htraj.x_ne_top hpf.2.1 m
  have hz_top : g (z (m + 1)) ≠ ⊤ := htraj.z_ne_top hpf.2.2.2.1 m
  have hnonneg :=
    ext_lagrangian_gap_nonneg_of_saddle hf_bot hg_bot ⟨x₀, hx₀⟩ ⟨z₀, hz₀⟩
    hsad hx_top hz_top
  have hvar := ext_admm_step_variational_le hρ hf_conv hf_bot hg_conv hg_bot htraj
    hpf.2.2.2.2 hpf.2.1 hpf.2.2.2.1 μ m
  have hdiff_eq : (1 / (2 * ρ)) * (‖lam m - μ‖ ^ 2 - ‖lam (m + 1) - μ‖ ^ 2) +
      (ρ / 2) * (‖B (z m - zStar)‖ ^ 2 - ‖B (z (m + 1) - zStar)‖ ^ 2) -
      (ρ / 2) * ‖A (x (m + 1)) + B (z m) - c‖ ^ 2 =
    (1 / 2) * (admmLyapunovEnergy B ρ zStar μ (z m) (lam m) -
      admmLyapunovEnergy B ρ zStar μ (z (m + 1)) (lam (m + 1)) -
      ρ * ‖A (x (m + 1)) + B (z m) - c‖ ^ 2) := by
    rw [admmLyapunovEnergy_def, admmLyapunovEnergy_def]
    ring
  rw [hdiff_eq] at hvar
  linarith

/-- **Initial-step Lyapunov monotonicity for extended-real ADMM**: `V₁(μ) ≤ V₀(μ)`. -/
theorem admmLyapunovEnergy_ext_step_zero_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar μ) :
    admmLyapunovEnergy B ρ zStar μ (z 1) (lam 1) ≤
      admmLyapunovEnergy B ρ zStar μ (z 0) (lam 0) := by
  have hraw := admmLyapunovEnergy_ext_raw_succ_le hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad 0
  have hnonneg : 0 ≤ ρ * ‖A (x 1) + B (z 0) - c‖ ^ 2 := by positivity
  linarith

/-- **One-step Lyapunov descent with squared primal residual and step difference for extended-real
ADMM**: `V_{k+2}(μ) + ρ‖r_{k+2}‖² + ρ‖B(z_{k+2} - z_{k+1})‖² ≤ V_{k+1}(μ)`. -/
theorem admmLyapunovEnergy_ext_step_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar μ) (k : ℕ) :
    admmLyapunovEnergy B ρ zStar μ (z (k + 2)) (lam (k + 2)) +
        ρ * ‖A (x (k + 2)) + B (z (k + 2)) - c‖ ^ 2 +
        ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤
      admmLyapunovEnergy B ρ zStar μ (z (k + 1)) (lam (k + 1)) := by
  have hraw := admmLyapunovEnergy_ext_raw_succ_le hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad (k + 1)
  have hinner := ext_admm_step_residual_inner_nonpos hρ hg_conv hg_bot hg_dom htraj k
  have hsplit : A (x (k + 2)) + B (z (k + 1)) - c =
      (A (x (k + 2)) + B (z (k + 2)) - c) - B (z (k + 2) - z (k + 1)) := by
    rw [map_sub]; abel
  rw [hsplit, norm_sub_sq_real] at hraw
  nlinarith

/-- Along an exact extended-real ADMM trajectory, `k ↦ admmLyapunovEnergy B ρ zStar μ (z k)
(lam k)` is antitone for any saddle point `(xStar, zStar, μ)`. -/
theorem admmLyapunovEnergy_ext_antitone {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar μ) :
    Antitone (fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hraw := admmLyapunovEnergy_ext_raw_succ_le hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad k
  have hnonneg : 0 ≤ ρ * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by positivity
  linarith

/-- For any saddle point `(xStar, zStar, μ)` along an exact extended-real ADMM trajectory, the
Lyapunov energy sequence converges to a finite real limit. -/
theorem admmLyapunovEnergy_ext_tendsto {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {μ : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar μ) :
    ∃ L : ℝ,
      Filter.Tendsto (fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k))
        Filter.atTop (nhds L) := by
  have hanti := admmLyapunovEnergy_ext_antitone hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad
  have hbdd : BddBelow (Set.range fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k)) :=
    ⟨0, Set.forall_mem_range.mpr fun k ↦
      admmLyapunovEnergy_nonneg hρ.le B zStar μ (z k) (lam k)⟩
  exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩

/-- **Pointwise residual convergence and Lyapunov stability of extended-real ADMM** (without
finite-dimensionality on `H₃`). -/
theorem ext_admm_residual_tendsto_zero {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) :
    Filter.Tendsto (fun k ↦ A (x k) + B (z k) - c) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ B (z (k + 1) - z k)) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k) ≤
          admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)) ∧
      (∀ μ : H₃, IsAdmmSaddlePoint f g A B c xStar zStar μ →
        ∃ L : ℝ,
          Filter.Tendsto (fun k ↦ admmLyapunovEnergy B ρ zStar μ (z k) (lam k))
            Filter.atTop (nhds L)) := by
  set V : ℕ → ℝ := fun k ↦ admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)
  set r : ℕ → H₃ := fun k ↦ A (x k) + B (z k) - c
  set d : ℕ → H₃ := fun k ↦ B (z (k + 1) - z k)
  set s : ℕ → ℝ := fun k ↦ ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖d (k + 1)‖ ^ 2
  have hanti := admmLyapunovEnergy_ext_antitone hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad
  have hunif : ∀ k : ℕ, V k ≤ V 0 := fun k ↦ hanti (Nat.zero_le k)
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s k := fun k ↦ by dsimp only [s]; positivity
  have hs_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, s k ≤ V 0 := fun N ↦ by
    have hstep : ∀ k ∈ Finset.range N, s k ≤ V (k + 1) - V (k + 2) := fun k _ ↦ by
      have hle := admmLyapunovEnergy_ext_step_le hρ hf_conv hf_bot hf_dom
        hg_conv hg_bot hg_dom htraj hsad k
      dsimp only [s, V, r, d]; linarith
    have hsum := (Finset.sum_le_sum hstep).trans_eq (Finset.sum_range_sub' (fun k ↦ V (k + 1)) N)
    have hVN_nonneg : 0 ≤ V (N + 1) :=
      admmLyapunovEnergy_nonneg hρ.le B zStar lamStar (z (N + 1)) (lam (N + 1))
    have hV1 : V 1 ≤ V 0 := hunif 1
    linarith
  have hs_zero : Filter.Tendsto s Filter.atTop (nhds 0) :=
    (summable_of_sum_range_le hs_nonneg hs_sum_le).tendsto_atTop_zero
  have hnorm_sq_zero : ∀ u : ℕ → H₃,
      (∀ k : ℕ, ρ * ‖u k‖ ^ 2 ≤ s k) → Filter.Tendsto u Filter.atTop (nhds 0) := by
    intro u hu
    have hρu : Filter.Tendsto (fun k ↦ ρ * ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_zero
        (fun k ↦ by positivity) hu
    have hu_sq : Filter.Tendsto (fun k ↦ ‖u k‖ ^ 2) Filter.atTop (nhds 0) := by
      simpa [hρ.ne'] using hρu.const_mul ρ⁻¹
    have hu_norm : Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hu_sq).congr
        (fun k ↦ Real.sqrt_sq (norm_nonneg (u k)))
      simpa using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm
  have hr2_zero := hnorm_sq_zero (fun k ↦ r (k + 2)) fun k ↦ by
    have : 0 ≤ ρ * ‖d (k + 1)‖ ^ 2 := by positivity
    dsimp only [s]; linarith
  have hd1_zero := hnorm_sq_zero (fun k ↦ d (k + 1)) fun k ↦ by
    have : 0 ≤ ρ * ‖r (k + 2)‖ ^ 2 := by positivity
    dsimp only [s]; linarith
  exact ⟨(Filter.tendsto_add_atTop_iff_nat 2).mp hr2_zero,
    (Filter.tendsto_add_atTop_iff_nat 1).mp hd1_zero,
    hunif,
    fun μ hsadμ ↦ admmLyapunovEnergy_ext_tendsto hρ hf_conv hf_bot hf_dom
      hg_conv hg_bot hg_dom htraj hsadμ⟩

/-- **Pointwise objective convergence and effective-domain feasibility of extended-real ADMM**
(without finite-dimensionality on `H₃`). -/
theorem ext_admm_objective_tendsto {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) :
    (∀ k : ℕ, f (x (k + 1)) ≠ ⊤) ∧ (∀ k : ℕ, g (z (k + 1)) ≠ ⊤) ∧
      Filter.Tendsto (fun k ↦ (f (x (k + 1))).toReal + (g (z (k + 1))).toReal)
        Filter.atTop (nhds ((f xStar).toReal + (g zStar).toReal)) ∧
      Filter.Tendsto (fun k ↦ (f (x k)).toReal + (g (z k)).toReal)
        Filter.atTop (nhds ((f xStar).toReal + (g zStar).toReal)) := by
  obtain ⟨x₀, hx₀⟩ := hf_dom
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨x₀, z₀, hx₀, hz₀⟩
  have hx_ne_top : ∀ k : ℕ, f (x (k + 1)) ≠ ⊤ := fun k ↦ htraj.x_ne_top hpf.2.1 k
  have hz_ne_top : ∀ k : ℕ, g (z (k + 1)) ≠ ⊤ := fun k ↦ htraj.z_ne_top hpf.2.2.2.1 k
  obtain ⟨hr_zero, hd_zero, hunif, _⟩ := ext_admm_residual_tendsto_zero hρ hf_conv hf_bot
    ⟨x₀, hx₀⟩ hg_conv hg_bot ⟨z₀, hz₀⟩ htraj hsad
  set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)
  set M₀ : ℝ := √(2 * ρ) * √V₀
  set r : ℕ → H₃ := fun k ↦ A (x k) + B (z k) - c
  set d : ℕ → H₃ := fun k ↦ B (z (k + 1) - z k)
  set pStar : ℝ := (f xStar).toReal + (g zStar).toReal
  have hlyap_bdd :
      ∀ k : ℕ, ‖lam k - lamStar‖ + ρ * ‖B (z k - zStar)‖ ≤ M₀ := fun k ↦
    (norm_add_mul_norm_le_sqrt_admmLyapunovEnergy hρ B zStar lamStar (z k) (lam k)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hunif k)) (by positivity))
  have hgap_lower : ∀ k : ℕ, -⟪lamStar, r (k + 1)⟫_ℝ ≤
      ((f (x (k + 1))).toReal + (g (z (k + 1))).toReal) - pStar := fun k ↦ by
    have hnn :=
      ext_lagrangian_gap_nonneg_of_saddle hf_bot hg_bot ⟨x₀, hx₀⟩ ⟨z₀, hz₀⟩ hsad
      (hx_ne_top k) (hz_ne_top k)
    dsimp only [r, pStar]; linarith
  have hgap_upper : ∀ k : ℕ, ((f (x (k + 1))).toReal + (g (z (k + 1))).toReal) - pStar ≤
      (‖lamStar‖ + M₀ + ρ * ‖d k‖) * ‖r (k + 1)‖ + M₀ * ‖d k‖ := fun k ↦ by
    have hx := subgrad_of_isAdmmExtXMin hρ hf_conv hf_bot (htraj.isAdmmExtXMin k) hpf.2.1
    have hz := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hpf.2.2.2.1
    have hlam_x : lam k + ρ • (A (x (k + 1)) + B (z k) - c) = lam (k + 1) - ρ • d k := by
      rw [htraj.lam_succ_eq k]; dsimp only [d]; rw [map_sub]; module
    have hlam_z : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = lam (k + 1) :=
      (htraj.lam_succ_eq k).symm
    rw [hlam_x] at hx; rw [hlam_z] at hz
    have hAx_split : A (xStar - x (k + 1)) = B (z (k + 1) - zStar) - r (k + 1) := by
      dsimp only [r]; rw [map_sub, map_sub, ← hpf.2.2.2.2]; abel
    have hcomb : (f (x (k + 1))).toReal + (g (z (k + 1))).toReal - pStar ≤
        ⟪lam (k + 1), -r (k + 1)⟫_ℝ + ρ * ⟪d k, r (k + 1)⟫_ℝ -
          ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := by
      have hadd_dir : ⟪lam (k + 1), A (xStar - x (k + 1))⟫_ℝ +
          ⟪lam (k + 1), B (zStar - z (k + 1))⟫_ℝ = ⟪lam (k + 1), -r (k + 1)⟫_ℝ := by
        rw [← inner_add_right]; congr 1; dsimp only [r]
        rw [map_sub, map_sub, ← hpf.2.2.2.2]; abel
      have hd_inner : ⟪d k, A (xStar - x (k + 1))⟫_ℝ =
          ⟪d k, B (z (k + 1) - zStar)⟫_ℝ - ⟪d k, r (k + 1)⟫_ℝ := by
        rw [hAx_split, inner_sub_right]
      have h1 : ⟪lam (k + 1) - ρ • d k, A (xStar - x (k + 1))⟫_ℝ +
          ⟪lam (k + 1), B (zStar - z (k + 1))⟫_ℝ =
          ⟪lam (k + 1), -r (k + 1)⟫_ℝ + ρ * ⟪d k, r (k + 1)⟫_ℝ -
            ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, hd_inner]; linarith
      dsimp only [pStar]; linarith
    have hlam_norm : ‖lam (k + 1)‖ ≤ ‖lamStar‖ + M₀ := by
      have htri : ‖lam (k + 1)‖ ≤ ‖lamStar‖ + ‖lam (k + 1) - lamStar‖ := by
        calc ‖lam (k + 1)‖ = ‖lamStar + (lam (k + 1) - lamStar)‖ := by congr 1; abel
          _ ≤ ‖lamStar‖ + ‖lam (k + 1) - lamStar‖ := norm_add_le _ _
      have : 0 ≤ ρ * ‖B (z (k + 1) - zStar)‖ := by positivity
      linarith [hlyap_bdd (k + 1)]
    have hBz_norm : ρ * ‖B (z (k + 1) - zStar)‖ ≤ M₀ := by
      have : 0 ≤ ‖lam (k + 1) - lamStar‖ := norm_nonneg _
      linarith [hlyap_bdd (k + 1)]
    have hterm1 :
        ⟪lam (k + 1), -r (k + 1)⟫_ℝ ≤ (‖lamStar‖ + M₀) * ‖r (k + 1)‖ := by
      calc ⟪lam (k + 1), -r (k + 1)⟫_ℝ
          ≤ ‖lam (k + 1)‖ * ‖-r (k + 1)‖ := real_inner_le_norm _ _
        _ = ‖lam (k + 1)‖ * ‖r (k + 1)‖ := by rw [norm_neg]
        _ ≤ (‖lamStar‖ + M₀) * ‖r (k + 1)‖ :=
            mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg _)
    have hterm2 : ρ * ⟪d k, r (k + 1)⟫_ℝ ≤ ρ * ‖d k‖ * ‖r (k + 1)‖ := by
      nlinarith [hρ.le, real_inner_le_norm (d k) (r (k + 1))]
    have hterm3 : -ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ ≤ M₀ * ‖d k‖ := by
      have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (d k) (B (z (k + 1) - zStar)))
      have hmul := mul_le_mul_of_nonneg_left hcs hρ.le
      have hmul2 := mul_le_mul_of_nonneg_right hBz_norm (norm_nonneg (d k))
      linarith
    linarith
  have hr_succ : Filter.Tendsto (fun k ↦ r (k + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hr_zero
  have hr_norm : Filter.Tendsto (fun k ↦ ‖r (k + 1)‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hr_succ
  have hd_norm : Filter.Tendsto (fun k ↦ ‖d k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hd_zero
  have hlower_zero :
      Filter.Tendsto (fun k ↦ -⟪lamStar, r (k + 1)⟫_ℝ) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := lamStar)).inner (𝕜 := ℝ) hr_succ).neg
  have hupper_zero : Filter.Tendsto
      (fun k ↦ (‖lamStar‖ + M₀ + ρ * ‖d k‖) * ‖r (k + 1)‖ + M₀ * ‖d k‖)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ ‖lamStar‖ + M₀ + ρ * ‖d k‖)
        Filter.atTop (nhds (‖lamStar‖ + M₀)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hd_norm)
    simpa using (h1.mul hr_norm).add ((tendsto_const_nhds (x := M₀)).mul hd_norm)
  have hdiff_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_zero hupper_zero
    hgap_lower hgap_upper
  have hobj_succ : Filter.Tendsto
      (fun k ↦ (f (x (k + 1))).toReal + (g (z (k + 1))).toReal)
      Filter.atTop (nhds pStar) := by
    simpa [sub_add_cancel] using hdiff_zero.add (tendsto_const_nhds (x := pStar))
  exact ⟨hx_ne_top, hz_ne_top, hobj_succ, (Filter.tendsto_add_atTop_iff_nat 1).mp hobj_succ⟩

/-- **Dual cluster-point saddle optimality for extended-real ADMM** (without finite-dimensionality
on `H₃`): if `lam ∘ φ → μ` for strictly increasing `φ`, then `(xStar, zStar, μ)` is a
saddle point. -/
theorem isAdmmSaddlePoint_of_ext_lam_subseq {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : H₃}
    (hlim : Filter.Tendsto (lam ∘ φ) Filter.atTop (nhds μ)) :
    IsAdmmSaddlePoint f g A B c xStar zStar μ := by
  obtain ⟨x₀, hx₀⟩ := hf_dom
  obtain ⟨z₀, hz₀⟩ := hg_dom
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨x₀, z₀, hx₀, hz₀⟩
  refine ⟨fun lam' ↦ ?_, fun x' z' ↦ ?_⟩
  · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_of_feasible _ _ hpf.2.2.2.2]
  · rcases eq_or_ne (f x') ⊤ with hx'_top | hx'_top
    · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def, hx'_top,
        EReal.top_add_of_ne_bot (hg_bot z'), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    rcases eq_or_ne (g z') ⊤ with hz'_top | hz'_top
    · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def, hz'_top,
        EReal.add_top_of_ne_bot (hf_bot x'), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def,
        ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
        ← EReal.coe_toReal hx'_top (hf_bot x'), ← EReal.coe_toReal hz'_top (hg_bot z')]
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      obtain ⟨hr_zero, hd_zero, hunif, _⟩ := ext_admm_residual_tendsto_zero hρ hf_conv hf_bot
        ⟨x₀, hx₀⟩ hg_conv hg_bot ⟨z₀, hz₀⟩ htraj hsad
      obtain ⟨_, _, hobj_succ, _⟩ := ext_admm_objective_tendsto hρ hf_conv hf_bot
        ⟨x₀, hx₀⟩ hg_conv hg_bot ⟨z₀, hz₀⟩ htraj hsad
      set r : ℕ → H₃ := fun k ↦ A (x k) + B (z k) - c
      set d : ℕ → H₃ := fun k ↦ B (z (k + 1) - z k)
      set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)
      set M₀ : ℝ := √(2 * ρ) * √V₀
      have hBz_norm : ∀ k : ℕ, ρ * ‖B (z k - zStar)‖ ≤ M₀ := fun k ↦ by
        have hcs := norm_add_mul_norm_le_sqrt_admmLyapunovEnergy hρ B zStar lamStar (z k) (lam k)
        have hsqrt := Real.sqrt_le_sqrt (hunif k)
        have : 0 ≤ ‖lam k - lamStar‖ := norm_nonneg _
        linarith [hcs.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))]
      have hstep : ∀ k : ℕ,
          (f (x (k + 1))).toReal + (g (z (k + 1))).toReal -
              ((f x').toReal + (g z').toReal) ≤
            ⟪lam (k + 1), (A x' + B z' - c) - r (k + 1)⟫_ℝ -
              ρ * ⟪d k, A (x' - xStar) - r (k + 1)⟫_ℝ -
              ρ * ⟪d k, B (z (k + 1) - zStar)⟫_ℝ := fun k ↦ by
        have hx := subgrad_of_isAdmmExtXMin hρ hf_conv hf_bot (htraj.isAdmmExtXMin k) hx'_top
        have hz := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hz'_top
        have hlam_x : lam k + ρ • (A (x (k + 1)) + B (z k) - c) = lam (k + 1) - ρ • d k := by
          rw [htraj.lam_succ_eq k]; dsimp only [d]; rw [map_sub]; module
        have hlam_z : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = lam (k + 1) :=
          (htraj.lam_succ_eq k).symm
        rw [hlam_x] at hx; rw [hlam_z] at hz
        have hsum_dir : A (x' - x (k + 1)) + B (z' - z (k + 1)) =
            (A x' + B z' - c) - r (k + 1) := by dsimp only [r]; rw [map_sub, map_sub]; abel
        have hAx_split : A (x' - x (k + 1)) =
            (A (x' - xStar) - r (k + 1)) + B (z (k + 1) - zStar) := by
          dsimp only [r]; rw [map_sub, map_sub, map_sub, ← hpf.2.2.2.2]; abel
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
              (⟪lam (k + 1), A (x' - x (k + 1))⟫_ℝ +
                  ⟪lam (k + 1), B (z' - z (k + 1))⟫_ℝ) -
                ρ * ⟪d k, A (x' - x (k + 1))⟫_ℝ := by ring
          rw [hleft, hadd_dir, hAx_split, inner_add_right]; ring
        linarith
      have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ.tendsto_atTop
      have hr_succ : Filter.Tendsto (fun k ↦ r (k + 1)) Filter.atTop (nhds 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr hr_zero
      have hlam_succ_lim : Filter.Tendsto (fun j ↦ lam (φ j + 1)) Filter.atTop (nhds μ) := by
        rw [show (fun j ↦ lam (φ j + 1)) = fun j ↦ lam (φ j) + ρ • r (φ j + 1) from
          funext fun j ↦ htraj.lam_succ_eq (φ j)]
        simpa using hlim.add ((tendsto_const_nhds (x := ρ)).smul (hr_succ.comp hφ_top))
      have hterm1_lim : Filter.Tendsto
          (fun j ↦ ⟪lam (φ j + 1), (A x' + B z' - c) - r (φ j + 1)⟫_ℝ)
          Filter.atTop (nhds ⟪μ, A x' + B z' - c⟫_ℝ) :=
        hlam_succ_lim.inner (𝕜 := ℝ) (by
          simpa using (tendsto_const_nhds (x := A x' + B z' - c)).sub (hr_succ.comp hφ_top))
      have hterm2_lim : Filter.Tendsto
          (fun j ↦ ρ * ⟪d (φ j), A (x' - xStar) - r (φ j + 1)⟫_ℝ)
          Filter.atTop (nhds 0) := by
        have hA := (by simpa using tendsto_const_nhds.sub (hr_succ.comp hφ_top) :
          Filter.Tendsto (fun j ↦ A (x' - xStar) - r (φ j + 1))
            Filter.atTop (nhds (A (x' - xStar))))
        simpa using tendsto_const_nhds.mul
          (Filter.Tendsto.inner (𝕜 := ℝ) (hd_zero.comp hφ_top) hA)
      have hterm3_lim : Filter.Tendsto
          (fun j ↦ ρ * ⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ) Filter.atTop (nhds 0) := by
        have hd_norm : Filter.Tendsto (fun j ↦ M₀ * ‖d (φ j)‖) Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_zero_iff_norm_tendsto_zero.mp (hd_zero.comp hφ_top))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hd_norm.neg) hd_norm
          (fun j ↦ ?_) (fun j ↦ ?_)
        · have hcs := (neg_le_abs _).trans
            (abs_real_inner_le_norm (d (φ j)) (B (z (φ j + 1) - zStar)))
          have hmul := mul_le_mul_of_nonneg_left hcs hρ.le
          have hmul2 := mul_le_mul_of_nonneg_right (hBz_norm (φ j + 1)) (norm_nonneg (d (φ j)))
          linarith
        · have hcs := real_inner_le_norm (d (φ j)) (B (z (φ j + 1) - zStar))
          have hmul := mul_le_mul_of_nonneg_left hcs hρ.le
          have hmul2 := mul_le_mul_of_nonneg_right (hBz_norm (φ j + 1)) (norm_nonneg (d (φ j)))
          linarith
      have hlhs_lim := (hobj_succ.comp hφ_top).sub (tendsto_const_nhds (x :=
        (f x').toReal + (g z').toReal))
      have hrhs_lim : Filter.Tendsto
          (fun j ↦ ⟪lam (φ j + 1), (A x' + B z' - c) - r (φ j + 1)⟫_ℝ -
            ρ * ⟪d (φ j), A (x' - xStar) - r (φ j + 1)⟫_ℝ -
            ρ * ⟪d (φ j), B (z (φ j + 1) - zStar)⟫_ℝ)
          Filter.atTop (nhds ⟪μ, A x' + B z' - c⟫_ℝ) := by
        simpa using (hterm1_lim.sub hterm2_lim).sub hterm3_lim
      have hle := le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun j ↦ hstep (φ j)
      linarith

end ExtPointwiseInner

/-! ### Finite-dimensional dual convergence and unified pointwise theorem -/

private lemma ext_norm_sub_sq_sub {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u a b : H) :
    ‖u - a‖ ^ 2 - ‖u - b‖ ^ 2 = 2 * ⟪u, b - a⟫_ℝ + ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  rw [real_inner_comm a u, real_inner_comm b u]; ring

section ExtPointwiseFiniteDim

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [FiniteDimensional ℝ H₃]

/-- **Finite-dimensional dual multiplier convergence for extended-real ADMM**: assuming
`[FiniteDimensional ℝ H₃]`, there exists `lamLimit : H₃` such that
`IsAdmmSaddlePoint f g A B c xStar zStar lamLimit` and `lam k → lamLimit`. -/
theorem exists_isAdmmSaddlePoint_tendsto_ext_lam {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) :
    ∃ lamLimit : H₃,
      IsAdmmSaddlePoint f g A B c xStar zStar lamLimit ∧
        Filter.Tendsto lam Filter.atTop (nhds lamLimit) := by
  obtain ⟨_, _, hunif, hV_lim⟩ := ext_admm_residual_tendsto_zero hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad
  set V₀ : ℝ := admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)
  set R : ℝ := √(ρ * V₀)
  have hmem_ball : ∀ k : ℕ, lam k ∈ Metric.closedBall lamStar R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hVk := hunif k
    rw [admmLyapunovEnergy_def] at hVk
    have hB_nn : 0 ≤ ρ * ‖B (z k - zStar)‖ ^ 2 := by positivity
    have hlam_sq : ‖lam k - lamStar‖ ^ 2 ≤ ρ * V₀ := by
      have h1 : (1 / ρ) * ‖lam k - lamStar‖ ^ 2 ≤ V₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
      rwa [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul] at h2
    calc ‖lam k - lamStar‖
        = √(‖lam k - lamStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R := Real.sqrt_le_sqrt hlam_sq
  have hcompact : IsCompact (Metric.closedBall lamStar R) := isCompact_closedBall lamStar R
  obtain ⟨lamLimit, _, φ₀, hφ₀, hlim₀⟩ := hcompact.tendsto_subseq hmem_ball
  have hsad_lim := isAdmmSaddlePoint_of_ext_lam_subseq hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad hφ₀ hlim₀
  have hcluster_uniq : ∀ {φ : ℕ → ℕ} {μ : H₃},
      StrictMono φ → Filter.Tendsto (lam ∘ φ) Filter.atTop (nhds μ) → μ = lamLimit := by
    intro φ μ hφ hlim
    have hsad_μ := isAdmmSaddlePoint_of_ext_lam_subseq hρ hf_conv hf_bot hf_dom
      hg_conv hg_bot hg_dom htraj hsad hφ hlim
    obtain ⟨L₁, hL₁⟩ := hV_lim μ hsad_μ
    obtain ⟨L₂, hL₂⟩ := hV_lim lamLimit hsad_lim
    have hdiff_id : ∀ k : ℕ,
        admmLyapunovEnergy B ρ zStar μ (z k) (lam k) -
          admmLyapunovEnergy B ρ zStar lamLimit (z k) (lam k) =
        (1 / ρ) *
          (2 * ⟪lam k, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2) := fun k ↦ by
      rw [admmLyapunovEnergy_def, admmLyapunovEnergy_def]
      calc (1 / ρ) * ‖lam k - μ‖ ^ 2 + ρ * ‖B (z k - zStar)‖ ^ 2 -
            ((1 / ρ) * ‖lam k - lamLimit‖ ^ 2 + ρ * ‖B (z k - zStar)‖ ^ 2)
          = (1 / ρ) * (‖lam k - μ‖ ^ 2 - ‖lam k - lamLimit‖ ^ 2) := by ring
        _ = _ := by rw [ext_norm_sub_sq_sub]
    have hdiff_lim : Filter.Tendsto
        (fun k ↦
          (1 / ρ) * (2 * ⟪lam k, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
        Filter.atTop (nhds (L₁ - L₂)) := by
      simpa only [hdiff_id] using hL₁.sub hL₂
    have heval_μ : Filter.Tendsto
        (fun j ↦
          (1 / ρ) * (2 * ⟪lam (φ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
        Filter.atTop (nhds (-(1 / ρ) * ‖μ - lamLimit‖ ^ 2)) := by
      have hcont : Filter.Tendsto
          (fun j ↦
            (1 / ρ) *
              (2 * ⟪lam (φ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
          Filter.atTop
          (nhds ((1 / ρ) *
            (2 * ⟪μ, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))) :=
        tendsto_const_nhds.mul (((tendsto_const_nhds.mul
          (hlim.inner (tendsto_const_nhds (x := lamLimit - μ)))).add
          tendsto_const_nhds).sub tendsto_const_nhds)
      refine hcont.trans_eq ?_; congr 1
      have hid := ext_norm_sub_sq_sub μ μ lamLimit
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at hid; rw [← hid]; ring
    have heval_lim : Filter.Tendsto
        (fun j ↦ (1 / ρ) *
          (2 * ⟪lam (φ₀ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
        Filter.atTop (nhds ((1 / ρ) * ‖μ - lamLimit‖ ^ 2)) := by
      have hcont : Filter.Tendsto
          (fun j ↦
            (1 / ρ) *
              (2 * ⟪lam (φ₀ j), lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))
          Filter.atTop
          (nhds ((1 / ρ) *
            (2 * ⟪lamLimit, lamLimit - μ⟫_ℝ + ‖μ‖ ^ 2 - ‖lamLimit‖ ^ 2))) :=
        tendsto_const_nhds.mul (((tendsto_const_nhds.mul
          (hlim₀.inner (tendsto_const_nhds (x := lamLimit - μ)))).add
          tendsto_const_nhds).sub tendsto_const_nhds)
      refine hcont.trans_eq ?_; congr 1
      have hid := ext_norm_sub_sq_sub lamLimit μ lamLimit
      rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, norm_sub_rev] at hid; rw [← hid]
    have h1 : L₁ - L₂ = -(1 / ρ) * ‖μ - lamLimit‖ ^ 2 :=
      tendsto_nhds_unique (hdiff_lim.comp hφ.tendsto_atTop) heval_μ
    have h2 : L₁ - L₂ = (1 / ρ) * ‖μ - lamLimit‖ ^ 2 :=
      tendsto_nhds_unique (hdiff_lim.comp hφ₀.tendsto_atTop) heval_lim
    have hnorm_sq : ‖μ - lamLimit‖ ^ 2 = 0 := by
      have hsum : (1 / ρ) * (2 * ‖μ - lamLimit‖ ^ 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hsum).resolve_left (one_div_ne_zero hρ.ne')]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  refine ⟨lamLimit, hsad_lim, ?_⟩
  by_contra hnot
  rw [tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨U, hU_open, hU_mem, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_out⟩ := Filter.extraction_of_frequently_atTop
    (by simpa [Filter.Eventually, Filter.Frequently] using hfreq)
  obtain ⟨μ, _, χ, hχ_mono, hχ_lim⟩ :=
    hcompact.tendsto_subseq (fun n ↦ hmem_ball (ψ n))
  rw [hcluster_uniq (hψ_mono.comp hχ_mono) hχ_lim] at hχ_lim
  obtain ⟨n, hn⟩ := (hχ_lim.eventually (hU_open.mem_nhds hU_mem)).exists
  exact hψ_out (χ n) hn

/-- **Unified pointwise convergence of exact extended-real ADMM**: in finite-dimensional dual
space `H₃`, along any exact extended-real ADMM trajectory at a saddle point `(xStar, zStar,
lamStar)`:
1. primal residual convergence `A (x k) + B (z k) - c → 0`,
2. successive `B`-step difference convergence `B (z (k + 1) - z k) → 0`,
3. effective-domain feasibility `∀ k, f (x (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊤`,
4. objective value convergence `(f (x k)).toReal + (g (z k)).toReal → (f xStar).toReal +
   (g zStar).toReal`, and
5. dual multiplier convergence `∃ lamLimit, IsAdmmSaddlePoint f g A B c xStar zStar lamLimit ∧
   lam → lamLimit`. -/
theorem ext_admm_pointwise_convergence {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ x₀, f x₀ ≠ ⊤)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) (hg_dom : ∃ z₀, g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) :
    Filter.Tendsto (fun k ↦ A (x k) + B (z k) - c) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ B (z (k + 1) - z k)) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, f (x (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊤) ∧
      Filter.Tendsto (fun k ↦ (f (x k)).toReal + (g (z k)).toReal)
        Filter.atTop (nhds ((f xStar).toReal + (g zStar).toReal)) ∧
      ∃ lamLimit : H₃,
        IsAdmmSaddlePoint f g A B c xStar zStar lamLimit ∧
          Filter.Tendsto lam Filter.atTop (nhds lamLimit) := by
  obtain ⟨hr, hd, _⟩ := ext_admm_residual_tendsto_zero hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad
  obtain ⟨hx_top, hz_top, _, hobj⟩ := ext_admm_objective_tendsto hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom htraj hsad
  obtain ⟨lamLimit, hsad_lim, hlam_lim⟩ := exists_isAdmmSaddlePoint_tendsto_ext_lam hρ
    hf_conv hf_bot hf_dom hg_conv hg_bot hg_dom htraj hsad
  exact ⟨hr, hd, fun k ↦ ⟨hx_top k, hz_top k⟩, hobj, ⟨lamLimit, hsad_lim, hlam_lim⟩⟩

end ExtPointwiseFiniteDim

/-! ### Concrete constrained two-block witness -/

section ExtWitness

private lemma box_ext_step_x_min (z lam : EuclideanSpace ℝ (Fin 2)) :
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ≤ 1}
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun u ↦ if u ∈ S₁ then ((‖u‖ ^ 2 : ℝ) : EReal) else ⊤
    let xNext : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (min 1 ((z 0 - lam 0) / 3)) +
        EuclideanSpace.single 1 ((z 1 - lam 1) / 3)
    IsAdmmExtXMin f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 1 z lam xNext := by
  intro S₁ f xNext
  rw [isAdmmExtXMin_iff]
  intro y
  have hf_mem : ∀ {u}, u ∈ S₁ → f u = ((‖u‖ ^ 2 : ℝ) : EReal) := fun hu ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hu h
  have hf_notMem : ∀ {u}, u ∉ S₁ → f u = ⊤ := fun hu ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hu
  by_cases hy : y ∈ S₁
  · have hx_mem : xNext ∈ S₁ := by simp [S₁, xNext]
    rw [hf_mem hx_mem, hf_mem hy]
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg]
    norm_cast
    have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm xNext, hnorm (xNext - z), hnorm y, hnorm (y - z)]
    simp only [PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial]
    have hx0 : xNext 0 = min 1 ((z 0 - lam 0) / 3) := by simp [xNext]
    have hx1 : xNext 1 = (z 1 - lam 1) / 3 := by simp [xNext]
    have hy0 : y 0 ≤ 1 := hy
    have h1 : xNext 1 ^ 2 + (xNext 1 * lam 1 + (1 / 2) * (xNext 1 - z 1) ^ 2) ≤
        y 1 ^ 2 + (y 1 * lam 1 + (1 / 2) * (y 1 - z 1) ^ 2) := by
      rw [hx1]; nlinarith [sq_nonneg (y 1 - (z 1 - lam 1) / 3)]
    have h0 : xNext 0 ^ 2 + (xNext 0 * lam 0 + (1 / 2) * (xNext 0 - z 0) ^ 2) ≤
        y 0 ^ 2 + (y 0 * lam 0 + (1 / 2) * (y 0 - z 0) ^ 2) := by
      rw [hx0]
      rcases le_total ((z 0 - lam 0) / 3) 1 with hle | hge
      · rw [min_eq_right hle]; nlinarith [sq_nonneg (y 0 - (z 0 - lam 0) / 3)]
      · rw [min_eq_left hge]; nlinarith [sq_nonneg (y 0 - 1)]
    exact le_trans (le_of_eq (by ring)) (le_trans (add_le_add h0 h1) (le_of_eq (by ring)))
  · rw [hf_notMem hy, EReal.top_add_coe]; exact le_top

private lemma box_ext_step_z_min (x lam : EuclideanSpace ℝ (Fin 2)) :
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {w | 1 ≤ w 0}
    let g := VariationalAnalysis.charIndicator S₂
    let zNext : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (max 1 (x 0 + lam 0)) +
        EuclideanSpace.single 1 (x 1 + lam 1)
    IsAdmmZMin g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 1 x lam zNext := by
  intro S₂ g zNext w
  by_cases hw : w ∈ S₂
  · have hz_mem : zNext ∈ S₂ := by simp [S₂, zNext]
    dsimp only [g]
    rw [VariationalAnalysis.charIndicator_of_mem hz_mem,
      VariationalAnalysis.charIndicator_of_mem hw]
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg, zero_add]
    norm_cast
    have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm (x - zNext), hnorm (x - w)]
    simp only [PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial, inner_neg_right]
    have hz0 : zNext 0 = max 1 (x 0 + lam 0) := by simp [zNext]
    have hz1 : zNext 1 = x 1 + lam 1 := by simp [zNext]
    have hw0 : 1 ≤ w 0 := hw
    have h1 : -(zNext 1 * lam 1) + (1 / 2) * (x 1 - zNext 1) ^ 2 ≤
        -(w 1 * lam 1) + (1 / 2) * (x 1 - w 1) ^ 2 := by
      rw [hz1]; nlinarith [sq_nonneg (w 1 - (x 1 + lam 1))]
    have h0 : -(zNext 0 * lam 0) + (1 / 2) * (x 0 - zNext 0) ^ 2 ≤
        -(w 0 * lam 0) + (1 / 2) * (x 0 - w 0) ^ 2 := by
      rw [hz0]
      rcases le_total (x 0 + lam 0) 1 with hle | hge
      · rw [max_eq_left hle]; nlinarith [sq_nonneg (w 0 - 1)]
      · rw [max_eq_right hge]; nlinarith [sq_nonneg (w 0 - (x 0 + lam 0))]
    exact le_trans (le_of_eq (by ring)) (le_trans (add_le_add h0 h1) (le_of_eq (by ring)))
  · dsimp only [g]; rw [VariationalAnalysis.charIndicator_of_notMem hw, EReal.top_add_coe]
    exact le_top

/- Concrete extended-real constrained two-block ADMM pointwise convergence trajectory on
`EuclideanSpace ℝ (Fin 2)` with domains `u 0 ≤ 1` (`f`) and `1 ≤ w 0` (`g`). -/
example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ≤ 1}
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {w | 1 ≤ w 0}
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun u ↦ if u ∈ S₁ then ((‖u‖ ^ 2 : ℝ) : EReal) else ⊤
    let g := VariationalAnalysis.charIndicator S₂
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let B := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ (x z lam : ℕ → EuclideanSpace ℝ (Fin 2)),
      z 0 = 0 ∧ lam 0 = e₁ ∧ z 1 ≠ z 0 ∧
      IsExactExtAdmmTraj f g A B 0 1 x z lam ∧
      Filter.Tendsto (fun k ↦ x k - z k) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ z (k + 1) - z k) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, x (k + 1) ∈ S₁ ∧ z (k + 1) ∈ S₂) ∧
      Filter.Tendsto (fun k ↦ (f (x k)).toReal + (g (z k)).toReal) Filter.atTop (nhds 1) ∧
      Filter.Tendsto lam Filter.atTop (nhds ((-2 : ℝ) • e₀)) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ≤ 1}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {w | 1 ≤ w 0}
  let f : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun u ↦ if u ∈ S₁ then ((‖u‖ ^ 2 : ℝ) : EReal) else ⊤
  let g := VariationalAnalysis.charIndicator S₂
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let B := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let stepX : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun z lam ↦
    EuclideanSpace.single 0 (min 1 ((z 0 - lam 0) / 3)) +
      EuclideanSpace.single 1 ((z 1 - lam 1) / 3)
  let stepZ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun x lam ↦
    EuclideanSpace.single 0 (max 1 (x 0 + lam 0)) +
      EuclideanSpace.single 1 (x 1 + lam 1)
  let state : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.rec (0, e₁) (fun _ p ↦
      let xn := stepX p.1 p.2
      let zn := stepZ xn p.2
      (zn, p.2 + (xn - zn))) k
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.casesOn k 0 (fun m ↦ stepX (state m).1 (state m).2)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).1
  let lam : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2
  have hz0 : z 0 = 0 := rfl
  have hlam0 : lam 0 = e₁ := rfl
  have hz1_ne : z 1 ≠ z 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [z, state, stepZ, stepX, e₁] at h0
  have htraj : IsExactExtAdmmTraj f g A B 0 1 x z lam := by
    rw [isExactExtAdmmTraj_iff]
    intro k
    refine ⟨box_ext_step_x_min (z k) (lam k), box_ext_step_z_min (x (k + 1)) (lam k), ?_⟩
    rw [admmDualUpdate_def]
    simp only [A, B, ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
      one_smul]
    rfl
  have hS₁_conv : Convex ℝ S₁ := by
    have hpre : S₁ = ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap) ⁻¹' Set.Iic (1 : ℝ) := rfl
    rw [hpre]; exact (convex_Iic (1 : ℝ)).linear_preimage _
  have hS₂_conv : Convex ℝ S₂ := by
    have hpre : S₂ = ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap) ⁻¹' Set.Ici (1 : ℝ) := rfl
    rw [hpre]; exact (convex_Ici (1 : ℝ)).linear_preimage _
  have hnorm_conv : ConvexOn ℝ S₁ (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2) :=
    ⟨hS₁_conv, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hle : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb])
      nlinarith [sq_nonneg (‖u‖ - ‖v‖),
        norm_nonneg (a • u + b • v), mul_nonneg ha hb]⟩
  have hf_mem : ∀ {u}, u ∈ S₁ → f u = ((‖u‖ ^ 2 : ℝ) : EReal) := fun hu ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hu h
  have hf_notMem : ∀ {u}, u ∉ S₁ → f u = ⊤ := fun hu ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hu
  have hf_bot : ∀ u, f u ≠ ⊥ := fun u ↦ by
    by_cases hu : u ∈ S₁
    · rw [hf_mem hu]; exact EReal.coe_ne_bot _
    · rw [hf_notMem hu]; exact top_ne_bot
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro ⟨u₁, r₁⟩ hp ⟨u₂, r₂⟩ hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    by_cases hu₁ : u₁ ∈ S₁
    · by_cases hu₂ : u₂ ∈ S₁
      · have hu12 : a • u₁ + b • u₂ ∈ S₁ := hS₁_conv hu₁ hu₂ ha hb hab
        dsimp only [Set.mem_ofPred_eq] at hp hq
        rw [hf_mem hu₁, EReal.coe_le_coe_iff] at hp
        rw [hf_mem hu₂, EReal.coe_le_coe_iff] at hq
        rw [hf_mem hu12, EReal.coe_le_coe_iff]
        have hconv := hnorm_conv.2 hu₁ hu₂ ha hb hab
        simp only [smul_eq_mul] at hconv
        exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb))
      · exfalso; dsimp only [Set.mem_ofPred_eq] at hq
        rw [hf_notMem hu₂] at hq
        exact not_le_of_gt (EReal.coe_lt_top r₂) hq
    · exfalso; dsimp only [Set.mem_ofPred_eq] at hp
      rw [hf_notMem hu₁] at hp
      exact not_le_of_gt (EReal.coe_lt_top r₁) hp
  have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    intro ⟨w₁, r₁⟩ hp ⟨w₂, r₂⟩ hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    by_cases hw₁ : w₁ ∈ S₂ <;> by_cases hw₂ : w₂ ∈ S₂
    · have hw12 : a • w₁ + b • w₂ ∈ S₂ := hS₂_conv hw₁ hw₂ ha hb hab
      dsimp only [Set.mem_ofPred_eq, g] at hp hq ⊢
      rw [VariationalAnalysis.charIndicator_of_mem hw₁] at hp
      rw [VariationalAnalysis.charIndicator_of_mem hw₂] at hq
      rw [VariationalAnalysis.charIndicator_of_mem hw12]
      simp only [EReal.coe_nonneg] at hp hq ⊢
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    · exfalso; dsimp only [Set.mem_ofPred_eq, g] at hq
      rw [VariationalAnalysis.charIndicator_of_notMem hw₂] at hq
      exact not_le_of_gt (EReal.coe_lt_top r₂) hq
    · exfalso; dsimp only [Set.mem_ofPred_eq, g] at hp
      rw [VariationalAnalysis.charIndicator_of_notMem hw₁] at hp
      exact not_le_of_gt (EReal.coe_lt_top r₁) hp
    · exfalso; dsimp only [Set.mem_ofPred_eq, g] at hp
      rw [VariationalAnalysis.charIndicator_of_notMem hw₁] at hp
      exact not_le_of_gt (EReal.coe_lt_top r₁) hp
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₀_mem1 : e₀ ∈ S₁ := by simp [S₁, he₀_0]
  have he₀_mem2 : e₀ ∈ S₂ := by simp [S₂, he₀_0]
  have hf_dom : ∃ x₀, f x₀ ≠ ⊤ :=
    ⟨e₀, by rw [hf_mem he₀_mem1]; exact EReal.coe_ne_top _⟩
  have hg_dom : ∃ z₀, g z₀ ≠ ⊤ :=
    ⟨e₀, by dsimp only [g]; rw [VariationalAnalysis.charIndicator_of_mem he₀_mem2]; simp⟩
  have hsad : IsAdmmSaddlePoint f g A B 0 e₀ e₀ ((-2 : ℝ) • e₀) := by
    refine ⟨fun μ ↦ ?_, fun u w ↦ ?_⟩
    · simp [admmLagrangian_def, A, B]
    · rw [admmLagrangian_def, admmLagrangian_def]
      by_cases hu : u ∈ S₁
      · by_cases hw : w ∈ S₂
        · dsimp only [g]
          rw [hf_mem he₀_mem1, hf_mem hu, VariationalAnalysis.charIndicator_of_mem he₀_mem2,
            VariationalAnalysis.charIndicator_of_mem hw]
          simp only [A, B, ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
            add_zero, sub_self, inner_zero_right, he₀_norm, one_pow, EReal.coe_zero]
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          have hnorm :
              ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hinn : ⟪(-2 : ℝ) • e₀, u - w⟫_ℝ = -2 * (u 0 - w 0) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
              star_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, he₀_1]
            ring
          rw [hnorm u, hinn]
          have hu0 : u 0 ≤ 1 := hu
          have hw0 : 1 ≤ w 0 := hw
          nlinarith [sq_nonneg (u 0 - 1), sq_nonneg (u 1)]
        · dsimp only [g]
          rw [hf_mem he₀_mem1, hf_mem hu, VariationalAnalysis.charIndicator_of_notMem hw,
            EReal.coe_add_top, EReal.top_add_coe]
          exact le_top
      · rw [hf_notMem hu, EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ w),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  obtain ⟨hr, hd, hdom_k, hobj, _⟩ :=
    ext_admm_pointwise_convergence one_pos hf_conv hf_bot hf_dom
      hg_conv (VariationalAnalysis.charIndicator_ne_bot _) hg_dom htraj hsad
  have h_stepX0 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      stepX u v 0 = min 1 ((u 0 - v 0) / 3) := fun u v ↦ by simp [stepX]
  have h_stepZ0 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      stepZ u v 0 = max 1 (u 0 + v 0) := fun u v ↦ by simp [stepZ]
  have h_stepZ1 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      stepZ u v 1 = u 1 + v 1 := fun u v ↦ by simp [stepZ]
  have hstate : ∀ m : ℕ, (state (m + 1)).1 0 = 1 ∧
      (state (m + 1)).2 0 = -2 + (2 / 3 : ℝ) ^ m ∧ (state (m + 1)).2 1 = 0 := by
    intro m
    induction m with
    | zero =>
      simp [state, stepZ, stepX, e₁]
      norm_num
    | succ k ih =>
      obtain ⟨hz0_k, hlam0_k, hlam1_k⟩ := ih
      change (let p := state (k + 1);
          let xn := stepX p.1 p.2; let zn := stepZ xn p.2; (zn, p.2 + (xn - zn))).1 0 = 1 ∧
        (let p := state (k + 1);
          let xn := stepX p.1 p.2; let zn := stepZ xn p.2; (zn, p.2 + (xn - zn))).2 0 =
          -2 + (2 / 3 : ℝ) ^ (k + 1) ∧
        (let p := state (k + 1);
          let xn := stepX p.1 p.2; let zn := stepZ xn p.2; (zn, p.2 + (xn - zn))).2 1 = 0
      dsimp only
      have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ k := by positivity
      have hpow_le : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hx0 : stepX (state (k + 1)).1 (state (k + 1)).2 0 =
          (1 - (-2 + (2 / 3 : ℝ) ^ k)) / 3 := by
        rw [h_stepX0, hz0_k, hlam0_k]
        exact min_eq_right (by linarith)
      have hz_next0 : stepZ (stepX (state (k + 1)).1 (state (k + 1)).2)
          (state (k + 1)).2 0 = 1 := by
        rw [h_stepZ0, hx0, hlam0_k]
        exact max_eq_left (by linarith)
      refine ⟨hz_next0, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.sub_apply, hx0, hz_next0, hlam0_k, pow_succ']
        ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, h_stepZ1, hlam1_k]
        ring
  have hlam_lim : Filter.Tendsto lam Filter.atTop (nhds ((-2 : ℝ) • e₀)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun m : ℕ ↦ ‖lam (m + 1) - (-2 : ℝ) • e₀‖) =
        fun m ↦ (2 / 3 : ℝ) ^ m := by
      funext m
      have hsq : ‖lam (m + 1) - (-2 : ℝ) • e₀‖ ^ 2 = ((2 / 3 : ℝ) ^ m) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        have h0 : lam (m + 1) 0 = -2 + (2 / 3 : ℝ) ^ m := (hstate m).2.1
        have h1 : lam (m + 1) 1 = 0 := (hstate m).2.2
        rw [h0, h1, he₀_0, he₀_1]
        ring
      have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ m := by positivity
      calc ‖lam (m + 1) - (-2 : ℝ) • e₀‖
          = √(‖lam (m + 1) - (-2 : ℝ) • e₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = √(((2 / 3 : ℝ) ^ m) ^ 2) := by rw [hsq]
        _ = (2 / 3 : ℝ) ^ m := Real.sqrt_sq hpow_nn
    rw [hnorm_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmem_k : ∀ k : ℕ, x (k + 1) ∈ S₁ ∧ z (k + 1) ∈ S₂ := fun k ↦ by
    obtain ⟨hxk, hzk⟩ := hdom_k k
    refine ⟨?_, ?_⟩
    · by_contra hxnot; apply hxk; exact hf_notMem hxnot
    · by_contra hznot
      apply hzk
      dsimp only [g]
      rw [VariationalAnalysis.charIndicator_of_notMem hznot]
  have hf_e0 : (f e₀).toReal = 1 := by
    rw [hf_mem he₀_mem1, he₀_norm, one_pow, EReal.toReal_coe]
  have hg_e0 : (g e₀).toReal = 0 := by
    dsimp only [g]; rw [VariationalAnalysis.charIndicator_of_mem he₀_mem2, EReal.toReal_zero]
  have hr' : Filter.Tendsto (fun k ↦ x k - z k) Filter.atTop (nhds 0) := by
    simpa [A, B, ← sub_eq_add_neg] using hr
  have hd' : Filter.Tendsto (fun k ↦ z (k + 1) - z k) Filter.atTop (nhds 0) := by
    simpa [B] using hd.neg
  have hobj' : Filter.Tendsto (fun k ↦ (f (x k)).toReal + (g (z k)).toReal)
      Filter.atTop (nhds 1) := by
    simpa [hf_e0, hg_e0] using hobj
  exact ⟨x, z, lam, hz0, hlam0, hz1_ne, htraj, hr', hd', hmem_k, hobj', hlam_lim⟩

end ExtWitness

end

end ADMM
