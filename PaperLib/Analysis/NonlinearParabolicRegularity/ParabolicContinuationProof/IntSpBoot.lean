module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.InteriorStep

import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Interior Spatial Bootstrap for `C^{2, 1/2}` Nonlinear Parabolic Solutions

Provides the all-order interior spatial regularity bootstrap for solutions
`v : ℕ → ParabolicC2HolderSpace (1 / 2)` to autonomous smooth uniformly parabolic PDEs
via triangular-box induction on `(m, k)` and diagonal patching onto
`closedBall x₀ (r₀ / 2) × [0, τ)`.

## Main declarations

* `TauCeti.PDE.interior_spatial_bootstrap`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE (interior_diffQuot_base)

/-! ### Section 1: Hadamard difference-quotient helpers for `HolderSpace (1 / 2)` -/

section InteriorMain

variable {n : ℕ}

/-- **All-order interior spatial regularity bootstrap**:
Given `v : ℕ → ParabolicC2HolderSpace (1 / 2)` solving `∂_t (v 0) = F_ext (bootJetOf (v 0))`
on `ball x₀ r₀ × [0, τ]` with `v (k + 1) = ∂_t (v k)`, `bootJetOf (v 0) ∈ K_tube`, and
`C^∞` initial slices at `t = 0`, shows that `v 0` is `C^∞` on `ball x₀ (r₀ / 2) × (0, τ)` and
every `iteratedFDeriv ℝ m (uncurry u)` extends continuously to `closedBall x₀ (r₀ / 2) × [0, τ)`. -/
theorem interior_spatial_bootstrap
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hv_mem : ∀ x ∈ ball x₀ r₀, ∀ t : Icc (0 : ℝ) τ, bootJetOf (v 0) x t ∈ K_tube)
    (hv_pde : ∀ x ∈ ball x₀ r₀, ∀ t : Icc (0 : ℝ) τ,
      timeDerivL (v 0) (slabMk x t) = F_ext (bootJetOf (v 0) x t))
    (hv_succ : ∀ k : ℕ, ∀ x ∈ ball x₀ r₀, ∀ t : Icc (0 : ℝ) τ,
      v (k + 1) (slabMk x t) = timeDerivL (v k) (slabMk x t))
    (hv_init : ∀ k : ℕ, ∀ x ∈ ball x₀ r₀,
      ContDiffAt ℝ ∞ (fun y ↦ v k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) x) :
    ∃ D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
        ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ,
      (∀ m, ContinuousOn (D m) (closedBall x₀ (r₀ / 2) ×ˢ Ico (0 : ℝ) τ)) ∧
      ContDiffOn ℝ ∞
        (uncurry (fun x t ↦ v 0 (slabMk x (projIcc 0 τ hτ.le t))))
        (ball x₀ (r₀ / 2) ×ˢ Ioo (0 : ℝ) τ) ∧
      (∀ m, ∀ z ∈ ball x₀ (r₀ / 2) ×ˢ Ioo (0 : ℝ) τ,
        D m z = iteratedFDeriv ℝ m
          (uncurry (fun x t ↦ v 0 (slabMk x (projIcc 0 τ hτ.le t)))) z) ∧
      (∀ x ∈ closedBall x₀ (r₀ / 2), ∀ t : Ico (0 : ℝ) τ,
        D 0 (x, t.val) ![] = v 0 (slabMk x ⟨t.val, Ico_subset_Icc_self t.property⟩)) := by
  let rad : ℕ → ℝ := fun s ↦ r₀ * (1 / 2 + 1 / ((2 : ℝ) ^ (s + 2)))
  have hrad_pos : ∀ s, 0 < rad s := fun s ↦ by dsimp only [rad]; positivity
  have hrad_half : ∀ s, r₀ / 2 < rad s := fun s ↦ by
    dsimp only [rad]
    have hpow : (0 : ℝ) < 1 / (2 : ℝ) ^ (s + 2) := by positivity
    nlinarith
  have hrad_lt_r0 : ∀ s, rad s < r₀ := fun s ↦ by
    dsimp only [rad]
    have hpow : (1 : ℝ) / (2 : ℝ) ^ (s + 2) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (s + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (s + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by norm_num) h4
    nlinarith
  have hrad_anti : ∀ s₁ s₂, s₁ < s₂ → rad s₂ < rad s₁ := fun s₁ s₂ hlt ↦ by
    dsimp only [rad]
    have hpow : (2 : ℝ) ^ (s₁ + 2) < (2 : ℝ) ^ (s₂ + 2) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hinv : (1 : ℝ) / (2 : ℝ) ^ (s₂ + 2) < 1 / (2 : ℝ) ^ (s₁ + 2) :=
      one_div_lt_one_div_of_lt (by positivity) hpow
    nlinarith
  have hrad_mono : ∀ s₁ s₂, s₁ ≤ s₂ → rad s₂ ≤ rad s₁ := fun s₁ s₂ hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hrad_anti _ _ hlt).le
  let boxProp : ∀ (M : ℕ) (m : ℕ),
      (List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) →
      Prop := fun M m W ↦
    (∀ k, W [] k = v k) ∧
    (∀ (i : Fin n) L, (i :: L).length ≤ m → ∀ k ≤ 2 * M - (i :: L).length,
      ∀ x ∈ ball x₀ (rad ((i :: L).length * (2 * M + 1) + k)), ∀ t : Icc (0 : ℝ) τ,
        W (i :: L) k (slabMk x t) =
          spatialFDerivL (W L k) (slabMk x t) (EuclideanSpace.single i 1)) ∧
    (∀ L, L.length ≤ m → ∀ k < 2 * M - L.length,
      ∀ x ∈ ball x₀ (rad (L.length * (2 * M + 1) + (k + 1))), ∀ t : Icc (0 : ℝ) τ,
        W L (k + 1) (slabMk x t) = timeDerivL (W L k) (slabMk x t)) ∧
    (∀ L, L.length ≤ m → ∀ k ≤ 2 * M - L.length,
      ∀ x ∈ ball x₀ (rad (L.length * (2 * M + 1) + k)),
        ContDiffAt ℝ ∞ (fun y ↦ W L k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) x)
  have hbox_ex : ∀ M : ℕ, 1 ≤ M → ∀ m ≤ M,
      ∃ W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        boxProp M m W := by
    intro M hM m hm
    induction m with
    | zero =>
      refine ⟨fun L k ↦ v k, fun _ ↦ rfl, fun i L hlen ↦ by simp at hlen, ?_, ?_⟩
      · intro L hlen k _ x hx t
        rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
        exact hv_succ k x (ball_subset_ball (hrad_lt_r0 _).le hx) t
      · intro L hlen k _ x hx
        rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
        exact hv_init k x (ball_subset_ball (hrad_lt_r0 _).le hx)
    | succ m ih =>
      obtain ⟨W_prev, hW0, hWdx, hWdt, hWinit⟩ := ih (Nat.le_of_succ_le hm)
      have hstep_k : ∀ K : ℕ, K ≤ 2 * M - (m + 1) →
          ∃ W : List (Fin n) → ℕ →
              ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ L k, L.length ≤ m → W L k = W_prev L k) ∧
            (∀ (i : Fin n) L, (i :: L).length ≤ m + 1 → ∀ k,
              ((i :: L).length ≤ m → k ≤ 2 * M - (i :: L).length) →
              ((i :: L).length = m + 1 → k ≤ K) →
              ∀ x ∈ ball x₀ (rad ((i :: L).length * (2 * M + 1) + k)), ∀ t : Icc (0 : ℝ) τ,
                W (i :: L) k (slabMk x t) =
                  spatialFDerivL (W L k) (slabMk x t) (EuclideanSpace.single i 1)) ∧
            (∀ L, L.length ≤ m + 1 → ∀ k,
              (L.length ≤ m → k < 2 * M - L.length) →
              (L.length = m + 1 → k < K) →
              ∀ x ∈ ball x₀ (rad (L.length * (2 * M + 1) + (k + 1))), ∀ t : Icc (0 : ℝ) τ,
                W L (k + 1) (slabMk x t) = timeDerivL (W L k) (slabMk x t)) ∧
            (∀ L, L.length ≤ m + 1 → ∀ k,
              (L.length ≤ m → k ≤ 2 * M - L.length) →
              (L.length = m + 1 → k ≤ K) →
              ∀ x ∈ ball x₀ (rad (L.length * (2 * M + 1) + k)),
                ContDiffAt ℝ ∞ (fun y ↦ W L k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) x) := by
        intro K
        induction K with
        | zero =>
          intro hK
          let r_in := rad ((m + 1) * (2 * M + 1))
          let r_hi := rad (m * (2 * M + 1) + 1)
          have hr_lt : r_in < r_hi := hrad_anti _ _ (by
            rw [Nat.add_mul, one_mul]; omega)
          let r_out := (r_in + r_hi) / 2
          have hbuild : ∀ (s : Fin n) (L : List (Fin n)), L.length = m →
              ∃ w_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
                ∀ x ∈ closedBall x₀ r_in, ∀ t : Icc (0 : ℝ) τ,
                  w_s (slabMk x t) =
                    spatialFDerivL (W_prev L 0) (slabMk x t) (EuclideanSpace.single s 1) := by
            intro s L hL
            by_cases hm0 : m = 0
            · subst hm0
              rw [List.length_eq_zero_iff] at hL; subst hL
              refine interior_diffQuot_base (r_in := r_in) (r_out := r_out) (r_hi := r_hi)
                hF_cd hF_cs hlam₁ hLam₁ hδ_par hpar_thick hτ
                (hrad_pos _) (by dsimp only [r_out]; linarith) (by dsimp only [r_out]; linarith)
                (W_prev [] 0) (W_prev [] 1)
                (fun x hx t ↦ by
                  rw [hW0 1, hW0 0]
                  exact hv_succ 0 x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
                (fun x hx t ↦ by
                  rw [hW0 1, hW0 0, hv_succ 0 x (ball_subset_ball (hrad_lt_r0 _).le hx) t]
                  exact hv_pde x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
                (fun x hx t ↦ by
                  rw [hW0 0]; exact hv_mem x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
                (fun x hx ↦ by
                  rw [hW0 0]; exact hv_init 0 x (ball_subset_ball (hrad_lt_r0 _).le hx))
                s
            · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
              refine interior_diffQuot_step (r_in := r_in) (r_out := r_out) (r_hi := r_hi)
                hF_cd hF_cs hlam₁ hLam₁ hK_par hτ
                (hrad_pos _) (by dsimp only [r_out]; linarith) (by dsimp only [r_out]; linarith)
                W_prev (fun L' k' ↦ W_prev L' (k' + 1)) 0 L (fun _ ↦ by omega)
                (fun x hx t ↦ hWdt L (by omega) 0 (by omega) x
                  (by rw [hL]; exact hx) t)
                (fun x hx t ↦ ?_)
                (fun x hx t ↦ by
                  rw [hW0 0]; exact hv_mem x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
                (fun x hx ↦ hWinit L (by omega) 0 (by omega) x
                  (ball_subset_ball (hrad_mono _ _ (by rw [hL]; omega)) hx))
                (fun p x hx t ↦ hWdx p [] (by simp; omega) 0 (by simp) x
                  (ball_subset_ball (hrad_mono _ _ (by
                    simp only [List.length_singleton, one_mul]
                    have hmul : 1 * (2 * M + 1) ≤ m * (2 * M + 1) :=
                      Nat.mul_le_mul_right _ hm_pos
                    omega)) hx) t)
                (fun l σ j p x hx t ↦ Fin.elim0 j)
                (fun l σ p x hx t ↦ hWdx p (List.ofFn σ) (by simp; omega) 0 (by simp) x
                  (ball_subset_ball (hrad_mono _ _ (by
                    simp only [List.length_cons, List.length_ofFn]
                    have hl_lt : l.val < m := hL ▸ l.isLt
                    have h1 : (l.val + 1) * (2 * M + 1) ≤ m * (2 * M + 1) :=
                      Nat.mul_le_mul_right _ hl_lt
                    omega)) hx) t) s
              have hpde_grid := lowerPDEForcing_eq_on_open isOpen_ball hF_cd
                W_prev (M := m) (K := 0)
                (fun L' hL' j hjL x hx t ↦ by
                  have hj_lt : j < 2 * M - L'.length := by omega
                  refine hWdt L' hL' j hj_lt x
                    (ball_subset_ball (hrad_mono _ _ ?_) hx) t
                  by_cases hL'eq : L'.length = m
                  · have hj0 : j = 0 := by omega
                    rw [hL'eq, hj0]
                  · have h1 : (L'.length + 1) * (2 * M + 1) ≤ m * (2 * M + 1) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have hj_bd : j + 1 ≤ 2 * M + 1 := by omega
                    omega)
                (fun L' hL' j hjL p x hx t ↦ by
                  have hp_len : (p :: L').length ≤ m := by simp; omega
                  have hj_bd : j ≤ 2 * M - (p :: L').length := by simp; omega
                  refine hWdx p L' hp_len j hj_bd x
                    (ball_subset_ball (hrad_mono _ _ ?_) hx) t
                  simp only [List.length_cons]
                  by_cases hL'eq : L'.length + 1 = m
                  · have hj1 : j ≤ 1 := by omega
                    rw [hL'eq]; omega
                  · have h1 : (L'.length + 2) * (2 * M + 1) ≤ m * (2 * M + 1) :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h2 : (L'.length + 2) * (2 * M + 1) =
                        (L'.length + 1) * (2 * M + 1) + (2 * M + 1) := by
                      rw [show L'.length + 2 = (L'.length + 1) + 1 by omega, Nat.add_mul, one_mul]
                    have hj_bd2 : j ≤ 2 * M + 1 := by omega
                    omega)
                (fun x hx t ↦ by
                  rw [hW0 1, hW0 0, hv_succ 0 x (ball_subset_ball (hrad_lt_r0 _).le hx) t]
                  exact hv_pde x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
                L hL.le 0 (le_refl 0) (fun _ ↦ by omega) x hx t
              exact hpde_grid
          choose W_new hW_new using fun (p : Fin n × {L : List (Fin n) // L.length = m}) ↦
            hbuild p.1 p.2.val p.2.property
          let W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
              (EuclideanSpace ℝ (Fin n)) ℝ hτ := fun L k ↦
            if hL : L.length = m + 1 then
              if k = 0 then
                match L with
                | s :: L' => W_new ⟨s, ⟨L', by
                    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL; exact hL⟩⟩
                | [] => W_prev L k
              else W_prev L k
            else W_prev L k
          refine ⟨W, fun L k hL ↦ by
              simp only [W, show L.length ≠ m + 1 by omega, ↓reduceDIte],
            ?_, ?_, ?_⟩
          · intro i L hlen k h1 h2 x hx t
            by_cases hmL : (i :: L).length ≤ m
            · have hL_ne : (i :: L).length ≠ m + 1 := by omega
              have hL_ne' : L.length ≠ m + 1 := by simp only [List.length_cons] at hmL; omega
              simp only [W, hL_ne, ↓reduceDIte, hL_ne']
              exact hWdx i L hmL k (h1 hmL) x hx t
            · have heq_m1 : (i :: L).length = m + 1 := by omega
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero (h2 heq_m1)
              subst hk0
              have hL_m : L.length = m := by
                simp only [List.length_cons, Nat.add_right_cancel_iff] at heq_m1; exact heq_m1
              have hL_ne' : L.length ≠ m + 1 := by omega
              simp only [W, heq_m1, ↓reduceDIte, ↓reduceIte, hL_ne']
              exact hW_new ⟨i, ⟨L, hL_m⟩⟩ x
                (ball_subset_closedBall (by simpa [r_in, heq_m1] using hx)) t
          · intro L hlen k h1 h2 x hx t
            have hLm : L.length ≤ m := by
              by_contra hlt; push Not at hlt
              have := h2 (by omega); omega
            have hL_ne : L.length ≠ m + 1 := by omega
            simp only [W, hL_ne, ↓reduceDIte]
            exact hWdt L hLm k (h1 hLm) x hx t
          · intro L hlen k h1 h2 x hx
            by_cases hmL : L.length ≤ m
            · simp only [W, show L.length ≠ m + 1 by omega, ↓reduceDIte]
              exact hWinit L hmL k (h1 hmL) x hx
            · have heq_m1 : L.length = m + 1 := by omega
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero (h2 heq_m1)
              subst hk0
              rcases L with _ | ⟨s, L'⟩
              · simp at heq_m1
              · have hL' : L'.length = m := by simp at heq_m1; omega
                have hx_in : x ∈ ball x₀ r_in := by simpa [r_in, heq_m1] using hx
                have hev : (fun y ↦ W (s :: L') 0 (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) =ᶠ[𝓝 x]
                    fun y ↦ spatialFDerivL (W_prev L' 0)
                      (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) (EuclideanSpace.single s 1) := by
                  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_in) fun y hy ↦ ?_
                  simp only [W, heq_m1, ↓reduceDIte, ↓reduceIte]
                  exact hW_new ⟨s, ⟨L', hL'⟩⟩ y (ball_subset_closedBall hy) _
                have hcd_df : ContDiffAt ℝ ∞ (fun y ↦
                    fderiv ℝ (fun z ↦ W_prev L' 0 (slabMk z ⟨0, left_mem_Icc.mpr hτ.le⟩)) y
                      (EuclideanSpace.single s 1)) x := by
                  have hx_prev : x ∈ ball x₀ (rad (L'.length * (2 * M + 1) + 0)) :=
                    ball_subset_ball (hrad_mono _ _ (by
                      simp only [hL', Nat.add_mul, one_mul]; omega)) hx_in
                  exact ((hWinit L' (by omega) 0 (by omega) x hx_prev).fderiv_right
                    (m := ∞) (by simp)).clm_apply contDiffAt_const
                have hcd_sf : ContDiffAt ℝ ∞ (fun y ↦
                    spatialFDerivL (W_prev L' 0) (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)
                      (EuclideanSpace.single s 1)) x := by
                  refine hcd_df.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
                  dsimp only
                  rw [← ((W_prev L' 0).hasSpatialFDerivAt ⟨0, left_mem_Icc.mpr hτ.le⟩ y).fderiv]
                exact hcd_sf.congr_of_eventuallyEq hev
        | succ K ihK =>
          intro hK
          obtain ⟨W_k, hWk_prev, hWk_dx, hWk_dt, hWk_init⟩ := ihK (Nat.le_of_succ_le hK)
          let r_in := rad ((m + 1) * (2 * M + 1) + (K + 1))
          let r_hi := rad ((m + 1) * (2 * M + 1) + K)
          have hr_lt : r_in < r_hi := hrad_anti _ _ (by omega)
          let r_out := (r_in + r_hi) / 2
          have hbuild : ∀ (s : Fin n) (L : List (Fin n)), L.length = m →
              ∃ w_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
                ∀ x ∈ closedBall x₀ r_in, ∀ t : Icc (0 : ℝ) τ,
                  w_s (slabMk x t) =
                    spatialFDerivL (W_k L (K + 1)) (slabMk x t) (EuclideanSpace.single s 1) := by
            intro s L hL
            refine interior_diffQuot_step (r_in := r_in) (r_out := r_out) (r_hi := r_hi)
              hF_cd hF_cs hlam₁ hLam₁ hK_par hτ
              (hrad_pos _) (by dsimp only [r_out]; linarith) (by dsimp only [r_out]; linarith)
              W_k (fun L' k' ↦ W_k L' (k' + 1)) (K + 1) L (fun _ ↦ by omega)
              (fun x hx t ↦ hWk_dt L (by omega) (K + 1) (fun _ ↦ by omega)
                (fun heq ↦ by omega) x
                (ball_subset_ball (hrad_mono _ _ (by
                  rw [hL, Nat.add_mul, one_mul]
                  have : 1 ≤ M := hM
                  omega)) hx) t)
              (fun x hx t ↦ ?_)
              (fun x hx t ↦ by
                rw [hWk_prev [] 0 (Nat.zero_le _), hW0 0]
                exact hv_mem x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
              (fun x hx ↦ hWk_init L (by omega) (K + 1) (fun _ ↦ by omega) (fun heq ↦ by omega) x
                (ball_subset_ball (hrad_mono _ _ (by
                  rw [hL, Nat.add_mul, one_mul]
                  have : 1 ≤ M := hM
                  omega)) hx))
              (fun p x hx t ↦ hWk_dx p [] (by simp) 0 (by simp)
                (by simp) x (ball_subset_ball (hrad_mono _ _ (by
                  simp only [List.length_singleton, one_mul]
                  have hmul : 1 * (2 * M + 1) ≤ (m + 1) * (2 * M + 1) :=
                    Nat.mul_le_mul_right _ (Nat.succ_pos m)
                  omega)) hx) t)
              (fun l σ j p x hx t ↦ hWk_dx p (List.ofFn σ) (by simp; omega) j.val
                (fun _ ↦ by simp; omega) (fun _ ↦ by omega) x
                (ball_subset_ball (hrad_mono _ _ (by
                  simp only [List.length_cons, List.length_ofFn]
                  have hl_le : l.val ≤ m := Nat.lt_succ_iff.mp (hL ▸ l.isLt)
                  have hj_le : j.val ≤ K := Nat.lt_succ_iff.mp j.isLt
                  have h1 : (l.val + 1) * (2 * M + 1) ≤ (m + 1) * (2 * M + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
                  omega)) hx) t)
              (fun l σ p x hx t ↦ hWk_dx p (List.ofFn σ) (by simp; omega) (K + 1)
                (fun _ ↦ by omega) (fun heq ↦ by simp at heq; omega) x
                (ball_subset_ball (hrad_mono _ _ (by
                  simp only [List.length_cons, List.length_ofFn]
                  have hl_lt : l.val < m := hL ▸ l.isLt
                  have h1 : (l.val + 1) * (2 * M + 1) ≤ m * (2 * M + 1) :=
                    Nat.mul_le_mul_right _ hl_lt
                  have h2 : m * (2 * M + 1) + (2 * M + 1) = (m + 1) * (2 * M + 1) := by
                    rw [Nat.add_mul, one_mul]
                  have h3 : K + 1 ≤ (2 * M + 1) + K := by omega
                  calc (l.val + 1) * (2 * M + 1) + (K + 1)
                      ≤ m * (2 * M + 1) + (2 * M + 1 + K) := Nat.add_le_add h1 h3
                    _ = (m + 1) * (2 * M + 1) + K := by rw [← Nat.add_assoc, h2])) hx) t) s
            exact lowerPDEForcing_eq_on_open isOpen_ball hF_cd W_k (M := m) (K := K + 1)
              (fun L' hL' j hjL x hx t ↦ by
                have hj_lt : j < 2 * M - L'.length := by omega
                refine hWk_dt L' (by omega) j (fun _ ↦ hj_lt) (fun heq ↦ by omega) x
                  (ball_subset_ball (hrad_mono _ _ ?_) hx) t
                have h1 : L'.length * (2 * M + 1) ≤ m * (2 * M + 1) :=
                  Nat.mul_le_mul_right _ hL'
                have hj_bd : j + 1 ≤ (2 * M + 1) + K := by omega
                rw [Nat.add_mul, one_mul]; omega)
              (fun L' hL' j hjL p x hx t ↦ by
                have hp_len : (p :: L').length ≤ m + 1 := by simp; omega
                have hj_1 : (p :: L').length ≤ m → j ≤ 2 * M - (p :: L').length := by
                  simp only [List.length_cons, Order.add_one_le_iff]; intro _; omega
                have hj_2 : (p :: L').length = m + 1 → j ≤ K := by
                  simp only [List.length_cons, Nat.add_right_cancel_iff]; intro heq; omega
                refine hWk_dx p L' hp_len j hj_1 hj_2 x
                  (ball_subset_ball (hrad_mono _ _ ?_) hx) t
                simp only [List.length_cons]
                have h1 : (L'.length + 1) * (2 * M + 1) ≤ m * (2 * M + 1) :=
                  Nat.mul_le_mul_right _ hL'
                have h2 : m * (2 * M + 1) + (2 * M + 1) = (m + 1) * (2 * M + 1) := by
                  rw [Nat.add_mul, one_mul]
                have hj_bd : j ≤ 2 * M + 1 + K := by omega
                calc (L'.length + 1) * (2 * M + 1) + j
                    ≤ m * (2 * M + 1) + (2 * M + 1 + K) := Nat.add_le_add h1 hj_bd
                  _ = (m + 1) * (2 * M + 1) + K := by rw [← Nat.add_assoc, h2])
              (fun x hx t ↦ by
                rw [hWk_prev [] 1 (Nat.zero_le _), hWk_prev [] 0 (Nat.zero_le _),
                  hW0 1, hW0 0, hv_succ 0 x (ball_subset_ball (hrad_lt_r0 _).le hx) t]
                exact hv_pde x (ball_subset_ball (hrad_lt_r0 _).le hx) t)
              L hL.le (K + 1) (le_refl _) (fun _ ↦ by omega) x hx t
          choose W_new hW_new using fun (p : Fin n × {L : List (Fin n) // L.length = m}) ↦
            hbuild p.1 p.2.val p.2.property
          let W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
              (EuclideanSpace ℝ (Fin n)) ℝ hτ := fun L k ↦
            if hL : L.length = m + 1 then
              if k = K + 1 then
                match L with
                | s :: L' => W_new ⟨s, ⟨L', by
                    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL; exact hL⟩⟩
                | [] => W_k L k
              else W_k L k
            else W_k L k
          refine ⟨W, fun L k hL ↦ by
              simp only [W, show L.length ≠ m + 1 by omega, ↓reduceDIte]
              exact hWk_prev L k hL,
            ?_, ?_, ?_⟩
          · intro i L hlen k h1 h2 x hx t
            by_cases hmL : (i :: L).length ≤ m
            · simp only [W, show (i :: L).length ≠ m + 1 by omega, ↓reduceDIte]
              have hL_ne' : L.length ≠ m + 1 := by simp at hmL; omega
              simp only [hL_ne', ↓reduceDIte]
              exact hWk_dx i L hlen k h1 (fun heq ↦ by omega) x hx t
            · have heq_m1 : (i :: L).length = m + 1 := by omega
              have hL_m : L.length = m := by simp at heq_m1; omega
              have hk_le := h2 heq_m1
              by_cases hk_eq : k = K + 1
              · subst hk_eq
                simp only [W, heq_m1, ↓reduceDIte, ↓reduceIte, show L.length ≠ m + 1 by omega]
                exact hW_new ⟨i, ⟨L, hL_m⟩⟩ x
                  (ball_subset_closedBall (by simpa [r_in, heq_m1] using hx)) t
              · simp only [W, heq_m1, ↓reduceDIte, hk_eq, ↓reduceIte,
                  show L.length ≠ m + 1 by omega]
                exact hWk_dx i L hlen k h1 (fun _ ↦ by omega) x hx t
          · intro L hlen k h1 h2 x hx t
            by_cases hmL : L.length ≤ m
            · simp only [W, show L.length ≠ m + 1 by omega, ↓reduceDIte]
              exact hWk_dt L hlen k h1 (fun heq ↦ by omega) x hx t
            · have heq_m1 : L.length = m + 1 := by omega
              rcases L with _ | ⟨s, L'⟩
              · simp at heq_m1
              · have hL' : L'.length = m := by simp at heq_m1; omega
                have hk_lt := h2 heq_m1
                by_cases hk_eq : k = K
                · have hdx1 : ∀ y ∈ ball x₀ (rad ((m + 1) * (2 * M + 1) + (K + 1))),
                      ∀ s' : Icc (0 : ℝ) τ,
                        W (s :: L') (K + 1) (slabMk y s') =
                          spatialFDerivL (W_k L' (K + 1)) (slabMk y s')
                            (EuclideanSpace.single s 1) := fun y hy s' ↦ by
                    simp only [W, heq_m1, ↓reduceDIte, ↓reduceIte]
                    exact hW_new ⟨s, ⟨L', hL'⟩⟩ y (ball_subset_closedBall hy) s'
                  have hdx0 : ∀ y ∈ ball x₀ (rad ((m + 1) * (2 * M + 1) + (K + 1))),
                      ∀ s' : Icc (0 : ℝ) τ,
                        W (s :: L') K (slabMk y s') =
                          spatialFDerivL (W_k L' K) (slabMk y s') (EuclideanSpace.single s 1) :=
                    fun y hy s' ↦ by
                    have hk_ne : K ≠ K + 1 := by omega
                    simp only [W, heq_m1, ↓reduceDIte, hk_ne, ↓reduceIte]
                    exact hWk_dx s L' hlen K (fun _ ↦ by omega) (fun _ ↦ by omega) y
                      (ball_subset_ball (hrad_anti _ _ (by rw [heq_m1]; omega)).le hy) s'
                  have hdt' : ∀ y ∈ ball x₀ (rad ((m + 1) * (2 * M + 1) + (K + 1))),
                      ∀ s' : Icc (0 : ℝ) τ,
                        W_k L' (K + 1) (slabMk y s') = timeDerivL (W_k L' K) (slabMk y s') :=
                    fun y hy s' ↦ hWk_dt L' (by omega) K (fun _ ↦ by omega)
                      (fun heq ↦ by omega) y
                      (ball_subset_ball (hrad_anti _ _ (by
                        rw [hL', Nat.add_mul, one_mul]; omega)).le hy) s'
                  have hcomm := timeDeriv_jet_comm_open isOpen_ball hdt'
                    x (by simpa [heq_m1, hk_eq] using hx) t
                  have hev_t : timeExtension hτ.le (valueL (W (s :: L') K)) x =
                      fun r ↦ timeExtension hτ.le (spatialFDerivL (W_k L' K)) x r
                        (EuclideanSpace.single s 1) := funext fun r ↦ by
                    rw [timeExtension_def, timeExtension_def]
                    dsimp only
                    rw [valueL_apply, hdx0 x (by simpa [heq_m1, hk_eq] using hx)]
                  have hd_L : HasDerivWithinAt
                      (fun r ↦ timeExtension hτ.le (spatialFDerivL (W_k L' K)) x r
                        (EuclideanSpace.single s 1))
                      (timeDerivL (W (s :: L') K) (slabMk x t)) (Icc 0 τ) t.val :=
                    ((W (s :: L') K).hasTimeDerivWithinAt x t).congr_of_eventuallyEq
                      (Eventually.of_forall (congrFun hev_t.symm)) (congrFun hev_t.symm t.val)
                  have hd_R : HasDerivWithinAt
                      (fun r ↦ timeExtension hτ.le (spatialFDerivL (W_k L' K)) x r
                        (EuclideanSpace.single s 1))
                      (spatialFDerivL (W_k L' (K + 1)) (slabMk x t) (EuclideanSpace.single s 1))
                      (Icc 0 τ) t.val := by
                    simpa [Function.comp_def] using
                      ((ContinuousLinearMap.apply ℝ ℝ
                        (EuclideanSpace.single s 1)).hasFDerivAt.comp_hasDerivWithinAt t.val
                        hcomm.2.1)
                  rw [hk_eq, hdx1 x (by simpa [heq_m1, hk_eq] using hx) t]
                  exact (uniqueDiffOn_Icc hτ _ t.property).eq_deriv (Icc 0 τ) hd_R hd_L
                · have hk_ne : k ≠ K + 1 := by omega
                  have hk1_ne : k + 1 ≠ K + 1 := by omega
                  simp only [W, heq_m1, ↓reduceDIte, hk_ne, hk1_ne, ↓reduceIte]
                  exact hWk_dt (s :: L') hlen k h1 (fun _ ↦ by omega) x hx t
          · intro L hlen k h1 h2 x hx
            by_cases hmL : L.length ≤ m
            · simp only [W, show L.length ≠ m + 1 by omega, ↓reduceDIte]
              exact hWk_init L hlen k h1 (fun heq ↦ by omega) x hx
            · have heq_m1 : L.length = m + 1 := by omega
              rcases L with _ | ⟨s, L'⟩
              · simp at heq_m1
              · have hL' : L'.length = m := by simp at heq_m1; omega
                by_cases hk_eq : k = K + 1
                · subst hk_eq
                  have hev : (fun y ↦ W (s :: L') (K + 1)
                        (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) =ᶠ[𝓝 x]
                      fun y ↦ spatialFDerivL (W_k L' (K + 1))
                        (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) (EuclideanSpace.single s 1) := by
                    have hx_in : x ∈ ball x₀ r_in := by simpa [r_in, heq_m1] using hx
                    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_in) fun y hy ↦ ?_
                    simp only [W, heq_m1, ↓reduceDIte, ↓reduceIte]
                    exact hW_new ⟨s, ⟨L', hL'⟩⟩ y (ball_subset_closedBall hy) _
                  have hcd_df : ContDiffAt ℝ ∞ (fun y ↦
                      fderiv ℝ (fun z ↦ W_k L' (K + 1) (slabMk z ⟨0, left_mem_Icc.mpr hτ.le⟩)) y
                        (EuclideanSpace.single s 1)) x := by
                    have hx_prev : x ∈ ball x₀ (rad (L'.length * (2 * M + 1) + (K + 1))) :=
                      ball_subset_ball (hrad_anti _ _ (by
                        rw [hL', heq_m1, Nat.add_mul, one_mul]; omega)).le hx
                    exact ((hWk_init L' (by omega) (K + 1) (fun _ ↦ by omega)
                      (fun heq ↦ by omega) x hx_prev).fderiv_right
                      (m := ∞) (by simp)).clm_apply contDiffAt_const
                  have hcd_sf : ContDiffAt ℝ ∞ (fun y ↦
                      spatialFDerivL (W_k L' (K + 1)) (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)
                        (EuclideanSpace.single s 1)) x :=
                    hcd_df.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
                      dsimp only
                      rw [← ((W_k L' (K + 1)).hasSpatialFDerivAt
                        ⟨0, left_mem_Icc.mpr hτ.le⟩ y).fderiv])
                  exact hcd_sf.congr_of_eventuallyEq hev
                · simp only [W, heq_m1, ↓reduceDIte, hk_eq, ↓reduceIte]
                  exact hWk_init (s :: L') hlen k h1 (fun _ ↦ by omega) x hx
      obtain ⟨W_fin, hWfin_prev, hWfin_dx, hWfin_dt, hWfin_init⟩ :=
        hstep_k (2 * M - (m + 1)) (le_refl _)
      refine ⟨W_fin, fun k ↦ (hWfin_prev [] k (Nat.zero_le _)).trans (hW0 k), ?_, ?_, ?_⟩
      · intro i L hlen k hk x hx t
        exact hWfin_dx i L hlen k (fun _ ↦ by omega) (fun _ ↦ by omega) x hx t
      · intro L hlen k hk x hx t
        exact hWfin_dt L hlen k (fun _ ↦ by omega) (fun _ ↦ by omega) x hx t
      · intro L hlen k hk x hx
        exact hWfin_init L hlen k (fun _ ↦ by omega) (fun _ ↦ by omega) x hx
  -- Choose `W_M` for each `M ≥ 1` and assemble `W_diag L k` on `closedBall x₀ (r₀ / 2) × [0, τ)`:
  choose W_of hW_of using fun M : ℕ ↦ hbox_ex (max 1 M) (le_max_left _ _) (max 1 M) (le_refl _)
  -- Uniqueness on `ball x₀ (r₀ / 2)`:
  have huniq : ∀ (M₁ M₂ : ℕ) (L : List (Fin n)) (k : ℕ),
      L.length + k ≤ M₁ → L.length + k ≤ M₂ →
      ∀ x ∈ ball x₀ (r₀ / 2), ∀ t : Icc (0 : ℝ) τ,
        W_of M₁ L k (slabMk x t) = W_of M₂ L k (slabMk x t) := by
    intro M₁ M₂ L
    induction L with
    | nil =>
      intro k _ _ x _ t
      rw [(hW_of M₁).1 k, (hW_of M₂).1 k]
    | cons i L' ih =>
      intro k h1 h2 x hx t
      have hM₁_le : (i :: L').length ≤ max 1 M₁ := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hk₁_le : k ≤ 2 * max 1 M₁ - (i :: L').length := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hM₂_le : (i :: L').length ≤ max 1 M₂ := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hk₂_le : k ≤ 2 * max 1 M₂ - (i :: L').length := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hx₁ : x ∈ ball x₀ (rad ((i :: L').length * (2 * max 1 M₁ + 1) + k)) :=
        ball_subset_ball (hrad_half _).le hx
      have hx₂ : x ∈ ball x₀ (rad ((i :: L').length * (2 * max 1 M₂ + 1) + k)) :=
        ball_subset_ball (hrad_half _).le hx
      rw [(hW_of M₁).2.1 i L' hM₁_le k hk₁_le x hx₁ t,
        (hW_of M₂).2.1 i L' hM₂_le k hk₂_le x hx₂ t]
      have hev : (fun y ↦ W_of M₁ L' k (slabMk y t)) =ᶠ[𝓝 x]
          fun y ↦ W_of M₂ L' k (slabMk y t) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
          ih k (by simp at h1; omega) (by simp at h2; omega) y hy t
      rw [← ((W_of M₁ L' k).hasSpatialFDerivAt t x).fderiv,
        ← ((W_of M₂ L' k).hasSpatialFDerivAt t x).fderiv, hev.fderiv_eq]
  let W_diag : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun L k x t ↦
    W_of (L.length + k + 1) L k (slabMk x (projIcc 0 τ hτ.le t))
  let u_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    v 0 (slabMk x (projIcc 0 τ hτ.le t))
  have hW_diag_cont : ∀ L k,
      ContinuousOn (uncurry (W_diag L k)) (closedBall x₀ (r₀ / 2) ×ˢ Ico 0 τ) :=
    fun L k ↦ Continuous.continuousOn
      ((valueL (W_of (L.length + k + 1) L k)).continuous.comp
        (continuous_slabMk.comp
          (continuous_fst.prodMk ((continuous_projIcc (h := hτ.le)).comp continuous_snd))))
  have hW_diag_0 : ∀ x ∈ closedBall x₀ (r₀ / 2), ∀ t ∈ Ico (0 : ℝ) τ,
      W_diag [] 0 x t = u_fn x t := fun x _ t _ ↦ by
    simp [W_diag, u_fn, (hW_of 1).1 0]
  have hW_diag_dx : ∀ L k i, ∀ x ∈ ball x₀ (r₀ / 2), ∀ t ∈ Ioo (0 : ℝ) τ,
      HasDerivAt (fun s : ℝ ↦ W_diag L k (x + s • EuclideanSpace.single i 1) t)
        (W_diag (i :: L) k x t) 0 := fun L k i x hx t ht ↦ by
    let t_s : Icc (0 : ℝ) τ := ⟨t, Ioo_subset_Icc_self ht⟩
    have ht_eq : projIcc 0 τ hτ.le t = t_s :=
      projIcc_of_mem hτ.le (Ioo_subset_Icc_self ht)
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    have hfd_x : HasFDerivAt
        (fun y ↦ valueL (W_of (L.length + k + 1) L k) (slabMk y t_s))
        ((spatialFDerivL (W_of (L.length + k + 1) L k)) (slabMk x t_s))
        (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
      rw [zero_smul, add_zero]
      exact (W_of (L.length + k + 1) L k).hasSpatialFDerivAt t_s x
    have hfd := hfd_x.comp_hasDerivAt (0 : ℝ) hline
    have hfd' : HasDerivAt
        (fun s : ℝ ↦ valueL (W_of (L.length + k + 1) L k)
          (slabMk (x + s • EuclideanSpace.single i 1) t_s))
        (spatialFDerivL (W_of (L.length + k + 1) L k) (slabMk x t_s)
          (EuclideanSpace.single i 1)) 0 := by
      simpa [Function.comp_def] using hfd
    have heq_rhs : spatialFDerivL (W_of (L.length + k + 1) L k) (slabMk x t_s)
        (EuclideanSpace.single i 1) = W_diag (i :: L) k x t := by
      let M₁ := L.length + k + 1
      let M₂ := (i :: L).length + k + 1
      have hM₂_le : (i :: L).length ≤ max 1 M₂ :=
        le_trans (by dsimp only [M₂]; omega) (le_max_right _ _)
      have hk₂_le : k ≤ 2 * max 1 M₂ - (i :: L).length := by
        dsimp only [M₂]
        have h1 : (i :: L).length + k + 1 ≤ max 1 ((i :: L).length + k + 1) := le_max_right _ _
        omega
      have hev : (fun y ↦ W_of M₁ L k (slabMk y t_s)) =ᶠ[𝓝 x]
          fun y ↦ W_of M₂ L k (slabMk y t_s) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
          huniq M₁ M₂ L k (by simp [M₁]) (by simp [M₂]; omega) y hy t_s
      rw [← ((W_of M₁ L k).hasSpatialFDerivAt t_s x).fderiv, hev.fderiv_eq,
        ((W_of M₂ L k).hasSpatialFDerivAt t_s x).fderiv,
        ← (hW_of M₂).2.1 i L hM₂_le k hk₂_le x (ball_subset_ball (hrad_half _).le hx) t_s]
      simp [W_diag, ht_eq, M₂]
    simpa [W_diag, ht_eq, heq_rhs] using hfd'
  have hW_diag_dt : ∀ L k, ∀ x ∈ ball x₀ (r₀ / 2), ∀ t ∈ Ioo (0 : ℝ) τ,
      HasDerivAt (fun s : ℝ ↦ W_diag L k x s) (W_diag L (k + 1) x t) t := fun L k x hx t ht ↦ by
    let t_s : Icc (0 : ℝ) τ := ⟨t, Ioo_subset_Icc_self ht⟩
    have ht_eq : projIcc 0 τ hτ.le t = t_s :=
      projIcc_of_mem hτ.le (Ioo_subset_Icc_self ht)
    have hd := (W_of (L.length + k + 1) L k).hasTimeDerivWithinAt x t_s
    have hd' := hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have heq_rhs : timeDerivL (W_of (L.length + k + 1) L k) (slabMk x t_s) =
        W_diag L (k + 1) x t := by
      let M₁ := L.length + k + 1
      let M₂ := L.length + (k + 1) + 1
      have hM₂_le : L.length ≤ max 1 M₂ := le_trans (by simp [M₂]; omega) (le_max_right _ _)
      have hk₂_lt : k < 2 * max 1 M₂ - L.length := by simp [M₂]; omega
      have hev_t : timeExtension hτ.le (W_of M₁ L k) x = timeExtension hτ.le (W_of M₂ L k) x :=
        funext fun r ↦ by
          rw [timeExtension_def, timeExtension_def]
          exact huniq M₁ M₂ L k (by simp [M₁]) (by simp [M₂]; omega) x hx _
      have hd₁ := (W_of M₁ L k).hasTimeDerivWithinAt x t_s
      have hd₂ := (W_of M₂ L k).hasTimeDerivWithinAt x t_s
      rw [hev_t] at hd₁
      have heq_td := (hd₁.derivWithin (uniqueDiffOn_Icc hτ _ t_s.property)).symm.trans
        (hd₂.derivWithin (uniqueDiffOn_Icc hτ _ t_s.property))
      rw [heq_td, ← (hW_of M₂).2.2.1 L hM₂_le k hk₂_lt x (ball_subset_ball (hrad_half _).le hx) t_s]
      simp [W_diag, ht_eq, M₂]
    simpa [W_diag, timeExtension_def, heq_rhs] using hd'
  obtain ⟨D, hD_cont, hu_cd, hD_eq, hD0⟩ := exists_contDiffOn_and_iteratedFDeriv_of_partialDerivs
    isOpen_ball ball_subset_closedBall hW_diag_0 hW_diag_cont hW_diag_dx hW_diag_dt
  refine ⟨D, hD_cont, hu_cd, hD_eq, fun x hx t ↦ ?_⟩
  have h1 := hD0 (x, t.val) ⟨hx, t.property⟩
  dsimp only [u_fn] at h1
  have ht_eq : projIcc 0 τ hτ.le t.val = ⟨t.val, Ico_subset_Icc_self t.property⟩ :=
    projIcc_of_mem hτ.le (Ico_subset_Icc_self t.property)
  simpa [ht_eq] using h1

end InteriorMain

end TauCeti.PDE
