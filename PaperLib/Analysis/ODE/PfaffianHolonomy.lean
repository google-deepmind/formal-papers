module

public import PaperLib.Analysis.ODE.PfaffianSystem
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import PaperLib.Analysis.ODE.ParametricAnalytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global Pfaffian Solutions, Path Independence, and Rectangle Holonomy

Global existence, uniqueness, and real-analyticity of linear Pfaffian solutions on simply
connected open domains in `ℝ × ℝ`, together with rectangle boundary holonomy commutation and
periodic-edge cancelation laws for integrable analytic Pfaffian systems, proved under standard
Lean axioms.

## Main declarations

* `ODE.exists_unique_pfaffian_fundamentalMatrix_simplyConnected_analytic`,
  `ODE.exists_unique_pfaffian_simplyConnected_analytic`: global existence, uniqueness, and
  real-analyticity on simply connected open domains `U ⊆ ℝ × ℝ`.
* `ODE.rectangle_monodromy_comm`, `ODE.horizontal_monodromy_conj_of_periodic_vertical`,
  `ODE.horizontal_monodromy_eigenvalue_of_periodic_vertical`,
  `ODE.vertical_monodromy_conj_of_periodic_horizontal`,
  `ODE.vertical_monodromy_eigenvalue_of_periodic_horizontal`: rectangle boundary monodromy
  commutation and periodic-edge cancelation corollaries.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace ODE

/-! ### 1. Local Continuation and Path-Homotopy Invariance -/

private lemma ball_prod_eq_hol (x : ℝ × ℝ) (r : ℝ) :
    Metric.ball x r = Metric.ball x.1 r ×ˢ Metric.ball x.2 r := by
  ext y; simp [Metric.mem_ball, Prod.dist_eq, max_lt_iff]

private lemma analyticAt_matrix_iff_hol {X n : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype n] {F : X → Matrix n n ℂ} {x₀ : X} :
    AnalyticAt ℝ F x₀ ↔ ∀ i j : n, AnalyticAt ℝ (fun x ↦ F x i j) x₀ :=
  analyticAt_pi_iff.trans (forall_congr' fun _ ↦ analyticAt_pi_iff)

private lemma analyticAt_matrix_mul_hol {X n : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype n] {F G : X → Matrix n n ℂ} {x₀ : X}
    (hF : AnalyticAt ℝ F x₀) (hG : AnalyticAt ℝ G x₀) :
    AnalyticAt ℝ (fun x ↦ F x * G x) x₀ := by
  classical
  rw [analyticAt_matrix_iff_hol] at hF hG ⊢
  exact fun i j ↦ Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ (hF i l).mul (hG l j)

private lemma analyticAt_matrix_mulVec_hol {X n : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype n] {F : X → Matrix n n ℂ} {v : X → n → ℂ} {x₀ : X}
    (hF : AnalyticAt ℝ F x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x ↦ F x *ᵥ v x) x₀ := by
  classical
  rw [analyticAt_matrix_iff_hol] at hF; rw [analyticAt_pi_iff] at hv ⊢
  exact fun i ↦ Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (hF i j).mul (hv j)

private lemma hasDerivAt_matrix_iff_hol {n : Type*} [Finite n] {f : ℝ → Matrix n n ℂ}
    {f' : Matrix n n ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j : n, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ : Fintype n := Fintype.ofFinite n
  exact ⟨fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j,
    fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j⟩

private lemma hasDerivAt_finset_sum_hol {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ}
    {t : ℝ} (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i ∈ u, f i s) (∑ i ∈ u, f' i) t :=
  (HasDerivAt.sum hf).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_matrix_mul_const_hol {n : Type*} [Fintype n] {F : ℝ → Matrix n n ℂ}
    {F' C : Matrix n n ℂ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ F τ * C) (F' * C) t := by
  refine hasDerivAt_matrix_iff_hol.mpr fun i j ↦ ?_
  have hsum := hasDerivAt_finset_sum_hol Finset.univ fun l _ ↦
    ((hasDerivAt_matrix_iff_hol.mp hF) i l).mul_const (C l j)
  exact hsum.congr_deriv (by simp [Matrix.mul_apply])

private lemma hasDerivAt_matrix_mulVec_const_hol {n : Type*} [Fintype n] {F : ℝ → Matrix n n ℂ}
    {F' : Matrix n n ℂ} {v₀ : n → ℂ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ F τ *ᵥ v₀) (F' *ᵥ v₀) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum := hasDerivAt_finset_sum_hol Finset.univ fun j _ ↦
    ((hasDerivAt_matrix_iff_hol.mp hF) i j).mul_const (v₀ j)
  exact hsum.congr_deriv (by simp [Matrix.mulVec, dotProduct])

private lemma localBall_fundMat_exists {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U)
    {c : ℝ × ℝ} {r : ℝ} (_hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {p : ℝ × ℝ} (hp : p ∈ Metric.ball c r) :
    ∃ Φ : ℝ × ℝ → Matrix n n ℂ, AnalyticOnNhd ℝ Φ (Metric.ball c r) ∧ Φ p = 1 ∧
      (∀ x ∈ Metric.ball c r, IsUnit (Φ x)) ∧
      IsPfaffianMatrixSolutionOn M₁ M₂ Φ (Metric.ball c r) := by
  have hbox : Metric.ball c.1 r ×ˢ Metric.ball c.2 r ⊆ U := by
    simpa [ball_prod_eq_hol] using hball
  obtain ⟨Φ, hΦ_an, hΦ_init, hΦ_unit, hΦ_sol, -⟩ :=
    exists_unique_pfaffian_fundamentalMatrix_rectangle_analytic isOpen_ball (convex_ball c.1 r)
      isOpen_ball (convex_ball c.2 r) (by simpa [ball_prod_eq_hol] using hp)
      (hM₁.mono hbox) (hM₂.mono hbox)
      ((isPfaffianIntegrableOn_iff M₁ M₂ _).mpr fun x hx ↦
        (isPfaffianIntegrableOn_iff M₁ M₂ U).mp hint x (hbox hx))
  exact ⟨Φ, fun x hx ↦ hΦ_an x (by simpa [ball_prod_eq_hol] using hx), hΦ_init,
    fun x hx ↦ hΦ_unit x (by simpa [ball_prod_eq_hol] using hx),
    hΦ_sol.mono fun x hx ↦ by simpa [ball_prod_eq_hol] using hx⟩

private def IsPfaffianContinuation {n : Type*} [Fintype n] [DecidableEq n]
    (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ) (U : Set (ℝ × ℝ))
    (γ : unitInterval → ℝ × ℝ) (u : unitInterval → Matrix n n ℂ) : Prop :=
  u 0 = 1 ∧
    ∀ t : unitInterval,
      ∃ (r : ℝ) (_ : 0 < r) (Φ : ℝ × ℝ → Matrix n n ℂ) (C : Matrix n n ℂ)
        (V : Set unitInterval),
        t ∈ V ∧ IsOpen V ∧ Metric.ball (γ t) r ⊆ U ∧ IsUnit C ∧
          (∀ y ∈ Metric.ball (γ t) r, IsUnit (Φ y)) ∧
          IsPfaffianMatrixSolutionOn M₁ M₂ Φ (Metric.ball (γ t) r) ∧
          ∀ τ ∈ V, γ τ ∈ Metric.ball (γ t) r ∧ u τ = Φ (γ τ) * C

private lemma isPfaffianContinuation_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} {U : Set (ℝ × ℝ)} {γ : unitInterval → ℝ × ℝ}
    {u : unitInterval → Matrix n n ℂ} (h : IsPfaffianContinuation M₁ M₂ U γ u)
    (t : unitInterval) : IsUnit (u t) := by
  obtain ⟨r, hr, Φ, C, V, htV, -, -, hC, hΦ_u, -, hV⟩ := h.2 t
  rw [(hV t htV).2]
  exact (hΦ_u (γ t) (mem_ball_self hr)).mul hC

private lemma isPfaffianMatrixSolutionOn_mul_const_hol {n : Type*} [Fintype n]
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} {Φ : ℝ × ℝ → Matrix n n ℂ} {U : Set (ℝ × ℝ)}
    (hΦ : IsPfaffianMatrixSolutionOn M₁ M₂ Φ U) (C : Matrix n n ℂ) :
    IsPfaffianMatrixSolutionOn M₁ M₂ (fun x ↦ Φ x * C) U := by
  rw [isPfaffianMatrixSolutionOn_iff] at hΦ ⊢
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa [Matrix.mul_assoc] using hasDerivAt_matrix_mul_const_hol (C := C) (hΦ x hx).1
  · simpa [Matrix.mul_assoc] using hasDerivAt_matrix_mul_const_hol (C := C) (hΦ x hx).2

private lemma isPfaffianContinuation_unique {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : ContinuousOn M₁ U)
    (hM₂ : ContinuousOn M₂ U) {γ : unitInterval → ℝ × ℝ} (hγ : Continuous γ)
    {u₁ u₂ : unitInterval → Matrix n n ℂ}
    (h1 : IsPfaffianContinuation M₁ M₂ U γ u₁) (h2 : IsPfaffianContinuation M₁ M₂ U γ u₂) :
    u₁ = u₂ := by
  let E : Set unitInterval := {t : unitInterval | u₁ t = u₂ t}
  have hE_open : IsOpen E := by
    rw [isOpen_iff_forall_mem_open]
    intro t htE
    obtain ⟨r₁, hr₁, Φ₁, C₁, V₁, htV₁, hV₁_o, hB₁, -, -, hsol₁, hloc₁⟩ := h1.2 t
    obtain ⟨r₂, hr₂, Φ₂, C₂, V₂, htV₂, hV₂_o, hB₂, -, -, hsol₂, hloc₂⟩ := h2.2 t
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let W : Set unitInterval := V₁ ∩ V₂ ∩ γ ⁻¹' Metric.ball (γ t) r
    have hW_o : IsOpen W := (hV₁_o.inter hV₂_o).inter (isOpen_ball.preimage hγ)
    have htW : t ∈ W := ⟨⟨htV₁, htV₂⟩, mem_ball_self hr⟩
    have hsub₁ : Metric.ball (γ t) r ⊆ Metric.ball (γ t) r₁ := ball_subset_ball (min_le_left _ _)
    have hsub₂ : Metric.ball (γ t) r ⊆ Metric.ball (γ t) r₂ := ball_subset_ball (min_le_right _ _)
    have h0 : (fun x ↦ Φ₁ x * C₁) (γ t) = (fun x ↦ Φ₂ x * C₂) (γ t) := by
      change Φ₁ (γ t) * C₁ = Φ₂ (γ t) * C₂
      rw [← (hloc₁ t htV₁).2, ← (hloc₂ t htV₂).2]; exact htE
    have heq := eqOn_of_isPfaffianMatrixSolutionOn isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hr) (hM₁.mono (hsub₁.trans hB₁)) (hM₂.mono (hsub₁.trans hB₁)) h0
      ((isPfaffianMatrixSolutionOn_mul_const_hol hsol₁ C₁).mono hsub₁)
      ((isPfaffianMatrixSolutionOn_mul_const_hol hsol₂ C₂).mono hsub₂)
    refine ⟨W, fun τ hτ ↦ ?_, hW_o, htW⟩
    change u₁ τ = u₂ τ
    rw [(hloc₁ τ hτ.1.1).2, (hloc₂ τ hτ.1.2).2]
    exact heq hτ.2
  have hEc_open : IsOpen Eᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro t htEc
    obtain ⟨r₁, hr₁, Φ₁, C₁, V₁, htV₁, hV₁_o, hB₁, -, -, hsol₁, hloc₁⟩ := h1.2 t
    obtain ⟨r₂, hr₂, Φ₂, C₂, V₂, htV₂, hV₂_o, hB₂, -, -, hsol₂, hloc₂⟩ := h2.2 t
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let W : Set unitInterval := V₁ ∩ V₂ ∩ γ ⁻¹' Metric.ball (γ t) r
    have hW_o : IsOpen W := (hV₁_o.inter hV₂_o).inter (isOpen_ball.preimage hγ)
    have htW : t ∈ W := ⟨⟨htV₁, htV₂⟩, mem_ball_self hr⟩
    have hsub₁ : Metric.ball (γ t) r ⊆ Metric.ball (γ t) r₁ := ball_subset_ball (min_le_left _ _)
    have hsub₂ : Metric.ball (γ t) r ⊆ Metric.ball (γ t) r₂ := ball_subset_ball (min_le_right _ _)
    refine ⟨W, fun τ hτ hτE ↦ htEc ?_, hW_o, htW⟩
    have h0 : (fun x ↦ Φ₁ x * C₁) (γ τ) = (fun x ↦ Φ₂ x * C₂) (γ τ) := by
      change Φ₁ (γ τ) * C₁ = Φ₂ (γ τ) * C₂
      rw [← (hloc₁ τ hτ.1.1).2, ← (hloc₂ τ hτ.1.2).2]; exact hτE
    have heq := eqOn_of_isPfaffianMatrixSolutionOn isOpen_ball (convex_ball _ _).isPreconnected
      hτ.2 (hM₁.mono (hsub₁.trans hB₁)) (hM₂.mono (hsub₁.trans hB₁)) h0
      ((isPfaffianMatrixSolutionOn_mul_const_hol hsol₁ C₁).mono hsub₁)
      ((isPfaffianMatrixSolutionOn_mul_const_hol hsol₂ C₂).mono hsub₂)
    change u₁ t = u₂ t
    rw [(hloc₁ t htV₁).2, (hloc₂ t htV₂).2]
    exact heq (mem_ball_self hr)
  have hcov : (Set.univ : Set unitInterval) ⊆ E ∪ Eᶜ := fun t _ ↦ em (t ∈ E)
  rcases isPreconnected_univ.subset_or_subset hE_open hEc_open disjoint_compl_right hcov with
    hsub | hsub
  · exact funext fun t ↦ hsub (Set.mem_univ t)
  · exfalso; exact hsub (Set.mem_univ (0 : unitInterval)) (h1.1.trans h2.1.symm)

private lemma exists_uniform_ball_radius_compact {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [Nonempty α] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : α → ℝ × ℝ}
    (hf : Continuous f) (hfU : ∀ a, f a ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, Metric.ball (f a) δ ⊆ U := by
  have hex : ∀ a : α, ∃ r : ℝ, 0 < r ∧ Metric.ball (f a) (2 * r) ⊆ U := fun a ↦ by
    obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp hU (f a) (hfU a)
    refine ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀] using hB⟩
  choose r hr_pos hr_ball using hex
  have hcov : (Set.univ : Set α) ⊆ ⋃ a : α, f ⁻¹' Metric.ball (f a) (r a) := fun a _ ↦
    Set.mem_iUnion.mpr ⟨a, mem_ball_self (hr_pos a)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a ↦ f ⁻¹' Metric.ball (f a) (r a)) (fun a ↦ isOpen_ball.preimage hf) hcov
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  have hs_ne : s.Nonempty := by
    obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ a₀))
    exact ⟨a, ha⟩
  let δ := s.inf' hs_ne r
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ hr_pos a
  refine ⟨δ, hδ, fun a y hy ↦ ?_⟩
  obtain ⟨b, hbs, hba⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ a))
  have hδ_le : δ ≤ r b := Finset.inf'_le r hbs
  exact hr_ball b (calc
    dist y (f b) ≤ dist y (f a) + dist (f a) (f b) := dist_triangle _ _ _
    _ < δ + r b := add_lt_add hy hba
    _ ≤ 2 * r b := by linarith)

private lemma pfaffianContinuation_homotopy_local_const {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U)
    (H : C(unitInterval × unitInterval, ℝ × ℝ)) (hHU : ∀ p, H p ∈ U)
    (hH0 : ∀ s₁ s₂ : unitInterval, H (s₁, 0) = H (s₂, 0))
    (hH1 : ∀ s₁ s₂ : unitInterval, H (s₁, 1) = H (s₂, 1)) (s₀ : unitInterval) :
    ∃ (S : Set unitInterval) (M_end : Matrix n n ℂ),
      s₀ ∈ S ∧ IsOpen S ∧
      ∀ s ∈ S, ∃ u : unitInterval → Matrix n n ℂ,
        IsPfaffianContinuation M₁ M₂ U (fun t ↦ H (s, t)) u ∧ u 1 = M_end := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := exists_uniform_ball_radius_compact hU H.continuous hHU
  have hunif : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.mp hunif (δ / 2) (half_pos hδ)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  let N : ℕ := m + 1
  have hN_pos : 0 < N := Nat.succ_pos m
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h1N_lt : (1 : ℝ) / N < η := by simpa [N, Nat.cast_add, Nat.cast_one] using hm
  let tGrid : ℕ → unitInterval := fun k ↦
    ⟨min 1 ((k : ℝ) / N), le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hex_k : ∀ k : ℕ, ∃ Φ : ℝ × ℝ → Matrix n n ℂ,
      AnalyticOnNhd ℝ Φ (Metric.ball (H (s₀, tGrid k)) δ) ∧
      Φ (H (s₀, tGrid k)) = 1 ∧
      (∀ x ∈ Metric.ball (H (s₀, tGrid k)) δ, IsUnit (Φ x)) ∧
      IsPfaffianMatrixSolutionOn M₁ M₂ Φ (Metric.ball (H (s₀, tGrid k)) δ) := fun k ↦
    localBall_fundMat_exists hM₁ hM₂ hint hδ (hδU (s₀, tGrid k)) (mem_ball_self hδ)
  choose Φ_seq _ hΦ_init hΦ_unit hΦ_sol using hex_k
  let C_seq : ℕ → Matrix n n ℂ :=
    Nat.rec 1 (fun k Ck ↦ Φ_seq k (H (s₀, tGrid (k + 1))) * Ck)
  have hgrid_step : ∀ k : ℕ,
      dist (H (s₀, tGrid (k + 1))) (H (s₀, tGrid k)) < δ / 2 := fun k ↦ by
    apply hη_dist
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [dist_self] using hη, ?_⟩
    change |min 1 (((k + 1 : ℕ) : ℝ) / N) - min 1 ((k : ℝ) / N)| < η
    have hdiff_le :
        |min (1 : ℝ) (((k + 1 : ℕ) : ℝ) / N) - min 1 ((k : ℝ) / N)| ≤
          |(((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N| := by
      rw [abs_le]
      have h1 : ((k : ℝ) / N) ≤ (((k + 1 : ℕ) : ℝ) / N) := by
        gcongr; omega
      have hm1 : min (1 : ℝ) ((k : ℝ) / N) ≤ min 1 (((k + 1 : ℕ) : ℝ) / N) :=
        min_le_min_left 1 h1
      constructor
      · linarith [abs_nonneg ((((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N)]
      · have hle : min (1 : ℝ) (((k + 1 : ℕ) : ℝ) / N) - min 1 ((k : ℝ) / N) ≤
            (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N := by
          rcases le_total 1 (((k + 1 : ℕ) : ℝ) / N) with ha | ha <;>
            rcases le_total 1 ((k : ℝ) / N) with hb | hb
          · rw [min_eq_left ha, min_eq_left hb, sub_self]; linarith
          · rw [min_eq_left ha, min_eq_right hb]; linarith
          · rw [min_eq_right ha, min_eq_left hb]; linarith
          · rw [min_eq_right ha, min_eq_right hb]
        exact hle.trans (le_abs_self _)
    have hstep : |(((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N| = 1 / N := by
      push_cast
      rw [show (k + 1 : ℝ) / N - (k : ℝ) / N = 1 / N by ring, abs_of_pos (one_div_pos.mpr hN_real)]
    exact (hdiff_le.trans_eq hstep).trans_lt h1N_lt
  have hC_unit : ∀ k : ℕ, IsUnit (C_seq k) := by
    intro k
    induction k with
    | zero => simp [C_seq]
    | succ k ih =>
      exact (hΦ_unit k _ ((hgrid_step k).trans (half_lt_self hδ))).mul ih
  have hov : ∀ k : ℕ, ∀ y ∈ Metric.ball (H (s₀, tGrid (k + 1))) (δ / 2),
      Φ_seq (k + 1) y * C_seq (k + 1) = Φ_seq k y * C_seq k := by
    intro k y hy
    let B := Metric.ball (H (s₀, tGrid (k + 1))) (δ / 2)
    have hB_next : B ⊆ Metric.ball (H (s₀, tGrid (k + 1))) δ :=
      ball_subset_ball (half_le_self hδ.le)
    have hB_prev : B ⊆ Metric.ball (H (s₀, tGrid k)) δ := fun z hz ↦ calc
      dist z (H (s₀, tGrid k)) ≤
          dist z (H (s₀, tGrid (k + 1))) + dist (H (s₀, tGrid (k + 1))) (H (s₀, tGrid k)) :=
        dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hz (hgrid_step k)
      _ = δ := add_halves δ
    have h0 : (fun x ↦ Φ_seq (k + 1) x * C_seq (k + 1)) (H (s₀, tGrid (k + 1))) =
        (fun x ↦ Φ_seq k x * C_seq k) (H (s₀, tGrid (k + 1))) := by
      change Φ_seq (k + 1) (H (s₀, tGrid (k + 1))) * C_seq (k + 1) =
        Φ_seq k (H (s₀, tGrid (k + 1))) * C_seq k
      rw [hΦ_init (k + 1), one_mul]
    exact eqOn_of_isPfaffianMatrixSolutionOn isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self (half_pos hδ))
      (hM₁.continuousOn.mono (hB_next.trans (hδU _)))
      (hM₂.continuousOn.mono (hB_next.trans (hδU _))) h0
      ((isPfaffianMatrixSolutionOn_mul_const_hol (hΦ_sol (k + 1)) (C_seq (k + 1))).mono hB_next)
      ((isPfaffianMatrixSolutionOn_mul_const_hol (hΦ_sol k) (C_seq k)).mono hB_prev) hy
  let idx : unitInterval → ℕ := fun τ ↦ min (Nat.floor ((τ : ℝ) * N)) (N - 1)
  have hidx_bounds : ∀ τ : unitInterval,
      ((idx τ : ℕ) : ℝ) / N ≤ (τ : ℝ) ∧ (τ : ℝ) ≤ (((idx τ + 1 : ℕ) : ℝ) / N) := by
    intro τ
    have hτ0 : (0 : ℝ) ≤ τ := unitInterval.nonneg τ
    have hτ1 : (τ : ℝ) ≤ 1 := unitInterval.le_one τ
    have hfl_le : (Nat.floor ((τ : ℝ) * N) : ℝ) ≤ (τ : ℝ) * N := Nat.floor_le (by positivity)
    have hlt_fl : (τ : ℝ) * N < (Nat.floor ((τ : ℝ) * N) : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hle : Nat.floor ((τ : ℝ) * N) ≤ N - 1
    · have hidx_eq : idx τ = Nat.floor ((τ : ℝ) * N) := min_eq_left hle
      rw [hidx_eq]
      refine ⟨(div_le_iff₀ hN_real).mpr hfl_le, (le_div_iff₀ hN_real).mpr ?_⟩
      push_cast; exact hlt_fl.le
    · have hge : N - 1 ≤ Nat.floor ((τ : ℝ) * N) := Nat.le_of_not_le hle
      have hidx_eq : idx τ = N - 1 := min_eq_right hge
      rw [hidx_eq]
      have hN1_le : (N - 1 : ℕ) ≤ Nat.floor ((τ : ℝ) * N) := hge
      have hleft : ((N - 1 : ℕ) : ℝ) ≤ (τ : ℝ) * N := (Nat.cast_le.mpr hN1_le).trans hfl_le
      refine ⟨(div_le_iff₀ hN_real).mpr hleft, ?_⟩
      rw [Nat.sub_add_cancel hN_pos, div_self hN_real.ne']
      exact hτ1
  have hgrid_eq : ∀ k : ℕ, k ≤ N - 1 → (tGrid k : ℝ) = (k : ℝ) / N := fun k hk ↦ by
    apply min_eq_right
    rw [div_le_one hN_real]
    exact_mod_cast hk.trans (Nat.sub_le N 1)
  have hdist_idx : ∀ τ : unitInterval, dist τ (tGrid (idx τ)) < η := fun τ ↦ by
    have hle := hidx_bounds τ
    have hidx_le : idx τ ≤ N - 1 := min_le_right _ _
    change |(τ : ℝ) - (tGrid (idx τ) : ℝ)| < η
    rw [hgrid_eq (idx τ) hidx_le, abs_of_nonneg (sub_nonneg.mpr hle.1)]
    have hdiff : (τ : ℝ) - (idx τ : ℝ) / N ≤ 1 / N := by
      have h2 := hle.2
      push_cast at h2
      linarith [show (((idx τ : ℝ) + 1) / N - (idx τ : ℝ) / N = 1 / N) by ring]
    exact hdiff.trans_lt h1N_lt
  let S : Set unitInterval := {s : unitInterval | dist s s₀ < η}
  let M_end : Matrix n n ℂ := Φ_seq (N - 1) (H (s₀, 1)) * C_seq (N - 1)
  refine ⟨S, M_end, mem_ball_self hη, isOpen_ball, fun s hs ↦ ?_⟩
  let u : unitInterval → Matrix n n ℂ := fun τ ↦ Φ_seq (idx τ) (H (s, τ)) * C_seq (idx τ)
  have hHs_ball : ∀ τ : unitInterval, dist (H (s, τ)) (H (s₀, tGrid (idx τ))) < δ / 2 :=
    fun τ ↦ hη_dist (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hs, hdist_idx τ⟩)
  have hu0 : u 0 = 1 := by
    have hidx0 : idx 0 = 0 := by simp [idx]
    have ht0 : tGrid 0 = 0 := by ext; simp [tGrid]
    have hC0 : C_seq 0 = 1 := rfl
    dsimp [u]
    rw [hidx0, hC0, mul_one, hH0 s s₀, ← ht0, hΦ_init 0]
  have hu1 : u 1 = M_end := by
    have hidx1 : idx 1 = N - 1 := by
      dsimp [idx]
      have : Nat.floor ((1 : ℝ) * N) = N := by simp
      rw [this]; exact min_eq_right (Nat.sub_le N 1)
    dsimp [u, M_end]
    rw [hidx1, hH1 s s₀]
  refine ⟨u, ⟨hu0, fun t ↦ ?_⟩, hu1⟩
  let k := idx t
  let V : Set unitInterval :=
    {τ : unitInterval | dist τ t < 1 / (2 * (N : ℝ))} ∩
      (fun τ ↦ H (s, τ)) ⁻¹' Metric.ball (H (s, t)) (δ / 2) ∩
      (fun τ ↦ H (s, τ)) ⁻¹' Metric.ball (H (s₀, tGrid k)) (δ / 2)
  have hV_open : IsOpen V :=
    (isOpen_ball.inter
      (isOpen_ball.preimage (H.continuous.comp (continuous_const.prodMk continuous_id)))).inter
      (isOpen_ball.preimage (H.continuous.comp (continuous_const.prodMk continuous_id)))
  have htV : t ∈ V :=
    ⟨⟨by simpa using (by positivity : 0 < 1 / (2 * (N : ℝ))), mem_ball_self (half_pos hδ)⟩,
      hHs_ball t⟩
  have hB_sub : Metric.ball (H (s, t)) (δ / 2) ⊆ Metric.ball (H (s₀, tGrid k)) δ := fun y hy ↦ calc
    dist y (H (s₀, tGrid k)) ≤ dist y (H (s, t)) + dist (H (s, t)) (H (s₀, tGrid k)) :=
      dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hy (hHs_ball t)
    _ = δ := add_halves δ
  refine ⟨δ / 2, half_pos hδ, Φ_seq k, C_seq k, V, htV, hV_open,
    hB_sub.trans (hδU (s₀, tGrid k)), hC_unit k, fun y hy ↦ hΦ_unit k y (hB_sub hy),
    (hΦ_sol k).mono hB_sub, fun τ hτ ↦ ⟨hτ.1.2, ?_⟩⟩
  let m' := idx τ
  have hτ_dist : |(τ : ℝ) - (t : ℝ)| < 1 / (2 * (N : ℝ)) := hτ.1.1
  have hbm' := hidx_bounds τ
  have hbk := hidx_bounds t
  have hm'_eq : m' = k ∨ m' + 1 = k ∨ m' = k + 1 := by
    have hdiff_abs : |(m' : ℝ) - (k : ℝ)| < 2 := by
      have hm'_lo : (m' : ℝ) ≤ (τ : ℝ) * N := (div_le_iff₀ hN_real).mp hbm'.1
      have hm'_hi : (τ : ℝ) * N ≤ (m' : ℝ) + 1 := by
        have := (le_div_iff₀ hN_real).mp hbm'.2; push_cast at this; exact this
      have hk_lo : (k : ℝ) ≤ (t : ℝ) * N := (div_le_iff₀ hN_real).mp hbk.1
      have hk_hi : (t : ℝ) * N ≤ (k : ℝ) + 1 := by
        have := (le_div_iff₀ hN_real).mp hbk.2; push_cast at this; exact this
      have hmul : |(τ : ℝ) * N - (t : ℝ) * N| < 1 / 2 := by
        rw [← sub_mul, abs_mul, abs_of_pos hN_real]
        calc
          |(τ : ℝ) - (t : ℝ)| * N < (1 / (2 * (N : ℝ))) * N :=
            mul_lt_mul_of_pos_right hτ_dist hN_real
          _ = 1 / 2 := by field_simp
      rw [abs_lt] at hmul ⊢
      constructor <;> linarith
    have hm'_int : |(m' : ℤ) - (k : ℤ)| < 2 := by exact_mod_cast hdiff_abs
    have h1 := (abs_lt.mp hm'_int).1
    have h2 := (abs_lt.mp hm'_int).2
    omega
  dsimp [u]
  rcases hm'_eq with heq | hpred | hsucc
  · rw [show idx τ = k from heq]
  · have hτ_lt : (τ : ℝ) < (k : ℝ) / N := by
      have hk_le : k ≤ N - 1 := min_le_right _ _
      have hfl : Nat.floor ((τ : ℝ) * N) < k := by
        have hlt : idx τ < k := by dsimp [m'] at hpred; omega
        dsimp [idx] at hlt; omega
      have hfl_lt : (τ : ℝ) * N < (k : ℝ) := Nat.lt_of_floor_lt hfl
      exact (lt_div_iff₀ hN_real).mpr hfl_lt
    have hτ_grid_dist : dist τ (tGrid k) < η := by
      have hk_le : k ≤ N - 1 := min_le_right _ _
      change |(τ : ℝ) - (tGrid k : ℝ)| < η
      rw [hgrid_eq k hk_le, abs_of_neg (sub_neg.mpr hτ_lt), neg_sub]
      have hdiff : (k : ℝ) / N - (τ : ℝ) < 1 / (2 * (N : ℝ)) := by
        linarith [hbk.1, (abs_lt.mp hτ_dist).1]
      have hhalf_le : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
        gcongr; linarith
      exact lt_trans (lt_of_lt_of_le hdiff hhalf_le) h1N_lt
    have hH_ov : H (s, τ) ∈ Metric.ball (H (s₀, tGrid (m' + 1))) (δ / 2) := by
      rw [hpred]
      exact hη_dist (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hs, hτ_grid_dist⟩)
    rw [show idx τ = m' from rfl, ← hov m' (H (s, τ)) hH_ov, hpred]
  · have htk_lt : (t : ℝ) < (m' : ℝ) / N := by
      have hm'_le : m' ≤ N - 1 := min_le_right _ _
      have hfl : Nat.floor ((t : ℝ) * N) < m' := by
        have : k < m' := by omega
        dsimp [k, idx] at this; omega
      exact (lt_div_iff₀ hN_real).mpr (Nat.lt_of_floor_lt hfl)
    have hτ_grid_dist : dist τ (tGrid m') < η := by
      have hm'_le : m' ≤ N - 1 := min_le_right _ _
      change |(τ : ℝ) - (tGrid m' : ℝ)| < η
      rw [hgrid_eq m' hm'_le, abs_of_nonneg (sub_nonneg.mpr hbm'.1)]
      have hdiff : (τ : ℝ) - (m' : ℝ) / N < 1 / (2 * (N : ℝ)) := by
        linarith [htk_lt, (abs_lt.mp hτ_dist).2]
      have hhalf_le : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
        gcongr; linarith
      exact lt_trans (lt_of_lt_of_le hdiff hhalf_le) h1N_lt
    have hH_ov : H (s, τ) ∈ Metric.ball (H (s₀, tGrid (k + 1))) (δ / 2) := by
      rw [← hsucc]
      exact hη_dist (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hs, hτ_grid_dist⟩)
    rw [show idx τ = m' from rfl, hsucc, hov k (H (s, τ)) hH_ov]

private lemma pfaffianContinuation_exists {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) {x₀ x₁ : U} (γ : Path x₀ x₁) :
    ∃ u : unitInterval → Matrix n n ℂ,
      IsPfaffianContinuation M₁ M₂ U (fun t ↦ (γ t : ℝ × ℝ)) u := by
  let H : C(unitInterval × unitInterval, ℝ × ℝ) :=
    ⟨fun p ↦ (γ p.2 : ℝ × ℝ), continuous_subtypeVal.comp (γ.continuous.comp continuous_snd)⟩
  obtain ⟨S, _, h0S, _, hS⟩ := pfaffianContinuation_homotopy_local_const hU hM₁ hM₂ hint H
    (fun p ↦ (γ p.2).property) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0
  obtain ⟨u, hu, -⟩ := hS 0 h0S
  exact ⟨u, hu⟩

private def pfaffianTransport {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) {x₀ x₁ : U} (γ : Path x₀ x₁) :
    unitInterval → Matrix n n ℂ :=
  (pfaffianContinuation_exists hU hM₁ hM₂ hint γ).choose

private lemma pfaffianTransport_spec {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) {x₀ x₁ : U} (γ : Path x₀ x₁) :
    IsPfaffianContinuation M₁ M₂ U (fun t ↦ (γ t : ℝ × ℝ))
      (pfaffianTransport hU hM₁ hM₂ hint γ) :=
  (pfaffianContinuation_exists hU hM₁ hM₂ hint γ).choose_spec

private lemma pfaffianTransport_homotopy_eq {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) {x₀ x₁ : U} {γ₀ γ₁ : Path x₀ x₁}
    (h_hom : Path.Homotopic γ₀ γ₁) :
    pfaffianTransport hU hM₁ hM₂ hint γ₀ 1 = pfaffianTransport hU hM₁ hM₂ hint γ₁ 1 := by
  obtain ⟨F⟩ := h_hom
  let H : C(unitInterval × unitInterval, ℝ × ℝ) :=
    ⟨fun p ↦ (F p : ℝ × ℝ), continuous_subtypeVal.comp F.continuous⟩
  let val : unitInterval → Matrix n n ℂ := fun s ↦ pfaffianTransport hU hM₁ hM₂ hint (F.eval s) 1
  have h_loc_const : ∀ s₀ : unitInterval, ∃ S : Set unitInterval, s₀ ∈ S ∧ IsOpen S ∧
      ∀ s ∈ S, val s = val s₀ := by
    intro s₀
    obtain ⟨S, M_end, hs₀S, hS_open, hS⟩ := pfaffianContinuation_homotopy_local_const hU hM₁ hM₂
      hint H (fun p ↦ (F p).property) (fun s₁ s₂ ↦ by simp [H, F.source])
      (fun s₁ s₂ ↦ by simp [H, F.target]) s₀
    have heq : ∀ s ∈ S, val s = M_end := fun s hs ↦ by
      obtain ⟨u, hu, hu1⟩ := hS s hs
      have huniq := isPfaffianContinuation_unique hM₁.continuousOn hM₂.continuousOn
        (continuous_subtypeVal.comp (F.eval s).continuous) hu
        (pfaffianTransport_spec hU hM₁ hM₂ hint (F.eval s))
      exact (congrFun huniq 1).symm.trans hu1
    exact ⟨S, hs₀S, hS_open, fun s hs ↦ (heq s hs).trans (heq s₀ hs₀S).symm⟩
  have hE_open : IsOpen {s : unitInterval | val s = val 0} := by
    rw [isOpen_iff_forall_mem_open]; intro s hs
    obtain ⟨S, hsS, hS_open, hS_eq⟩ := h_loc_const s
    exact ⟨S, fun τ hτ ↦ (hS_eq τ hτ).trans hs, hS_open, hsS⟩
  have hEc_open : IsOpen {s : unitInterval | val s = val 0}ᶜ := by
    rw [isOpen_iff_forall_mem_open]; intro s hs
    obtain ⟨S, hsS, hS_open, hS_eq⟩ := h_loc_const s
    exact ⟨S, fun τ hτ heq ↦ hs ((hS_eq τ hτ).symm.trans heq), hS_open, hsS⟩
  rcases isPreconnected_univ.subset_or_subset hE_open hEc_open disjoint_compl_right
      (fun s _ ↦ em _) with hsub | hsub
  · have h01 : val 0 = val 1 := (hsub (Set.mem_univ (1 : unitInterval))).symm
    simpa [val, Path.Homotopy.eval_zero, Path.Homotopy.eval_one] using h01
  · exfalso; exact hsub (Set.mem_univ (0 : unitInterval)) rfl

private lemma pfaffianTransport_refl {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) (x₀ : U) :
    pfaffianTransport hU hM₁ hM₂ hint (Path.refl x₀) 1 = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀.val x₀.property
  obtain ⟨Φ, -, hΦ_init, hΦ_unit, hΦ_sol⟩ :=
    localBall_fundMat_exists hM₁ hM₂ hint hr hball (mem_ball_self hr)
  have hconst : IsPfaffianContinuation M₁ M₂ U (fun _ ↦ (x₀ : ℝ × ℝ)) (fun _ ↦ 1) := by
    refine ⟨rfl, fun _ ↦ ⟨r, hr, Φ, 1, Set.univ, trivial, isOpen_univ, hball, isUnit_one, hΦ_unit,
      hΦ_sol, fun _ _ ↦ ⟨mem_ball_self hr, by simp [hΦ_init]⟩⟩⟩
  have huniq := isPfaffianContinuation_unique hM₁.continuousOn hM₂.continuousOn continuous_const
    (pfaffianTransport_spec hU hM₁ hM₂ hint (Path.refl x₀)) hconst
  exact congrFun huniq 1

private def halfLeftPt (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (t : ℝ), Set.mem_Icc.mpr ⟨mul_nonneg zero_le_two (unitInterval.nonneg t), by linarith⟩⟩

private def halfRightPt (t : unitInterval) (ht : ¬ (t : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (t : ℝ) - 1, Set.mem_Icc.mpr
    ⟨by linarith [not_le.mp ht], by linarith [unitInterval.le_one t]⟩⟩

private lemma pfaffianTransport_trans_ball {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) {x₀ c_pt yU : U} (γ_c : Path x₀ c_pt)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (c_pt : ℝ × ℝ) r ⊆ U)
    {Φ_loc : ℝ × ℝ → Matrix n n ℂ} (hΦ_init : Φ_loc c_pt.val = 1)
    (hΦ_unit : ∀ y ∈ Metric.ball (c_pt : ℝ × ℝ) r, IsUnit (Φ_loc y))
    (hΦ_sol : IsPfaffianMatrixSolutionOn M₁ M₂ Φ_loc (Metric.ball (c_pt : ℝ × ℝ) r))
    (σ : Path c_pt yU)
    (hσ_ball : ∀ τ, (σ τ : ℝ × ℝ) ∈ Metric.ball (c_pt : ℝ × ℝ) r) :
    pfaffianTransport hU hM₁ hM₂ hint (γ_c.trans σ) 1 =
      Φ_loc yU.val * pfaffianTransport hU hM₁ hM₂ hint γ_c 1 := by
  let u_c := pfaffianTransport hU hM₁ hM₂ hint γ_c
  have hu_c : IsPfaffianContinuation M₁ M₂ U (fun t ↦ (γ_c t : ℝ × ℝ)) u_c :=
    pfaffianTransport_spec hU hM₁ hM₂ hint γ_c
  have hCc_unit : IsUnit (u_c 1) := isPfaffianContinuation_isUnit hu_c 1
  let w : unitInterval → Matrix n n ℂ := fun t ↦
    if ht : (t : ℝ) ≤ 1 / 2 then
      u_c (halfLeftPt t ht)
    else
      Φ_loc (σ (halfRightPt t ht) : ℝ × ℝ) * u_c 1
  have htrans_le : ∀ (τ : unitInterval) (hτ : (τ : ℝ) ≤ 1 / 2),
      ((γ_c.trans σ) τ : ℝ × ℝ) = (γ_c (halfLeftPt τ hτ) : ℝ × ℝ) := fun τ hτ ↦
    congrArg Subtype.val
      (by simp only [Path.trans_apply, show (τ : ℝ) ≤ 1 / 2 from hτ, ↓reduceDIte]; rfl)
  have htrans_gt : ∀ (τ : unitInterval) (hτ : ¬ (τ : ℝ) ≤ 1 / 2),
      ((γ_c.trans σ) τ : ℝ × ℝ) = (σ (halfRightPt τ hτ) : ℝ × ℝ) := fun τ hτ ↦
    congrArg Subtype.val
      (by simp only [Path.trans_apply, show ¬ (τ : ℝ) ≤ 1 / 2 from hτ, ↓reduceDIte]; rfl)
  have hw_cont : IsPfaffianContinuation M₁ M₂ U (fun t ↦ ((γ_c.trans σ) t : ℝ × ℝ)) w := by
    refine ⟨?_, fun t ↦ ?_⟩
    · dsimp only [w]
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [h0, ↓reduceDIte]
      have hhl0 : halfLeftPt 0 h0 = 0 := Subtype.ext (by simp [halfLeftPt])
      rw [hhl0, hu_c.1]
    · by_cases ht_lt : (t : ℝ) < 1 / 2
      · let s : unitInterval := halfLeftPt t ht_lt.le
        obtain ⟨r₀, hr₀, Φ₀, C₀, V₀, hsV₀, hV₀_o, hB₀, hC₀, hΦ₀_u, hΦ₀_sol, hV₀⟩ := hu_c.2 s
        let dbl : C(unitInterval, unitInterval) :=
          ⟨fun τ ↦ ⟨min 1 (2 * (τ : ℝ)), Set.mem_Icc.mpr
            ⟨le_min zero_le_one (mul_nonneg zero_le_two (unitInterval.nonneg τ)),
              min_le_left _ _⟩⟩,
            Continuous.subtype_mk
              (continuous_const.min (continuous_const.mul continuous_subtypeVal)) _⟩
        let V : Set unitInterval := {τ : unitInterval | (τ : ℝ) < 1 / 2} ∩ dbl ⁻¹' V₀
        have hV_o : IsOpen V :=
          (isOpen_Iio.preimage continuous_subtypeVal).inter (hV₀_o.preimage dbl.continuous)
        have hdbl_t : dbl t = s :=
          Subtype.ext (by simp [dbl, s, halfLeftPt, min_eq_right (by linarith : 2 * (t : ℝ) ≤ 1)])
        have htV : t ∈ V := ⟨ht_lt, by simpa [hdbl_t] using hsV₀⟩
        have hγ_t : ((γ_c.trans σ) t : ℝ × ℝ) = (γ_c s : ℝ × ℝ) := htrans_le t ht_lt.le
        dsimp only
        rw [hγ_t]
        refine ⟨r₀, hr₀, Φ₀, C₀, V, htV, hV_o, hB₀, hC₀, hΦ₀_u, hΦ₀_sol, fun τ hτ ↦ ?_⟩
        have hτ_le : (τ : ℝ) ≤ 1 / 2 := hτ.1.le
        let τ2 : unitInterval := halfLeftPt τ hτ_le
        have hdbl_τ : dbl τ = τ2 := Subtype.ext
          (by simp [dbl, τ2, halfLeftPt, min_eq_right (by linarith : 2 * (τ : ℝ) ≤ 1)])
        have hτV₀ : τ2 ∈ V₀ := by rw [← hdbl_τ]; exact hτ.2
        refine ⟨?_, ?_⟩
        · rw [htrans_le τ hτ_le]; exact (hV₀ τ2 hτV₀).1
        · dsimp only [w]; simp only [hτ_le, ↓reduceDIte]
          rw [htrans_le τ hτ_le]; exact (hV₀ τ2 hτV₀).2
      · by_cases ht_gt : 1 / 2 < (t : ℝ)
        · let V : Set unitInterval := {τ : unitInterval | 1 / 2 < (τ : ℝ)} ∩
              (fun τ ↦ ((γ_c.trans σ) τ : ℝ × ℝ)) ⁻¹' Metric.ball c_pt.val r
          have hV_o : IsOpen V :=
            (isOpen_Ioi.preimage continuous_subtypeVal).inter
              (isOpen_ball.preimage (continuous_subtypeVal.comp (γ_c.trans σ).continuous))
          have hγ_t_mem : ((γ_c.trans σ) t : ℝ × ℝ) ∈ Metric.ball c_pt.val r := by
            rw [htrans_gt t (not_le.mpr ht_gt)]; exact hσ_ball _
          obtain ⟨r', hr', hr'_sub⟩ := Metric.isOpen_iff.mp isOpen_ball _ hγ_t_mem
          let V' : Set unitInterval :=
            V ∩ (fun τ ↦ ((γ_c.trans σ) τ : ℝ × ℝ)) ⁻¹' Metric.ball ((γ_c.trans σ) t : ℝ × ℝ) r'
          have hV'_o : IsOpen V' := hV_o.inter
            (isOpen_ball.preimage (continuous_subtypeVal.comp (γ_c.trans σ).continuous))
          have htV' : t ∈ V' := ⟨⟨ht_gt, hγ_t_mem⟩, mem_ball_self hr'⟩
          refine ⟨r', hr', Φ_loc, u_c 1, V', htV', hV'_o, hr'_sub.trans hball, hCc_unit,
            fun z hz ↦ hΦ_unit z (hr'_sub hz), hΦ_sol.mono hr'_sub, fun τ hτ ↦ ⟨hτ.2, ?_⟩⟩
          have hτ_nle : ¬ (τ : ℝ) ≤ 1 / 2 := not_le.mpr hτ.1.1
          dsimp only [w]; simp only [hτ_nle, ↓reduceDIte, htrans_gt τ hτ_nle]
        · have ht_half : (t : ℝ) = 1 / 2 := le_antisymm (not_lt.mp ht_gt) (not_lt.mp ht_lt)
          have hγ_half : ((γ_c.trans σ) t : ℝ × ℝ) = c_pt.val := by
            rw [htrans_le t (by linarith)]
            have h1 : halfLeftPt t (by linarith) = 1 :=
              Subtype.ext (by simp [halfLeftPt, ht_half])
            rw [h1]; exact congrArg Subtype.val γ_c.target
          obtain ⟨r₀, hr₀, Φ₀, C₀, V₀, h1V₀, hV₀_o, hB₀, hC₀, hΦ₀_u, hΦ₀_sol, hV₀⟩ := hu_c.2 1
          let r' := min r r₀
          have hr' : 0 < r' := lt_min hr hr₀
          have hsub_r : Metric.ball c_pt.val r' ⊆ Metric.ball c_pt.val r :=
            ball_subset_ball (min_le_left _ _)
          have hsub_r₀ : Metric.ball c_pt.val r' ⊆ Metric.ball (γ_c 1 : ℝ × ℝ) r₀ := by
            simpa [show (γ_c 1 : ℝ × ℝ) = c_pt.val from congrArg Subtype.val γ_c.target] using
              ball_subset_ball (min_le_right r r₀)
          let dbl : C(unitInterval, unitInterval) :=
            ⟨fun τ ↦ ⟨min 1 (2 * (τ : ℝ)), Set.mem_Icc.mpr
              ⟨le_min zero_le_one (mul_nonneg zero_le_two (unitInterval.nonneg τ)),
                min_le_left _ _⟩⟩,
              Continuous.subtype_mk
                (continuous_const.min (continuous_const.mul continuous_subtypeVal)) _⟩
          let V : Set unitInterval :=
            dbl ⁻¹' V₀ ∩ (fun τ ↦ ((γ_c.trans σ) τ : ℝ × ℝ)) ⁻¹' Metric.ball c_pt.val r'
          have hV_o : IsOpen V := (hV₀_o.preimage dbl.continuous).inter
            (isOpen_ball.preimage (continuous_subtypeVal.comp (γ_c.trans σ).continuous))
          have hdbl_t : dbl t = 1 := Subtype.ext (by simp [dbl, ht_half])
          have htV : t ∈ V := by
            refine ⟨by simpa [hdbl_t] using h1V₀, ?_⟩
            change ((γ_c.trans σ) t : ℝ × ℝ) ∈ Metric.ball c_pt.val r'
            rw [hγ_half]; exact mem_ball_self hr'
          have heq_ov : Set.EqOn (fun x ↦ Φ₀ x * C₀)
              (fun x ↦ Φ_loc x * u_c 1) (Metric.ball c_pt.val r') := by
            apply eqOn_of_isPfaffianMatrixSolutionOn isOpen_ball (convex_ball _ _).isPreconnected
              (mem_ball_self hr') (hM₁.continuousOn.mono (hsub_r.trans hball))
              (hM₂.continuousOn.mono (hsub_r.trans hball))
            · have hc₀ := (hV₀ 1 h1V₀).2
              dsimp only at hc₀
              have hγ1 : (γ_c 1 : ℝ × ℝ) = c_pt.val := congrArg Subtype.val γ_c.target
              change Φ₀ c_pt.val * C₀ = Φ_loc c_pt.val * u_c 1
              rw [← hγ1, ← hc₀, hγ1, hΦ_init, one_mul]
            · exact (isPfaffianMatrixSolutionOn_mul_const_hol hΦ₀_sol C₀).mono hsub_r₀
            · exact (isPfaffianMatrixSolutionOn_mul_const_hol hΦ_sol (u_c 1)).mono hsub_r
          refine ⟨r', hr', Φ_loc, u_c 1, V, htV, hV_o, ?_, hCc_unit, ?_, ?_, fun τ hτ ↦ ⟨?_, ?_⟩⟩
          · dsimp only; rw [hγ_half]; exact hsub_r.trans hball
          · intro z hz; dsimp only at hz; rw [hγ_half] at hz; exact hΦ_unit z (hsub_r hz)
          · dsimp only; rw [hγ_half]; exact hΦ_sol.mono hsub_r
          · dsimp only; rw [hγ_half]; exact hτ.2
          · by_cases hτ_le : (τ : ℝ) ≤ 1 / 2
            · let τ2 : unitInterval := halfLeftPt τ hτ_le
              have hdbl_τ : dbl τ = τ2 := Subtype.ext
                (by simp [dbl, τ2, halfLeftPt, min_eq_right (by linarith : 2 * (τ : ℝ) ≤ 1)])
              have hτV₀ : τ2 ∈ V₀ := by rw [← hdbl_τ]; exact hτ.1
              dsimp only [w]; simp only [hτ_le, ↓reduceDIte]
              rw [(hV₀ τ2 hτV₀).2]
              dsimp only [τ2]
              rw [← htrans_le τ hτ_le]
              exact heq_ov hτ.2
            · dsimp only [w]; simp only [hτ_le, ↓reduceDIte, htrans_gt τ hτ_le]
  have huniq := isPfaffianContinuation_unique hM₁.continuousOn hM₂.continuousOn
    (continuous_subtypeVal.comp (γ_c.trans σ).continuous)
    (pfaffianTransport_spec hU hM₁ hM₂ hint (γ_c.trans σ)) hw_cont
  have hw1 : w 1 = Φ_loc yU.val * u_c 1 := by
    have h1n : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    dsimp only [w]; simp only [h1n, ↓reduceDIte]
    have hhr1 : halfRightPt 1 h1n = 1 := Subtype.ext (by simp [halfRightPt]; norm_num)
    have hσ1 : (σ (halfRightPt 1 h1n) : ℝ × ℝ) = yU.val := by
      rw [hhr1]; exact congrArg Subtype.val σ.target
    rw [hσ1]
  exact (congrFun huniq 1).trans hw1

/-! ### 2. Global Frobenius Theorem on Simply Connected Open Domains -/

/-- Global Frobenius theorem (fundamental matrix version): on a simply connected open domain
`U ⊆ ℝ × ℝ` where `M₁, M₂` are real-analytic and `IsPfaffianIntegrableOn`, there exists a unique
invertible, jointly real-analytic fundamental matrix `Φ` solving `∂₁ Φ = M₁ * Φ`, `∂₂ Φ = M₂ * Φ`
with `Φ x₀ = 1`. -/
theorem exists_unique_pfaffian_fundamentalMatrix_simplyConnected_analytic
    {n : Type*} [Fintype n] [DecidableEq n] {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hU_sc : IsSimplyConnected U) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ U)
    (hM₂ : AnalyticOnNhd ℝ M₂ U) (hint : IsPfaffianIntegrableOn M₁ M₂ U) :
    ∃ Φ : ℝ × ℝ → Matrix n n ℂ, AnalyticOnNhd ℝ Φ U ∧ Φ x₀ = 1 ∧
      (∀ x ∈ U, IsUnit (Φ x)) ∧ IsPfaffianMatrixSolutionOn M₁ M₂ Φ U ∧
      ∀ Ψ : ℝ × ℝ → Matrix n n ℂ, Ψ x₀ = 1 → IsPfaffianMatrixSolutionOn M₁ M₂ Ψ U →
        Set.EqOn Ψ Φ U := by
  classical
  have : SimplyConnectedSpace U := hU_sc.simplyConnectedSpace
  let x₀U : U := ⟨x₀, hx₀⟩
  let γOf : ∀ x : ℝ × ℝ, ∀ hx : x ∈ U, Path x₀U ⟨x, hx⟩ :=
    fun x hx ↦ PathConnectedSpace.somePath x₀U ⟨x, hx⟩
  let Φ : ℝ × ℝ → Matrix n n ℂ := fun x ↦
    if hx : x ∈ U then pfaffianTransport hU hM₁ hM₂ hint (γOf x hx) 1 else 1
  have hΦ_path_indep : ∀ (x : ℝ × ℝ) (hx : x ∈ U) (γ : Path x₀U ⟨x, hx⟩),
      Φ x = pfaffianTransport hU hM₁ hM₂ hint γ 1 := fun x hx γ ↦ by
    simp only [Φ, hx, ↓reduceDIte]
    exact pfaffianTransport_homotopy_eq hU hM₁ hM₂ hint (SimplyConnectedSpace.paths_homotopic _ _)
  have hΦ_init : Φ x₀ = 1 := by
    rw [hΦ_path_indep x₀ hx₀ (Path.refl x₀U)]
    exact pfaffianTransport_refl hU hM₁ hM₂ hint x₀U
  have hΦ_unit : ∀ x ∈ U, IsUnit (Φ x) := fun x hx ↦ by
    simp only [Φ, hx, ↓reduceDIte]
    exact isPfaffianContinuation_isUnit (pfaffianTransport_spec hU hM₁ hM₂ hint (γOf x hx)) 1
  have hΦ_loc_eq : ∀ c ∈ U, ∃ r > (0 : ℝ), Metric.ball c r ⊆ U ∧
      ∃ Φ_loc : ℝ × ℝ → Matrix n n ℂ, AnalyticOnNhd ℝ Φ_loc (Metric.ball c r) ∧
        IsPfaffianMatrixSolutionOn M₁ M₂ Φ_loc (Metric.ball c r) ∧
        ∀ y ∈ Metric.ball c r, Φ y = Φ_loc y * Φ c := by
    intro c hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
    obtain ⟨Φ_loc, hΦ_an, hΦ_1, hΦ_u, hΦ_sol⟩ :=
      localBall_fundMat_exists hM₁ hM₂ hint hr hball (mem_ball_self hr)
    refine ⟨r, hr, hball, Φ_loc, hΦ_an, hΦ_sol, fun y hy ↦ ?_⟩
    have hseg_mem : ∀ t : unitInterval, (1 - (t : ℝ)) • c + (t : ℝ) • y ∈ Metric.ball c r :=
      fun t ↦ (convex_ball c r) (mem_ball_self hr) hy
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)
    let cU : U := ⟨c, hc⟩
    let yU : U := ⟨y, hball hy⟩
    let σ : Path cU yU :=
      { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • c + (t : ℝ) • y, hball (hseg_mem t)⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
            (continuous_subtypeVal.smul continuous_const)) _
        source' := Subtype.ext (by simp [cU])
        target' := Subtype.ext (by simp [yU]) }
    have heq := pfaffianTransport_trans_ball hU hM₁ hM₂ hint (γOf c hc) hr hball hΦ_1 hΦ_u hΦ_sol
      σ hseg_mem
    rw [hΦ_path_indep y (hball hy) ((γOf c hc).trans σ), heq, hΦ_path_indep c hc (γOf c hc)]
  have hΦ_an : AnalyticOnNhd ℝ Φ U := fun c hc ↦ by
    obtain ⟨r, hr, _, Φ_loc, hΦ_an_loc, -, hloc⟩ := hΦ_loc_eq c hc
    have hmul_an : AnalyticAt ℝ (fun y ↦ Φ_loc y * Φ c) c :=
      analyticAt_matrix_mul_hol (hΦ_an_loc c (mem_ball_self hr)) analyticAt_const
    exact hmul_an.congr (Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr))
      fun y hy ↦ (hloc y hy).symm)
  have hΦ_sol : IsPfaffianMatrixSolutionOn M₁ M₂ Φ U :=
    (isPfaffianMatrixSolutionOn_iff M₁ M₂ Φ U).mpr fun c hc ↦ by
      obtain ⟨r, hr, _, Φ_loc, -, hΦ_sol_loc, hloc⟩ := hΦ_loc_eq c hc
      have hmul_sol := ((isPfaffianMatrixSolutionOn_iff M₁ M₂
        (fun x ↦ Φ_loc x * Φ c) (Metric.ball c r)).mp
        (isPfaffianMatrixSolutionOn_mul_const_hol hΦ_sol_loc (Φ c))) c (mem_ball_self hr)
      have hloc_c := hloc c (mem_ball_self hr)
      refine ⟨(hmul_sol.1.congr_of_eventuallyEq ?_).congr_deriv (by rw [← hloc_c]),
        (hmul_sol.2.congr_of_eventuallyEq ?_).congr_deriv (by rw [← hloc_c])⟩
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := c.1) hr)] with t ht
        exact hloc (t, c.2) (by rw [ball_prod_eq_hol]; exact ⟨ht, mem_ball_self hr⟩)
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := c.2) hr)] with s hs
        exact hloc (c.1, s) (by rw [ball_prod_eq_hol]; exact ⟨mem_ball_self hr, hs⟩)
  exact ⟨Φ, hΦ_an, hΦ_init, hΦ_unit, hΦ_sol, fun Ψ hΨ0 hΨsol ↦
    eqOn_of_isPfaffianMatrixSolutionOn hU
      hU_sc.isPathConnected.isConnected.isPreconnected hx₀
      hM₁.continuousOn hM₂.continuousOn (hΨ0.trans hΦ_init.symm) hΨsol hΦ_sol⟩

/-- Global Frobenius theorem (vector Cauchy problem): on a simply connected open domain `U ⊆ ℝ × ℝ`
where `M₁, M₂` are real-analytic and `IsPfaffianIntegrableOn`, there exists a unique jointly
real-analytic solution `v` with `v x₀ = v₀`. -/
theorem exists_unique_pfaffian_simplyConnected_analytic {n : Type*} [Fintype n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hU_sc : IsSimplyConnected U) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ U) (hM₂ : AnalyticOnNhd ℝ M₂ U)
    (hint : IsPfaffianIntegrableOn M₁ M₂ U) (v₀ : n → ℂ) :
    ∃ v : ℝ × ℝ → n → ℂ, AnalyticOnNhd ℝ v U ∧ v x₀ = v₀ ∧
      IsPfaffianSolutionOn M₁ M₂ v U ∧
      ∀ w : ℝ × ℝ → n → ℂ, w x₀ = v₀ → IsPfaffianSolutionOn M₁ M₂ w U → Set.EqOn w v U := by
  classical
  obtain ⟨Φ, hΦ_an, hΦ_init, -, hΦ_sol, -⟩ :=
    exists_unique_pfaffian_fundamentalMatrix_simplyConnected_analytic hU hU_sc hx₀ hM₁ hM₂ hint
  let v : ℝ × ℝ → n → ℂ := fun x ↦ Φ x *ᵥ v₀
  have hv_an : AnalyticOnNhd ℝ v U := fun x hx ↦
    analyticAt_matrix_mulVec_hol (hΦ_an x hx) analyticAt_const
  have hv_init : v x₀ = v₀ := by simp [v, hΦ_init]
  have hv_sol : IsPfaffianSolutionOn M₁ M₂ v U :=
    (isPfaffianSolutionOn_iff M₁ M₂ v U).mpr fun x hx ↦
      ⟨by
        simpa [v, Matrix.mulVec_mulVec] using hasDerivAt_matrix_mulVec_const_hol
          (((isPfaffianMatrixSolutionOn_iff M₁ M₂ Φ U).mp hΦ_sol) x hx).1,
       by
        simpa [v, Matrix.mulVec_mulVec] using hasDerivAt_matrix_mulVec_const_hol
          (((isPfaffianMatrixSolutionOn_iff M₁ M₂ Φ U).mp hΦ_sol) x hx).2⟩
  refine ⟨v, hv_an, hv_init, hv_sol, fun w hw0 hwsol ↦
    eqOn_of_isPfaffianSolutionOn hU
      hU_sc.isPathConnected.isConnected.isPreconnected hx₀
      hM₁.continuousOn hM₂.continuousOn (hw0.trans hv_init.symm) hwsol hv_sol⟩

/-! ### 3. Rectangle Boundary Holonomy and Periodic-Edge Cancelation -/

/-- Rectangle holonomy commutation law for an integrable analytic Pfaffian system on an open
rectangle `I₁ ×ˢ I₂`: traversing bottom-then-right (`V_right b₂ * H_bot b₁`) equals traversing
left-then-top (`H_top b₁ * V_left b₂`), and both boundary monodromies are invertible. -/
theorem rectangle_monodromy_comm {n : Type*} [Fintype n] [DecidableEq n]
    {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ I₁) (hb₁ : b₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hb₂ : b₂ ∈ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂))
    {H_bot V_right V_left H_top : ℝ → Matrix n n ℂ}
    (hHb_0 : H_bot a₁ = 1) (hHb_ode : ∀ t ∈ I₁, HasDerivAt H_bot (M₁ (t, a₂) * H_bot t) t)
    (hVr_0 : V_right a₂ = 1) (hVr_ode : ∀ s ∈ I₂, HasDerivAt V_right (M₂ (b₁, s) * V_right s) s)
    (hVl_0 : V_left a₂ = 1) (hVl_ode : ∀ s ∈ I₂, HasDerivAt V_left (M₂ (a₁, s) * V_left s) s)
    (hHt_0 : H_top a₁ = 1) (hHt_ode : ∀ t ∈ I₁, HasDerivAt H_top (M₁ (t, b₂) * H_top t) t) :
    V_right b₂ * H_bot b₁ = H_top b₁ * V_left b₂ ∧
      IsUnit (H_bot b₁) ∧ IsUnit (V_left b₂) := by
  have hpt : (a₁, a₂) ∈ I₁ ×ˢ I₂ := ⟨ha₁, ha₂⟩
  obtain ⟨Φ, -, hΦ_init, hΦ_unit, hΦ_sol, -⟩ :=
    exists_unique_pfaffian_fundamentalMatrix_rectangle_analytic hI₁ hI₁_conv hI₂ hI₂_conv
      hpt hM₁ hM₂ hint
  have hΦ_sol' := (isPfaffianMatrixSolutionOn_iff M₁ M₂ Φ (I₁ ×ˢ I₂)).mp hΦ_sol
  have hM₁_bot : ContinuousOn (fun t ↦ M₁ (t, a₂)) I₁ :=
    hM₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, ha₂⟩
  have hM₁_top : ContinuousOn (fun t ↦ M₁ (t, b₂)) I₁ :=
    hM₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hb₂⟩
  have hM₂_left : ContinuousOn (fun s ↦ M₂ (a₁, s)) I₂ :=
    hM₂.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ha₁, hs⟩
  have hM₂_right : ContinuousOn (fun s ↦ M₂ (b₁, s)) I₂ :=
    hM₂.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hb₁, hs⟩
  have hbot : Φ (b₁, a₂) = H_bot b₁ :=
    eqOn_of_hasDerivAt_matrix_linearODE hI₁_conv ha₁ hM₁_bot
      (Y₁ := fun t ↦ Φ (t, a₂)) (Y₂ := H_bot) (hΦ_init.trans hHb_0.symm)
      (fun t ht ↦ (hΦ_sol' (t, a₂) ⟨ht, ha₂⟩).1) hHb_ode hb₁
  have hleft : Φ (a₁, b₂) = V_left b₂ :=
    eqOn_of_hasDerivAt_matrix_linearODE hI₂_conv ha₂ hM₂_left
      (Y₁ := fun s ↦ Φ (a₁, s)) (Y₂ := V_left) (hΦ_init.trans hVl_0.symm)
      (fun s hs ↦ (hΦ_sol' (a₁, s) ⟨ha₁, hs⟩).2) hVl_ode hb₂
  have hright : Φ (b₁, b₂) = V_right b₂ * Φ (b₁, a₂) :=
    eqOn_of_hasDerivAt_matrix_linearODE hI₂_conv ha₂ hM₂_right
      (Y₁ := fun s ↦ Φ (b₁, s)) (Y₂ := fun s ↦ V_right s * Φ (b₁, a₂)) (by simp [hVr_0])
      (fun s hs ↦ (hΦ_sol' (b₁, s) ⟨hb₁, hs⟩).2)
      (fun s hs ↦ by
        simpa [Matrix.mul_assoc] using
          hasDerivAt_matrix_mul_const_hol (C := Φ (b₁, a₂)) (hVr_ode s hs))
      hb₂
  have htop : Φ (b₁, b₂) = H_top b₁ * Φ (a₁, b₂) :=
    eqOn_of_hasDerivAt_matrix_linearODE hI₁_conv ha₁ hM₁_top
      (Y₁ := fun t ↦ Φ (t, b₂)) (Y₂ := fun t ↦ H_top t * Φ (a₁, b₂)) (by simp [hHt_0])
      (fun t ht ↦ (hΦ_sol' (t, b₂) ⟨ht, hb₂⟩).1)
      (fun t ht ↦ by
        simpa [Matrix.mul_assoc] using
          hasDerivAt_matrix_mul_const_hol (C := Φ (a₁, b₂)) (hHt_ode t ht))
      hb₁
  refine ⟨?_, hbot ▸ hΦ_unit (b₁, a₂) ⟨hb₁, ha₂⟩, hleft ▸ hΦ_unit (a₁, b₂) ⟨ha₁, hb₂⟩⟩
  calc
    V_right b₂ * H_bot b₁ = V_right b₂ * Φ (b₁, a₂) := by rw [hbot]
    _ = Φ (b₁, b₂) := hright.symm
    _ = H_top b₁ * Φ (a₁, b₂) := htop
    _ = H_top b₁ * V_left b₂ := by rw [hleft]

/-- When the vertical generator agrees on the left and right edges (`M₂ (b₁, s) = M₂ (a₁, s)`),
the top and bottom horizontal monodromies are conjugate:
`H_top b₁ = V_left b₂ * H_bot b₁ * (V_left b₂)⁻¹`. -/
theorem horizontal_monodromy_conj_of_periodic_vertical {n : Type*} [Fintype n] [DecidableEq n]
    {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ I₁) (hb₁ : b₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hb₂ : b₂ ∈ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂))
    (hper_v : ∀ s ∈ I₂, M₂ (b₁, s) = M₂ (a₁, s))
    {H_bot V_right V_left H_top : ℝ → Matrix n n ℂ}
    (hHb_0 : H_bot a₁ = 1) (hHb_ode : ∀ t ∈ I₁, HasDerivAt H_bot (M₁ (t, a₂) * H_bot t) t)
    (hVr_0 : V_right a₂ = 1) (hVr_ode : ∀ s ∈ I₂, HasDerivAt V_right (M₂ (b₁, s) * V_right s) s)
    (hVl_0 : V_left a₂ = 1) (hVl_ode : ∀ s ∈ I₂, HasDerivAt V_left (M₂ (a₁, s) * V_left s) s)
    (hHt_0 : H_top a₁ = 1) (hHt_ode : ∀ t ∈ I₁, HasDerivAt H_top (M₁ (t, b₂) * H_top t) t) :
    V_left b₂ * H_bot b₁ = H_top b₁ * V_left b₂ ∧
      H_top b₁ = V_left b₂ * H_bot b₁ * (V_left b₂)⁻¹ := by
  obtain ⟨hcomm, -, hVl_u⟩ := rectangle_monodromy_comm hI₁ hI₁_conv hI₂ hI₂_conv ha₁ hb₁ ha₂ hb₂
    hM₁ hM₂ hint hHb_0 hHb_ode hVr_0 hVr_ode hVl_0 hVl_ode hHt_0 hHt_ode
  have hM₂_left : ContinuousOn (fun s ↦ M₂ (a₁, s)) I₂ :=
    hM₂.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ha₁, hs⟩
  have hV_eq : V_right b₂ = V_left b₂ :=
    eqOn_of_hasDerivAt_matrix_linearODE hI₂_conv ha₂ hM₂_left (hVr_0.trans hVl_0.symm)
      (fun s hs ↦ by simpa [hper_v s hs] using hVr_ode s hs) hVl_ode hb₂
  rw [hV_eq] at hcomm
  refine ⟨hcomm, ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hVl_u
  calc
    H_top b₁ = H_top b₁ * (V_left b₂ * (V_left b₂)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (H_top b₁ * V_left b₂) * (V_left b₂)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = V_left b₂ * H_bot b₁ * (V_left b₂)⁻¹ := by rw [← hcomm]

/-- Scalar monodromy preservation under periodic vertical edges: if `H_bot b₁ *ᵥ v₀ = α • v₀`
and `M₂ (b₁, s) = M₂ (a₁, s)` on `I₂`, then
`H_top b₁ *ᵥ (V_left b₂ *ᵥ v₀) = α • (V_left b₂ *ᵥ v₀)`. -/
theorem horizontal_monodromy_eigenvalue_of_periodic_vertical {n : Type*} [Fintype n]
    [DecidableEq n] {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ I₁) (hb₁ : b₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hb₂ : b₂ ∈ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂))
    (hper_v : ∀ s ∈ I₂, M₂ (b₁, s) = M₂ (a₁, s))
    {H_bot V_right V_left H_top : ℝ → Matrix n n ℂ}
    (hHb_0 : H_bot a₁ = 1) (hHb_ode : ∀ t ∈ I₁, HasDerivAt H_bot (M₁ (t, a₂) * H_bot t) t)
    (hVr_0 : V_right a₂ = 1) (hVr_ode : ∀ s ∈ I₂, HasDerivAt V_right (M₂ (b₁, s) * V_right s) s)
    (hVl_0 : V_left a₂ = 1) (hVl_ode : ∀ s ∈ I₂, HasDerivAt V_left (M₂ (a₁, s) * V_left s) s)
    (hHt_0 : H_top a₁ = 1) (hHt_ode : ∀ t ∈ I₁, HasDerivAt H_top (M₁ (t, b₂) * H_top t) t)
    {v₀ : n → ℂ} {α : ℂ} (heig : H_bot b₁ *ᵥ v₀ = α • v₀) :
    H_top b₁ *ᵥ (V_left b₂ *ᵥ v₀) = α • (V_left b₂ *ᵥ v₀) := by
  have hconj := (horizontal_monodromy_conj_of_periodic_vertical hI₁ hI₁_conv hI₂ hI₂_conv ha₁ hb₁
    ha₂ hb₂ hM₁ hM₂ hint hper_v hHb_0 hHb_ode hVr_0 hVr_ode hVl_0 hVl_ode hHt_0 hHt_ode).1
  calc
    H_top b₁ *ᵥ (V_left b₂ *ᵥ v₀) = (H_top b₁ * V_left b₂) *ᵥ v₀ :=
      Matrix.mulVec_mulVec v₀ (H_top b₁) (V_left b₂)
    _ = (V_left b₂ * H_bot b₁) *ᵥ v₀ := by rw [← hconj]
    _ = V_left b₂ *ᵥ (H_bot b₁ *ᵥ v₀) := (Matrix.mulVec_mulVec v₀ (V_left b₂) (H_bot b₁)).symm
    _ = V_left b₂ *ᵥ (α • v₀) := by rw [heig]
    _ = α • (V_left b₂ *ᵥ v₀) := Matrix.mulVec_smul _ _ _

/-- When the horizontal generator agrees on the bottom and top edges
(`M₁ (t, b₂) = M₁ (t, a₂)`), the right and left vertical monodromies are conjugate:
`V_right b₂ = H_bot b₁ * V_left b₂ * (H_bot b₁)⁻¹`. -/
theorem vertical_monodromy_conj_of_periodic_horizontal {n : Type*} [Fintype n] [DecidableEq n]
    {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ I₁) (hb₁ : b₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hb₂ : b₂ ∈ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂))
    (hper_h : ∀ t ∈ I₁, M₁ (t, b₂) = M₁ (t, a₂))
    {H_bot V_right V_left H_top : ℝ → Matrix n n ℂ}
    (hHb_0 : H_bot a₁ = 1) (hHb_ode : ∀ t ∈ I₁, HasDerivAt H_bot (M₁ (t, a₂) * H_bot t) t)
    (hVr_0 : V_right a₂ = 1) (hVr_ode : ∀ s ∈ I₂, HasDerivAt V_right (M₂ (b₁, s) * V_right s) s)
    (hVl_0 : V_left a₂ = 1) (hVl_ode : ∀ s ∈ I₂, HasDerivAt V_left (M₂ (a₁, s) * V_left s) s)
    (hHt_0 : H_top a₁ = 1) (hHt_ode : ∀ t ∈ I₁, HasDerivAt H_top (M₁ (t, b₂) * H_top t) t) :
    V_right b₂ * H_bot b₁ = H_bot b₁ * V_left b₂ ∧
      V_right b₂ = H_bot b₁ * V_left b₂ * (H_bot b₁)⁻¹ := by
  obtain ⟨hcomm, hHb_u, -⟩ := rectangle_monodromy_comm hI₁ hI₁_conv hI₂ hI₂_conv ha₁ hb₁ ha₂ hb₂
    hM₁ hM₂ hint hHb_0 hHb_ode hVr_0 hVr_ode hVl_0 hVl_ode hHt_0 hHt_ode
  have hM₁_bot : ContinuousOn (fun t ↦ M₁ (t, a₂)) I₁ :=
    hM₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, ha₂⟩
  have hH_eq : H_top b₁ = H_bot b₁ :=
    eqOn_of_hasDerivAt_matrix_linearODE hI₁_conv ha₁ hM₁_bot (hHt_0.trans hHb_0.symm)
      (fun t ht ↦ by simpa [hper_h t ht] using hHt_ode t ht) hHb_ode hb₁
  rw [hH_eq] at hcomm
  refine ⟨hcomm, ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hHb_u
  calc
    V_right b₂ = V_right b₂ * (H_bot b₁ * (H_bot b₁)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (V_right b₂ * H_bot b₁) * (H_bot b₁)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = H_bot b₁ * V_left b₂ * (H_bot b₁)⁻¹ := by rw [hcomm]

/-- Scalar monodromy preservation under periodic horizontal edges: if `V_left b₂ *ᵥ v₀ = α • v₀`
and `M₁ (t, b₂) = M₁ (t, a₂)` on `I₁`, then
`V_right b₂ *ᵥ (H_bot b₁ *ᵥ v₀) = α • (H_bot b₁ *ᵥ v₀)`. -/
theorem vertical_monodromy_eigenvalue_of_periodic_horizontal {n : Type*} [Fintype n]
    [DecidableEq n] {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ I₁) (hb₁ : b₁ ∈ I₁) (ha₂ : a₂ ∈ I₂) (hb₂ : b₂ ∈ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂))
    (hper_h : ∀ t ∈ I₁, M₁ (t, b₂) = M₁ (t, a₂))
    {H_bot V_right V_left H_top : ℝ → Matrix n n ℂ}
    (hHb_0 : H_bot a₁ = 1) (hHb_ode : ∀ t ∈ I₁, HasDerivAt H_bot (M₁ (t, a₂) * H_bot t) t)
    (hVr_0 : V_right a₂ = 1) (hVr_ode : ∀ s ∈ I₂, HasDerivAt V_right (M₂ (b₁, s) * V_right s) s)
    (hVl_0 : V_left a₂ = 1) (hVl_ode : ∀ s ∈ I₂, HasDerivAt V_left (M₂ (a₁, s) * V_left s) s)
    (hHt_0 : H_top a₁ = 1) (hHt_ode : ∀ t ∈ I₁, HasDerivAt H_top (M₁ (t, b₂) * H_top t) t)
    {v₀ : n → ℂ} {α : ℂ} (heig : V_left b₂ *ᵥ v₀ = α • v₀) :
    V_right b₂ *ᵥ (H_bot b₁ *ᵥ v₀) = α • (H_bot b₁ *ᵥ v₀) := by
  have hconj := (vertical_monodromy_conj_of_periodic_horizontal hI₁ hI₁_conv hI₂ hI₂_conv ha₁ hb₁
    ha₂ hb₂ hM₁ hM₂ hint hper_h hHb_0 hHb_ode hVr_0 hVr_ode hVl_0 hVl_ode hHt_0 hHt_ode).1
  calc
    V_right b₂ *ᵥ (H_bot b₁ *ᵥ v₀) = (V_right b₂ * H_bot b₁) *ᵥ v₀ :=
      Matrix.mulVec_mulVec v₀ (V_right b₂) (H_bot b₁)
    _ = (H_bot b₁ * V_left b₂) *ᵥ v₀ := by rw [hconj]
    _ = H_bot b₁ *ᵥ (V_left b₂ *ᵥ v₀) := (Matrix.mulVec_mulVec v₀ (H_bot b₁) (V_left b₂)).symm
    _ = H_bot b₁ *ᵥ (α • v₀) := by rw [heig]
    _ = α • (H_bot b₁ *ᵥ v₀) := Matrix.mulVec_smul _ _ _

end ODE
