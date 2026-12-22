module

public import PaperLib.Probability.RandomMatrixUniversality.GueRadialLaplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Exact Joint Eigenvalue Density for `A + √t GUE(N)`

This module establishes the exact Harish-Chandra--Itzykson--Zuber / Brézin--Hikami determinantal
joint eigenvalue density formula for additive GUE perturbations `A + √t G` of a deterministic
`N × N` Hermitian matrix `A`:

* `wFun_eq_integral_diagonal`: uniqueness of the `N`-dimensional heat equation for
  `Δ(a) · E[φ(λ(diag(a) + √t G))]` via Gaussian integration by parts;
* `integral_symmetric_eigenvalues_add_gue_diagonal_of_injective`: exact determinantal joint
  eigenvalue density for `diag(a) + √t GUE(N)` with distinct diagonal entries `a`;
* `integral_symmetric_eigenvalues_add_gue_of_injective`: unitary-invariance extension to any
  Hermitian matrix `A` with distinct eigenvalues.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Uniqueness via Gaussian integration by parts and main density theorem -/

section Uniqueness

private lemma integrable_pow_norm_stdGaussPi (N k : ℕ) :
    Integrable (fun z : Fin N → ℝ ↦ (1 + ‖z‖) ^ k) (stdGaussPi (Fin N)) := by
  have h1d : Integrable (fun u : ℝ ↦ (1 + |u|) ^ k) (gaussianReal 0 1) := by
    have hmem : MemLp (fun u : ℝ ↦ 1 + |u|) (k : ℝ≥0) (gaussianReal 0 1) :=
      (memLp_const 1).add (memLp_id_gaussianReal (k : ℝ≥0)).norm
    exact (hmem.integrable_norm_rpow' (p := k)).congr (ae_of_all _ fun u ↦ by
      dsimp only
      rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)])
  rw [stdGaussPi_eq_pi]
  refine (Integrable.fintype_prod (μ := fun _ : Fin N ↦ gaussianReal 0 1) fun _ ↦ h1d).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 + ‖z‖) ^ k ≤ (∏ j : Fin N, (1 + |z j|)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by simpa using one_add_sum_le_prod 1 zero_le_one z) k
    _ = ∏ j : Fin N, (1 + |z j|) ^ k := (Finset.prod_pow _ _ _).symm

private lemma integral_coord_mul_stdGaussPi {N : ℕ} (hN : 0 < N) (i : Fin N)
    {f f' : (Fin N → ℝ) → ℝ}
    (hdiff : ∀ x, HasDerivAt (fun r ↦ f (Function.update x i r)) (f' x) (x i))
    (hxf : Integrable (fun x ↦ x i * f x) (stdGaussPi (Fin N)))
    (hf' : Integrable f' (stdGaussPi (Fin N))) :
    ∫ x, x i * f x ∂stdGaussPi (Fin N) = ∫ x, f' x ∂stdGaussPi (Fin N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp_symm := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i).symm
  rw [stdGaussPi_eq_pi] at hxf hf' ⊢
  have hxf_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ p.1 * f (i.insertNth p.1 p.2))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
    simpa [Function.comp_def, e] using
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hxf
  have hf'_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f' (i.insertNth p.1 p.2))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
    simpa [Function.comp_def, e] using
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf'
  rw [← hmp_symm.integral_comp' (g := fun x ↦ x i * f x), ← hmp_symm.integral_comp' (g := f')]
  have hsimp1 : (fun x : ℝ × (Fin n → ℝ) ↦ (e.symm x) i * f (e.symm x)) =
      fun p : ℝ × (Fin n → ℝ) ↦ p.1 * f (i.insertNth p.1 p.2) := by
    ext ⟨r, y⟩; simp [e]
  have hsimp2 : (fun x : ℝ × (Fin n → ℝ) ↦ f' (e.symm x)) =
      fun p : ℝ × (Fin n → ℝ) ↦ f' (i.insertNth p.1 p.2) := by
    ext ⟨r, y⟩; simp [e]
  change ∫ x, (e.symm x) i * f (e.symm x) ∂_ = ∫ x, f' (e.symm x) ∂_
  rw [hsimp1, hsimp2, integral_prod_symm _ hxf_p, integral_prod_symm _ hf'_p]
  refine integral_congr_ae ?_
  filter_upwards [hxf_p.prod_left_ae, hf'_p.prod_left_ae] with y hy_xf hy_f'
  have h1d (r : ℝ) : HasDerivAt (fun u ↦ f (i.insertNth u y)) (f' (i.insertNth r y)) r := by
    have h := hdiff (i.insertNth r y); rw [Fin.insertNth_apply_same] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ congrArg f (by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp))
  have hder : deriv (fun u ↦ f (i.insertNth u y)) = fun r ↦ f' (i.insertNth r y) :=
    funext fun r ↦ (h1d r).deriv
  have hstein := integral_mul_eq_integral_deriv_gaussianReal (fun u ↦ f (i.insertNth u y))
    (fun r ↦ (h1d r).differentiableAt) hy_xf (by rwa [hder])
  rwa [hder] at hstein

private lemma hasDerivAt_wD1_update {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (hφ_cont : Continuous φ) {M : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ M)
    (i : Fin N) {τ : ℝ} (hτ : 0 < τ) (b : Fin N → ℝ) :
    HasDerivAt (fun u ↦ wD1 φ i τ (Function.update b i u)) (wD2 φ i τ b) (b i) := by
  let ψ : (Fin N × Fin N → ℝ) → ℝ := fun z ↦ φ (eigMap N z)
  have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_eigMap N)
  have hψ_bdd : ∀ z, |ψ z| ≤ M := fun _ ↦ hφ_bdd _
  have hhs : HasDerivAt (fun u ↦ heatSemigroup ψ τ (diagCoord N (Function.update b i u)))
      (Real.sqrt N * heatD1 ψ (i, i) τ (diagCoord N b)) (b i) := by
    let ξ' : ℝ → Fin N × Fin N → ℝ := fun _ p ↦ if p = (i, i) then Real.sqrt N else 0
    have h := hasDerivAt_heatSemigroup_comp hψ_cont hψ_bdd (τ := fun _ ↦ τ)
      (ξ := fun u ↦ diagCoord N (Function.update b i u)) (τ' := fun _ ↦ 0) (ξ' := ξ')
      (r₀ := b i) (s := univ) Filter.univ_mem (fun r _ ↦ hasDerivAt_const r τ)
      (fun r _ ⟨r₁, r₂⟩ ↦ by
        simp only [diagCoord_apply, ξ']
        by_cases h1 : r₁ = r₂
        · subst h1; by_cases h2 : r₁ = i
          · subst h2; simpa using (hasDerivAt_id r).const_mul (Real.sqrt N)
          · simpa [h2, Function.update_of_ne h2] using hasDerivAt_const r (Real.sqrt N * b r₁)
        · exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by simp [h1])
            |>.congr_deriv (by
              rw [ite_eq_right (show (r₁, r₂) ≠ (i, i) from fun h ↦ h1 (by cases h; rfl))]))
      hτ ⟨Real.sqrt N, Real.sqrt_nonneg _, fun _ _ ↦ ⟨by simp, fun p ↦ by
        dsimp only [ξ']; split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]⟩⟩
    simpa [ξ', Function.update_eq_self] using h
  have hd1_u : HasDerivAt (fun u ↦ heatD1 ψ (i, i) τ (diagCoord N (Function.update b i u)))
      (Real.sqrt N * heatD2 ψ (i, i) τ (diagCoord N b)) (b i) := by
    have h1 : HasDerivAt (fun s ↦ heatD1 ψ (i, i) τ (Function.update (diagCoord N b) (i, i) s))
        (heatD2 ψ (i, i) τ (diagCoord N b)) (Real.sqrt N * b i) := by
      simpa [diagCoord_apply] using
        hasDerivAt_heatD1_update hψ_cont hψ_bdd (i, i) hτ (diagCoord N b)
    have h2 : HasDerivAt (fun u ↦ Real.sqrt N * u) (Real.sqrt N) (b i) := by
      simpa using (hasDerivAt_id (b i)).const_mul (Real.sqrt N)
    refine ((h1.comp (b i) h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_def]; congr 1; ext ⟨r₁, r₂⟩
      by_cases h1 : r₁ = r₂
      · subst h1; by_cases h2 : r₁ = i
        · subst h2; simp [diagCoord_apply]
        · have hne : (r₁, r₁) ≠ (i, i) := fun h ↦ h2 (by cases h; rfl)
          rw [Function.update_of_ne hne]; simp [diagCoord_apply, Function.update_of_ne h2]
      · have hne : (r₁, r₂) ≠ (i, i) := fun h ↦ h1 (by cases h; rfl)
        rw [Function.update_of_ne hne]; simp [diagCoord_apply, h1])).congr_deriv (by ring)
  have hsum : HasDerivAt (fun u ↦ wD1 φ i τ (Function.update b i u)) _ (b i) :=
    (((hasDerivAt_vandD1_update i b).mul hhs).add
      ((hasDerivAt_vandermondeProd_update i b).mul
        (hd1_u.const_mul (Real.sqrt N)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ wD1_eq φ i τ (Function.update b i u))
  refine hsum.congr_deriv ?_
  rw [wD2_eq]; simp only [Function.update_eq_self]
  have hsqN : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
  calc _ = vandD2 i b * heatSemigroup ψ τ (diagCoord N b) +
        2 * vandD1 i b * (Real.sqrt N * heatD1 ψ (i, i) τ (diagCoord N b)) +
        vandermondeProd b *
          ((Real.sqrt N * Real.sqrt N) * heatD2 ψ (i, i) τ (diagCoord N b)) := by ring
    _ = _ := by rw [hsqN]

private lemma wFun_deriv_and_bounds {N : ℕ} (hN : 0 < N) {φ : (Fin N → ℝ) → ℝ}
    (hφ_cont : Continuous φ) {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ x, |φ x| ≤ M)
    {t : ℝ} (a : Fin N → ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 t) :
    HasDerivAt (fun s ↦ ∫ z : Fin N → ℝ, wFun φ (t - s) (a + Real.sqrt (s / N) • z)
      ∂stdGaussPi (Fin N)) 0 s₀ := by
  let ψ : (Fin N × Fin N → ℝ) → ℝ := fun z ↦ φ (eigMap N z)
  have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_eigMap N)
  have hψ_bdd : ∀ z, |ψ z| ≤ M := fun _ ↦ hφ_bdd _
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let s_nhds : Set ℝ := Ioo (s₀ / 2) ((s₀ + t) / 2)
  have hs_mem : s_nhds ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith [hs₀.1]) (by linarith [hs₀.2])
  have htau_min : 0 < (t - s₀) / 2 := by linarith [hs₀.2]
  have htau_ge : ∀ s ∈ s_nhds, (t - s₀) / 2 < t - s := fun _ hs ↦ by linarith [hs.2]
  have hs_pos : ∀ s ∈ s_nhds, 0 < s := fun _ hs ↦ by linarith [hs.1, hs₀.1]
  let A_c : ℝ := max 1 (1 + 2 * ‖a‖ + 2 * Real.sqrt (t / N))
  have hpow_lin (s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (z : Fin N → ℝ) :
      (1 + 2 * ‖a + Real.sqrt (s / N) • z‖) ^ (N * N) ≤
        A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N) := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
    have hsr : Real.sqrt (s / N) ≤ Real.sqrt (t / N) := Real.sqrt_le_sqrt (by gcongr)
    have hsm : ‖Real.sqrt (s / N) • z‖ ≤ Real.sqrt (t / N) * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr
    have htri : ‖a + Real.sqrt (s / N) • z‖ ≤ ‖a‖ + Real.sqrt (t / N) * ‖z‖ := by
      linarith [norm_add_le a (Real.sqrt (s / N) • z), hsm]
    have hle1 : 1 + 2 * ‖a‖ ≤ A_c :=
      le_trans (by linarith [Real.sqrt_nonneg (t / N)]) (le_max_right _ _)
    have hle2 : 2 * Real.sqrt (t / N) ≤ A_c :=
      le_trans (by linarith [norm_nonneg a]) (le_max_right _ _)
    nlinarith [norm_nonneg z]
  let B1 : ℝ := (Real.sqrt ((t - s₀) / 2))⁻¹ *
    (M * ∑ p : Fin N × Fin N, ∫ g, |g p| ∂stdGaussPi _)
  let B2 : ℝ := ((t - s₀) / 2)⁻¹ *
    (M * ∑ p : Fin N × Fin N, ∫ g, |g p ^ 2 - 1| ∂stdGaussPi _)
  have hB1_nn : 0 ≤ B1 := mul_nonneg (by positivity) (mul_nonneg hM
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
  have hB2_nn : 0 ≤ B2 := mul_nonneg (by positivity) (mul_nonneg hM
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
  have hd1_le (p : Fin N × Fin N) (s : ℝ) (hs : s ∈ s_nhds) (b : Fin N → ℝ) :
      |heatD1 ψ p (t - s) (diagCoord N b)| ≤ B1 :=
    (abs_heatD1_le hψ_bdd p (by linarith [htau_ge s hs]) _).trans <| mul_le_mul
      (inv_anti₀ (Real.sqrt_pos.mpr htau_min) (Real.sqrt_le_sqrt (htau_ge s hs).le))
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun q : Fin N × Fin N ↦ ∫ g, |g q| ∂stdGaussPi _)
          (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ p)) hM)
      (mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)) (by positivity)
  have hd2_le (p : Fin N × Fin N) (s : ℝ) (hs : s ∈ s_nhds) (b : Fin N → ℝ) :
      |heatD2 ψ p (t - s) (diagCoord N b)| ≤ B2 :=
    (abs_heatD2_le hψ_bdd p (by linarith [htau_ge s hs]) _).trans <| mul_le_mul
      (inv_anti₀ htau_min (htau_ge s hs).le)
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun q : Fin N × Fin N ↦ ∫ g, |g q ^ 2 - 1| ∂stdGaussPi _)
          (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ p)) hM)
      (mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)) (by positivity)
  have hwd1_bd (i : Fin N) (s : ℝ) (hs : s ∈ s_nhds) (z : Fin N → ℝ) :
      |wD1 φ i (t - s) (a + Real.sqrt (s / N) • z)| ≤
        ((N : ℝ) * M + Real.sqrt N * B1) * (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) := by
    let b := a + Real.sqrt (s / N) • z
    have hvb := abs_vandermonde_bounds b
    have hpl := hpow_lin s (hs_pos s hs).le (by linarith [hs.2, hs₀.2]) z
    rw [wD1_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hNpos)]
    have ha1 : |vandD1 i b| * |heatSemigroup ψ (t - s) (diagCoord N b)| ≤
        (N : ℝ) * (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) * M :=
      mul_le_mul ((hvb.2.1 i).trans (by gcongr))
        (abs_heatSemigroup_le hψ_bdd (t - s) (diagCoord N b)) (abs_nonneg _) (by positivity)
    have ha2 : |vandermondeProd b| * (Real.sqrt N * |heatD1 ψ (i, i) (t - s) (diagCoord N b)|) ≤
        (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) * (Real.sqrt N * B1) :=
      mul_le_mul (hvb.1.trans hpl)
        (mul_le_mul_of_nonneg_left (hd1_le (i, i) s hs b) (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    linarith
  have hwdt_bd (s : ℝ) (hs : s ∈ s_nhds) (z : Fin N → ℝ) :
      |wDt φ (t - s) (a + Real.sqrt (s / N) • z)| ≤
        ((1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) * B2) *
          (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) := by
    let b := a + Real.sqrt (s / N) • z
    have hpl := hpow_lin s (hs_pos s hs).le (by linarith [hs.2, hs₀.2]) z
    rw [wDt_eq, heatDt_apply, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |∑ p : Fin N × Fin N, heatD2 ψ p (t - s) (diagCoord N b)| ≤
        (N : ℝ) * (N : ℝ) * B2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun p _ ↦
        hd2_le p s hs b).trans_eq (by simp [Finset.sum_const, Fintype.card_prod, mul_assoc])
    calc _ ≤ (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) *
          ((1 / 2 : ℝ) * ((N : ℝ) * (N : ℝ) * B2)) :=
          mul_le_mul ((abs_vandermonde_bounds b).1.trans hpl)
            (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hwd2_bd (i : Fin N) (s : ℝ) (hs : s ∈ s_nhds) (z : Fin N → ℝ) :
      |wD2 φ i (t - s) (a + Real.sqrt (s / N) • z)| ≤
        ((N : ℝ) ^ 2 * M + 2 * (N : ℝ) * Real.sqrt N * B1 + (N : ℝ) * B2) *
          (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) := by
    let b := a + Real.sqrt (s / N) • z
    have hvb := abs_vandermonde_bounds b
    have hpl := hpow_lin s (hs_pos s hs).le (by linarith [hs.2, hs₀.2]) z
    have ha1 : |vandD2 i b * heatSemigroup ψ (t - s) (diagCoord N b)| ≤
        (N : ℝ) ^ 2 * (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) * M := by
      rw [abs_mul]; exact mul_le_mul ((hvb.2.2 i).trans (by gcongr))
        (abs_heatSemigroup_le hψ_bdd (t - s) (diagCoord N b)) (abs_nonneg _) (by positivity)
    have ha2 : |2 * vandD1 i b * (Real.sqrt N * heatD1 ψ (i, i) (t - s) (diagCoord N b))| ≤
        2 * ((N : ℝ) * (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N))) * (Real.sqrt N * B1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.sqrt_pos.mpr hNpos)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hvb.2.1 i).trans (by gcongr)) zero_le_two)
        (mul_le_mul_of_nonneg_left (hd1_le (i, i) s hs b) (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    have ha3 : |vandermondeProd b * ((N : ℝ) * heatD2 ψ (i, i) (t - s) (diagCoord N b))| ≤
        (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) * ((N : ℝ) * B2) := by
      rw [abs_mul, abs_mul, abs_of_pos hNpos]
      exact mul_le_mul (hvb.1.trans hpl)
        (mul_le_mul_of_nonneg_left (hd2_le (i, i) s hs b) hNpos.le) (by positivity) (by positivity)
    rw [wD2_eq]
    linarith [abs_add_le (vandD2 i b * heatSemigroup ψ (t - s) (diagCoord N b) +
      2 * vandD1 i b * (Real.sqrt N * heatD1 ψ (i, i) (t - s) (diagCoord N b)))
      (vandermondeProd b * ((N : ℝ) * heatD2 ψ (i, i) (t - s) (diagCoord N b))),
      abs_add_le (vandD2 i b * heatSemigroup ψ (t - s) (diagCoord N b))
        (2 * vandD1 i b * (Real.sqrt N * heatD1 ψ (i, i) (t - s) (diagCoord N b)))]
  have hfac_le (u : ℝ) (hu : u ∈ s_nhds) :
      1 / (2 * Real.sqrt (N * u)) ≤ 1 / (2 * Real.sqrt (N * (s₀ / 2))) :=
    one_div_le_one_div_of_le (by have := hs₀.1; positivity) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.1.le hNpos.le)) zero_le_two)
  let K : ℝ → (Fin N → ℝ) → ℝ :=
    fun s z ↦ wFun φ (t - s) (a + Real.sqrt (s / N) • z)
  let K' : ℝ → (Fin N → ℝ) → ℝ := fun s z ↦
    -wDt φ (t - s) (a + Real.sqrt (s / N) • z) +
      (1 / (2 * Real.sqrt (N * s))) *
        ∑ i : Fin N, z i * wD1 φ i (t - s) (a + Real.sqrt (s / N) • z)
  let C_K : ℝ := ((1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) * B2 +
    (1 / (2 * Real.sqrt (N * (s₀ / 2)))) * (N : ℝ) * ((N : ℝ) * M + Real.sqrt N * B1)) *
      A_c ^ (N * N)
  have hK'_bd : ∀ z : Fin N → ℝ, ∀ s ∈ s_nhds,
      ‖K' s z‖ ≤ C_K * (1 + ‖z‖) ^ (N * N + 1) :=
    fun z s hs ↦ by
      have hsp := hs_pos s hs
      have hpow_inc : (1 + ‖z‖) ^ (N * N) ≤ (1 + ‖z‖) ^ (N * N + 1) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.le_succ _)
      have h1 : |-wDt φ (t - s) (a + Real.sqrt (s / N) • z)| ≤
          ((1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) * B2 * A_c ^ (N * N)) *
            (1 + ‖z‖) ^ (N * N + 1) := by
        rw [abs_neg]
        exact (hwdt_bd s hs z).trans (by
          have hnn : 0 ≤ (1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) * B2 * A_c ^ (N * N) := by
            positivity
          nlinarith [hpow_inc])
      have h2 : |(1 / (2 * Real.sqrt (N * s))) *
          ∑ i : Fin N, z i * wD1 φ i (t - s) (a + Real.sqrt (s / N) • z)| ≤
          ((1 / (2 * Real.sqrt (N * (s₀ / 2)))) * (N : ℝ) * ((N : ℝ) * M + Real.sqrt N * B1) *
            A_c ^ (N * N)) * (1 + ‖z‖) ^ (N * N + 1) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hsum : |∑ i : Fin N, z i * wD1 φ i (t - s) (a + Real.sqrt (s / N) • z)| ≤
            (N : ℝ) * (((N : ℝ) * M + Real.sqrt N * B1) *
              (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N + 1))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
            (g := fun _ ↦ ((N : ℝ) * M + Real.sqrt N * B1) *
              (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N + 1))) fun i _ ↦ by
            rw [abs_mul, pow_succ]
            calc |z i| * |wD1 φ i (t - s) (a + Real.sqrt (s / N) • z)|
                ≤ (1 + ‖z‖) * (((N : ℝ) * M + Real.sqrt N * B1) *
                    (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N))) :=
                  mul_le_mul ((norm_le_pi_norm z i).trans (by linarith)) (hwd1_bd i s hs z)
                    (abs_nonneg _) (by positivity)
              _ = _ := by ring).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        calc _ ≤ (1 / (2 * Real.sqrt (N * (s₀ / 2)))) * _ :=
              mul_le_mul (hfac_le s hs) hsum (abs_nonneg _) (by positivity)
          _ = _ := by ring
      dsimp only [K', C_K]; rw [Real.norm_eq_abs]; linarith [abs_add_le (-wDt φ (t - s)
        (a + Real.sqrt (s / N) • z)) ((1 / (2 * Real.sqrt (N * s))) *
          ∑ i : Fin N, z i * wD1 φ i (t - s) (a + Real.sqrt (s / N) • z))]
  have hK_diff : ∀ z : Fin N → ℝ, ∀ s ∈ s_nhds, HasDerivAt (fun u ↦ K u z) (K' s z) s :=
    fun z s hs ↦ by
      have hsr (u : ℝ) (hu : u ∈ s_nhds) :
          HasDerivAt (fun r ↦ Real.sqrt (r / N)) (1 / (2 * Real.sqrt (N * u))) u := by
        have hup := hs_pos u hu
        refine ((Real.hasDerivAt_sqrt (by positivity : u / (N : ℝ) ≠ 0)).comp u
          (by simpa using (hasDerivAt_id u).div_const (N : ℝ))).congr_deriv ?_
        rw [Real.sqrt_div hup.le, Real.sqrt_mul hNpos.le]
        field_simp [hNpos.ne', (Real.sqrt_pos.mpr hup).ne', (Real.sqrt_pos.mpr hNpos).ne']
        exact Real.sq_sqrt hNpos.le
      have hξ (u : ℝ) (hu : u ∈ s_nhds) (i : Fin N) :
          HasDerivAt (fun r ↦ a i + Real.sqrt (r / N) * z i)
            ((1 / (2 * Real.sqrt (N * u))) * z i) u :=
        ((hsr u hu).mul_const (z i)).const_add (a i)
      have hvand_d := hasDerivAt_vandermondeProd_comp (ξ := fun r ↦ a + Real.sqrt (r / N) • z)
        (hξ s hs)
      let ξ' : ℝ → Fin N × Fin N → ℝ := fun u p ↦
        if p.1 = p.2 then Real.sqrt N * ((1 / (2 * Real.sqrt (N * u))) * z p.1) else 0
      have hv_d : HasDerivAt
          (fun r ↦ heatSemigroup ψ (t - r) (diagCoord N (a + Real.sqrt (r / N) • z)))
          (-heatDt ψ (t - s) (diagCoord N (a + Real.sqrt (s / N) • z)) +
            ∑ i : Fin N, Real.sqrt N * ((1 / (2 * Real.sqrt (N * s))) * z i) *
              heatD1 ψ (i, i) (t - s) (diagCoord N (a + Real.sqrt (s / N) • z))) s := by
        refine (hasDerivAt_heatSemigroup_comp hψ_cont hψ_bdd (τ := fun r ↦ t - r)
          (ξ := fun r ↦ diagCoord N (a + Real.sqrt (r / N) • z))
          (τ' := fun _ ↦ -1) (ξ' := ξ')
          (r₀ := s) (s := s_nhds) (isOpen_Ioo.mem_nhds hs)
          (fun u _ ↦ (hasDerivAt_id u).const_sub t)
          (fun u hu ⟨i, j⟩ ↦ by
            simp only [diagCoord_apply, ξ']
            by_cases hij : i = j
            · subst hij; simpa using (hξ u hu i).const_mul (Real.sqrt N)
            · exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ ↦ by simp [hij])
                |>.congr_deriv (by simp [hij]))
          (by linarith [htau_ge s hs])
          ⟨max 1 (Real.sqrt N * (1 / (2 * Real.sqrt (N * (s₀ / 2)))) * ‖z‖),
            le_trans zero_le_one (le_max_left _ _), fun u hu ↦ ⟨by simp, fun ⟨i, j⟩ ↦ by
              have hup := hs_pos u hu
              dsimp only [ξ']; split_ifs
              · rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hNpos),
                  abs_of_pos (by positivity)]
                refine le_trans ?_ (le_max_right _ _)
                have h1 := hfac_le u hu
                have h2 : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
                rw [mul_assoc (Real.sqrt N)]; gcongr
              · simp⟩⟩).congr_deriv ?_
        congr 1
        · ring
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [ξ']
          · intro j _ hji; simp [ξ', hji.symm]
          · intro h; exact (h (Finset.mem_univ i)).elim
      refine ((hvand_d.mul hv_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
        wFun_eq φ (t - u) (a + Real.sqrt (u / N) • z))).congr_deriv ?_
      dsimp only [K']; rw [wDt_eq]; simp_rw [wD1_eq]
      rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, add_left_comm]
      congr 1
      · ring
      · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs0_mem : s₀ ∈ s_nhds := mem_of_mem_nhds hs_mem
  have hts₀ : 0 < t - s₀ := by linarith [hs₀.2]
  have hγ : Continuous
      (fun z : Fin N → ℝ ↦ (t - s₀, diagCoord N (a + Real.sqrt (s₀ / N) • z))) :=
    continuous_const.prodMk ((continuous_diagCoord N).comp (by fun_prop))
  have hc_d1 (i : Fin N) : Continuous (fun z : Fin N → ℝ ↦
      heatD1 ψ (i, i) (t - s₀) (diagCoord N (a + Real.sqrt (s₀ / N) • z))) :=
    (continuousOn_heatD1 hψ_cont hψ_bdd (i, i)).comp_continuous hγ
      (fun _ ↦ ⟨hts₀, trivial⟩)
  have hc_d2 (p : Fin N × Fin N) : Continuous (fun z : Fin N → ℝ ↦
      heatD2 ψ p (t - s₀) (diagCoord N (a + Real.sqrt (s₀ / N) • z))) :=
    (continuousOn_heatD2 hψ_cont hψ_bdd p).comp_continuous hγ (fun _ ↦ ⟨hts₀, trivial⟩)
  have hc_v : Continuous (fun z : Fin N → ℝ ↦
      heatSemigroup ψ (t - s₀) (diagCoord N (a + Real.sqrt (s₀ / N) • z))) :=
    (continuous_heatSemigroup hψ_cont hψ_bdd).comp hγ
  have hint_dt : Integrable (fun z : Fin N → ℝ ↦
      wDt φ (t - s₀) (a + Real.sqrt (s₀ / N) • z)) (stdGaussPi (Fin N)) := by
    have hc : Continuous
        (fun z : Fin N → ℝ ↦ wDt φ (t - s₀) (a + Real.sqrt (s₀ / N) • z)) := by
      have heq : (fun z : Fin N → ℝ ↦ wDt φ (t - s₀) (a + Real.sqrt (s₀ / N) • z)) =
          fun z ↦ vandermondeProd (a + Real.sqrt (s₀ / N) • z) * ((1 / 2 : ℝ) *
            ∑ p : Fin N × Fin N,
              heatD2 ψ p (t - s₀) (diagCoord N (a + Real.sqrt (s₀ / N) • z))) :=
        funext fun z ↦ by rw [wDt_eq, heatDt_apply]
      rw [heq]
      exact ((continuous_vandermondeProd N).comp (by fun_prop)).mul
        (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ hc_d2 p))
    exact ((integrable_pow_norm_stdGaussPi N (N * N)).const_mul
      (((1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) * B2) * A_c ^ (N * N))).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact (hwdt_bd s₀ hs0_mem z).trans_eq (by ring))
  have hint_w1 (i : Fin N) : Integrable (fun z : Fin N → ℝ ↦
      z i * wD1 φ i (t - s₀) (a + Real.sqrt (s₀ / N) • z)) (stdGaussPi (Fin N)) := by
    have hc : Continuous (fun z : Fin N → ℝ ↦
        z i * wD1 φ i (t - s₀) (a + Real.sqrt (s₀ / N) • z)) := by
      simp_rw [wD1_eq]
      exact (continuous_apply i).mul ((((continuous_vandD1 i).comp (by fun_prop)).mul hc_v).add
        (((continuous_vandermondeProd N).comp (by fun_prop)).mul
          (continuous_const.mul (hc_d1 i))))
    exact ((integrable_pow_norm_stdGaussPi N (N * N + 1)).const_mul
      (((N : ℝ) * M + Real.sqrt N * B1) * A_c ^ (N * N))).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, pow_succ]
        calc _ ≤ (1 + ‖z‖) * (((N : ℝ) * M + Real.sqrt N * B1) *
              (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N))) :=
              mul_le_mul ((norm_le_pi_norm z i).trans (by linarith)) (hwd1_bd i s₀ hs0_mem z)
                (abs_nonneg _) (by positivity)
          _ = _ := by ring)
  have hint_w2 (i : Fin N) : Integrable (fun z : Fin N → ℝ ↦
      wD2 φ i (t - s₀) (a + Real.sqrt (s₀ / N) • z)) (stdGaussPi (Fin N)) := by
    have hc : Continuous (fun z : Fin N → ℝ ↦
        wD2 φ i (t - s₀) (a + Real.sqrt (s₀ / N) • z)) := by
      simp_rw [wD2_eq]
      exact ((((continuous_vandD2 i).comp (by fun_prop)).mul hc_v).add
        ((continuous_const.mul ((continuous_vandD1 i).comp (by fun_prop))).mul
          (continuous_const.mul (hc_d1 i)))).add
        (((continuous_vandermondeProd N).comp (by fun_prop)).mul
          (continuous_const.mul (hc_d2 (i, i))))
    exact ((integrable_pow_norm_stdGaussPi N (N * N)).const_mul
      (((N : ℝ) ^ 2 * M + 2 * (N : ℝ) * Real.sqrt N * B1 + (N : ℝ) * B2) *
        A_c ^ (N * N))).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact (hwd2_bd i s₀ hs0_mem z).trans_eq (by ring))
  have hK_int : Integrable (K s₀) (stdGaussPi (Fin N)) := by
    have hc : Continuous (K s₀) := by
      change Continuous fun z ↦ wFun φ (t - s₀) (a + Real.sqrt (s₀ / N) • z)
      simp_rw [wFun_eq]
      exact ((continuous_vandermondeProd N).comp (by fun_prop)).mul hc_v
    exact ((integrable_pow_norm_stdGaussPi N (N * N)).const_mul (M * A_c ^ (N * N))).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        dsimp only [K]; rw [wFun_eq, Real.norm_eq_abs, abs_mul]
        calc _ ≤ (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) * M :=
              mul_le_mul
                ((abs_vandermonde_bounds _).1.trans (hpow_lin s₀ hs₀.1.le hs₀.2.le z))
                (abs_heatSemigroup_le hψ_bdd _ _) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
  have hK_meas (s : ℝ) : AEStronglyMeasurable (K s) (stdGaussPi (Fin N)) := by
    have hc : Continuous (K s) := by
      change Continuous fun z ↦ wFun φ (t - s) (a + Real.sqrt (s / N) • z)
      simp_rw [wFun_eq]
      exact ((continuous_vandermondeProd N).comp (by fun_prop)).mul
        ((continuous_heatSemigroup hψ_cont hψ_bdd).comp (continuous_const.prodMk
          ((continuous_diagCoord N).comp (by fun_prop))))
    exact hc.aestronglyMeasurable
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (Filter.eventually_of_mem hs_mem fun s _ ↦ hK_meas s) hK_int
    (hint_dt.neg.add ((integrable_finsetSum Finset.univ fun i _ ↦ hint_w1 i).const_mul
      (1 / (2 * Real.sqrt (N * s₀))))).aestronglyMeasurable
    (ae_of_all _ hK'_bd) ((integrable_pow_norm_stdGaussPi N (N * N + 1)).const_mul C_K)
    (ae_of_all _ hK_diff)).2
  refine hres.congr_deriv ?_
  have hint_ibp (i : Fin N) :
      ∫ z, z i * wD1 φ i (t - s₀) (a + Real.sqrt (s₀ / N) • z) ∂stdGaussPi (Fin N) =
        Real.sqrt (s₀ / N) *
          ∫ z, wD2 φ i (t - s₀) (a + Real.sqrt (s₀ / N) • z) ∂stdGaussPi (Fin N) := by
    rw [← integral_const_mul]
    refine integral_coord_mul_stdGaussPi hN i (fun z ↦ ?_) (hint_w1 i) ((hint_w2 i).const_mul _)
    let b := a + Real.sqrt (s₀ / N) • z
    have hupd (r : ℝ) : a + Real.sqrt (s₀ / N) • Function.update z i r =
        Function.update b i (a i + Real.sqrt (s₀ / N) * r) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [b]
      · simp [b, Function.update_of_ne hji]
    have hlin : HasDerivAt (fun r ↦ a i + Real.sqrt (s₀ / N) * r)
        (Real.sqrt (s₀ / N)) (z i) := by
      simpa using ((hasDerivAt_id (z i)).const_mul (Real.sqrt (s₀ / N))).const_add (a i)
    exact (((hasDerivAt_wD1_update hφ_cont hφ_bdd i hts₀ b).comp (z i)
      hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        dsimp only [Function.comp_def]; rw [hupd])).congr_deriv (by ring)
  dsimp only [K']
  have hint_dt_neg : Integrable (fun z : Fin N → ℝ ↦
      -wDt φ (t - s₀) (a + Real.sqrt (s₀ / N) • z)) (stdGaussPi (Fin N)) := hint_dt.neg
  rw [integral_add hint_dt_neg
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint_w1 i).const_mul _),
    integral_neg, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_w1 i]
  simp_rw [hint_ibp, ← Finset.mul_sum, ← mul_assoc,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_w2 i]
  have hcoeff : 1 / (2 * Real.sqrt (N * s₀)) * Real.sqrt (s₀ / N) = 1 / (2 * (N : ℝ)) := by
    rw [Real.sqrt_mul hNpos.le, Real.sqrt_div hs₀.1.le]
    field_simp [hNpos.ne', (Real.sqrt_pos.mpr hs₀.1).ne', (Real.sqrt_pos.mpr hNpos).ne']
    exact (Real.sq_sqrt hNpos.le).symm
  rw [hcoeff, ← integral_const_mul, ← integral_congr_ae (ae_of_all _ fun z ↦
    heat_eq_w hN hφ_cont hφ_bdd hts₀ (a + Real.sqrt (s₀ / N) • z))]; ring

private lemma wFun_eq_integral_diagonal {N : ℕ} (hN : 0 < N) {φ : (Fin N → ℝ) → ℝ}
    (hφ_cont : Continuous φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ x, |φ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (a : Fin N → ℝ) :
    wFun φ t a =
      ∫ z : Fin N → ℝ, vandermondeProd (a + Real.sqrt (t / N) • z) *
        φ (a + Real.sqrt (t / N) • z) ∂stdGaussPi (Fin N) := by
  let ψ : (Fin N × Fin N → ℝ) → ℝ := fun z ↦ φ (eigMap N z)
  have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_eigMap N)
  have hψ_bdd : ∀ z, |ψ z| ≤ M := fun _ ↦ hφ_bdd _
  let F : ℝ → ℝ := fun s ↦
    ∫ z : Fin N → ℝ, wFun φ (t - s) (a + Real.sqrt (s / N) • z) ∂stdGaussPi (Fin N)
  have hφ_diag (b : Fin N → ℝ) : ψ (diagCoord N b) = φ b := by
    obtain ⟨σ, hσ⟩ := eigMap_diagCoord_eq_perm hN b; simp only [ψ, hσ, hφ_symm σ]
  have hF0 : F 0 = wFun φ t a := by simp [F]
  have hFt : F t = ∫ z : Fin N → ℝ, vandermondeProd (a + Real.sqrt (t / N) • z) *
      φ (a + Real.sqrt (t / N) • z) ∂stdGaussPi (Fin N) := by
    simp only [F, wFun_eq, sub_self, heatSemigroup_apply, Real.sqrt_zero, zero_smul, add_zero,
      integral_const, probReal_univ, one_smul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg _ (hφ_diag _))
  let A_c : ℝ := max 1 (1 + 2 * ‖a‖ + 2 * Real.sqrt (t / N))
  have hF_cont : ContinuousOn F (Icc 0 t) := fun s _ ↦
    tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ M * A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N))
      (Filter.Eventually.of_forall fun r ↦ by
        have hc : Continuous
            fun z : Fin N → ℝ ↦ wFun φ (t - r) (a + Real.sqrt (r / N) • z) := by
          simp_rw [wFun_eq]
          exact ((continuous_vandermondeProd N).comp (by fun_prop)).mul
            ((continuous_heatSemigroup hψ_cont hψ_bdd).comp (continuous_const.prodMk
              ((continuous_diagCoord N).comp (by fun_prop))))
        exact hc.aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun r hr ↦ ae_of_all _ fun z ↦ by
        rw [wFun_eq, Real.norm_eq_abs, abs_mul]
        have hsr : Real.sqrt (r / N) ≤ Real.sqrt (t / N) :=
          Real.sqrt_le_sqrt (by gcongr; exact hr.2)
        have hsm : ‖Real.sqrt (r / N) • z‖ ≤ Real.sqrt (t / N) * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr
        have htri : ‖a + Real.sqrt (r / N) • z‖ ≤ ‖a‖ + Real.sqrt (t / N) * ‖z‖ :=
          by linarith [norm_add_le a (Real.sqrt (r / N) • z), hsm]
        have hlin : 1 + 2 * ‖a + Real.sqrt (r / N) • z‖ ≤ A_c * (1 + ‖z‖) := by
          have h1 : 1 + 2 * ‖a‖ ≤ A_c :=
            le_trans (by linarith [Real.sqrt_nonneg (t / N)]) (le_max_right _ _)
          have h2 : 2 * Real.sqrt (t / N) ≤ A_c :=
            le_trans (by linarith [norm_nonneg a]) (le_max_right _ _)
          nlinarith [norm_nonneg z]
        have hpl : (1 + 2 * ‖a + Real.sqrt (r / N) • z‖) ^ (N * N) ≤
            A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin _
        calc _ ≤ (A_c ^ (N * N) * (1 + ‖z‖) ^ (N * N)) * M :=
              mul_le_mul ((abs_vandermonde_bounds _).1.trans hpl)
                (abs_heatSemigroup_le hψ_bdd _ _) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
      ((integrable_pow_norm_stdGaussPi N (N * N)).const_mul _)
      (ae_of_all _ fun z ↦ by
        have hc : Continuous fun r : ℝ ↦ wFun φ (t - r) (a + Real.sqrt (r / N) • z) := by
          simp_rw [wFun_eq]
          exact ((continuous_vandermondeProd N).comp (by fun_prop)).mul
            ((continuous_heatSemigroup hψ_cont hψ_bdd).comp
              ((continuous_const.sub continuous_id).prodMk
                ((continuous_diagCoord N).comp (by fun_prop))))
        exact hc.continuousWithinAt)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) ht hF_cont
    fun s hs ↦ wFun_deriv_and_bounds hN hφ_cont hM hφ_bdd a hs
  have heq : F 0 = F t :=
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht.ne'))).symm
  rwa [hF0, hFt] at heq

/-- **Exact joint eigenvalue density for `diag(a) + √t GUE(N)`** with distinct diagonal
entries `a`, tested against any bounded continuous symmetric function `φ`. -/
theorem integral_symmetric_eigenvalues_add_gue_diagonal_of_injective
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : Function.Injective a)
    {t : ℝ} (ht : 0 < t) {φ : (Fin N → ℝ) → ℝ} (hφ_cont : Continuous φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x)
    {M : ℝ} (hφ_bdd : ∀ x : Fin N → ℝ, |φ x| ≤ M) :
    ∫ g, φ (fun j : Fin N ↦
        ((isHermitian_diag_ofReal a).add ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N =
      ((Nat.factorial N : ℝ) * vandermondeProd a)⁻¹ *
        ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
        ∫ x : Fin N → ℝ,
          vandermondeProd x *
            (Matrix.of fun i j : Fin N ↦
              Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det *
            φ x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ_bdd 0)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htN : 0 < t / (N : ℝ) := div_pos ht hNpos
  have hvand_ne : vandermondeProd a ≠ 0 := by
    rw [vandermondeProd_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_filter.mp hj).2.ne (ha h)
  have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hLHS : heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a) =
      ∫ g, φ (fun j : Fin N ↦
        ((isHermitian_diag_ofReal a).add ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N := by
    rw [heatSemigroup_apply, stdGaussPi_eq_pi, ← gaussianMatrixMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun g ↦ congrArg φ ?_); ext j
    have hmat : gaussianEnsemble 2 N (diagCoord N a + Real.sqrt t • g) =
        Matrix.diagonal (fun k : Fin N ↦ (a k : ℂ)) +
          (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g := by
      rw [gaussianEnsemble_two_add, gaussianEnsemble_two_smul, gaussianEnsemble_diagCoord hN]; rfl
    rw [eigMap_apply]
    exact congr_fun (eigenvalues₀_eq_of_charpoly_eq (isHermitian_gaussianEnsemble 2 N _)
      ((isHermitian_diag_ofReal a).add ((isHermitian_gaussianEnsemble 2 N g).smul
        (Complex.conj_ofReal (Real.sqrt t)))) (by rw [hmat])) _
  have hw := wFun_eq_integral_diagonal hN hφ_cont hφ_symm hM hφ_bdd ht a
  rw [wFun_eq, hLHS] at hw
  have hcov : (∫ z : Fin N → ℝ, vandermondeProd (a + Real.sqrt (t / N) • z) *
      φ (a + Real.sqrt (t / N) • z) ∂stdGaussPi (Fin N)) =
      ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
        ∫ x : Fin N → ℝ, vandermondeProd x *
          (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x := by
    have hst : Real.sqrt (t / N) ≠ 0 := (Real.sqrt_pos.mpr htN).ne'
    rw [integral_stdGaussPi_eq_heatKernel htN a, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [smul_smul, mul_inv_cancel₀ hst, one_smul, add_sub_cancel]
    have hK : heatKernel (t / N) a x =
        ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
          ∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2) := by
      rw [heatKernel_eq_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      · have hpos : 0 < (N : ℝ) / (2 * Real.pi * t) := by positivity
        rw [show 2 * Real.pi * (t / (N : ℝ)) = ((N : ℝ) / (2 * Real.pi * t))⁻¹ by
            field_simp [hNpos.ne', ht.ne', Real.pi_ne_zero],
          Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le, one_div_mul_eq_div]
      · refine Finset.prod_congr rfl fun j _ ↦ congrArg Real.exp ?_
        field_simp [hNpos.ne', ht.ne']
    rw [hK]; ring
  have hint0 : Integrable (fun x : Fin N → ℝ ↦ vandermondeProd x *
      (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x) := by
    let v : ℝ≥0 := ⟨t / (N : ℝ), htN.le⟩
    have hv : v ≠ 0 := fun h ↦ htN.ne' (congrArg NNReal.toReal h)
    have h1d (j : Fin N) : Integrable (fun u : ℝ ↦ (1 + 2 * |u|) ^ (N * N) *
        Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2)) volume := by
      have hmem : MemLp (fun u : ℝ ↦ 1 + 2 * |u|) ((N * N : ℕ) : ℝ≥0)
          (gaussianReal (a j) v) :=
        (memLp_const 1).add (((memLp_id_gaussianReal _).norm).const_mul 2)
      have h1_int : Integrable (fun u : ℝ ↦ (1 + 2 * |u|) ^ (N * N)) (gaussianReal (a j) v) :=
        hmem.integrable_norm_rpow'.congr (ae_of_all _ fun u ↦ by
          dsimp only
          rw [ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)])
      have hpdf := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp h1_int
      have hconst : 0 < Real.sqrt (2 * Real.pi * (t / (N : ℝ))) := by positivity
      have hv_val : (v : ℝ) = t / (N : ℝ) := rfl
      refine (hpdf.const_mul (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))).congr
        (ae_of_all _ fun u ↦ ?_)
      dsimp only [smul_eq_mul, gaussianPDFReal]
      rw [hv_val, show -((u - a j) ^ 2) / (2 * (t / (N : ℝ))) =
        -(N : ℝ) / (2 * t) * (u - a j) ^ 2 by field_simp [hNpos.ne', ht.ne']]
      field_simp [hconst.ne']
    refine ((Integrable.fintype_prod (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) h1d).const_mul
      M).mono' (((continuous_vandermondeProd N).mul
        (continuous_finsetProd _ fun _ _ ↦ by fun_prop)).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _),
      Finset.prod_mul_distrib]
    have hv' : |vandermondeProd x| ≤ ∏ j : Fin N, (1 + 2 * |x j|) ^ (N * N) :=
      calc |vandermondeProd x|
          ≤ (1 + 2 * ‖x‖) ^ (N * N) := (abs_vandermonde_bounds x).1
        _ ≤ (∏ j : Fin N, (1 + 2 * |x j|)) ^ (N * N) :=
            pow_le_pow_left₀ (by positivity) (one_add_sum_le_prod 2 zero_le_two x) _
        _ = ∏ j : Fin N, (1 + 2 * |x j|) ^ (N * N) := (Finset.prod_pow _ _ _).symm
    calc _ ≤ (∏ j, (1 + 2 * |x j|) ^ (N * N)) * (∏ j, Real.exp _) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right hv'
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) (hφ_bdd x) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hsymm : (Nat.factorial N : ℝ) *
      ∫ x : Fin N → ℝ, vandermondeProd x *
        (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x =
      ∫ x : Fin N → ℝ, vandermondeProd x *
        (Matrix.of fun i j : Fin N ↦
          Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det * φ x := by
    have hcoe (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
        MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm x = x ∘ σ := by
      ext j; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    have hperm (σ : Equiv.Perm (Fin N)) :
        ∫ x : Fin N → ℝ, vandermondeProd x *
          (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x =
        ∫ x : Fin N → ℝ, vandermondeProd x * ((Equiv.Perm.sign σ : ℝ) *
            ∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x (σ j) - a j) ^ 2)) * φ x := by
      rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm).integral_comp'
        (g := fun x ↦ vandermondeProd x *
          (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hcoe, vandermondeProd_comp_perm, hφ_symm σ]
      simp only [Function.comp_apply]; ring
    have hint_perm (σ : Equiv.Perm (Fin N)) : Integrable (fun x : Fin N → ℝ ↦
        vandermondeProd x * ((Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x (σ j) - a j) ^ 2)) * φ x) :=
      (((volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm).integrable_comp_emb
        (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm).measurableEmbedding).mpr
        hint0).congr (ae_of_all _ fun x ↦ by
          dsimp only [Function.comp_def]; rw [hcoe, vandermondeProd_comp_perm, hφ_symm σ]
          simp only [Function.comp_apply]; ring)
    calc (Nat.factorial N : ℝ) * ∫ x, _
        = ∑ _σ : Equiv.Perm (Fin N), ∫ x, _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), ∫ x, vandermondeProd x * ((Equiv.Perm.sign σ : ℝ) *
            ∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x (σ j) - a j) ^ 2)) * φ x :=
          Finset.sum_congr rfl fun σ _ ↦ hperm σ
      _ = _ := by
          rw [← integral_finsetSum Finset.univ fun σ _ ↦ hint_perm σ]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
          rw [Matrix.det_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  let I : ℝ := ∫ g, φ (fun j : Fin N ↦
    ((isHermitian_diag_ofReal a).add ((isHermitian_gaussianEnsemble 2 N g).smul
      (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
    ∂gaussianMatrixMeasure N
  have hcomb : (Nat.factorial N : ℝ) * vandermondeProd a * I =
      ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
        ∫ x : Fin N → ℝ, vandermondeProd x *
          (Matrix.of fun i j : Fin N ↦
            Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det * φ x := by
    calc (Nat.factorial N : ℝ) * vandermondeProd a * I
        = (Nat.factorial N : ℝ) * (vandermondeProd a * I) := by ring
      _ = (Nat.factorial N : ℝ) * (((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
            ∫ x : Fin N → ℝ, vandermondeProd x *
              (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x) := by
          rw [hw, hcov]
      _ = ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) * ((Nat.factorial N : ℝ) *
            ∫ x : Fin N → ℝ, vandermondeProd x *
              (∏ j : Fin N, Real.exp (-(N : ℝ) / (2 * t) * (x j - a j) ^ 2)) * φ x) := by ring
      _ = _ := by rw [hsymm]
  change I = _
  calc I = ((Nat.factorial N : ℝ) * vandermondeProd a)⁻¹ *
        ((Nat.factorial N : ℝ) * vandermondeProd a * I) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hfac_ne hvand_ne), one_mul]
    _ = _ := by rw [hcomb]; ring

/-- **Exact joint eigenvalue density for `A + √t GUE(N)`** when the Hermitian matrix `A` has
distinct eigenvalues, tested against any bounded continuous symmetric function `φ`. -/
theorem integral_symmetric_eigenvalues_add_gue_of_injective
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective fun j : Fin N ↦
      hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
    {t : ℝ} (ht : 0 < t) {φ : (Fin N → ℝ) → ℝ} (hφ_cont : Continuous φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x)
    {M : ℝ} (hφ_bdd : ∀ x : Fin N → ℝ, |φ x| ≤ M) :
    ∫ g, φ (fun j : Fin N ↦
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N =
      ((Nat.factorial N : ℝ) *
        vandermondeProd (fun j : Fin N ↦
          hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)))⁻¹ *
        ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
        ∫ x : Fin N → ℝ,
          vandermondeProd x *
            (Matrix.of fun i j : Fin N ↦
              Real.exp (-(N : ℝ) / (2 * t) *
                (x i - hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ^ 2)).det *
            φ x := by
  rw [integral_eigenvalues_add_gue_eq_diagonal hN hA]
  exact integral_symmetric_eigenvalues_add_gue_diagonal_of_injective hN hinj ht hφ_cont hφ_symm
    hφ_bdd

end Uniqueness

end ProbabilityTheory
