module

public import PaperLib.Analysis.Complex.ExteriorConformal
public import PaperLib.Analysis.Complex.RationalMinimax.Defs
public import Mathlib.Analysis.Meromorphic.Order

import PaperLib.Analysis.Complex.FaberSeries
import PaperLib.Analysis.Contour.ResidueAtInfty
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Jordan Level Domains, Bernstein–Walsh Inequality, and Conformal Polynomial Rate

Conformal potential theory and sharp polynomial minimax convergence rates on Jordan domains
$D \subseteq \mathbb{C}$ via $\varphi = \mathrm{exteriorConformalMap}\ D$ and
$\psi = \mathrm{exteriorConformalInv}\ D$.

## Main declarations

* `Complex.jordanLevelDomain`, `Complex.jordanLevelDomain_def`, `Complex.mem_jordanLevelDomain_iff`,
  `Complex.isOpen_jordanLevelDomain`, `Complex.closure_subset_jordanLevelDomain`,
  `Complex.isConnected_jordanLevelDomain`,
  `Complex.norm_eval_le_supNormOn_mul_exteriorConformalMap_pow`,
  `Complex.exists_analyticOnNhd_jordanLevelDomain_of_polyBestError_le_geometric`.
* `Complex.polyBestError_le_geometric_of_jordanLevel`,
  `Complex.polyBestError_conformal_rate_of_meromorphicOn`.
* `Complex.exteriorConformalMap_norm_le_of_ball`, `Complex.norm_exteriorConformalMap_inlet_le`,
  `Complex.not_polyBestError_decay_faster_than_pole`,
  `Complex.not_polyBestError_decay_faster_than_sqrt_branch`.
* `Complex.exteriorConformalMap_ball`, `Complex.jordanLevelDomain_ball`,
  `Complex.polyBestError_closedBall_inv_sub_two_rate`.

## References

* Lloyd N. Trefethen, *Rational approximation*, arXiv:2501.00902 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval Real

namespace Complex

/-! ### 1. Jordan Level Domains and Bernstein–Walsh Lemma -/

section JordanLevelDomain

/-- The exterior conformal level domain $D_r = D \cup \{z \in D^c \mid \|\varphi(z)\| < r\}$
for a planar set $D \subseteq \mathbb{C}$ and level $r \in \mathbb{R}$, where
$\varphi = \mathrm{exteriorConformalMap}\ D$. -/
noncomputable def jordanLevelDomain (D : Set ℂ) (r : ℝ) : Set ℂ :=
  D ∪ {z ∈ Dᶜ | ‖exteriorConformalMap D z‖ < r}

/-- Definitional formula for `Complex.jordanLevelDomain`. -/
theorem jordanLevelDomain_def (D : Set ℂ) (r : ℝ) :
    jordanLevelDomain D r = D ∪ {z ∈ Dᶜ | ‖exteriorConformalMap D z‖ < r} := rfl

/-- Membership characterization for `Complex.jordanLevelDomain`. -/
@[simp, grind =]
theorem mem_jordanLevelDomain_iff {D : Set ℂ} {r : ℝ} {z : ℂ} :
    z ∈ jordanLevelDomain D r ↔ z ∈ D ∨ (z ∉ D ∧ ‖exteriorConformalMap D z‖ < r) := Iff.rfl

/-- Every Jordan level domain `Complex.jordanLevelDomain D r` of a Jordan domain `D` is open. -/
theorem isOpen_jordanLevelDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) (r : ℝ) :
    IsOpen (jordanLevelDomain D r) := by
  rw [← isClosed_compl_iff, show (jordanLevelDomain D r)ᶜ =
      Dᶜ ∩ (fun z ↦ ‖exteriorConformalMap D z‖) ⁻¹' Ici r from Set.ext fun z ↦ by
    simp only [mem_compl_iff, mem_jordanLevelDomain_iff, mem_inter_iff, mem_preimage,
      mem_Ici, not_or, not_and, not_lt]; tauto]
  exact (exteriorConformalMap_continuousOn hD).norm.preimage_isClosed_of_isClosed
    hD.isOpen.isClosed_compl isClosed_Ici

/-- For `1 < r`, `closure D` of a Jordan domain `D` lies in `Complex.jordanLevelDomain D r`. -/
theorem closure_subset_jordanLevelDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) {r : ℝ}
    (hr : 1 < r) : closure D ⊆ jordanLevelDomain D r := fun z hz ↦ by
  rw [closure_eq_self_union_frontier] at hz
  rcases hz with hzD | hzf
  · exact Or.inl hzD
  · exact Or.inr ⟨by rw [frontier, hD.isOpen.interior_eq] at hzf; exact hzf.2,
      (mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hzf)).symm ▸ hr⟩

private lemma norm_exteriorConformalMap_ge_one {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ Dᶜ) : 1 ≤ ‖exteriorConformalMap D z‖ := by
  simpa [mem_compl_iff, mem_ball_zero_iff] using (exteriorConformalMap_bijOn_compl hD).mapsTo hz

private lemma exteriorConformalMap_ne_zero {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ Dᶜ) : exteriorConformalMap D z ≠ 0 := fun h0 ↦ by
  have h1 := norm_exteriorConformalMap_ge_one hD hz; rw [h0, norm_zero] at h1; linarith

private lemma one_lt_norm_exteriorConformalMap {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ (closure D)ᶜ) : 1 < ‖exteriorConformalMap D z‖ := by
  simpa [mem_compl_iff, mem_closedBall_zero_iff] using
    (exteriorConformalMap_bijOn_compl_closure hD).mapsTo hz

private lemma isConnected_annulus_ge_one_lt (r : ℝ) (hr : 1 < r) :
    IsConnected {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ < r} := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have himg : f '' (Ico (1 : ℝ) r ×ˢ (univ : Set ℝ)) = {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ < r} := by
    ext w; simp only [mem_image, mem_prod, mem_Ico, mem_univ, and_true, mem_ofPred_eq]
    refine ⟨fun ⟨⟨s, θ⟩, ⟨hs1, hsr⟩, h⟩ ↦ h ▸ ?_,
      fun ⟨hw1, hwr⟩ ↦ ⟨(‖w‖, Complex.arg w), ⟨hw1, hwr⟩, by simp [f]⟩⟩
    simp [f, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hs1),
      Complex.norm_exp_ofReal_mul_I, hs1, hsr]
  exact himg ▸ ((isConnected_Ico hr).prod isConnected_univ).image f
    (by fun_prop : Continuous f).continuousOn

/-- Every Jordan level domain `Complex.jordanLevelDomain D r` of a Jordan domain `D` is
connected. -/
theorem isConnected_jordanLevelDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) (r : ℝ) :
    IsConnected (jordanLevelDomain D r) := by
  by_cases hr : 1 < r
  · have hsub_ext : {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ < r} ⊆ (ball (0 : ℂ) 1)ᶜ := fun _ hw ↦ by
      simpa [mem_compl_iff, mem_ball_zero_iff] using hw.1
    have himg : exteriorConformalInv D '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ < r} =
        {z ∈ Dᶜ | ‖exteriorConformalMap D z‖ < r} := by
      ext z; simp only [mem_image, mem_ofPred_eq, mem_compl_iff]
      refine ⟨fun ⟨w, ⟨hw1, hwr⟩, h⟩ ↦ h ▸ ⟨(exteriorConformalInv_bijOn_compl_ball hD).mapsTo
          (hsub_ext ⟨hw1, hwr⟩), by rwa [exteriorConformalInv_rightInvOn hD (hsub_ext ⟨hw1, hwr⟩)]⟩,
        fun ⟨hz, hzr⟩ ↦ ⟨exteriorConformalMap D z, ⟨norm_exteriorConformalMap_ge_one hD hz, hzr⟩,
          exteriorConformalInv_leftInvOn hD hz⟩⟩
    have hunion :
        closure D ∪ {z ∈ Dᶜ | ‖exteriorConformalMap D z‖ < r} = jordanLevelDomain D r := by
      ext z; simp only [mem_union, mem_jordanLevelDomain_iff, mem_ofPred_eq, mem_compl_iff]
      exact ⟨fun h ↦ h.elim (fun hz ↦ closure_subset_jordanLevelDomain hD hr hz) Or.inr,
        fun h ↦ h.elim (fun hz ↦ Or.inl (subset_closure hz)) Or.inr⟩
    obtain ⟨z₀, hz₀⟩ := hD.frontier_nonempty
    have hz₀_in : z₀ ∈ closure D ∩ {z ∈ Dᶜ | ‖exteriorConformalMap D z‖ < r} := by
      refine ⟨frontier_subset_closure hz₀, ?_⟩
      rcases closure_subset_jordanLevelDomain hD hr (frontier_subset_closure hz₀) with hzD | hzext
      · rw [frontier, hD.isOpen.interior_eq] at hz₀; exact absurd hzD hz₀.2
      · exact hzext
    rw [← hunion]
    exact IsConnected.union ⟨z₀, hz₀_in⟩ hD.isConnected.closure
      (himg ▸ (isConnected_annulus_ge_one_lt r hr).image _
        ((exteriorConformalInv_continuousOn hD).mono hsub_ext))
  · have heq : jordanLevelDomain D r = D := by
      ext z; simp only [mem_jordanLevelDomain_iff]
      exact ⟨fun h ↦ h.elim id fun ⟨hzD, hzr⟩ ↦ absurd (norm_exteriorConformalMap_ge_one hD hzD)
        (not_le_of_gt (lt_of_lt_of_le hzr (not_lt.mp hr))), Or.inl⟩
    rw [heq]; exact hD.isConnected

/-- **Bernstein–Walsh Lemma**: for any Jordan domain `D`, polynomial `P : ℂ[X]` of degree at most
`n`, and point `z ∈ Dᶜ`,
`‖P.eval z‖ ≤ supNormOn (closure D) (fun w ↦ P.eval w) * ‖exteriorConformalMap D z‖ ^ n`. -/
theorem norm_eval_le_supNormOn_mul_exteriorConformalMap_pow {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) (P : ℂ[X]) {n : ℕ} (hn : P.natDegree ≤ n) :
    ∀ z ∈ Dᶜ, ‖P.eval z‖ ≤
      supNormOn (closure D) (fun w ↦ P.eval w) * ‖exteriorConformalMap D z‖ ^ n := by
  let φ := exteriorConformalMap D
  have hbdd : IsBoundedUnder (· ≤ ·) (cobounded ℂ) fun w ↦ ‖P.eval w / (φ w) ^ n‖ := by
    obtain ⟨c, hc, hlim⟩ := exteriorConformalMap_tendsto_div_id hD
    let C_P : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
    have hC_P : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖P.eval w‖ ≤ C_P * ‖w‖ ^ n := fun w hw1 ↦ by
      rw [Polynomial.eval_eq_sum_range]
      calc ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * w ^ i‖
          ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * w ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖w‖ ^ n :=
            Finset.sum_le_sum fun i hi ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1
                ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn)) (norm_nonneg _)
        _ = C_P * ‖w‖ ^ n := (Finset.sum_mul _ _ _).symm
    have hlow : ∀ᶠ w in cobounded ℂ, c / 2 ≤ ‖φ w / w‖ := hlim.norm.eventually (le_mem_nhds
      (by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]; exact half_lt_self hc))
    refine ⟨C_P / (c / 2) ^ n, eventually_map.mpr ?_⟩
    filter_upwards [hlow, (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1] with
      w hcw hw1
    have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw1
    have hφw : c / 2 * ‖w‖ ≤ ‖φ w‖ := by rw [norm_div] at hcw; exact (le_div_iff₀ hw0).mp hcw
    rw [norm_div, norm_pow]
    calc ‖P.eval w‖ / ‖φ w‖ ^ n ≤ (C_P * ‖w‖ ^ n) / ((c / 2) ^ n * ‖w‖ ^ n) :=
          div_le_div₀ (by positivity) (hC_P w hw1) (by positivity)
            (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hφw n)
      _ = C_P / (c / 2) ^ n := by field_simp [hw0.ne', (half_pos hc).ne']
  have hbound := norm_le_of_forall_frontier_norm_le_exterior hD
    (P.continuous.continuousOn.div ((exteriorConformalMap_continuousOn hD).pow n)
      fun w hw ↦ pow_ne_zero n (exteriorConformalMap_ne_zero hD hw) :
      ContinuousOn (fun w ↦ P.eval w / (φ w) ^ n) Dᶜ)
    (P.differentiable.differentiableOn.div ((exteriorConformalMap_differentiableOn hD).pow n)
      fun w hw ↦ pow_ne_zero n
        (exteriorConformalMap_ne_zero hD (compl_subset_compl.mpr subset_closure hw)) :
      DifferentiableOn ℂ (fun w ↦ P.eval w / (φ w) ^ n) (closure D)ᶜ)
    hbdd fun w hw ↦ by
      have hφ1 : ‖φ w‖ = 1 :=
        mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hw)
      simpa [hφ1] using norm_le_supNormOn hD.isCompact_closure P.continuous.continuousOn
        (frontier_subset_closure hw)
  intro z hz
  have hφz : 0 < ‖φ z‖ ^ n :=
    pow_pos (zero_lt_one.trans_le (norm_exteriorConformalMap_ge_one hD hz)) n
  have hfz := hbound z hz; simp only [Pi.div_apply] at hfz
  rwa [norm_div, norm_pow, div_le_iff₀ hφz] at hfz

/-- **Bernstein's converse theorem**: if `f` is continuous on `closure D` and
`polyBestError (closure D) n f` decays geometrically at rate `R ^ (-n)` (`1 < R`), then `f` extends
holomorphically to `Complex.jordanLevelDomain D R₁` for every `R₁ ∈ (1, R)`. -/
theorem exists_analyticOnNhd_jordanLevelDomain_of_polyBestError_le_geometric {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closure D))
    {R M : ℝ} (hR : 1 < R) (hM : 0 < M)
    (hdecay : ∀ n : ℕ, polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ)))
    {R₁ : ℝ} (hR₁_gt : 1 < R₁) (hR₁_lt : R₁ < R) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (jordanLevelDomain D R₁) ∧ EqOn G f (closure D) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hex_poly : ∀ n : ℕ, ∃ P : ℂ[X], P.natDegree ≤ n ∧
      supNormOn (closure D) (fun w ↦ f w - P.eval w) ≤ (M + 1) * R ^ (-(n : ℤ)) := fun n ↦ by
    have hlt : polyBestError (closure D) n f < (M + 1) * R ^ (-(n : ℤ)) := by
      have : 0 < R ^ (-(n : ℤ)) := zpow_pos hR_pos _; linarith [hdecay n]
    obtain ⟨_, ⟨P, hPdeg, rfl⟩, he⟩ := exists_lt_of_csInf_lt (s := { e : ℝ | ∃ p : ℂ[X],
      p.natDegree ≤ n ∧ e = supNormOn (closure D) (fun z ↦ f z - p.eval z) })
      ⟨supNormOn (closure D) f, 0, Nat.zero_le n, by simp⟩ hlt
    exact ⟨P, hPdeg, he.le⟩
  choose P hPdeg hPerr using hex_poly
  let Q : ℕ → ℂ[X] := fun n ↦ P (n + 1) - P n
  have hQdeg : ∀ n : ℕ, (Q n).natDegree ≤ n + 1 := fun n ↦
    (natDegree_sub_le _ _).trans (max_le (hPdeg (n + 1)) ((hPdeg n).trans (Nat.le_succ n)))
  have hQ_closure : ∀ n : ℕ, ∀ w ∈ closure D,
      ‖(Q n).eval w‖ ≤ 2 * (M + 1) * R ^ (-(n : ℤ)) := fun n w hw ↦ by
    have h1 := (norm_le_supNormOn hD.isCompact_closure
      (hf_cont.sub (P (n + 1)).continuous.continuousOn) hw).trans (hPerr (n + 1))
    have h0 := (norm_le_supNormOn hD.isCompact_closure
      (hf_cont.sub (P n).continuous.continuousOn) hw).trans (hPerr n)
    have hzpow : R ^ (-((n + 1 : ℕ) : ℤ)) ≤ R ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hR_pos n) (pow_le_pow_right₀ hR.le (Nat.le_succ n))
    have htri : ‖(Q n).eval w‖ ≤ ‖f w - (P (n + 1)).eval w‖ + ‖f w - (P n).eval w‖ :=
      (show ‖(Q n).eval w‖ = ‖(f w - (P n).eval w) - (f w - (P (n + 1)).eval w)‖ by
        simp only [Q, eval_sub]; ring_nf) ▸ (norm_sub_le _ _).trans_eq (add_comm _ _)
    simp only [Pi.sub_apply] at h1 h0
    linarith [mul_le_mul_of_nonneg_left hzpow (by linarith : 0 ≤ M + 1)]
  let C_Q : ℝ := 2 * (M + 1) * R₁; let q : ℝ := R₁ / R
  have hQ_level : ∀ n : ℕ, ∀ z ∈ jordanLevelDomain D R₁, ‖(Q n).eval z‖ ≤ C_Q * q ^ n := by
    intro n z hz; rcases hz with hzD | ⟨hzDc, hzφ⟩
    · have hpow1 : R ^ (-(n : ℤ)) ≤ R₁ * q ^ n := by
        dsimp only [q]
        rw [zpow_neg, zpow_natCast, div_pow, mul_div_assoc', ← pow_succ', inv_eq_one_div]
        exact div_le_div_of_nonneg_right (one_le_pow₀ hR₁_gt.le) (pow_nonneg hR_pos.le n)
      exact (hQ_closure n z (subset_closure hzD)).trans
        ((mul_le_mul_of_nonneg_left hpow1 (by positivity)).trans_eq (by dsimp [C_Q]; ring))
    · calc ‖(Q n).eval z‖
          ≤ supNormOn (closure D) (fun w ↦ (Q n).eval w) *
              ‖exteriorConformalMap D z‖ ^ (n + 1) :=
            norm_eval_le_supNormOn_mul_exteriorConformalMap_pow hD (Q n) (hQdeg n) z hzDc
        _ ≤ (2 * (M + 1) * R ^ (-(n : ℤ))) * R₁ ^ (n + 1) :=
          mul_le_mul (supNormOn_le (hQ_closure n) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hzφ.le (n + 1)) (by positivity) (by positivity)
        _ = C_Q * q ^ n := by dsimp [C_Q, q]; rw [zpow_neg, zpow_natCast, pow_succ', div_pow]; ring
  have hsumm : Summable (fun n : ℕ ↦ C_Q * q ^ n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR_pos).mpr hR₁_lt)).mul_left C_Q
  refine ⟨fun z ↦ (P 0).eval z + ∑' n : ℕ, (Q n).eval z,
    (((P 0).differentiable.differentiableOn.add (differentiableOn_tsum_of_summable_norm hsumm
      (fun n ↦ (Q n).differentiable.differentiableOn) (isOpen_jordanLevelDomain hD R₁)
      hQ_level)).analyticOnNhd (isOpen_jordanLevelDomain hD R₁)), fun z hz ↦ ?_⟩
  have hsumm_z : Summable (fun n : ℕ ↦ (Q n).eval z) := Summable.of_norm_bounded hsumm
    fun n ↦ hQ_level n z (closure_subset_jordanLevelDomain hD hR₁_gt hz)
  have htelesc : ∀ N : ℕ, (P 0).eval z + ∑ n ∈ Finset.range N, (Q n).eval z = (P N).eval z :=
    fun N ↦ by induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; simp [Q]
  have hlim_f : Tendsto (fun N : ℕ ↦ (P N).eval z) atTop (𝓝 (f z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hR_pos.le)
      (inv_lt_one_of_one_lt₀ hR)).const_mul (M + 1)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    have hbd := (norm_le_supNormOn hD.isCompact_closure
      (hf_cont.sub (P N).continuous.continuousOn) hz).trans (hPerr N)
    simp only [Pi.sub_apply] at hbd
    rw [norm_sub_rev (f z), zpow_neg, zpow_natCast, ← inv_pow] at hbd; exact hbd
  exact tendsto_nhds_unique ((tendsto_const_nhds.add hsumm_z.hasSum.tendsto_sum_nat).congr htelesc)
    hlim_f

end JordanLevelDomain

/-! ### 2. Faber-Series Geometric Polynomial Convergence on Jordan Level Domains -/

section FaberGeometricConvergence

private noncomputable def levelCurve (D : Set ℂ) (r : ℝ) : ℝ → ℂ :=
  fun t ↦ exteriorConformalInv D (circleMap 0 r t)

private lemma sphere_subset_compl_closedBall {r : ℝ} (hr : 1 < r) :
    sphere (0 : ℂ) r ⊆ (closedBall (0 : ℂ) 1)ᶜ := fun _ hu ↦ by
  simpa [mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hu] using hr

private lemma contDiffOn_levelCurve {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) (a b : ℝ) : ContDiffOn ℝ 1 (levelCurve D r) (uIcc a b) := fun t _ ↦ by
  have hψ_cd : ContDiffAt ℂ 1 (exteriorConformalInv D) (circleMap 0 r t) :=
    ((exteriorConformalInv_differentiableOn hD).analyticAt
      (isClosed_closedBall.isOpen_compl.mem_nhds (sphere_subset_compl_closedBall hr
        (circleMap_mem_sphere 0 (zero_lt_one.trans hr).le t)))).contDiffAt.of_le le_top
  exact ((hψ_cd.restrict_scalars ℝ).comp t (contDiff_circleMap 0 r).contDiffAt).contDiffWithinAt

private lemma isPiecewiseC1On_levelCurve {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) : TauCeti.IsPiecewiseC1On (levelCurve D r) 0 (2 * Real.pi) :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_levelCurve hD hr 0 (2 * Real.pi))

private noncomputable def levelCycle {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) : TauCeti.Contour.Cycle :=
  FreeAddCommGroup.of (TauCeti.Contour.AbsolutelyContinuousClosedCurve.of (levelCurve D r)
    (contDiffOn_levelCurve hD hr 0 (2 * Real.pi)).absolutelyContinuousOnInterval
    (by simp [levelCurve, circleMap]))

private lemma trace_levelCycle {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) :
    TauCeti.Contour.Cycle.trace (levelCycle hD hr) = exteriorConformalInv D '' sphere 0 r := by
  rw [levelCycle, TauCeti.Contour.Cycle.trace_of_raw,
    show levelCurve D r '' uIcc 0 (2 * Real.pi) =
      (exteriorConformalInv D ∘ circleMap 0 r) '' uIcc 0 (2 * Real.pi) from rfl,
    Set.image_comp, Complex.image_circleMap_uIcc, abs_of_pos (zero_lt_one.trans hr)]

private lemma integral_levelCycle {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) (F : ℂ → ℂ) :
    TauCeti.Contour.Cycle.integral F (levelCycle hD hr) =
      ∮ u in C(0, r), F (exteriorConformalInv D u) * deriv (exteriorConformalInv D) u := by
  rw [levelCycle, TauCeti.Contour.Cycle.integral_of_raw, circleIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hψ_at := (exteriorConformalInv_differentiableOn hD).differentiableAt
    (isClosed_closedBall.isOpen_compl.mem_nhds (sphere_subset_compl_closedBall hr
      (circleMap_mem_sphere 0 (zero_lt_one.trans hr).le t)))
  have hcd := (hψ_at.hasDerivAt.scomp t (differentiable_circleMap 0 r t).hasDerivAt).deriv
  change deriv (exteriorConformalInv D ∘ circleMap 0 r) t • _ = _
  rw [hcd, smul_eq_mul, smul_eq_mul]
  change _ = deriv (circleMap 0 r) t * (F (levelCurve D r t) * _); ring

private lemma tendsto_cobounded_exteriorConformalInv {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    Tendsto (exteriorConformalInv D) (cobounded ℂ) (cobounded ℂ) := by
  obtain ⟨a, ha, hψ_lim⟩ := exteriorConformalInv_tendsto_div_id hD
  rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]; intro R _
  have hnear : ∀ᶠ w in cobounded ℂ, a / 2 ≤ ‖exteriorConformalInv D w / w‖ :=
    hψ_lim.norm.eventually (le_mem_nhds
      (by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; exact half_lt_self ha))
  filter_upwards [hnear,
    (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop (max (2 * R / a) 1)] with w hw1 hw2
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le ((le_max_right _ _).trans hw2)
  rw [norm_div] at hw1
  calc R = (a / 2) * (2 * R / a) := by field_simp [ha.ne']
    _ ≤ (a / 2) * ‖w‖ := by gcongr; exact (le_max_left _ _).trans hw2
    _ ≤ (‖exteriorConformalInv D w‖ / ‖w‖) * ‖w‖ := by gcongr
    _ = ‖exteriorConformalInv D w‖ := div_mul_cancel₀ _ hw0.ne'

private lemma windingNumber_levelCycle_eq_one {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : z ∈ closure D) :
    TauCeti.Contour.Cycle.windingNumber z (levelCycle hD hr) = 1 := by
  obtain ⟨p, hp⟩ := hD.nonempty
  have htrace_disj : Disjoint (closure D) (TauCeti.Contour.Cycle.trace (levelCycle hD hr)) := by
    rw [trace_levelCycle hD hr, disjoint_left]; rintro w hw ⟨u, hu, rfl⟩
    exact (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo
      (sphere_subset_compl_closedBall hr hu) hw
  have hp_wind : TauCeti.Contour.Cycle.windingNumber p (levelCycle hD hr) = 1 := by
    have hp_raw := unitCircleWindingNumber_exteriorConformalInv_mul hD hp hr
    let γ : ℝ → ℂ := levelCurve D r
    have hγ_eq : (fun t : ℝ ↦ exteriorConformalInv D ((r : ℂ) * Complex.exp ((t : ℂ) * I))) = γ :=
      funext fun t ↦ by simp [γ, levelCurve, circleMap]
    have hγ_avoid : ∀ t : ℝ, γ t ≠ p := fun t htp ↦
      htrace_disj.notMem_of_mem_left (subset_closure hp) (trace_levelCycle hD hr ▸
        ⟨circleMap 0 r t, circleMap_mem_sphere 0 (zero_lt_one.trans hr).le t, htp⟩)
    have hγ_pw1 : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_levelCurve hD hr (-Real.pi) Real.pi)
    have hγ_pw2 := isPiecewiseC1On_levelCurve hD hr
    rw [unitCircleWindingNumber_def, hγ_eq] at hp_raw
    rw [levelCycle, TauCeti.Contour.Cycle.windingNumber_of_raw,
      TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_pw2.continuousOn
        (fun t _ ↦ hγ_avoid t) (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
          hγ_pw2.continuousOn (fun t _ ↦ hγ_avoid t) hγ_pw2.intervalIntegrable_deriv),
      ← hp_raw, TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_pw1.continuousOn
        (fun t _ ↦ hγ_avoid t) (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
          hγ_pw1.continuousOn (fun t _ ↦ hγ_avoid t) hγ_pw1.intervalIntegrable_deriv)]
    congr 1
    have hper : Function.Periodic (fun t : ℝ ↦ (γ t - p)⁻¹ * deriv γ t) (2 * Real.pi) := fun t ↦ by
      have hγ_per : Function.Periodic γ (2 * Real.pi) := fun s ↦ by
        simp [γ, levelCurve, circleMap, ofReal_add, add_mul, Complex.exp_add,
          Complex.exp_two_pi_mul_I]
      have hd_per : deriv γ (t + 2 * Real.pi) = deriv γ t := by
        have hcomp : (fun s ↦ γ (s + 2 * Real.pi)) = γ := funext hγ_per
        simpa only [Function.comp_def, hcomp] using (deriv_comp_add_const γ (2 * Real.pi) t).symm
      dsimp only; rw [hγ_per t, hd_per]
    simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  have hsub_compl : closure D ⊆ (TauCeti.Contour.Cycle.trace (levelCycle hD hr))ᶜ :=
    fun _ hw ↦ disjoint_left.mp htrace_disj hw
  rw [TauCeti.Contour.Cycle.windingNumber_eq_of_mem_connectedComponentIn
    (hD.isConnected.closure.isPreconnected.subset_connectedComponentIn
      (subset_closure hp) hsub_compl hz), hp_wind]

private lemma isNullHomologous_levelCycle {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hrr : r₁ < r₂) :
    TauCeti.Contour.Cycle.IsNullHomologous (levelCycle hD hr₁) (jordanLevelDomain D r₂) := by
  rw [TauCeti.Contour.Cycle.isNullHomologous_iff]; intro w hw
  have hwDc : w ∈ Dᶜ := fun hwD ↦ hw (Or.inl hwD)
  have hwr₂ : r₂ ≤ ‖exteriorConformalMap D w‖ :=
    by_contra fun hlt ↦ hw (Or.inr ⟨hwDc, not_le.mp hlt⟩)
  have hφw : exteriorConformalMap D w ∈ (closedBall (0 : ℂ) r₁)ᶜ := by
    simpa [mem_compl_iff, mem_closedBall_zero_iff] using hrr.trans_le hwr₂
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
  have hconn_out : IsConnected ((closedBall (0 : ℂ) r₁)ᶜ : Set ℂ) := by
    rw [← TauCeti.jordanOutside_sphere 0 hr₁_pos.le]
    exact (TauCeti.isJordanCurve_sphere 0 hr₁_pos).isConnected_jordanOutside
  have hsub_ballc : ((closedBall (0 : ℂ) r₁)ᶜ : Set ℂ) ⊆ (ball (0 : ℂ) 1)ᶜ := fun u hu ↦ by
    have hlt : r₁ < ‖u‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hu
    simpa [mem_compl_iff, mem_ball_zero_iff] using (hr₁.trans hlt).le
  have himg_disj : exteriorConformalInv D '' (closedBall (0 : ℂ) r₁)ᶜ ⊆
      (TauCeti.Contour.Cycle.trace (levelCycle hD hr₁))ᶜ := by
    rintro z ⟨u, hu, rfl⟩ htrace
    rw [trace_levelCycle hD hr₁] at htrace; obtain ⟨v, hv, heq⟩ := htrace
    have huv := (exteriorConformalInv_bijOn_compl_ball hD).injOn (hsub_ballc hu)
      (compl_subset_compl.mpr ball_subset_closedBall
        (sphere_subset_compl_closedBall hr₁ hv)) heq.symm
    have hvn : ‖v‖ = r₁ := mem_sphere_zero_iff_norm.mp hv
    have hun : r₁ < ‖u‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hu
    linarith [congrArg norm huv]
  have hsub_comp := (hconn_out.image _ ((exteriorConformalInv_continuousOn hD).mono
    hsub_ballc)).isPreconnected.subset_connectedComponentIn
    ⟨exteriorConformalMap D w, hφw, exteriorConformalInv_leftInvOn hD hwDc⟩ himg_disj
  have hunbdd : ¬ IsBounded (exteriorConformalInv D '' (closedBall (0 : ℂ) r₁)ᶜ) := fun hb ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    obtain ⟨u, hu1, hu2⟩ :=
      ((tendsto_norm_cobounded_atTop.comp
        (tendsto_cobounded_exteriorConformalInv hD)).eventually_gt_atTop M |>.and
        ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop r₁)).exists
    dsimp only [Function.comp_def] at hu1
    linarith [hM _ ⟨u, by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hu2, rfl⟩]
  exact TauCeti.Contour.Cycle.windingNumber_eq_zero_of_unbounded_component
    fun hb ↦ hunbdd (hb.subset hsub_comp)

private lemma analyticOnNhd_inv_mul_of_tendsto {f : ℂ → ℂ} {R c : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hlim : Tendsto (fun z ↦ f z / z) (cobounded ℂ) (𝓝 (c : ℂ))) :
    AnalyticOnNhd ℂ (fun ζ : ℂ ↦ if ζ = 0 then (c : ℂ) else ζ * f ζ⁻¹) (ball 0 R⁻¹) := by
  let k : ℂ → ℂ := fun ζ ↦ if ζ = 0 then (c : ℂ) else ζ * f ζ⁻¹
  have hk_punct : DifferentiableOn ℂ k (ball (0 : ℂ) R⁻¹ \ {0}) := by
    have hmaps : MapsTo (fun ζ : ℂ ↦ ζ⁻¹) (ball (0 : ℂ) R⁻¹ \ {0}) (closedBall (0 : ℂ) R)ᶜ :=
      fun ζ ⟨hζb, hζ0⟩ ↦ by
        have h2 : R < ‖ζ⁻¹‖ := by
          rw [norm_inv]; exact (lt_inv_comm₀ (norm_pos_iff.mpr hζ0) hR).mp (by simpa using hζb)
        simpa [mem_compl_iff, mem_closedBall_zero_iff] using h2
    have hk_base : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ * f ζ⁻¹) (ball (0 : ℂ) R⁻¹ \ {0}) :=
      differentiableOn_id.mul
        (hf.comp (differentiableOn_inv.mono fun ζ (hζ : ζ ∈ ball (0 : ℂ) R⁻¹ \ {0}) ↦ hζ.2) hmaps)
    exact hk_base.congr fun ζ hζ ↦ by dsimp [k]; rw [ite_eq_right (fun h0 : ζ = 0 ↦ hζ.2 h0)]
  have hk_cont0 : ContinuousAt k 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hcomp : Tendsto (fun ζ : ℂ ↦ ζ * f ζ⁻¹) (𝓝[≠] 0) (nhds (c : ℂ)) :=
      (hlim.comp tendsto_inv₀_nhdsNE_zero).congr'
        (eventually_nhdsWithin_of_forall fun ζ (_ : ζ ≠ 0) ↦ by
          dsimp only [Function.comp_def]; rw [div_inv_eq_mul, mul_comm])
    simpa [k] using hcomp.congr'
      (eventually_nhdsWithin_of_forall fun _ (hζ : _ ≠ 0) ↦ (ite_eq_right hζ).symm)
  exact ((differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR)))).mp
      ⟨hk_punct, hk_cont0⟩).analyticOnNhd isOpen_ball

private lemma analyticOnNhd_inverted_exteriorConformalMap {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    ∃ (c : ℝ) (R_D : ℝ), 0 < c ∧ 0 < R_D ∧ closure D ⊆ ball 0 R_D ∧
      AnalyticOnNhd ℂ (fun ζ : ℂ ↦ if ζ = 0 then (c : ℂ) else ζ * exteriorConformalMap D ζ⁻¹)
        (ball 0 R_D⁻¹) := by
  obtain ⟨c, hc, hlim⟩ := exteriorConformalMap_tendsto_div_id hD
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.subset_closedBall 0
  let R_D : ℝ := max R₀ 0 + 1
  have hR_D : 0 < R_D := by positivity
  have hcl : closure D ⊆ ball (0 : ℂ) R_D := (closure_minimal hR₀ isClosed_closedBall).trans
    (closedBall_subset_ball (by dsimp [R_D]; linarith [le_max_left R₀ 0]))
  exact ⟨c, R_D, hc, hR_D, hcl, analyticOnNhd_inv_mul_of_tendsto hR_D
    ((exteriorConformalMap_differentiableOn hD).mono fun w hw hcl_w ↦
      hw (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hcl hcl_w)).le)) hlim⟩

private noncomputable def faberFPS {k_φ : ℂ → ℂ} (hk : AnalyticAt ℂ k_φ 0) (n : ℕ) :
    FormalMultilinearSeries ℂ ℂ ℂ := (hk.fun_pow n).choose

private noncomputable def jordanFaberPoly {k_φ : ℂ → ℂ} (hk : AnalyticAt ℂ k_φ 0) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (faberFPS hk n j fun _ ↦ 1) * Polynomial.X ^ (n - j)

private lemma natDegree_jordanFaberPoly_le {k_φ : ℂ → ℂ} (hk : AnalyticAt ℂ k_φ 0) (n : ℕ) :
    (jordanFaberPoly hk n).natDegree ≤ n :=
  (natDegree_sum_le (Finset.range (n + 1)) _).trans (Finset.sup_le fun j _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le (n - j)).trans (Nat.sub_le n j)))

private lemma eval_jordanFaberPoly {k_φ : ℂ → ℂ} (hk : AnalyticAt ℂ k_φ 0) (n : ℕ)
    {w : ℂ} (hw : w ≠ 0) :
    (jordanFaberPoly hk n).eval w = w ^ n * (faberFPS hk n).partialSum (n + 1) w⁻¹ := by
  rw [jordanFaberPoly, ← Polynomial.coe_evalRingHom, map_sum,
    FormalMultilinearSeries.partialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsmul : faberFPS hk n j (fun _ ↦ w⁻¹) = (w⁻¹) ^ j * faberFPS hk n j (fun _ ↦ 1) := by
    simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] using
      (faberFPS hk n j).map_smul_univ (fun _ ↦ w⁻¹) (fun _ ↦ 1)
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, hsmul]
  have hpow : w ^ (n - j) * w ^ j = w ^ n := by rw [← pow_add, Nat.sub_add_cancel hjn]
  calc (faberFPS hk n j fun _ ↦ 1) * w ^ (n - j)
      = (faberFPS hk n j fun _ ↦ 1) * w ^ (n - j) * (w ^ j * (w⁻¹) ^ j) := by
        rw [← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
    _ = (faberFPS hk n j fun _ ↦ 1) * (w ^ (n - j) * w ^ j) * (w⁻¹) ^ j := by ring
    _ = w ^ n * ((w⁻¹) ^ j * (faberFPS hk n j fun _ ↦ 1)) := by rw [hpow]; ring

private lemma residueAtInfty_faber_diff_eq_zero {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {c R_D : ℝ} (hR_D : 0 < R_D) (hcl_ball : closure D ⊆ ball 0 R_D)
    (hk : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ if ζ = 0 then (c : ℂ) else ζ * exteriorConformalMap D ζ⁻¹) (ball 0 R_D⁻¹))
    (n : ℕ) {z : ℂ} (hz : z ∈ closure D) :
    TauCeti.Contour.residueAtInfty (fun w ↦ ((exteriorConformalMap D w) ^ n -
      (jordanFaberPoly (hk 0 (mem_ball_self (inv_pos.mpr hR_D))) n).eval w) / (w - z)) = 0 ∧
      TauCeti.Contour.MeromorphicAtInfty (fun w ↦ ((exteriorConformalMap D w) ^ n -
        (jordanFaberPoly (hk 0 (mem_ball_self (inv_pos.mpr hR_D))) n).eval w) / (w - z)) := by
  let k_φ : ℂ → ℂ := fun ζ ↦ if ζ = 0 then (c : ℂ) else ζ * exteriorConformalMap D ζ⁻¹
  let hk0 := hk 0 (mem_ball_self (inv_pos.mpr hR_D))
  let P_n := jordanFaberPoly hk0 n
  have hdiff_ext : DifferentiableOn ℂ
      (fun w ↦ ((exteriorConformalMap D w) ^ n - P_n.eval w) / (w - z)) {w : ℂ | R_D < ‖w‖} :=
    fun w hw ↦ by
      have hw_cl : w ∈ (closure D)ᶜ :=
        fun hcl_w ↦ not_lt_of_gt (mem_ball_zero_iff.mp (hcl_ball hcl_w)) hw
      have hφ_at := (exteriorConformalMap_differentiableOn hD).differentiableAt
        (isClosed_closure.isOpen_compl.mem_nhds hw_cl)
      exact (((hφ_at.pow n).sub P_n.differentiableAt).div (differentiableAt_id.sub_const z)
        (sub_ne_zero.mpr fun heq : w = z ↦ hw_cl (heq ▸ hz))).differentiableWithinAt
  obtain ⟨C, hC⟩ :=
    Asymptotics.isBigO_iff.mp ((hk0.fun_pow n).choose_spec.isBigO_sub_partialSum_pow (n + 1))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hC
  have hbound : ∃ M : ℝ, ∀ᶠ w in cobounded ℂ,
      ‖w ^ 2 * (((exteriorConformalMap D w) ^ n - P_n.eval w) / (w - z))‖ ≤ M := by
    refine ⟨2 * max C 0, ?_⟩
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop
      (max δ⁻¹ (2 * ‖z‖ + 1))] with w hw
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (le_trans (by positivity) (le_max_right _ _)) hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
    have htail : ‖k_φ w⁻¹ ^ n - (faberFPS hk0 n).partialSum (n + 1) w⁻¹‖ ≤
        C * (‖w‖ ^ (n + 1))⁻¹ := by
      have h1 := hδ_ball (by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_of_inv_lt₀ hδ ((le_max_left _ _).trans_lt hw))
      simp only [mem_ofPred_eq, zero_add,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h1
      simpa [k_φ, faberFPS, norm_inv, inv_pow] using h1
    have hnum_eq : (exteriorConformalMap D w) ^ n - P_n.eval w =
        w ^ n * (k_φ w⁻¹ ^ n - (faberFPS hk0 n).partialSum (n + 1) w⁻¹) := by
      rw [eval_jordanFaberPoly hk0 n hw0, mul_sub]; congr 1
      dsimp only [k_φ]; rw [ite_eq_right (inv_ne_zero hw0), inv_inv, mul_pow, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hw0, one_pow, one_mul]
    have hden_bd : ‖w‖ / 2 ≤ ‖w - z‖ := by
      linarith [norm_sub_norm_le w z, (le_max_right δ⁻¹ (2 * ‖z‖ + 1)).trans_lt hw]
    rw [norm_mul, norm_pow, norm_div, hnum_eq, norm_mul, norm_pow]
    have htail_nn : 0 ≤ C * (‖w‖ ^ (n + 1))⁻¹ := (norm_nonneg _).trans htail
    calc ‖w‖ ^ 2 * (‖w‖ ^ n * ‖k_φ w⁻¹ ^ n - (faberFPS hk0 n).partialSum (n + 1) w⁻¹‖ / ‖w - z‖)
        ≤ ‖w‖ ^ 2 * (‖w‖ ^ n * (C * (‖w‖ ^ (n + 1))⁻¹) / (‖w‖ / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg (by positivity) htail_nn)
            (mul_le_mul_of_nonneg_left htail (by positivity))
            (by positivity) hden_bd) (by positivity)
      _ = 2 * C := by rw [pow_succ']; field_simp [hw_pos.ne']; ring
      _ ≤ 2 * max C 0 := by linarith [le_max_left C 0]
  exact (TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_mul_le
    hR_D.le hdiff_ext hbound).symm

private lemma integral_exteriorConformalMap_pow_div_sub {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {c R_D : ℝ} (hR_D : 0 < R_D)
    (hcl_ball : closure D ⊆ ball 0 R_D)
    (hk : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ if ζ = 0 then (c : ℂ) else ζ * exteriorConformalMap D ζ⁻¹) (ball 0 R_D⁻¹))
    {r₀ : ℝ} (hr₀ : 1 < r₀) (n : ℕ) {z : ℂ} (hz : z ∈ closure D) :
    TauCeti.Contour.Cycle.integral (fun w ↦ (exteriorConformalMap D w) ^ n / (w - z))
      (levelCycle hD hr₀) = 2 * (Real.pi : ℂ) * I *
        (jordanFaberPoly (hk 0 (mem_ball_self (inv_pos.mpr hR_D))) n).eval z := by
  let P_n := jordanFaberPoly (hk 0 (mem_ball_self (inv_pos.mpr hR_D))) n
  let R : ℝ := R_D + 1; have hR_pos : 0 < R := by positivity
  have hcl_R : closure D ⊆ ball (0 : ℂ) R :=
    hcl_ball.trans (ball_subset_ball (by dsimp [R]; linarith))
  have hdiff_ext : DifferentiableOn ℂ (fun w ↦ (exteriorConformalMap D w) ^ n / (w - z))
      (Set.univ \ closure D) := fun w hw ↦ by
    have hw_cl : w ∈ (closure D)ᶜ := by simpa using hw
    have hφ_at := (exteriorConformalMap_differentiableOn hD).differentiableAt
      (isClosed_closure.isOpen_compl.mem_nhds hw_cl)
    exact ((hφ_at.pow n).div (differentiableAt_id.sub_const z)
      (sub_ne_zero.mpr fun heq : w = z ↦ hw_cl (heq ▸ hz))).differentiableWithinAt
  have hC_in : TauCeti.Contour.Cycle.IsIn (levelCycle hD hr₀) (Set.univ \ closure D) := by
    rw [TauCeti.Contour.Cycle.isIn_iff, trace_levelCycle hD hr₀]; rintro w ⟨u, hu, rfl⟩
    exact ⟨trivial, (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo
      (sphere_subset_compl_closedBall hr₀ hu)⟩
  have hD_in :
      TauCeti.Contour.Cycle.IsIn (TauCeti.Contour.circleCycle 0 R) (Set.univ \ closure D) := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
    intro w hw; refine ⟨trivial, fun hcl_w ↦ ?_⟩
    have hw_norm : ‖w‖ = R := by simpa [abs_of_pos hR_pos] using hw
    linarith [mem_ball_zero_iff.mp (hcl_ball hcl_w), show R = R_D + 1 from rfl]
  have hwind_eq : ∀ w ∈ closure D, TauCeti.Contour.Cycle.windingNumber w (levelCycle hD hr₀) =
        TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R) := fun w hw ↦ by
    rw [windingNumber_levelCycle_eq_one hD hr₀ hw,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_zero_right] using hcl_R hw)]
  rw [TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq isOpen_univ isClosed_closure
    hdiff_ext hC_in hD_in (TauCeti.Contour.Cycle.isNullHomologous_univ _)
    (TauCeti.Contour.Cycle.isNullHomologous_univ _) hwind_eq,
    TauCeti.Contour.Cycle.integral_circleCycle]
  let g_diff : ℂ → ℂ := fun w ↦ ((exteriorConformalMap D w) ^ n - P_n.eval w) / (w - z)
  let g_poly : ℂ → ℂ := fun w ↦ P_n.eval w / (w - z)
  have hg_diff_ext : DifferentiableOn ℂ g_diff {w : ℂ | R_D < ‖w‖} := fun w hw ↦ by
    have hw_cl : w ∈ (closure D)ᶜ :=
      fun hcl_w ↦ not_lt_of_gt (mem_ball_zero_iff.mp (hcl_ball hcl_w)) hw
    have hφ_at := (exteriorConformalMap_differentiableOn hD).differentiableAt
      (isClosed_closure.isOpen_compl.mem_nhds hw_cl)
    exact (((hφ_at.pow n).sub P_n.differentiableAt).div (differentiableAt_id.sub_const z)
      (sub_ne_zero.mpr fun heq : w = z ↦ hw_cl (heq ▸ hz))).differentiableWithinAt
  have hg_poly_ext : DifferentiableOn ℂ g_poly {w : ℂ | R_D < ‖w‖} := fun w hw ↦ by
    have hw_cl : w ∈ (closure D)ᶜ :=
      fun hcl_w ↦ not_lt_of_gt (mem_ball_zero_iff.mp (hcl_ball hcl_w)) hw
    exact (P_n.differentiableAt.div (differentiableAt_id.sub_const z)
      (sub_ne_zero.mpr fun heq : w = z ↦ hw_cl (heq ▸ hz))).differentiableWithinAt
  have hsph_sub : sphere (0 : ℂ) R ⊆ {w : ℂ | R_D < ‖w‖} := fun w hw ↦ by
    rw [mem_sphere_zero_iff_norm] at hw; change R_D < ‖w‖; dsimp [R] at hw; linarith
  obtain ⟨hres0, hmero⟩ := residueAtInfty_faber_diff_eq_zero hD hR_D hcl_ball hk n hz
  have hint_diff : (∮ w in C(0, R), g_diff w) = 0 := by
    rw [TauCeti.Contour.circleIntegral_eq_neg_two_pi_I_mul_residueAtInfty hR_D.le
      (by dsimp [R]; linarith) hg_diff_ext hmero, hres0, mul_zero]
  have hint_poly : (∮ w in C(0, R), g_poly w) = 2 * (Real.pi : ℂ) * I * P_n.eval z := by
    simpa [g_poly, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      P_n.differentiable.differentiableOn.circleIntegral_one_div_sub_pow_smul
        (c := (0 : ℂ)) (R := R) 0 (hcl_R hz)
  rw [show (fun w ↦ (exteriorConformalMap D w) ^ n / (w - z)) = fun w ↦ g_diff w + g_poly w from
    funext fun _ ↦ by dsimp only [g_diff, g_poly]; ring,
    circleIntegral.integral_add
      (ContinuousOn.circleIntegrable hR_pos.le (hg_diff_ext.continuousOn.mono hsph_sub))
      (ContinuousOn.circleIntegrable hR_pos.le (hg_poly_ext.continuousOn.mono hsph_sub)),
    hint_diff, zero_add, hint_poly]

private lemma faberKernel_coeff_eq_eval {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {c a R_D r₀ : ℝ} (ha : 0 < a) (hR_D : 0 < R_D) (hr₀ : 1 < r₀)
    (hcl_ball : closure D ⊆ ball 0 R_D)
    (hk_φ : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ if ζ = 0 then (c : ℂ) else ζ * exteriorConformalMap D ζ⁻¹) (ball 0 R_D⁻¹))
    (hk_ψ : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ if ζ = 0 then (a : ℂ) else ζ * exteriorConformalInv D ζ⁻¹) (ball 0 1))
    (hk_ψ_eq : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 →
      (if ζ = 0 then (a : ℂ) else ζ * exteriorConformalInv D ζ⁻¹) -
        ζ * deriv (fun u : ℂ ↦ if u = 0 then (a : ℂ) else u * exteriorConformalInv D u⁻¹) ζ =
        deriv (exteriorConformalInv D) ζ⁻¹)
    {z : ℂ} (hz : z ∈ closure D) :
    let k_ψ := fun ζ : ℂ ↦ if ζ = 0 then (a : ℂ) else ζ * exteriorConformalInv D ζ⁻¹
    let H_z := fun ζ : ℂ ↦ (k_ψ ζ - ζ * deriv k_ψ ζ) / (k_ψ ζ - ζ * z)
    DifferentiableOn ℂ H_z (ball 0 1) ∧
    (∀ u ∈ (closedBall (0 : ℂ) 1)ᶜ,
      H_z u⁻¹ = u * deriv (exteriorConformalInv D) u / (exteriorConformalInv D u - z)) ∧
    ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n H_z 0 =
      (jordanFaberPoly (hk_φ 0 (mem_ball_self (inv_pos.mpr hR_D))) n).eval z := by
  let ψ := exteriorConformalInv D; let φ := exteriorConformalMap D
  let k_ψ : ℂ → ℂ := fun ζ ↦ if ζ = 0 then (a : ℂ) else ζ * ψ ζ⁻¹
  let H_z : ℂ → ℂ := fun ζ ↦ (k_ψ ζ - ζ * deriv k_ψ ζ) / (k_ψ ζ - ζ * z)
  have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, k_ψ ζ - ζ * z ≠ 0 := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simpa [k_ψ] using ha.ne'
    · have hζ_ext : ζ⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ := by
        simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_inv] using
          (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr (by simpa [mem_ball_zero_iff] using hζ)
      have hψ_ne : ψ ζ⁻¹ ≠ z := fun heq ↦
        (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo hζ_ext
          (by change ψ ζ⁻¹ ∈ closure D; rw [heq]; exact hz)
      dsimp only [k_ψ]; rw [ite_eq_right hζ0, show ζ * ψ ζ⁻¹ - ζ * z = ζ * (ψ ζ⁻¹ - z) by ring]
      exact mul_ne_zero hζ0 (sub_ne_zero.mpr hψ_ne)
  have hH_diff : DifferentiableOn ℂ H_z (ball (0 : ℂ) 1) :=
    ((hk_ψ.differentiableOn.sub (differentiableOn_id.mul hk_ψ.deriv.differentiableOn)).div
      (hk_ψ.differentiableOn.sub (differentiableOn_id.mul (differentiableOn_const z))) hden_ne)
  have hH_eq : ∀ u ∈ (closedBall (0 : ℂ) 1)ᶜ, H_z u⁻¹ = u * deriv ψ u / (ψ u - z) := fun u hu ↦ by
    have hu_norm : 1 < ‖u‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu_norm)
    dsimp only [H_z, k_ψ]
    have hnum := hk_ψ_eq u⁻¹
      (by simpa [mem_ball_zero_iff, norm_inv] using inv_lt_one_of_one_lt₀ hu_norm) (inv_ne_zero hu0)
    change (_ - _ * deriv _ _) / (_ - _ * z) = _
    rw [hnum, inv_inv, ite_eq_right (inv_ne_zero hu0)]; dsimp only [ψ]; field_simp [hu0]
  refine ⟨hH_diff, hH_eq, fun n ↦ ?_⟩
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hb_ci : (n.factorial : ℂ)⁻¹ * iteratedDeriv n H_z 0 =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ ζ in C(0, r₀⁻¹), H_z ζ / ζ ^ (n + 1) := by
    have hcauchy := (hH_diff.mono (closedBall_subset_ball
      (inv_lt_one_of_one_lt₀ hr₀))).circleIntegral_one_div_sub_center_pow_smul
      (inv_pos.mpr hr₀_pos) n
    have hc1 : (∮ ζ in C(0, r₀⁻¹), (1 / (ζ - 0) ^ (n + 1)) • H_z ζ) =
        ∮ ζ in C(0, r₀⁻¹), H_z ζ / ζ ^ (n + 1) :=
      circleIntegral.integral_congr (inv_pos.mpr hr₀_pos).le fun ζ _ ↦ by
        simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hc1] at hcauchy; rw [hcauchy, smul_eq_mul, div_eq_mul_inv]; field_simp [h2piI]
  have hinv_ci : (∮ u in C(0, r₀), u ^ n * deriv ψ u / (ψ u - z)) =
      ∮ ζ in C(0, r₀⁻¹), H_z ζ / ζ ^ (n + 1) := by
    rw [TauCeti.Contour.circleIntegral_eq_circleIntegral_inv _ hr₀_pos]
    refine circleIntegral.integral_congr (inv_pos.mpr hr₀_pos).le fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = r₀⁻¹ := by simpa [abs_of_pos (inv_pos.mpr hr₀_pos)] using hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact inv_pos.mpr hr₀_pos)
    have hHζ := hH_eq ζ⁻¹
      (by simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_inv, hζ_norm] using hr₀)
    rw [inv_inv] at hHζ; simp only [smul_eq_mul, hHζ, zpow_neg]
    rw [inv_pow]; field_simp [hζ0]; rw [pow_succ']; ring
  have hcycle_ci : TauCeti.Contour.Cycle.integral (fun w ↦ (φ w) ^ n / (w - z))
      (levelCycle hD hr₀) = ∮ u in C(0, r₀), u ^ n * deriv ψ u / (ψ u - z) := by
    rw [integral_levelCycle hD hr₀]
    refine circleIntegral.integral_congr hr₀_pos.le fun u hu ↦ ?_
    have hun : ‖u‖ = r₀ := by simpa [abs_of_pos hr₀_pos] using hu
    have hφψ : φ (ψ u) = u := exteriorConformalInv_rightInvOn hD
      (by simpa [mem_compl_iff, mem_ball_zero_iff, hun] using hr₀.le)
    change (φ (ψ u) ^ n / (ψ u - z)) * deriv ψ u = u ^ n * deriv ψ u / (ψ u - z); rw [hφψ]; ring
  rw [hb_ci, ← hinv_ci, ← hcycle_ci,
    integral_exteriorConformalMap_pow_div_sub hD hR_D hcl_ball hk_φ hr₀ n hz,
    ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]

/-- **Faber-series geometric polynomial convergence on Jordan level domains**: if `f` is
holomorphic on `Complex.jordanLevelDomain D r` (`1 < r`), then for every `1 < s < r`, there exists
`M > 0` such that `polyBestError (closure D) n f ≤ M * s ^ (-n)` for all `n : ℕ`. -/
theorem polyBestError_le_geometric_of_jordanLevel {D : Set ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hD : TauCeti.IsJordanDomain D) (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (jordanLevelDomain D r)) :
    ∀ s : ℝ, 1 < s → s < r → ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closure D) n f ≤ M * s ^ (-(n : ℤ)) := by
  intro s hs1 hsr
  let r₁ : ℝ := (s + r) / 2; have hsr₁ : s < r₁ := by dsimp [r₁]; linarith
  have hr₁r : r₁ < r := by dsimp [r₁]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  let r₀ : ℝ := (1 + r₁ / s) / 2
  have hr₀_gt : 1 < r₀ := by have : 1 < r₁ / s := (one_lt_div hs_pos).mpr hsr₁; dsimp [r₀]; linarith
  have hsr₀ : s * r₀ < r₁ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hs_pos).mp (by dsimp [r₀]; linarith [(one_lt_div hs_pos).mpr hsr₁])
  have hr₀r₁ : r₀ < r₁ := lt_trans (lt_mul_left (zero_lt_one.trans hr₀_gt) hs1) hsr₀
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hr₁_pos : 0 < r₁ := hr₀_pos.trans hr₀r₁
  let ψ := exteriorConformalInv D; let φ := exteriorConformalMap D
  obtain ⟨c, R_D, _, hR_D, hcl_ball, hk_φ⟩ := analyticOnNhd_inverted_exteriorConformalMap hD
  obtain ⟨a, ha, hψ_lim⟩ := exteriorConformalInv_tendsto_div_id hD
  have hk_ψ : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ if ζ = 0 then (a : ℂ) else ζ * ψ ζ⁻¹) (ball 0 1) := by
    simpa [inv_one] using analyticOnNhd_inv_mul_of_tendsto one_pos
      (exteriorConformalInv_differentiableOn hD) hψ_lim
  let k_ψ : ℂ → ℂ := fun ζ ↦ if ζ = 0 then (a : ℂ) else ζ * ψ ζ⁻¹
  let P : ℕ → ℂ[X] := jordanFaberPoly (hk_φ 0 (mem_ball_self (inv_pos.mpr hR_D)))
  have hPdeg := natDegree_jordanFaberPoly_le (hk_φ 0 (mem_ball_self (inv_pos.mpr hR_D)))
  have hdist_pos : ∃ δ₀ > 0, ∀ w ∈ ψ '' sphere 0 r₀, ∀ z ∈ closure D, δ₀ ≤ ‖w - z‖ := by
    obtain ⟨z₀, hz₀⟩ := hD.nonempty
    have hK_cpct : IsCompact ((ψ '' sphere (0 : ℂ) r₀) ×ˢ closure D) :=
      ((isCompact_sphere (0 : ℂ) r₀).image_of_continuousOn
        ((exteriorConformalInv_continuousOn hD).mono fun _ hu ↦ compl_subset_compl.mpr
          ball_subset_closedBall (sphere_subset_compl_closedBall hr₀_gt hu))).prod
        hD.isCompact_closure
    obtain ⟨⟨w₀, z₁⟩, ⟨⟨u₀, hu₀, rfl⟩, hz₁⟩, hmin⟩ := hK_cpct.exists_isMinOn
      ⟨(ψ (r₀ : ℂ), z₀), ⟨⟨r₀, by simp [abs_of_pos hr₀_pos], rfl⟩, subset_closure hz₀⟩⟩
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hne : ψ u₀ - z₁ ≠ 0 := sub_ne_zero.mpr fun heq ↦
      (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo
        (sphere_subset_compl_closedBall hr₀_gt hu₀)
        (by change ψ u₀ ∈ closure D; rw [heq]; exact hz₁)
    exact ⟨‖ψ u₀ - z₁‖, norm_pos_iff.mpr hne,
      fun w hw z hz ↦ hmin (⟨hw, hz⟩ : (w, z) ∈ (ψ '' sphere (0 : ℂ) r₀) ×ˢ closure D)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hdist_pos
  obtain ⟨L₀, hL₀⟩ := (isCompact_sphere (0 : ℂ) r₀).exists_bound_of_continuousOn
    (((exteriorConformalInv_differentiableOn hD).deriv
      isClosed_closedBall.isOpen_compl).continuousOn.mono
      fun _ hu ↦ sphere_subset_compl_closedBall hr₀_gt hu)
  have hL₀_nn : 0 ≤ L₀ := (norm_nonneg _).trans (hL₀ r₀ (by simp [abs_of_pos hr₀_pos]))
  let C₀ : ℝ := L₀ * r₀ / δ₀
  have hP_bd : ∀ n : ℕ, ∀ z ∈ closure D, ‖(P n).eval z‖ ≤ C₀ * r₀ ^ n := fun n z hz ↦ by
    have hint := integral_exteriorConformalMap_pow_div_sub hD hR_D hcl_ball hk_φ hr₀_gt n hz
    rw [integral_levelCycle hD hr₀_gt] at hint
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hPz : (P n).eval z = (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ u in C(0, r₀), (φ (ψ u) ^ n / (ψ u - z)) * deriv ψ u := by
      rw [hint, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
    have hci_bd : ∀ u ∈ sphere (0 : ℂ) r₀,
        ‖(φ (ψ u) ^ n / (ψ u - z)) * deriv ψ u‖ ≤ r₀ ^ n / δ₀ * L₀ := fun u hu ↦ by
      have hun : ‖u‖ = r₀ := mem_sphere_zero_iff_norm.mp hu
      have hφψ : φ (ψ u) = u := exteriorConformalInv_rightInvOn hD
        (compl_subset_compl.mpr ball_subset_closedBall (sphere_subset_compl_closedBall hr₀_gt hu))
      dsimp only [φ, ψ] at hφψ ⊢; rw [norm_mul, norm_div, norm_pow, hφψ, hun]
      exact mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hr₀_pos.le n) hδ₀_pos
        (hδ₀_le (ψ u) ⟨u, hu, rfl⟩ z hz)) (hL₀ u hu) (norm_nonneg _) (by positivity)
    calc ‖(P n).eval z‖ = ‖(2 * (Real.pi : ℂ) * I)⁻¹ •
            ∮ u in C(0, r₀), (φ (ψ u) ^ n / (ψ u - z)) * deriv ψ u‖ := by rw [hPz, smul_eq_mul]
      _ ≤ r₀ * (r₀ ^ n / δ₀ * L₀) :=
          circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr₀_pos.le hci_bd
      _ = C₀ * r₀ ^ n := by dsimp only [C₀]; ring
  have hf_r₁ : ∀ u ∈ sphere (0 : ℂ) r₁, ψ u ∈ jordanLevelDomain D r := fun u hu ↦ by
    have hun : ‖u‖ = r₁ := mem_sphere_zero_iff_norm.mp hu
    have hu_ext := sphere_subset_compl_closedBall (hr₀_gt.trans hr₀r₁) hu
    refine Or.inr ⟨compl_subset_compl.mpr subset_closure
      ((exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo hu_ext), ?_⟩
    rw [exteriorConformalInv_rightInvOn hD
      (compl_subset_compl.mpr ball_subset_closedBall hu_ext), hun]; exact hr₁r
  obtain ⟨M_f, hM_f⟩ := (isCompact_sphere (0 : ℂ) r₁).exists_bound_of_continuousOn
    (hf.continuousOn.comp ((exteriorConformalInv_continuousOn hD).mono fun _ hu ↦
      compl_subset_compl.mpr ball_subset_closedBall
        (sphere_subset_compl_closedBall (hr₀_gt.trans hr₀r₁) hu)) hf_r₁)
  have hM_f_nn : 0 ≤ M_f := (norm_nonneg _).trans (hM_f r₁ (by simp [abs_of_pos hr₁_pos]))
  have hk_ψ_eq : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → k_ψ ζ - ζ * deriv k_ψ ζ = deriv ψ ζ⁻¹ := by
    intro ζ hζ hζ0
    have hζ_ext : ζ⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_inv] using
        (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr (by simpa [mem_ball_zero_iff] using hζ)
    have hψ_at := (exteriorConformalInv_differentiableOn hD).differentiableAt
      (isClosed_closedBall.isOpen_compl.mem_nhds hζ_ext)
    have hk_hd : HasDerivAt k_ψ (1 * ψ ζ⁻¹ + ζ * (deriv ψ ζ⁻¹ * (-(ζ ^ 2)⁻¹))) ζ :=
      ((hasDerivAt_id ζ).mul (hψ_at.hasDerivAt.comp ζ (hasDerivAt_inv hζ0))).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_ne.mem_nhds hζ0) fun u (hu : u ≠ 0) ↦ by
          change (if u = 0 then (a : ℂ) else u * ψ u⁻¹) = u * ψ u⁻¹; rw [ite_eq_right hu])
    rw [hk_hd.deriv]; dsimp only [k_ψ]; rw [ite_eq_right hζ0]; field_simp [hζ0]; ring
  let q_ratio : ℝ := r₀ / r₁; have hq0 : 0 ≤ q_ratio := by positivity
  have hq1 : q_ratio < 1 := (div_lt_one hr₁_pos).mpr hr₀r₁
  let M_tot : ℝ := max 1 (M_f * C₀ / (1 - q_ratio))
  refine ⟨M_tot, lt_of_lt_of_le one_pos (le_max_left _ _), fun N ↦ ?_⟩
  have hpoly_err : ∀ z ∈ closure D,
      ‖f z - (faberPartialSum P (faberCoeff f ψ r₁) N).eval z‖ ≤
        M_f * C₀ * q_ratio ^ (N + 1) / (1 - q_ratio) := by
    intro z hz
    obtain ⟨hH_diff, hH_eq, hb_eq⟩ :=
      faberKernel_coeff_eq_eval hD ha hR_D hr₀_gt hcl_ball hk_φ hk_ψ hk_ψ_eq hz
    let H_z : ℂ → ℂ := fun ζ ↦ (k_ψ ζ - ζ * deriv k_ψ ζ) / (k_ψ ζ - ζ * z)
    have hr₁_gt : 1 < r₁ := hr₀_gt.trans hr₀r₁
    have hf_cauchy : f z = (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ u in C(0, r₁), f (ψ u) * u⁻¹ * H_z u⁻¹ := by
      have hin : TauCeti.Contour.Cycle.IsIn (levelCycle hD hr₁_gt) (jordanLevelDomain D r) := by
        rw [TauCeti.Contour.Cycle.isIn_iff, trace_levelCycle hD hr₁_gt]
        rintro _ ⟨u, hu, rfl⟩; exact hf_r₁ u hu
      have hoff : z ∉ TauCeti.Contour.Cycle.trace (levelCycle hD hr₁_gt) := by
        rw [trace_levelCycle hD hr₁_gt]; rintro ⟨u, hu, heq⟩
        exact (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo
          (sphere_subset_compl_closedBall hr₁_gt hu) (by rw [heq]; exact hz)
      have hcauchy := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous
        (isOpen_jordanLevelDomain hD r) hf.differentiableOn hin
        (isNullHomologous_levelCycle hD hr₁_gt hr₁r) hoff
      rw [windingNumber_levelCycle_eq_one hD hr₁_gt hz, mul_one,
        integral_levelCycle hD hr₁_gt] at hcauchy
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hfz_ci : f z = (2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, r₁), (f (ψ u) / (ψ u - z)) * deriv ψ u := by
        rw [hcauchy, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
      rw [hfz_ci]; congr 1; refine circleIntegral.integral_congr hr₁_pos.le fun u hu ↦ ?_
      have hu_norm : ‖u‖ = r₁ := mem_sphere_zero_iff_norm.mp hu
      have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; exact hr₁_pos)
      have hH_u : H_z u⁻¹ = u * deriv ψ u / (ψ u - z) :=
        hH_eq u (sphere_subset_compl_closedBall hr₁_gt hu)
      dsimp only [ψ] at *; rw [hH_u]; field_simp [hu0]
    have hcont_f : ContinuousOn (fun u ↦ f (ψ u)) (sphere (0 : ℂ) r₁) :=
      hf.continuousOn.comp ((exteriorConformalInv_continuousOn hD).mono fun _ hu ↦
        compl_subset_compl.mpr ball_subset_closedBall
          (sphere_subset_compl_closedBall hr₁_gt hu)) hf_r₁
    have hcont_inv : ContinuousOn (fun u : ℂ ↦ u⁻¹) (sphere (0 : ℂ) r₁) :=
      continuousOn_inv₀.mono fun u hu h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp hu; rw [h0, norm_zero] at this; linarith
    have hci_H : CircleIntegrable (fun u ↦ f (ψ u) * u⁻¹ * H_z u⁻¹) 0 r₁ :=
      ContinuousOn.circleIntegrable hr₁_pos.le <| (hcont_f.mul hcont_inv).mul
        (hH_diff.continuousOn.comp hcont_inv fun u hu ↦ by
          simpa [mem_ball_zero_iff, norm_inv, mem_sphere_zero_iff_norm.mp hu] using
            inv_lt_one_of_one_lt₀ hr₁_gt)
    have hci_term : ∀ j : ℕ,
        CircleIntegrable (fun u ↦ f (ψ u) * u⁻¹ * ((P j).eval z * (u⁻¹) ^ j)) 0 r₁ := fun j ↦
      ContinuousOn.circleIntegrable hr₁_pos.le
        ((hcont_f.mul hcont_inv).mul (continuousOn_const.mul (hcont_inv.pow j)))
    have hci_fin : CircleIntegrable (fun u ↦ f (ψ u) * u⁻¹ *
        ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j) 0 r₁ := by
      convert CircleIntegrable.fun_sum (Finset.range (N + 1)) fun j _ ↦ hci_term j using 2 with u
      simp [Finset.mul_sum]
    have hsplit_sum : f z - (faberPartialSum P (faberCoeff f ψ r₁) N).eval z =
        (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ u in C(0, r₁), f (ψ u) * u⁻¹ *
          (H_z u⁻¹ - ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j) := by
      have hint_sub : (∮ u in C(0, r₁), f (ψ u) * u⁻¹ *
            (H_z u⁻¹ - ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j)) =
          (∮ u in C(0, r₁), f (ψ u) * u⁻¹ * H_z u⁻¹) - ∮ u in C(0, r₁),
            f (ψ u) * u⁻¹ * ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j := by
        simpa [mul_sub] using circleIntegral.integral_sub hci_H hci_fin
      have hint_fin : (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ u in C(0, r₁),
            f (ψ u) * u⁻¹ * ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j) =
          (faberPartialSum P (faberCoeff f ψ r₁) N).eval z := by
        rw [show (fun u ↦ f (ψ u) * u⁻¹ * ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j) =
            fun u ↦ ∑ j ∈ Finset.range (N + 1), f (ψ u) * u⁻¹ * ((P j).eval z * (u⁻¹) ^ j) from
            funext fun _ ↦ by simp [Finset.mul_sum],
          circleIntegral.integral_fun_sum fun j _ ↦ hci_term j, Finset.mul_sum,
          eval_faberPartialSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (fun u ↦ f (ψ u) * u⁻¹ * ((P j).eval z * (u⁻¹) ^ j)) =
            fun u ↦ (P j).eval z * (f (ψ u) / u ^ (j + 1)) from funext fun u ↦ by
            rw [inv_pow, pow_succ', div_eq_mul_inv, mul_inv]; ring,
          circleIntegral.integral_const_mul, faberCoeff_def]; ring
      rw [hint_sub, mul_sub, ← hf_cauchy, hint_fin]
    have hrem_bd : ∀ u ∈ sphere (0 : ℂ) r₁,
        ‖f (ψ u) * u⁻¹ * (H_z u⁻¹ - ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j)‖ ≤
          (M_f * r₁⁻¹) * (C₀ * q_ratio ^ (N + 1) / (1 - q_ratio)) := fun u hu ↦ by
      have hu_norm : ‖u‖ = r₁ := mem_sphere_zero_iff_norm.mp hu
      have huinv_ball : u⁻¹ ∈ ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff, norm_inv, hu_norm] using inv_lt_one_of_one_lt₀ hr₁_gt
      have hhas : HasSum (fun j : ℕ ↦ (P j).eval z * (u⁻¹) ^ j) (H_z u⁻¹) := by
        convert Complex.hasSum_taylorSeries_on_ball hH_diff huinv_ball using 1
        ext j; dsimp only; rw [smul_eq_mul, smul_eq_mul, ← hb_eq j]; ring
      have hterm_le : ∀ j : ℕ, ‖(P j).eval z * (u⁻¹) ^ j‖ ≤ C₀ * q_ratio ^ j := fun j ↦ by
        rw [norm_mul, norm_pow, norm_inv, hu_norm]
        exact (mul_le_mul_of_nonneg_right (hP_bd j z hz) (by positivity)).trans_eq
          (calc C₀ * r₀ ^ j * (r₁⁻¹) ^ j = C₀ * (r₀ ^ j * (r₁⁻¹) ^ j) := by ring
            _ = C₀ * q_ratio ^ j := by dsimp only [q_ratio]; rw [← mul_pow, ← div_eq_mul_inv])
      have hsumm_u := Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left C₀)
        hterm_le
      have htail_eq : H_z u⁻¹ - ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j =
          ∑' m : ℕ, (P (N + 1 + m)).eval z * (u⁻¹) ^ (N + 1 + m) := by
        have hs := hsumm_u.sum_add_tsum_nat_add (N + 1); rw [hhas.tsum_eq] at hs
        have hcomm : ∑' m : ℕ, (P (m + (N + 1))).eval z * (u⁻¹) ^ (m + (N + 1)) =
            ∑' m : ℕ, (P (N + 1 + m)).eval z * (u⁻¹) ^ (N + 1 + m) :=
          tsum_congr fun m ↦ by rw [add_comm m (N + 1)]
        rw [hcomm] at hs; linear_combination -hs
      have hsumm_tail : Summable (fun m : ℕ ↦ ‖(P (N + 1 + m)).eval z * (u⁻¹) ^ (N + 1 + m)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hterm_le (N + 1 + m))
          ((summable_geometric_of_lt_one hq0 hq1).mul_left (C₀ * q_ratio ^ (N + 1)) |>.congr
            fun m ↦ by rw [pow_add]; ring)
      have htail_bd : ‖H_z u⁻¹ - ∑ j ∈ Finset.range (N + 1), (P j).eval z * (u⁻¹) ^ j‖ ≤
          C₀ * q_ratio ^ (N + 1) / (1 - q_ratio) := by
        rw [htail_eq]
        calc ‖∑' m : ℕ, (P (N + 1 + m)).eval z * (u⁻¹) ^ (N + 1 + m)‖
            ≤ ∑' m : ℕ, ‖(P (N + 1 + m)).eval z * (u⁻¹) ^ (N + 1 + m)‖ :=
              norm_tsum_le_tsum_norm hsumm_tail
          _ ≤ ∑' m : ℕ, C₀ * q_ratio ^ (N + 1) * q_ratio ^ m := hsumm_tail.tsum_le_tsum
              (fun m ↦ by simpa [pow_add, mul_assoc] using hterm_le (N + 1 + m))
              ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
          _ = C₀ * q_ratio ^ (N + 1) / (1 - q_ratio) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
      rw [norm_mul, norm_mul, norm_inv, hu_norm]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hM_f u hu) (by positivity)) htail_bd
        (norm_nonneg _) (by positivity)
    rw [hsplit_sum]
    simpa [smul_eq_mul, show r₁ * (M_f * r₁⁻¹ * (C₀ * q_ratio ^ (N + 1) / (1 - q_ratio))) =
        M_f * C₀ * q_ratio ^ (N + 1) / (1 - q_ratio) by field_simp [hr₁_pos.ne'] ] using
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr₁_pos.le hrem_bd
  calc polyBestError (closure D) N f
      ≤ supNormOn (closure D) (fun z ↦ f z - (faberPartialSum P (faberCoeff f ψ r₁) N).eval z) :=
        polyBestError_le_of_poly _ (natDegree_faberPartialSum_le hPdeg _ N)
    _ ≤ M_f * C₀ * q_ratio ^ (N + 1) / (1 - q_ratio) := supNormOn_le hpoly_err (by positivity)
    _ ≤ M_tot * s ^ (-(N : ℤ)) := by
        have hq_le_s : q_ratio ≤ s⁻¹ := by
          dsimp only [q_ratio]; rw [div_le_iff₀ hr₁_pos, inv_mul_eq_div, le_div_iff₀ hs_pos]
          linarith [hsr₀]
        have hpow_le : q_ratio ^ (N + 1) ≤ s ^ (-(N : ℤ)) := by
          have h1 : q_ratio ^ (N + 1) ≤ q_ratio ^ N := by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 N) hq1.le
          simpa [zpow_neg, zpow_natCast, inv_pow] using h1.trans (pow_le_pow_left₀ hq0 hq_le_s N)
        calc M_f * C₀ * q_ratio ^ (N + 1) / (1 - q_ratio)
            = (M_f * C₀ / (1 - q_ratio)) * q_ratio ^ (N + 1) := by ring
          _ ≤ M_tot * s ^ (-(N : ℤ)) := by
            have := sub_pos.mpr hq1; exact mul_le_mul (le_max_right _ _) hpow_le
              (by positivity) (by positivity)

end FaberGeometricConvergence

/-! ### 3. Exact Meromorphic Conformal Rate -/

section MeromorphicConformalRate

private lemma exists_jordanLevelDomain_subset_of_isCompact_closure {D U : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) (hU : IsOpen U) (hDU : closure D ⊆ U) :
    ∃ r₁ : ℝ, 1 < r₁ ∧ jordanLevelDomain D r₁ ⊆ U := by
  let ψ := exteriorConformalInv D; let φ := exteriorConformalMap D
  let A : Set ℂ := closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1
  have hA_cpct : IsCompact A := (isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball
  have hψ_cont : ContinuousOn ψ A := (exteriorConformalInv_continuousOn hD).mono fun _ hw ↦ hw.2
  let K : Set ℂ := A ∩ (ψ ⁻¹' Uᶜ)
  have hK_cpct : IsCompact K := hA_cpct.of_isClosed_subset
    (hψ_cont.preimage_isClosed_of_isClosed hA_cpct.isClosed hU.isClosed_compl) inter_subset_left
  have hmem_U_of_le : ∀ r₀ : ℝ, (∀ w ∈ K, r₀ ≤ ‖w‖) → r₀ ≤ 2 → jordanLevelDomain D r₀ ⊆ U := by
    intro r₀ hr₀ hr₀2 z hz
    rcases hz with hzD | ⟨hzDc, hzφ⟩
    · exact hDU (subset_closure hzD)
    · have hφ_A : φ z ∈ A := ⟨mem_closedBall_zero_iff.mpr (hzφ.le.trans hr₀2),
        by simpa [mem_compl_iff, mem_ball_zero_iff] using norm_exteriorConformalMap_ge_one hD hzDc⟩
      by_contra hzU
      have hφ_K : φ z ∈ K := ⟨hφ_A, by
        change exteriorConformalInv D (exteriorConformalMap D z) ∈ Uᶜ
        rwa [exteriorConformalInv_leftInvOn hD hzDc]⟩
      linarith [hr₀ (φ z) hφ_K]
  by_cases hKne : K.Nonempty
  · obtain ⟨w₀, hw₀, hw₀_min⟩ := hK_cpct.exists_isMinOn hKne continuous_norm.continuousOn
    have hw₀_ge1 : 1 ≤ ‖w₀‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hw₀.1.2
    have hw₀_ne1 : ‖w₀‖ ≠ 1 := fun h1 ↦ hw₀.2 (hDU (frontier_subset_closure
      ((exteriorConformalInv_bijOn_sphere hD).mapsTo (mem_sphere_zero_iff_norm.mpr h1))))
    exact ⟨‖w₀‖, lt_of_le_of_ne hw₀_ge1 (Ne.symm hw₀_ne1), hmem_U_of_le ‖w₀‖
      (fun _ hw ↦ hw₀_min hw) (mem_closedBall_zero_iff.mp hw₀.1.1)⟩
  · rw [not_nonempty_iff_eq_empty] at hKne
    exact ⟨2, one_lt_two, hmem_U_of_le 2 (fun w hw ↦ absurd (hKne ▸ hw) (notMem_empty w)) le_rfl⟩

/-- **Exact meromorphic conformal polynomial convergence rate**: for a function `f` holomorphic on
an open neighborhood `U` of `closure D` and meromorphic on `(closure D)ᶜ` with at least one pole
in `(closure D)ᶜ`, the best polynomial approximation error `polyBestError (closure D) n f` decays
at the exact exponential rate `ρ = inf { ‖exteriorConformalMap D p‖ | ord_p(f) < 0 } > 1`. -/
theorem polyBestError_conformal_rate_of_meromorphicOn {D U : Set ℂ} {f : ℂ → ℂ}
    (hD : TauCeti.IsJordanDomain D) (hU : IsOpen U) (hDU : closure D ⊆ U)
    (hfU : AnalyticOnNhd ℂ f U) (hf_mero : MeromorphicOn f (closure D)ᶜ)
    (hpole : ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0) :
    let ρ := sInf { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
      t = ‖exteriorConformalMap D p‖ }
    1 < ρ ∧
    (∀ r, 1 < r → r < ρ → ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closure D) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, ρ < R → ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ))) := by
  classical
  let S : Set ℝ := { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
    t = ‖exteriorConformalMap D p‖ }
  let ρ : ℝ := sInf S
  have hS_ne : S.Nonempty :=
    let ⟨p, hp, hord⟩ := hpole; ⟨‖exteriorConformalMap D p‖, p, hp, hord, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, ht⟩ ↦ ht ▸ norm_nonneg _⟩
  obtain ⟨r₁, hr₁_gt, hr₁_sub⟩ := exists_jordanLevelDomain_subset_of_isCompact_closure hD hU hDU
  have hρ_ge : r₁ ≤ ρ := le_csInf hS_ne fun t ⟨p, hp, hord, ht⟩ ↦ by
    have hpU : p ∉ U := fun hpU ↦ not_le_of_gt hord (hfU p hpU).meromorphicOrderAt_nonneg
    by_contra hlt; push Not at hlt
    exact hpU (hr₁_sub (Or.inr ⟨compl_subset_compl.mpr subset_closure hp, ht ▸ hlt⟩))
  have h1ρ : 1 < ρ := hr₁_gt.trans_le hρ_ge
  refine ⟨h1ρ, ?_, ?_⟩
  · intro r hr1 hrr
    let r' : ℝ := (r + ρ) / 2; have hrr' : r < r' := by dsimp [r']; linarith
    have hr'ρ : r' < ρ := by dsimp [r']; linarith
    let g : ℂ → ℂ := toMeromorphicNFOn f (closure D)ᶜ
    have hg_U : EqOn f g U := fun z hz ↦ by
      by_cases hz_ext : z ∈ (closure D)ᶜ
      · dsimp only [g]; rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf_mero hz_ext,
          toMeromorphicNFAt_eq_self.mpr (hfU z hz).meromorphicNFAt]
      · exact (toMeromorphicNFOn_eq_self_on_compl hf_mero hz_ext).symm
    have hg_an : AnalyticOnNhd ℂ g (jordanLevelDomain D r') := fun z hz ↦ by
      by_cases hz_cl : z ∈ closure D
      · exact (hfU z (hDU hz_cl)).congr (eventuallyEq_of_mem (hU.mem_nhds (hDU hz_cl)) hg_U)
      · have hz_ext : z ∈ (closure D)ᶜ := hz_cl
        have hnorm_lt : ‖exteriorConformalMap D z‖ < r' :=
          hz.elim (fun hzD ↦ absurd (subset_closure hzD) hz_cl) And.right
        have hord_nn : 0 ≤ meromorphicOrderAt f z := by
          by_contra hlt; push Not at hlt; linarith [csInf_le hS_bdd ⟨z, hz_ext, hlt, rfl⟩]
        exact (meromorphicNFOn_toMeromorphicNFOn f (closure D)ᶜ
          hz_ext).meromorphicOrderAt_nonneg_iff_analyticAt.mp
          (by rwa [meromorphicOrderAt_toMeromorphicNFOn hf_mero hz_ext])
    obtain ⟨M, hM, hdec⟩ :=
      polyBestError_le_geometric_of_jordanLevel hD (hr1.trans hrr') hg_an r hr1 hrr'
    exact ⟨M, hM, fun n ↦ (polyBestError_congr (fun z hz ↦ hg_U (hDU hz))) ▸ hdec n⟩
  · intro R hρR ⟨M, hM, hdec⟩
    obtain ⟨t, htS, htR⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hρR
    rcases htS with ⟨p, hp, hord, rfl⟩
    have hp1 : 1 < ‖exteriorConformalMap D p‖ := one_lt_norm_exteriorConformalMap hD hp
    let R₁ : ℝ := (‖exteriorConformalMap D p‖ + R) / 2
    obtain ⟨G, hG_an, hG_eq⟩ := exists_analyticOnNhd_jordanLevelDomain_of_polyBestError_le_geometric
      hD (hfU.continuousOn.mono hDU) (h1ρ.trans hρR) hM hdec (R₁ := R₁)
      (by dsimp [R₁]; linarith) (by dsimp [R₁]; linarith)
    let Ω : Set ℂ := jordanLevelDomain D R₁
    have hΩ_open : IsOpen Ω := isOpen_jordanLevelDomain hD R₁
    have hf_mero_Ω : MeromorphicOn f Ω := fun z _ ↦
      if hz_cl : z ∈ closure D then (hfU z (hDU hz_cl)).meromorphicAt else hf_mero z hz_cl
    let V₁ : Set ℂ := Ω ∩ {z | G =ᶠ[𝓝[≠] z] f}; let V₂ : Set ℂ := Ω ∩ {z | ¬ (G =ᶠ[𝓝[≠] z] f)}
    have hV₂_open : IsOpen V₂ := by
      rw [Metric.isOpen_iff]; intro z ⟨hzΩ, hz_ne⟩
      have hfreq_not : ∀ᶠ w in 𝓝[≠] z, G w ≠ f w := by
        simpa [not_frequently] using (MeromorphicAt.frequently_eq_iff_eventuallyEq
          (hG_an z hzΩ).meromorphicAt (hf_mero_Ω z hzΩ)).not.mpr hz_ne
      rw [eventually_nhdsWithin_iff] at hfreq_not
      obtain ⟨ε, hε, hball⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ_open.mem_nhds hzΩ) hfreq_not)
      refine ⟨ε, hε, fun w hw ↦ ⟨(hball hw).1, fun hev ↦ ?_⟩⟩
      rcases eq_or_ne w z with rfl | hwz
      · exact hz_ne hev
      · obtain ⟨u, hu1, hu2⟩ := (hev.and (by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_ball.inter isOpen_ne).mem_nhds ⟨hw, hwz⟩)]
            with u hu; exact (hball hu.1).2 hu.2)).exists
        exact hu2 hu1
    obtain ⟨z₀, hz₀⟩ := hD.nonempty
    have hΩ_V₁ := (isConnected_jordanLevelDomain hD R₁).isPreconnected.subset_left_of_subset_union
      (hΩ_open.inter (isOpen_setOfPred_eventually_nhdsWithin (p := fun w ↦ G w = f w)))
      hV₂_open (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (fun z hz ↦ by by_cases h : G =ᶠ[𝓝[≠] z] f <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩])
      ⟨z₀, Or.inl hz₀, Or.inl hz₀, Filter.eventually_of_mem
        (nhdsWithin_le_nhds (hD.isOpen.mem_nhds hz₀)) fun w hw ↦ hG_eq (subset_closure hw)⟩
    have hp_Ω : p ∈ Ω := Or.inr ⟨compl_subset_compl.mpr subset_closure hp, by dsimp [R₁]; linarith⟩
    exact not_le_of_gt hord ((meromorphicOrderAt_congr (hΩ_V₁ hp_Ω).2).symm ▸
      (hG_an p hp_Ω).meromorphicOrderAt_nonneg)

end MeromorphicConformalRate

/-! ### 4. Exterior Conformal Growth Bound & Inlet Bottleneck -/

section GrowthAndInlet

/-- **Exterior conformal linear growth bound**: if `D` is a Jordan domain satisfying
`ball c_D r_D ⊆ D ⊆ closedBall c_D R_D` (`0 < r_D`), then for all `z ∈ Dᶜ`,
`‖exteriorConformalMap D z‖ ≤ ‖z - c_D‖ / r_D + R_D / r_D + 1`. -/
theorem exteriorConformalMap_norm_le_of_ball {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {c_D : ℂ} {r_D R_D : ℝ} (hr_D : 0 < r_D) (hsub : ball c_D r_D ⊆ D)
    (hsup : D ⊆ closedBall c_D R_D) :
    ∀ z ∈ Dᶜ, ‖exteriorConformalMap D z‖ ≤ ‖z - c_D‖ / r_D + R_D / r_D + 1 := by
  let φ := exteriorConformalMap D; let ψ := exteriorConformalInv D
  obtain ⟨c, hc, hφ_lim⟩ := exteriorConformalMap_tendsto_div_id hD
  obtain ⟨a, ha, hψ_lim⟩ := exteriorConformalInv_tendsto_div_id hD
  have hac : a * c = 1 := by
    have hcomp := (continuousAt_inv₀ (ofReal_ne_zero.mpr ha.ne')).tendsto.comp hψ_lim
    have hev_eq : (fun w ↦ (ψ w / w)⁻¹) =ᶠ[cobounded ℂ] fun w ↦ φ (ψ w) / ψ w := by
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 1] with w hw
      have hφψ : φ (ψ w) = w := exteriorConformalInv_rightInvOn hD
        (by simpa [mem_compl_iff, mem_ball_zero_iff] using hw.le)
      dsimp only [φ, ψ] at hφψ ⊢; rw [hφψ, inv_div]
    have hca : c = a⁻¹ := by simpa using congrArg Complex.re (tendsto_nhds_unique
      ((hφ_lim.comp (tendsto_cobounded_exteriorConformalInv hD)).congr' hev_eq.symm) hcomp)
    rw [hca, mul_inv_cancel₀ ha.ne']
  let h : ℂ → ℂ := fun ζ ↦ if ζ = 0 then 0 else (r_D : ℂ) / (ψ ζ⁻¹ - c_D)
  have hψ_dist : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, r_D ≤ ‖ψ ζ⁻¹ - c_D‖ := fun ζ ⟨hζb, hζ0⟩ ↦ by
    have hζ_ext : ζ⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_inv] using
        (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr (by simpa [mem_ball_zero_iff] using hζb)
    by_contra hlt; push Not at hlt
    exact compl_subset_compl.mpr subset_closure
      ((exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo hζ_ext)
      (hsub (by simpa [mem_ball, dist_eq_norm] using hlt))
  have hh_punct : DifferentiableOn ℂ h (ball (0 : ℂ) 1 \ {0}) := by
    have hmaps : MapsTo (fun ζ : ℂ ↦ ζ⁻¹) (ball (0 : ℂ) 1 \ {0}) (closedBall (0 : ℂ) 1)ᶜ :=
      fun ζ ⟨hζb, hζ0⟩ ↦ by
        simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_inv] using
          (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr (by simpa [mem_ball_zero_iff] using hζb)
    exact ((differentiableOn_const (r_D : ℂ)).div (((exteriorConformalInv_differentiableOn hD).comp
      (differentiableOn_inv.mono fun ζ (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0}) ↦ hζ.2) hmaps).sub
      (differentiableOn_const c_D)) fun ζ hζ h0 ↦ by
        have := hψ_dist ζ hζ; change ψ ζ⁻¹ - c_D = 0 at h0
        rw [h0, norm_zero] at this; linarith).congr
      fun ζ hζ ↦ by dsimp [h]; rw [ite_eq_right (fun h0 : ζ = 0 ↦ hζ.2 h0)]
  have hh_slope : Tendsto (fun ζ : ℂ ↦ h ζ / ζ) (𝓝[≠] 0) (nhds ((r_D * c : ℝ) : ℂ)) := by
    have hden_lim : Tendsto (fun ζ : ℂ ↦ ψ ζ⁻¹ / ζ⁻¹ - c_D * ζ) (𝓝[≠] 0) (nhds (a : ℂ)) := by
      simpa using (hψ_lim.comp tendsto_inv₀_nhdsNE_zero).sub
        ((continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto)
    have hq_lim := (tendsto_const_nhds (x := (r_D : ℂ))).div hden_lim (ofReal_ne_zero.mpr ha.ne')
    have hac_inv : a⁻¹ = c := calc a⁻¹ = a⁻¹ * (a * c) := by rw [hac, mul_one]
      _ = c := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have heq_rc : (r_D : ℂ) / (a : ℂ) = ((r_D * c : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, hac_inv, Complex.ofReal_mul]
    rw [heq_rc] at hq_lim
    refine hq_lim.congr' (eventually_nhdsWithin_of_forall fun ζ (hζ : ζ ≠ 0) ↦ ?_)
    dsimp only [h]; rw [ite_eq_right hζ]; simp only [Pi.div_apply]; field_simp [hζ]
  have hh_cont0 : ContinuousAt h 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    simpa [h] using (hh_slope.mul continuousWithinAt_id.tendsto).congr'
      (eventually_nhdsWithin_of_forall fun ζ (hζ : ζ ≠ 0) ↦ div_mul_cancel₀ _ hζ)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mp ⟨hh_punct, hh_cont0⟩
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) 1) := fun ζ hζ ↦ by
    simp only [h, ↓reduceIte, mem_closedBall_zero_iff]
    by_cases hζ0 : ζ = 0
    · simp [hζ0]
    · simp only [hζ0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_D.le]
      exact (div_le_one (hr_D.trans_le (hψ_dist ζ ⟨hζ, hζ0⟩))).mpr (hψ_dist ζ ⟨hζ, hζ0⟩)
  have hderiv_h0 : HasDerivAt h ((r_D * c : ℝ) : ℂ) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact hh_slope.congr' (eventually_nhdsWithin_of_forall fun ζ _ ↦ by simp [slope_def_field, h])
  have hc_le : c ≤ 1 / r_D := by
    have hsch := Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hh_maps one_pos
    rw [hderiv_h0.deriv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hr_D hc).le,
      ← le_div_iff₀' hr_D] at hsch
    simpa [one_div] using hsch
  have hk_ψ_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ if ζ = 0 then (a : ℂ) else ζ * ψ ζ⁻¹)
      (ball 0 1) := by
    simpa [inv_one] using (analyticOnNhd_inv_mul_of_tendsto one_pos
      (exteriorConformalInv_differentiableOn hD) hψ_lim).differentiableOn
  let k_ψ : ℂ → ℂ := fun ζ ↦ if ζ = 0 then (a : ℂ) else ζ * ψ ζ⁻¹
  let K : ℂ → ℂ := fun ζ ↦
    if ‖ζ‖ < 1 then (c : ℂ) * dslope k_ψ 0 ζ - (c : ℂ) * c_D else (c : ℂ) * (ψ ζ⁻¹ - c_D) - ζ⁻¹
  have hK_eq_out : ∀ ζ ∈ closedBall (0 : ℂ) 1 \ {0}, K ζ = (c : ℂ) * (ψ ζ⁻¹ - c_D) - ζ⁻¹ := by
    intro ζ ⟨_, hζ0⟩; have hζ_ne : ζ ≠ 0 := hζ0
    by_cases hlt : ‖ζ‖ < 1
    · dsimp only [K]; rw [ite_eq_left hlt, dslope_of_ne _ hζ_ne, slope_def_field]
      dsimp only [k_ψ]; rw [ite_eq_right hζ_ne, ite_eq_left rfl, sub_zero]
      have hca_eq : (c : ℂ) * (a : ℂ) = 1 := by exact_mod_cast (mul_comm c a ▸ hac)
      calc (c : ℂ) * ((ζ * ψ ζ⁻¹ - (a : ℂ)) / ζ) - (c : ℂ) * c_D
          = (c : ℂ) * (ψ ζ⁻¹ - c_D) - ((c : ℂ) * (a : ℂ)) * ζ⁻¹ := by field_simp [hζ_ne]; ring
        _ = (c : ℂ) * (ψ ζ⁻¹ - c_D) - ζ⁻¹ := by rw [hca_eq, one_mul]
    · exact ite_eq_right hlt
  have hK_diff : DifferentiableOn ℂ K (ball (0 : ℂ) 1) :=
    (((differentiableOn_const (c : ℂ)).mul
      ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hk_ψ_diff)).sub
      (differentiableOn_const _)).congr
      fun ζ hζ ↦ by dsimp [K]; rw [ite_eq_left (mem_ball_zero_iff.mp hζ)]
  have hK_cont : ContinuousOn K (closedBall (0 : ℂ) 1) := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · exact (hK_diff.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_self one_pos))).continuousAt.continuousWithinAt
    · have hinv : ContinuousOn (fun u : ℂ ↦ u⁻¹) (closedBall (0 : ℂ) 1 \ {0}) :=
        continuousOn_inv₀.mono fun _ hu ↦ hu.2
      have hmaps : MapsTo (fun u : ℂ ↦ u⁻¹) (closedBall (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1)ᶜ :=
        fun u ⟨hucb, hu0⟩ ↦ by
          simpa [mem_compl_iff, mem_ball_zero_iff, norm_inv] using
            (one_le_inv₀ (norm_pos_iff.mpr hu0)).mpr (mem_closedBall_zero_iff.mp hucb)
      have hcont_out : ContinuousOn (fun u ↦ (c : ℂ) * (ψ u⁻¹ - c_D) - u⁻¹)
          (closedBall (0 : ℂ) 1 \ {0}) :=
        (continuousOn_const.mul (((exteriorConformalInv_continuousOn hD).comp hinv
          hmaps).sub continuousOn_const)).sub hinv
      have hcwa := (hcont_out ζ ⟨hζ, hζ0⟩).congr (fun u hu ↦ hK_eq_out u hu)
        (hK_eq_out ζ ⟨hζ, hζ0⟩)
      rwa [ContinuousWithinAt, hζ0.nhdsWithin_sdiff_singleton] at hcwa
  have hK_front : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖K ζ‖ ≤ R_D / r_D + 1 := fun ζ hζ ↦ by
    rw [frontier_ball 0 one_ne_zero] at hζ
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    rw [hK_eq_out ζ ⟨sphere_subset_closedBall hζ, norm_pos_iff.mp (by rw [hζ_norm]; exact one_pos)⟩]
    have hψ_bd : ‖ψ ζ⁻¹ - c_D‖ ≤ R_D := by
      simpa [mem_closedBall, dist_eq_norm] using (closure_minimal hsup isClosed_closedBall)
        (frontier_subset_closure ((exteriorConformalInv_bijOn_sphere hD).mapsTo
          (by simp [norm_inv, hζ_norm])))
    calc ‖(c : ℂ) * (ψ ζ⁻¹ - c_D) - ζ⁻¹‖ ≤ ‖(c : ℂ) * (ψ ζ⁻¹ - c_D)‖ + ‖ζ⁻¹‖ := norm_sub_le _ _
      _ = c * ‖ψ ζ⁻¹ - c_D‖ + 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_inv, hζ_norm, inv_one]
      _ ≤ (1 / r_D) * R_D + 1 := by gcongr
      _ = R_D / r_D + 1 := by ring
  intro z hz
  have hζ_mem : (φ z)⁻¹ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ (norm_exteriorConformalMap_ge_one hD hz)
  have hbound : ‖K (φ z)⁻¹‖ ≤ R_D / r_D + 1 := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball ⟨hK_diff, by rwa [closure_ball 0 one_ne_zero]⟩ hK_front
    (by rwa [closure_ball 0 one_ne_zero])
  rw [hK_eq_out (φ z)⁻¹ ⟨hζ_mem, inv_ne_zero (exteriorConformalMap_ne_zero hD hz)⟩,
    inv_inv] at hbound
  dsimp only [φ, ψ] at hbound ⊢; rw [exteriorConformalInv_leftInvOn hD hz] at hbound
  calc ‖φ z‖ = ‖(c : ℂ) * (z - c_D) - ((c : ℂ) * (z - c_D) - φ z)‖ := by ring_nf
    _ ≤ ‖(c : ℂ) * (z - c_D)‖ + ‖(c : ℂ) * (z - c_D) - φ z‖ := norm_sub_le _ _
    _ ≤ (1 / r_D) * ‖z - c_D‖ + (R_D / r_D + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      exact add_le_add (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)) hbound
    _ = ‖z - c_D‖ / r_D + R_D / r_D + 1 := by ring

private lemma re_cosh_mul (κ : ℝ) (z : ℂ) :
    (Complex.cosh ((κ : ℂ) * z)).re = Real.cosh (κ * z.re) * Real.cos (κ * z.im) := by
  let ξ := κ * z.re; let η := κ * z.im
  rw [show (κ : ℂ) * z = (ξ : ℂ) + (η : ℂ) * I by apply Complex.ext <;> simp [ξ, η],
    Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.add_re, Complex.mul_re,
    Complex.mul_re, show (Complex.cosh (ξ : ℂ)).re = Real.cosh ξ by
      rw [← Complex.ofReal_cosh, Complex.ofReal_re],
    show (Complex.cosh (ξ : ℂ)).im = 0 by rw [← Complex.ofReal_cosh, Complex.ofReal_im],
    show (Complex.cos (η : ℂ)).re = Real.cos η by rw [← Complex.ofReal_cos, Complex.ofReal_re],
    show (Complex.sinh (ξ : ℂ)).im = 0 by rw [← Complex.ofReal_sinh, Complex.ofReal_im],
    show (Complex.sin (η : ℂ) * I).re = 0 by
      rw [Complex.mul_I_re, ← Complex.ofReal_sin, Complex.ofReal_im, neg_zero],
    mul_zero, zero_mul, sub_zero]; ring

/-- **Rectangular inlet bottleneck**: if `(0, L) × (-w, w) ⊆ (closure D)ᶜ` and its three interior
walls (`re = 0` and `im = ±w`) lie in `frontier D`, then inside `(0, L) × (-w, w)`,
`‖exteriorConformalMap D z₀‖` is bounded by
`exp (√2 * M_L * cosh(π z₀.re/(4w)) * cos(π z₀.im/(4w)) / cosh(π L/(4w)))`. -/
theorem norm_exteriorConformalMap_inlet_le {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {L w : ℝ} (hL : 0 < L) (hw : 0 < w)
    (hR_sub : { z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w } ⊆ (closure D)ᶜ)
    (hwall_left : { z : ℂ | z.re = 0 ∧ z.im ∈ Icc (-w) w } ⊆ frontier D)
    (hwall_horiz : { z : ℂ | z.re ∈ Icc 0 L ∧ (z.im = -w ∨ z.im = w) } ⊆ frontier D) :
    let M_L := max 0 (Real.log (supNormOn { z : ℂ | z.re = L ∧ z.im ∈ Icc (-w) w }
      (exteriorConformalMap D)))
    ∀ z₀ ∈ { z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w },
      ‖exteriorConformalMap D z₀‖ ≤
        Real.exp (Real.sqrt 2 * M_L *
          (Real.cosh (Real.pi * z₀.re / (4 * w)) * Real.cos (Real.pi * z₀.im / (4 * w))) /
          Real.cosh (Real.pi * L / (4 * w))) := by
  let R_open : Set ℂ := { z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w }
  let R_cl : Set ℂ := { z : ℂ | z.re ∈ Icc 0 L ∧ z.im ∈ Icc (-w) w }
  let S_L : Set ℂ := { z : ℂ | z.re = L ∧ z.im ∈ Icc (-w) w }
  let φ := exteriorConformalMap D; let M_L : ℝ := max 0 (Real.log (supNormOn S_L φ))
  have hR_open : IsOpen R_open :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hR_cl_eq : closure R_open = R_cl := by
    change closure (e ⁻¹' (Ioo 0 L ×ˢ Ioo (-w) w)) = e ⁻¹' (Icc 0 L ×ˢ Icc (-w) w)
    rw [← e.preimage_closure, closure_prod_eq, closure_Ioo hL.ne,
      closure_Ioo (by linarith : -w ≠ w)]
  have hR_bdd : IsBounded R_open := isBounded_iff_forall_norm_le.mpr ⟨L + w, fun z hz ↦
    (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
      (abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2.le⟩) (abs_le.mpr ⟨hz.2.1.le, hz.2.2.le⟩))⟩
  have hR_cl_Dc : R_cl ⊆ Dᶜ := hR_cl_eq ▸ closure_minimal
    (hR_sub.trans (compl_subset_compl.mpr subset_closure)) hD.isOpen.isClosed_compl
  have hS_L_sub : S_L ⊆ Dᶜ := fun z hz ↦ hR_cl_Dc ⟨⟨hz.1 ▸ hL.le, hz.1.le⟩, hz.2⟩
  have hS_L_cpct : IsCompact S_L :=
    e.isCompact_preimage.mpr (isCompact_singleton.prod isCompact_Icc)
  let κ : ℝ := Real.pi / (4 * w); let A : ℝ := Real.sqrt 2 * M_L / Real.cosh (κ * L)
  let g : ℂ → ℂ := fun z ↦ φ z * Complex.exp (-(A : ℂ) * Complex.cosh ((κ : ℂ) * z))
  have hg_diff : DifferentiableOn ℂ g R_open := ((exteriorConformalMap_differentiableOn hD).mono
    hR_sub).mul (((differentiable_const _).mul
      ((differentiable_const _).mul differentiable_id).ccosh).cexp.differentiableOn)
  have hg_cont : ContinuousOn g (closure R_open) :=
    ((exteriorConformalMap_continuousOn hD).mono (hR_cl_eq ▸ hR_cl_Dc)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_cosh.comp (continuous_const.mul continuous_id)))).continuousOn
  have hcos_lb : ∀ y ∈ Icc (-w) w, Real.sqrt 2 / 2 ≤ Real.cos (κ * y) := fun y hy ↦ by
    have hκ_pos : 0 < κ := by dsimp [κ]; positivity
    have h_abs : |κ * y| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_of_pos hκ_pos]
      calc κ * |y| ≤ κ * w := mul_le_mul_of_nonneg_left (abs_le.mpr hy) hκ_pos.le
        _ = Real.pi / 4 := by dsimp [κ]; field_simp [hw.ne']
    rw [← Real.cos_abs (κ * y), ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h_abs
  have hg_front : ∀ z ∈ frontier R_open, ‖g z‖ ≤ 1 := fun z hz ↦ by
    rw [frontier, hR_open.interior_eq, hR_cl_eq] at hz; rcases hz with ⟨⟨hzre, hzim⟩, hnot⟩
    have hcos_pos : 0 ≤ Real.cos (κ * z.im) := le_trans (by positivity) (hcos_lb z.im hzim)
    have hnorm_exp : ‖Complex.exp (-(A : ℂ) * Complex.cosh ((κ : ℂ) * z))‖ =
        Real.exp (-A * (Real.cosh (κ * z.re) * Real.cos (κ * z.im))) := by
      rw [Complex.norm_exp]; simp [re_cosh_mul]
    have hA_nn : 0 ≤ A :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (le_max_left _ _)) (Real.cosh_pos _).le
    by_cases hzL : z.re = L
    · have hφ_le : ‖φ z‖ ≤ Real.exp M_L := by
        have hsup_pos : 0 < supNormOn S_L φ := by
          have hzL_mem : (L : ℂ) ∈ S_L := ⟨Complex.ofReal_re L, by simp [Complex.ofReal_im, hw.le]⟩
          exact lt_of_lt_of_le zero_lt_one ((norm_exteriorConformalMap_ge_one hD
            (hS_L_sub hzL_mem)).trans (norm_le_supNormOn hS_L_cpct
              ((exteriorConformalMap_continuousOn hD).mono hS_L_sub) hzL_mem))
        calc ‖φ z‖ ≤ supNormOn S_L φ := norm_le_supNormOn hS_L_cpct
              ((exteriorConformalMap_continuousOn hD).mono hS_L_sub) ⟨hzL, hzim⟩
          _ = Real.exp (Real.log (supNormOn S_L φ)) := (Real.exp_log hsup_pos).symm
          _ ≤ Real.exp M_L := Real.exp_le_exp.mpr (le_max_right _ _)
      have hsqrt_cos : 1 ≤ Real.sqrt 2 * Real.cos (κ * z.im) := by
        have := mul_le_mul_of_nonneg_left (hcos_lb z.im hzim) (Real.sqrt_nonneg 2)
        have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
          rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
        linarith
      have hexp_le : -A * (Real.cosh (κ * z.re) * Real.cos (κ * z.im)) ≤ -M_L := by
        rw [hzL, show -A * (Real.cosh (κ * L) * Real.cos (κ * z.im)) =
            -(Real.sqrt 2 * Real.cos (κ * z.im)) * M_L by
          dsimp only [A]; field_simp [(Real.cosh_pos (κ * L)).ne'] ]
        linarith [mul_le_mul_of_nonneg_right hsqrt_cos (show 0 ≤ M_L from le_max_left _ _)]
      rw [norm_mul, hnorm_exp]
      calc ‖φ z‖ * Real.exp (-A * (Real.cosh (κ * z.re) * Real.cos (κ * z.im)))
          ≤ Real.exp M_L * Real.exp (-M_L) :=
            mul_le_mul hφ_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · have hz_front : z ∈ frontier D := by
        rcases eq_or_lt_of_le hzre.1 with h0 | h0
        · exact hwall_left ⟨h0.symm, hzim⟩
        · have hz_im_wall : z.im = -w ∨ z.im = w := by
            rcases eq_or_lt_of_le hzim.1 with hbot | hbot
            · exact Or.inl hbot.symm
            · rcases eq_or_lt_of_le hzim.2 with htop | htop
              · exact Or.inr htop
              · exact absurd ⟨⟨h0, lt_of_le_of_ne hzre.2 hzL⟩, ⟨hbot, htop⟩⟩ hnot
          exact hwall_horiz ⟨hzre, hz_im_wall⟩
      have hφ1 : ‖φ z‖ = 1 :=
        mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hz_front)
      rw [norm_mul, hnorm_exp, hφ1, one_mul, Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hA_nn (mul_nonneg (Real.cosh_pos _).le hcos_pos))
  dsimp only; intro z₀ hz₀
  have hbound : ‖g z₀‖ ≤ 1 := Complex.norm_le_of_forall_mem_frontier_norm_le hR_bdd
    ⟨hg_diff, hg_cont⟩ hg_front (subset_closure hz₀)
  have hnorm_exp : ‖Complex.exp (-(A : ℂ) * Complex.cosh ((κ : ℂ) * z₀))‖ =
      Real.exp (-A * (Real.cosh (κ * z₀.re) * Real.cos (κ * z₀.im))) := by
    rw [Complex.norm_exp]; simp [re_cosh_mul]
  rw [norm_mul, hnorm_exp] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound
    (Real.exp_pos (A * (Real.cosh (κ * z₀.re) * Real.cos (κ * z₀.im)))).le
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  dsimp only [A, κ, M_L, S_L, φ] at hmul
  rw [show Real.pi / (4 * w) * L = Real.pi * L / (4 * w) by ring,
    show Real.pi / (4 * w) * z₀.re = Real.pi * z₀.re / (4 * w) by ring,
    show Real.pi / (4 * w) * z₀.im = Real.pi * z₀.im / (4 * w) by ring] at hmul
  exact hmul.trans_eq (congrArg Real.exp (by ring))

/-- **Singularity obstruction to super-conformal polynomial convergence**: if `f` is continuous
on `closure D` and cannot extend holomorphically to any connected open neighborhood `Ω ⊇ D ∪ {z₀}`
for some `z₀ ∈ (closure D)ᶜ`, then `polyBestError (closure D) n f` cannot decay as `O(R^(-n))`
for any `R > ‖exteriorConformalMap D z₀‖`. -/
theorem not_polyBestError_decay_faster_than_pole {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (closure D)ᶜ) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closure D))
    (hno : ∀ (Ω : Set ℂ), IsOpen Ω → IsConnected Ω → D ⊆ Ω → z₀ ∈ Ω →
      ¬ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Ω ∧ EqOn g f D) :
    ∀ R : ℝ, ‖exteriorConformalMap D z₀‖ < R →
      ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ)) := by
  intro R hR ⟨M, hM, hdec⟩; let R₁ : ℝ := (‖exteriorConformalMap D z₀‖ + R) / 2
  obtain ⟨G, hG_an, hG_eq⟩ := exists_analyticOnNhd_jordanLevelDomain_of_polyBestError_le_geometric
    hD hf_cont ((one_lt_norm_exteriorConformalMap hD hz₀).trans hR) hM hdec (R₁ := R₁)
    (by dsimp [R₁]; linarith [one_lt_norm_exteriorConformalMap hD hz₀]) (by dsimp [R₁]; linarith)
  exact hno (jordanLevelDomain D R₁) (isOpen_jordanLevelDomain hD R₁)
    (isConnected_jordanLevelDomain hD R₁) (fun _ hz ↦ Or.inl hz)
    (Or.inr ⟨compl_subset_compl.mpr subset_closure hz₀, by dsimp [R₁]; linarith⟩)
    ⟨G, hG_an, hG_eq.mono subset_closure⟩

/-- **Branch-point bottleneck corollary**: if `f` is continuous on `closure D` and satisfies
`(f z) ^ 2 = -(z - z₀)` on `D` for a branch point `z₀ ∈ (closure D)ᶜ`, then
`polyBestError (closure D) n f` cannot decay faster than `‖exteriorConformalMap D z₀‖ ^ (-n)`. -/
theorem not_polyBestError_decay_faster_than_sqrt_branch {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (closure D)ᶜ) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closure D))
    (hsq : ∀ z ∈ D, (f z) ^ 2 = -(z - z₀)) :
    ∀ R : ℝ, ‖exteriorConformalMap D z₀‖ < R →
      ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ)) := by
  refine not_polyBestError_decay_faster_than_pole hD hz₀ hf_cont ?_
  rintro Ω hΩo hΩc hDΩ hz₀Ω ⟨g, hg_an, hg_eq⟩; obtain ⟨p, hp⟩ := hD.nonempty
  have hsq_g : EqOn (fun z ↦ g z ^ 2) (fun z ↦ -(z - z₀)) Ω :=
    (hg_an.fun_pow 2).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_id.sub analyticOnNhd_const).neg hΩc.isPreconnected (hDΩ hp)
      (Filter.eventually_of_mem (hD.isOpen.mem_nhds hp) fun w hw ↦ by
        dsimp; rw [hg_eq hw, hsq w hw])
  have hg0 : g z₀ = 0 := by
    have h0 := hsq_g hz₀Ω; simp only [sub_self, neg_zero, sq_eq_zero_iff] at h0; exact h0
  have hd_lhs : HasDerivAt (fun z ↦ g z ^ 2) (2 * g z₀ * deriv g z₀) z₀ := by
    simpa [mul_comm] using ((hg_an z₀ hz₀Ω).differentiableAt.hasDerivAt.fun_pow 2)
  have hcontr := hd_lhs.unique ((by simpa using ((hasDerivAt_id z₀).sub_const z₀).fun_neg :
    HasDerivAt (fun z ↦ -(z - z₀)) (-1) z₀).congr_of_eventuallyEq
    (Filter.mem_of_superset (hΩo.mem_nhds hz₀Ω) hsq_g))
  rw [hg0, mul_zero, zero_mul] at hcontr; norm_num at hcontr

end GrowthAndInlet

/-! ### 5. Concrete Disk and Rational Conformal Rate Witnesses -/

section Witnesses

/-- On the exterior `(ball c r)ᶜ` of an open disk of radius `0 < r`, the canonical exterior
conformal map equals `z ↦ (z - c) / r`. -/
theorem exteriorConformalMap_ball {c : ℂ} {r : ℝ} (hr : 0 < r) :
    EqOn (exteriorConformalMap (ball c r)) (fun z ↦ (z - c) / r) (ball c r)ᶜ := by
  let φ : ℂ → ℂ := fun z ↦ (z - c) / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hnorm : IsNormalizedExteriorConformal (ball c r) φ := by
    refine ⟨((differentiableOn_id.sub (differentiableOn_const c)).div_const (r : ℂ)),
      ((continuousOn_id.sub continuousOn_const).div_const (r : ℂ)), ?_, ?_, r⁻¹, inv_pos.mpr hr, ?_⟩
    · rw [closure_ball c hr.ne']
      refine ⟨fun z hz ↦ ?_, fun _ _ _ _ heq ↦ ?_,
          fun w hw ↦ ⟨c + (r : ℂ) * w, ?_, by simp [φ, hrC]⟩⟩
      · simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
        simpa [mem_compl_iff, mem_closedBall_zero_iff, φ, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hr.le] using (one_lt_div hr).mpr hz
      · dsimp only [φ] at heq; field_simp [hrC] at heq; exact sub_left_injective heq
      · simp only [mem_closedBall_zero_iff, mem_compl_iff, not_le] at hw
        simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith
    · rw [frontier_ball c hr.ne']
      refine ⟨fun z hz ↦ ?_, fun _ _ _ _ heq ↦ ?_,
          fun w hw ↦ ⟨c + (r : ℂ) * w, ?_, by simp [φ, hrC]⟩⟩
      · simp only [mem_sphere, dist_eq_norm] at hz
        simp [φ, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
      · dsimp only [φ] at heq; field_simp [hrC] at heq; exact sub_left_injective heq
      · simp only [mem_sphere_zero_iff_norm] at hw
        simp [Complex.norm_real, Real.norm_of_nonneg hr.le, hw]
    · have hlim : Tendsto (fun z : ℂ ↦ ((r : ℂ)⁻¹ - (c / (r : ℂ)) * z⁻¹))
          (cobounded ℂ) (𝓝 ((r⁻¹ : ℝ) : ℂ)) := by
        simpa [Complex.ofReal_inv] using (tendsto_const_nhds (x := (r : ℂ)⁻¹)).sub
          (tendsto_inv₀_cobounded.const_mul (c / (r : ℂ)))
      refine hlim.congr' ?_
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hz; dsimp only [φ]; field_simp [hrC, hz0]
  exact fun z hz ↦ (eqOn_exteriorConformalMap (TauCeti.isJordanDomain_ball c hr) hnorm hz).symm

/-- For `0 < r` and `1 < s`, `Complex.jordanLevelDomain (ball c r) s = ball c (r * s)`. -/
theorem jordanLevelDomain_ball {c : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 1 < s) :
    jordanLevelDomain (ball c r) s = ball c (r * s) := by
  ext z; rw [mem_jordanLevelDomain_iff]
  by_cases hz : z ∈ ball c r
  · exact iff_of_true (Or.inl hz) (ball_subset_ball (by nlinarith) hz)
  · rw [exteriorConformalMap_ball hr hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_lt_iff₀ hr, mul_comm s r]
    simp [hz, mem_ball, dist_eq_norm]

/-- Concrete rate witness: on `closedBall (0 : ℂ) 1`, `z ↦ (z - 2)⁻¹` has exact rate `ρ = 2`. -/
theorem polyBestError_closedBall_inv_sub_two_rate :
    (∀ r, 1 < r → r < 2 → ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closedBall 0 1) n (fun z ↦ (z - 2)⁻¹) ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, 2 < R → ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closedBall 0 1) n (fun z ↦ (z - 2)⁻¹) ≤ M * R ^ (-(n : ℤ))) := by
  let D : Set ℂ := ball (0 : ℂ) 1; let f : ℂ → ℂ := fun z ↦ (z - 2)⁻¹
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have h2_mem : (2 : ℂ) ∈ (closure D)ᶜ := by rw [hcl]; simp [mem_compl_iff]
  have hφ2 : exteriorConformalMap D 2 = 2 := by
    simpa using exteriorConformalMap_ball (c := (0 : ℂ)) one_pos
      (compl_subset_compl.mpr subset_closure h2_mem)
  have hf_mero : MeromorphicOn f (closure D)ᶜ := fun _ _ ↦
    (analyticAt_id.sub analyticAt_const).meromorphicAt.inv
  have h2_ord : meromorphicOrderAt f 2 = (-1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (hf_mero (2 : ℂ) h2_mem)]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by simp [f]⟩
  have hfU : AnalyticOnNhd ℂ f (ball 0 (3 / 2)) := fun z hz ↦
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr fun h0 ↦ by
      have hzn : ‖z‖ < 3 / 2 := by simpa [mem_ball_zero_iff] using hz
      have hz2 : z = 2 := h0; rw [hz2] at hzn; norm_num at hzn)
  have hrate := polyBestError_conformal_rate_of_meromorphicOn
    (TauCeti.isJordanDomain_ball 0 one_pos) isOpen_ball
    (hcl ▸ closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2)) hfU hf_mero
    ⟨2, h2_mem, by rw [h2_ord]; exact WithTop.coe_lt_zero.mpr (by omega)⟩
  have hρ_eq : sInf { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
      t = ‖exteriorConformalMap D p‖ } = 2 := by
    rw [show { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
        t = ‖exteriorConformalMap D p‖ } = {2} from Set.ext fun t ↦ ⟨fun ⟨p, _, hord, ht⟩ ↦ by
      have hp2 : p = 2 := by_contra fun hne ↦ not_le_of_gt hord
        ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)).meromorphicOrderAt_nonneg
      subst hp2; rw [ht, hφ2, mem_singleton_iff]; norm_num, fun ht ↦ ht ▸
      ⟨2, h2_mem, by rw [h2_ord]; exact WithTop.coe_lt_zero.mpr (by omega), by simp [hφ2]⟩⟩,
      csInf_singleton]
  dsimp only at hrate; rw [hρ_eq, hcl] at hrate; exact ⟨hrate.2.1, hrate.2.2⟩

end Witnesses

end Complex
