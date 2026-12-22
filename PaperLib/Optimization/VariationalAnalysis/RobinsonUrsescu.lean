module

public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Robinson–Ursescu Open Mapping, Metric Regularity, Polar Cones, and Upper Subdifferentials

Closed convex multifunction regularity and dual calculus in real Banach spaces:

1. **Robinson–Ursescu open mapping and metric regularity**: interior value membership
   $y_0 \in \mathrm{int}(F(X))$ at $(x_0, y_0) \in \mathrm{gph}(F)$ for a closed convex
   multifunction $F : X \rightrightarrows Y$ between real Banach spaces yields uniform ball
   openness $F(\overline{B}(x_0, R)) \in \mathcal{N}(y_0)$ for every $R > 0$
   (`robinsonUrsescu_open_image`), quantitative metric regularity around $(x_0, y_0)$
   (`robinsonUrsescu_metric_regularity`), and exact Bouligand tangent cone preimage and
   intersection formulas (`posTangentConeAt_preimage_eq_of_robinson`,
   `posTangentConeAt_inter_eq_of_robinson`).
2. **Polar cones, support functions, and Fréchet upper subdifferentials**: polar cone structure
   (`polarCone`), weak-\* closure representation $(K \cap A^{-1}(H))^\circ =
   \mathrm{cl}_{w^*}(K^\circ + A^* H^\circ)$ (`polarCone_inter_preimage_eq_weakStarClosure`),
   exact closed-sum polarity $(K_1 \cap K_2)^\circ = K_1^\circ + K_2^\circ$ under
   $0 \in \mathrm{int}(K_1 - K_2)$ (`polarCone_inter_eq_add_of_robinson`), support function infimal
   convolution $\sigma_{\Omega_1 \cap \Omega_2} = \sigma_{\Omega_1} \mathbin{\square}
   \sigma_{\Omega_2}$ (`supportFun_inter_eq_infConv_strongDual`), and Fréchet upper subdifferential
   supergradient characterization (`frechetUpperSubdiff`,
   `exists_hasFDerivAt_ge_of_mem_frechetUpperSubdiff`).
3. **Nontrivial witnesses on `ℝ`**: explicit open-image witness for $F(x) = [x - 1, +\infty)$ and
   upper-subdifferential supergradient witness for $t \mapsto -\lvert t \rvert$ at $0$.

## Main declarations

- `VariationalAnalysis.robinsonUrsescu_open_image`,
  `VariationalAnalysis.robinsonUrsescu_metric_regularity`,
  `VariationalAnalysis.posTangentConeAt_preimage_eq_of_robinson`,
  `VariationalAnalysis.posTangentConeAt_inter_eq_of_robinson`.
- `VariationalAnalysis.polarCone`, `VariationalAnalysis.polarCone_def`,
  `VariationalAnalysis.mem_polarCone_iff`, `VariationalAnalysis.isClosed_polarCone`,
  `VariationalAnalysis.convex_polarCone`, `VariationalAnalysis.zero_mem_polarCone`,
  `VariationalAnalysis.smul_mem_polarCone`, `VariationalAnalysis.add_mem_polarCone`,
  `VariationalAnalysis.polarCone_antitone`.
- `VariationalAnalysis.polarCone_inter_preimage_eq_weakStarClosure`,
  `VariationalAnalysis.polarCone_inter_eq_add_of_robinson`,
  `VariationalAnalysis.supportFun_inter_eq_infConv_strongDual`.
- `VariationalAnalysis.frechetUpperSubdiff`, `VariationalAnalysis.frechetUpperSubdiff_def`,
  `VariationalAnalysis.mem_frechetUpperSubdiff_iff`,
  `VariationalAnalysis.mem_frechetUpperSubdiff_coe_iff`,
  `VariationalAnalysis.exists_hasFDerivAt_ge_of_mem_frechetUpperSubdiff`.
- `VariationalAnalysis.robinsonUrsescu_open_image_witness_real`,
  `VariationalAnalysis.zero_mem_frechetUpperSubdiff_neg_abs_zero`.

## References

* Amos Uderzo, *First-order approximations of multifunctions defined implicitly by "split"
  feasibility problems with applications to optimization*, arXiv:2608.28319 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology Pointwise ENNReal

namespace VariationalAnalysis

/-! ### Part 1: Robinson–Ursescu Open Mapping and Metric Regularity -/

section RobinsonUrsescu

/-- Baire category step for a convex multifunction centered at `(0, 0)`: if `Y` is a real Banach
space and `0 ∈ interior (SetValuedMap.image F Set.univ)`, then
`closure (SetValuedMap.image F (closedBall 0 1))` contains a closed ball around `0`. -/
private theorem exists_closedBall_subset_closure_image_unit_of_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : X → Set Y} (hF_conv : Convex ℝ (SetValuedMap.graph F))
    (h0_mem : (0 : X) ∈ SetValuedMap.inv F 0)
    (h0_int : (0 : Y) ∈ interior (SetValuedMap.image F Set.univ)) :
    ∃ r > (0 : ℝ), Metric.closedBall (0 : Y) r ⊆
      closure (SetValuedMap.image F (Metric.closedBall (0 : X) 1)) := by
  let S : Set Y := SetValuedMap.image F (Metric.closedBall (0 : X) 1)
  let B : ℕ → Set Y := fun n ↦ closure (((n : ℝ) + 1) • S)
  have hB_closed : ∀ n, IsClosed (B n) := fun _ ↦ isClosed_closure
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
  have hδ_img : Metric.ball (0 : Y) δ ⊆ SetValuedMap.image F Set.univ :=
    hδ_sub.trans interior_subset
  have hB_univ : (⋃ n : ℕ, B n) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ?_
    let t : ℝ := if ‖y‖ = 0 then 1 else δ / (2 * ‖y‖)
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hy0
      · exact zero_lt_one
      · have : 0 < ‖y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hy0)
        positivity
    have hty_ball : t • y ∈ Metric.ball (0 : Y) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      split_ifs with hy0
      · simpa [hy0] using hδ_pos
      · have hy_ne : ‖y‖ ≠ 0 := hy0
        calc
          δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ_pos
    obtain ⟨x, -, hyx⟩ := SetValuedMap.mem_image_iff.mp (hδ_img hty_ball)
    obtain ⟨n, hn⟩ := exists_nat_ge (max (‖x‖ / t) (1 / t))
    let m : ℝ := (n : ℝ) + 1
    have hm_ge1 : (1 / t) ≤ m := (le_max_right _ _).trans (hn.trans (by linarith))
    have hm_ge2 : (‖x‖ / t) ≤ m := (le_max_left _ _).trans (hn.trans (by linarith))
    have hmt_ge1 : 1 ≤ m * t := (div_le_iff₀ ht_pos).mp hm_ge1
    have hmt_pos : 0 < m * t := zero_lt_one.trans_le hmt_ge1
    let s : ℝ := (m * t)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hmt_pos
    have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ hmt_ge1
    have hsx_mem : s • x ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc
        s * ‖x‖ = ‖x‖ / (m * t) := by rw [inv_mul_eq_div]
        _ ≤ 1 := (div_le_one hmt_pos).mpr ((div_le_iff₀ ht_pos).mp hm_ge2)
    have hgraph_comb : (s • x, s • (t • y)) ∈ SetValuedMap.graph F := by
      have hcomb := hF_conv (x := ((0 : X), (0 : Y))) h0_mem (y := (x, t • y)) hyx
        (sub_nonneg.mpr hs_le1) hs_pos.le (sub_add_cancel 1 s)
      simpa [Prod.smul_mk, Prod.mk_add_mk] using hcomb
    have hsty_S : s • (t • y) ∈ S :=
      SetValuedMap.mem_image_iff.mpr ⟨s • x, hsx_mem, hgraph_comb⟩
    refine ⟨n, subset_closure ⟨s • (t • y), hsty_S, ?_⟩⟩
    change m • (s • (t • y)) = y
    have hms : m * s * t = 1 := by
      dsimp only [s]
      calc
        m * (m * t)⁻¹ * t = (m * t) * (m * t)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hmt_pos.ne'
    rw [smul_smul, smul_smul, hms, one_smul]
  obtain ⟨n₀, z₀, hz₀_int⟩ := nonempty_interior_of_iUnion_of_closed hB_closed hB_univ
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz₀_int)
  have hz₀_cl : z₀ ∈ B n₀ := interior_subset hz₀_int
  obtain ⟨z₁, hz₁_mem, hz₁_dist⟩ :=
    Metric.mem_closure_iff.mp hz₀_cl (r₀ / 2) (half_pos hr₀_pos)
  let m₀ : ℝ := (n₀ : ℝ) + 1
  have hm₀_pos : 0 < m₀ := by positivity
  rcases hz₁_mem with ⟨w₁, hw₁_S, rfl⟩
  let ρ₁ : ℝ := (r₀ / 2) / m₀
  have hρ₁_pos : 0 < ρ₁ := div_pos (half_pos hr₀_pos) hm₀_pos
  have hball_w₁ : Metric.ball w₁ ρ₁ ⊆ closure S := by
    intro w hw
    have hm₀w : m₀ • w ∈ Metric.ball z₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hdist1 : ‖m₀ • w - m₀ • w₁‖ < r₀ / 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm₀_pos.le]
        exact (mul_lt_mul_of_pos_left hw hm₀_pos).trans_eq (mul_div_cancel₀ _ hm₀_pos.ne')
      have hz₁_norm : ‖m₀ • w₁ - z₀‖ < r₀ / 2 := by
        rw [← dist_eq_norm, dist_comm]
        exact hz₁_dist
      calc
        ‖m₀ • w - z₀‖ ≤ ‖m₀ • w - m₀ • w₁‖ + ‖m₀ • w₁ - z₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hdist1 hz₁_norm
        _ = r₀ := add_halves r₀
    have hm₀w_cl : m₀ • w ∈ closure (m₀ • S) := interior_subset (hr₀_sub hm₀w)
    let hhomeo : Y ≃ₜ Y := Homeomorph.smulOfNeZero m₀ hm₀_pos.ne'
    have hpre : hhomeo ⁻¹' (m₀ • S) = S := by
      ext u
      simp only [Set.mem_preimage, hhomeo, Homeomorph.smulOfNeZero_apply]
      refine ⟨fun ⟨v, hvS, hv⟩ ↦ ?_, fun huS ↦ ⟨u, huS, rfl⟩⟩
      have h1 : m₀⁻¹ • (m₀ • v) = m₀⁻¹ • (m₀ • u) := congrArg (m₀⁻¹ • ·) hv
      rw [inv_smul_smul₀ hm₀_pos.ne', inv_smul_smul₀ hm₀_pos.ne'] at h1
      rwa [← h1]
    have hmem_pre : w ∈ hhomeo ⁻¹' closure (m₀ • S) := hm₀w_cl
    rwa [hhomeo.preimage_closure, hpre] at hmem_pre
  let t₁ : ℝ := if ‖w₁‖ = 0 then 1 else δ / (2 * ‖w₁‖)
  have ht₁_pos : 0 < t₁ := by
    dsimp only [t₁]
    split_ifs with hw0
    · exact zero_lt_one
    · have : 0 < ‖w₁‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw0)
      positivity
  have hneg_w₁_ball : (-t₁) • w₁ ∈ Metric.ball (0 : Y) δ := by
    rw [Metric.mem_ball, dist_zero_right, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg ht₁_pos.le]
    dsimp only [t₁]
    split_ifs with hw0
    · simpa [hw0] using hδ_pos
    · have hw_ne : ‖w₁‖ ≠ 0 := hw0
      calc
        δ / (2 * ‖w₁‖) * ‖w₁‖ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
  obtain ⟨x₂, -, hx₂_F⟩ := SetValuedMap.mem_image_iff.mp (hδ_img hneg_w₁_ball)
  let α : ℝ := t₁ / (1 + t₁)
  let β : ℝ := 1 / (1 + t₁)
  have hα_pos : 0 < α := div_pos ht₁_pos (by positivity)
  have hβ_pos : 0 < β := div_pos zero_lt_one (by positivity)
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    field_simp
    ring
  have hcancel : α • w₁ + β • ((-t₁) • w₁) = 0 := by
    rw [smul_smul, ← add_smul]
    have hcoeff : α + β * (-t₁) = 0 := by
      dsimp only [α, β]
      field_simp
      ring
    rw [hcoeff, zero_smul]
  let Cu : ℝ := max 1 ‖x₂‖
  have hCu_ge1 : 1 ≤ Cu := le_max_left 1 ‖x₂‖
  have hCu_pos : 0 < Cu := zero_lt_one.trans_le hCu_ge1
  let r : ℝ := (α * ρ₁) / (2 * Cu)
  have hr_pos : 0 < r := div_pos (mul_pos hα_pos hρ₁_pos) (by positivity)
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  have hy_lt : ‖y‖ < (α * ρ₁) / Cu := by
    have hy_le : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    calc
      ‖y‖ ≤ (α * ρ₁) / (2 * Cu) := hy_le
      _ < (α * ρ₁) / Cu := div_lt_div_of_pos_left (mul_pos hα_pos hρ₁_pos) hCu_pos (by linarith)
  let v : Y := (Cu / (2 * α)) • y
  have hv_ball : w₁ + (2 : ℝ) • v ∈ Metric.ball w₁ ρ₁ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg zero_le_two, Real.norm_of_nonneg (by positivity)]
    have h2α_ne : 2 * α ≠ 0 := (mul_pos zero_lt_two hα_pos).ne'
    calc
      2 * (Cu / (2 * α) * ‖y‖) = (Cu / α) * ‖y‖ := by field_simp
      _ < (Cu / α) * ((α * ρ₁) / Cu) := mul_lt_mul_of_pos_left hy_lt (div_pos hCu_pos hα_pos)
      _ = ρ₁ := by field_simp [hα_pos.ne', hCu_pos.ne']
  have hv_cl : w₁ + (2 : ℝ) • v ∈ closure S := hball_w₁ hv_ball
  rw [Metric.mem_closure_iff] at hv_cl ⊢
  intro ε hε
  obtain ⟨η, hη_S, hη_dist⟩ := hv_cl ((Cu / α) * ε) (mul_pos (div_pos hCu_pos hα_pos) hε)
  obtain ⟨u, hu_ball, hu_F⟩ := SetValuedMap.mem_image_iff.mp hη_S
  let xComb : X := Cu⁻¹ • (α • u + β • x₂)
  have hxComb_ball : xComb ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [xComb]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hCu_pos.le)]
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball
    have hx₂_norm : ‖x₂‖ ≤ Cu := le_max_right 1 ‖x₂‖
    calc
      Cu⁻¹ * ‖α • u + β • x₂‖ ≤ Cu⁻¹ * (‖α • u‖ + ‖β • x₂‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hCu_pos.le)
      _ = Cu⁻¹ * (α * ‖u‖ + β * ‖x₂‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg hβ_pos.le]
      _ ≤ Cu⁻¹ * (α * 1 + β * Cu) := by gcongr
      _ ≤ Cu⁻¹ * (α * Cu + β * Cu) := by gcongr
      _ = Cu⁻¹ * ((α + β) * Cu) := by ring
      _ = 1 := by rw [hαβ, one_mul, inv_mul_cancel₀ hCu_pos.ne']
  let yComb : Y := Cu⁻¹ • (α • η + β • ((-t₁) • w₁))
  have hyComb_graph : (xComb, yComb) ∈ SetValuedMap.graph F := by
    have h1 : (α • u + β • x₂, α • η + β • ((-t₁) • w₁)) ∈ SetValuedMap.graph F := by
      have hcomb := hF_conv (x := (u, η)) hu_F (y := (x₂, (-t₁) • w₁)) hx₂_F
        hα_pos.le hβ_pos.le hαβ
      simpa [Prod.smul_mk, Prod.mk_add_mk] using hcomb
    have hCu_inv_pos : 0 < Cu⁻¹ := inv_pos.mpr hCu_pos
    have hCu_inv_le1 : Cu⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCu_ge1
    have h2 := hF_conv (x := ((0 : X), (0 : Y))) h0_mem
      (y := (α • u + β • x₂, α • η + β • ((-t₁) • w₁))) h1
      (sub_nonneg.mpr hCu_inv_le1) hCu_inv_pos.le (sub_add_cancel 1 Cu⁻¹)
    simpa [xComb, yComb, Prod.smul_mk, Prod.mk_add_mk] using h2
  refine ⟨yComb, SetValuedMap.mem_image_iff.mpr ⟨xComb, hxComb_ball, hyComb_graph⟩, ?_⟩
  have hy_eq : y = Cu⁻¹ • (α • (w₁ + (2 : ℝ) • v) + β • ((-t₁) • w₁)) := by
    symm
    calc
      Cu⁻¹ • (α • (w₁ + (2 : ℝ) • v) + β • ((-t₁) • w₁))
        = Cu⁻¹ • ((α • w₁ + β • ((-t₁) • w₁)) + α • ((2 : ℝ) • v)) := by
          congr 1; rw [smul_add]; abel
      _ = Cu⁻¹ • (α • ((2 : ℝ) • v)) := by rw [hcancel, zero_add]
      _ = (Cu⁻¹ * (α * (2 * (Cu / (2 * α))))) • y := by
        dsimp only [v]
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        ring
      _ = y := by
        have hscalar : Cu⁻¹ * (α * (2 * (Cu / (2 * α)))) = 1 := by
          field_simp [hCu_pos.ne', hα_pos.ne']
        rw [hscalar, one_smul]
  rw [hy_eq, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hCu_pos.le)]
  have hsub_eq : (α • (w₁ + (2 : ℝ) • v) + β • ((-t₁) • w₁)) - (α • η + β • ((-t₁) • w₁)) =
      α • (w₁ + (2 : ℝ) • v - η) := by
    rw [smul_sub]; abel
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hdist_lt : ‖w₁ + (2 : ℝ) • v - η‖ < (Cu / α) * ε := by
    simpa [dist_eq_norm] using hη_dist
  calc
    Cu⁻¹ * (α * ‖w₁ + (2 : ℝ) • v - η‖) < Cu⁻¹ * (α * ((Cu / α) * ε)) := by
      gcongr
    _ = ε := by field_simp [hCu_pos.ne', hα_pos.ne']

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- Iterative convex approximation in a Banach space: if `graph F` is closed and convex,
`(0, 0) ∈ graph F`, and `closedBall (0 : Y) r ⊆ closure (image F (closedBall 0 1))` with `r > 0`,
then `closedBall (0 : Y) (r / 2) ⊆ image F (closedBall 0 1)`. -/
private theorem closedBall_half_subset_image_unit_of_subset_closure
    {F : X → Set Y} (hF_closed : IsClosed (SetValuedMap.graph F))
    (hF_conv : Convex ℝ (SetValuedMap.graph F)) (h0_mem : (0 : X) ∈ SetValuedMap.inv F 0)
    {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : Y) r ⊆
      closure (SetValuedMap.image F (Metric.closedBall (0 : X) 1))) :
    Metric.closedBall (0 : Y) (r / 2) ⊆ SetValuedMap.image F (Metric.closedBall (0 : X) 1) := by
  intro z hz
  let σ : ℕ → ℝ := fun k ↦ 1 - ((2 : ℝ)⁻¹) ^ k
  have hσ_nonneg : ∀ k : ℕ, 0 ≤ σ k := fun k ↦
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  have hσ_succ : ∀ k : ℕ, σ (k + 1) = σ k + ((2 : ℝ)⁻¹) ^ (k + 1) := fun k ↦ by
    dsimp only [σ]
    rw [pow_succ]
    ring
  have hσ_pos : ∀ k : ℕ, 0 < σ (k + 1) := fun k ↦ by
    rw [hσ_succ]
    have : 0 < ((2 : ℝ)⁻¹ : ℝ) ^ (k + 1) := by positivity
    linarith [hσ_nonneg k]
  have hstep : ∀ (k : ℕ) (a : X) (b : Y) (u : X) (w : Y),
      (a, b) ∈ SetValuedMap.graph F →
      u = σ k • a → w = σ k • b →
      ‖z - w‖ ≤ ((2 : ℝ)⁻¹) ^ k * (r / 2) →
      ∃ (a' : X) (b' : Y) (u' : X) (w' : Y),
        (a', b') ∈ SetValuedMap.graph F ∧
        u' = σ (k + 1) • a' ∧ w' = σ (k + 1) • b' ∧
        ‖z - w'‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * (r / 2) ∧
        ‖u' - u‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by
    intro k a b u w hab hu hw herr
    let d : Y := (2 : ℝ) ^ (k + 1) • (z - w)
    have hd_mem : d ∈ Metric.closedBall (0 : Y) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2_inv : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (2 : ℝ) ^ (k + 1) * ‖z - w‖
          ≤ (2 : ℝ) ^ (k + 1) * (((2 : ℝ)⁻¹) ^ k * (r / 2)) := by gcongr
        _ = ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k) * r := by rw [pow_succ']; ring
        _ = r := by rw [h2_inv, one_mul]
    obtain ⟨η, hη_S, hη_dist⟩ :=
      Metric.mem_closure_iff.mp (hsub hd_mem) (r / 2) (half_pos hr)
    obtain ⟨ξ, hξ_ball, hξ_F⟩ := SetValuedMap.mem_image_iff.mp hη_S
    let lam : ℝ := ((2 : ℝ)⁻¹) ^ (k + 1)
    have hlam_pos : 0 < lam := by positivity
    have hσ1_pos : 0 < σ (k + 1) := hσ_pos k
    have hσ1_ne : σ (k + 1) ≠ 0 := hσ1_pos.ne'
    let wA : ℝ := σ k / σ (k + 1)
    let wB : ℝ := lam / σ (k + 1)
    have hwA_nonneg : 0 ≤ wA := div_nonneg (hσ_nonneg k) hσ1_pos.le
    have hwB_nonneg : 0 ≤ wB := div_nonneg hlam_pos.le hσ1_pos.le
    have hwAB : wA + wB = 1 := by
      dsimp only [wA, wB, lam]
      rw [← add_div, ← hσ_succ, div_self hσ1_ne]
    let a' : X := wA • a + wB • ξ
    let b' : Y := wA • b + wB • η
    have hab' : (a', b') ∈ SetValuedMap.graph F := by
      have hcomb := hF_conv (x := (a, b)) hab (y := (ξ, η)) hξ_F hwA_nonneg hwB_nonneg hwAB
      simpa [a', b', Prod.smul_mk, Prod.mk_add_mk] using hcomb
    let u' : X := σ (k + 1) • a'
    let w' : Y := σ (k + 1) • b'
    have hu'_eq : u' = u + lam • ξ := by
      dsimp only [u', a', wA, wB]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hσ1_ne, mul_div_cancel₀ _ hσ1_ne, ← hu]
    have hw'_eq : w' = w + lam • η := by
      dsimp only [w', b', wA, wB]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hσ1_ne, mul_div_cancel₀ _ hσ1_ne, ← hw]
    have hlam_d : lam • d = z - w := by
      dsimp only [lam, d]
      rw [smul_smul, ← mul_pow]
      norm_num
    refine ⟨a', b', u', w', hab', rfl, rfl, ?_, ?_⟩
    · have hdiff : z - w' = lam • (d - η) := by
        rw [hw'_eq, ← sub_sub, ← hlam_d, smul_sub]
      rw [hdiff, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      have hη_le : ‖d - η‖ ≤ r / 2 := by
        rw [dist_eq_norm] at hη_dist
        exact hη_dist.le
      exact mul_le_mul_of_nonneg_left hη_le hlam_pos.le
    · rw [hu'_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      have hξ_le : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ_ball
      exact (mul_le_mul_of_nonneg_left hξ_le hlam_pos.le).trans_eq (mul_one _)
  let Pack := {q : (X × Y) × (X × Y) // q.1 ∈ SetValuedMap.graph F}
  have hnext : ∀ (k : ℕ) (st : Pack),
      st.val.2.1 = σ k • st.val.1.1 → st.val.2.2 = σ k • st.val.1.2 →
      ‖z - st.val.2.2‖ ≤ ((2 : ℝ)⁻¹) ^ k * (r / 2) →
      ∃ st' : Pack,
        st'.val.2.1 = σ (k + 1) • st'.val.1.1 ∧
        st'.val.2.2 = σ (k + 1) • st'.val.1.2 ∧
        ‖z - st'.val.2.2‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * (r / 2) ∧
        ‖st'.val.2.1 - st.val.2.1‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by
    intro k st hu hw herr
    obtain ⟨a', b', u', w', hab', hu', hw', herr', hdu'⟩ :=
      hstep k st.val.1.1 st.val.1.2 st.val.2.1 st.val.2.2 st.property hu hw herr
    exact ⟨⟨((a', b'), (u', w')), hab'⟩, hu', hw', herr', hdu'⟩
  let st0 : Pack := ⟨(((0 : X), (0 : Y)), ((0 : X), (0 : Y))), h0_mem⟩
  have hst0_u : st0.val.2.1 = σ 0 • st0.val.1.1 := by simp [st0, σ]
  have hst0_w : st0.val.2.2 = σ 0 • st0.val.1.2 := by simp [st0, σ]
  have hst0_err : ‖z - st0.val.2.2‖ ≤ ((2 : ℝ)⁻¹) ^ (0 : ℕ) * (r / 2) := by
    simpa [st0, Metric.mem_closedBall, dist_zero_right] using hz
  let recStep (k : ℕ)
      (h : {st : Pack // st.val.2.1 = σ k • st.val.1.1 ∧ st.val.2.2 = σ k • st.val.1.2 ∧
        ‖z - st.val.2.2‖ ≤ ((2 : ℝ)⁻¹) ^ k * (r / 2)}) :
      {st' : Pack // st'.val.2.1 = σ (k + 1) • st'.val.1.1 ∧ st'.val.2.2 = σ (k + 1) • st'.val.1.2 ∧
        ‖z - st'.val.2.2‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * (r / 2)} :=
    let ex := hnext k h.val h.property.1 h.property.2.1 h.property.2.2
    ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.1,
      (Classical.choose_spec ex).2.2.1⟩
  let seq : ∀ k : ℕ, {st : Pack // st.val.2.1 = σ k • st.val.1.1 ∧ st.val.2.2 = σ k • st.val.1.2 ∧
      ‖z - st.val.2.2‖ ≤ ((2 : ℝ)⁻¹) ^ k * (r / 2)} :=
    Nat.rec ⟨st0, hst0_u, hst0_w, hst0_err⟩ recStep
  have hdu : ∀ k : ℕ, ‖(seq (k + 1)).val.val.2.1 - (seq k).val.val.2.1‖ ≤
      ((2 : ℝ)⁻¹) ^ (k + 1) := fun k ↦
    (Classical.choose_spec (hnext k (seq k).val (seq k).property.1 (seq k).property.2.1
        (seq k).property.2.2)).2.2.2
  have hu_norm : ∀ k : ℕ, ‖(seq k).val.val.2.1‖ ≤ σ k := fun k ↦ by
    induction k with
    | zero => simp [seq, st0, σ]
    | succ k ih =>
      calc
        ‖(seq (k + 1)).val.val.2.1‖
          ≤ ‖(seq k).val.val.2.1‖ + ‖(seq (k + 1)).val.val.2.1 - (seq k).val.val.2.1‖ :=
              norm_le_insert' _ _
        _ ≤ σ k + ((2 : ℝ)⁻¹) ^ (k + 1) := add_le_add ih (hdu k)
        _ = σ (k + 1) := (hσ_succ k).symm
  have hu_cauchy : CauchySeq (fun k ↦ (seq k).val.val.2.1) :=
    cauchySeq_of_le_geometric ((2 : ℝ)⁻¹) 1 (by norm_num) fun k ↦ by
      rw [dist_comm, dist_eq_norm, one_mul]
      exact (hdu k).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k))
  obtain ⟨uLim, huLim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have huLim_ball : uLim ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_tendsto' huLim.norm fun k ↦
      (hu_norm k).trans (sub_le_self 1 (pow_nonneg (by positivity) k))
  have hw_lim : Tendsto (fun k ↦ (seq k).val.val.2.2) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0_mul : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k * (r / 2)) atTop (𝓝 (0 * (r / 2))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const (r / 2)
    rw [zero_mul] at h0_mul
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0_mul
    rw [norm_sub_rev]
    exact (seq k).property.2.2
  have hσ_lim : Tendsto (fun k ↦ σ (k + 1)) atTop (𝓝 (1 : ℝ)) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [σ] using tendsto_const_nhds.sub hpow
  have hσ_inv_lim : Tendsto (fun k ↦ (σ (k + 1))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using hσ_lim.inv₀ one_ne_zero
  have ha_lim : Tendsto (fun k ↦ (seq (k + 1)).val.val.1.1) atTop (𝓝 uLim) := by
    have heq : (fun k ↦ (seq (k + 1)).val.val.1.1) =
        fun k ↦ (σ (k + 1))⁻¹ • (seq (k + 1)).val.val.2.1 := by
      ext k
      rw [(seq (k + 1)).property.1, inv_smul_smul₀ (hσ_pos k).ne']
    rw [heq]
    simpa using hσ_inv_lim.smul (huLim.comp (tendsto_add_atTop_nat 1))
  have hb_lim : Tendsto (fun k ↦ (seq (k + 1)).val.val.1.2) atTop (𝓝 z) := by
    have heq : (fun k ↦ (seq (k + 1)).val.val.1.2) =
        fun k ↦ (σ (k + 1))⁻¹ • (seq (k + 1)).val.val.2.2 := by
      ext k
      rw [(seq (k + 1)).property.2.1, inv_smul_smul₀ (hσ_pos k).ne']
    rw [heq]
    simpa using hσ_inv_lim.smul (hw_lim.comp (tendsto_add_atTop_nat 1))
  have huz_graph : (uLim, z) ∈ SetValuedMap.graph F :=
    hF_closed.mem_of_tendsto (ha_lim.prodMk_nhds hb_lim)
      (Eventually.of_forall fun k ↦ (seq (k + 1)).val.property)
  exact SetValuedMap.mem_image_iff.mpr ⟨uLim, huLim_ball, huz_graph⟩

/-- **Robinson–Ursescu Open Mapping Theorem**: if `F : X → Set Y` is a multifunction between real
Banach spaces with closed convex graph, `(x₀, y₀) ∈ SetValuedMap.graph F`, and
`y₀ ∈ interior (SetValuedMap.image F Set.univ)`, then for every `R > 0`,
`SetValuedMap.image F (Metric.closedBall x₀ R) ∈ 𝓝 y₀`. -/
theorem robinsonUrsescu_open_image
    {F : X → Set Y} (hF_closed : IsClosed (SetValuedMap.graph F))
    (hF_conv : Convex ℝ (SetValuedMap.graph F)) {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ SetValuedMap.inv F y₀)
    (hy₀ : y₀ ∈ interior (SetValuedMap.image F Set.univ))
    {R : ℝ} (hR : 0 < R) :
    SetValuedMap.image F (Metric.closedBall x₀ R) ∈ 𝓝 y₀ := by
  let F₀ : X → Set Y := fun u ↦ {v | y₀ + v ∈ F (x₀ + u)}
  let tr : X × Y ≃ₜ X × Y := Homeomorph.addLeft (x₀, y₀)
  have hF₀_graph : SetValuedMap.graph F₀ = tr ⁻¹' SetValuedMap.graph F := by
    ext ⟨u, v⟩
    rfl
  have hF₀_closed : IsClosed (SetValuedMap.graph F₀) := by
    rw [hF₀_graph]
    exact hF_closed.preimage tr.continuous
  have hF₀_conv : Convex ℝ (SetValuedMap.graph F₀) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ a b ha hb hab
    change (x₀ + (a • u₁ + b • u₂), y₀ + (a • v₁ + b • v₂)) ∈ SetValuedMap.graph F
    have hlin : (x₀ + (a • u₁ + b • u₂), y₀ + (a • v₁ + b • v₂)) =
        a • (x₀ + u₁, y₀ + v₁) + b • (x₀ + u₂, y₀ + v₂) := by
      ext <;> simp only [Prod.smul_mk, smul_add, Prod.mk_add_mk]
      · calc
          x₀ + (a • u₁ + b • u₂) = (a + b) • x₀ + (a • u₁ + b • u₂) := by rw [hab, one_smul]
          _ = a • x₀ + a • u₁ + (b • x₀ + b • u₂) := by rw [add_smul]; abel
      · calc
          y₀ + (a • v₁ + b • v₂) = (a + b) • y₀ + (a • v₁ + b • v₂) := by rw [hab, one_smul]
          _ = a • y₀ + a • v₁ + (b • y₀ + b • v₂) := by rw [add_smul]; abel
    rw [hlin]
    exact hF_conv h₁ h₂ ha hb hab
  have h0_mem : (0 : X) ∈ SetValuedMap.inv F₀ 0 := by
    simpa [F₀, SetValuedMap.mem_inv_iff] using hx₀
  have h0_int : (0 : Y) ∈ interior (SetValuedMap.image F₀ Set.univ) := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy₀)
    refine mem_interior.mpr ⟨Metric.ball 0 δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩
    intro v hv
    have hyv : y₀ + v ∈ Metric.ball y₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    obtain ⟨x, -, hxF⟩ := SetValuedMap.mem_image_iff.mp (interior_subset (hδ_sub hyv))
    refine SetValuedMap.mem_image_iff.mpr ⟨x - x₀, Set.mem_univ _, ?_⟩
    change y₀ + v ∈ F (x₀ + (x - x₀))
    rwa [add_sub_cancel]
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    exists_closedBall_subset_closure_image_unit_of_zero hF₀_conv h0_mem h0_int
  have hhalf_sub :=
    closedBall_half_subset_image_unit_of_subset_closure hF₀_closed hF₀_conv h0_mem hr_pos hr_sub
  have hball1 : Metric.closedBall y₀ (r / 2) ⊆
      SetValuedMap.image F (Metric.closedBall x₀ 1) := by
    intro y hy
    have hy0 : y - y₀ ∈ Metric.closedBall (0 : Y) (r / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    obtain ⟨u, hu_ball, hu_F₀⟩ := SetValuedMap.mem_image_iff.mp (hhalf_sub hy0)
    refine SetValuedMap.mem_image_iff.mpr ⟨x₀ + u, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
    · simpa [F₀] using hu_F₀
  rcases le_or_gt 1 R with hR1 | hR1
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds y₀ (half_pos hr_pos)) ?_
    exact Metric.ball_subset_closedBall.trans
      (hball1.trans (SetValuedMap.image_mono (Metric.closedBall_subset_closedBall hR1)))
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds y₀ (mul_pos hR (half_pos hr_pos))) ?_
    intro y hy
    let y' : Y := y₀ + R⁻¹ • (y - y₀)
    have hy'_mem : y' ∈ Metric.closedBall y₀ (r / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have hy_lt : ‖y - y₀‖ < R * (r / 2) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact ((inv_mul_le_iff₀ hR).mpr hy_lt.le)
    obtain ⟨x', hx'_ball, hx'_F⟩ := SetValuedMap.mem_image_iff.mp (hball1 hy'_mem)
    let x : X := (1 - R) • x₀ + R • x'
    have hx_ball : x ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub_x : x - x₀ = R • (x' - x₀) := by
        dsimp only [x]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub_x, norm_smul, Real.norm_of_nonneg hR.le]
      have hx'_le : ‖x' - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'_ball
      exact (mul_le_mul_of_nonneg_left hx'_le hR.le).trans_eq (mul_one R)
    have hy_comb : (1 - R) • y₀ + R • y' = y := by
      dsimp only [y']
      rw [smul_add, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_smul, one_smul]
      abel
    have hxy_graph : (x, y) ∈ SetValuedMap.graph F := by
      rw [← hy_comb]
      have hcomb := hF_conv (x := (x₀, y₀)) hx₀ (y := (x', y')) hx'_F
        (sub_nonneg.mpr hR1.le) hR.le (sub_add_cancel 1 R)
      simpa [x, Prod.smul_mk, Prod.mk_add_mk] using hcomb
    exact SetValuedMap.mem_image_iff.mpr ⟨x, hx_ball, hxy_graph⟩

/-- **Robinson–Ursescu Metric Regularity Theorem**: under the hypotheses of
`robinsonUrsescu_open_image`, `F` is metrically regular around `(x₀, y₀)`: there exist `κ > 0`,
`r₁ > 0`, and `r₂ > 0` such that for all `x ∈ Metric.ball x₀ r₁` and `y ∈ Metric.ball y₀ r₂`,
`Metric.infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * Metric.infEDist y (F x)`. -/
theorem robinsonUrsescu_metric_regularity
    {F : X → Set Y} (hF_closed : IsClosed (SetValuedMap.graph F))
    (hF_conv : Convex ℝ (SetValuedMap.graph F)) {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ SetValuedMap.inv F y₀)
    (hy₀ : y₀ ∈ interior (SetValuedMap.image F Set.univ)) :
    ∃ κ > 0, ∃ r₁ > 0, ∃ r₂ > 0,
      ∀ x ∈ Metric.ball x₀ r₁, ∀ y ∈ Metric.ball y₀ r₂,
        Metric.infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * Metric.infEDist y (F x) := by
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.mem_nhds_iff.mp (robinsonUrsescu_open_image hF_closed hF_conv hx₀ hy₀ zero_lt_one)
  let rate : ℝ := ρ / 8
  have hrate_pos : 0 < rate := div_pos hρ_pos (by norm_num)
  have hopen : IsGammaLinearlyOpenAtRate (fun _ ↦ (⊤ : ℝ≥0∞)) F
      (Metric.ball x₀ 1) (Metric.ball y₀ rate) rate := by
    rw [isGammaLinearlyOpenAtRate_iff_nonneg_radius]
    refine ⟨hrate_pos, fun x hx v hv t ht _ y ⟨hyB, hyV⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [mul_zero, Metric.closedBall_zero] at hyB
      rw [Set.mem_singleton_iff.mp hyB]
      exact SetValuedMap.subset_image_closedBall_self F le_rfl hv
    · by_cases ht2 : 2 ≤ t
      · have hsub_ball : Metric.closedBall x₀ 1 ⊆ Metric.closedBall x t := fun u hu ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
          have hx_lt : ‖x₀ - x‖ < 1 := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hx
          calc
            ‖u - x‖ ≤ ‖u - x₀‖ + ‖x₀ - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 1 + 1 := add_le_add hu hx_lt.le
            _ = 2 := by norm_num
            _ ≤ t := ht2
        have hy_ball : y ∈ Metric.ball y₀ ρ := by
          rw [Metric.mem_ball] at hyV ⊢
          exact hyV.trans_le (div_le_self hρ_pos.le (by norm_num))
        exact SetValuedMap.image_mono hsub_ball (hρ_sub hy_ball)
      · push Not at ht2
        let s : ℝ := t / 2
        have hs_pos : 0 < s := half_pos ht_pos
        have hs_lt1 : s < 1 := (div_lt_one zero_lt_two).mpr ht2
        let w : Y := v + s⁻¹ • (y - v)
        have hyv_le : ‖y - v‖ ≤ (ρ / 4) * s := by
          have h1 : ‖y - v‖ ≤ rate * t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hyB
          calc
            ‖y - v‖ ≤ (ρ / 8) * t := h1
            _ = (ρ / 4) * (t / 2) := by ring
        have hw_ball : w ∈ Metric.ball y₀ ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsw : ‖s⁻¹ • (y - v)‖ ≤ ρ / 4 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
            exact (inv_mul_le_iff₀ hs_pos).mpr (mul_comm (ρ / 4) s ▸ hyv_le)
          have hvy₀ : ‖v - y₀‖ < 3 * ρ / 8 := by
            have hy₀_lt : ‖y - y₀‖ < ρ / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hyV
            calc
              ‖v - y₀‖ ≤ ‖v - y‖ + ‖y - y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖y - v‖ + ‖y - y₀‖ := by rw [norm_sub_rev]
              _ < (ρ / 4) * s + ρ / 8 := add_lt_add_of_le_of_lt hyv_le hy₀_lt
              _ < (ρ / 4) * 1 + ρ / 8 := by gcongr
              _ = 3 * ρ / 8 := by ring
          calc
            ‖w - y₀‖ = ‖(v - y₀) + s⁻¹ • (y - v)‖ := by dsimp only [w]; abel_nf
            _ ≤ ‖v - y₀‖ + ‖s⁻¹ • (y - v)‖ := norm_add_le _ _
            _ < 3 * ρ / 8 + ρ / 4 := add_lt_add_of_lt_of_le hvy₀ hsw
            _ < ρ := by linarith
        obtain ⟨u, hu_ball, hu_F⟩ := SetValuedMap.mem_image_iff.mp (hρ_sub hw_ball)
        let x' : X := (1 - s) • x + s • u
        have hx'_ball : x' ∈ Metric.closedBall x t := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub_x : x' - x = s • (u - x) := by
            dsimp only [x']; rw [sub_smul, one_smul, smul_sub]; abel
          rw [hsub_x, norm_smul, Real.norm_of_nonneg hs_pos.le]
          have hu_le : ‖u - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
          have hx_lt : ‖x₀ - x‖ < 1 := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hx
          have hux : ‖u - x‖ ≤ 2 := by
            calc
              ‖u - x‖ ≤ ‖u - x₀‖ + ‖x₀ - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ 1 + 1 := add_le_add hu_le hx_lt.le
              _ = 2 := by norm_num
          calc
            s * ‖u - x‖ ≤ (t / 2) * 2 := mul_le_mul_of_nonneg_left hux hs_pos.le
            _ = t := by ring
        have hy_eq : (1 - s) • v + s • w = y := by
          dsimp only [w]
          rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, sub_smul, one_smul]
          abel
        have hxy_graph : (x', y) ∈ SetValuedMap.graph F := by
          rw [← hy_eq]
          have hcomb := hF_conv (x := (x, v)) hv (y := (u, w)) hu_F
            (sub_nonneg.mpr hs_lt1.le) hs_pos.le (sub_add_cancel 1 s)
          simpa [x', Prod.smul_mk, Prod.mk_add_mk] using hcomb
        exact SetValuedMap.mem_image_iff.mpr ⟨x', hx'_ball, hxy_graph⟩
  have hreg := hopen.isGammaMetricallyRegularWithConstant_inv
  refine ⟨rate⁻¹, inv_pos.mpr hrate_pos, 1, zero_lt_one, rate, hrate_pos, fun x hx y hy ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : ENNReal.ofReal rate⁻¹ * Metric.infEDist y (F x) ≤ ⊤) with
    htop | hlt
  · exact htop ▸ le_top
  · exact hreg.2 x hx y hy hlt

/-- **Robinson–Ursescu Preimage Tangent Cone Formula**: if `A : X →L[ℝ] Y` is a continuous linear
operator between real Banach spaces, `Ω ⊆ Y` is closed and convex, `A x₀ ∈ Ω`, and
`0 ∈ interior (Set.range A - Ω)`, then
`posTangentConeAt (A ⁻¹' Ω) x₀ = A ⁻¹' posTangentConeAt Ω (A x₀)`. -/
theorem posTangentConeAt_preimage_eq_of_robinson
    (A : X →L[ℝ] Y) {Ω : Set Y} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : X} (hx₀ : A x₀ ∈ Ω) (hqual : (0 : Y) ∈ interior (Set.range A - Ω)) :
    posTangentConeAt (A ⁻¹' Ω) x₀ = A ⁻¹' posTangentConeAt Ω (A x₀) := by
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · exact tangentConeAt_mono (Set.image_preimage_subset A Ω)
      (image_posTangentConeAt_subset A (A ⁻¹' Ω) x₀ (Set.mem_image_of_mem A hv))
  · rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
      ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
    let F : X → Set Y := fun x ↦ {y | A x - y ∈ Ω}
    let L : X × Y →L[ℝ] Y := A.comp (.fst ℝ X Y) - .snd ℝ X Y
    have hF_graph : SetValuedMap.graph F = L ⁻¹' Ω := by
      ext ⟨x, y⟩
      rfl
    have hF_closed : IsClosed (SetValuedMap.graph F) := by
      rw [hF_graph]
      exact hΩ_closed.preimage L.continuous
    have hF_conv : Convex ℝ (SetValuedMap.graph F) := by
      rw [hF_graph]
      exact hΩ_conv.linear_preimage L.toLinearMap
    have h0_mem : x₀ ∈ SetValuedMap.inv F 0 := by
      simpa [F, SetValuedMap.mem_inv_iff] using hx₀
    have hF_univ : SetValuedMap.image F Set.univ = Set.range A - Ω := by
      ext y
      simp only [SetValuedMap.mem_image_iff, Set.mem_univ, true_and, F, Set.mem_ofPred_eq,
        Set.mem_sub, Set.mem_range]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨A x, ⟨x, rfl⟩, A x - y, hx, sub_sub_cancel (A x) y⟩, ?_⟩
      rintro ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩
      exact ⟨x, by simpa using hz⟩
    have h0_int : (0 : Y) ∈ interior (SetValuedMap.image F Set.univ) := by
      rwa [hF_univ]
    obtain ⟨κ, hκ, r₁, hr₁, r₂, hr₂, hreg⟩ :=
      robinsonUrsescu_metric_regularity hF_closed hF_conv h0_mem h0_int
    have hinv0 : SetValuedMap.inv F 0 = A ⁻¹' Ω := by
      ext x
      simp [F, SetValuedMap.mem_inv_iff]
    have hx_lim : Tendsto (fun n ↦ x₀ + h n • v) atTop (𝓝 x₀) := by
      simpa using tendsto_const_nhds.add (hh_lim.smul_const v)
    have hev_ball : ∀ᶠ n in atTop, x₀ + h n • v ∈ Metric.ball x₀ r₁ :=
      hx_lim.eventually (Metric.ball_mem_nhds x₀ hr₁)
    have h0_ball : (0 : Y) ∈ Metric.ball (0 : Y) r₂ := Metric.mem_ball_self hr₂
    have hev_exists : ∀ᶠ n in atTop,
        ∃ z ∈ A ⁻¹' Ω, ‖z - (x₀ + h n • v)‖ < κ * h n * ‖A v - w n‖ + (h n) ^ 2 := by
      filter_upwards [hev_ball] with n hn_ball
      let xn : X := x₀ + h n • v
      let yn : Y := h n • (A v - w n)
      have hyn_mem : yn ∈ F xn := by
        change A (x₀ + h n • v) - h n • (A v - w n) ∈ Ω
        have heq : A (x₀ + h n • v) - h n • (A v - w n) = A x₀ + h n • w n := by
          rw [map_add, map_smul, smul_sub]
          abel
        rw [heq]
        exact hmem n
      have hhn := hh_pos n
      have hrad_pos : 0 < κ * h n * ‖A v - w n‖ + (h n) ^ 2 :=
        add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos hhn)
      have hinf_y : Metric.infEDist 0 (F xn) ≤ ENNReal.ofReal (h n * ‖A v - w n‖) := by
        refine (Metric.infEDist_le_edist_of_mem hyn_mem).trans ?_
        rw [edist_dist, dist_zero_left, norm_smul, Real.norm_of_nonneg hhn.le]
      have hdist_lt : Metric.infEDist xn (A ⁻¹' Ω) <
          ENNReal.ofReal (κ * h n * ‖A v - w n‖ + (h n) ^ 2) := by
        rw [← hinv0]
        calc
          Metric.infEDist xn (SetValuedMap.inv F 0)
            ≤ ENNReal.ofReal κ * Metric.infEDist 0 (F xn) := hreg xn hn_ball 0 h0_ball
          _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (h n * ‖A v - w n‖) :=
              mul_le_mul_of_nonneg_left hinf_y zero_le
          _ = ENNReal.ofReal (κ * h n * ‖A v - w n‖) := by
              rw [← ENNReal.ofReal_mul hκ.le, mul_assoc]
          _ < ENNReal.ofReal (κ * h n * ‖A v - w n‖ + (h n) ^ 2) :=
              (ENNReal.ofReal_lt_ofReal_iff hrad_pos).mpr
                (lt_add_of_pos_right _ (sq_pos_of_pos hhn))
      obtain ⟨z, hz_mem, hz_edist⟩ := Metric.infEDist_lt_iff.mp hdist_lt
      rw [edist_dist, dist_comm, dist_eq_norm, ENNReal.ofReal_lt_ofReal_iff hrad_pos] at hz_edist
      exact ⟨z, hz_mem, hz_edist⟩
    classical
    let z : ℕ → X := fun n ↦
      if hex : ∃ z ∈ A ⁻¹' Ω, ‖z - (x₀ + h n • v)‖ < κ * h n * ‖A v - w n‖ + (h n) ^ 2 then
        Classical.choose hex
      else x₀
    let vSeq : ℕ → X := fun n ↦ (h n)⁻¹ • (z n - x₀)
    refine mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
      ⟨h, vSeq, hh_pos, hh_lim, ?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim_rhs : Tendsto (fun n ↦ κ * ‖A v - w n‖ + h n) atTop (𝓝 0) := by
        have hw0 : Tendsto (fun n ↦ ‖A v - w n‖) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).congr fun n ↦ norm_sub_rev (w n) (A v)
        simpa using (tendsto_const_nhds.mul hw0).add hh_lim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
      filter_upwards [hev_exists] with n hex
      have hzn : z n = Classical.choose hex := by
        dsimp only [z]
        split_ifs
        rfl
      have hzn_bound : ‖z n - (x₀ + h n • v)‖ ≤ κ * h n * ‖A v - w n‖ + (h n) ^ 2 := by
        rw [hzn]; exact (Classical.choose_spec hex).2.le
      have hhn := hh_pos n
      have hdiff : vSeq n - v = (h n)⁻¹ • (z n - (x₀ + h n • v)) := by
        change (h n)⁻¹ • (z n - x₀) - v = (h n)⁻¹ • (z n - (x₀ + h n • v))
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hhn.ne', sub_add_eq_sub_sub]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le)]
      calc
        (h n)⁻¹ * ‖z n - (x₀ + h n • v)‖
          ≤ (h n)⁻¹ * (κ * h n * ‖A v - w n‖ + (h n) ^ 2) :=
            mul_le_mul_of_nonneg_left hzn_bound (inv_nonneg.mpr hhn.le)
        _ = κ * ‖A v - w n‖ + h n := by field_simp [hhn.ne']
    · filter_upwards [hev_exists] with n hex
      have hzn : z n = Classical.choose hex := by
        dsimp only [z]
        split_ifs
        rfl
      have hzn_mem : z n ∈ A ⁻¹' Ω := by
        rw [hzn]; exact (Classical.choose_spec hex).1
      have h_eq : x₀ + h n • vSeq n = z n := by
        dsimp only [vSeq]; rw [smul_smul, mul_inv_cancel₀ (hh_pos n).ne', one_smul, add_sub_cancel]
      rwa [h_eq]

/-- **Robinson–Ursescu Intersection Tangent Cone Formula**: if `K₁, K₂ ⊆ E` are closed convex sets
in a real Banach space `E`, `x₀ ∈ K₁ ∩ K₂`, and `0 ∈ interior (K₁ - K₂)`, then
`posTangentConeAt (K₁ ∩ K₂) x₀ = posTangentConeAt K₁ x₀ ∩ posTangentConeAt K₂ x₀`. -/
theorem posTangentConeAt_inter_eq_of_robinson
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K₁ K₂ : Set E} (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    (hK₂_closed : IsClosed K₂) (hK₂_conv : Convex ℝ K₂)
    {x₀ : E} (hx₀ : x₀ ∈ K₁ ∩ K₂) (hqual : (0 : E) ∈ interior (K₁ - K₂)) :
    posTangentConeAt (K₁ ∩ K₂) x₀ = posTangentConeAt K₁ x₀ ∩ posTangentConeAt K₂ x₀ := by
  refine Subset.antisymm (posTangentConeAt_inter_subset K₁ K₂ x₀) fun v ⟨hv₁, hv₂⟩ ↦ ?_
  let diag : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  have hpre : diag ⁻¹' (K₁ ×ˢ K₂) = K₁ ∩ K₂ := by
    ext x
    rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hqual)
  have hqual_prod : (0 : E × E) ∈ interior (Set.range diag - K₁ ×ˢ K₂) := by
    refine mem_interior.mpr ⟨Metric.ball (0 : E × E) (r / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hr_pos)⟩
    rintro ⟨u₁, u₂⟩ hu
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hu
    have hu1 : ‖u₁‖ < r / 2 := (le_max_left _ _).trans_lt hu
    have hu2 : ‖u₂‖ < r / 2 := (le_max_right _ _).trans_lt hu
    have hball_diff : u₂ - u₁ ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖u₂ - u₁‖ ≤ ‖u₂‖ + ‖u₁‖ := norm_sub_le _ _
        _ < r / 2 + r / 2 := add_lt_add hu2 hu1
        _ = r := add_halves r
    obtain ⟨k₁, hk₁, k₂, hk₂, hdiff⟩ := Set.mem_sub.mp (interior_subset (hr_sub hball_diff))
    refine Set.mem_sub.mpr ⟨(u₁ + k₁, u₁ + k₁), ⟨u₁ + k₁, rfl⟩, (k₁, k₂), ⟨hk₁, hk₂⟩, ?_⟩
    ext
    · simp
    · simp only [Prod.snd_sub]
      calc
        u₁ + k₁ - k₂ = u₁ + (k₁ - k₂) := by abel
        _ = u₁ + (u₂ - u₁) := by rw [hdiff]
        _ = u₂ := by abel
  have htan := posTangentConeAt_preimage_eq_of_robinson diag
    (hK₁_closed.prod hK₂_closed) (hK₁_conv.prod hK₂_conv)
    (show (x₀, x₀) ∈ K₁ ×ˢ K₂ from hx₀) hqual_prod
  rw [hpre] at htan
  rw [htan, Set.mem_preimage]
  have hprod_eq : posTangentConeAt (K₁ ×ˢ K₂) (x₀, x₀) =
      posTangentConeAt K₁ x₀ ×ˢ posTangentConeAt K₂ x₀ := by
    refine Subset.antisymm (posTangentConeAt_prod_subset K₁ K₂ x₀ x₀) ?_
    rw [posTangentConeAt_eq_closure_cone_of_convex hK₁_conv hx₀.1,
      posTangentConeAt_eq_closure_cone_of_convex hK₂_conv hx₀.2, ← closure_prod_eq]
    refine closure_minimal ?_ (isClosed_posTangentConeAt (K₁ ×ˢ K₂) (x₀, x₀))
    rintro ⟨u₁, u₂⟩ ⟨⟨t₁, ht₁, y₁, hy₁, rfl⟩, ⟨t₂, ht₂, y₂, hy₂, rfl⟩⟩
    let T : ℝ := t₁ + t₂ + 1
    have hT_pos : 0 < T := by positivity
    have ha₁ : 0 ≤ t₁ / T := div_nonneg ht₁ hT_pos.le
    have hb₁ : 0 ≤ 1 - t₁ / T := sub_nonneg.mpr ((div_le_one hT_pos).mpr (by dsimp [T]; linarith))
    have hz₁_mem : (1 - t₁ / T) • x₀ + (t₁ / T) • y₁ ∈ K₁ :=
      hK₁_conv hx₀.1 hy₁ hb₁ ha₁ (sub_add_cancel 1 _)
    have ha₂ : 0 ≤ t₂ / T := div_nonneg ht₂ hT_pos.le
    have hb₂ : 0 ≤ 1 - t₂ / T := sub_nonneg.mpr ((div_le_one hT_pos).mpr (by dsimp [T]; linarith))
    have hz₂_mem : (1 - t₂ / T) • x₀ + (t₂ / T) • y₂ ∈ K₂ :=
      hK₂_conv hx₀.2 hy₂ hb₂ ha₂ (sub_add_cancel 1 _)
    have hsub₁ : T • (((1 - t₁ / T) • x₀ + (t₁ / T) • y₁) - x₀) = t₁ • (y₁ - x₀) := by
      have h1 : ((1 - t₁ / T) • x₀ + (t₁ / T) • y₁) - x₀ = (t₁ / T) • (y₁ - x₀) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [h1, smul_smul, mul_div_cancel₀ _ hT_pos.ne']
    have hsub₂ : T • (((1 - t₂ / T) • x₀ + (t₂ / T) • y₂) - x₀) = t₂ • (y₂ - x₀) := by
      have h2 : ((1 - t₂ / T) • x₀ + (t₂ / T) • y₂) - x₀ = (t₂ / T) • (y₂ - x₀) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [h2, smul_smul, mul_div_cancel₀ _ hT_pos.ne']
    have hmem_cone := smul_mem_posTangentConeAt
      (sub_mem_posTangentConeAt_of_convex (hK₁_conv.prod hK₂_conv)
        (show (x₀, x₀) ∈ K₁ ×ˢ K₂ from hx₀)
        (y := ((1 - t₁ / T) • x₀ + (t₁ / T) • y₁, (1 - t₂ / T) • x₀ + (t₂ / T) • y₂))
        ⟨hz₁_mem, hz₂_mem⟩) hT_pos.le
    simpa [Prod.smul_mk, hsub₁, hsub₂] using hmem_cone
  change (v, v) ∈ posTangentConeAt (K₁ ×ˢ K₂) (x₀, x₀)
  rw [hprod_eq]
  exact ⟨hv₁, hv₂⟩

end RobinsonUrsescu

/-! ### Part 2: Polar Cones, Support Functions, and Fréchet Upper Subdifferentials -/

section PolarConeDefs

/-- The polar cone `K° ⊆ StrongDual ℝ E` of a subset `K ⊆ E`, consisting of all continuous linear
functionals `ξ : StrongDual ℝ E` with `ξ x ≤ 0` for every `x ∈ K`. -/
def polarCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : Set (StrongDual ℝ E) :=
  {ξ | ∀ x ∈ K, ξ x ≤ 0}

/-- Definitional unfolding of `VariationalAnalysis.polarCone`. -/
theorem polarCone_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) :
    polarCone K = {ξ : StrongDual ℝ E | ∀ x ∈ K, ξ x ≤ 0} := (rfl)

/-- Membership characterization for `VariationalAnalysis.polarCone`. -/
@[simp, grind =]
theorem mem_polarCone_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} {ξ : StrongDual ℝ E} :
    ξ ∈ polarCone K ↔ ∀ x ∈ K, ξ x ≤ 0 := Iff.rfl

/-- Zero belongs to `polarCone K` for every subset `K ⊆ E`. -/
theorem zero_mem_polarCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : (0 : StrongDual ℝ E) ∈ polarCone K :=
  fun _ _ ↦ le_rfl

/-- `polarCone K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_polarCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} {c : ℝ} {ξ : StrongDual ℝ E} (hc : 0 ≤ c) (hξ : ξ ∈ polarCone K) :
    c • ξ ∈ polarCone K :=
  fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos hc (hξ x hx)

/-- `polarCone K` is closed under addition. -/
theorem add_mem_polarCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} {ξ₁ ξ₂ : StrongDual ℝ E}
    (h₁ : ξ₁ ∈ polarCone K) (h₂ : ξ₂ ∈ polarCone K) :
    ξ₁ + ξ₂ ∈ polarCone K :=
  fun x hx ↦ add_nonpos (h₁ x hx) (h₂ x hx)

/-- `polarCone K` is convex in `StrongDual ℝ E`. -/
theorem convex_polarCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : Convex ℝ (polarCone K) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_polarCone (smul_mem_polarCone ha h₁) (smul_mem_polarCone hb h₂)

/-- Inclusion reversal (`Antitone`) for `polarCone`. -/
theorem polarCone_antitone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] :
    Antitone (polarCone (E := E)) :=
  fun _ _ hsub _ hξ x hx ↦ hξ x (hsub hx)

/-- For any subset `K` of a real seminormed space `E`, `polarCone K` is norm-closed in
`StrongDual ℝ E`. -/
theorem isClosed_polarCone {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) : IsClosed (polarCone K) := by
  have heq : polarCone K = ⋂ (x : E) (_ : x ∈ K), {ξ : StrongDual ℝ E | ξ x ≤ 0} := by
    ext ξ
    simp [mem_polarCone_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_le (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const

end PolarConeDefs

section PolarConeCalculus

/-- Every polar cone `polarCone K` has closed preimage in `WeakDual ℝ E`. -/
private theorem isClosed_preimage_toStrongDual_polarCone
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' polarCone K) := by
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' polarCone K =
      ⋂ (x : E) (_ : x ∈ K), {φ : WeakDual ℝ E | φ x ≤ 0} := by
    ext φ
    simp [mem_polarCone_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_le (WeakDual.continuous_eval continuous_id x) continuous_const

/-- Primal bipolarity for a closed convex cone in a real seminormed space: if `x ∉ K`, there
exists `ξ ∈ polarCone K` with `0 < ξ x`. -/
private theorem exists_mem_polarCone_apply_pos_of_notMem
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK0 : (0 : E) ∈ K) (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {x : E} (hx : x ∉ K) :
    ∃ ξ ∈ polarCone K, 0 < ξ x := by
  obtain ⟨ξ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hx
  have hu_pos : 0 < u := by simpa using hlt 0 hK0
  refine ⟨ξ, fun z hz ↦ ?_, hu_pos.trans hgt⟩
  by_contra hpos
  push Not at hpos
  have hmem := hK_cone (u / ξ z) (div_nonneg hu_pos.le hpos.le) z hz
  have hstrict := hlt _ hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
  exact lt_irrefl u hstrict

/-- **Polar Cone of a Linear Preimage Intersection**: for a continuous linear operator
`A : X →L[ℝ] Y` between real seminormed spaces and closed convex cones `K ⊆ X` and `H ⊆ Y`,
`polarCone (K ∩ A ⁻¹' H) = weakStarClosure (polarCone K + adjointCLM A '' polarCone H)`. -/
theorem polarCone_inter_preimage_eq_weakStarClosure
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y)
    {K : Set X} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK0 : (0 : X) ∈ K) (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {H : Set Y} (hH_closed : IsClosed H) (hH_conv : Convex ℝ H)
    (hH0 : (0 : Y) ∈ H) (hH_cone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ H, c • y ∈ H) :
    polarCone (K ∩ A ⁻¹' H) =
      weakStarClosure (polarCone K + adjointCLM A '' polarCone H) := by
  let S : Set (StrongDual ℝ X) := polarCone K + adjointCLM A '' polarCone H
  change polarCone (K ∩ A ⁻¹' H) = weakStarClosure S
  have hS_sub : S ⊆ polarCone (K ∩ A ⁻¹' H) := by
    rintro _ ⟨ξ₁, hξ₁, _, ⟨η, hη, rfl⟩, rfl⟩ x ⟨hxK, hxH⟩
    exact add_nonpos (hξ₁ x hxK) (hη (A x) hxH)
  refine Subset.antisymm (fun ξ hξ ↦ ?_) ?_
  · by_contra hnot
    have hS_conv : Convex ℝ S :=
      (convex_polarCone K).add ((convex_polarCone H).linear_image (adjointCLM A).toLinearMap)
    have h0S : (0 : StrongDual ℝ X) ∈ S :=
      ⟨0, zero_mem_polarCone K, 0, ⟨0, zero_mem_polarCone H, map_zero _⟩, zero_add 0⟩
    have hS_cone : ∀ c : ℝ, 0 ≤ c → ∀ ζ ∈ S, c • ζ ∈ S := by
      rintro c hc _ ⟨ξ₁, hξ₁, _, ⟨η, hη, rfl⟩, rfl⟩
      exact ⟨c • ξ₁, smul_mem_polarCone hc hξ₁, adjointCLM A (c • η),
        ⟨c • η, smul_mem_polarCone hc hη, rfl⟩, by rw [map_smul, smul_add]⟩
    obtain ⟨d, u, hlt, hgt⟩ := exists_weakStar_sep_of_notMem_weakStarClosure hS_conv hnot
    have hu_pos : 0 < u := by simpa using hlt 0 (subset_weakStarClosure h0S)
    have hd_nonpos : ∀ ζ ∈ S, ζ d ≤ 0 := fun ζ hζ ↦ by
      by_contra hpos
      push Not at hpos
      have hstrict := hlt _
        (subset_weakStarClosure (hS_cone (u / ζ d) (div_nonneg hu_pos.le hpos.le) ζ hζ))
      rw [smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
      exact lt_irrefl u hstrict
    have hdK : d ∈ K := by
      by_contra hd_notK
      obtain ⟨ξ₁, hξ₁, hpos⟩ :=
        exists_mem_polarCone_apply_pos_of_notMem hK_closed hK_conv hK0 hK_cone hd_notK
      have hmemS : ξ₁ ∈ S :=
        ⟨ξ₁, hξ₁, 0, ⟨0, zero_mem_polarCone H, map_zero _⟩, add_zero ξ₁⟩
      linarith [hd_nonpos ξ₁ hmemS]
    have hdH : A d ∈ H := by
      by_contra hAd_notH
      obtain ⟨η, hη, hpos⟩ :=
        exists_mem_polarCone_apply_pos_of_notMem hH_closed hH_conv hH0 hH_cone hAd_notH
      have hmemS : adjointCLM A η ∈ S :=
        ⟨0, zero_mem_polarCone K, adjointCLM A η, ⟨η, hη, rfl⟩, zero_add _⟩
      have hle := hd_nonpos (adjointCLM A η) hmemS
      rw [adjointCLM_apply_apply] at hle
      linarith
    linarith [hξ d ⟨hdK, hdH⟩, hu_pos.trans hgt]
  · calc
      weakStarClosure S ⊆ weakStarClosure (polarCone (K ∩ A ⁻¹' H)) :=
        weakStarClosure_mono hS_sub
      _ = polarCone (K ∩ A ⁻¹' H) :=
        weakStarClosure_eq_self_of_isClosed
          (isClosed_preimage_toStrongDual_polarCone (K ∩ A ⁻¹' H))

/-- Compatibility between `TauCeti.infimalConv` and `VariationalAnalysis.infConv`. -/
private lemma infimalConv_eq_infConv {G : Type*} [AddCommGroup G] (f g : G → EReal) :
    TauCeti.infimalConv f g = infConv f g := by
  ext x
  rw [TauCeti.infimalConv_apply, infConv_apply]

/-- Attained dual decomposition of a continuous linear functional bounded above on `Ω₁ ∩ Ω₂` under
`0 ∈ interior (Ω₁ - Ω₂)` on a real Banach space: if `Ω₁, Ω₂ ⊆ E` are closed and convex,
`(Ω₁ ∩ Ω₂).Nonempty`, `0 ∈ interior (Ω₁ - Ω₂)`, and `∀ x ∈ Ω₁ ∩ Ω₂, xStar x ≤ c`, then there
exists `η : StrongDual ℝ E` such that
`supportFun (topDualPairing ℝ E).flip Ω₁ η + supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η) ≤
  c`. -/
private theorem exists_supportFun_add_le_of_robinson
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω₁ Ω₂ : Set E} (hΩ₁_closed : IsClosed Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_closed : IsClosed Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (hinter_ne : (Ω₁ ∩ Ω₂).Nonempty)
    (hqual : (0 : E) ∈ interior (Ω₁ - Ω₂))
    {xStar : StrongDual ℝ E} {c : ℝ} (hc : ∀ x ∈ Ω₁ ∩ Ω₂, xStar x ≤ c) :
    ∃ η : StrongDual ℝ E,
      supportFun (topDualPairing ℝ E).flip Ω₁ η +
        supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η) ≤ (c : EReal) := by
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hinter_ne
  let F : E × E → Set E := fun p ↦ {w | p.1 ∈ Ω₁ ∧ p.2 ∈ Ω₂ ∧ p.1 - p.2 = w}
  have hF_graph : SetValuedMap.graph F =
      {q : (E × E) × E | q.1.1 ∈ Ω₁ ∧ q.1.2 ∈ Ω₂ ∧ q.1.1 - q.1.2 = q.2} := rfl
  have hF_closed : IsClosed (SetValuedMap.graph F) := by
    rw [hF_graph]
    have hc1 : IsClosed {q : (E × E) × E | q.1.1 ∈ Ω₁} :=
      hΩ₁_closed.preimage (continuous_fst.comp continuous_fst)
    have hc2 : IsClosed {q : (E × E) × E | q.1.2 ∈ Ω₂} :=
      hΩ₂_closed.preimage (continuous_snd.comp continuous_fst)
    have hc3 : IsClosed {q : (E × E) × E | q.1.1 - q.1.2 = q.2} :=
      isClosed_eq ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))
        continuous_snd
    exact hc1.inter (hc2.inter hc3)
  have hF_conv : Convex ℝ (SetValuedMap.graph F) := by
    rw [hF_graph]
    rintro ⟨⟨u₁, u₂⟩, w₁⟩ ⟨hu₁, hu₂, hw₁⟩ ⟨⟨v₁, v₂⟩, w₂⟩ ⟨hv₁, hv₂, hw₂⟩ a b ha hb hab
    refine ⟨hΩ₁_conv hu₁ hv₁ ha hb hab, hΩ₂_conv hu₂ hv₂ ha hb hab, ?_⟩
    dsimp only at hw₁ hw₂ ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk, ← hw₁, ← hw₂, smul_sub]
    abel
  have hx₀_inv : (x₀, x₀) ∈ SetValuedMap.inv F 0 := by
    rw [SetValuedMap.mem_inv_iff]
    exact ⟨hx₀₁, hx₀₂, sub_self x₀⟩
  have hF_univ : SetValuedMap.image F Set.univ = Ω₁ - Ω₂ := by
    ext w
    simp only [SetValuedMap.mem_image_iff, Set.mem_univ, true_and, F, Set.mem_ofPred_eq,
      Set.mem_sub]
    exact ⟨fun ⟨⟨u₁, u₂⟩, hu₁, hu₂, hdiff⟩ ↦ ⟨u₁, hu₁, u₂, hu₂, hdiff⟩,
      fun ⟨u₁, hu₁, u₂, hu₂, hdiff⟩ ↦ ⟨(u₁, u₂), hu₁, hu₂, hdiff⟩⟩
  have h0_int : (0 : E) ∈ interior (SetValuedMap.image F Set.univ) := by
    rwa [hF_univ]
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.mem_nhds_iff.mp
      (robinsonUrsescu_open_image hF_closed hF_conv hx₀_inv h0_int zero_lt_one)
  let M : ℝ := c - xStar x₀ + ‖xStar‖ + 1
  let U : Set (E × ℝ) := Metric.ball (0 : E) ρ ×ˢ Set.Ioi M
  have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  let V : Set (E × ℝ) := {q : E × ℝ | ∃ u₁ ∈ Ω₁, ∃ u₂ ∈ Ω₂, q.1 = u₁ - u₂ ∧ c - xStar u₂ ≤ q.2}
  have hV_conv : Convex ℝ V := by
    rintro ⟨w₁, r₁⟩ ⟨u₁, hu₁, u₂, hu₂, hw₁, hr₁⟩ ⟨w₂, r₂⟩ ⟨v₁, hv₁, v₂, hv₂, hw₂, hr₂⟩
      a b ha hb hab
    refine ⟨a • u₁ + b • v₁, hΩ₁_conv hu₁ hv₁ ha hb hab,
      a • u₂ + b • v₂, hΩ₂_conv hu₂ hv₂ ha hb hab, ?_, ?_⟩
    · dsimp only at hw₁ hw₂ ⊢
      simp only [Prod.smul_fst, Prod.fst_add, hw₁, hw₂, smul_sub]
      abel
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, map_add, map_smul]
      have hc_split : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]
  have hU_sub_V : U ⊆ V := by
    rintro ⟨w, r⟩ ⟨hw_ball, hr_gt⟩
    obtain ⟨⟨u₁, u₂⟩, hu_ball, hu₁, hu₂, rfl⟩ := SetValuedMap.mem_image_iff.mp (hρ_sub hw_ball)
    refine ⟨u₁, hu₁, u₂, hu₂, rfl, ?_⟩
    have hu₂_dist : ‖u₂ - x₀‖ ≤ 1 := by
      rw [Metric.mem_closedBall, Prod.dist_eq] at hu_ball
      exact (le_max_right _ _).trans (by simpa [dist_eq_norm] using hu_ball)
    have hxStar_diff : ‖xStar u₂ - xStar x₀‖ ≤ ‖xStar‖ := by
      rw [← map_sub]
      calc
        ‖xStar (u₂ - x₀)‖ ≤ ‖xStar‖ * ‖u₂ - x₀‖ := xStar.le_opNorm _
        _ ≤ ‖xStar‖ * 1 := by gcongr
        _ = ‖xStar‖ := mul_one _
    have hxStar_ge : xStar x₀ - ‖xStar‖ ≤ xStar u₂ := by
      have h1 : -(xStar u₂ - xStar x₀) ≤ ‖xStar u₂ - xStar x₀‖ :=
        (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
      linarith
    have hr_gt' : M < r := hr_gt
    dsimp only [M] at hr_gt'
    linarith
  let W : Set (E × ℝ) := ({(0 : E)} : Set E) ×ˢ Set.Iio (0 : ℝ)
  have hW_conv : Convex ℝ W := (convex_singleton (0 : E)).prod (convex_Iio 0)
  have hdisj : Disjoint V W := by
    rw [Set.disjoint_left]
    rintro ⟨w, r⟩ ⟨u₁, hu₁, u₂, hu₂, hw_eq, hr_le⟩ ⟨hw0, hr_neg⟩
    have hu_eq : u₁ = u₂ := sub_eq_zero.mp (hw_eq.symm.trans hw0)
    subst hu_eq
    have hx_le : xStar u₁ ≤ c := hc u₁ ⟨hu₁, hu₂⟩
    have hr_lt0 : r < 0 := hr_neg
    linarith
  obtain ⟨Φ, γ, hΦ_U, hΦ_W⟩ := geometric_hahn_banach_open
    hV_conv.interior isOpen_interior hW_conv
    (disjoint_of_subset_left interior_subset hdisj)
  have hU_int : U ⊆ interior V := interior_maximal hU_sub_V hU_open
  set η₀ : StrongDual ℝ E := Φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set α : ℝ := Φ (0, 1)
  have hΦ_decomp : ∀ (w : E) (r : ℝ), Φ (w, r) = η₀ w + α * r := fun w r ↦ by
    conv_lhs => rw [show ((w, r) : E × ℝ) = (w, 0) + r • ((0 : E), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    ring
  have hγ_nonpos : γ ≤ 0 := by
    by_contra hγ_pos
    push Not at hγ_pos
    let s : ℝ := -min (γ / (2 * (|α| + 1))) 1
    have hs_neg : s < 0 := neg_lt_zero.mpr (lt_min (div_pos hγ_pos (by positivity)) zero_lt_one)
    have hW_s := hΦ_W (0, s) ⟨rfl, hs_neg⟩
    rw [hΦ_decomp, map_zero, zero_add] at hW_s
    have h_abs : |α * s| ≤ γ / 2 := by
      rw [abs_mul, abs_of_neg hs_neg, neg_neg]
      have hmin : min (γ / (2 * (|α| + 1))) 1 ≤ γ / (2 * (|α| + 1)) := min_le_left _ _
      calc
        |α| * min (γ / (2 * (|α| + 1))) 1
          ≤ |α| * (γ / (2 * (|α| + 1))) := mul_le_mul_of_nonneg_left hmin (abs_nonneg α)
        _ ≤ (|α| + 1) * (γ / (2 * (|α| + 1))) := by gcongr; linarith
        _ = γ / 2 := by field_simp [show |α| + 1 ≠ 0 by positivity]
    linarith [le_abs_self (α * s)]
  have hα_neg : α < 0 := by
    have hα_nonpos : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      let r₁ : ℝ := max (M + 1) ((γ + 1) / α)
      have hr₁_M : M < r₁ := (lt_add_one M).trans_le (le_max_left _ _)
      have hU_r₁ := hΦ_U (0, r₁) (hU_int ⟨Metric.mem_ball_self hρ_pos, hr₁_M⟩)
      rw [hΦ_decomp, map_zero, zero_add] at hU_r₁
      have hmul : γ + 1 ≤ α * r₁ := by
        have hle := (div_le_iff₀ hα_pos).mp (le_max_right (M + 1) ((γ + 1) / α))
        linarith
      linarith
    rcases lt_or_eq_of_le hα_nonpos with hlt | hα0
    · exact hlt
    · exfalso
      have hη₀_ne : η₀ ≠ 0 := by
        intro h0
        have h1 := hΦ_U (0, M + 1) (hU_int ⟨Metric.mem_ball_self hρ_pos, lt_add_one M⟩)
        have h2 := hΦ_W (0, -1) ⟨rfl, neg_one_lt_zero⟩
        rw [hΦ_decomp, h0, hα0] at h1 h2
        simp at h1 h2
        linarith
      obtain ⟨v, hv_ne⟩ : ∃ v : E, η₀ v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hη₀_ne (ContinuousLinearMap.ext hall)
      let d : E := if 0 < η₀ v then v else -v
      have hd_pos : 0 < η₀ d := by
        dsimp only [d]
        split_ifs with hv
        · exact hv
        · have hv_lt : η₀ v < 0 := lt_of_le_of_ne (not_lt.mp hv) hv_ne
          rw [map_neg]
          linarith
      have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr fun hd0 ↦ by simp [hd0] at hd_pos
      let t : ℝ := ρ / (2 * ‖d‖)
      have ht_pos : 0 < t := div_pos hρ_pos (by positivity)
      have htd_ball : t • d ∈ Metric.ball (0 : E) ρ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc
          ρ / (2 * ‖d‖) * ‖d‖ = ρ / 2 := by field_simp
          _ < ρ := half_lt_self hρ_pos
      have h1 := hΦ_U (t • d, M + 1) (hU_int ⟨htd_ball, lt_add_one M⟩)
      rw [hΦ_decomp, hα0, zero_mul, add_zero, map_smul, smul_eq_mul] at h1
      nlinarith [mul_pos ht_pos hd_pos]
  have hΦ_V : ∀ q ∈ V, Φ q ≤ γ := by
    intro q hq
    let q₀ : E × ℝ := (0, M + 1)
    have hq₀_int : q₀ ∈ interior V := hU_int ⟨Metric.mem_ball_self hρ_pos, lt_add_one M⟩
    have hseg : ∀ n : ℕ, Φ (q + (1 / ((n : ℝ) + 2)) • (q₀ - q)) ≤ γ := by
      intro n
      have ht_mem : 1 / ((n : ℝ) + 2) ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
      exact (hΦ_U _ (hV_conv.add_smul_sub_mem_interior hq hq₀_int ht_mem)).le
    have hlim_pt : Tendsto
        (fun n : ℕ ↦ q + (1 / ((n : ℝ) + 2)) • (q₀ - q)) atTop (𝓝 q) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        exact h1.congr fun n ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf
      have hsmul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 2)) • (q₀ - q)) atTop
          (𝓝 ((0 : ℝ) • (q₀ - q))) := hinv.smul_const (q₀ - q)
      rw [zero_smul] at hsmul
      simpa using (tendsto_const_nhds (x := q)).add hsmul
    exact le_of_tendsto' (Φ.continuous.tendsto q |>.comp hlim_pt) hseg
  have hnegα_pos : 0 < -α := neg_pos.mpr hα_neg
  let η : StrongDual ℝ E := (-α)⁻¹ • η₀
  have hpair_le : ∀ u₁ ∈ Ω₁, ∀ u₂ ∈ Ω₂, η u₁ + (xStar - η) u₂ ≤ c := by
    intro u₁ hu₁ u₂ hu₂
    have hqV : (u₁ - u₂, c - xStar u₂) ∈ V := ⟨u₁, hu₁, u₂, hu₂, rfl, le_rfl⟩
    have hineq := hΦ_V _ hqV
    rw [hΦ_decomp] at hineq
    have hdiv := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hnegα_pos.le)
    have hγ_le0 : (-α)⁻¹ * γ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnegα_pos.le) hγ_nonpos
    have hlhs : (-α)⁻¹ * (η₀ (u₁ - u₂) + α * (c - xStar u₂)) =
        η u₁ + (xStar - η) u₂ - c := by
      simp only [η, smul_apply, sub_apply, map_sub, smul_eq_mul]
      field_simp [hα_neg.ne]
      ring
    linarith
  refine ⟨η, ?_⟩
  have hsup₁_le :
      supportFun (topDualPairing ℝ E).flip Ω₁ η ≤ ((c - (xStar - η) x₀ : ℝ) : EReal) :=
    (supportFun_le_iff (topDualPairing ℝ E).flip).mpr fun u₁ hu₁ ↦ by
      rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff]
      linarith [hpair_le u₁ hu₁ x₀ hx₀₂]
  have hsup₂_le :
      supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η) ≤ ((c - η x₀ : ℝ) : EReal) :=
    (supportFun_le_iff (topDualPairing ℝ E).flip).mpr fun u₂ hu₂ ↦ by
      rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff]
      linarith [hpair_le x₀ hx₀₁ u₂ hu₂]
  have hsup₁_top : supportFun (topDualPairing ℝ E).flip Ω₁ η ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup₁_le
  have hsup₂_top : supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup₂_le
  have hsup₁_bot : supportFun (topDualPairing ℝ E).flip Ω₁ η ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot (η x₀)
      (le_bot_iff.mp ((le_supportFun (topDualPairing ℝ E).flip hx₀₁ η).trans_eq hb))
  have hsup₂_bot : supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η) ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot ((xStar - η) x₀)
      (le_bot_iff.mp ((le_supportFun (topDualPairing ℝ E).flip hx₀₂ (xStar - η)).trans_eq hb))
  set s₁ : ℝ := (supportFun (topDualPairing ℝ E).flip Ω₁ η).toReal
  set s₂ : ℝ := (supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η)).toReal
  have hs₁_eq : (s₁ : EReal) = supportFun (topDualPairing ℝ E).flip Ω₁ η :=
    EReal.coe_toReal hsup₁_top hsup₁_bot
  have hs₂_eq : (s₂ : EReal) = supportFun (topDualPairing ℝ E).flip Ω₂ (xStar - η) :=
    EReal.coe_toReal hsup₂_top hsup₂_bot
  rw [← hs₁_eq, ← hs₂_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hs₁_le : s₁ ≤ c - s₂ := by
    rw [← EReal.coe_le_coe_iff, hs₁_eq]
    refine (supportFun_le_iff (topDualPairing ℝ E).flip).mpr fun u₁ hu₁ ↦ ?_
    rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff]
    have hu₂_bound : s₂ ≤ c - η u₁ := by
      rw [← EReal.coe_le_coe_iff, hs₂_eq]
      refine (supportFun_le_iff (topDualPairing ℝ E).flip).mpr fun u₂ hu₂ ↦ ?_
      rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff]
      linarith [hpair_le u₁ hu₁ u₂ hu₂]
    linarith
  linarith

/-- **Exact Closed-Sum Polarity for Intersecting Cones**: if `K₁, K₂ ⊆ E` are closed convex cones
in a real Banach space `E` and `0 ∈ interior (K₁ - K₂)`, then
`polarCone (K₁ ∩ K₂) = polarCone K₁ + polarCone K₂` (without closure). -/
theorem polarCone_inter_eq_add_of_robinson
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K₁ : Set E} (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    (hK₁0 : (0 : E) ∈ K₁) (_hK₁_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₁, c • x ∈ K₁)
    {K₂ : Set E} (hK₂_closed : IsClosed K₂) (hK₂_conv : Convex ℝ K₂)
    (hK₂0 : (0 : E) ∈ K₂) (_hK₂_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₂, c • x ∈ K₂)
    (hqual : (0 : E) ∈ interior (K₁ - K₂)) :
    polarCone (K₁ ∩ K₂) = polarCone K₁ + polarCone K₂ := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) ?_
  · obtain ⟨η, hη_le⟩ := exists_supportFun_add_le_of_robinson
      hK₁_closed hK₁_conv hK₂_closed hK₂_conv ⟨0, hK₁0, hK₂0⟩ hqual (xStar := ξ) (c := 0) hξ
    have h1_ge0 : (0 : EReal) ≤ supportFun (topDualPairing ℝ E).flip K₁ η := by
      simpa using le_supportFun (topDualPairing ℝ E).flip hK₁0 η
    have h2_ge0 : (0 : EReal) ≤ supportFun (topDualPairing ℝ E).flip K₂ (ξ - η) := by
      simpa using le_supportFun (topDualPairing ℝ E).flip hK₂0 (ξ - η)
    have h1_le0 : supportFun (topDualPairing ℝ E).flip K₁ η ≤ 0 :=
      (le_add_of_nonneg_right h2_ge0).trans hη_le
    have h2_le0 : supportFun (topDualPairing ℝ E).flip K₂ (ξ - η) ≤ 0 :=
      (le_add_of_nonneg_left h1_ge0).trans hη_le
    have hη_K₁ : η ∈ polarCone K₁ := fun x hx ↦ by
      have h := (supportFun_le_iff (topDualPairing ℝ E).flip).mp h1_le0 x hx
      rwa [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_nonpos] at h
    have hξη_K₂ : ξ - η ∈ polarCone K₂ := fun x hx ↦ by
      have h := (supportFun_le_iff (topDualPairing ℝ E).flip).mp h2_le0 x hx
      rwa [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_nonpos] at h
    exact ⟨η, hη_K₁, ξ - η, hξη_K₂, add_sub_cancel η ξ⟩
  · rintro _ ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ x ⟨hx₁, hx₂⟩
    exact add_nonpos (hξ₁ x hx₁) (hξ₂ x hx₂)

/-- **Support Function Infimal Convolution under Qualification**: for closed convex subsets
`Ω₁, Ω₂ ⊆ E` of a real Banach space `E` satisfying either `(interior Ω₁ ∩ Ω₂).Nonempty` or
`0 ∈ interior (Ω₁ - Ω₂) ∧ Bornology.IsBounded Ω₂`, for every `xStar : StrongDual ℝ E`,
`supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar =
  infConv (supportFun (topDualPairing ℝ E).flip Ω₁)
    (supportFun (topDualPairing ℝ E).flip Ω₂) xStar`. -/
theorem supportFun_inter_eq_infConv_strongDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω₁ Ω₂ : Set E} (hΩ₁_closed : IsClosed Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_closed : IsClosed Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (hqual : (interior Ω₁ ∩ Ω₂).Nonempty ∨
      ((0 : E) ∈ interior (Ω₁ - Ω₂) ∧ Bornology.IsBounded Ω₂))
    (xStar : StrongDual ℝ E) :
    supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar =
      infConv (supportFun (topDualPairing ℝ E).flip Ω₁)
        (supportFun (topDualPairing ℝ E).flip Ω₂) xStar := by
  rcases hqual with ⟨x₀, hx₀_int, hx₀₂⟩ | ⟨h0_int, hΩ₂_bdd⟩
  · have hqual_fr : ∃ z₀ : E, charIndicator Ω₂ z₀ ≠ ⊤ ∧ charIndicator Ω₁ z₀ ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, charIndicator Ω₁ w ≤ (M : EReal) := by
      refine ⟨x₀, by simp [hx₀₂], by simp [interior_subset hx₀_int], 0, ?_⟩
      filter_upwards [isOpen_interior.mem_nhds hx₀_int] with w hw
      simp [interior_subset hw]
    have hfr := TauCeti.fenchelConjugate_add_eq_infimalConv
      (convex_epigraph_charIndicator_iff.mpr hΩ₂_conv)
      (convex_epigraph_charIndicator_iff.mpr hΩ₁_conv)
      (charIndicator_ne_bot Ω₂) (charIndicator_ne_bot Ω₁) hqual_fr
    have hval := congrFun hfr xStar
    rw [← charIndicator_inter Ω₂ Ω₁, Set.inter_comm,
      fenchelConjugate_charIndicator, fenchelConjugate_charIndicator,
      fenchelConjugate_charIndicator, infimalConv_eq_infConv, infConv_comm] at hval
    exact hval
  · obtain ⟨x₁, hx₁, x₂, hx₂, h0_eq⟩ := Set.mem_sub.mp (interior_subset h0_int)
    have hx₁_eq : x₁ = x₂ := sub_eq_zero.mp h0_eq
    subst hx₁_eq
    have hinter_ne : (Ω₁ ∩ Ω₂).Nonempty := ⟨x₁, hx₁, hx₂⟩
    have hle : supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar ≤
        infConv (supportFun (topDualPairing ℝ E).flip Ω₁)
          (supportFun (topDualPairing ℝ E).flip Ω₂) xStar := by
      have h := TauCeti.fenchelConjugate_add_le_infimalConv (topDualPairing ℝ E).flip
        (charIndicator_ne_bot Ω₁) (charIndicator_ne_bot Ω₂)
        ⟨x₁, by simp [hx₁], by simp [hx₂]⟩ xStar
      rwa [← charIndicator_inter Ω₁ Ω₂, fenchelConjugate_charIndicator,
        fenchelConjugate_charIndicator, fenchelConjugate_charIndicator,
        infimalConv_eq_infConv] at h
    rcases eq_or_ne (supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar) ⊤ with htop | hne_top
    · exact le_antisymm hle (htop ▸ le_top)
    · have hmem_inter : x₁ ∈ Ω₁ ∩ Ω₂ := ⟨hx₁, hx₂⟩
      have hne_bot : supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar ≠ ⊥ := fun hb ↦
        EReal.coe_ne_bot (xStar x₁)
          (le_bot_iff.mp
            ((le_supportFun (topDualPairing ℝ E).flip hmem_inter xStar).trans_eq hb))
      set c : ℝ := (supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar).toReal
      have hc_eq : (c : EReal) = supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar :=
        EReal.coe_toReal hne_top hne_bot
      have hc_bound : ∀ x ∈ Ω₁ ∩ Ω₂, xStar x ≤ c := fun x hx ↦ by
        have h := (le_supportFun (topDualPairing ℝ E).flip hx xStar).trans_eq hc_eq.symm
        rw [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff] at h
        exact h
      obtain ⟨η, hη_le⟩ := exists_supportFun_add_le_of_robinson
        hΩ₁_closed hΩ₁_conv hΩ₂_closed hΩ₂_conv hinter_ne h0_int hc_bound
      have hge : infConv (supportFun (topDualPairing ℝ E).flip Ω₁)
          (supportFun (topDualPairing ℝ E).flip Ω₂) xStar ≤
          supportFun (topDualPairing ℝ E).flip (Ω₁ ∩ Ω₂) xStar := by
        rw [← hc_eq]
        exact (infConv_le_add _ _ xStar η).trans hη_le
      exact le_antisymm hle hge

end PolarConeCalculus

/-! ### Fréchet Upper Subdifferential -/

section FrechetUpperSubdiff

/-- The Fréchet (regular) upper subdifferential `∂⁺φ(x₀) ⊆ StrongDual ℝ E` of an extended-real
function `φ : E → EReal` at `x₀ : E`, defined by `∂⁺φ(x₀) := -∂(-φ)(x₀)`. -/
def frechetUpperSubdiff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x₀ : E) : Set (StrongDual ℝ E) :=
  {ξ | -ξ ∈ frechetSubdiff (-φ) x₀}

/-- Definitional unfolding of `VariationalAnalysis.frechetUpperSubdiff`. -/
theorem frechetUpperSubdiff_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (x₀ : E) :
    frechetUpperSubdiff φ x₀ = {ξ : StrongDual ℝ E | -ξ ∈ frechetSubdiff (-φ) x₀} := (rfl)

/-- Membership characterization for `VariationalAnalysis.frechetUpperSubdiff`. -/
@[simp, grind =]
theorem mem_frechetUpperSubdiff_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x₀ : E} {ξ : StrongDual ℝ E} :
    ξ ∈ frechetUpperSubdiff φ x₀ ↔ -ξ ∈ frechetSubdiff (-φ) x₀ := Iff.rfl

/-- Characterization of `frechetUpperSubdiff` for a coerced real function `f : E → ℝ`:
`ξ ∈ frechetUpperSubdiff (fun x ↦ (f x : EReal)) x₀` iff for every `ε > 0`,
`f y ≤ f x₀ + ξ (y - x₀) + ε * ‖y - x₀‖` eventually near `x₀`. -/
theorem mem_frechetUpperSubdiff_coe_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} {ξ : StrongDual ℝ E} :
    ξ ∈ frechetUpperSubdiff (fun x ↦ (f x : EReal)) x₀ ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x₀, f y ≤ f x₀ + ξ (y - x₀) + ε * ‖y - x₀‖ := by
  rw [mem_frechetUpperSubdiff_iff]
  have hneg : -(fun x : E ↦ (f x : EReal)) = fun x : E ↦ ((-f x : ℝ) : EReal) := by
    ext x
    simp
  rw [hneg, mem_frechetSubdiff_coe_iff]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun y ↦ ?_)
  simp only [neg_apply]
  constructor <;> intro h <;> linarith

/-- **Fréchet Differentiable Majorant Characterization of `frechetUpperSubdiff`**: if `f : E → ℝ`
and `ξ ∈ frechetUpperSubdiff (fun x ↦ (f x : EReal)) x₀`, then there exists `g : E → ℝ` satisfying
`g x₀ = f x₀`, `∀ x, f x ≤ g x`, and `HasFDerivAt g ξ x₀`. -/
theorem exists_hasFDerivAt_ge_of_mem_frechetUpperSubdiff
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ frechetUpperSubdiff (fun x ↦ (f x : EReal)) x₀) :
    ∃ g : E → ℝ, g x₀ = f x₀ ∧ (∀ x, f x ≤ g x) ∧ HasFDerivAt g ξ x₀ := by
  let g : E → ℝ := fun x ↦ max (f x) (f x₀ + ξ (x - x₀))
  have hg0 : g x₀ = f x₀ := by simp [g]
  refine ⟨g, hg0, fun x ↦ le_max_left _ _, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  filter_upwards [(mem_frechetUpperSubdiff_coe_iff.mp hξ) ε hε] with y hy
  have hlo : 0 ≤ g y - f x₀ - ξ (y - x₀) := by
    have h2 : f x₀ + ξ (y - x₀) ≤ g y := le_max_right _ _
    linarith
  have hhi : g y - f x₀ - ξ (y - x₀) ≤ ε * ‖y - x₀‖ := by
    have hmax : g y ≤ f x₀ + ξ (y - x₀) + ε * ‖y - x₀‖ :=
      max_le hy (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _)))
    linarith
  rw [hg0, Real.norm_of_nonneg hlo]
  exact hhi

end FrechetUpperSubdiff

/-! ### Part 3: Nontrivial Witnesses on `ℝ` -/

section Witnesses

/-- Nontrivial witness for `robinsonUrsescu_open_image` on `ℝ`: the closed convex multifunction
`F x := Set.Ici (x - 1)` satisfies `0 ∈ SetValuedMap.inv F 0`,
`0 ∈ interior (SetValuedMap.image F Set.univ)`, and
`SetValuedMap.image F (Metric.closedBall 0 R) ∈ 𝓝 0` for every `R > 0`. -/
theorem robinsonUrsescu_open_image_witness_real {R : ℝ} (hR : 0 < R) :
    SetValuedMap.image (fun x : ℝ ↦ Set.Ici (x - 1)) (Metric.closedBall 0 R) ∈ 𝓝 (0 : ℝ) := by
  let F : ℝ → Set ℝ := fun x ↦ Set.Ici (x - 1)
  have hgraph : SetValuedMap.graph F = {p : ℝ × ℝ | p.1 - p.2 ≤ 1} := by
    rw [SetValuedMap.graph_def]
    ext ⟨x, y⟩
    simp only [F, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  have hclosed : IsClosed (SetValuedMap.graph F) := by
    rw [hgraph]
    exact isClosed_le (continuous_fst.sub continuous_snd) continuous_const
  have hconv : Convex ℝ (SetValuedMap.graph F) := by
    rw [hgraph]
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    nlinarith
  have h0_inv : (0 : ℝ) ∈ SetValuedMap.inv F 0 := by
    simp [F, SetValuedMap.mem_inv_iff]
  have huniv : SetValuedMap.image F Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ SetValuedMap.mem_image_iff.mpr ⟨y + 1, mem_univ _, ?_⟩
    simp [F]
  have h0_int : (0 : ℝ) ∈ interior (SetValuedMap.image F Set.univ) := by
    rw [huniv, interior_univ]
    exact mem_univ 0
  exact robinsonUrsescu_open_image hclosed hconv h0_inv h0_int hR

/-- Nontrivial witness for `frechetUpperSubdiff` and
`exists_hasFDerivAt_ge_of_mem_frechetUpperSubdiff` on `ℝ`: `0` belongs to `frechetUpperSubdiff` of
`t ↦ (-|t| : EReal)` at `0` (while `t ↦ -|t|` is nondifferentiable at `0`), and admits a Fréchet
differentiable global majorant matching at `0`. -/
theorem zero_mem_frechetUpperSubdiff_neg_abs_zero :
    (0 : StrongDual ℝ ℝ) ∈ frechetUpperSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 ∧
      ∃ g : ℝ → ℝ, g 0 = -|(0 : ℝ)| ∧ (∀ t : ℝ, -|t| ≤ g t) ∧
        HasFDerivAt g (0 : StrongDual ℝ ℝ) 0 := by
  have hmem : (0 : StrongDual ℝ ℝ) ∈
      frechetUpperSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 := by
    rw [mem_frechetUpperSubdiff_coe_iff]
    intro ε hε
    refine Eventually.of_forall fun y ↦ ?_
    simp only [abs_zero, neg_zero, sub_zero, zero_apply, add_zero]
    linarith [abs_nonneg y, mul_nonneg hε.le (norm_nonneg y)]
  exact ⟨hmem, exists_hasFDerivAt_ge_of_mem_frechetUpperSubdiff hmem⟩

end Witnesses

end VariationalAnalysis
