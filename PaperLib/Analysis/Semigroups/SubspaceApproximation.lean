module

public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Constructions
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Subspace Trotter–Kato Approximation and Regularity Space Identification

This module generalizes Trotter–Kato resolvent approximation
(`PaperLib.Analysis.Semigroups.Approximation`) to convergence on a closed subspace (the
*regularity space*) $Y \le X$ of a real Banach space $X$:

1. **Subspace forward Trotter–Kato approximation**:
   Under a uniform growth bound $(\omega, M)$, strong resolvent convergence
   $R(\mu_0, A_i) y \to R(\mu_0, A_S) y$ in $X$ on a closed subspace $Y \le X$ at a single
   $\mu_0 > \omega$ along an arbitrary filter $l$ implies uniform convergence
   $T_i(t) y \to S(t) y$ on $[0, r]$, on every compact $K \subseteq [0, \infty)$, and pointwise at
   every $t \in \mathbb{R}_{\ge 0}$.
2. **Regularity space identification**:
   If $R : X \to X$ maps into $Y$ and restricts on $Y$ to $R(\mu_0, A_S)$ ($\mu_0 \in \rho(A_S)$),
   then $\overline{\mathrm{ran}(R)} = Y$. Conversely, along a countably generated nontrivial filter
   $l$, if $R(\mu, A_i) x$ converges into $Y$ for all $\mu > \max(\omega, 0)$ and
   $T_i(t) x \to u(t)$ for all $t \ge 0$ for some continuous $u : \mathbb{R} \to X$ with
   $u(0) = x$, then $x \in Y$. Together, these identify $Y$ as the exact subspace of initial data
   admitting a continuous limit orbit starting at $x$.
3. **Nontrivial sharpness witness**:
   On $\mathbb{R} \times \mathbb{R}$ with $Y = \ker(\mathrm{snd})$, the contraction semigroups
   $T_n(t)(x, y) = (e^{-t} x, e^{-(n+1) t} y)$ have resolvents converging everywhere to
   $R_\mu(x, y) = ((\mu + 1)^{-1} x, 0)$ with $\overline{\mathrm{ran}(R_\mu)} = Y$, converge
   uniformly on $[0, r]$ for $y \in Y$, and fail to converge pointwise to any continuous curve
   starting at $(0, 1) \notin Y$.

## Main declarations

* `StronglyContinuousSemigroup.tendstoUniformlyOn_realOperator_subspace_of_tendsto_resolvent`,
  `StronglyContinuousSemigroup.tendstoUniformlyOn_realOperator_subspace_of_isCompact`,
  `StronglyContinuousSemigroup.tendsto_subspace_of_tendsto_resolvent`
  (in `TauCeti.Semigroups`): forward subspace Trotter–Kato convergence on `Y ≤ X`.
* `Semigroups.closure_range_eq_of_mapsTo_of_eq_resolvent`,
  `Semigroups.mem_subspace_of_tendstoUniformlyOn_realOperator`,
  `Semigroups.mem_subspace_iff_exists_continuous_tendsto`:
  regularity-space identification, converse membership, and exact characterization.
* `Semigroups.exists_subspace_trotter_kato_witness`:
  concrete non-vacuity and sharpness witness on `ℝ × ℝ`.

## References

* Adam Bobrowski, Elżbieta Ratajczyk, *From snapping out Brownian motions to Walsh's spider
  processes on star-like graphs*, arXiv:2406.16800 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.Semigroups

/-! ### Private heterogeneous convergence and orbit-derivative helpers -/

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem tendstoUniformlyOn_apply_of_dense_map {ι Z : Type*} {p : Filter ι} {D : Set E}
    (hD : Dense D) {f : ι → Z → E →L[ℝ] F} {g : Z → E →L[ℝ] F} {s : Set Z} {C : ℝ}
    (hf : ∀ᶠ i in p, ∀ z ∈ s, ‖f i z‖ ≤ C) (hg : ∀ z ∈ s, ‖g z‖ ≤ C)
    (hconv : ∀ y ∈ D, TendstoUniformlyOn (fun i z ↦ f i z y) (fun z ↦ g z y) p s) (x : E) :
    TendstoUniformlyOn (fun i z ↦ f i z x) (fun z ↦ g z x) p s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let B : ℝ := 2 * |C| + 1
  obtain ⟨y, hyD, hxy⟩ := hD.exists_dist_lt x (div_pos hε (by positivity : 0 < 2 * B))
  rw [lt_div_iff₀ (by positivity), dist_eq_norm] at hxy
  filter_upwards [hf, (Metric.tendstoUniformlyOn_iff.mp (hconv y hyD)) (ε / 2) (half_pos hε)]
    with i hfi hiy z hz
  have hmid : ‖f i z y - g z y‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hiy z hz
  rw [dist_eq_norm, norm_sub_rev]
  have hstep := ContinuousLinearMap.norm_sub_apply_le_of_norm_le
    ((hfi z hz).trans (le_abs_self C)) ((hg z hz).trans (le_abs_self C)) x y
  nlinarith [norm_nonneg (x - y)]

private theorem tendstoUniformlyOn_apply_of_isCompact_map {ι : Type*} {p : Filter ι}
    {L : ι → E →L[ℝ] F} {L₀ : E →L[ℝ] F} {K : Set E} {C : ℝ}
    (hL : ∀ᶠ i in p, ‖L i‖ ≤ C) (hK : IsCompact K)
    (hpt : ∀ y ∈ K, Tendsto (fun i ↦ L i y) p (𝓝 (L₀ y))) :
    TendstoUniformlyOn (fun i y ↦ L i y) (fun y ↦ L₀ y) p K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let B : ℝ := |C| + ‖L₀‖ + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := ε / (2 * B)
  obtain ⟨S₀, hS₀K, hS₀fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (by positivity : 0 < δ)))
  have hS₀conv : ∀ᶠ i in p, ∀ y ∈ S₀, ‖L i y - L₀ y‖ < ε / 2 :=
    (eventually_all_finite hS₀fin).mpr fun y hy ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (hpt y (hS₀K hy)) (ε / 2) (half_pos hε)] with i hi
      simpa [dist_eq_norm] using hi
  filter_upwards [hL, hS₀conv] with i hi hS₀i x hx
  obtain ⟨y, hyS₀, hxy⟩ := mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  rw [dist_eq_norm, norm_sub_rev]
  have hstep := ContinuousLinearMap.norm_sub_apply_le_of_norm_le
    (T := L i) (S := L₀) (hi.trans (le_abs_self C)) le_rfl x y
  have hBδ : B * δ = ε / 2 := by dsimp only [δ]; field_simp
  nlinarith [norm_nonneg (x - y), hS₀i y hyS₀]

private theorem hasDerivWithinAt_apply_realOperator_of_tendsto_map
    (S : StronglyContinuousSemigroup E) (G : ℝ → E →L[ℝ] F) (x : E) {s : ℝ} (hs : 0 ≤ s)
    {b c : F}
    (hquot : Tendsto (fun u : ℝ ↦
      G u ((u - s)⁻¹ • (S.realOperator (u - s) (S.realOperator s x) - S.realOperator s x)))
      (𝓝[>] s) (𝓝 b))
    (hslope : HasDerivWithinAt (fun v : ℝ ↦ G v (S.realOperator s x)) c (Ici s) s) :
    HasDerivWithinAt (fun u : ℝ ↦ G u (S.realOperator u x)) (b + c) (Ici s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hslope ⊢
  refine (hquot.add hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hSu : S.realOperator u x = S.realOperator (u - s) (S.realOperator s x) := by
    rw [← S.realOperator_add_apply (u - s) s (sub_nonneg.mpr hu.le) hs, sub_add_cancel]
  simp only [slope_def_module, hSu, map_smul, map_sub, smul_sub]; abel

private theorem exists_resolvent_resolvent_eq_of_mem_domainPow_two
    (S : StronglyContinuousSemigroup E) {mu₀ : ℝ}
    (hres : mu₀ ∈ LinearPMap.continuousResolventSet S.generator) {x : E}
    (hx : x ∈ S.generator.domainPow 2) :
    ∃ z : E, LinearPMap.resolvent S.generator mu₀
      (LinearPMap.resolvent S.generator mu₀ z) = x := by
  obtain ⟨hx1, hAx⟩ := LinearPMap.mem_domainPow_succ.mp hx
  rw [LinearPMap.domainPow_one] at hAx
  have hy : mu₀ • x - S.generator ⟨x, hx1⟩ ∈ S.generator.domain :=
    sub_mem (Submodule.smul_mem _ mu₀ hx1) hAx
  exact ⟨mu₀ • (mu₀ • x - S.generator ⟨x, hx1⟩) - S.generator ⟨_, hy⟩, by
    rw [LinearPMap.resolvent_smul_sub_apply hres ⟨_, hy⟩,
      LinearPMap.resolvent_smul_sub_apply hres ⟨x, hx1⟩]⟩

end Helpers

/-! ### Subspace forward Trotter–Kato approximation -/

section SubspaceTrotterKato

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

private theorem hasDerivWithinAt_kato_interpolate_subspace {Y : Submodule ℝ X}
    (S : StronglyContinuousSemigroup Y) (hY : IsClosed (Y : Set X))
    (Ti : StronglyContinuousSemigroup X) {ω M mu₀ t s : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbTi : Ti.HasGrowthBound ω M) (hmu₀ : ω < mu₀)
    (hs0 : 0 ≤ s) (hst : s < t) (z : Y) :
    HasDerivWithinAt
      (fun u : ℝ ↦ Ti.realOperator (t - u)
        (LinearPMap.resolvent Ti.generator mu₀
          ((S.realOperator u (LinearPMap.resolvent S.generator mu₀ z) : Y) : X)))
      (Ti.realOperator (t - s)
        (((LinearPMap.resolvent S.generator mu₀ (S.realOperator s z) : Y) : X) -
          LinearPMap.resolvent Ti.generator mu₀ ((S.realOperator s z : Y) : X)))
      (Ici s) s := by
  have : CompleteSpace Y := hY.completeSpace_coe
  have hresS := S.mem_continuousResolventSet_generator hbS hmu₀
  have hresTi := Ti.mem_continuousResolventSet_generator hbTi hmu₀
  let R : Y →L[ℝ] Y := LinearPMap.resolvent S.generator mu₀
  let Ri : X →L[ℝ] X := LinearPMap.resolvent Ti.generator mu₀
  let y : Y := R z
  have hy : y ∈ S.domain := S.generator_domain ▸ LinearPMap.resolvent_mem_domain hresS z
  let ys : Y := S.realOperator s y
  have hys : ys ∈ S.domain := S.realOperator_mem_domain hy
  have hys_gen : ys ∈ S.generator.domain := S.generator_domain.symm ▸ hys
  let w : X := Ri (ys : X)
  have hw : w ∈ Ti.domain := Ti.generator_domain ▸ LinearPMap.resolvent_mem_domain hresTi (ys : X)
  have houter : HasDerivAt (fun u : ℝ ↦ Ti.realOperator (t - u) w)
      (-(Ti.realOperator (t - s) (mu₀ • w - (ys : X)))) s := by
    have hpsi := (Ti.realOperator_hasDerivWithinAt_Ici ⟨w, hw⟩ (sub_pos.mpr hst).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hst))
    rw [Ti.realOperator_generator_map ⟨w, hw⟩, LinearPMap.apply_resolvent hresTi (ys : X)] at hpsi
    exact HasDerivAt.comp_const_sub t s hpsi
  let a : Y := S.generator ⟨ys, hys_gen⟩
  have hquot : Tendsto
      (fun u : ℝ ↦ (((Ti.realOperator (t - u)).comp Ri).comp Y.subtypeL)
        ((u - s)⁻¹ • (S.realOperator (u - s) ys - ys)))
      (𝓝[>] s) (𝓝 (Ti.realOperator (t - s) (Ri (a : X)))) :=
    Ti.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds)
      (((Ri.comp Y.subtypeL).continuous.tendsto a).comp
        (S.generator_tendsto_comp_sub_const ⟨ys, hys⟩ s))
  refine (hasDerivWithinAt_apply_realOperator_of_tendsto_map S
    (fun u ↦ ((Ti.realOperator (t - u)).comp Ri).comp Y.subtypeL) y hs0 hquot
    houter.hasDerivWithinAt).congr_deriv ?_
  have ha_eq : a = mu₀ • ys - S.realOperator s z := by
    change S.generator ⟨S.realOperator s y, hys_gen⟩ = _
    rw [S.realOperator_generator_map ⟨y, hy⟩, LinearPMap.apply_resolvent hresS z, map_sub, map_smul]
  have hRia : Ri (a : X) = mu₀ • w - Ri ((S.realOperator s z : Y) : X) := by
    rw [ha_eq, AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul]
  rw [hRia, ← sub_eq_add_neg, ← map_sub]; congr 1
  rw [show ys = R (S.realOperator s z) from
    DFunLike.congr_fun (S.commute_realOperator_resolvent hresS s).eq z]
  dsimp only [R, Ri]; abel

private theorem tendstoUniformlyOn_realOperator_subspace_resolvent_sq
    {ι : Type*} {l : Filter ι} {Y : Submodule ℝ X}
    (S : StronglyContinuousSemigroup Y) (hY : IsClosed (Y : Set X))
    {T : ι → StronglyContinuousSemigroup X} {ω M mu₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbT : ∀ i, (T i).HasGrowthBound ω M) (hmu₀ : ω < mu₀)
    (hres : ∀ y : Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu₀ (y : X)) l
      (𝓝 ((LinearPMap.resolvent S.generator mu₀ y : Y) : X)))
    (z : Y) (r : ℝ) (hr : 0 ≤ r) :
    TendstoUniformlyOn
      (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t
        ((LinearPMap.resolvent S.generator mu₀ (LinearPMap.resolvent S.generator mu₀ z) : Y) : X))
      (fun t : ℝ ↦ ((S.realOperator t
        (LinearPMap.resolvent S.generator mu₀ (LinearPMap.resolvent S.generator mu₀ z)) : Y) : X))
      l (Icc 0 r) := by
  have : CompleteSpace Y := hY.completeSpace_coe
  let R : Y →L[ℝ] Y := LinearPMap.resolvent S.generator mu₀
  let Ri : ι → X →L[ℝ] X := fun i ↦ LinearPMap.resolvent (T i).generator mu₀
  let Li : ι → Y →L[ℝ] X := fun i ↦ (Ri i).comp Y.subtypeL
  let L₀ : Y →L[ℝ] X := Y.subtypeL.comp R
  let y : Y := R z
  let BT : ℝ := M * Real.exp (max ω 0 * r)
  have hBT_pos : 0 < BT := mul_pos (zero_lt_one.trans_le hbS.one_le) (Real.exp_pos _)
  have hLi_bound : ∀ᶠ i in l, ‖Li i‖ ≤ M / (mu₀ - ω) :=
    Eventually.of_forall fun i ↦ ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (zero_le_one.trans (hbT i).one_le) (sub_pos.mpr hmu₀).le) fun u ↦
        ((Ri i).le_opNorm (u : X)).trans (mul_le_mul_of_nonneg_right
          ((T i).norm_generator_resolvent_le (hbT i) hmu₀) (norm_nonneg u))
  have hunif_z := tendstoUniformlyOn_apply_of_isCompact_map (L₀ := L₀) hLi_bound
    ((isCompact_Icc (a := (0 : ℝ)) (b := r)).image (S.continuous_realOperator_apply z))
    (fun w _ ↦ hres w)
  have hunif_y := tendstoUniformlyOn_apply_of_isCompact_map (L₀ := L₀) hLi_bound
    ((isCompact_Icc (a := (0 : ℝ)) (b := r)).image (S.continuous_realOperator_apply y))
    (fun w _ ↦ hres w)
  have hresS := S.mem_continuousResolventSet_generator hbS hmu₀
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let η₁ : ℝ := ε / (3 * BT)
  let η₂ : ℝ := ε / (3 * (BT * r + 1))
  have hBT1 : 0 < BT * r + 1 := by nlinarith [mul_nonneg hBT_pos.le hr]
  have hη₂ : 0 < η₂ := div_pos hε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hres y) η₁ (div_pos hε (by positivity)),
    (Metric.tendstoUniformlyOn_iff.mp hunif_z) η₂ hη₂,
    (Metric.tendstoUniformlyOn_iff.mp hunif_y) (ε / 3) (by positivity)] with i hi1 hi2 hi3 t ht
  have hterm1 : ‖(T i).realOperator t ((R y : Y) : X) - (T i).realOperator t (Ri i (y : X))‖ <
      ε / 3 := by
    rw [← map_sub]
    have hiy : ‖((R y : Y) : X) - Ri i (y : X)‖ < η₁ := by
      simpa [dist_eq_norm, norm_sub_rev, R, Ri] using hi1
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hbT i).norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hiy hBT_pos).trans_eq (by dsimp only [η₁]; field_simp))
  let ψ : ℝ → X := fun u ↦ (T i).realOperator (t - u) (Ri i ((S.realOperator u y : Y) : X))
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    (T i).continuousOn_realOperator_apply (continuous_sub_left t).continuousOn
      ((Li i).continuous.comp (S.continuous_realOperator_apply y)).continuousOn
  have hψ'_bound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖(T i).realOperator (t - s)
        (((R (S.realOperator s z) : Y) : X) - Ri i ((S.realOperator s z : Y) : X))‖ ≤
        BT * η₂ := fun s hs ↦ by
    have hTi_s : ‖(T i).realOperator (t - s)‖ ≤ BT :=
      (hbT i).norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2.le) (by linarith [hs.1, ht.2])
    have hiz : ‖((R (S.realOperator s z) : Y) : X) - Ri i ((S.realOperator s z : Y) : X)‖ < η₂ := by
      simpa [dist_eq_norm, norm_sub_rev, Li, L₀, R, Ri] using
        hi2 (S.realOperator s z) ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, rfl⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hTi_s hiz.le (norm_nonneg _) hBT_pos.le)
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hψ_cont
    (fun s hs ↦ S.hasDerivWithinAt_kato_interpolate_subspace hY (T i) hbS (hbT i) hmu₀ hs.1 hs.2 z)
    hψ'_bound t (right_mem_Icc.mpr ht.1)
  simp only [ψ, sub_self, sub_zero, (T i).realOperator_zero_apply, S.realOperator_zero_apply]
    at hmvt
  have hterm2 :
      ‖(T i).realOperator t (Ri i (y : X)) - Ri i ((S.realOperator t y : Y) : X)‖ < ε / 3 := by
    rw [norm_sub_rev]
    calc ‖Ri i ((S.realOperator t y : Y) : X) - (T i).realOperator t (Ri i (y : X))‖
        ≤ (BT * t) * η₂ := hmvt.trans_eq (by ring)
      _ ≤ (BT * r) * η₂ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht.2 hBT_pos.le) hη₂.le
      _ < (BT * r + 1) * η₂ := mul_lt_mul_of_pos_right (lt_add_one _) hη₂
      _ = ε / 3 := by dsimp only [η₂]; field_simp
  have hterm3 :
      ‖Ri i ((S.realOperator t y : Y) : X) - ((S.realOperator t (R y) : Y) : X)‖ < ε / 3 := by
    rw [show S.realOperator t (R y) = R (S.realOperator t y) from
      DFunLike.congr_fun (S.commute_realOperator_resolvent hresS t).eq y]
    simpa [dist_eq_norm, norm_sub_rev, Li, L₀, R, Ri] using hi3 (S.realOperator t y) ⟨t, ht, rfl⟩
  rw [dist_eq_norm, norm_sub_rev]
  have htri := (norm_sub_le_norm_sub_add_norm_sub
    ((T i).realOperator t ((R y : Y) : X)) (Ri i ((S.realOperator t y : Y) : X))
    ((S.realOperator t (R y) : Y) : X)).trans (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
      ((T i).realOperator t (Ri i (y : X))) _) le_rfl)
  linarith

/-- **Subspace Forward Trotter–Kato Approximation Theorem** (arbitrary filter `l`, with no
countability assumption): if `S` is a $C_0$-semigroup on a closed subspace `Y ≤ X` and `T i` are
$C_0$-semigroups on `X` sharing a uniform growth bound `(ω, M)`, and the resolvents
`R(mu₀, (T i).generator) y` converge in `X` to `R(mu₀, S.generator) y` along `l` for every `y : Y`
at a single spectral point `mu₀ > ω`, then `(T i).realOperator t y` converges to
`S.realOperator t y` in `X` uniformly for `t ∈ Set.Icc 0 r` along `l` for every `y : Y` and
`r : ℝ`. -/
theorem tendstoUniformlyOn_realOperator_subspace_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Y : Submodule ℝ X}
    (S : StronglyContinuousSemigroup Y) (hY : IsClosed (Y : Set X))
    {T : ι → StronglyContinuousSemigroup X} {ω M mu₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbT : ∀ i, (T i).HasGrowthBound ω M) (hmu₀ : ω < mu₀)
    (hres : ∀ y : Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu₀ (y : X)) l
      (𝓝 ((LinearPMap.resolvent S.generator mu₀ y : Y) : X)))
    (y : Y) (r : ℝ) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t (y : X))
      (fun t : ℝ ↦ ((S.realOperator t y : Y) : X)) l (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Icc_eq_empty (not_le.mpr hr)]; exact tendstoUniformlyOn_empty
  have : CompleteSpace Y := hY.completeSpace_coe
  let C : ℝ := M * Real.exp (max ω 0 * r)
  have hC_nn : 0 ≤ C := mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _)
  refine tendstoUniformlyOn_apply_of_dense_map
    (f := fun i t ↦ ((T i).realOperator t).comp Y.subtypeL)
    (g := fun t ↦ Y.subtypeL.comp (S.realOperator t))
    (S.dense_domainPow 2) (s := Icc (0 : ℝ) r) (C := C) ?_ ?_ (fun w hw ↦ ?_) y
  · exact Eventually.of_forall fun i t ht ↦ ContinuousLinearMap.opNorm_le_bound _ hC_nn fun u ↦
      (((T i).realOperator t).le_opNorm (u : X)).trans (mul_le_mul_of_nonneg_right
        ((hbT i).norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2) (norm_nonneg u))
  · exact fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ hC_nn fun u ↦
      ((S.realOperator t).le_opNorm u).trans (mul_le_mul_of_nonneg_right
        (hbS.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2) (norm_nonneg u))
  · obtain ⟨z, rfl⟩ := exists_resolvent_resolvent_eq_of_mem_domainPow_two S
      (S.mem_continuousResolventSet_generator hbS hmu₀) hw
    exact S.tendstoUniformlyOn_realOperator_subspace_resolvent_sq hY hbS hbT hmu₀ hres z r hr

/-- **Compact-set subspace forward Trotter–Kato theorem**: if `S` on a closed subspace `Y ≤ X` and
`T i` on `X` share a uniform growth bound `(ω, M)` and `R(mu₀, (T i).generator) y` converges in `X`
to `R(mu₀, S.generator) y` along an arbitrary filter `l` for every `y : Y` at a single `mu₀ > ω`,
then `(T i).realOperator t y` converges to `S.realOperator t y` uniformly on every compact subset
`K ⊆ Set.Ici (0 : ℝ)`. -/
theorem tendstoUniformlyOn_realOperator_subspace_of_isCompact
    {ι : Type*} {l : Filter ι} {Y : Submodule ℝ X}
    (S : StronglyContinuousSemigroup Y) (hY : IsClosed (Y : Set X))
    {T : ι → StronglyContinuousSemigroup X} {ω M mu₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbT : ∀ i, (T i).HasGrowthBound ω M) (hmu₀ : ω < mu₀)
    (hres : ∀ y : Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu₀ (y : X)) l
      (𝓝 ((LinearPMap.resolvent S.generator mu₀ y : Y) : X)))
    (y : Y) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Ici (0 : ℝ)) :
    TendstoUniformlyOn (fun (i : ι) (t : ℝ) ↦ (T i).realOperator t (y : X))
      (fun t : ℝ ↦ ((S.realOperator t y : Y) : X)) l K := by
  obtain ⟨r, hr⟩ := hK.bddAbove
  exact (S.tendstoUniformlyOn_realOperator_subspace_of_tendsto_resolvent hY hbS hbT hmu₀ hres y r)
    |>.mono fun t ht ↦ ⟨hK0 ht, hr ht⟩

/-- Pointwise strong semigroup convergence on a closed subspace `Y ≤ X` deduced from single-point
strong resolvent convergence on `Y` along an arbitrary filter `l`. -/
theorem tendsto_subspace_of_tendsto_resolvent
    {ι : Type*} {l : Filter ι} {Y : Submodule ℝ X}
    (S : StronglyContinuousSemigroup Y) (hY : IsClosed (Y : Set X))
    {T : ι → StronglyContinuousSemigroup X} {ω M mu₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbT : ∀ i, (T i).HasGrowthBound ω M) (hmu₀ : ω < mu₀)
    (hres : ∀ y : Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu₀ (y : X)) l
      (𝓝 ((LinearPMap.resolvent S.generator mu₀ y : Y) : X)))
    (t : ℝ≥0) (y : Y) :
    Tendsto (fun i ↦ T i t (y : X)) l (𝓝 ((S t y : Y) : X)) := by
  simpa only [realOperator_coe] using
    (S.tendstoUniformlyOn_realOperator_subspace_of_tendsto_resolvent hY hbS hbT hmu₀ hres y
      (t : ℝ)).tendsto_at (right_mem_Icc.mpr t.coe_nonneg)

end StronglyContinuousSemigroup

end SubspaceTrotterKato

end TauCeti.Semigroups

namespace Semigroups

open TauCeti.Semigroups

/-! ### Regularity space identification -/

section RegularitySpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Regularity space identification via the range of the limit resolvent**: if `Y ≤ X` is a
closed subspace, `S` is a $C_0$-semigroup on `Y` with
`mu₀ ∈ LinearPMap.continuousResolventSet S.generator`, and `R : X → X` maps all of `X` into `Y`
while agreeing on `Y` with `R(mu₀, S.generator)`, then `closure (Set.range R) = (Y : Set X)`. -/
theorem closure_range_eq_of_mapsTo_of_eq_resolvent {Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) (S : StronglyContinuousSemigroup Y)
    {R : X → X} {mu₀ : ℝ} (hmu₀ : mu₀ ∈ LinearPMap.continuousResolventSet S.generator)
    (hR_mem : ∀ x : X, R x ∈ Y)
    (hR_eq : ∀ y : Y, R (y : X) = (LinearPMap.resolvent S.generator mu₀ y : X)) :
    closure (Set.range R) = (Y : Set X) := by
  have : CompleteSpace Y := hY.completeSpace_coe
  refine Subset.antisymm (hY.closure_subset_iff.mpr (range_subset_iff.mpr hR_mem)) fun z hz ↦ ?_
  have hdom_sub : (Subtype.val : Y → X) '' (S.domain : Set Y) ⊆ Set.range R := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_gen : u ∈ S.generator.domain := S.generator_domain.symm ▸ hu
    exact ⟨((mu₀ • u - S.generator ⟨u, hu_gen⟩ : Y) : X), by
      rw [hR_eq, LinearPMap.resolvent_smul_sub_apply hmu₀ ⟨u, hu_gen⟩]⟩
  exact closure_mono hdom_sub
    (image_closure_subset_closure_image continuous_subtypeVal
      ⟨⟨z, hz⟩, S.dense_domain ⟨z, hz⟩, rfl⟩)

/-- **Converse regularity-space membership**: along a countably generated nontrivial filter `l`,
if `T i` are $C_0$-semigroups on `X` with uniform growth bound `(ω, M)`, for every `mu > max ω 0`
the resolvents `R(mu, (T i).generator) x` converge along `l` to a point of a closed subspace
`Y ≤ X`, and `(T i).realOperator t x` converges pointwise for every `t ≥ 0` to `u t` for some
continuous curve `u : ℝ → X` with `u 0 = x`, then `x ∈ Y`. -/
theorem mem_subspace_of_tendstoUniformlyOn_realOperator {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) {T : ι → StronglyContinuousSemigroup X} {ω M : ℝ}
    (hbT : ∀ i, (T i).HasGrowthBound ω M) {x : X}
    (hres : ∀ mu : ℝ, max ω 0 < mu →
      ∃ y ∈ Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu x) l (𝓝 y))
    {u : ℝ → X} (hu_cont : Continuous u) (hu0 : u 0 = x)
    (hpt : ∀ t : ℝ, 0 ≤ t → Tendsto (fun i ↦ (T i).realOperator t x) l (𝓝 (u t))) :
    x ∈ Y := by
  obtain ⟨i₀, _⟩ := Filter.nonempty_of_mem (f := l) univ_mem
  have hM : 0 ≤ M := zero_le_one.trans (hbT i₀).one_le
  have hu_bound : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ M * Real.exp (ω * t) * ‖x‖ := fun t ht ↦
    le_of_tendsto ((hpt t ht).norm) (Eventually.of_forall fun i ↦
      ((T i).realOperator t |>.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((hbT i).bound t ht) (norm_nonneg x)))
  have hlaplace_mem : ∀ mu : ℝ, max ω 0 < mu →
      (∫ s in Ioi (0 : ℝ), Real.exp (-s) • u (s / mu)) ∈ (Y : Set X) := fun mu hmu ↦ by
    have hmuω : ω < mu := (le_max_left ω 0).trans_lt hmu
    have hmu0 : 0 < mu := (le_max_right ω 0).trans_lt hmu
    obtain ⟨y_mu, hy_mu, hres_mu⟩ := hres mu hmu
    have hint_lim : Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu x) l
        (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(mu * t)) • u t)) := by
      simp_rw [fun i ↦ (T i).generator_resolvent_eq (hbT i) hmuω,
        fun i ↦ (T i).resolvent_apply (hbT i) mu hmuω x]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ M * ‖x‖ * Real.exp (-(mu - ω) * t))
        (Eventually.of_forall fun i ↦
          ((T i).integrableOn_resolvent_integrand (hbT i) mu hmuω x).aestronglyMeasurable)
        (Eventually.of_forall fun i ↦ (ae_restrict_mem measurableSet_Ioi).mono fun _ (ht : 0 < _) ↦
          (T i).norm_resolvent_integrand_le (hbT i) mu x ht.le)
        ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hmuω)).integrable.const_mul (M * ‖x‖))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
          (hpt t ht.le).const_smul (Real.exp (-(mu * t))))
    have hcv := integral_comp_mul_left_Ioi (fun s : ℝ ↦ Real.exp (-s) • u (s / mu)) 0 hmu0
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
        rw [mul_div_cancel_left₀ t hmu0.ne']), tendsto_nhds_unique hint_lim hres_mu] at hcv
    rw [show (∫ s in Ioi (0 : ℝ), Real.exp (-s) • u (s / mu)) = mu • y_mu by
      simpa only [smul_inv_smul₀ hmu0.ne'] using (congrArg (mu • ·) hcv).symm]
    exact Y.smul_mem mu hy_mu
  have htend : Tendsto (fun mu : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-s) • u (s / mu))
      atTop (𝓝 x) := by
    rw [show x = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • x by
      rw [integral_smul_const, show ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 by
        simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
          div_one] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos, one_smul]]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ M * ‖x‖ * Real.exp (-(1 / 2 : ℝ) * s))
      (Eventually.of_forall fun mu ↦ (Real.continuous_exp.comp continuous_neg |>.smul
        (hu_cont.comp (continuous_id.div_const mu))).aestronglyMeasurable) ?_
      ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).integrable.const_mul
        (M * ‖x‖))
      ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦
        (hu0 ▸ (hu_cont.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)).const_smul
          (Real.exp (-s)))
    filter_upwards [eventually_ge_atTop (2 * max ω 0 + 1)] with mu hmu
    have hmu0 : 0 < mu := by linarith [le_max_right ω 0]
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hdiv_nn : 0 ≤ s / mu := div_nonneg hs.le hmu0.le
    have hrate : ω * (s / mu) ≤ (1 / 2 : ℝ) * s := by
      calc ω * (s / mu) ≤ max ω 0 * (s / mu) := mul_le_mul_of_nonneg_right (le_max_left ω 0) hdiv_nn
        _ = (max ω 0 / mu) * s := by ring
        _ ≤ (1 / 2 : ℝ) * s := mul_le_mul_of_nonneg_right
            ((div_le_div_iff₀ hmu0 zero_lt_two).mpr (by linarith [le_max_right ω 0])) hs.le
    calc Real.exp (-s) * ‖u (s / mu)‖
        ≤ Real.exp (-s) * (M * Real.exp (ω * (s / mu)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hu_bound (s / mu) hdiv_nn) (Real.exp_nonneg _)
      _ ≤ Real.exp (-s) * (M * Real.exp ((1 / 2 : ℝ) * s) * ‖x‖) := by gcongr
      _ = M * ‖x‖ * (Real.exp (-s) * Real.exp ((1 / 2 : ℝ) * s)) := by ring
      _ = M * ‖x‖ * Real.exp (-(1 / 2 : ℝ) * s) := by rw [← Real.exp_add]; congr 2; ring
  exact hY.mem_of_tendsto htend ((eventually_gt_atTop (max ω 0)).mono hlaplace_mem)

/-- **Regularity-space characterization**: under a uniform growth bound `(ω, M)` along a countably
generated nontrivial filter `l`, if the resolvents of `T i` converge on `Y` to `R(mu₀, S.generator)`
at a single `mu₀ > ω` and map `x` to a convergent family in `Y` for all `mu > max ω 0`, then
`x ∈ Y` if and only if `(T i).realOperator t x` converges pointwise for all `t ≥ 0` to a continuous
curve `u : ℝ → X` with `u 0 = x`. -/
theorem mem_subspace_iff_exists_continuous_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {Y : Submodule ℝ X}
    (S : StronglyContinuousSemigroup Y) (hY : IsClosed (Y : Set X))
    {T : ι → StronglyContinuousSemigroup X} {ω M mu₀ : ℝ}
    (hbS : S.HasGrowthBound ω M) (hbT : ∀ i, (T i).HasGrowthBound ω M) (hmu₀ : ω < mu₀)
    (hresY : ∀ y : Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu₀ (y : X)) l
      (𝓝 ((LinearPMap.resolvent S.generator mu₀ y : Y) : X)))
    {x : X}
    (hresX : ∀ mu : ℝ, max ω 0 < mu →
      ∃ y ∈ Y, Tendsto (fun i ↦ LinearPMap.resolvent (T i).generator mu x) l (𝓝 y)) :
    x ∈ Y ↔ ∃ u : ℝ → X, Continuous u ∧ u 0 = x ∧
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun i ↦ (T i).realOperator t x) l (𝓝 (u t)) :=
  ⟨fun hx ↦ ⟨fun t ↦ ((S.realOperator t ⟨x, hx⟩ : Y) : X),
      continuous_subtypeVal.comp (S.continuous_realOperator_apply ⟨x, hx⟩), by simp,
      fun t ht ↦ (S.tendstoUniformlyOn_realOperator_subspace_of_tendsto_resolvent hY hbS hbT hmu₀
        hresY ⟨x, hx⟩ t).tendsto_at (right_mem_Icc.mpr ht)⟩,
    fun ⟨_, hu_cont, hu0, hpt⟩ ↦
      mem_subspace_of_tendstoUniformlyOn_realOperator hY hbT hresX hu_cont hu0 hpt⟩

end RegularitySpace

/-! ### Non-vacuity and sharpness witness on `ℝ × ℝ` -/

section Witness

section ScalarBounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma ofBounded_smul_id_apply (c : ℝ) (t : ℝ≥0) (x : E) :
    StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ E) t x =
      Real.exp (c * (t : ℝ)) • x := by
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply, ← ContinuousLinearMap.one_def,
    smul_smul, mul_comm (t : ℝ) c, NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self]

private lemma ofBounded_smul_id_hasGrowthBound_of_le {c ω : ℝ} (hcω : c ≤ ω) :
    (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ E)).HasGrowthBound ω 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
    rw [one_mul, StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht,
      ← ContinuousLinearMap.one_def, smul_smul, mul_comm t c]
    exact (TauCeti.norm_exp_smul_one_le ContinuousLinearMap.norm_id_le (c * t)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcω ht))

private lemma resolvent_ofBounded_smul_id {c mu : ℝ} (hc : c < mu) (x : E) :
    LinearPMap.resolvent
      (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ E)).generator mu x =
      (mu - c)⁻¹ • x := by
  have hmc : mu - c ≠ 0 := (sub_pos.mpr hc).ne'
  have hgen : ∀ (y : E)
      (hy : y ∈ (StronglyContinuousSemigroup.ofBounded
        (c • ContinuousLinearMap.id ℝ E)).generator.domain),
      (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ E)).generator ⟨y, hy⟩ =
        c • y := fun y hy ↦ by
    simpa using LinearPMap.congr_fun
      (StronglyContinuousSemigroup.ofBounded_generator (c • ContinuousLinearMap.id ℝ E)) hy trivial
  have hisRes : LinearPMap.IsResolventAt
      (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ E)).generator mu
      ((mu - c)⁻¹ • ContinuousLinearMap.id ℝ E) :=
    { mem_domain := fun _ ↦ by
        rw [StronglyContinuousSemigroup.generator_domain]
        exact StronglyContinuousSemigroup.mem_ofBounded_domain _ _
      smul_sub_apply := fun y ↦ by
        rw [hgen, smul_apply, ContinuousLinearMap.id_apply, smul_smul, smul_smul, ← sub_smul,
          ← sub_mul, mul_inv_cancel₀ hmc, one_smul]
      apply_smul_sub := fun y ↦ by
        rw [hgen, smul_apply, ContinuousLinearMap.id_apply, ← sub_smul, smul_smul,
          inv_mul_cancel₀ hmc, one_smul] }
  rw [LinearPMap.resolvent_eq_of_isResolventAt hisRes, smul_apply, ContinuousLinearMap.id_apply]

end ScalarBounded

private lemma resolvent_prod_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Sa : StronglyContinuousSemigroup E) (Sb : StronglyContinuousSemigroup F) {mu : ℝ}
    (ha : mu ∈ LinearPMap.continuousResolventSet Sa.generator)
    (hb : mu ∈ LinearPMap.continuousResolventSet Sb.generator) (p : E × F) :
    LinearPMap.resolvent (Sa.prod Sb).generator mu p =
      (LinearPMap.resolvent Sa.generator mu p.1, LinearPMap.resolvent Sb.generator mu p.2) := by
  let L := (LinearPMap.resolvent Sa.generator mu).prodMap (LinearPMap.resolvent Sb.generator mu)
  have hisRes : LinearPMap.IsResolventAt (Sa.prod Sb).generator mu L :=
    { mem_domain := fun q ↦ by
        rw [(Sa.prod Sb).generator_domain, Sa.mem_prod_domain_iff Sb]
        exact ⟨Sa.generator_domain ▸ LinearPMap.resolvent_mem_domain ha q.1,
          Sb.generator_domain ▸ LinearPMap.resolvent_mem_domain hb q.2⟩
      smul_sub_apply := fun q ↦ by
        rw [Sa.prod_generator_apply Sb]
        exact Prod.ext (LinearPMap.smul_sub_apply_resolvent ha q.1)
          (LinearPMap.smul_sub_apply_resolvent hb q.2)
      apply_smul_sub := fun q ↦ by
        rw [Sa.prod_generator_apply Sb]
        exact Prod.ext (LinearPMap.resolvent_smul_sub_apply ha ⟨_, _⟩)
          (LinearPMap.resolvent_smul_sub_apply hb ⟨_, _⟩) }
  rw [LinearPMap.resolvent_eq_of_isResolventAt hisRes]; rfl

/-- **Concrete non-vacuity and sharpness witness on `ℝ × ℝ`**: with `Y = LinearMap.ker (snd)`,
the contraction semigroups `T n t (x, y) = (exp (-t) * x, exp (-(n + 1) * t) * y)` and the
subspace contraction semigroup `S t (x, 0) = (exp (-t) * x, 0)` share growth bound `(0, 1)`; the
resolvents of `T n` converge everywhere to `R_mu (x, y) = ((mu + 1)⁻¹ * x, 0)` whose range closure
equals `Y`; `(T n).realOperator t y` converges uniformly on `[0, r]` to `S.realOperator t y` for
every `y : Y`; and at `(0, 1) ∉ Y`, `(T n).realOperator t (0, 1)` fails to converge pointwise on
`[0, ∞)` to any continuous curve starting at `(0, 1)`. -/
theorem exists_subspace_trotter_kato_witness :
    ∃ (Y : Submodule ℝ (ℝ × ℝ)) (S : StronglyContinuousSemigroup Y)
      (T : ℕ → StronglyContinuousSemigroup (ℝ × ℝ)),
      Y = LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) ∧
      IsClosed (Y : Set (ℝ × ℝ)) ∧
      S.HasGrowthBound 0 1 ∧
      (∀ n, (T n).HasGrowthBound 0 1) ∧
      (∀ (n : ℕ) (t : ℝ≥0) (p : ℝ × ℝ),
        T n t p =
          (Real.exp (-(t : ℝ)) * p.1, Real.exp (-(((n : ℝ) + 1) * (t : ℝ))) * p.2)) ∧
      (∀ (t : ℝ≥0) (y : Y),
        ((S t y : Y) : ℝ × ℝ) = (Real.exp (-(t : ℝ)) * (y : ℝ × ℝ).1, 0)) ∧
      (∀ mu : ℝ, 0 < mu → ∀ p : ℝ × ℝ,
        Tendsto (fun n ↦ LinearPMap.resolvent (T n).generator mu p) atTop
          (𝓝 ((mu + 1)⁻¹ * p.1, (0 : ℝ)))) ∧
      (∀ mu : ℝ, 0 < mu →
        closure (Set.range (fun p : ℝ × ℝ ↦ ((mu + 1)⁻¹ * p.1, (0 : ℝ)))) =
          (Y : Set (ℝ × ℝ))) ∧
      (∀ (y : Y) (r : ℝ),
        TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (T n).realOperator t (y : ℝ × ℝ))
          (fun t : ℝ ↦ ((S.realOperator t y : Y) : ℝ × ℝ)) atTop (Icc 0 r)) ∧
      ((0, (1 : ℝ)) ∉ Y) ∧
      ¬ ∃ u : ℝ → ℝ × ℝ, Continuous u ∧ u 0 = (0, (1 : ℝ)) ∧
        ∀ t : ℝ, 0 ≤ t →
          Tendsto (fun n ↦ (T n).realOperator t (0, (1 : ℝ))) atTop (𝓝 (u t)) := by
  let Y : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  have hY : IsClosed (Y : Set (ℝ × ℝ)) := (ContinuousLinearMap.snd ℝ ℝ ℝ).isClosed_ker
  have : CompleteSpace Y := hY.completeSpace_coe
  let S₁ := StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let E₂ : ℕ → StronglyContinuousSemigroup ℝ := fun n ↦
    StronglyContinuousSemigroup.ofBounded ((-((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ)
  let T : ℕ → StronglyContinuousSemigroup (ℝ × ℝ) := fun n ↦ S₁.prod (E₂ n)
  let S : StronglyContinuousSemigroup Y :=
    StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ Y)
  have hb₁ : S₁.HasGrowthBound 0 1 := ofBounded_smul_id_hasGrowthBound_of_le (by norm_num)
  have hb₂ : ∀ n, (E₂ n).HasGrowthBound 0 1 := fun n ↦
    ofBounded_smul_id_hasGrowthBound_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbT : ∀ n, (T n).HasGrowthBound 0 1 := fun n ↦ by
    simpa only [max_self] using hb₁.prod (hb₂ n)
  have hbS : S.HasGrowthBound 0 1 := ofBounded_smul_id_hasGrowthBound_of_le (by norm_num)
  have hT_res : ∀ mu : ℝ, 0 < mu → ∀ p : ℝ × ℝ,
      Tendsto (fun n ↦ LinearPMap.resolvent (T n).generator mu p) atTop
        (𝓝 ((mu + 1)⁻¹ * p.1, (0 : ℝ))) := fun mu hmu p ↦ by
    have hres_n : ∀ n : ℕ, LinearPMap.resolvent (T n).generator mu p =
        ((mu + 1)⁻¹ * p.1, (mu + ((n : ℝ) + 1))⁻¹ * p.2) := fun n ↦ by
      rw [resolvent_prod_apply S₁ (E₂ n) (S₁.mem_continuousResolventSet_generator hb₁ hmu)
        ((E₂ n).mem_continuousResolventSet_generator (hb₂ n) hmu),
        resolvent_ofBounded_smul_id (by linarith : (-1 : ℝ) < mu),
        resolvent_ofBounded_smul_id (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      simp only [sub_neg_eq_add, smul_eq_mul]
    simp_rw [hres_n]
    refine tendsto_const_nhds.prodMk_nhds ?_
    have hgrow : Tendsto (fun n : ℕ ↦ mu + ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_left atTop mu
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, zero_mul] using
      (tendsto_inv_atTop_zero.comp hgrow).mul_const p.2
  have hS_res : ∀ mu : ℝ, 0 < mu → ∀ y : Y,
      ((LinearPMap.resolvent S.generator mu y : Y) : ℝ × ℝ) = ((mu + 1)⁻¹ * (y : ℝ × ℝ).1, 0) :=
    fun mu hmu y ↦ by
      have hy2 : (y : ℝ × ℝ).2 = 0 := y.property
      rw [resolvent_ofBounded_smul_id (by linarith : (-1 : ℝ) < mu), Submodule.coe_smul_of_tower]
      ext <;> simp [hy2]
  have h01_not_mem : ((0 : ℝ), (1 : ℝ)) ∉ Y := by simp [Y]
  refine ⟨Y, S, T, rfl, hY, hbS, hbT, fun n t p ↦ ?_, fun t y ↦ ?_, hT_res,
    fun mu hmu ↦ closure_range_eq_of_mapsTo_of_eq_resolvent hY S
      (S.mem_continuousResolventSet_generator hbS hmu) (fun _ ↦ rfl)
      (fun y ↦ (hS_res mu hmu y).symm),
    fun y r ↦ S.tendstoUniformlyOn_realOperator_subspace_of_tendsto_resolvent hY hbS hbT zero_lt_one
      (fun w ↦ by rw [hS_res 1 zero_lt_one w]; exact hT_res 1 zero_lt_one (w : ℝ × ℝ)) y r,
    h01_not_mem, fun ⟨u, hu_cont, hu0, hpt⟩ ↦ h01_not_mem
      (mem_subspace_of_tendstoUniformlyOn_realOperator hY hbT
        (fun mu hmu ↦ ⟨(0, 0), rfl, by
          simpa only [mul_zero] using hT_res mu (by simpa using hmu) (0, 1)⟩)
        hu_cont hu0 hpt)⟩
  · rw [StronglyContinuousSemigroup.prod_apply_apply, ofBounded_smul_id_apply,
      ofBounded_smul_id_apply]
    ext <;> simp only [smul_eq_mul, neg_mul, one_mul]
  · have hy2 : (y : ℝ × ℝ).2 = 0 := y.property
    rw [ofBounded_smul_id_apply, Submodule.coe_smul_of_tower]; ext <;> simp [hy2]

end Witness

end Semigroups

end

end
