module

public import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
public import PaperLib.Analysis.NormedSpace.WeakDualityMap

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Asymptotically Nonexpansive Mappings and Weak Iteration Convergence

This module develops Edelstein's `limsup` characterization and minimizing-sequence strong
convergence for asymptotic centers, weak sequential compactness on bounded closed convex subsets
of uniformly convex Banach spaces, Bose's weak-limit asymptotic center lemma, Goebel--Kirk's
fixed-point theorem for asymptotically nonexpansive mappings, Bose's weak iteration convergence
theorem, and Goebel--Kirk's separating witness on $\ell^2(\mathbb{N}; \mathbb{R})$.

## Main declarations

- `asymptoticRadiusOn_le`, `asymptoticRadiusOn_nonneg`, `asymptoticRadiusFun_eq_limsup`,
  `asymptoticRadiusFun_subseq_le`, `asymptoticRadiusOn_subseq_le`,
  `tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun`,
  `tendsto_subseq_toWeakSpace_of_uniformConvexSpace`, `tendsto_toWeakSpace_of_forall_subseq`
- `asymptoticRadiusFun_lt_of_tendsto_toWeakSpace`,
  `mem_and_asymptoticRadiusFun_eq_of_tendsto_toWeakSpace`,
  `asymptoticRadiusFun_eq_asymptoticRadiusOn_of_tendsto_toWeakSpace`,
  `asymptoticCenter_eq_of_tendsto_toWeakSpace`
- `IsAsymptoticallyNonexpansiveOn`, `isAsymptoticallyNonexpansiveOn_def`,
  `isAsymptoticallyNonexpansiveOn_iff`, `isAsymptoticallyNonexpansiveOn_iff_forall_nat`,
  `IsAsymptoticallyNonexpansiveOn.exists_nonneg_modulus`,
  `IsAsymptoticallyNonexpansiveOn.continuousOn`, `IsNonexpansiveOn.isAsymptoticallyNonexpansiveOn`,
  `IsAsymptoticallyNonexpansiveOn.isClosed_fixedPointsOn`,
  `IsAsymptoticallyRegularOn.tendsto_norm_iterate_add_sub`,
  `IsAsymptoticallyNonexpansiveOn.tendsto_norm_iterate_sub_of_mem_fixedPointsOn`,
  `IsAsymptoticallyNonexpansiveOn.asymptoticCenter_orbit_mem_fixedPointsOn`,
  `IsAsymptoticallyNonexpansiveOn.nonempty_fixedPointsOn`,
  `IsAsymptoticallyNonexpansiveOn.mem_fixedPointsOn_of_tendsto_subseq_toWeakSpace`,
  `IsAsymptoticallyNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter`,
  `IsAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`
- `goebelKirkAuxWeight`, `goebelKirkWeight`, `prod_goebelKirkWeight`, `goebelKirkMap`,
  `mapsTo_goebelKirkMap_closedBall`, `isAsymptoticallyNonexpansiveOn_goebelKirkMap_closedBall`,
  `fixedPointsOn_goebelKirkMap_closedBall`, `not_isNonexpansiveOn_goebelKirkMap_closedBall`,
  `not_isAsymptoticallyRegularOn_goebelKirkMap_closedBall`

## References

* Asrifa Sultana, *Weak convergence of the iterations for asymptotically $G$-nonexpansive maps
  on Banach spaces with a graph*, arXiv:2202.12728 (2022) (source licensed under CC0 1.0).
-/

public section

open Bornology Filter Set
open scoped BigOperators ENNReal Topology

section AsymptoticRadiusLimsup
variable {E : Type*} [NormedAddCommGroup E]

private lemma bddBelow_eventualNormBounds_aux (x : ℕ → E) (y : E) :
    BddBelow (eventualNormBounds x y) := ⟨0, fun _ hR ↦ (mem_eventualNormBounds_iff.mp hR).1⟩

private lemma nonempty_eventualNormBounds_aux {x : ℕ → E} (hx : IsBounded (range x)) (y : E) :
    (eventualNormBounds x y).Nonempty := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  refine ⟨max M 0 + ‖y‖, mem_eventualNormBounds_iff.mpr
    ⟨add_nonneg (le_max_right M 0) (norm_nonneg y), 0, fun n _ ↦ (norm_sub_le (x n) y).trans
      (add_le_add ((hM (x n) (mem_range_self n)).trans (le_max_left M 0)) le_rfl)⟩⟩

private lemma asymptoticRadiusFun_le_of_eventually {x : ℕ → E} {y : E} {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R) : asymptoticRadiusFun x y ≤ R := by
  rw [asymptoticRadiusFun_def]
  exact csInf_le (bddBelow_eventualNormBounds_aux x y) (mem_eventualNormBounds_iff.mpr ⟨hR₀, hR⟩)

private lemma exists_forall_norm_sub_le_add_aux {x : ℕ → E} (hx : IsBounded (range x)) (y : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ asymptoticRadiusFun x y + ε := by
  have hlt : sInf (eventualNormBounds x y) < asymptoticRadiusFun x y + ε := by
    rw [← asymptoticRadiusFun_def]; linarith
  obtain ⟨R, hRmem, hRlt⟩ := (csInf_lt_iff (bddBelow_eventualNormBounds_aux x y)
    (nonempty_eventualNormBounds_aux hx y)).mp hlt
  obtain ⟨_, N, hN⟩ := mem_eventualNormBounds_iff.mp hRmem
  exact ⟨N, fun n hn ↦ (hN n hn).trans hRlt.le⟩

/-- For bounded $(x_n)$ in $E$ and $y \in C$, $r(C, (x_n)) \le \varphi(y)$. -/
theorem asymptoticRadiusOn_le {C : Set E} {x : ℕ → E} (hx : IsBounded (range x)) {y : E}
    (hy : y ∈ C) : asymptoticRadiusOn C x ≤ asymptoticRadiusFun x y := by
  rw [asymptoticRadiusOn_def]
  exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact asymptoticRadiusFun_nonneg hx w⟩ ⟨y, hy, rfl⟩

/-- For nonempty $C \subseteq E$ and bounded $(x_n)$, $0 \le r(C, (x_n))$. -/
theorem asymptoticRadiusOn_nonneg {C : Set E} (hCne : C.Nonempty) {x : ℕ → E}
    (hx : IsBounded (range x)) : 0 ≤ asymptoticRadiusOn C x := by
  rw [asymptoticRadiusOn_def]
  exact le_csInf (hCne.image _) <| by rintro _ ⟨w, _, rfl⟩; exact asymptoticRadiusFun_nonneg hx w

/-- For bounded $(x_n)$ in $E$ and $y \in E$, $\varphi(y) = \limsup_{n \to \infty} \|x_n - y\|$. -/
theorem asymptoticRadiusFun_eq_limsup {x : ℕ → E} (hx : IsBounded (range x)) (y : E) :
    asymptoticRadiusFun x y = limsup (fun n ↦ ‖x n - y‖) atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  have hu_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n - y‖) :=
    isBoundedUnder_of ⟨max M 0 + ‖y‖, fun n ↦ (norm_sub_le (x n) y).trans
      (add_le_add ((hM (x n) (mem_range_self n)).trans (le_max_left M 0)) le_rfl)⟩
  have hu_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - y‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have hls_nonneg : 0 ≤ limsup (fun n ↦ ‖x n - y‖) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _) hu_above
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hu_above)
    exact asymptoticRadiusFun_le_of_eventually (by linarith) ⟨N, fun n hn ↦ (hN n hn).le⟩
  · rw [asymptoticRadiusFun_def]
    refine le_csInf (nonempty_eventualNormBounds_aux hx y) fun R hR ↦ ?_
    obtain ⟨_, N, hN⟩ := mem_eventualNormBounds_iff.mp hR
    exact limsup_le_of_le hu_below.isCoboundedUnder_le (eventually_atTop.mpr ⟨N, hN⟩)

/-- Subsequence monotonicity of `asymptoticRadiusFun` along strictly increasing $\varphi$. -/
theorem asymptoticRadiusFun_subseq_le {x : ℕ → E} (hx : IsBounded (range x)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (y : E) : asymptoticRadiusFun (x ∘ φ) y ≤ asymptoticRadiusFun x y := by
  rw [asymptoticRadiusFun_def, asymptoticRadiusFun_def]
  refine csInf_le_csInf (bddBelow_eventualNormBounds_aux (x ∘ φ) y)
    (nonempty_eventualNormBounds_aux hx y) fun R hR ↦ ?_
  obtain ⟨hR₀, N, hN⟩ := mem_eventualNormBounds_iff.mp hR
  exact mem_eventualNormBounds_iff.mpr ⟨hR₀, N, fun k hk ↦ hN (φ k) (hk.trans (hφ.id_le k))⟩

/-- Subsequence monotonicity of `asymptoticRadiusOn` on a nonempty set $C \subseteq E$. -/
theorem asymptoticRadiusOn_subseq_le {C : Set E} (hCne : C.Nonempty) {x : ℕ → E}
    (hx : IsBounded (range x)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    asymptoticRadiusOn C (x ∘ φ) ≤ asymptoticRadiusOn C x := by
  have hxφ : IsBounded (range (x ∘ φ)) := hx.subset (range_comp_subset_range φ x)
  rw [asymptoticRadiusOn_def]; refine le_csInf (hCne.image _) ?_
  rintro _ ⟨y, hyC, rfl⟩
  exact (asymptoticRadiusOn_le hxφ hyC).trans (asymptoticRadiusFun_subseq_le hx hφ y)

end AsymptoticRadiusLimsup

section MinimizingAndWeakCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
  [CompleteSpace E]

/-- **Edelstein's Minimizing-Sequence Strong Convergence Theorem** (Edelstein, 1972): in a
uniformly convex real Banach space $E$, every sequence $(z_n)$ in a nonempty closed convex set $C$
with $\varphi(z_n) \to r(C, (x_n))$ converges strongly to the asymptotic center of $(x_n)$ in
$C$. -/
theorem tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun {C : Set E} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) {z : ℕ → E}
    (hzC : ∀ n, z n ∈ C)
    (hz : Tendsto (fun n ↦ asymptoticRadiusFun x (z n)) atTop (nhds (asymptoticRadiusOn C x))) :
    Tendsto z atTop (nhds (asymptoticCenter hCne hCcl hCconv hx)) := by
  set c : E := asymptoticCenter hCne hCcl hCconv hx; set r : ℝ := asymptoticRadiusOn C x
  have hcC : c ∈ C := asymptoticCenter_mem hCne hCcl hCconv hx
  have hcr : asymptoticRadiusFun x c = r := asymptoticRadiusFun_asymptoticCenter hCne hCcl hCconv hx
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases eq_or_lt_of_le (a := 0) (b := r) (asymptoticRadiusOn_nonneg hCne hx) with hr_zero | hr_pos
  · have h0 : Tendsto (fun n ↦ asymptoticRadiusFun x (z n)) atTop (nhds 0) := by
      rwa [← hr_zero] at hz
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h0.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)))
    obtain ⟨N₂, hN₂⟩ := exists_forall_norm_sub_le_add_aux hx c (by positivity : 0 < ε / 3)
    refine ⟨K, fun n hn ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := exists_forall_norm_sub_le_add_aux hx (z n) (by positivity : 0 < ε / 6)
    have hzn_lt : asymptoticRadiusFun x (z n) < ε / 3 := hK n hn
    have h1 := hN₁ (max N₁ N₂) (le_max_left N₁ N₂); have h2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
    rw [hcr, ← hr_zero, zero_add] at h2; rw [dist_eq_norm]
    calc ‖z n - c‖ = ‖(z n - x (max N₁ N₂)) + (x (max N₁ N₂) - c)‖ := by abel_nf
      _ ≤ ‖z n - x (max N₁ N₂)‖ + ‖x (max N₁ N₂) - c‖ := norm_add_le _ _
      _ = ‖x (max N₁ N₂) - z n‖ + ‖x (max N₁ N₂) - c‖ := by rw [norm_sub_rev]
      _ < ε := by linarith
  · obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E
      (div_pos (half_pos hε) (by linarith) : 0 < (ε / 2) / (r + 1))
    set η : ℝ := min (1 / 2) (r * δ / 8)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hη_half : η ≤ 1 / 2 := min_le_left _ _; have hη_rδ : η ≤ r * δ / 8 := min_le_right _ _
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hz.eventually (Iio_mem_nhds (by linarith : r < r + η)))
    refine ⟨K, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
    suffices hle : ‖z n - c‖ ≤ ε / 2 by linarith
    by_contra! hgt; set R : ℝ := r + 2 * η
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have hR_le : R ≤ r + 1 := by dsimp [R]; linarith
    obtain ⟨N₁, hN₁⟩ := exists_forall_norm_sub_le_add_aux hx (z n) hη
    obtain ⟨N₂, hN₂⟩ := exists_forall_norm_sub_le_add_aux hx c hη
    have hzn_lt : asymptoticRadiusFun x (z n) < r + η := hK n hn
    set m : E := (1 / 2 : ℝ) • z n + (1 / 2 : ℝ) • c
    have hmC : m ∈ C := hCconv (hzC n) hcC (by positivity) (by positivity) (by norm_num)
    have hm_bound : ∀ k ≥ max N₁ N₂, ‖x k - m‖ ≤ R * (1 - δ / 2) := fun k hk ↦ by
      have hkz : ‖x k - z n‖ ≤ R := by
        have := hN₁ k ((le_max_left N₁ N₂).trans hk); dsimp [R]; linarith
      have hkc : ‖x k - c‖ ≤ R := by
        have := hN₂ k ((le_max_right N₁ N₂).trans hk); dsimp [R]; linarith [hcr]
      set u : E := R⁻¹ • (x k - z n); set v : E := R⁻¹ • (x k - c)
      have hu : ‖u‖ ≤ 1 := by
        rwa [norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      have hv : ‖v‖ ≤ 1 := by
        rwa [norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      have huv : (ε / 2) / (r + 1) ≤ ‖u - v‖ := by
        rw [show u - v = R⁻¹ • (c - z n) by dsimp [u, v]; rw [← smul_sub]; congr 1; abel,
          norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_sub_rev c (z n)]
        calc (ε / 2) / (r + 1) ≤ (ε / 2) / R :=
              div_le_div_of_nonneg_left (half_pos hε).le hR_pos hR_le
          _ = R⁻¹ * (ε / 2) := by ring
          _ ≤ R⁻¹ * ‖z n - c‖ := by gcongr
      have hxm : x k - m = (R / 2) • (u + v) := by
        rw [show m = (1 / 2 : ℝ) • z n + (1 / 2 : ℝ) • c from rfl,
          show u = R⁻¹ • (x k - z n) from rfl, show v = R⁻¹ • (x k - c) from rfl,
          ← smul_add R⁻¹, smul_smul, show R / 2 * R⁻¹ = (1 / 2 : ℝ) by field_simp [hR_pos.ne']]
        nth_rw 1 [show x k = (1 / 2 : ℝ) • x k + (1 / 2 : ℝ) • x k by rw [← add_smul]; norm_num]
        rw [smul_add, smul_sub, smul_sub]; abel
      rw [hxm, norm_smul_of_nonneg (by positivity)]
      calc R / 2 * ‖u + v‖ ≤ R / 2 * (2 - δ) := by gcongr; exact huc hu hv huv
        _ = R * (1 - δ / 2) := by ring
    have hφm := asymptoticRadiusFun_le_of_eventually
      ((norm_nonneg _).trans (hm_bound (max N₁ N₂) le_rfl)) ⟨max N₁ N₂, hm_bound⟩
    have hr_le := asymptoticRadiusOn_le hx hmC; dsimp [R] at hφm; nlinarith

/-- Weak sequential compactness of bounded closed convex sets in uniformly convex real Banach
spaces (Milman--Pettis and Eberlein--Šmulian). -/
theorem tendsto_subseq_toWeakSpace_of_uniformConvexSpace {C : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hCbdd : IsBounded C) {u : ℕ → E} (hu : ∀ n, u n ∈ C) :
    ∃ y_star ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (nhds (toWeakSpace ℝ E y_star)) := by
  have hcomp : IsCompact (toWeakSpace ℝ E '' C) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hCcl hCconv hCbdd
  obtain ⟨_, ⟨y_star, hyC, rfl⟩, φ, hφ, hlim⟩ :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hcomp fun n ↦ mem_image_of_mem _ (hu n)
  exact ⟨y_star, hyC, φ, hφ, hlim⟩

/-- Subsequential weak convergence criterion on bounded closed convex subsets of uniformly convex
real Banach spaces. -/
theorem tendsto_toWeakSpace_of_forall_subseq {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hCbdd : IsBounded C) {u : ℕ → E} (hu : ∀ n, u n ∈ C) {z_star : E}
    (hsub : ∀ (y_star : E) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (nhds (toWeakSpace ℝ E y_star)) →
      y_star = z_star) :
    z_star ∈ C ∧ Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (nhds (toWeakSpace ℝ E z_star)) := by
  obtain ⟨y₀, hy₀C, φ₀, hφ₀, hlim₀⟩ :=
    tendsto_subseq_toWeakSpace_of_uniformConvexSpace hCcl hCconv hCbdd hu
  refine ⟨hsub y₀ φ₀ hφ₀ hlim₀ ▸ hy₀C, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
  obtain ⟨σ₁, -, hνσ₁⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨y_star, -, σ₂, hσ₂, hlim⟩ :=
    tendsto_subseq_toWeakSpace_of_uniformConvexSpace hCcl hCconv hCbdd fun k ↦ hu (ν (σ₁ k))
  exact ⟨σ₁ ∘ σ₂, hsub y_star (ν ∘ σ₁ ∘ σ₂) (hνσ₁.comp hσ₂) hlim ▸ hlim⟩

end MinimizingAndWeakCompactness

section BoseWeakLimitCenter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict asymptotic-radius dominance of weak limits in spaces admitting a weakly continuous
duality mapping (Gossez--Lami Dozo, 1972; Bose, 1978): if $u_n \rightharpoonup y^*$ and
$z \ne y^*$, then $\varphi(y^*) < \varphi(z)$. -/
theorem asymptoticRadiusFun_lt_of_tendsto_toWeakSpace [NormedSpace.HasWeaklyContinuousDualityMap E]
    {u : ℕ → E} {y_star z : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (nhds (toWeakSpace ℝ E y_star)))
    (hz : z ≠ y_star) : asymptoticRadiusFun u y_star < asymptoticRadiusFun u z := by
  have hbdd : IsBounded (range u) := hu.isBounded_range_of_toWeakSpace
  rw [asymptoticRadiusFun_eq_limsup hbdd y_star, asymptoticRadiusFun_eq_limsup hbdd z]
  exact NormedSpace.HasWeaklyContinuousDualityMap.limsup_sub_lt_limsup_sub hu hz

/-- Any weak limit $y^*$ of a sequence $(y_n)$ in a closed convex set $K \subseteq E$ belongs to
$K$ and attains the subset asymptotic radius $r(K, (y_n))$. -/
theorem mem_and_asymptoticRadiusFun_eq_of_tendsto_toWeakSpace
    [NormedSpace.HasWeaklyContinuousDualityMap E] {K : Set E} (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {y : ℕ → E} (hyK : ∀ n, y n ∈ K) {y_star : E}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ E (y n)) atTop (nhds (toWeakSpace ℝ E y_star))) :
    y_star ∈ K ∧ asymptoticRadiusFun y y_star = asymptoticRadiusOn K y := by
  have hy_star_K : y_star ∈ K := hKconv.mem_of_tendsto_weak hKcl hyK hy
  refine ⟨hy_star_K, le_antisymm ?_
    (asymptoticRadiusOn_le hy.isBounded_range_of_toWeakSpace hy_star_K)⟩
  rw [asymptoticRadiusOn_def]; refine le_csInf ⟨_, y_star, hy_star_K, rfl⟩ ?_
  rintro _ ⟨z, _, rfl⟩
  rcases eq_or_ne z y_star with rfl | hne
  · exact le_rfl
  · exact (asymptoticRadiusFun_lt_of_tendsto_toWeakSpace hy hne).le

/-- Any weak limit $y^*$ of a sequence $(y_n)$ in a closed convex set $K \subseteq E$ attains
the subset asymptotic radius $r(K, (y_n))$. -/
theorem asymptoticRadiusFun_eq_asymptoticRadiusOn_of_tendsto_toWeakSpace
    [NormedSpace.HasWeaklyContinuousDualityMap E] {K : Set E} (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {y : ℕ → E} (hyK : ∀ n, y n ∈ K) {y_star : E}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ E (y n)) atTop (nhds (toWeakSpace ℝ E y_star))) :
    asymptoticRadiusFun y y_star = asymptoticRadiusOn K y :=
  (mem_and_asymptoticRadiusFun_eq_of_tendsto_toWeakSpace hKcl hKconv hyK hy).2

/-- **Bose's Weak-Limit Asymptotic Center Lemma** (Bose, 1978): in a uniformly convex real Banach
space $E$ admitting a weakly continuous duality mapping, if $K \subseteq E$ is nonempty, closed,
convex, and bounded, and $(y_n)$ in $K$ converges weakly to $y^*$, then the unique asymptotic
center of $(y_n)$ in $K$ equals $y^*$. -/
theorem asymptoticCenter_eq_of_tendsto_toWeakSpace [UniformConvexSpace E] [CompleteSpace E]
    [NormedSpace.HasWeaklyContinuousDualityMap E] {K : Set E} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {y : ℕ → E} (hyK : ∀ n, y n ∈ K)
    {y_star : E}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ E (y n)) atTop (nhds (toWeakSpace ℝ E y_star))) :
    asymptoticCenter hKne hKcl hKconv (hKbdd.subset (range_subset_iff.mpr hyK)) = y_star :=
  (eq_asymptoticCenter_of_mem_of_eq hKne hKcl hKconv (hKbdd.subset (range_subset_iff.mpr hyK))
    (hKconv.mem_of_tendsto_weak hKcl hyK hy)
    (asymptoticRadiusFun_eq_asymptoticRadiusOn_of_tendsto_toWeakSpace hKcl hKconv hyK hy)).symm

end BoseWeakLimitCenter

section AsymptoticallyNonexpansiveBasic
variable {E : Type*} [SeminormedAddCommGroup E]

/-- A mapping $T : E \to E$ is **asymptotically nonexpansive** on $K \subseteq E$ (Goebel--Kirk,
1972) if there exists $(k_n)$ in $\mathbb{R}$ with $k_n \to 1$ such that
$\|T^n(x) - T^n(y)\| \le k_n \|x - y\|$ for all $n \ge 1$ and $x, y \in K$. -/
def IsAsymptoticallyNonexpansiveOn (K : Set E) (T : E → E) : Prop :=
  ∃ k : ℕ → ℝ, Tendsto k atTop (nhds 1) ∧
    ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖T^[n] x - T^[n] y‖ ≤ k n * ‖x - y‖

/-- Definitional equality for `IsAsymptoticallyNonexpansiveOn`. -/
theorem isAsymptoticallyNonexpansiveOn_def (K : Set E) (T : E → E) :
    IsAsymptoticallyNonexpansiveOn K T = (∃ k : ℕ → ℝ, Tendsto k atTop (nhds 1) ∧
      ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖T^[n] x - T^[n] y‖ ≤ k n * ‖x - y‖) := by rfl

/-- Unfolding equivalence for `IsAsymptoticallyNonexpansiveOn`. -/
theorem isAsymptoticallyNonexpansiveOn_iff {K : Set E} {T : E → E} :
    IsAsymptoticallyNonexpansiveOn K T ↔ ∃ k : ℕ → ℝ, Tendsto k atTop (nhds 1) ∧
      ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖T^[n] x - T^[n] y‖ ≤ k n * ‖x - y‖ := by rfl

/-- Equivalent characterization of `IsAsymptoticallyNonexpansiveOn` quantifying over all $n$. -/
theorem isAsymptoticallyNonexpansiveOn_iff_forall_nat {K : Set E} {T : E → E} :
    IsAsymptoticallyNonexpansiveOn K T ↔ ∃ k : ℕ → ℝ, Tendsto k atTop (nhds 1) ∧
      ∀ (n : ℕ) ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖T^[n] x - T^[n] y‖ ≤ k n * ‖x - y‖ := by
  refine ⟨fun ⟨k, hk_lim, hk⟩ ↦ ?_, fun ⟨k, hk_lim, hk⟩ ↦ ⟨k, hk_lim, fun n _ ↦ hk n⟩⟩
  refine ⟨fun n ↦ if n = 0 then 1 else k n, hk_lim.congr' ?_, fun n x hx y hy ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.one_le_iff_ne_zero.mp hn)).symm
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte]; exact hk n (Nat.one_le_iff_ne_zero.mpr hn0) hx hy

/-- Every asymptotically nonexpansive mapping on `K` admits a nonnegative modulus sequence
`k : ℕ → ℝ` converging to `1` that bounds all iterates `n : ℕ` on `K`. -/
theorem IsAsymptoticallyNonexpansiveOn.exists_nonneg_modulus {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyNonexpansiveOn K T) :
    ∃ k : ℕ → ℝ, (∀ n, 0 ≤ k n) ∧ Tendsto k atTop (nhds 1) ∧
      ∀ (n : ℕ) ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖T^[n] x - T^[n] y‖ ≤ k n * ‖x - y‖ := by
  obtain ⟨k, hk_lim, hk⟩ := isAsymptoticallyNonexpansiveOn_iff_forall_nat.mp hT
  refine ⟨fun n ↦ max (k n) 0, fun n ↦ le_max_right (k n) 0, ?_, fun n x hx y hy ↦ ?_⟩
  · have hmax := hk_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] at hmax
  · exact (hk n hx hy).trans (mul_le_mul_of_nonneg_right (le_max_left (k n) 0) (norm_nonneg _))

/-- Every mapping that is asymptotically nonexpansive on $K \subseteq E$ is continuous on $K$. -/
theorem IsAsymptoticallyNonexpansiveOn.continuousOn {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyNonexpansiveOn K T) : ContinuousOn T K := by
  obtain ⟨k, hk0, -, hk⟩ := hT.exists_nonneg_modulus
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (k 1 + 1), div_pos hε (by linarith [hk0 1]), fun y hy hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖T y - T x‖ ≤ k 1 * ‖y - x‖ := hk 1 hy hx
    _ ≤ k 1 * (ε / (k 1 + 1)) := mul_le_mul_of_nonneg_left hdist.le (hk0 1)
    _ < (k 1 + 1) * (ε / (k 1 + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by linarith [hk0 1]))
    _ = ε := mul_div_cancel₀ ε (by linarith [hk0 1])

end AsymptoticallyNonexpansiveBasic

section AsymptoticallyNonexpansiveNormed
variable {E : Type*} [NormedAddCommGroup E]

/-- Every nonexpansive self-map of $K$ is asymptotically nonexpansive on $K$ ($k_n \equiv 1$). -/
theorem IsNonexpansiveOn.isAsymptoticallyNonexpansiveOn {K : Set E} {T : E → E}
    (hT : IsNonexpansiveOn K T) (hMaps : MapsTo T K K) : IsAsymptoticallyNonexpansiveOn K T := by
  rw [isAsymptoticallyNonexpansiveOn_iff_forall_nat]
  refine ⟨fun _ ↦ 1, tendsto_const_nhds, fun n x hx y hy ↦ ?_⟩; rw [one_mul]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' T m x, Function.iterate_succ_apply' T m y]
    exact (isNonexpansiveOn_iff.mp hT (hMaps.iterate m hx) (hMaps.iterate m hy)).trans ih

/-- If $K \subseteq E$ is closed and $T$ is asymptotically nonexpansive on $K$, then
$K \cap \mathrm{Fix}(T)$ is closed in $E$. -/
theorem IsAsymptoticallyNonexpansiveOn.isClosed_fixedPointsOn {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyNonexpansiveOn K T) (hK : IsClosed K) : IsClosed (fixedPointsOn K T) := by
  have heq : fixedPointsOn K T = K ∩ (fun x ↦ T x - x) ⁻¹' {(0 : E)} := by
    ext x; simp [mem_fixedPointsOn_iff, Function.IsFixedPt, sub_eq_zero]
  rw [heq]
  exact (hT.continuousOn.sub continuousOn_id).preimage_isClosed_of_isClosed hK isClosed_singleton

/-- Multi-step asymptotic regularity: if $T$ is asymptotically regular on $K$, then
$\|T^{n + p}(x) - T^n(x)\| \to 0$ as $n \to \infty$ for all $x \in K$ and $p \in \mathbb{N}$. -/
theorem IsAsymptoticallyRegularOn.tendsto_norm_iterate_add_sub {K : Set E} {T : E → E}
    (hReg : IsAsymptoticallyRegularOn K T) {x : E} (hx : x ∈ K) (p : ℕ) :
    Tendsto (fun n ↦ ‖T^[n + p] x - T^[n] x‖) atTop (nhds 0) := by
  have h1 := isAsymptoticallyRegularOn_iff.mp hReg x hx
  induction p with
  | zero => simp
  | succ m ih =>
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (h1.comp (tendsto_add_atTop_nat m)).add ih)
    rw [← Nat.add_assoc, show T^[n + m + 1] x - T^[n] x =
      (T^[n + m + 1] x - T^[n + m] x) + (T^[n + m] x - T^[n] x) by abel]
    exact norm_add_le _ _

private lemma isFixedPt_of_tendsto_iterate {K : Set E} {T : E → E} (hMaps : MapsTo T K K)
    (hT : ContinuousOn T K) {y : E} (hyK : y ∈ K)
    (hy : Tendsto (fun m ↦ T^[m] y) atTop (nhds y)) : Function.IsFixedPt T y := by
  have hTy : Tendsto (fun m ↦ T (T^[m] y)) atTop (nhds (T y)) :=
    (hT y hyK).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy
      (Eventually.of_forall fun m ↦ hMaps.iterate m hyK))
  exact tendsto_nhds_unique hTy
    ((hy.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ Function.iterate_succ_apply' T m y)

private lemma isBounded_orbit_of_mem_fixedPointsOn {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyNonexpansiveOn K T) {x : E} (hx : x ∈ K) {q : E}
    (hq : q ∈ fixedPointsOn K T) : IsBounded (range fun n ↦ T^[n] x) := by
  obtain ⟨hqK, hqf⟩ := mem_fixedPointsOn_iff.mp hq
  obtain ⟨k, -, hk_lim, hk⟩ := hT.exists_nonneg_modulus
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto k hk_lim)
  refine isBounded_iff_forall_norm_le.mpr ⟨max M 0 * ‖x - q‖ + ‖q‖, ?_⟩; rintro _ ⟨n, rfl⟩
  have hkn : k n ≤ max M 0 := (le_abs_self (k n)).trans
    ((Real.norm_eq_abs (k n)).symm ▸ (hM (k n) (mem_range_self n)).trans (le_max_left M 0))
  calc ‖T^[n] x‖ = ‖(T^[n] x - q) + q‖ := by abel_nf
    _ ≤ ‖T^[n] x - q‖ + ‖q‖ := norm_add_le _ _
    _ = ‖T^[n] x - T^[n] q‖ + ‖q‖ := by rw [(hqf.iterate n).eq]
    _ ≤ max M 0 * ‖x - q‖ + ‖q‖ := add_le_add ((hk n hx hqK).trans
        (mul_le_mul_of_nonneg_right hkn (norm_nonneg _))) le_rfl

/-- Along any $K$-invariant orbit of an asymptotically nonexpansive map $T$ on $K$,
$\|T^n(x) - q\| \to \varphi(q)$ for every fixed point $q \in K \cap \mathrm{Fix}(T)$. -/
theorem IsAsymptoticallyNonexpansiveOn.tendsto_norm_iterate_sub_of_mem_fixedPointsOn {K : Set E}
    {T : E → E} (hT : IsAsymptoticallyNonexpansiveOn K T) (hMaps : MapsTo T K K) {x : E}
    (hx : x ∈ K) {q : E} (hq : q ∈ fixedPointsOn K T) :
    Tendsto (fun n ↦ ‖T^[n] x - q‖) atTop (nhds (asymptoticRadiusFun (fun n ↦ T^[n] x) q)) := by
  set u : ℕ → E := fun n ↦ T^[n] x
  obtain ⟨hqK, hqf⟩ := mem_fixedPointsOn_iff.mp hq
  have hbdd : IsBounded (range u) := isBounded_orbit_of_mem_fixedPointsOn hT hx hq
  obtain ⟨k, -, hk_lim, hk⟩ := hT.exists_nonneg_modulus
  have hlower (n : ℕ) : asymptoticRadiusFun u q ≤ ‖u n - q‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmul_lim : Tendsto (fun m ↦ k m * ‖u n - q‖) atTop (nhds ‖u n - q‖) := by
      simpa using hk_lim.mul_const ‖u n - q‖
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hmul_lim.eventually (Iio_mem_nhds (by linarith : ‖u n - q‖ < ‖u n - q‖ + ε)))
    refine asymptoticRadiusFun_le_of_eventually (by positivity) ⟨M + n, fun l hl ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    calc ‖u (M + n + d) - q‖ = ‖T^[M + d] (u n) - T^[M + d] q‖ := by
          rw [show M + n + d = (M + d) + n by omega, (hqf.iterate (M + d)).eq]; dsimp [u]
          rw [Function.iterate_add_apply]
      _ ≤ k (M + d) * ‖u n - q‖ := hk (M + d) (hMaps.iterate n hx) hqK
      _ ≤ ‖u n - q‖ + ε := (hM (M + d) (Nat.le_add_right M d)).le
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add_aux hbdd q (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlower n], by linarith [hN n hn]⟩

end AsymptoticallyNonexpansiveNormed

section GoebelKirkAndBose
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
  [CompleteSpace E]

private lemma mem_fixedPointsOn_of_iterate_radius_le {K : Set E} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) {T : E → E} (hMaps : MapsTo T K K)
    (hT : ContinuousOn T K) {v : ℕ → E} (hbdd : IsBounded (range v)) {y : E} (hyK : y ∈ K)
    (hcenter : y = asymptoticCenter hKne hKcl hKconv hbdd) {k : ℕ → ℝ}
    (hk_lim : Tendsto k atTop (nhds 1))
    (hle : ∀ p : ℕ, asymptoticRadiusFun v (T^[p] y) ≤ k p * asymptoticRadiusOn K v) :
    y ∈ fixedPointsOn K T := by
  have hrad : Tendsto (fun p ↦ asymptoticRadiusFun v (T^[p] y)) atTop
      (nhds (asymptoticRadiusOn K v)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hk_lim.mul_const (asymptoticRadiusOn K v))
      (fun p ↦ asymptoticRadiusOn_le hbdd (hMaps.iterate p hyK)) hle
  have hc_tend := tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun hKne hKcl hKconv hbdd
    (fun p ↦ hMaps.iterate p hyK) hrad
  rw [← hcenter] at hc_tend
  exact mem_fixedPointsOn_iff.mpr ⟨hyK, isFixedPt_of_tendsto_iterate hMaps hT hyK hc_tend⟩

/-- In a uniformly convex real Banach space $E$, the asymptotic center in a nonempty closed convex
set $K \subseteq E$ of any bounded $K$-invariant orbit of an asymptotically nonexpansive map $T$ on
$K$ belongs to $K \cap \mathrm{Fix}(T)$. -/
theorem IsAsymptoticallyNonexpansiveOn.asymptoticCenter_orbit_mem_fixedPointsOn {K : Set E}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyNonexpansiveOn K T) {x : E} (hx : x ∈ K)
    (hbdd : IsBounded (range fun n ↦ T^[n] x)) :
    asymptoticCenter hKne hKcl hKconv hbdd ∈ fixedPointsOn K T := by
  set u : ℕ → E := fun n ↦ T^[n] x; set z : E := asymptoticCenter hKne hKcl hKconv hbdd
  have hzK : z ∈ K := asymptoticCenter_mem hKne hKcl hKconv hbdd
  obtain ⟨k, hk0, hk_lim, hk⟩ := hT.exists_nonneg_modulus
  refine mem_fixedPointsOn_of_iterate_radius_le hKne hKcl hKconv hMaps hT.continuousOn hbdd hzK
    rfl hk_lim fun m ↦ ?_
  rw [← asymptoticRadiusFun_asymptoticCenter hKne hKcl hKconv hbdd]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add_aux hbdd z
    (div_pos hε (by linarith [hk0 m]) : 0 < ε / (k m + 1))
  refine asymptoticRadiusFun_le_of_eventually
    (by positivity [asymptoticRadiusFun_nonneg hbdd z, hk0 m]) ⟨N + m, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hkm_div : k m * (ε / (k m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith [hk0 m])]; linarith
  calc ‖u (N + m + j) - T^[m] z‖ = ‖T^[m] (u (N + j)) - T^[m] z‖ := by
        rw [show N + m + j = m + (N + j) by omega]; dsimp [u]; rw [Function.iterate_add_apply]
    _ ≤ k m * ‖u (N + j) - z‖ := hk m (hMaps.iterate (N + j) hx) hzK
    _ ≤ k m * (asymptoticRadiusFun u z + ε / (k m + 1)) :=
        mul_le_mul_of_nonneg_left (hN (N + j) (Nat.le_add_right N j)) (hk0 m)
    _ ≤ k m * asymptoticRadiusFun u z + ε := by linarith

/-- **Goebel--Kirk Fixed-Point Theorem** (Goebel--Kirk, 1972): in a uniformly convex real Banach
space $E$, every self-map $T$ of a nonempty, closed, convex, bounded subset $K \subseteq E$ that is
asymptotically nonexpansive on $K$ admits at least one fixed point in $K$. -/
theorem IsAsymptoticallyNonexpansiveOn.nonempty_fixedPointsOn {K : Set E} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyNonexpansiveOn K T) :
    (fixedPointsOn K T).Nonempty := by
  obtain ⟨x, hx⟩ := hKne
  have hbdd := hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx)
  exact ⟨asymptoticCenter ⟨x, hx⟩ hKcl hKconv hbdd,
    hT.asymptoticCenter_orbit_mem_fixedPointsOn ⟨x, hx⟩ hKcl hKconv hMaps hx hbdd⟩

variable [NormedSpace.HasWeaklyContinuousDualityMap E]

/-- Weak subsequential fixed-point identification (Bose, 1978): along an asymptotically regular
orbit of an asymptotically nonexpansive self-map of a closed convex set $K \subseteq E$, every weak
subsequential limit belongs to $K \cap \mathrm{Fix}(T)$. -/
theorem IsAsymptoticallyNonexpansiveOn.mem_fixedPointsOn_of_tendsto_subseq_toWeakSpace {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) {T : E → E} (hMaps : MapsTo T K K)
    (hT : IsAsymptoticallyNonexpansiveOn K T) (hReg : IsAsymptoticallyRegularOn K T) {x : E}
    (hx : x ∈ K) {φ : ℕ → ℕ} (hφ : StrictMono φ) {y_star : E}
    (hy : Tendsto (fun j ↦ toWeakSpace ℝ E (T^[φ j] x)) atTop (nhds (toWeakSpace ℝ E y_star))) :
    y_star ∈ fixedPointsOn K T := by
  set v : ℕ → E := fun j ↦ T^[φ j] x
  have hvK (j : ℕ) : v j ∈ K := hMaps.iterate (φ j) hx
  have hv_bdd : IsBounded (range v) := hy.isBounded_range_of_toWeakSpace
  have hyK : y_star ∈ K := hKconv.mem_of_tendsto_weak hKcl hvK hy
  have hv_rad := asymptoticRadiusFun_eq_asymptoticRadiusOn_of_tendsto_toWeakSpace hKcl hKconv hvK hy
  obtain ⟨k, hk0, hk_lim, hk⟩ := hT.exists_nonneg_modulus
  refine mem_fixedPointsOn_of_iterate_radius_le ⟨y_star, hyK⟩ hKcl hKconv hMaps hT.continuousOn
    hv_bdd hyK (eq_asymptoticCenter_of_mem_of_eq ⟨y_star, hyK⟩ hKcl hKconv hv_bdd hyK hv_rad)
    hk_lim fun p ↦ ?_
  rw [← hv_rad]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := exists_forall_norm_sub_le_add_aux hv_bdd y_star
    (div_pos (half_pos hε) (by linarith [hk0 p]) : 0 < (ε / 2) / (k p + 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (((hReg.tendsto_norm_iterate_add_sub hx p).comp hφ.tendsto_atTop).eventually
      (Iio_mem_nhds (half_pos hε)))
  refine asymptoticRadiusFun_le_of_eventually
    (by positivity [asymptoticRadiusFun_nonneg hv_bdd y_star, hk0 p])
    ⟨max N₁ N₂, fun j hj ↦ ?_⟩
  have hstep : ‖T^[φ j + p] x - T^[φ j] x‖ < ε / 2 := hN₂ j ((le_max_right N₁ N₂).trans hj)
  have hkp_div : k p * ((ε / 2) / (k p + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith [hk0 p])]; linarith
  calc ‖v j - T^[p] y_star‖
      = ‖(T^[φ j] x - T^[φ j + p] x) + (T^[p] (v j) - T^[p] y_star)‖ := by
        dsimp [v]; rw [Nat.add_comm (φ j) p, Function.iterate_add_apply, sub_add_sub_cancel]
    _ ≤ ‖T^[φ j + p] x - T^[φ j] x‖ + ‖T^[p] (v j) - T^[p] y_star‖ := by
        simpa [norm_sub_rev] using
          norm_add_le (T^[φ j] x - T^[φ j + p] x) (T^[p] (v j) - T^[p] y_star)
    _ ≤ ε / 2 + k p * (asymptoticRadiusFun v y_star + (ε / 2) / (k p + 1)) :=
        add_le_add hstep.le ((hk p (hvK j) hyK).trans
          (mul_le_mul_of_nonneg_left (hN₁ j ((le_max_left N₁ N₂).trans hj)) (hk0 p)))
    _ ≤ k p * asymptoticRadiusFun v y_star + ε := by linarith

/-- **Bose's Weak Convergence Theorem (Asymptotic Center Form)** (Bose, 1978): in a uniformly
convex real Banach space $E$ admitting a weakly continuous duality mapping, for every nonempty,
closed, convex, bounded $K \subseteq E$ and every asymptotically regular, asymptotically
nonexpansive self-map $T$ of $K$, $(T^n(x))$ ($x \in K$) converges weakly to its asymptotic center
in $K$. -/
theorem IsAsymptoticallyNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter {K : Set E}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyNonexpansiveOn K T)
    (hReg : IsAsymptoticallyRegularOn K T) {x : E} (hx : x ∈ K) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x)) atTop (nhds (toWeakSpace ℝ E
      (asymptoticCenter hKne hKcl hKconv
        (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx))))) := by
  set u : ℕ → E := fun n ↦ T^[n] x
  have huK (n : ℕ) : u n ∈ K := hMaps.iterate n hx
  have hu_bdd : IsBounded (range u) := hKbdd.subset (range_subset_iff.mpr huK)
  set x_star : E := asymptoticCenter hKne hKcl hKconv hu_bdd
  have hx_star_fp := hT.asymptoticCenter_orbit_mem_fixedPointsOn hKne hKcl hKconv hMaps hx hu_bdd
  refine (tendsto_toWeakSpace_of_forall_subseq hKcl hKconv hKbdd huK fun y_star φ hφ hy ↦ ?_).2
  have hy_star_fp := hT.mem_fixedPointsOn_of_tendsto_subseq_toWeakSpace hKcl hKconv hMaps hReg hx
    hφ hy
  by_contra hne
  have hsub_bdd : IsBounded (range (u ∘ φ)) := hy.isBounded_range_of_toWeakSpace
  have hrad_x : asymptoticRadiusFun (u ∘ φ) x_star = asymptoticRadiusFun u x_star := by
    rw [asymptoticRadiusFun_eq_limsup hsub_bdd x_star]
    exact ((hT.tendsto_norm_iterate_sub_of_mem_fixedPointsOn hMaps hx hx_star_fp).comp
      hφ.tendsto_atTop).limsup_eq
  have hrad_y : asymptoticRadiusFun (u ∘ φ) y_star = asymptoticRadiusFun u y_star := by
    rw [asymptoticRadiusFun_eq_limsup hsub_bdd y_star]
    exact ((hT.tendsto_norm_iterate_sub_of_mem_fixedPointsOn hMaps hx hy_star_fp).comp
      hφ.tendsto_atTop).limsup_eq
  have hlt : asymptoticRadiusFun (u ∘ φ) y_star < asymptoticRadiusFun (u ∘ φ) x_star :=
    asymptoticRadiusFun_lt_of_tendsto_toWeakSpace hy (Ne.symm hne)
  rw [hrad_y, hrad_x, asymptoticRadiusFun_asymptoticCenter hKne hKcl hKconv hu_bdd] at hlt
  exact lt_irrefl _
    (hlt.trans_le (asymptoticRadiusOn_le hu_bdd (mem_fixedPointsOn_iff.mp hy_star_fp).1))

/-- **Bose's Weak Convergence Theorem** (Bose, 1978): in a uniformly convex real Banach space $E$
admitting a weakly continuous duality mapping, for every nonempty, closed, convex, bounded
$K \subseteq E$, every asymptotically regular, asymptotically nonexpansive self-map $T$ of $K$, and
every $x \in K$, $(T^n(x))_{n \in \mathbb{N}}$ converges weakly to a fixed point in
$K \cap \mathrm{Fix}(T)$. -/
theorem IsAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace {K : Set E}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyNonexpansiveOn K T)
    (hReg : IsAsymptoticallyRegularOn K T) {x : E} (hx : x ∈ K) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x)) atTop (nhds (toWeakSpace ℝ E x_star)) :=
  ⟨asymptoticCenter hKne hKcl hKconv
      (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx)),
    hT.asymptoticCenter_orbit_mem_fixedPointsOn hKne hKcl hKconv hMaps hx
      (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx)),
    hT.tendsto_toWeakSpace_asymptoticCenter hKne hKcl hKconv hKbdd hMaps hReg hx⟩

end GoebelKirkAndBose

section GoebelKirkWitness

/-- Auxiliary cumulative weight $a_m = \frac{1}{2} + \frac{1}{2 \cdot 2^m}$ for Goebel--Kirk's
shift on $\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def goebelKirkAuxWeight (m : ℕ) : ℝ := 1 / 2 + 1 / (2 * (2 : ℝ) ^ m)

/-- Definitional equality for `goebelKirkAuxWeight`. -/
theorem goebelKirkAuxWeight_def :
    goebelKirkAuxWeight = fun m : ℕ ↦ 1 / 2 + 1 / (2 * (2 : ℝ) ^ m) := by rfl

/-- Pointwise evaluation formula for `goebelKirkAuxWeight`. -/
@[simp, grind =]
theorem goebelKirkAuxWeight_apply (m : ℕ) :
    goebelKirkAuxWeight m = 1 / 2 + 1 / (2 * (2 : ℝ) ^ m) := by rfl

/-- Step-ratio weight $b_m = a_{m + 1} / a_m \in (0, 1)$ for Goebel--Kirk's shift on
$\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def goebelKirkWeight (m : ℕ) : ℝ :=
  goebelKirkAuxWeight (m + 1) / goebelKirkAuxWeight m

/-- Definitional equality for `goebelKirkWeight`. -/
theorem goebelKirkWeight_def :
    goebelKirkWeight = fun m : ℕ ↦ goebelKirkAuxWeight (m + 1) / goebelKirkAuxWeight m := by rfl

/-- Pointwise evaluation formula for `goebelKirkWeight`. -/
@[simp, grind =]
theorem goebelKirkWeight_apply (m : ℕ) :
    goebelKirkWeight m = goebelKirkAuxWeight (m + 1) / goebelKirkAuxWeight m := by rfl

private lemma half_lt_goebelKirkAuxWeight (m : ℕ) : 1 / 2 < goebelKirkAuxWeight m := by
  rw [goebelKirkAuxWeight_apply]; linarith [show (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ m) by positivity]

private lemma goebelKirkAuxWeight_pos (m : ℕ) : 0 < goebelKirkAuxWeight m :=
  (by positivity : (0 : ℝ) < 1 / 2).trans (half_lt_goebelKirkAuxWeight m)

private lemma goebelKirkAuxWeight_antitone : Antitone goebelKirkAuxWeight := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [goebelKirkAuxWeight_apply, goebelKirkAuxWeight_apply]
  have hp : (0 : ℝ) < 2 * (2 : ℝ) ^ m := by positivity
  have hle : 2 * (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) m]
  linarith [one_div_le_one_div_of_le hp hle]

private lemma goebelKirkWeight_nonneg (m : ℕ) : 0 ≤ goebelKirkWeight m :=
  div_nonneg (goebelKirkAuxWeight_pos (m + 1)).le (goebelKirkAuxWeight_pos m).le

private lemma goebelKirkWeight_le_one (m : ℕ) : goebelKirkWeight m ≤ 1 := by
  rw [goebelKirkWeight_apply, div_le_one (goebelKirkAuxWeight_pos m)]
  exact goebelKirkAuxWeight_antitone (Nat.le_succ m)

private lemma tendsto_two_mul_goebelKirkAuxWeight :
    Tendsto (fun m : ℕ ↦ 2 * goebelKirkAuxWeight m) atTop (nhds 1) := by
  have heq : (fun m : ℕ ↦ 2 * goebelKirkAuxWeight m) = fun m : ℕ ↦ 1 + (1 / 2 : ℝ) ^ m := by
    ext m; rw [goebelKirkAuxWeight_apply, one_div_pow]; field_simp
  rw [heq]; simpa using tendsto_const_nhds.add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))

/-- Telescoping product identity $\prod_{m = 0}^{n - 1} b_m = a_n$ for Goebel--Kirk's weights. -/
theorem prod_goebelKirkWeight (n : ℕ) :
    ∏ m ∈ Finset.range n, goebelKirkWeight m = goebelKirkAuxWeight n := by
  induction n with
  | zero => simp; norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, goebelKirkWeight_apply,
      mul_div_cancel₀ _ (goebelKirkAuxWeight_pos k).ne']

private noncomputable def goebelKirkCoord (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (x 0) ^ 2
  | m + 2 => goebelKirkWeight m * x (m + 1)

private lemma sum_shift_rpow_two_le {u v : ℕ → ℝ} (p : ℕ) {C : ℝ}
    (hshift : ∀ k : ℕ, ‖u (p + k)‖ ≤ C * ‖v k‖) (s : Finset ℕ) :
    ∑ i ∈ s, ‖u i‖ ^ (2 : ℝ≥0∞).toReal ≤ (∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal) +
      C ^ 2 * ∑ k ∈ Finset.range (s.sup id + 1), ‖v k‖ ^ (2 : ℝ≥0∞).toReal := by
  set N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (p + N) := fun i hi ↦
    Finset.mem_range.mpr (by have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi; omega)
  calc ∑ i ∈ s, ‖u i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ Finset.range (p + N), ‖u i‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal) +
          ∑ k ∈ Finset.range N, ‖u (p + k)‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_range_add _ p N
    _ ≤ (∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal) +
          C ^ 2 * ∑ k ∈ Finset.range N, ‖v k‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.mul_sum]; refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
        nlinarith [hshift k, norm_nonneg (u (p + k)), (norm_nonneg _).trans (hshift k)]

private lemma memℓp_goebelKirkCoord (x : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (goebelKirkCoord x) 2 := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen' (C := ‖x 0‖ ^ 4 + ‖x‖ ^ (2 : ℝ)) fun s ↦ ?_
  have h1 := sum_shift_rpow_two_le (u := goebelKirkCoord x) (v := fun k ↦ x (k + 1)) (C := 1) 2
    (fun m ↦ by
      rw [show 2 + m = m + 2 by omega, one_mul]; change ‖goebelKirkWeight m * x (m + 1)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (goebelKirkWeight_nonneg m)]
      exact mul_le_of_le_one_left (norm_nonneg _) (goebelKirkWeight_le_one m)) s
  have h0 : ∑ i ∈ Finset.range 2, ‖goebelKirkCoord x i‖ ^ (2 : ℝ≥0∞).toReal = ‖x 0‖ ^ 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, ENNReal.toReal_ofNat, Real.rpow_two,
      Real.rpow_two]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(x 0) ^ 2‖ ^ 2 = ‖x 0‖ ^ 4
    rw [norm_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x 0)),
      ← sq_abs (x 0)]
    ring
  have htail : ∑ k ∈ Finset.range (s.sup id + 1), ‖x (k + 1)‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖x‖ ^ (2 : ℝ) := by
    have hsum := lp.sum_rpow_le_norm_rpow hp2 x (Finset.range (s.sup id + 1 + 1))
    rw [Finset.sum_range_succ' _ (s.sup id + 1), ENNReal.toReal_ofNat] at hsum
    rw [ENNReal.toReal_ofNat]
    linarith [Real.rpow_nonneg (norm_nonneg (x 0)) (2 : ℝ)]
  rw [h0, one_pow, one_mul] at h1; linarith

/-- **Goebel--Kirk's Nonlinear Shift Mapping** on $\ell^2(\mathbb{N}; \mathbb{R})$ (Goebel--Kirk,
1972), given by $(g(x))_0 = 0$, $(g(x))_1 = x_0^2$, and $(g(x))_{m + 2} = b_m x_{m + 1}$. -/
noncomputable def goebelKirkMap (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨goebelKirkCoord x, memℓp_goebelKirkCoord x⟩

/-- Definitional equality for `goebelKirkMap` on coordinate functions. -/
theorem goebelKirkMap_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (goebelKirkMap x : ℕ → ℝ) = fun i ↦ match i with
      | 0 => 0
      | 1 => (x 0) ^ 2
      | m + 2 => goebelKirkWeight m * x (m + 1) := by ext (_ | _ | m) <;> rfl

/-- Coordinate `0` of `goebelKirkMap x` vanishes. -/
@[simp, grind =]
theorem goebelKirkMap_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) : goebelKirkMap x 0 = 0 := by rfl

/-- Coordinate `1` of `goebelKirkMap x` equals `(x 0) ^ 2`. -/
@[simp, grind =]
theorem goebelKirkMap_apply_one (x : lp (fun _ : ℕ ↦ ℝ) 2) : goebelKirkMap x 1 = (x 0) ^ 2 := by
  rfl

/-- Coordinate `m + 2` of `goebelKirkMap x` equals `goebelKirkWeight m * x (m + 1)`. -/
@[simp, grind =]
theorem goebelKirkMap_apply_add_two (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    goebelKirkMap x (m + 2) = goebelKirkWeight m * x (m + 1) := by rfl

/-- `goebelKirkMap` fixes the origin `0`. -/
@[simp]
theorem goebelKirkMap_zero : goebelKirkMap 0 = 0 := by ext (_ | _ | m) <;> simp

private lemma norm_lp_two_le_of_shift_le {u v : lp (fun _ : ℕ ↦ ℝ) 2} (p : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hzero : ∀ i < p, u i = 0) (hshift : ∀ k : ℕ, ‖u (p + k)‖ ≤ C * ‖v k‖) :
    ‖u‖ ≤ C * ‖v‖ := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp2 (mul_nonneg hC (norm_nonneg v)) fun s ↦ ?_
  have h1 := sum_shift_rpow_two_le p hshift s
  have hz : ∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [hzero i (Finset.mem_range.mp hi), norm_zero, Real.zero_rpow hp2.ne']
  rw [hz, zero_add] at h1
  exact h1.trans
    ((mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp2 v _) (sq_nonneg C)).trans_eq
      (by rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, mul_pow]))

/-- `goebelKirkMap` maps the closed unit ball $B = \overline{B}(0, 1) \subseteq
\ell^2(\mathbb{N}; \mathbb{R})$ into itself. -/
theorem mapsTo_goebelKirkMap_closedBall :
    MapsTo goebelKirkMap (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (Metric.closedBall 0 1) := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hx0_abs : |x 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0).trans hx
  have hnorm : ‖goebelKirkMap x‖ ≤ 1 * ‖x‖ := by
    refine norm_lp_two_le_of_shift_le 1 zero_le_one (fun i hi ↦ ?_) (fun k ↦ ?_)
    · obtain rfl : i = 0 := by omega
      exact goebelKirkMap_apply_zero x
    · rw [one_mul]; rcases k with _ | m
      · rw [Nat.add_zero, goebelKirkMap_apply_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (x 0)]
      · rw [show 1 + (m + 1) = m + 2 by omega, goebelKirkMap_apply_add_two, norm_mul,
          Real.norm_of_nonneg (goebelKirkWeight_nonneg m)]
        exact mul_le_of_le_one_left (norm_nonneg _) (goebelKirkWeight_le_one m)
  linarith

private lemma goebelKirkMap_iterate_succ_coord (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (∀ i < m + 1, (goebelKirkMap^[m + 1] x) i = 0) ∧
    (goebelKirkMap^[m + 1] x) (m + 1) = goebelKirkAuxWeight m * (x 0) ^ 2 ∧
    (∀ r : ℕ, (goebelKirkMap^[m + 1] x) (m + 2 + r) =
      (goebelKirkAuxWeight (r + m + 1) / goebelKirkAuxWeight r) * x (r + 1)) := by
  induction m with
  | zero =>
    refine ⟨fun i hi ↦ ?_, ?_, fun r ↦ ?_⟩
    · obtain rfl : i = 0 := by omega
      exact goebelKirkMap_apply_zero x
    · rw [Function.iterate_one, goebelKirkMap_apply_one, goebelKirkAuxWeight_apply]; norm_num
    · rw [Function.iterate_one, show 0 + 2 + r = r + 2 by omega, goebelKirkMap_apply_add_two,
        goebelKirkWeight_apply, show r + 0 + 1 = r + 1 by omega]
  | succ k ih =>
    obtain ⟨ih_lt, ih_eq, ih_gt⟩ := ih
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Function.iterate_succ_apply' goebelKirkMap (k + 1) x]
    refine ⟨fun i hi ↦ ?_, ?_, fun r ↦ ?_⟩
    · rcases i with _ | _ | j
      · exact goebelKirkMap_apply_zero _
      · rw [goebelKirkMap_apply_one, ih_lt 0 (by omega)]; norm_num
      · rw [goebelKirkMap_apply_add_two, ih_lt (j + 1) (by omega), mul_zero]
    · rw [show k + 1 + 1 = k + 2 from rfl, goebelKirkMap_apply_add_two, ih_eq,
        goebelKirkWeight_apply, ← mul_assoc, div_mul_cancel₀ _ (goebelKirkAuxWeight_pos k).ne']
    · rw [show (k + 1) + 2 + r = (k + 1 + r) + 2 by omega, goebelKirkMap_apply_add_two,
        show k + 1 + r + 1 = k + 2 + r by omega, ih_gt r, goebelKirkWeight_apply,
        show k + 1 + r = r + k + 1 by omega, show r + (k + 1) + 1 = r + k + 1 + 1 by omega,
        ← mul_assoc, div_mul_div_cancel₀ (goebelKirkAuxWeight_pos (r + k + 1)).ne']

/-- `goebelKirkMap` is asymptotically nonexpansive on the closed unit ball
$B = \overline{B}(0, 1) \subseteq \ell^2(\mathbb{N}; \mathbb{R})$, with modulus
$k_n = 2 a_{n - 1} \to 1$. -/
theorem isAsymptoticallyNonexpansiveOn_goebelKirkMap_closedBall :
    IsAsymptoticallyNonexpansiveOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      goebelKirkMap := by
  refine ⟨fun n ↦ 2 * goebelKirkAuxWeight (n - 1), ?_, fun n hn x hx y hy ↦ ?_⟩
  · have hshift : (fun n : ℕ ↦ 2 * goebelKirkAuxWeight (n + 1 - 1)) =
        fun n : ℕ ↦ 2 * goebelKirkAuxWeight n := by ext n; simp
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    rw [hshift]; exact tendsto_two_mul_goebelKirkAuxWeight
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simp only [Nat.add_sub_cancel]; rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hx0 : |x 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0).trans hx
    have hy0 : |y 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y 0).trans hy
    obtain ⟨hx_lt, hx_eq, hx_gt⟩ := goebelKirkMap_iterate_succ_coord m x
    obtain ⟨hy_lt, hy_eq, hy_gt⟩ := goebelKirkMap_iterate_succ_coord m y
    have h2am_ge1 : 1 ≤ 2 * goebelKirkAuxWeight m := by linarith [half_lt_goebelKirkAuxWeight m]
    refine norm_lp_two_le_of_shift_le (m + 1) (by positivity) (fun i hi ↦ ?_) (fun k ↦ ?_)
    · simp only [FunLike.coe_sub, Pi.sub_apply, hx_lt i hi, hy_lt i hi, sub_self]
    · rcases k with _ | r
      · simp only [Nat.add_zero, FunLike.coe_sub, Pi.sub_apply, hx_eq, hy_eq, Real.norm_eq_abs]
        have hfac : goebelKirkAuxWeight m * (x 0) ^ 2 - goebelKirkAuxWeight m * (y 0) ^ 2 =
            goebelKirkAuxWeight m * (x 0 + y 0) * (x 0 - y 0) := by ring
        have hsum_le : |x 0 + y 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        rw [hfac, abs_mul, abs_mul, abs_of_pos (goebelKirkAuxWeight_pos m)]
        calc goebelKirkAuxWeight m * |x 0 + y 0| * |x 0 - y 0|
            ≤ goebelKirkAuxWeight m * 2 * |x 0 - y 0| := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum_le (goebelKirkAuxWeight_pos m).le) (abs_nonneg _)
          _ = 2 * goebelKirkAuxWeight m * |x 0 - y 0| := by ring
      · rw [show m + 1 + (r + 1) = m + 2 + r by omega]
        simp only [FunLike.coe_sub, Pi.sub_apply, hx_gt r, hy_gt r, ← mul_sub, norm_mul]
        have hrat_nonneg : 0 ≤ goebelKirkAuxWeight (r + m + 1) / goebelKirkAuxWeight r :=
          div_nonneg (goebelKirkAuxWeight_pos _).le (goebelKirkAuxWeight_pos _).le
        have hrat_le1 : goebelKirkAuxWeight (r + m + 1) / goebelKirkAuxWeight r ≤ 1 :=
          (div_le_one (goebelKirkAuxWeight_pos r)).mpr
            (goebelKirkAuxWeight_antitone (by omega : r ≤ r + m + 1))
        rw [Real.norm_of_nonneg hrat_nonneg]
        exact mul_le_mul (hrat_le1.trans h2am_ge1) le_rfl (norm_nonneg _) (by positivity)

/-- The fixed-point locus of `goebelKirkMap` on the closed unit ball of
$\ell^2(\mathbb{N}; \mathbb{R})$ is $\{0\}$. -/
theorem fixedPointsOn_goebelKirkMap_closedBall :
    fixedPointsOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) goebelKirkMap = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext n; induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simpa using (congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hfp).symm
    · have h0 : x 0 = 0 := ih 0 (by omega)
      simpa [h0] using (congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 1) hfp).symm
    · have hm1 : x (m + 1) = 0 := ih (m + 1) (by omega)
      simpa [hm1] using (congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v (m + 2)) hfp).symm

/-- `goebelKirkMap` is **not** nonexpansive on $\overline{B}(0, 1) \subseteq
\ell^2(\mathbb{N}; \mathbb{R})$: at $u = e_0$ and $v = \frac{3}{4} e_0$,
$\|g(u) - g(v)\|_2 \ge \frac{7}{16} > \frac{1}{4} = \|u - v\|_2$. -/
theorem not_isNonexpansiveOn_goebelKirkMap_closedBall :
    ¬ IsNonexpansiveOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) goebelKirkMap := by
  intro hne
  set u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (3 / 4 : ℝ)
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  have huB : u ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single hp]; norm_num
  have hvB : v ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single hp]; norm_num
  have huv_eq : u - v = lp.single 2 0 (1 / 4 : ℝ) := by
    ext (_ | m) <;> simp [u, v, lp.single_apply]; norm_num
  have huv_norm : ‖u - v‖ = 1 / 4 := by rw [huv_eq, lp.norm_single hp]; norm_num
  have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (goebelKirkMap u - goebelKirkMap v) 1
  have hguv1 : ‖(goebelKirkMap u - goebelKirkMap v) 1‖ = 7 / 16 := by
    simp only [FunLike.coe_sub, Pi.sub_apply, goebelKirkMap_apply_one, u, v, lp.single_apply,
      Pi.single_eq_same, Real.norm_eq_abs]; norm_num
  linarith [isNonexpansiveOn_iff.mp hne huB hvB]

/-- `goebelKirkMap` is **not** asymptotically regular on $\overline{B}(0, 1) \subseteq
\ell^2(\mathbb{N}; \mathbb{R})$: $\|g^{n + 1}(e_0) - g^n(e_0)\|_2 \ge \frac{1}{2}$ for all $n$. -/
theorem not_isAsymptoticallyRegularOn_goebelKirkMap_closedBall :
    ¬ IsAsymptoticallyRegularOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) goebelKirkMap := by
  intro hreg; set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀B : e₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hstep_ge (n : ℕ) : (1 / 2 : ℝ) ≤ ‖goebelKirkMap^[n + 1] e₀ - goebelKirkMap^[n] e₀‖ := by
    rcases n with _ | m
    · have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (goebelKirkMap^[1] e₀ - goebelKirkMap^[0] e₀) 1
      have hval : ‖(goebelKirkMap^[1] e₀ - goebelKirkMap^[0] e₀) 1‖ = 1 := by
        simp [e₀, lp.single_apply]
      linarith
    · have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (goebelKirkMap^[(m + 1) + 1] e₀ - goebelKirkMap^[m + 1] e₀) (m + 2)
      obtain ⟨_, h_eq_succ, _⟩ := goebelKirkMap_iterate_succ_coord (m + 1) e₀
      obtain ⟨_, _, h_gt_m⟩ := goebelKirkMap_iterate_succ_coord m e₀
      have h1 : (goebelKirkMap^[(m + 1) + 1] e₀) (m + 2) = goebelKirkAuxWeight (m + 1) := by
        simpa [e₀, lp.single_apply] using h_eq_succ
      have h2 : (goebelKirkMap^[m + 1] e₀) (m + 2) = 0 := by
        simpa [e₀, lp.single_apply] using h_gt_m 0
      have hval : ‖(goebelKirkMap^[(m + 1) + 1] e₀ - goebelKirkMap^[m + 1] e₀) (m + 2)‖ =
          goebelKirkAuxWeight (m + 1) := by
        rw [FunLike.coe_sub, Pi.sub_apply, h1, h2, sub_zero, Real.norm_eq_abs,
          abs_of_pos (goebelKirkAuxWeight_pos (m + 1))]
      linarith [half_lt_goebelKirkAuxWeight (m + 1)]
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
    (isAsymptoticallyRegularOn_iff.mp hreg e₀ he₀B) (Eventually.of_forall hstep_ge)]

end GoebelKirkWitness
