module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The Browder--Göhde--Kirk Fixed-Point Theorem and Strong Convergence of Krasnoselskii Iterations

This module develops Edelstein's asymptotic radius and asymptotic center theory, the
Browder--Göhde--Kirk fixed-point theorem, Krasnoselskii--Edelstein--Ishikawa asymptotic regularity,
and strong convergence of Krasnoselskii iterations in uniformly convex Banach and real Hilbert
spaces:

- Edelstein's eventual norm bounds `eventualNormBounds`, asymptotic radius functional
  `asymptoticRadiusFun`, subset asymptotic radius `asymptoticRadiusOn`, $1$-Lipschitz continuity,
  orbit nonincrease, and unique asymptotic centers `existsUnique_asymptoticCenter` /
  `asymptoticCenter`.
- The Browder--Göhde--Kirk theorem (`IsNonexpansiveOn.nonempty_fixedPointsOn`, pairing with
  `IsNonexpansiveOn.isClosed_fixedPointsOn` and `IsNonexpansiveOn.convex_fixedPointsOn` from
  `KrasnoselskiiAveraging`) and `nonempty_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg`.
- Interior-combination uniform convexity (`exists_forall_closed_ball_combo_le_one_sub`) and
  Krasnoselskii--Edelstein--Ishikawa asymptotic regularity.
- Petryshyn demicompactness (`IsDemicompactOn`), Senter--Dotson Condition I
  (`SatisfiesConditionIOn`), separating witnesses on $[-1, 1]$, $[0, 1]$, and
  $\ell^\infty(\mathbb{N})$, and strong Krasnoselskii convergence theorems.

## Main declarations

- `eventualNormBounds`, `asymptoticRadiusFun`, `asymptoticRadiusOn`,
  `lipschitzWith_asymptoticRadiusFun`, `continuous_asymptoticRadiusFun`,
  `asymptoticRadiusFun_orbit_apply_le`, `existsUnique_asymptoticCenter`, `asymptoticCenter`
- `IsNonexpansiveOn.nonempty_fixedPointsOn`,
  `nonempty_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg`,
  `exists_forall_closed_ball_combo_le_one_sub`,
  `IsNonexpansiveOn.isAsymptoticallyRegularOn_krasnoselskiiAvg`,
  `IsNonexpansiveOn.isAsymptoticallyRegularOn_krasnoselskiiAvg_of_isBounded`,
  `isAsymptoticallyRegularOn_krasnoselskiiAvg_of_isNonexpansiveOn`
- `IsDemicompactOn`, `SatisfiesConditionIOn`, `quadSlipMap`,
  `exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn_of_avg`,
  `IsNonexpansiveOn.exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn`,
  `exists_fixedPoint_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn_of_avg`,
  `IsNonexpansiveOn.exists_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn`,
  `IsStrictlyPseudocontractiveOn.exists_fixedPoint_tendsto_of_isDemicompactOn`,
  `IsStrictlyPseudocontractiveOn.exists_fixedPoint_tendsto_of_satisfiesConditionIOn`,
  `tendsto_krasnoselskiiAvg_neg_Icc`

## References

* Asrifa Sultana, *Weak convergence of the iterations for asymptotically $G$-nonexpansive maps
  on Banach spaces with a graph*, arXiv:2202.12728 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Set

section AsymptoticRadius

variable {E : Type*} [NormedAddCommGroup E]

/-- Nonnegative eventual norm upper bounds $\{R \ge 0 \mid \exists N,\, \forall n \ge N,\,
\|x_n - y\| \le R\}$ of $(x_n - y)_{n \in \mathbb{N}}$ in a normed additive commutative group. -/
def eventualNormBounds (x : ℕ → E) (y : E) : Set ℝ :=
  {R : ℝ | 0 ≤ R ∧ ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R}

/-- Definitional equality for `eventualNormBounds`. -/
theorem eventualNormBounds_def (x : ℕ → E) (y : E) :
    eventualNormBounds x y = {R : ℝ | 0 ≤ R ∧ ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R} := rfl

/-- Membership characterization of `eventualNormBounds` in terms of nonnegativity and an eventual
norm upper bound. -/
@[simp, grind =]
theorem mem_eventualNormBounds_iff {x : ℕ → E} {y : E} {R : ℝ} :
    R ∈ eventualNormBounds x y ↔ 0 ≤ R ∧ ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R := Iff.rfl

/-- Edelstein's asymptotic radius functional $\varphi(y) = \inf \mathcal{B}(y)$ of
$(x_n)_{n \in \mathbb{N}}$ in $E$, bounded below by $0$ and nonempty whenever $(x_n)$ is bounded. -/
noncomputable def asymptoticRadiusFun (x : ℕ → E) (y : E) : ℝ := sInf (eventualNormBounds x y)

/-- Definitional equality for `asymptoticRadiusFun`. -/
theorem asymptoticRadiusFun_def (x : ℕ → E) (y : E) :
    asymptoticRadiusFun x y = sInf (eventualNormBounds x y) := rfl

/-- The asymptotic radius $r(C, (x_n)) = \inf_{y \in C} \varphi(y)$ relative to $C \subseteq E$,
valued in $[0, \infty)$ when $C$ is nonempty and $(x_n)$ is bounded. -/
noncomputable def asymptoticRadiusOn (C : Set E) (x : ℕ → E) : ℝ :=
  sInf (asymptoticRadiusFun x '' C)

/-- Definitional equality for `asymptoticRadiusOn`. -/
theorem asymptoticRadiusOn_def (C : Set E) (x : ℕ → E) :
    asymptoticRadiusOn C x = sInf (asymptoticRadiusFun x '' C) := rfl

private lemma bddBelow_eventualNormBounds (x : ℕ → E) (y : E) :
    BddBelow (eventualNormBounds x y) := ⟨0, fun _ hR ↦ hR.1⟩

private lemma nonempty_eventualNormBounds {x : ℕ → E} (hx : IsBounded (range x)) (y : E) :
    (eventualNormBounds x y).Nonempty := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  exact ⟨max M 0 + ‖y‖, add_nonneg (le_max_right M 0) (norm_nonneg y), 0, fun n _ ↦
    (norm_sub_le (x n) y).trans
      (add_le_add ((hM (x n) (mem_range_self n)).trans (le_max_left M 0)) le_rfl)⟩

private lemma asymptoticRadiusFun_le {x : ℕ → E} {y : E} {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R) : asymptoticRadiusFun x y ≤ R :=
  csInf_le (bddBelow_eventualNormBounds x y) ⟨hR₀, hR⟩

/-- For any bounded sequence $(x_n)_{n \in \mathbb{N}}$ in $E$, $\varphi(y) \ge 0$ for all $y$. -/
theorem asymptoticRadiusFun_nonneg {x : ℕ → E} (hx : IsBounded (range x)) (y : E) :
    0 ≤ asymptoticRadiusFun x y :=
  le_csInf (nonempty_eventualNormBounds hx y) fun _ hR ↦ hR.1

private lemma exists_forall_norm_sub_le_add {x : ℕ → E} (hx : IsBounded (range x)) (y : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ asymptoticRadiusFun x y + ε := by
  have hlt : sInf (eventualNormBounds x y) < asymptoticRadiusFun x y + ε := by
    rw [← asymptoticRadiusFun_def]; linarith
  obtain ⟨R, ⟨_, N, hN⟩, hRlt⟩ :=
    (csInf_lt_iff (bddBelow_eventualNormBounds x y) (nonempty_eventualNormBounds hx y)).mp hlt
  exact ⟨N, fun n hn ↦ (hN n hn).trans hRlt.le⟩

/-- For any bounded sequence $(x_n)_{n \in \mathbb{N}}$ in a normed additive commutative group $E$,
Edelstein's asymptotic radius functional $\varphi$ is $1$-Lipschitz on $E$. -/
theorem lipschitzWith_asymptoticRadiusFun {x : ℕ → E} (hx : IsBounded (range x)) :
    LipschitzWith 1 (asymptoticRadiusFun x) := by
  have hside : ∀ u v : E, asymptoticRadiusFun x u ≤ asymptoticRadiusFun x v + ‖u - v‖ := fun u v ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add hx v hε
      refine asymptoticRadiusFun_le
        (by linarith [asymptoticRadiusFun_nonneg hx v, norm_nonneg (u - v)]) ⟨N, fun n hn ↦ ?_⟩
      calc ‖x n - u‖ = ‖(x n - v) + (v - u)‖ := by abel_nf
        _ ≤ ‖x n - v‖ + ‖v - u‖ := norm_add_le _ _
        _ ≤ asymptoticRadiusFun x v + ‖u - v‖ + ε := by rw [norm_sub_rev v u]; linarith [hN n hn]
  refine LipschitzWith.of_dist_le_mul (K := 1) fun y z ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, abs_sub_le_iff]
  refine ⟨by linarith [hside y z], ?_⟩
  have hzy := hside z y; rw [norm_sub_rev] at hzy; linarith

/-- For any bounded sequence $(x_n)_{n \in \mathbb{N}}$ in a normed additive commutative group $E$,
Edelstein's asymptotic radius functional $\varphi$ is continuous on $E$. -/
theorem continuous_asymptoticRadiusFun {x : ℕ → E} (hx : IsBounded (range x)) :
    Continuous (asymptoticRadiusFun x) := (lipschitzWith_asymptoticRadiusFun hx).continuous

/-- Along any bounded Picard orbit $(T^n(x_0))_{n \in \mathbb{N}}$ ($x_0 \in C$) of $T : E \to E$
with $T(C) \subseteq C$ nonexpansive on $C$, $\varphi(T(y)) \le \varphi(y)$ for all $y \in C$. -/
theorem asymptoticRadiusFun_orbit_apply_le {C : Set E} {T : E → E} (hMaps : MapsTo T C C)
    (hT : IsNonexpansiveOn C T) {x₀ : E} (hx₀ : x₀ ∈ C) (hbdd : IsBounded (range fun n ↦ T^[n] x₀))
    {y : E} (hy : y ∈ C) :
    asymptoticRadiusFun (fun n ↦ T^[n] x₀) (T y) ≤ asymptoticRadiusFun (fun n ↦ T^[n] x₀) y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add hbdd y hε
  refine asymptoticRadiusFun_le (by linarith [asymptoticRadiusFun_nonneg hbdd y])
    ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N + 1 + m = (N + m) + 1 by omega, Function.iterate_succ_apply']
  exact (isNonexpansiveOn_iff.mp hT (hMaps.iterate (N + m) hx₀) hy).trans
    (hN (N + m) (Nat.le_add_right N m))

private lemma bddBelow_image_asymptoticRadiusFun (C : Set E) {x : ℕ → E}
    (hx : IsBounded (range x)) : BddBelow (asymptoticRadiusFun x '' C) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact asymptoticRadiusFun_nonneg hx y⟩

private lemma asymptoticRadiusOn_le {C : Set E} {x : ℕ → E} (hx : IsBounded (range x)) {y : E}
    (hy : y ∈ C) : asymptoticRadiusOn C x ≤ asymptoticRadiusFun x y :=
  csInf_le (bddBelow_image_asymptoticRadiusFun C hx) ⟨y, hy, rfl⟩

end AsymptoticRadius

section BrowderGohdeKirk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

private lemma exists_eta_norm_sub_le_of_asymptoticRadiusFun_le {C : Set E} (hCne : C.Nonempty)
    (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
      asymptoticRadiusFun x y ≤ asymptoticRadiusOn C x + η →
      asymptoticRadiusFun x z ≤ asymptoticRadiusOn C x + η → ‖y - z‖ ≤ ε := by
  set r : ℝ := asymptoticRadiusOn C x
  have hr₀ : 0 ≤ r :=
    le_csInf (hCne.image _) <| by rintro _ ⟨y, _, rfl⟩; exact asymptoticRadiusFun_nonneg hx y
  rcases eq_or_lt_of_le hr₀ with hr_zero | hr_pos
  · refine ⟨ε / 3, by positivity, fun y _ z _ hy hz ↦ ?_⟩
    rw [← hr_zero, zero_add] at hy hz
    obtain ⟨N₁, hN₁⟩ := exists_forall_norm_sub_le_add hx y (by positivity : 0 < ε / 6)
    obtain ⟨N₂, hN₂⟩ := exists_forall_norm_sub_le_add hx z (by positivity : 0 < ε / 6)
    have h1 := hN₁ (max N₁ N₂) (le_max_left N₁ N₂); have h2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
    calc ‖y - z‖ = ‖(y - x (max N₁ N₂)) + (x (max N₁ N₂) - z)‖ := by abel_nf
      _ ≤ ‖y - x (max N₁ N₂)‖ + ‖x (max N₁ N₂) - z‖ := norm_add_le _ _
      _ = ‖x (max N₁ N₂) - y‖ + ‖x (max N₁ N₂) - z‖ := by rw [norm_sub_rev]
      _ ≤ ε := by linarith
  · obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E
      (div_pos hε (by linarith) : 0 < ε / (r + 1))
    set η : ℝ := min (1 / 2) (r * δ / 8)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη, fun y hyC z hzC hy hz ↦ ?_⟩
    by_contra! hgt
    set R : ℝ := r + 2 * η
    have hη_half : η ≤ 1 / 2 := min_le_left _ _; have hη_rδ : η ≤ r * δ / 8 := min_le_right _ _
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have hR_le : R ≤ r + 1 := by dsimp [R]; linarith
    obtain ⟨N₁, hN₁⟩ := exists_forall_norm_sub_le_add hx y hη
    obtain ⟨N₂, hN₂⟩ := exists_forall_norm_sub_le_add hx z hη
    set m : E := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z
    have hmC : m ∈ C := hCconv hyC hzC (by positivity) (by positivity) (by norm_num)
    have hm_bound : ∀ n ≥ max N₁ N₂, ‖x n - m‖ ≤ R * (1 - δ / 2) := fun n hn ↦ by
      have hny : ‖x n - y‖ ≤ R := by
        have := hN₁ n ((le_max_left N₁ N₂).trans hn); dsimp [R]; linarith
      have hnz : ‖x n - z‖ ≤ R := by
        have := hN₂ n ((le_max_right N₁ N₂).trans hn); dsimp [R]; linarith
      set u : E := R⁻¹ • (x n - y); set v : E := R⁻¹ • (x n - z)
      have hu : ‖u‖ ≤ 1 := by
        rwa [norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      have hv : ‖v‖ ≤ 1 := by
        rwa [norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      have huv_diff : ε / (r + 1) ≤ ‖u - v‖ := by
        rw [show u - v = R⁻¹ • (z - y) by dsimp [u, v]; rw [← smul_sub]; congr 1; abel,
          norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_sub_rev z y]
        calc ε / (r + 1) ≤ ε / R := div_le_div_of_nonneg_left hε.le hR_pos hR_le
          _ = R⁻¹ * ε := by ring
          _ ≤ R⁻¹ * ‖y - z‖ := by gcongr
      have hxm : x n - m = (R / 2) • (u + v) := by
        rw [show m = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z from rfl,
          show u = R⁻¹ • (x n - y) from rfl, show v = R⁻¹ • (x n - z) from rfl,
          ← smul_add R⁻¹, smul_smul, show R / 2 * R⁻¹ = (1 / 2 : ℝ) by field_simp [hR_pos.ne']]
        nth_rw 1 [show x n = (1 / 2 : ℝ) • x n + (1 / 2 : ℝ) • x n by rw [← add_smul]; norm_num]
        rw [smul_add, smul_sub, smul_sub]; abel
      rw [hxm, norm_smul_of_nonneg (by positivity)]
      calc R / 2 * ‖u + v‖ ≤ R / 2 * (2 - δ) := by gcongr; exact huc hu hv huv_diff
        _ = R * (1 - δ / 2) := by ring
    have hφm := asymptoticRadiusFun_le
      ((norm_nonneg _).trans (hm_bound (max N₁ N₂) le_rfl)) ⟨max N₁ N₂, hm_bound⟩
    have hr_le := asymptoticRadiusOn_le hx hmC; dsimp [R] at hφm; nlinarith

variable [CompleteSpace E]

/-- Edelstein's asymptotic center theorem: in a uniformly convex real Banach space $E$, for every
nonempty closed convex subset $C \subseteq E$ and bounded sequence $(x_n)_{n \in \mathbb{N}}$,
there exists a unique point $z \in C$ minimizing the asymptotic radius functional on $C$. -/
theorem existsUnique_asymptoticCenter {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) :
    ∃! z : E, z ∈ C ∧ asymptoticRadiusFun x z = asymptoticRadiusOn C x := by
  set r : ℝ := asymptoticRadiusOn C x
  have hex : ∀ k : ℕ, ∃ y ∈ C, asymptoticRadiusFun x y ≤ r + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : sInf (asymptoticRadiusFun x '' C) < r + 1 / ((k : ℝ) + 1) := by
      rw [← asymptoticRadiusOn_def]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨y, hyC, rfl⟩, hylt⟩ :=
      (csInf_lt_iff (bddBelow_image_asymptoticRadiusFun C hx) (hCne.image _)).mp hlt
    exact ⟨y, hyC, hylt.le⟩
  choose y hyC hy_le using hex
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨η, hη, hdiam⟩ :=
      exists_eta_norm_sub_le_of_asymptoticRadiusFun_le hCne hCconv hx (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / η); refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hinv_le : ∀ j ≥ K, 1 / ((j : ℝ) + 1) ≤ η := fun j hj ↦ by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (K : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hj, (div_lt_iff₀' hη).mp hK]
    have hmn := hdiam (hyC m) (hyC n) ((hy_le m).trans (by linarith [hinv_le m hm]))
      ((hy_le n).trans (by linarith [hinv_le n hn]))
    rw [dist_eq_norm]; linarith
  obtain ⟨z, hzC, hztend⟩ := cauchySeq_tendsto_of_isComplete hCcl.isComplete hyC hcauchy
  have hφtend := (continuous_asymptoticRadiusFun hx).continuousAt.tendsto.comp hztend
  have hupper : Tendsto (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (nhds r) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzr_le := le_of_tendsto_of_tendsto hφtend hupper (Eventually.of_forall hy_le)
  refine ⟨z, ⟨hzC, le_antisymm hzr_le (asymptoticRadiusOn_le hx hzC)⟩, fun w ⟨hwC, hwr⟩ ↦ ?_⟩
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  obtain ⟨η, _, hdiam⟩ := exists_eta_norm_sub_le_of_asymptoticRadiusFun_le hCne hCconv hx hε
  simpa using hdiam hwC hzC (by linarith) (by linarith)

/-- Edelstein's unique asymptotic center in a nonempty closed convex subset $C$ of a uniformly
convex real Banach space $E$ for a bounded sequence $(x_n)_{n \in \mathbb{N}}$. -/
noncomputable def asymptoticCenter {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) : E :=
  (existsUnique_asymptoticCenter hCne hCcl hCconv hx).choose

/-- Definitional equality for `asymptoticCenter`. -/
theorem asymptoticCenter_def {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) :
    asymptoticCenter hCne hCcl hCconv hx =
      (existsUnique_asymptoticCenter hCne hCcl hCconv hx).choose := rfl

/-- The asymptotic center belongs to $C$. -/
@[simp] theorem asymptoticCenter_mem {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) :
    asymptoticCenter hCne hCcl hCconv hx ∈ C :=
  (existsUnique_asymptoticCenter hCne hCcl hCconv hx).choose_spec.1.1

/-- The asymptotic center attains the subset asymptotic radius `asymptoticRadiusOn C x`. -/
@[simp] theorem asymptoticRadiusFun_asymptoticCenter {C : Set E} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) :
    asymptoticRadiusFun x (asymptoticCenter hCne hCcl hCconv hx) = asymptoticRadiusOn C x :=
  (existsUnique_asymptoticCenter hCne hCcl hCconv hx).choose_spec.1.2

/-- Uniqueness characterization of `asymptoticCenter`: any $w \in C$ attaining
`asymptoticRadiusOn C x` coincides with `asymptoticCenter`. -/
theorem eq_asymptoticCenter_of_mem_of_eq {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x : ℕ → E} (hx : IsBounded (range x)) {w : E} (hwC : w ∈ C)
    (hwr : asymptoticRadiusFun x w = asymptoticRadiusOn C x) :
    w = asymptoticCenter hCne hCcl hCconv hx :=
  (existsUnique_asymptoticCenter hCne hCcl hCconv hx).choose_spec.2 w ⟨hwC, hwr⟩

/-- **Browder--Göhde--Kirk Fixed-Point Theorem**: in a uniformly convex real Banach space $E$,
every mapping $T : E \to E$ with $T(C) \subseteq C$ nonexpansive on a nonempty, bounded, closed,
convex subset $C \subseteq E$ admits at least one fixed point in $C$. -/
theorem IsNonexpansiveOn.nonempty_fixedPointsOn {C : Set E} (hCne : C.Nonempty)
    (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E}
    (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T) : (fixedPointsOn C T).Nonempty := by
  rcases hCne with ⟨x₀, hx₀⟩
  have hbdd : IsBounded (range fun n ↦ T^[n] x₀) :=
    hCbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)
  set z : E := asymptoticCenter ⟨x₀, hx₀⟩ hCcl hCconv hbdd
  have hzC : z ∈ C := asymptoticCenter_mem ⟨x₀, hx₀⟩ hCcl hCconv hbdd
  have hTzC : T z ∈ C := hMaps hzC
  have hTz_le := (asymptoticRadiusFun_orbit_apply_le hMaps hT hx₀ hbdd hzC).trans
    (asymptoticRadiusFun_asymptoticCenter ⟨x₀, hx₀⟩ hCcl hCconv hbdd).le
  exact ⟨z, mem_fixedPointsOn_iff.mpr ⟨hzC, eq_asymptoticCenter_of_mem_of_eq ⟨x₀, hx₀⟩ hCcl hCconv
    hbdd hTzC (le_antisymm hTz_le (asymptoticRadiusOn_le hbdd hTzC))⟩⟩

/-- Generalized Browder--Göhde--Kirk fixed-point existence in a uniformly convex real Banach space
for $T : E \to E$ with $T(C) \subseteq C$ and $T_{t_0}$ nonexpansive on $C$ ($t_0 \in (0, 1]$). -/
theorem nonempty_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg {C : Set E}
    (hCne : C.Nonempty) (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {T : E → E} (hMaps : MapsTo T C C) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hT : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T)) : (fixedPointsOn C T).Nonempty := by
  rw [← fixedPointsOn_krasnoselskiiAvg ht₀.1.ne']
  exact hT.nonempty_fixedPointsOn hCne hCbdd hCcl hCconv
    (mapsTo_krasnoselskiiAvg hCconv hMaps ⟨ht₀.1.le, ht₀.2⟩)

end BrowderGohdeKirk

section KrasnoselskiiAsymptoticRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

/-- Uniform convexity estimate for interior convex combinations in a uniformly convex real normed
space $E$: for every $t \in (0, 1)$ and $\varepsilon > 0$, there exists $\delta > 0$ such that
$\|u\| \le 1$, $\|v\| \le 1$, and $\|u - v\| \ge \varepsilon$ imply
$\|(1 - t) u + t v\| \le 1 - \delta$. -/
theorem exists_forall_closed_ball_combo_le_one_sub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ ⦃u : E⦄, ‖u‖ ≤ 1 → ∀ ⦃v : E⦄, ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ →
      ‖(1 - t) • u + t • v‖ ≤ 1 - δ := by
  obtain ⟨δ₀, hδ₀, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  refine ⟨min t (1 - t) * δ₀, mul_pos (lt_min ht.1 (sub_pos.mpr ht.2)) hδ₀, fun u hu v hv huv ↦ ?_⟩
  have hsum : ‖u + v‖ ≤ 2 - δ₀ := huc hu hv huv
  rcases le_total t (1 / 2) with ht_half | ht_half
  · rw [show (1 - t) • u + t • v = (1 - 2 * t) • u + t • (u + v) by
      rw [smul_add, ← add_assoc, ← add_smul]; congr 2; ring, min_eq_left (by linarith : t ≤ 1 - t)]
    calc ‖(1 - 2 * t) • u + t • (u + v)‖ ≤ ‖(1 - 2 * t) • u‖ + ‖t • (u + v)‖ := norm_add_le _ _
      _ = (1 - 2 * t) * ‖u‖ + t * ‖u + v‖ := by
          rw [norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg ht.1.le]
      _ ≤ 1 - t * δ₀ := by nlinarith [ht.1]
  · rw [show (1 - t) • u + t • v = (1 - t) • (u + v) + (2 * t - 1) • v by
      rw [smul_add, add_assoc, ← add_smul]; congr 2; ring, min_eq_right (by linarith : 1 - t ≤ t)]
    calc ‖(1 - t) • (u + v) + (2 * t - 1) • v‖
        ≤ ‖(1 - t) • (u + v)‖ + ‖(2 * t - 1) • v‖ := norm_add_le _ _
      _ = (1 - t) * ‖u + v‖ + (2 * t - 1) * ‖v‖ := by
          rw [norm_smul_of_nonneg (by linarith [ht.2]), norm_smul_of_nonneg (by linarith)]
      _ ≤ 1 - (1 - t) * δ₀ := by nlinarith [ht.2]

/-- **Krasnoselskii--Edelstein--Ishikawa Asymptotic Regularity Theorem**: in a uniformly convex
real normed space $E$, if $C \subseteq E$ is convex, $T(C) \subseteq C$, $T$ is nonexpansive on
$C$, and $C \cap \mathrm{Fix}(T)$ is nonempty, then $T_t$ is asymptotically regular on $C$ for all
$t \in (0, 1)$. -/
theorem IsNonexpansiveOn.isAsymptoticallyRegularOn_krasnoselskiiAvg {C : Set E} (hC : Convex ℝ C)
    {T : E → E} (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T)
    (hF : (fixedPointsOn C T).Nonempty) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsAsymptoticallyRegularOn C (_root_.krasnoselskiiAvg t T) := by
  rw [isAsymptoticallyRegularOn_iff]
  intro x₀ hx₀; obtain ⟨p, hp⟩ := hF; obtain ⟨hpC, hpf⟩ := mem_fixedPointsOn_iff.mp hp
  set S : E → E := _root_.krasnoselskiiAvg t T
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hSMaps : MapsTo S C C := mapsTo_krasnoselskiiAvg hC hMaps htIcc
  have hSNE : IsNonexpansiveOn C S := hT.krasnoselskiiAvg htIcc
  have hpS : p ∈ fixedPointsOn C S := by rwa [fixedPointsOn_krasnoselskiiAvg ht.1.ne']
  set d : ℕ → ℝ := fun n ↦ ‖S^[n] x₀ - p‖; set s : ℕ → ℝ := fun n ↦ ‖S^[n + 1] x₀ - S^[n] x₀‖
  have hd_anti : Antitone d := hSNE.antitone_norm_iterate_sub_fixedPt hSMaps hx₀ hpS
  have hs_anti : Antitone s := hSNE.antitone_norm_iterate_succ_sub hSMaps hx₀
  have hd_bdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have hs_bdd : BddBelow (range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  set L : ℝ := ⨅ n, d n; set σ : ℝ := ⨅ n, s n
  have hd_tend : Tendsto d atTop (nhds L) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hs_tend : Tendsto s atTop (nhds σ) := tendsto_atTop_ciInf hs_anti hs_bdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun _ ↦ norm_nonneg _
  have hσ_nonneg : 0 ≤ σ := le_ciInf fun _ ↦ norm_nonneg _
  have hL_le : ∀ n : ℕ, L ≤ d n := fun n ↦ ciInf_le hd_bdd n
  have hσ_le : ∀ n : ℕ, σ ≤ s n := fun n ↦ ciInf_le hs_bdd n
  have hσ_eq : σ = 0 := by
    by_contra hσ_ne
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ_ne)
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
    · have hsum_tend : Tendsto (fun n ↦ d (n + 1) + d n) atTop (nhds 0) := by
        simpa [← hL0] using (hd_tend.comp (tendsto_add_atTop_nat 1)).add hd_tend
      have hs_le_sum : ∀ n : ℕ, σ ≤ d (n + 1) + d n := fun n ↦ (hσ_le n).trans <| by
        calc ‖S^[n + 1] x₀ - S^[n] x₀‖ = ‖(S^[n + 1] x₀ - p) + (p - S^[n] x₀)‖ := by abel_nf
          _ ≤ ‖S^[n + 1] x₀ - p‖ + ‖p - S^[n] x₀‖ := norm_add_le _ _
          _ = ‖S^[n + 1] x₀ - p‖ + ‖S^[n] x₀ - p‖ := by rw [norm_sub_rev p]
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tend
        (Eventually.of_forall hs_le_sum)]
    · have hd0_pos : 0 < d 0 := hL_pos.trans_le (hL_le 0)
      obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_combo_le_one_sub (E := E) ht
        (div_pos hσ_pos (mul_pos ht.1 hd0_pos) : 0 < σ / (t * d 0))
      have hstep_le : ∀ n : ℕ, d (n + 1) ≤ (1 - δ) * d n := fun n ↦ by
        have hdn_pos : 0 < d n := hL_pos.trans_le (hL_le n)
        set u : E := (d n)⁻¹ • (S^[n] x₀ - p); set v : E := (d n)⁻¹ • (T (S^[n] x₀) - p)
        have hu : ‖u‖ ≤ 1 := by
          rw [norm_smul_of_nonneg (inv_nonneg.mpr hdn_pos.le), inv_mul_cancel₀ hdn_pos.ne']
        have hv : ‖v‖ ≤ 1 := by
          rw [norm_smul_of_nonneg (inv_nonneg.mpr hdn_pos.le), inv_mul_le_iff₀ hdn_pos, mul_one]
          simpa [hpf.eq] using isNonexpansiveOn_iff.mp hT (hSMaps.iterate n hx₀) hpC
        have huv_sep : σ / (t * d 0) ≤ ‖u - v‖ := by
          have hsn : s n = t * ‖S^[n] x₀ - T (S^[n] x₀)‖ := by
            rw [show s n = ‖S^[n + 1] x₀ - S^[n] x₀‖ from rfl, Function.iterate_succ_apply' S n x₀,
              krasnoselskiiAvg_sub_self, norm_smul_of_nonneg ht.1.le, norm_sub_rev]
          rw [show u - v = (d n)⁻¹ • (S^[n] x₀ - T (S^[n] x₀)) by
            dsimp [u, v]; rw [← smul_sub]; congr 1; abel,
            norm_smul_of_nonneg (inv_nonneg.mpr hdn_pos.le)]
          have htd_pos : 0 < t * d n := mul_pos ht.1 hdn_pos
          calc σ / (t * d 0)
              ≤ σ / (t * d n) := div_le_div_of_nonneg_left hσ_pos.le htd_pos
                (mul_le_mul_of_nonneg_left (hd_anti (Nat.zero_le n)) ht.1.le)
            _ ≤ s n / (t * d n) := div_le_div_of_nonneg_right (hσ_le n) htd_pos.le
            _ = (d n)⁻¹ * ‖S^[n] x₀ - T (S^[n] x₀)‖ := by
                rw [hsn]; field_simp [ht.1.ne', hdn_pos.ne']
        have hdn1 : S^[n + 1] x₀ - p = d n • ((1 - t) • u + t • v) := by
          rw [Function.iterate_succ_apply' S n x₀, show u = (d n)⁻¹ • (S^[n] x₀ - p) from rfl,
            show v = (d n)⁻¹ • (T (S^[n] x₀) - p) from rfl, smul_add, smul_comm (d n) (1 - t),
            smul_comm (d n) t, smul_inv_smul₀ hdn_pos.ne', smul_inv_smul₀ hdn_pos.ne']
          nth_rw 1 [← (isFixedPt_krasnoselskiiAvg_of_isFixedPt hpf t).eq]
          rw [krasnoselskiiAvg_sub_krasnoselskiiAvg, hpf.eq]
        rw [show d (n + 1) = ‖S^[n + 1] x₀ - p‖ from rfl, hdn1, norm_smul_of_nonneg hdn_pos.le,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (huc hu hv huv_sep) hdn_pos.le
      nlinarith [le_of_tendsto_of_tendsto (hd_tend.comp (tendsto_add_atTop_nat 1))
        (hd_tend.const_mul (1 - δ)) (Eventually.of_forall hstep_le)]
  simpa [hσ_eq] using hs_tend

/-- Unconditional Krasnoselskii--Edelstein--Ishikawa asymptotic regularity: in a uniformly convex
real Banach space $E$, if $C \subseteq E$ is bounded, closed, and convex, $T(C) \subseteq C$, and
$T$ is nonexpansive on $C$, then $T_t$ is asymptotically regular on $C$ for all $t \in (0, 1)$. -/
theorem IsNonexpansiveOn.isAsymptoticallyRegularOn_krasnoselskiiAvg_of_isBounded
    [CompleteSpace E] {C : Set E} (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {T : E → E} (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : IsAsymptoticallyRegularOn C (_root_.krasnoselskiiAvg t T) :=
  isAsymptoticallyRegularOn_iff.mpr fun x₀ hx₀ ↦
    isAsymptoticallyRegularOn_iff.mp
      (hT.isAsymptoticallyRegularOn_krasnoselskiiAvg hCconv hMaps
        (hT.nonempty_fixedPointsOn ⟨x₀, hx₀⟩ hCbdd hCcl hCconv hMaps) ht) x₀ hx₀

/-- In a uniformly convex real normed space $E$, if $C \subseteq E$ is convex, $T(C) \subseteq C$,
$T_{t_0}$ is nonexpansive on $C$ for some $t_0 \in (0, 1]$, and $C \cap \mathrm{Fix}(T)$ is
nonempty, then $T_t$ is asymptotically regular on $C$ for every $t \in (0, t_0)$. -/
theorem isAsymptoticallyRegularOn_krasnoselskiiAvg_of_isNonexpansiveOn {C : Set E}
    (hC : Convex ℝ C) {T : E → E} (hMaps : MapsTo T C C) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hT : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T)) (hF : (fixedPointsOn C T).Nonempty)
    {t : ℝ} (ht : t ∈ Ioo 0 t₀) : IsAsymptoticallyRegularOn C (krasnoselskiiAvg t T) := by
  have hμ : t / t₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 ht₀.1, (div_lt_one ht₀.1).mpr ht.2⟩
  rw [show krasnoselskiiAvg t T = krasnoselskiiAvg (t / t₀) (krasnoselskiiAvg t₀ T) by
    rw [krasnoselskiiAvg_krasnoselskiiAvg, div_mul_cancel₀ t ht₀.1.ne']]
  refine hT.isAsymptoticallyRegularOn_krasnoselskiiAvg hC
    (mapsTo_krasnoselskiiAvg hC hMaps ⟨ht₀.1.le, ht₀.2⟩) ?_ hμ
  rwa [fixedPointsOn_krasnoselskiiAvg ht₀.1.ne']

end KrasnoselskiiAsymptoticRegularity

section DemicompactConditionI

variable {E : Type*} [NormedAddCommGroup E]

/-- Petryshyn demicompactness on $C \subseteq E$ in a normed additive commutative group $E$: every
bounded sequence $(u_n)_{n \in \mathbb{N}}$ in $C$ for which $(u_n - T(u_n))$ converges strongly in
$E$ admits a strongly convergent subsequence. -/
def IsDemicompactOn (C : Set E) (T : E → E) : Prop :=
  ∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) → IsBounded (range u) →
    (∃ y, Tendsto (fun n ↦ u n - T (u n)) atTop (nhds y)) →
    ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds p)

/-- Definitional equality for `IsDemicompactOn`. -/
theorem isDemicompactOn_def (C : Set E) (T : E → E) :
    IsDemicompactOn C T = (∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) → IsBounded (range u) →
      (∃ y, Tendsto (fun n ↦ u n - T (u n)) atTop (nhds y)) →
      ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds p)) := rfl

/-- Unfolding equivalence for Petryshyn demicompactness `IsDemicompactOn`. -/
@[simp, grind =]
theorem isDemicompactOn_iff {C : Set E} {T : E → E} :
    IsDemicompactOn C T ↔ ∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) → IsBounded (range u) →
      (∃ y, Tendsto (fun n ↦ u n - T (u n)) atTop (nhds y)) →
      ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds p) := Iff.rfl

/-- Equivalent formulation of `IsDemicompactOn` via strong convergence of $(T(u_n) - u_n)$. -/
theorem isDemicompactOn_iff_sub_rev {C : Set E} {T : E → E} :
    IsDemicompactOn C T ↔ ∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) → IsBounded (range u) →
      (∃ y, Tendsto (fun n ↦ T (u n) - u n) atTop (nhds y)) →
      ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds p) := by
  constructor <;> intro h u hu hbdd ⟨y, hy⟩ <;>
    exact h hu hbdd ⟨-y, by simpa [neg_sub] using hy.neg⟩

/-- Every mapping on a compact subset $C \subseteq E$ of a normed additive commutative group $E$ is
demicompact on $C$. -/
theorem IsCompact.isDemicompactOn {C : Set E} (hC : IsCompact C) (T : E → E) :
    IsDemicompactOn C T := fun _ hu _ _ ↦ by
  obtain ⟨p, _, φ, hφ, huφ⟩ := hC.tendsto_subseq hu; exact ⟨p, φ, hφ, huφ⟩

/-- Senter--Dotson Condition I on $C \subseteq E$ in a normed additive commutative group $E$:
$C \cap \mathrm{Fix}(T)$ is nonempty and there exists $f : \mathbb{R} \to \mathbb{R}$ with
$f(0) = 0$, $f(r) > 0$ for $r > 0$, and $f$ nondecreasing on $[0, \infty)$ such that
$f(\mathrm{dist}(x, C \cap \mathrm{Fix}(T))) \le \|x - T(x)\|$ for all $x \in C$. -/
def SatisfiesConditionIOn (C : Set E) (T : E → E) : Prop :=
  (fixedPointsOn C T).Nonempty ∧
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ r > 0, 0 < f r) ∧ MonotoneOn f (Ici 0) ∧
      ∀ x ∈ C, f (Metric.infDist x (fixedPointsOn C T)) ≤ ‖x - T x‖

/-- Definitional equality for `SatisfiesConditionIOn`. -/
theorem satisfiesConditionIOn_def (C : Set E) (T : E → E) :
    SatisfiesConditionIOn C T = ((fixedPointsOn C T).Nonempty ∧
      ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ r > 0, 0 < f r) ∧ MonotoneOn f (Ici 0) ∧
        ∀ x ∈ C, f (Metric.infDist x (fixedPointsOn C T)) ≤ ‖x - T x‖) := rfl

/-- Unfolding equivalence for Senter--Dotson Condition I `SatisfiesConditionIOn`. -/
@[simp, grind =]
theorem satisfiesConditionIOn_iff {C : Set E} {T : E → E} :
    SatisfiesConditionIOn C T ↔ (fixedPointsOn C T).Nonempty ∧
      ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ r > 0, 0 < f r) ∧ MonotoneOn f (Ici 0) ∧
        ∀ x ∈ C, f (Metric.infDist x (fixedPointsOn C T)) ≤ ‖x - T x‖ := Iff.rfl

private lemma mem_fixedPointsOn_of_tendsto_sub_zero {C : Set E} (hCcl : IsClosed C) {T : E → E}
    (hTcont : ContinuousOn T C) {v : ℕ → E} (hvC : ∀ n, v n ∈ C) {p : E}
    (hvp : Tendsto v atTop (nhds p)) (hdisp : Tendsto (fun n ↦ v n - T (v n)) atTop (nhds 0)) :
    p ∈ fixedPointsOn C T := by
  have hpC : p ∈ C := hCcl.mem_of_tendsto hvp (Eventually.of_forall hvC)
  have hTv : Tendsto (fun n ↦ T (v n)) atTop (nhds (T p)) :=
    (hTcont p hpC).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hvp (Eventually.of_forall hvC))
  exact mem_fixedPointsOn_iff.mpr
    ⟨hpC, (sub_eq_zero.mp (tendsto_nhds_unique (hvp.sub hTv) hdisp)).symm⟩

end DemicompactConditionI

/-- On the compact interval $[-1, 1] \subseteq \mathbb{R}$, $x \mapsto -x$ is demicompact. -/
theorem isDemicompactOn_neg_Icc : IsDemicompactOn (Icc (-1 : ℝ) 1) (fun x ↦ -x) :=
  isCompact_Icc.isDemicompactOn _

/-- On the closed unit ball of $\ell^\infty(\mathbb{N})$, the coordinate-$0$ reflection
$x \mapsto x - 2 x_0 e_0$ is not demicompact, since $(e_{n + 1})$ is fixed yet has pairwise
distance $1$. -/
theorem not_isDemicompactOn_closedBall_lp :
    ¬ IsDemicompactOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1)
      (fun x ↦ x - (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 (x 0)) := by
  intro hdemi
  set u : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ (n + 1) 1
  have huC : ∀ n, u n ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 := fun n ↦ by
    simp [u, Metric.mem_closedBall, dist_zero_right, lp.norm_single ENNReal.zero_lt_top]
  have hdisp : Tendsto
      (fun n ↦ u n - (u n - (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 ((u n) 0)))
      atTop (nhds 0) := by
    have hzero : ∀ n, (u n) 0 = 0 := fun n ↦ by dsimp [u]; simp
    simp [hzero]
  obtain ⟨p, φ, hφ, huφ⟩ :=
    hdemi huC (Metric.isBounded_closedBall.subset (range_subset_iff.mpr huC)) ⟨0, hdisp⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp huφ.cauchySeq (1 / 2) (by positivity)
  have hdist : dist (u (φ N)) (u (φ (N + 1))) < 1 / 2 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N + 1 ≠ φ (N + 1) + 1 := Nat.succ_ne_succ_iff.mpr (hφ (Nat.lt_succ_self N)).ne
  have hle1 : (1 : ℝ) ≤ ‖u (φ N) - u (φ (N + 1))‖ := by
    have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero (u (φ N) - u (φ (N + 1))) (φ N + 1)
    simpa [u, lp.single_apply, Pi.single_eq_of_ne hne] using hcoord
  rw [dist_eq_norm] at hdist; linarith

/-- On $[-1, 1] \subseteq \mathbb{R}$, $x \mapsto -x$ satisfies Condition I with $f(r) = r$. -/
theorem satisfiesConditionIOn_neg_Icc : SatisfiesConditionIOn (Icc (-1 : ℝ) 1) (fun x ↦ -x) := by
  refine ⟨⟨0, by rw [fixedPointsOn_neg_Icc]; rfl⟩, id, rfl, fun _ hr ↦ hr, monotoneOn_id,
    fun x _ ↦ ?_⟩
  rw [fixedPointsOn_neg_Icc, Metric.infDist_singleton, Real.dist_eq, sub_zero, Real.norm_eq_abs,
    show x - -x = 2 * x by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), id_eq]
  linarith [abs_nonneg x]

/-- Piecewise quadratic map on $\mathbb{R}$ given by $Q(1) = 0$ and $Q(x) = x - x(1 - x)$ for
$x \ne 1$, fixing $0$ and having vanishing displacement as $x \uparrow 1$ without fixing $1$. -/
noncomputable def quadSlipMap (x : ℝ) : ℝ := if x = 1 then 0 else x - x * (1 - x)

/-- Definitional equality for `quadSlipMap`. -/
theorem quadSlipMap_def : quadSlipMap = fun x : ℝ ↦ if x = 1 then 0 else x - x * (1 - x) := rfl

/-- Pointwise evaluation formula for `quadSlipMap`. -/
@[simp, grind =]
theorem quadSlipMap_apply (x : ℝ) :
    quadSlipMap x = if x = 1 then 0 else x - x * (1 - x) := rfl

/-- The fixed-point locus of `quadSlipMap` on $[0, 1] \subseteq \mathbb{R}$ is $\{0\}$. -/
theorem fixedPointsOn_quadSlipMap_Icc : fixedPointsOn (Icc (0 : ℝ) 1) quadSlipMap = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, mem_Icc, Function.IsFixedPt, quadSlipMap_apply,
    mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  by_cases h1 : x = 1
  · subst h1; norm_num at hfp
  · simp only [h1, ↓reduceIte] at hfp
    exact (mul_eq_zero.mp (by linarith : x * (1 - x) = 0)).resolve_right fun h ↦ h1 (by linarith)

/-- `quadSlipMap` has nonempty fixed-point locus $\{0\}$ on $[0, 1] \subseteq \mathbb{R}$ yet fails
Senter--Dotson Condition I. -/
theorem not_satisfiesConditionIOn_quadSlipMap_Icc :
    ¬ SatisfiesConditionIOn (Icc (0 : ℝ) 1) quadSlipMap := by
  rintro ⟨_, f, _, hfp, hfmono, hbound⟩
  have hf_half : 0 < f (1 / 2) := hfp (1 / 2) (by positivity)
  set δ : ℝ := min (1 / 4) (f (1 / 2) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_q : δ ≤ 1 / 4 := min_le_left _ _; have hδ_f : δ ≤ f (1 / 2) / 2 := min_le_right _ _
  set x : ℝ := 1 - δ
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_ne1 : x ≠ 1 := by dsimp [x]; linarith
  have hle := hbound x hx_mem
  rw [fixedPointsOn_quadSlipMap_Icc, Metric.infDist_singleton, Real.dist_eq, sub_zero,
    abs_of_nonneg hx_mem.1] at hle
  have hfx : f (1 / 2) ≤ f x :=
    hfmono (by norm_num : (1 / 2 : ℝ) ∈ Ici 0) hx_mem.1 (by dsimp [x]; linarith)
  simp only [quadSlipMap_apply, hx_ne1, ↓reduceIte, Real.norm_eq_abs,
    show x - (x - x * (1 - x)) = x * δ by dsimp [x]; ring,
    abs_of_nonneg (mul_nonneg hx_mem.1 hδ_pos.le)] at hle
  nlinarith [hx_mem.2]

section StrongConvergenceUniformConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma antitone_norm_iterate_krasnoselskiiAvg_sub_fixedPt {C : Set E} (hCconv : Convex ℝ C)
    {T : E → E} (hMaps : MapsTo T C C) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hT₀ : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T)) {t : ℝ} (ht : t ∈ Ioo 0 t₀)
    {x₀ : E} (hx₀ : x₀ ∈ C) {p : E} (hp : p ∈ fixedPointsOn C T) :
    Antitone (fun n ↦ ‖(krasnoselskiiAvg t T)^[n] x₀ - p‖) := by
  have hSt_ne : IsNonexpansiveOn C (krasnoselskiiAvg t T) := by
    rw [show krasnoselskiiAvg t T = krasnoselskiiAvg (t / t₀) (krasnoselskiiAvg t₀ T) by
      rw [krasnoselskiiAvg_krasnoselskiiAvg, div_mul_cancel₀ t ht₀.1.ne']]
    exact hT₀.krasnoselskiiAvg ⟨div_nonneg ht.1.le ht₀.1.le, (div_le_one ht₀.1).mpr ht.2.le⟩
  exact hSt_ne.antitone_norm_iterate_sub_fixedPt
    (mapsTo_krasnoselskiiAvg hCconv hMaps ⟨ht.1.le, ht.2.le.trans ht₀.2⟩) hx₀
    (by rwa [fixedPointsOn_krasnoselskiiAvg ht.1.ne'])

variable [UniformConvexSpace E]

private lemma tendsto_sub_apply_iterate_krasnoselskiiAvg_of_avg {C : Set E} (hCconv : Convex ℝ C)
    {T : E → E} (hMaps : MapsTo T C C) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hT₀ : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T)) (hF : (fixedPointsOn C T).Nonempty)
    {t : ℝ} (ht : t ∈ Ioo 0 t₀) {x₀ : E} (hx₀ : x₀ ∈ C) :
    Tendsto (fun n ↦ (krasnoselskiiAvg t T)^[n] x₀ - T ((krasnoselskiiAvg t T)^[n] x₀))
      atTop (nhds 0) := by
  have hreg := isAsymptoticallyRegularOn_krasnoselskiiAvg_of_isNonexpansiveOn hCconv hMaps ht₀
    hT₀ hF ht
  have hstep := tendsto_zero_iff_norm_tendsto_zero.mpr
    (isAsymptoticallyRegularOn_iff.mp hreg x₀ hx₀)
  have hrel : (fun n ↦ (krasnoselskiiAvg t T)^[n] x₀ - T ((krasnoselskiiAvg t T)^[n] x₀)) =
      fun n ↦ (-t⁻¹) • ((krasnoselskiiAvg t T)^[n + 1] x₀ - (krasnoselskiiAvg t T)^[n] x₀) := by
    ext n; rw [Function.iterate_succ_apply', krasnoselskiiAvg_sub_self, neg_smul,
      inv_smul_smul₀ ht.1.ne', neg_sub]
  rw [hrel]; simpa using hstep.const_smul (-t⁻¹)

variable [CompleteSpace E]

/-- On a nonempty, bounded, closed, convex subset $C$ of a uniformly convex real Banach space $E$,
$T : E \to E$ with $T(C) \subseteq C$ and $T_{t_0}$ nonexpansive on $C$ ($t_0 \in (0, 1]$)
satisfies Condition I on $C$ whenever a Condition I gauge inequality holds on $C$. -/
theorem satisfiesConditionIOn_of_isBounded {C : Set E} (hCne : C.Nonempty) (hCbdd : IsBounded C)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E} (hMaps : MapsTo T C C) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1) (hT₀ : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T))
    (hf : ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ r > 0, 0 < f r) ∧ MonotoneOn f (Ici 0) ∧
      ∀ x ∈ C, f (Metric.infDist x (fixedPointsOn C T)) ≤ ‖x - T x‖) :
    SatisfiesConditionIOn C T :=
  ⟨nonempty_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg hCne hCbdd hCcl hCconv hMaps ht₀
    hT₀, hf⟩

/-- On a nonempty, bounded, closed, convex subset $C$ of a uniformly convex real Banach space $E$,
$T : E \to E$ with $T(C) \subseteq C$ nonexpansive on $C$ satisfies Condition I on $C$ whenever a
Condition I gauge inequality holds on $C$. -/
theorem IsNonexpansiveOn.satisfiesConditionIOn_of_isBounded {C : Set E} (hCne : C.Nonempty)
    (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E}
    (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T)
    (hf : ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ r > 0, 0 < f r) ∧ MonotoneOn f (Ici 0) ∧
      ∀ x ∈ C, f (Metric.infDist x (fixedPointsOn C T)) ≤ ‖x - T x‖) :
    SatisfiesConditionIOn C T :=
  _root_.satisfiesConditionIOn_of_isBounded hCne hCbdd hCcl hCconv hMaps
    (right_mem_Ioc.mpr zero_lt_one) (by rwa [krasnoselskiiAvg_one]) hf

/-- **Petryshyn Demicompactness Strong Convergence Theorem (Averaged Nonexpansive Form)**: in a
uniformly convex real Banach space $E$, let $C \subseteq E$ be bounded, closed, and convex, and let
$T : E \to E$ satisfy $T(C) \subseteq C$, be demicompact on $C$, and have $T_{t_0}$ nonexpansive on
$C$ ($t_0 \in (0, 1]$). For all $t \in (0, t_0)$ and $x_0 \in C$, $(T_t^n(x_0))$ converges strongly
to a point in $C \cap \mathrm{Fix}(T)$. -/
theorem exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn_of_avg {C : Set E}
    (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E}
    (hMaps : MapsTo T C C) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hT₀ : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T)) (hdemi : IsDemicompactOn C T) {t : ℝ}
    (ht : t ∈ Ioo 0 t₀) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ fixedPointsOn C T, Tendsto (fun n ↦ (krasnoselskiiAvg t T)^[n] x₀) atTop (nhds p) := by
  have hF := nonempty_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg ⟨x₀, hx₀⟩ hCbdd hCcl
    hCconv hMaps ht₀ hT₀
  set u : ℕ → E := fun n ↦ (krasnoselskiiAvg t T)^[n] x₀
  have huC : ∀ n, u n ∈ C :=
    iterate_krasnoselskiiAvg_mem hCconv hMaps ⟨ht.1.le, ht.2.le.trans ht₀.2⟩ hx₀
  have hdisp := tendsto_sub_apply_iterate_krasnoselskiiAvg_of_avg hCconv hMaps ht₀ hT₀ hF ht hx₀
  obtain ⟨p, φ, hφ, huφ⟩ := hdemi huC (hCbdd.subset (range_subset_iff.mpr huC)) ⟨0, hdisp⟩
  have hp : p ∈ fixedPointsOn C T :=
    mem_fixedPointsOn_of_tendsto_sub_zero hCcl
      (continuousOn_of_isNonexpansiveOn_krasnoselskiiAvg ht₀.1.ne' hT₀) (fun k ↦ huC (φ k)) huφ
      (hdisp.comp hφ.tendsto_atTop)
  have hd_anti := antitone_norm_iterate_krasnoselskiiAvg_sub_fixedPt hCconv hMaps ht₀ hT₀ ht hx₀ hp
  have hsub0 : Tendsto (fun k ↦ ‖u (φ k) - p‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using huφ.sub_const p)
  have hd0 : Tendsto (fun n ↦ ‖u n - p‖) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hsub0 ⊢; intro ε hε
    obtain ⟨K, hK⟩ := hsub0 ε hε; refine ⟨φ K, fun n hn ↦ ?_⟩
    have hK_dist := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK_dist ⊢
    exact (hd_anti hn).trans_lt hK_dist
  exact ⟨p, hp, tendsto_iff_norm_sub_tendsto_zero.mpr hd0⟩

/-- **Petryshyn Demicompactness Strong Convergence Theorem**: in a uniformly convex real Banach
space $E$, if $C \subseteq E$ is bounded, closed, and convex, and $T : E \to E$ satisfies
$T(C) \subseteq C$ and is nonexpansive and demicompact on $C$, then for every $t \in (0, 1)$ and
$x_0 \in C$, $(T_t^n(x_0))$ converges strongly to a point in $C \cap \mathrm{Fix}(T)$. -/
theorem IsNonexpansiveOn.exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn {C : Set E}
    (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E}
    (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T) (hdemi : IsDemicompactOn C T) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ fixedPointsOn C T,
      Tendsto (fun n ↦ (_root_.krasnoselskiiAvg t T)^[n] x₀) atTop (nhds p) :=
  exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn_of_avg hCbdd hCcl hCconv hMaps
    (right_mem_Ioc.mpr zero_lt_one) (by rwa [krasnoselskiiAvg_one]) hdemi ht hx₀

/-- **Senter--Dotson Condition I Strong Convergence Theorem (Averaged Nonexpansive Form)**: in a
uniformly convex real Banach space $E$, let $C \subseteq E$ be closed and convex, and let
$T : E \to E$ satisfy $T(C) \subseteq C$, Condition I on $C$, and have $T_{t_0}$ nonexpansive on
$C$ ($t_0 \in (0, 1]$). For all $t \in (0, t_0)$ and $x_0 \in C$, $(T_t^n(x_0))$ converges strongly
to a point in $C \cap \mathrm{Fix}(T)$. -/
theorem exists_fixedPoint_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn_of_avg {C : Set E}
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E} (hMaps : MapsTo T C C) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1) (hT₀ : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T))
    (hCI : SatisfiesConditionIOn C T) {t : ℝ} (ht : t ∈ Ioo 0 t₀) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ fixedPointsOn C T, Tendsto (fun n ↦ (krasnoselskiiAvg t T)^[n] x₀) atTop (nhds p) := by
  obtain ⟨hF, f, hf0, hfp, hfmono, hf_le⟩ := hCI
  set u : ℕ → E := fun n ↦ (krasnoselskiiAvg t T)^[n] x₀
  have huC : ∀ n, u n ∈ C :=
    iterate_krasnoselskiiAvg_mem hCconv hMaps ⟨ht.1.le, ht.2.le.trans ht₀.2⟩ hx₀
  have hdisp := tendsto_sub_apply_iterate_krasnoselskiiAvg_of_avg hCconv hMaps ht₀ hT₀ hF ht hx₀
  set D : ℕ → ℝ := fun n ↦ Metric.infDist (u n) (fixedPointsOn C T)
  have hD_nonneg : ∀ n, 0 ≤ D n := fun _ ↦ Metric.infDist_nonneg
  have hfD_nonneg : ∀ n, 0 ≤ f (D n) := fun n ↦ by
    rw [← hf0]; exact hfmono (le_rfl : (0 : ℝ) ∈ Ici 0) (hD_nonneg n) (hD_nonneg n)
  have hfD_tend : Tendsto (fun n ↦ f (D n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdisp.norm) hfD_nonneg fun n ↦ hf_le (u n) (huC n)
  have hD_tend : Tendsto D atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hfD_tend ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hfD_tend (f (ε / 2)) (hfp (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_lt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hfD_nonneg n)] at hn_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nonneg n)]
    have hlt_half : D n < ε / 2 := by
      by_contra! hge; linarith [hfmono (half_pos hε).le (hD_nonneg n) hge]
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD_tend (ε / 2) (half_pos hε)
    have hDN : D N < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (hD_nonneg N)] using hN N le_rfl
    obtain ⟨z, hzF, hz_dist⟩ := (Metric.infDist_lt_iff hF).mp hDN; rw [dist_eq_norm] at hz_dist
    have hanti_z := antitone_norm_iterate_krasnoselskiiAvg_sub_fixedPt hCconv hMaps ht₀ hT₀ ht hx₀
      hzF
    refine ⟨N, fun m hm k hk ↦ ?_⟩; rw [dist_eq_norm]
    calc ‖u m - u k‖ = ‖(u m - z) + (z - u k)‖ := by abel_nf
      _ ≤ ‖u m - z‖ + ‖z - u k‖ := norm_add_le _ _
      _ = ‖u m - z‖ + ‖u k - z‖ := by rw [norm_sub_rev z]
      _ < ε := by linarith [(hanti_z hm).trans_lt hz_dist, (hanti_z hk).trans_lt hz_dist]
  obtain ⟨p, _, hup⟩ := cauchySeq_tendsto_of_isComplete hCcl.isComplete huC hcauchy
  exact ⟨p, mem_fixedPointsOn_of_tendsto_sub_zero hCcl
    (continuousOn_of_isNonexpansiveOn_krasnoselskiiAvg ht₀.1.ne' hT₀) huC hup hdisp, hup⟩

/-- **Senter--Dotson Condition I Strong Convergence Theorem**: in a uniformly convex real Banach
space $E$, if $C \subseteq E$ is closed and convex, and $T : E \to E$ satisfies $T(C) \subseteq C$,
is nonexpansive on $C$, and satisfies Condition I on $C$, then for every $t \in (0, 1)$ and
$x_0 \in C$, $(T_t^n(x_0))$ converges strongly to a point in $C \cap \mathrm{Fix}(T)$. -/
theorem IsNonexpansiveOn.exists_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn {C : Set E}
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : E → E} (hMaps : MapsTo T C C)
    (hT : IsNonexpansiveOn C T) (hCI : SatisfiesConditionIOn C T) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ fixedPointsOn C T,
      Tendsto (fun n ↦ (_root_.krasnoselskiiAvg t T)^[n] x₀) atTop (nhds p) :=
  exists_fixedPoint_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn_of_avg hCcl hCconv hMaps
    (right_mem_Ioc.mpr zero_lt_one) (by rwa [krasnoselskiiAvg_one]) hCI ht hx₀

end StrongConvergenceUniformConvex

section StrongConvergenceHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Browder--Petryshyn Demicompact Strong Convergence Theorem**: in a real Hilbert space $E$, if
$C \subseteq E$ is bounded, closed, and convex, and $T : E \to E$ satisfies $T(C) \subseteq C$ and
is $k$-strictly pseudocontractive ($0 \le k < 1$) and demicompact on $C$, then $(T_t^n(x_0))$
converges strongly to a point in $C \cap \mathrm{Fix}(T)$ for all $t \in (0, 1 - k)$ and
$x_0 \in C$. -/
theorem IsStrictlyPseudocontractiveOn.exists_fixedPoint_tendsto_of_isDemicompactOn {C : Set E}
    (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {k : ℝ} (hk₀ : 0 ≤ k)
    {T : E → E} (hMaps : MapsTo T C C) (hSPC : IsStrictlyPseudocontractiveOn C k T)
    (hdemi : IsDemicompactOn C T) {t : ℝ} (ht : t ∈ Ioo 0 (1 - k)) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ fixedPointsOn C T,
      Tendsto (fun n ↦ (_root_.krasnoselskiiAvg t T)^[n] x₀) atTop (nhds p) :=
  have hk₁ : k < 1 := (isStrictlyPseudocontractiveOn_iff.mp hSPC).1
  exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn_of_avg hCbdd hCcl hCconv hMaps
    ⟨sub_pos.mpr hk₁, sub_le_self 1 hk₀⟩
    ((isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg hk₁).mp hSPC)
    hdemi ht hx₀

/-- Strong Krasnoselskii convergence in a real Hilbert space $E$ on closed convex subsets for
mappings $T : E \to E$ with $T(C) \subseteq C$ that are $k$-strictly pseudocontractive
($0 \le k < 1$) and satisfy Senter--Dotson Condition I on $C$. -/
theorem IsStrictlyPseudocontractiveOn.exists_fixedPoint_tendsto_of_satisfiesConditionIOn
    {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C) {k : ℝ} (hk₀ : 0 ≤ k) {T : E → E}
    (hMaps : MapsTo T C C) (hSPC : IsStrictlyPseudocontractiveOn C k T)
    (hCI : SatisfiesConditionIOn C T) {t : ℝ} (ht : t ∈ Ioo 0 (1 - k)) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ fixedPointsOn C T,
      Tendsto (fun n ↦ (_root_.krasnoselskiiAvg t T)^[n] x₀) atTop (nhds p) :=
  have hk₁ : k < 1 := (isStrictlyPseudocontractiveOn_iff.mp hSPC).1
  exists_fixedPoint_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn_of_avg hCcl hCconv hMaps
    ⟨sub_pos.mpr hk₁, sub_le_self 1 hk₀⟩
    ((isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg hk₁).mp hSPC)
    hCI ht hx₀

end StrongConvergenceHilbert

/-- Concrete nontrivial strong-convergence witness: on $C = [-1, 1] \subseteq \mathbb{R}$, the
non-asymptotically-regular reflection $T(x) = -x$ satisfies all hypotheses of the
Browder--Göhde--Kirk, Petryshyn demicompactness, and Senter--Dotson Condition I theorems, and its
midpoint Krasnoselskii iteration from $x_0 = 1$ converges strongly to
$0 \in C \cap \mathrm{Fix}(T)$. -/
theorem tendsto_krasnoselskiiAvg_neg_Icc :
    Tendsto (fun n ↦ (krasnoselskiiAvg (1 / 2) (fun x : ℝ ↦ -x))^[n] 1) atTop (nhds (0 : ℝ)) := by
  obtain ⟨p, hp, htp⟩ :=
    isNonexpansiveOn_neg_Icc.exists_tendsto_krasnoselskiiAvg_of_satisfiesConditionIOn
      isClosed_Icc (convex_Icc (-1) 1) mapsTo_neg_Icc satisfiesConditionIOn_neg_Icc
      (t := 1 / 2) ⟨by positivity, by norm_num⟩ (x₀ := 1) (by norm_num)
  rw [fixedPointsOn_neg_Icc, mem_singleton_iff] at hp; rwa [← hp]
