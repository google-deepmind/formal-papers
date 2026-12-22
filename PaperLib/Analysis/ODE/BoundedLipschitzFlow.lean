module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.LocallyFinite

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Locally Lipschitz Partitions of Unity and Global Flows of Bounded Locally Lipschitz ODEs

This module develops two reusable analytical foundations on metric and real Banach spaces:

1. **Locally Lipschitz partitions of unity on metric spaces**
   (`Metric.exists_locallyLipschitz_partitionOfUnity`): every open cover of a pseudometric (in
   particular metric) space admits a locally finite, nonnegative, subordinate partition of unity
   whose members are locally Lipschitz on open balls. The construction combines paracompactness
   (`precise_refinement`) with the `1`-Lipschitz distance-to-complement function `Metric.infDist`.
2. **Global flows of locally Lipschitz, uniformly bounded autonomous vector fields on real Banach
   spaces**: given `v : E → E` that is locally Lipschitz on open balls and uniformly bounded in norm
   by `M ≥ 0`, every initial condition `x ∈ E` admits a unique global integral curve on `ℝ`
   (`ODE.existsUnique_globalSolution_of_locallyLipschitz_bounded`). The resulting global flow
   `ODE.boundedLipschitzFlow` satisfies:
   - initial condition (`ODE.boundedLipschitzFlow_zero`) and ODE everywhere
     (`ODE.hasDerivAt_boundedLipschitzFlow`),
   - global uniqueness (`ODE.eq_boundedLipschitzFlow`),
   - the additive group law (`ODE.boundedLipschitzFlow_add`) and time reversal
     (`ODE.boundedLipschitzFlow_neg`),
   - uniform `M`-Lipschitz time displacement (`ODE.norm_boundedLipschitzFlow_sub_le`),
   - **joint continuity** in `(x, t) ∈ E × ℝ` (`ODE.continuous_boundedLipschitzFlow`),
   - stationarity at zeros of `v` (`ODE.boundedLipschitzFlow_eq_self_of_zero`),
   - invariance of first integrals (`ODE.boundedLipschitzFlow_invariant_of_deriv_zero`) and
     monotonicity of Fréchet-differentiable Lyapunov functionals
     (`ODE.boundedLipschitzFlow_le_of_deriv_nonpos`).
3. **Nontrivial active and sharpness witnesses**: a locally Lipschitz partition of unity on `ℝ`,
   the global jointly continuous flow of `v(x) = sin x` on `ℝ`, and the finite-time blow-up
   sharpness witness `v(x) = x ^ 2` starting at `x₀ = 1` (locally Lipschitz, unbounded, and
   admitting no global solution on `ℝ`).

## Main declarations

- `Metric.exists_locallyLipschitz_partitionOfUnity`: locally Lipschitz partition of unity
  subordinate to any open cover of a pseudometric space.
- `ODE.existsUnique_globalSolution_of_locallyLipschitz_bounded`: global existence and uniqueness on
  `ℝ` for a locally Lipschitz, uniformly bounded autonomous vector field on a real Banach space.
- `ODE.boundedLipschitzFlow`, `ODE.boundedLipschitzFlow_def`: canonical global flow map `E → ℝ → E`.
- `ODE.boundedLipschitzFlow_zero`, `ODE.hasDerivAt_boundedLipschitzFlow`,
  `ODE.eq_boundedLipschitzFlow`: initial value, derivative, and uniqueness API.
- `ODE.boundedLipschitzFlow_add`, `ODE.boundedLipschitzFlow_neg`: group flow law and time reversal.
- `ODE.norm_boundedLipschitzFlow_sub_le`: uniform `M`-Lipschitz bound in time.
- `ODE.continuous_boundedLipschitzFlow`: joint continuity on `E × ℝ`.
- `ODE.boundedLipschitzFlow_eq_self_of_zero`: equilibrium invariance.
- `ODE.boundedLipschitzFlow_invariant_of_deriv_zero`,
  `ODE.boundedLipschitzFlow_le_of_deriv_nonpos`: first-integral conservation and Lyapunov decay.
- `Metric.exists_locallyLipschitz_partitionOfUnity_real_witness`,
  `ODE.exists_boundedLipschitzFlow_sin_witness`,
  `ODE.not_exists_globalSolution_sq_one_witness`: nontrivial active and sharpness witnesses.

## References

* Jaskaran Grover, Changliu Liu, Katia Sycara, *The Before, During, and After of Multi-Robot
  Deadlock*, arXiv:2206.01781 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### 1. Locally Lipschitz Partitions of Unity on Metric Spaces -/

namespace Metric

/-- Every open cover `U : ι → Set X` of a pseudometric (in particular metric) space admits a
subordinate, locally finite, nonnegative partition of unity `χ : ι → X → ℝ` whose members are
locally Lipschitz on open balls. -/
theorem exists_locallyLipschitz_partitionOfUnity {X ι : Type*} [PseudoMetricSpace X]
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cover : ⋃ i, U i = Set.univ) :
    ∃ χ : ι → X → ℝ,
      (∀ i x, 0 ≤ χ i x) ∧
      LocallyFinite (fun i ↦ Function.support (χ i)) ∧
      (∀ i, Function.support (χ i) ⊆ U i) ∧
      (∀ x, ∑ᶠ i, χ i x = 1) ∧
      (∀ i x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (χ i) (Metric.ball x r)) := by
  classical
  obtain ⟨V, hV_open, hV_cover, hV_lf, hVU⟩ := precise_refinement U hU_open hU_cover
  let ψ : ι → X → ℝ := fun i x ↦ if V i = Set.univ then 1 else Metric.infDist x (V i)ᶜ
  have hψ_nonneg : ∀ i x, 0 ≤ ψ i x := fun i x ↦ by
    dsimp [ψ]
    split_ifs
    · exact zero_le_one
    · exact Metric.infDist_nonneg
  have hψ_pos_iff : ∀ i x, 0 < ψ i x ↔ x ∈ V i := fun i x ↦ by
    dsimp [ψ]
    split_ifs with hVi
    · simp [hVi]
    · have hne : ((V i)ᶜ).Nonempty := Set.nonempty_compl.2 hVi
      simpa [Set.mem_compl_iff] using ((hV_open i).isClosed_compl.notMem_iff_infDist_pos hne).symm
  have hψ_support : ∀ i, Function.support (ψ i) = V i := fun i ↦ by
    ext x
    rw [Function.mem_support, ← hψ_pos_iff i x]
    exact ⟨fun h ↦ (hψ_nonneg i x).lt_of_ne' h, ne_of_gt⟩
  have hψ_lip : ∀ i, LipschitzWith 1 (ψ i) := fun i ↦ by
    dsimp [ψ]
    split_ifs
    · exact (LipschitzWith.const (1 : ℝ)).weaken zero_le_one
    · exact Metric.lipschitz_infDist_pt (V i)ᶜ
  let S : X → ℝ := fun x ↦ ∑ᶠ j, ψ j x
  have hball_fin : ∀ x : X, ∃ ρ > 0, ∃ s : Finset ι,
      ∀ y ∈ Metric.ball x ρ, Function.support (fun j ↦ ψ j y) ⊆ (s : Set ι) := by
    intro x
    obtain ⟨W, hW_nhds, hW_fin⟩ := hV_lf x
    obtain ⟨ρ, hρ_pos, hball_W⟩ := Metric.mem_nhds_iff.1 hW_nhds
    refine ⟨ρ, hρ_pos, hW_fin.toFinset, fun y hy j hj ↦ ?_⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨y, by rwa [← hψ_support j], hball_W hy⟩
  have hS_pos : ∀ x : X, 0 < S x := by
    intro x
    obtain ⟨ρ, hρ_pos, s, hs⟩ := hball_fin x
    have hsup : Function.support (fun j ↦ ψ j x) ⊆ (s : Set ι) := hs x (Metric.mem_ball_self hρ_pos)
    rw [show S x = ∑ j ∈ s, ψ j x from finsum_eq_sum_of_support_subset _ hsup]
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.1 (hV_cover.symm ▸ Set.mem_univ x)
    have hj₀_pos : 0 < ψ j₀ x := (hψ_pos_iff j₀ x).2 hj₀
    exact Finset.sum_pos' (fun j _ ↦ hψ_nonneg j x) ⟨j₀, hsup (ne_of_gt hj₀_pos), hj₀_pos⟩
  have hψ_le_S : ∀ i x, ψ i x ≤ S x := by
    intro i x
    obtain ⟨ρ, hρ_pos, s, hs⟩ := hball_fin x
    have hsup : Function.support (fun j ↦ ψ j x) ⊆ (s : Set ι) := hs x (Metric.mem_ball_self hρ_pos)
    rw [show S x = ∑ j ∈ s, ψ j x from finsum_eq_sum_of_support_subset _ hsup]
    by_cases hi : i ∈ s
    · exact Finset.single_le_sum (fun j _ ↦ hψ_nonneg j x) hi
    · have hzero : ψ i x = 0 := by
        by_contra hne
        exact hi (hsup hne)
      rw [hzero]
      exact Finset.sum_nonneg fun j _ ↦ hψ_nonneg j x
  let χ : ι → X → ℝ := fun i x ↦ ψ i x / S x
  have hχ_support : ∀ i, Function.support (χ i) = V i := fun i ↦ by
    ext x
    rw [← hψ_support i, Function.mem_support, Function.mem_support]
    exact div_ne_zero_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hS_pos x).ne'⟩⟩
  refine ⟨χ, fun i x ↦ div_nonneg (hψ_nonneg i x) (hS_pos x).le,
    by simpa only [hχ_support] using hV_lf, fun i ↦ by rw [hχ_support i]; exact hVU i, ?_, ?_⟩
  · intro x
    obtain ⟨ρ, hρ_pos, s, hs⟩ := hball_fin x
    have hsup_ψ : Function.support (fun j ↦ ψ j x) ⊆ (s : Set ι) :=
      hs x (Metric.mem_ball_self hρ_pos)
    have hsup_χ : Function.support (fun j ↦ χ j x) ⊆ (s : Set ι) :=
      fun j hj ↦ hsup_ψ (div_ne_zero_iff.1 hj).1
    rw [finsum_eq_sum_of_support_subset (fun j ↦ χ j x) hsup_χ]
    dsimp [χ]
    rw [← Finset.sum_div, ← finsum_eq_sum_of_support_subset (fun j ↦ ψ j x) hsup_ψ]
    exact div_self (hS_pos x).ne'
  · intro i x
    obtain ⟨ρ, hρ_pos, s, hs⟩ := hball_fin x
    have hS_eq : ∀ y ∈ Metric.ball x ρ, S y = ∑ j ∈ s, ψ j y := fun y hy ↦
      finsum_eq_sum_of_support_subset (fun j ↦ ψ j y) (hs y hy)
    have hS_lip : ∀ y ∈ Metric.ball x ρ, ∀ z ∈ Metric.ball x ρ,
        |S y - S z| ≤ (s.card : ℝ) * dist y z := by
      intro y hy z hz
      rw [hS_eq y hy, hS_eq z hz, ← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ s, (ψ j y - ψ j z)| ≤ ∑ j ∈ s, |ψ j y - ψ j z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ s, dist y z := Finset.sum_le_sum fun j _ ↦ by
            simpa [Real.dist_eq] using (hψ_lip j).dist_le_mul y z
        _ = (s.card : ℝ) * dist y z := by simp
    have hSx_pos : 0 < S x := hS_pos x
    let r : ℝ := min ρ (S x / (2 * ((s.card : ℝ) + 1)))
    have hr_pos : 0 < r := lt_min hρ_pos (by positivity)
    have hS_lower : ∀ y ∈ Metric.ball x r, S x / 2 ≤ S y := by
      intro y hy
      have hyρ : y ∈ Metric.ball x ρ := Metric.ball_subset_ball (min_le_left _ _) hy
      have hdist : dist y x < S x / (2 * ((s.card : ℝ) + 1)) :=
        (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
      have hdiff : |S y - S x| ≤ S x / 2 := by
        calc
          |S y - S x| ≤ (s.card : ℝ) * dist y x := hS_lip y hyρ x (Metric.mem_ball_self hρ_pos)
          _ ≤ ((s.card : ℝ) + 1) * dist y x := by gcongr; linarith
          _ ≤ ((s.card : ℝ) + 1) * (S x / (2 * ((s.card : ℝ) + 1))) := by gcongr
          _ = S x / 2 := by field_simp
      linarith [(abs_le.1 hdiff).1]
    let L : ℝ≥0 := ⟨(1 + (s.card : ℝ)) / (S x / 2), by positivity⟩
    refine ⟨r, hr_pos, L, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have hyρ : y ∈ Metric.ball x ρ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hzρ : z ∈ Metric.ball x ρ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hSy_lb : S x / 2 ≤ S y := hS_lower y hy
    have hSy_pos : 0 < S y := hS_pos y
    have hSz_pos : 0 < S z := hS_pos z
    have hχz_le : |χ i z| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hψ_nonneg i z) hSz_pos.le)]
      exact (div_le_one hSz_pos).2 (hψ_le_S i z)
    have hsplit : χ i y - χ i z = (ψ i y - ψ i z) / S y + χ i z * (S z - S y) / S y := by
      dsimp [χ]
      field_simp [hSy_pos.ne', hSz_pos.ne']
      ring
    rw [Real.dist_eq, hsplit]
    have hψ_step : |ψ i y - ψ i z| ≤ dist y z := by
      simpa [Real.dist_eq] using (hψ_lip i).dist_le_mul y z
    have hS_step : |S z - S y| ≤ (s.card : ℝ) * dist y z := by
      rw [abs_sub_comm]
      exact hS_lip y hyρ z hzρ
    calc
      |(ψ i y - ψ i z) / S y + χ i z * (S z - S y) / S y|
          ≤ |(ψ i y - ψ i z) / S y| + |χ i z * (S z - S y) / S y| := abs_add_le _ _
      _ = |ψ i y - ψ i z| / S y + |χ i z| * |S z - S y| / S y := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hSy_pos]
      _ ≤ dist y z / S y + 1 * ((s.card : ℝ) * dist y z) / S y := by gcongr
      _ = (1 + (s.card : ℝ)) * dist y z / S y := by ring
      _ ≤ (1 + (s.card : ℝ)) * dist y z / (S x / 2) := by gcongr
      _ = (L : ℝ) * dist y z := by
        change (1 + (s.card : ℝ)) * dist y z / (S x / 2) =
          ((1 + (s.card : ℝ)) / (S x / 2)) * dist y z
        ring

end Metric

/-! ### 2. Global Flow of a Locally Lipschitz, Uniformly Bounded Autonomous Vector Field -/

namespace ODE

section NormedGroupHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field that is Lipschitz on an open ball around every point is continuous. -/
private lemma continuous_of_forall_ball_lipschitz {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r)) :
    Continuous v := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨r, hr, L, hL⟩ := hv_lip x
  exact hL.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- Negating a locally Lipschitz vector field preserves local Lipschitzness on balls. -/
private lemma forall_ball_lipschitz_neg {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r)) :
    ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (fun y ↦ -v y) (Metric.ball x r) := by
  intro x
  obtain ⟨r, hr, L, hL⟩ := hv_lip x
  refine ⟨r, hr, L, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  simpa only [dist_neg_neg] using hL.dist_le_mul a ha b hb

/-- Negating a uniformly bounded vector field preserves uniform boundedness. -/
private lemma bounded_neg {v : E → E} (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖-v x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hv_bdd
  exact ⟨M, hM0, fun x ↦ by simpa only [norm_neg] using hM x⟩

/-- A locally Lipschitz, uniformly bounded vector field is uniformly Lipschitz on a uniform metric
thickening `⋃ z ∈ K, ball z δ` of any compact set `K`. -/
private lemma exists_thickening_lipschitzOnWith {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M)
    {K : Set E} (hK : IsCompact K) :
    ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (⋃ z ∈ K, Metric.ball z δ) := by
  classical
  choose r hr L hL using hv_lip
  have hcover : K ⊆ ⋃ y ∈ K, Metric.ball y (r y / 2) := fun y hy ↦
    Set.mem_biUnion hy (Metric.mem_ball_self (half_pos (hr y)))
  obtain ⟨F, -, hF_fin, hKF⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball) hcover
  let Fs : Finset E := hF_fin.toFinset
  have hKFs : K ⊆ ⋃ y ∈ Fs, Metric.ball y (r y / 2) := by
    intro z hz
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.1 (hKF hz)
    exact Set.mem_biUnion (hF_fin.mem_toFinset.2 hyF) hzy
  rcases Fs.eq_empty_or_nonempty with hFs_empty | hFs
  · have hK_empty : K = ∅ := Set.eq_empty_of_subset (by simpa [hFs_empty] using hKFs) rfl
    exact ⟨1, zero_lt_one, 0, by simp [hK_empty]⟩
  let δ : ℝ := Fs.inf' hFs (fun y ↦ r y / 4)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFs).2 fun y _ ↦ by linarith [hr y]
  let L₀ : ℝ≥0 := Fs.sup' hFs L
  let L_all : ℝ≥0 := max L₀ ⟨2 * M / δ, by positivity⟩
  refine ⟨δ, hδ_pos, L_all, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rcases lt_or_ge (dist a b) δ with hab | hab
  · obtain ⟨z, hzK, haz⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.1 (hKFs hzK)
    have hδ_le : δ ≤ r y / 4 := Finset.inf'_le (fun u ↦ r u / 4) hyF
    have hay : a ∈ Metric.ball y (r y) := by
      rw [Metric.mem_ball] at haz hzy ⊢
      calc
        dist a y ≤ dist a z + dist z y := dist_triangle a z y
        _ < δ + r y / 2 := add_lt_add haz hzy
        _ ≤ r y / 4 + r y / 2 := by linarith
        _ < r y := by linarith [hr y]
    have hby : b ∈ Metric.ball y (r y) := by
      rw [Metric.mem_ball] at haz hzy ⊢
      have hay' : dist a y < δ + r y / 2 := (dist_triangle a z y).trans_lt (add_lt_add haz hzy)
      calc
        dist b y ≤ dist b a + dist a y := dist_triangle b a y
        _ = dist a b + dist a y := by rw [dist_comm]
        _ < δ + (δ + r y / 2) := add_lt_add hab hay'
        _ ≤ r y / 4 + (r y / 4 + r y / 2) := by linarith
        _ = r y := by ring
    have hLy_le : (L y : ℝ) ≤ (L_all : ℝ) := by
      exact_mod_cast (Finset.le_sup' L hyF).trans (le_max_left _ _)
    calc
      dist (v a) (v b) ≤ (L y : ℝ) * dist a b := (hL y).dist_le_mul a hay b hby
      _ ≤ (L_all : ℝ) * dist a b := mul_le_mul_of_nonneg_right hLy_le dist_nonneg
  · have hbound_le : 2 * M / δ ≤ (L_all : ℝ) := by
      have : (⟨2 * M / δ, by positivity⟩ : ℝ≥0) ≤ L_all := le_max_right _ _
      exact_mod_cast this
    calc
      dist (v a) (v b) = ‖v a - v b‖ := dist_eq_norm _ _
      _ ≤ ‖v a‖ + ‖v b‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM a) (hM b)
      _ = (2 * M / δ) * δ := by field_simp [hδ_pos.ne']; ring
      _ ≤ (2 * M / δ) * dist a b := mul_le_mul_of_nonneg_left hab (by positivity)
      _ ≤ (L_all : ℝ) * dist a b := mul_le_mul_of_nonneg_right hbound_le dist_nonneg

/-- An `M`-Lipschitz curve on `[0, T*)` in a Banach space has a left endpoint limit `y` at `T*`
satisfying `dist (γstar t) y ≤ M * (T* - t)`. -/
private lemma exists_left_limit_of_lipschitz [CompleteSpace E] {γstar : ℝ → E} {Tstar M : ℝ}
    (hTstar_pos : 0 < Tstar) (hM0 : 0 ≤ M)
    (hγstar_lip : ∀ s ∈ Set.Ico 0 Tstar, ∀ t ∈ Set.Ico 0 Tstar,
      dist (γstar s) (γstar t) ≤ M * |s - t|) :
    ∃ y : E, (∀ t ∈ Set.Ico 0 Tstar, dist (γstar t) y ≤ M * (Tstar - t)) ∧
      Tendsto (fun n : ℕ ↦ γstar (Tstar - Tstar / ((n : ℝ) + 2))) atTop (𝓝 y) := by
  let u : ℕ → ℝ := fun n ↦ Tstar - Tstar / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ico 0 Tstar := by
    intro n
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac_pos : 0 < Tstar / ((n : ℝ) + 2) := by positivity
    have hfrac_le : Tstar / ((n : ℝ) + 2) ≤ Tstar := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hu_tendsto : Tendsto u atTop (𝓝 Tstar) := by
    have h1 : Tendsto (fun n : ℕ ↦ Tstar / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h1
  have hγu_cauchy : CauchySeq (fun n ↦ γstar (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hu_c : CauchySeq u := hu_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hu_c
    obtain ⟨N, hN⟩ := hu_c (ε / (M + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc
      dist (γstar (u m)) (γstar (u n)) ≤ M * |u m - u n| :=
        hγstar_lip (u m) (hu_mem m) (u n) (hu_mem n)
      _ ≤ (M + 1) * dist (u m) (u n) := by
        rw [Real.dist_eq]; gcongr; linarith
      _ < (M + 1) * (ε / (M + 1)) := by gcongr; exact hN m hm n hn
      _ = ε := by field_simp
  obtain ⟨y, hy_tendsto⟩ := cauchySeq_tendsto_of_complete hγu_cauchy
  refine ⟨y, fun t ht ↦ ?_, hy_tendsto⟩
  have hlim_l : Tendsto (fun n ↦ dist (γstar t) (γstar (u n))) atTop (𝓝 (dist (γstar t) y)) :=
    tendsto_const_nhds.dist hy_tendsto
  have hlim_r : Tendsto (fun n ↦ M * |t - u n|) atTop (𝓝 (M * (Tstar - t))) := by
    have h1 : Tendsto (fun n ↦ M * |t - u n|) atTop (𝓝 (M * |t - Tstar|)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hu_tendsto).abs
    have habs : |t - Tstar| = Tstar - t := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
    rwa [habs] at h1
  exact le_of_tendsto_of_tendsto hlim_l hlim_r
    (Eventually.of_forall fun n ↦ hγstar_lip t ht (u n) (hu_mem n))

end NormedGroupHelpers

section NormedSpaceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness on `[a, b]` anchored at the left endpoint `a` for a locally Lipschitz, uniformly
bounded vector field. -/
private lemma eqOn_Icc_of_eq_left {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M)
    {a b : ℝ} {f g : ℝ → E}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (v (f t)) (Set.Ici t) t)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt g (v (g t)) (Set.Ici t) t)
    (ha : f a = g a) :
    Set.EqOn f g (Set.Icc a b) := by
  let K : Set E := f '' Set.Icc a b ∪ g '' Set.Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hf_cont).union
    (isCompact_Icc.image_of_continuousOn hg_cont)
  obtain ⟨δ, hδ_pos, L, hL⟩ := exists_thickening_lipschitzOnWith hv_lip hM0 hM hK
  let U : Set E := ⋃ z ∈ K, Metric.ball z δ
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ v y) (s := fun _ ↦ U) (K := L)
    (fun _ _ ↦ hL) hf_cont hf'
    (fun t ht ↦ Set.mem_biUnion (Or.inl ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩)
      (Metric.mem_ball_self hδ_pos))
    hg_cont hg'
    (fun t ht ↦ Set.mem_biUnion (Or.inr ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩)
      (Metric.mem_ball_self hδ_pos)) ha

/-- Uniqueness on `[a, b]` anchored at the right endpoint `b` for a locally Lipschitz, uniformly
bounded vector field. -/
private lemma eqOn_Icc_of_eq_right {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M)
    {a b : ℝ} {f g : ℝ → E}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ t ∈ Set.Ioc a b, HasDerivWithinAt f (v (f t)) (Set.Iic t) t)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg' : ∀ t ∈ Set.Ioc a b, HasDerivWithinAt g (v (g t)) (Set.Iic t) t)
    (hb : f b = g b) :
    Set.EqOn f g (Set.Icc a b) := by
  let K : Set E := f '' Set.Icc a b ∪ g '' Set.Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hf_cont).union
    (isCompact_Icc.image_of_continuousOn hg_cont)
  obtain ⟨δ, hδ_pos, L, hL⟩ := exists_thickening_lipschitzOnWith hv_lip hM0 hM hK
  let U : Set E := ⋃ z ∈ K, Metric.ball z δ
  refine ODE_solution_unique_of_mem_Icc_left (v := fun _ y ↦ v y) (s := fun _ ↦ U) (K := L)
    (fun _ _ ↦ hL) hf_cont hf'
    (fun t ht ↦ Set.mem_biUnion (Or.inl ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩)
      (Metric.mem_ball_self hδ_pos))
    hg_cont hg'
    (fun t ht ↦ Set.mem_biUnion (Or.inr ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩)
      (Metric.mem_ball_self hδ_pos)) hb

/-- Any two global solutions of `γ' = v ∘ γ` with the same value at `0` coincide on all of `ℝ`. -/
private lemma eq_of_hasDerivAt_global {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M)
    {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (v (f t)) t) (hg : ∀ t, HasDerivAt g (v (g t)) t)
    (h0 : f 0 = g 0) :
    f = g := by
  funext t
  let a : ℝ := min 0 t - 1
  let b : ℝ := max 0 t + 1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo a b :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  have ht_mem : t ∈ Set.Icc a b :=
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun s ↦ (hf s).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  let K : Set E := f '' Set.Icc a b ∪ g '' Set.Icc a b
  have hK : IsCompact K := (isCompact_Icc.image hf_cont).union (isCompact_Icc.image hg_cont)
  obtain ⟨δ, hδ_pos, L, hL⟩ := exists_thickening_lipschitzOnWith hv_lip hM0 hM hK
  let U : Set E := ⋃ z ∈ K, Metric.ball z δ
  exact ODE_solution_unique_of_mem_Icc (v := fun _ y ↦ v y) (s := fun _ ↦ U) (K := L)
    (fun _ _ ↦ hL) h0_mem hf_cont.continuousOn (fun s _ ↦ hf s)
    (fun s hs ↦ Set.mem_biUnion (Or.inl ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)
      (Metric.mem_ball_self hδ_pos))
    hg_cont.continuousOn (fun s _ ↦ hg s)
    (fun s hs ↦ Set.mem_biUnion (Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)
      (Metric.mem_ball_self hδ_pos)) h0 ht_mem

/-- A curve solving `γ' = v ∘ γ` on `[0, T*)` that approaches `y` linearly as `t → T*⁻` agrees
near `T*` with the shifted local solution through `y`. -/
private lemma eqOn_overlap_of_left_limit [CompleteSpace E] {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M Tstar ε : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M)
    (hTstar_pos : 0 < Tstar) (hε_pos : 0 < ε)
    {γstar η : ℝ → E} {y : E}
    (hγstar_deriv : ∀ t ∈ Set.Ico 0 Tstar, HasDerivAt γstar (v (γstar t)) t)
    (hdist_y : ∀ t ∈ Set.Ico 0 Tstar, dist (γstar t) y ≤ M * (Tstar - t))
    (hy_tendsto : Tendsto (fun n : ℕ ↦ γstar (Tstar - Tstar / ((n : ℝ) + 2))) atTop (𝓝 y))
    (hη_zero : η 0 = y)
    (hη_deriv : ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt η (v (η s)) s) :
    ∀ t ∈ Set.Ico (Tstar - min (Tstar / 2) ε) Tstar, γstar t = η (t - Tstar) := by
  let δ : ℝ := min (Tstar / 2) ε
  have hδ_pos : 0 < δ := lt_min (half_pos hTstar_pos) hε_pos
  have hδ_lt_Tstar : δ < Tstar := (min_le_left _ _).trans_lt (half_lt_self hTstar_pos)
  let u : ℕ → ℝ := fun n ↦ Tstar - Tstar / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ico 0 Tstar := fun n ↦ by
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac_pos : 0 < Tstar / ((n : ℝ) + 2) := by positivity
    have hfrac_le : Tstar / ((n : ℝ) + 2) ≤ Tstar := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  have hu_tendsto : Tendsto u atTop (𝓝 Tstar) := by
    have h1 : Tendsto (fun n : ℕ ↦ Tstar / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h1
  let γext : ℝ → E := fun t ↦ if t < Tstar then γstar t else y
  have hγext_cont : ContinuousOn γext (Set.Icc (Tstar - δ) Tstar) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with ht_lt | ht_eq
    · have hev : γext =ᶠ[𝓝 t] γstar := by
        filter_upwards [Iio_mem_nhds ht_lt] with s hs
        simp [γext, Set.mem_Iio.1 hs]
      exact ((hγstar_deriv t ⟨by linarith [ht.1], ht_lt⟩).continuousAt.congr
        hev.symm).continuousWithinAt
    · rw [ht_eq, Metric.continuousWithinAt_iff]
      intro r hr
      refine ⟨r / (M + 1), by positivity, fun s hs hdist ↦ ?_⟩
      simp only [γext, lt_irrefl, ↓reduceIte]
      by_cases hs_lt : s < Tstar
      · simp only [hs_lt, ↓reduceIte]
        calc
          dist (γstar s) y ≤ M * (Tstar - s) := hdist_y s ⟨by linarith [hs.1], hs_lt⟩
          _ ≤ (M + 1) * dist s Tstar := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs_lt)]
            gcongr; linarith
          _ < (M + 1) * (r / (M + 1)) := by gcongr
          _ = r := by field_simp
      · simp only [hs_lt, ↓reduceIte, dist_self]
        exact hr
  have hvγext_cont : ContinuousOn (fun s ↦ v (γext s)) (Set.Icc (Tstar - δ) Tstar) :=
    (continuous_of_forall_ball_lipschitz hv_lip).comp_continuousOn hγext_cont
  have hγext_int : ∀ t ∈ Set.Icc (Tstar - δ) Tstar,
      γext t = y + ∫ s in Tstar..t, v (γext s) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · rw [ht_eq]
      simp [γext]
    · have hseq_eq : ∀ᶠ n in atTop,
          γstar (u n) - γstar t = ∫ s in t..(u n), v (γext s) := by
        filter_upwards [hu_tendsto.eventually (Ioi_mem_nhds ht_lt)] with n hn
        have hsub : Set.uIcc t (u n) ⊆ Set.Icc (Tstar - δ) Tstar := by
          rw [Set.uIcc_of_le hn.le]
          exact fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.trans (hu_mem n).2.le⟩
        have hderiv_n : ∀ s ∈ Set.uIcc t (u n), HasDerivAt γstar (v (γext s)) s := by
          intro s hs
          rw [Set.uIcc_of_le hn.le] at hs
          have hs_lt : s < Tstar := hs.2.trans_lt (hu_mem n).2
          have hs_eq : γext s = γstar s := by simp [γext, hs_lt]
          rw [hs_eq]
          exact hγstar_deriv s ⟨by linarith [ht.1, hs.1], hs_lt⟩
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_n
          (hvγext_cont.mono hsub).intervalIntegrable).symm
      have hlim_l : Tendsto (fun n ↦ γstar (u n) - γstar t) atTop (𝓝 (y - γstar t)) :=
        hy_tendsto.sub tendsto_const_nhds
      have hlim_r : Tendsto (fun n ↦ ∫ s in t..(u n), v (γext s)) atTop
          (𝓝 (∫ s in t..Tstar, v (γext s))) := by
        have hprim_cont : ContinuousOn (fun b ↦ ∫ s in t..b, v (γext s))
            (Set.Icc (Tstar - δ) Tstar) := by
          have huIcc_eq : Set.uIcc (Tstar - δ) Tstar = Set.Icc (Tstar - δ) Tstar :=
            Set.uIcc_of_le (by linarith)
          have hint : IntervalIntegrable (fun s ↦ v (γext s)) MeasureTheory.volume
              (Tstar - δ) Tstar :=
            hvγext_cont.intervalIntegrable_of_Icc (by linarith)
          simpa only [huIcc_eq] using
            intervalIntegral.continuousOn_primitive_interval' hint (huIcc_eq.symm ▸ ht)
        have hu_in : ∀ᶠ n in atTop, u n ∈ Set.Icc (Tstar - δ) Tstar := by
          filter_upwards [hu_tendsto.eventually (Ioi_mem_nhds (by linarith : Tstar - δ < Tstar))]
            with n hn
          exact ⟨hn.le, (hu_mem n).2.le⟩
        exact (hprim_cont Tstar ⟨by linarith, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto hu_in)
      have heq_int : y - γstar t = ∫ s in t..Tstar, v (γext s) :=
        tendsto_nhds_unique (hlim_l.congr' hseq_eq) hlim_r
      have hsymm : ∫ s in Tstar..t, v (γext s) = -(∫ s in t..Tstar, v (γext s)) :=
        intervalIntegral.integral_symm t Tstar
      simp only [γext, ht_lt, ↓reduceIte, hsymm, ← heq_int]
      abel
  have hγext_deriv_left : ∀ t ∈ Set.Ioc (Tstar - δ) Tstar,
      HasDerivWithinAt γext (v (γext t)) (Set.Iic t) t := by
    intro t ht
    have hsub_t : Set.Icc (Tstar - δ) t ⊆ Set.Icc (Tstar - δ) Tstar :=
      Set.Icc_subset_Icc_right ht.2
    have h_int : IntervalIntegrable (fun s ↦ v (γext s)) MeasureTheory.volume Tstar t := by
      have huIcc : Set.uIcc Tstar t ⊆ Set.Icc (Tstar - δ) Tstar := by
        rw [Set.uIcc_of_ge ht.2]
        exact fun s hs ↦ ⟨ht.1.le.trans hs.1, hs.2⟩
      exact (hvγext_cont.mono huIcc).intervalIntegrable
    have hnhds_eq : 𝓝[Set.Icc (Tstar - δ) t] t = 𝓝[Set.Iic t] t :=
      nhdsWithin_Icc_eq_nhdsLE ht.1
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ v (γext s)) (𝓝[Set.Iic t] t) := by
      rw [← hnhds_eq]
      exact (hvγext_cont.mono hsub_t).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hcont_t : ContinuousWithinAt (fun s ↦ v (γext s)) (Set.Iic t) t := by
      rw [ContinuousWithinAt, ← hnhds_eq]
      exact (hvγext_cont.mono hsub_t) t ⟨ht.1.le, le_rfl⟩
    have hadd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic t)
      h_int hmeas hcont_t).const_add y
    have hev : (fun u ↦ y + ∫ s in Tstar..u, v (γext s)) =ᶠ[𝓝[Set.Iic t] t] γext := by
      rw [← hnhds_eq]
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hγext_int s (hsub_t hs)).symm
    exact hadd.congr_of_eventuallyEq hev.symm (hγext_int t ⟨ht.1.le, ht.2⟩)
  let ηshift : ℝ → E := fun t ↦ η (t - Tstar)
  have hηshift_deriv : ∀ t ∈ Set.Icc (Tstar - δ) Tstar,
      HasDerivAt ηshift (v (ηshift t)) t := by
    intro t ht
    have hmem : t - Tstar ∈ Set.Icc (-ε) ε :=
      ⟨by linarith [ht.1, min_le_right (Tstar / 2) ε], by linarith [ht.2]⟩
    simpa only [ηshift, Function.comp_def, one_smul] using
      (hη_deriv (t - Tstar) hmem).scomp t ((hasDerivAt_id' t).sub_const Tstar)
  have heq_overlap : Set.EqOn γext ηshift (Set.Icc (Tstar - δ) Tstar) :=
    eqOn_Icc_of_eq_right hv_lip hM0 hM hγext_cont hγext_deriv_left
      (fun t ht ↦ (hηshift_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hηshift_deriv t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
      (by simp [γext, ηshift, hη_zero])
  intro t ht
  have h1 := heq_overlap ⟨ht.1, ht.2.le⟩
  simpa only [γext, ht.2, ↓reduceIte] using h1

section Complete

variable [CompleteSpace E]

/-- Local two-sided solution around any point `y ∈ E` via radial retraction and
`ODE.globalSolution`. -/
private lemma exists_local_solution {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M) (y : E) :
    ∃ ε > 0, ∃ η : ℝ → E, η 0 = y ∧ ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt η (v (η s)) s := by
  obtain ⟨r, hr_pos, L, hL⟩ := hv_lip y
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hL_closed : LipschitzOnWith L v (Metric.closedBall y (r / 2)) :=
    hL.mono (Metric.closedBall_subset_ball (by linarith))
  let v_loc : E → E := v ∘ TauCeti.centeredRadialRetraction y (r / 2)
  have hv_loc_lip : LipschitzWith (L * 2) v_loc :=
    hL_closed.comp_centeredRadialRetraction hr2_pos.le
  let η : ℝ → E := ODE.globalSolution v_loc hv_loc_lip y
  have hη0 : η 0 = y := ODE.globalSolution_zero v_loc hv_loc_lip y
  have hη_deriv : ∀ s, HasDerivAt η (v_loc (η s)) s :=
    ODE.hasDerivAt_globalSolution v_loc hv_loc_lip y
  have hη_lip : ∀ s, ‖η s - y‖ ≤ M * |s| := fun s ↦ by
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := η) (f' := fun u ↦ v_loc (η u)) (s := Set.univ) (C := M)
      (fun u _ ↦ (hη_deriv u).hasDerivWithinAt)
      (fun u _ ↦ hM (TauCeti.centeredRadialRetraction y (r / 2) (η u)))
      convex_univ (Set.mem_univ 0) (Set.mem_univ s)
    simpa only [hη0, sub_zero, Real.norm_eq_abs] using hnorm
  let ε : ℝ := (r / 2) / (M + 1)
  refine ⟨ε, by positivity, η, hη0, fun s hs ↦ ?_⟩
  have hη_mem : η s ∈ Metric.closedBall y (r / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖η s - y‖ ≤ M * |s| := hη_lip s
      _ ≤ M * ε := mul_le_mul_of_nonneg_left (abs_le.2 hs) hM0
      _ ≤ (M + 1) * ε := by gcongr; linarith
      _ = r / 2 := by dsimp [ε]; field_simp
  have hv_eq : v_loc (η s) = v (η s) := by
    dsimp [v_loc]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall hη_mem]
  simpa only [hv_eq] using hη_deriv s

/-- Forward global existence on `[0, ∞)` (with full two-sided derivative at every `t ≥ 0`,
including `t = 0`) for a locally Lipschitz, uniformly bounded autonomous vector field. -/
private lemma exists_forward_solution {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖v x‖ ≤ M) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ≥ 0, HasDerivAt γ (v (γ t)) t := by
  classical
  let S : Set ℝ :=
    {T : ℝ | 0 ≤ T ∧ ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (v (γ t)) t}
  obtain ⟨ε₀, hε₀_pos, η₀, hη₀_zero, hη₀_deriv⟩ := exists_local_solution hv_lip hM0 hM x
  have hε₀_mem : ε₀ ∈ S :=
    ⟨hε₀_pos.le, η₀, hη₀_zero, fun t ht ↦ hη₀_deriv t ⟨by linarith [ht.1], ht.2⟩⟩
  have hS_nonempty : S.Nonempty := ⟨ε₀, hε₀_mem⟩
  have huniq_S : ∀ {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → E},
      γ₁ 0 = x → (∀ t ∈ Set.Icc 0 T₁, HasDerivAt γ₁ (v (γ₁ t)) t) →
      γ₂ 0 = x → (∀ t ∈ Set.Icc 0 T₂, HasDerivAt γ₂ (v (γ₂ t)) t) →
      ∀ t ∈ Set.Icc 0 (min T₁ T₂), γ₁ t = γ₂ t := fun hγ₁0 hγ₁d hγ₂0 hγ₂d t ht ↦
    eqOn_Icc_of_eq_left hv_lip hM0 hM
      (fun s hs ↦ (hγ₁d s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hγ₁d s ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩).hasDerivWithinAt)
      (fun s hs ↦ (hγ₂d s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hγ₂d s ⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩).hasDerivWithinAt)
      (hγ₁0.trans hγ₂0.symm) ht
  have hS_unbdd : ¬ BddAbove S := by
    intro hbdd
    let Tstar : ℝ := sSup S
    have hTstar_pos : 0 < Tstar := lt_of_lt_of_le hε₀_pos (le_csSup hbdd hε₀_mem)
    have hex_gt : ∀ t < Tstar, ∃ T ∈ S, t < T := fun t ht ↦ exists_lt_of_lt_csSup hS_nonempty ht
    let γstar : ℝ → E := fun t ↦
      if 0 ≤ t then
        if ht : t < Tstar then (hex_gt t ht).choose_spec.1.2.choose t else 0
      else η₀ t
    have hγstar_eq : ∀ {T : ℝ} {γ : ℝ → E},
        γ 0 = x → (∀ t ∈ Set.Icc 0 T, HasDerivAt γ (v (γ t)) t) →
        ∀ t ∈ Set.Ico 0 (min T Tstar), γstar t = γ t := by
      intro T γ hγ0 hγd t ht
      have htT : t < T := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have htS : t < Tstar := lt_of_lt_of_le ht.2 (min_le_right _ _)
      simp only [γstar, ht.1, htS, ↓reduceIte, ↓reduceDIte]
      set hT := hex_gt t htS
      exact huniq_S hT.choose_spec.1.2.choose_spec.1 hT.choose_spec.1.2.choose_spec.2 hγ0 hγd t
        ⟨ht.1, le_min hT.choose_spec.2.le htT.le⟩
    have hγstar_zero : γstar 0 = x := by
      rw [hγstar_eq hη₀_zero (fun t ht ↦ hη₀_deriv t ⟨by linarith [ht.1], ht.2⟩) 0
        ⟨le_rfl, lt_min hε₀_pos hTstar_pos⟩, hη₀_zero]
    have hγstar_deriv : ∀ t ∈ Set.Ico 0 Tstar, HasDerivAt γstar (v (γstar t)) t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hev : γstar =ᶠ[𝓝 (0 : ℝ)] η₀ := by
          filter_upwards [Iio_mem_nhds (lt_min hε₀_pos hTstar_pos)] with s hs
          by_cases hs0 : 0 ≤ s
          · exact hγstar_eq hη₀_zero (fun u hu ↦ hη₀_deriv u ⟨by linarith [hu.1], hu.2⟩) s
              ⟨hs0, hs⟩
          · simp only [γstar, hs0, ↓reduceIte]
        rw [hγstar_zero, ← hη₀_zero]
        exact (hη₀_deriv 0 ⟨by linarith, hε₀_pos.le⟩).congr_of_eventuallyEq hev
      · obtain ⟨T, hT_mem, ht_lt_T⟩ := hex_gt t ht.2
        obtain ⟨γT, hγT0, hγTd⟩ := hT_mem.2
        have hev : γstar =ᶠ[𝓝 t] γT := by
          filter_upwards [Ioo_mem_nhds ht_pos (lt_min ht_lt_T ht.2)] with s hs
          exact hγstar_eq hγT0 hγTd s ⟨hs.1.le, hs.2⟩
        rw [hγstar_eq hγT0 hγTd t ⟨ht.1, lt_min ht_lt_T ht.2⟩]
        exact (hγTd t ⟨ht.1, ht_lt_T.le⟩).congr_of_eventuallyEq hev
    have hγstar_lip : ∀ s ∈ Set.Ico 0 Tstar, ∀ t ∈ Set.Ico 0 Tstar,
        dist (γstar s) (γstar t) ≤ M * |s - t| := by
      intro s hs t ht
      obtain ⟨T, hT_mem, hmax_lt_T⟩ := hex_gt (max s t) (max_lt hs.2 ht.2)
      obtain ⟨γT, hγT0, hγTd⟩ := hT_mem.2
      rw [hγstar_eq hγT0 hγTd s ⟨hs.1, lt_min ((le_max_left s t).trans_lt hmax_lt_T) hs.2⟩,
        hγstar_eq hγT0 hγTd t ⟨ht.1, lt_min ((le_max_right s t).trans_lt hmax_lt_T) ht.2⟩,
        dist_eq_norm]
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γT) (f' := fun u ↦ v (γT u)) (s := Set.Icc 0 T) (C := M)
        (fun u hu ↦ (hγTd u hu).hasDerivWithinAt) (fun u _ ↦ hM (γT u)) (convex_Icc 0 T)
        ⟨ht.1, (le_max_right s t).trans hmax_lt_T.le⟩
        ⟨hs.1, (le_max_left s t).trans hmax_lt_T.le⟩
    obtain ⟨y, hdist_y, hy_tendsto⟩ := exists_left_limit_of_lipschitz hTstar_pos hM0 hγstar_lip
    obtain ⟨ε, hε_pos, η, hη_zero, hη_deriv⟩ := exists_local_solution hv_lip hM0 hM y
    have heq_overlap := eqOn_overlap_of_left_limit hv_lip hM0 hM hTstar_pos hε_pos
      hγstar_deriv hdist_y hy_tendsto hη_zero hη_deriv
    let δ : ℝ := min (Tstar / 2) ε
    have hδ_pos : 0 < δ := lt_min (half_pos hTstar_pos) hε_pos
    let ηshift : ℝ → E := fun t ↦ η (t - Tstar)
    have hηshift_deriv : ∀ t ∈ Set.Icc (Tstar - δ) (Tstar + ε),
        HasDerivAt ηshift (v (ηshift t)) t := by
      intro t ht
      have hmem : t - Tstar ∈ Set.Icc (-ε) ε :=
        ⟨by linarith [ht.1, min_le_right (Tstar / 2) ε], by linarith [ht.2]⟩
      simpa only [ηshift, Function.comp_def, one_smul] using
        (hη_deriv (t - Tstar) hmem).scomp t ((hasDerivAt_id' t).sub_const Tstar)
    let γnew : ℝ → E := fun t ↦ if t < Tstar then γstar t else ηshift t
    have hγnew_deriv : ∀ t ∈ Set.Icc 0 (Tstar + ε), HasDerivAt γnew (v (γnew t)) t := by
      intro t ht
      by_cases ht_lt : t < Tstar
      · have hev : γnew =ᶠ[𝓝 t] γstar := by
          filter_upwards [Iio_mem_nhds ht_lt] with s hs
          simp [γnew, Set.mem_Iio.1 hs]
        simp only [γnew, ht_lt, ↓reduceIte]
        exact (hγstar_deriv t ⟨ht.1, ht_lt⟩).congr_of_eventuallyEq hev
      · have ht_gt : Tstar - δ < t := by linarith [not_lt.1 ht_lt]
        have hev : γnew =ᶠ[𝓝 t] ηshift := by
          filter_upwards [Ioi_mem_nhds ht_gt] with s hs
          by_cases hs_lt : s < Tstar
          · simp [γnew, hs_lt, ηshift, heq_overlap s ⟨(Set.mem_Ioi.1 hs).le, hs_lt⟩]
          · simp [γnew, hs_lt]
        simp only [γnew, ht_lt, ↓reduceIte]
        exact (hηshift_deriv t ⟨ht_gt.le, ht.2⟩).congr_of_eventuallyEq hev
    have hTstar_ext : Tstar + ε ∈ S :=
      ⟨by linarith, γnew, by simp [γnew, hTstar_pos, hγstar_zero], hγnew_deriv⟩
    linarith [le_csSup hbdd hTstar_ext]
  have hex_large : ∀ t : ℝ, ∃ T ∈ S, t < T := fun t ↦ by
    by_contra h
    push Not at h
    exact hS_unbdd ⟨t, h⟩
  let γfwd : ℝ → E := fun t ↦
    if 0 ≤ t then (hex_large t).choose_spec.1.2.choose t else η₀ t
  have hγfwd_eq : ∀ {T : ℝ} {γ : ℝ → E},
      γ 0 = x → (∀ t ∈ Set.Icc 0 T, HasDerivAt γ (v (γ t)) t) →
      ∀ t ∈ Set.Ico 0 T, γfwd t = γ t := by
    intro T γ hγ0 hγd t ht
    simp only [γfwd, ht.1, ↓reduceIte]
    set hT := hex_large t
    exact huniq_S hT.choose_spec.1.2.choose_spec.1 hT.choose_spec.1.2.choose_spec.2 hγ0 hγd t
      ⟨ht.1, le_min hT.choose_spec.2.le ht.2.le⟩
  refine ⟨γfwd, ?_, ?_⟩
  · rw [hγfwd_eq hη₀_zero (fun t ht ↦ hη₀_deriv t ⟨by linarith [ht.1], ht.2⟩) 0
      ⟨le_rfl, hε₀_pos⟩, hη₀_zero]
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hev : γfwd =ᶠ[𝓝 (0 : ℝ)] η₀ := by
        filter_upwards [Iio_mem_nhds hε₀_pos] with s hs
        by_cases hs0 : 0 ≤ s
        · exact hγfwd_eq hη₀_zero (fun u hu ↦ hη₀_deriv u ⟨by linarith [hu.1], hu.2⟩) s ⟨hs0, hs⟩
        · simp [γfwd, hs0]
      rw [hγfwd_eq hη₀_zero (fun u hu ↦ hη₀_deriv u ⟨by linarith [hu.1], hu.2⟩) 0
        ⟨le_rfl, hε₀_pos⟩]
      exact (hη₀_deriv 0 ⟨by linarith, hε₀_pos.le⟩).congr_of_eventuallyEq hev
    · obtain ⟨T, hT_mem, ht_lt_T⟩ := hex_large t
      obtain ⟨γT, hγT0, hγTd⟩ := hT_mem.2
      have hev : γfwd =ᶠ[𝓝 t] γT := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt_T] with s hs
        exact hγfwd_eq hγT0 hγTd s ⟨hs.1.le, hs.2⟩
      rw [hγfwd_eq hγT0 hγTd t ⟨ht, ht_lt_T⟩]
      exact (hγTd t ⟨ht, ht_lt_T.le⟩).congr_of_eventuallyEq hev

end Complete

end NormedSpaceHelpers

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Global existence and uniqueness** for a locally Lipschitz, uniformly bounded autonomous
vector field `v : E → E` on a real Banach space: through every initial point `x ∈ E`, there exists
a unique curve `γ : ℝ → E` with `γ 0 = x` and `HasDerivAt γ (v (γ t)) t` for all `t ∈ ℝ`. -/
theorem existsUnique_globalSolution_of_locallyLipschitz_bounded {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (x : E) :
    ∃! γ : ℝ → E, γ 0 = x ∧ ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := by
  obtain ⟨M, hM0, hM⟩ := hv_bdd
  obtain ⟨γfwd, hfwd0, hfwdd⟩ := exists_forward_solution hv_lip hM0 hM x
  obtain ⟨γbwd, hbwd0, hbwdd⟩ := exists_forward_solution
    (forall_ball_lipschitz_neg hv_lip) hM0 (fun y ↦ by simpa only [norm_neg] using hM y) x
  let γ : ℝ → E := fun t ↦ if 0 ≤ t then γfwd t else γbwd (-t)
  have hγ0 : γ 0 = x := by simp [γ, hfwd0]
  have hγd : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hev : γ =ᶠ[𝓝 t] (fun s ↦ γbwd (-s)) := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        simp [γ, not_le.2 (Set.mem_Iio.1 hs)]
      have hcomp : HasDerivAt (fun s ↦ γbwd (-s)) (v (γbwd (-t))) t := by
        simpa only [Function.comp_def, neg_one_smul, neg_neg] using
          (hbwdd (-t) (neg_nonneg.2 ht_neg.le)).scomp t (hasDerivAt_neg t)
      simp only [γ, not_le.2 ht_neg, ↓reduceIte]
      exact hcomp.congr_of_eventuallyEq hev
    · have hright : HasDerivWithinAt γ (v x) (Set.Ici 0) 0 := by
        have heq : Set.EqOn γ γfwd (Set.Ici 0) := fun s hs ↦ by simp [γ, Set.mem_Ici.1 hs]
        exact ((hfwdd 0 le_rfl).hasDerivWithinAt.congr heq (by simp [γ, hfwd0])).congr_deriv
          (by rw [hfwd0])
      have hleft : HasDerivWithinAt γ (v x) (Set.Iic 0) 0 := by
        have heq : Set.EqOn γ (fun s ↦ γbwd (-s)) (Set.Iic 0) := by
          intro s hs
          rcases eq_or_lt_of_le (Set.mem_Iic.1 hs) with rfl | hs_lt
          · simp [γ, hfwd0, hbwd0]
          · simp [γ, not_le.2 hs_lt]
        have hcomp0 : HasDerivAt (fun s ↦ γbwd (-s)) (v x) 0 := by
          have hb0 : HasDerivAt γbwd (-v (γbwd (-0))) (-0) := by
            simpa only [neg_zero] using hbwdd 0 le_rfl
          simpa only [Function.comp_def, neg_zero, hbwd0, neg_one_smul, neg_neg] using
            hb0.scomp 0 (hasDerivAt_neg (0 : ℝ))
        exact hcomp0.hasDerivWithinAt.congr heq (by simp [γ, hfwd0, hbwd0])
      have hunion : HasDerivWithinAt γ (v x) (Set.Iic 0 ∪ Set.Ici 0) 0 := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa only [hγ0] using hunion
    · have hev : γ =ᶠ[𝓝 t] γfwd := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [γ, (Set.mem_Ioi.1 hs).le]
      simp only [γ, ht_pos.le, ↓reduceIte]
      exact (hfwdd t ht_pos.le).congr_of_eventuallyEq hev
  refine ⟨γ, ⟨hγ0, hγd⟩, ?_⟩
  rintro γ' ⟨hγ'0, hγ'd⟩
  exact eq_of_hasDerivAt_global hv_lip hM0 hM hγ'd hγd (hγ'0.trans hγ0.symm)

/-- The canonical global flow `Φ : E → ℝ → E` generated by a locally Lipschitz, uniformly bounded
autonomous vector field `v : E → E` on a real Banach space. -/
noncomputable def boundedLipschitzFlow (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (x : E) (t : ℝ) : E :=
  (existsUnique_globalSolution_of_locallyLipschitz_bounded hv_lip hv_bdd x).choose t

/-- Defining equality for `ODE.boundedLipschitzFlow`. -/
theorem boundedLipschitzFlow_def (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (x : E) (t : ℝ) :
    boundedLipschitzFlow v hv_lip hv_bdd x t =
      (existsUnique_globalSolution_of_locallyLipschitz_bounded hv_lip hv_bdd x).choose t :=
  rfl

/-- At time `0`, `ODE.boundedLipschitzFlow` evaluates to the initial state. -/
@[simp, grind =]
theorem boundedLipschitzFlow_zero (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (x : E) :
    boundedLipschitzFlow v hv_lip hv_bdd x 0 = x :=
  (existsUnique_globalSolution_of_locallyLipschitz_bounded hv_lip hv_bdd x).choose_spec.1.1

/-- For every initial state `x` and time `t`, `ODE.boundedLipschitzFlow` solves `γ' t = v (γ t)`. -/
theorem hasDerivAt_boundedLipschitzFlow (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (x : E) (t : ℝ) :
    HasDerivAt (boundedLipschitzFlow v hv_lip hv_bdd x)
      (v (boundedLipschitzFlow v hv_lip hv_bdd x t)) t :=
  (existsUnique_globalSolution_of_locallyLipschitz_bounded hv_lip hv_bdd x).choose_spec.1.2 t

/-- **Global uniqueness**: any curve `γ : ℝ → E` solving `γ' = v ∘ γ` everywhere on `ℝ` coincides
with `ODE.boundedLipschitzFlow` starting from `γ 0`. -/
theorem eq_boundedLipschitzFlow (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) {γ : ℝ → E}
    (hγ : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t) :
    γ = boundedLipschitzFlow v hv_lip hv_bdd (γ 0) :=
  (existsUnique_globalSolution_of_locallyLipschitz_bounded hv_lip hv_bdd (γ 0)).choose_spec.2
    γ ⟨rfl, hγ⟩

/-- **Additive flow law**: evolving from `x` for time `s + t` equals evolving from `x` for time `s`
and then from `Φ x s` for time `t`. -/
theorem boundedLipschitzFlow_add (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (x : E) (s t : ℝ) :
    boundedLipschitzFlow v hv_lip hv_bdd x (s + t) =
      boundedLipschitzFlow v hv_lip hv_bdd (boundedLipschitzFlow v hv_lip hv_bdd x s) t := by
  have hγ : ∀ r : ℝ, HasDerivAt (fun u ↦ boundedLipschitzFlow v hv_lip hv_bdd x (s + u))
      (v (boundedLipschitzFlow v hv_lip hv_bdd x (s + r))) r := fun r ↦ by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x (s + r)).scomp r
        ((hasDerivAt_id r).const_add s)
  simpa only [add_zero] using congrFun (eq_boundedLipschitzFlow v hv_lip hv_bdd hγ) t

/-- **Time reversal**: reversing time in `ODE.boundedLipschitzFlow v` yields the global flow of
`-v`. -/
theorem boundedLipschitzFlow_neg (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M)
    (hv_neg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (fun y ↦ -v y) (Metric.ball x r))
    (hv_neg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖-v x‖ ≤ M) (x : E) (t : ℝ) :
    boundedLipschitzFlow v hv_lip hv_bdd x (-t) =
      boundedLipschitzFlow (fun y ↦ -v y) hv_neg_lip hv_neg_bdd x t := by
  have hγ : ∀ r : ℝ, HasDerivAt (fun u ↦ boundedLipschitzFlow v hv_lip hv_bdd x (-u))
      (-v (boundedLipschitzFlow v hv_lip hv_bdd x (-r))) r := fun r ↦ by
    simpa only [Function.comp_def, neg_one_smul] using
      (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x (-r)).scomp r (hasDerivAt_neg r)
  have heq := eq_boundedLipschitzFlow (fun y ↦ -v y) hv_neg_lip hv_neg_bdd hγ
  simpa only [neg_zero, boundedLipschitzFlow_zero] using congrFun heq t

/-- **Uniform time-Lipschitz bound**: every trajectory of `ODE.boundedLipschitzFlow` moves at speed
at most `M`, where `M` is any uniform norm bound on `v`. -/
theorem norm_boundedLipschitzFlow_sub_le (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M)
    {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M) (x : E) (s t : ℝ) :
    ‖boundedLipschitzFlow v hv_lip hv_bdd x t - boundedLipschitzFlow v hv_lip hv_bdd x s‖ ≤
      M * |t - s| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := boundedLipschitzFlow v hv_lip hv_bdd x)
    (f' := fun u ↦ v (boundedLipschitzFlow v hv_lip hv_bdd x u))
    (s := Set.univ) (C := M)
    (fun u _ ↦ (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x u).hasDerivWithinAt)
    (fun u _ ↦ hM (boundedLipschitzFlow v hv_lip hv_bdd x u))
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using hmv

/-- Forward Grönwall separation bound near a reference trajectory on `[0, T]`. -/
private lemma dist_boundedLipschitzFlow_le_of_nonneg {v : E → E}
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M)
    {x₀ : E} {T δ : ℝ} {L : ℝ≥0} (hδ : 0 < δ)
    (hL : LipschitzOnWith L v
      (⋃ z ∈ boundedLipschitzFlow v hv_lip hv_bdd x₀ '' Set.Icc 0 T, Metric.ball z δ))
    {x : E} (hx : dist x x₀ < δ / (2 * Real.exp ((L : ℝ) * T))) :
    ∀ t ∈ Set.Icc 0 T,
      dist (boundedLipschitzFlow v hv_lip hv_bdd x t)
        (boundedLipschitzFlow v hv_lip hv_bdd x₀ t) ≤
        dist x x₀ * Real.exp ((L : ℝ) * t) := by
  let Φ := boundedLipschitzFlow v hv_lip hv_bdd
  let K : Set E := Φ x₀ '' Set.Icc 0 T
  let U : Set E := ⋃ z ∈ K, Metric.ball z δ
  have hcont_x : Continuous (Φ x) := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x s).continuousAt
  have hcont_x₀ : Continuous (Φ x₀) := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x₀ s).continuousAt
  have hstay : ∀ t ∈ Set.Icc 0 T, dist (Φ x t) (Φ x₀ t) < δ / 2 := by
    let B : Set ℝ := {t ∈ Set.Icc 0 T | δ / 2 ≤ dist (Φ x t) (Φ x₀ t)}
    have hB_closed : IsClosed B :=
      isClosed_Icc.inter (isClosed_le continuous_const (hcont_x.dist hcont_x₀))
    by_contra hnot
    push Not at hnot
    obtain ⟨tbad, htbad_mem, htbad_ge⟩ := hnot
    have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨tbad, htbad_mem, htbad_ge⟩ hB_bdd
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ y ↦ v y) (s := fun _ ↦ U) (K := L) (a := 0) (b := t₁)
      (f := Φ x) (g := Φ x₀) (δ := dist x x₀)
      (fun _ _ ↦ hL) hcont_x.continuousOn
      (fun s _ ↦ (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs_not : s ∉ B := fun hmem ↦ hs.2.not_ge (csInf_le hB_bdd hmem)
        have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩
        have hs_lt : dist (Φ x s) (Φ x₀ s) < δ / 2 := by
          by_contra hge
          exact hs_not ⟨hs_Icc, not_lt.1 hge⟩
        exact Set.mem_biUnion ⟨s, hs_Icc, rfl⟩ (by rw [Metric.mem_ball]; linarith))
      hcont_x₀.continuousOn
      (fun s _ ↦ (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x₀ s).hasDerivWithinAt)
      (fun s hs ↦ Set.mem_biUnion ⟨s, ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, rfl⟩
        (Metric.mem_ball_self hδ))
      (by simp [Φ]) t₁ ⟨ht₁_mem.1.1, le_rfl⟩
    simp only [sub_zero] at hgron
    have hexp_le : Real.exp ((L : ℝ) * t₁) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht₁_mem.1.2 L.coe_nonneg)
    have hlt_final : dist (Φ x t₁) (Φ x₀ t₁) < δ / 2 := by
      calc
        dist (Φ x t₁) (Φ x₀ t₁) ≤ dist x x₀ * Real.exp ((L : ℝ) * t₁) := hgron
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hexp_le dist_nonneg
        _ < (δ / (2 * Real.exp ((L : ℝ) * T))) * Real.exp ((L : ℝ) * T) :=
          mul_lt_mul_of_pos_right hx (Real.exp_pos _)
        _ = δ / 2 := by field_simp
    exact hlt_final.not_ge ht₁_mem.2
  intro t ht
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ y ↦ v y) (s := fun _ ↦ U) (K := L) (a := 0) (b := T)
    (f := Φ x) (g := Φ x₀) (δ := dist x x₀)
    (fun _ _ ↦ hL) hcont_x.continuousOn
    (fun s _ ↦ (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x s).hasDerivWithinAt)
    (fun s hs ↦ Set.mem_biUnion ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩
      (by rw [Metric.mem_ball]; linarith [hstay s (Set.Ico_subset_Icc_self hs)]))
    hcont_x₀.continuousOn
    (fun s _ ↦ (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x₀ s).hasDerivWithinAt)
    (fun s hs ↦ Set.mem_biUnion ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩
      (Metric.mem_ball_self hδ))
    (by simp [Φ]) t ht
  simpa only [sub_zero] using hgron

/-- **Joint continuity** of `ODE.boundedLipschitzFlow` in initial condition and time on `E × ℝ`. -/
theorem continuous_boundedLipschitzFlow (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) :
    Continuous (fun p : E × ℝ ↦ boundedLipschitzFlow v hv_lip hv_bdd p.1 p.2) := by
  have ⟨M, hM0, hM⟩ := hv_bdd
  let Φ := boundedLipschitzFlow v hv_lip hv_bdd
  have hv_neg_lip := forall_ball_lipschitz_neg hv_lip
  have hv_neg_bdd := bounded_neg hv_bdd
  refine continuous_iff_continuousAt.2 fun ⟨x₀, t₀⟩ ↦ ?_
  let T : ℝ := |t₀| + 1
  have hT_pos : 0 < T := by positivity
  have hcont_x₀ : Continuous (Φ x₀) := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x₀ s).continuousAt
  let K : Set E := Φ x₀ '' Set.Icc (-T) T
  have hK : IsCompact K := isCompact_Icc.image hcont_x₀
  obtain ⟨δ, hδ_pos, L, hL⟩ := exists_thickening_lipschitzOnWith hv_lip hM0 hM hK
  have hL_fwd : LipschitzOnWith L v (⋃ z ∈ Φ x₀ '' Set.Icc 0 T, Metric.ball z δ) := by
    refine hL.mono (Set.biUnion_subset_biUnion_left fun z hz ↦ ?_)
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
  have hL_bwd : LipschitzOnWith L (fun y ↦ -v y)
      (⋃ z ∈ boundedLipschitzFlow (fun y ↦ -v y) hv_neg_lip hv_neg_bdd x₀ '' Set.Icc 0 T,
        Metric.ball z δ) := by
    have hL_neg : LipschitzOnWith L (fun y ↦ -v y) (⋃ z ∈ K, Metric.ball z δ) :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        simpa only [dist_neg_neg] using hL.dist_le_mul a ha b hb
    refine hL_neg.mono (Set.biUnion_subset_biUnion_left fun z hz ↦ ?_)
    obtain ⟨s, hs, rfl⟩ := hz
    refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    exact boundedLipschitzFlow_neg v hv_lip hv_bdd hv_neg_lip hv_neg_bdd x₀ s
  let r₀ : ℝ := δ / (2 * Real.exp ((L : ℝ) * T))
  have hr₀_pos : 0 < r₀ := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η : ℝ := min r₀ (min 1 (min (ε / (2 * Real.exp ((L : ℝ) * T))) (ε / (2 * (M + 1)))))
  have hη_pos : 0 < η :=
    lt_min hr₀_pos (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  refine ⟨η, hη_pos, fun ⟨x, t⟩ hp ↦ ?_⟩
  have hdx : dist x x₀ < η := (le_max_left _ _).trans_lt hp
  have hdt : |t - t₀| < η := by
    simpa only [Real.dist_eq] using (le_max_right (dist x x₀) (dist t t₀)).trans_lt hp
  have hdx_r₀ : dist x x₀ < r₀ := hdx.trans_le (min_le_left _ _)
  have hdt_one : |t - t₀| < 1 := hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_abs : |t| ≤ T := by
    have htri : |t| ≤ |t - t₀| + |t₀| := by
      simpa only [sub_add_cancel] using abs_add_le (t - t₀) t₀
    dsimp [T]; linarith
  have hspatial : dist (Φ x t) (Φ x₀ t) ≤ dist x x₀ * Real.exp ((L : ℝ) * T) := by
    rcases le_total 0 t with ht0 | ht0
    · have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht0, (le_abs_self t).trans ht_abs⟩
      have h1 := dist_boundedLipschitzFlow_le_of_nonneg hv_lip hv_bdd hδ_pos
        hL_fwd hdx_r₀ t ht_Icc
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht_Icc.2 L.coe_nonneg)) dist_nonneg)
    · have hnt_Icc : -t ∈ Set.Icc 0 T := ⟨neg_nonneg.2 ht0, (neg_le_abs t).trans ht_abs⟩
      have h1 := dist_boundedLipschitzFlow_le_of_nonneg hv_neg_lip hv_neg_bdd hδ_pos
        hL_bwd hdx_r₀ (-t) hnt_Icc
      have heq_x : boundedLipschitzFlow (fun y ↦ -v y) hv_neg_lip hv_neg_bdd x (-t) = Φ x t := by
        simpa only [neg_neg] using
          (boundedLipschitzFlow_neg v hv_lip hv_bdd hv_neg_lip hv_neg_bdd x (-t)).symm
      have heq_x₀ : boundedLipschitzFlow (fun y ↦ -v y) hv_neg_lip hv_neg_bdd x₀ (-t) = Φ x₀ t := by
        simpa only [neg_neg] using
          (boundedLipschitzFlow_neg v hv_lip hv_bdd hv_neg_lip hv_neg_bdd x₀ (-t)).symm
      rw [heq_x, heq_x₀] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnt_Icc.2 L.coe_nonneg)) dist_nonneg)
  have hdx_eps : dist x x₀ < ε / (2 * Real.exp ((L : ℝ) * T)) :=
    hdx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdt_eps : |t - t₀| < ε / (2 * (M + 1)) :=
    hdt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpart1 : dist (Φ x t) (Φ x₀ t) < ε / 2 := by
    calc
      dist (Φ x t) (Φ x₀ t) ≤ dist x x₀ * Real.exp ((L : ℝ) * T) := hspatial
      _ < (ε / (2 * Real.exp ((L : ℝ) * T))) * Real.exp ((L : ℝ) * T) :=
        mul_lt_mul_of_pos_right hdx_eps (Real.exp_pos _)
      _ = ε / 2 := by field_simp
  have hpart2 : dist (Φ x₀ t) (Φ x₀ t₀) < ε / 2 := by
    calc
      dist (Φ x₀ t) (Φ x₀ t₀) = ‖Φ x₀ t - Φ x₀ t₀‖ := dist_eq_norm _ _
      _ ≤ M * |t - t₀| := norm_boundedLipschitzFlow_sub_le v hv_lip hv_bdd hM x₀ t₀ t
      _ ≤ (M + 1) * |t - t₀| := by gcongr; linarith
      _ < (M + 1) * (ε / (2 * (M + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc
    dist (Φ x t) (Φ x₀ t₀) ≤ dist (Φ x t) (Φ x₀ t) + dist (Φ x₀ t) (Φ x₀ t₀) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

/-- **Equilibrium invariance**: if `v x = 0`, then `x` is a fixed point of
`ODE.boundedLipschitzFlow` for all `t ∈ ℝ`. -/
theorem boundedLipschitzFlow_eq_self_of_zero (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) {x : E} (hx : v x = 0) (t : ℝ) :
    boundedLipschitzFlow v hv_lip hv_bdd x t = x := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (v x) s := fun s ↦ by
    simpa only [hx] using hasDerivAt_const s x
  exact (congrFun (eq_boundedLipschitzFlow v hv_lip hv_bdd hconst) t).symm

/-- **First-integral conservation**: if `F : E → ℝ` is Fréchet differentiable everywhere and its
directional derivative along `v` vanishes identically (`fderiv ℝ F y (v y) = 0`), then `F` is
constant along every trajectory of `ODE.boundedLipschitzFlow`. -/
theorem boundedLipschitzFlow_invariant_of_deriv_zero (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M)
    {F : E → ℝ} (hF : Differentiable ℝ F) (hFv : ∀ y, fderiv ℝ F y (v y) = 0)
    (x : E) (t : ℝ) :
    F (boundedLipschitzFlow v hv_lip hv_bdd x t) = F x := by
  let g : ℝ → ℝ := fun r ↦ F (boundedLipschitzFlow v hv_lip hv_bdd x r)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hcomp := (hF (boundedLipschitzFlow v hv_lip hv_bdd x r)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x r)
    simpa only [g, Function.comp_def, hFv] using hcomp
  have hg_const := is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r ↦ (hg_deriv r).deriv) t 0
  simpa only [g, boundedLipschitzFlow_zero] using hg_const

/-- **Monotone Lyapunov dissipation**: if `F : E → ℝ` is Fréchet differentiable everywhere with
`fderiv ℝ F y (v y) ≤ 0` for all `y ∈ E`, then `t ↦ F (boundedLipschitzFlow v ... x t)` is
antitone on `ℝ`. -/
theorem boundedLipschitzFlow_le_of_deriv_nonpos (v : E → E)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M)
    {F : E → ℝ} (hF : Differentiable ℝ F) (hFv : ∀ y, fderiv ℝ F y (v y) ≤ 0)
    (x : E) {s t : ℝ} (hst : s ≤ t) :
    F (boundedLipschitzFlow v hv_lip hv_bdd x t) ≤
      F (boundedLipschitzFlow v hv_lip hv_bdd x s) := by
  let g : ℝ → ℝ := fun r ↦ F (boundedLipschitzFlow v hv_lip hv_bdd x r)
  have hg_deriv : ∀ r : ℝ,
      HasDerivAt g (fderiv ℝ F (boundedLipschitzFlow v hv_lip hv_bdd x r)
        (v (boundedLipschitzFlow v hv_lip hv_bdd x r))) r := fun r ↦
    (hF (boundedLipschitzFlow v hv_lip hv_bdd x r)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x r)
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r ↦ by rw [(hg_deriv r).deriv]; exact hFv _)
  exact hanti hst

end GlobalFlow

end ODE

/-! ### 3. Nontrivial Active and Sharpness Witnesses -/

namespace Metric

/-- Active witness on `ℝ`: the two-set open cover `(-∞, 1)` and `(-1, ∞)` admits a locally
Lipschitz subordinate partition of unity. -/
theorem exists_locallyLipschitz_partitionOfUnity_real_witness :
    ∃ χ : Bool → ℝ → ℝ,
      (∀ b x, 0 ≤ χ b x) ∧
      LocallyFinite (fun b ↦ Function.support (χ b)) ∧
      Function.support (χ false) ⊆ Set.Iio (1 : ℝ) ∧
      Function.support (χ true) ⊆ Set.Ioi (-1 : ℝ) ∧
      (∀ x, ∑ᶠ b, χ b x = 1) ∧
      (∀ b x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (χ b) (Metric.ball x r)) := by
  let U : Bool → Set ℝ := fun b ↦ Bool.rec (Set.Iio (1 : ℝ)) (Set.Ioi (-1 : ℝ)) b
  have hU_open : ∀ b, IsOpen (U b) := by
    intro b
    cases b <;> simp [U, isOpen_Iio, isOpen_Ioi]
  have hU_cover : ⋃ b, U b = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases lt_or_ge x 1 with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, by change (-1 : ℝ) < x; linarith⟩
  obtain ⟨χ, hnonneg, hlf, hsub, hsum, hlip⟩ :=
    exists_locallyLipschitz_partitionOfUnity hU_open hU_cover
  exact ⟨χ, hnonneg, hlf, hsub false, hsub true, hsum, hlip⟩

end Metric

namespace ODE

/-- Active witness on `ℝ`: `v x = Real.sin x` is locally Lipschitz and uniformly bounded by `1`,
so its global flow exists uniquely, is jointly continuous on `ℝ × ℝ`, fixes `0`, and moves at
speed at most `1`. -/
theorem exists_boundedLipschitzFlow_sin_witness :
    ∃ (hv_lip : ∀ x : ℝ, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L Real.sin (Metric.ball x r))
      (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖Real.sin x‖ ≤ M),
      Continuous (fun p : ℝ × ℝ ↦ boundedLipschitzFlow Real.sin hv_lip hv_bdd p.1 p.2) ∧
      (∀ t : ℝ, boundedLipschitzFlow Real.sin hv_lip hv_bdd 0 t = 0) ∧
      (∀ x s t : ℝ,
        ‖boundedLipschitzFlow Real.sin hv_lip hv_bdd x t -
          boundedLipschitzFlow Real.sin hv_lip hv_bdd x s‖ ≤ |t - s|) := by
  have hv_lip : ∀ x : ℝ, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L Real.sin (Metric.ball x r) := by
    intro x
    refine ⟨1, zero_lt_one, 1, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_⟩
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using Real.abs_sin_sub_sin_le a b
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖Real.sin x‖ ≤ M :=
    ⟨1, zero_le_one, fun x ↦ by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x⟩
  refine ⟨hv_lip, hv_bdd, continuous_boundedLipschitzFlow Real.sin hv_lip hv_bdd,
    boundedLipschitzFlow_eq_self_of_zero Real.sin hv_lip hv_bdd Real.sin_zero,
    fun x s t ↦ ?_⟩
  have h := norm_boundedLipschitzFlow_sub_le Real.sin hv_lip hv_bdd (M := 1)
    (fun y ↦ by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one y) x s t
  linarith

/-- Sharpness witness on `ℝ`: `v x = x ^ 2` is locally Lipschitz on balls, fails uniform
boundedness, and admits no global solution on `ℝ` starting at `x₀ = 1` (since the maximal solution
`1 / (1 - t)` blows up as `t → 1⁻`). -/
theorem not_exists_globalSolution_sq_one_witness :
    (∀ x : ℝ, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (fun y : ℝ ↦ y ^ 2) (Metric.ball x r)) ∧
    (¬ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖x ^ 2‖ ≤ M) ∧
    (¬ ∃ γ : ℝ → ℝ, γ 0 = 1 ∧ ∀ t : ℝ, HasDerivAt γ ((γ t) ^ 2) t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    let L : ℝ≥0 := ⟨2 * |x| + 2, by positivity⟩
    refine ⟨1, zero_lt_one, L, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ha hb
    have hfactor : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
    have ha_abs : |a| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub a x]
    have hb_abs : |b| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub b x]
    rw [Real.dist_eq, Real.dist_eq, hfactor, abs_mul]
    have hsum : |a + b| ≤ (L : ℝ) := by
      calc
        |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ (|x| + 1) + (|x| + 1) := add_le_add ha_abs hb_abs
        _ = (L : ℝ) := by change (|x| + 1) + (|x| + 1) = 2 * |x| + 2; ring
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  · rintro ⟨M, hM0, hM⟩
    have h1 := hM (M + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    nlinarith
  · rintro ⟨γ, hγ0, hγd⟩
    have hmono : Monotone γ := monotone_of_deriv_nonneg
      (fun t ↦ (hγd t).differentiableAt)
      (fun t ↦ by rw [(hγd t).deriv]; exact sq_nonneg _)
    have hpos : ∀ t ≥ 0, 1 ≤ γ t := fun t ht ↦ hγ0 ▸ hmono ht
    let g : ℝ → ℝ := fun t ↦ (γ t)⁻¹ + t
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have hne : γ t ≠ 0 := by linarith [hpos t ht.1]
      have hinv : HasDerivAt (fun s ↦ (γ s)⁻¹) (-((γ t) ^ 2) / (γ t) ^ 2) t :=
        (hγd t).inv hne
      have hdiv : -((γ t) ^ 2) / (γ t) ^ 2 = -1 := by
        rw [neg_div, div_self (pow_ne_zero 2 hne)]
      rw [hdiv] at hinv
      simpa only [g, neg_add_cancel] using hinv.fun_add (hasDerivAt_id' t)
    have hconst : g 1 = g 0 := by
      have hsub : ‖g 1 - g 0‖ ≤ 0 * ‖(1 : ℝ) - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := g) (f' := fun _ ↦ (0 : ℝ)) (s := Set.Icc 0 1) (C := 0)
          (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt)
          (fun _ _ ↦ by simp)
          (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hsub
      exact hsub
    have hinv1 : (γ 1)⁻¹ = 0 := by
      simp only [g, hγ0, inv_one, add_zero] at hconst
      linarith
    have hinv_pos : 0 < (γ 1)⁻¹ := inv_pos.2 (by linarith [hpos 1 zero_le_one])
    linarith

end ODE
