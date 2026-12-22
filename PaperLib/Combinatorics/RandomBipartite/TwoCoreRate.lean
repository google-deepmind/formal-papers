module

public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rate Function and Peeling Analysis for Random Bipartite Graph 2-Cores

Develops the real-analytic engine for the first-moment orientability rate function and subcritical
peeling parameters of random `k`-left-regular bipartite graph 2-cores (`k ≥ 3`), built on
`SimpleGraph.cuckooRoot`, `SimpleGraph.cuckooThreshold`, and Mathlib's `Real.binEntropy`.
All results hold under standard Lean axioms.

## Main declarations

- `SimpleGraph.twoCorePsi`, `SimpleGraph.twoCoreMean`, `SimpleGraph.exp_sub_one_sub_pos`,
  `SimpleGraph.twoCoreMean_eq_add`, `SimpleGraph.two_lt_twoCoreMean`,
  `SimpleGraph.twoCoreMean_cuckooRoot`, `SimpleGraph.hasDerivAt_twoCorePsi`,
  `SimpleGraph.hasDerivAt_twoCoreMean`, `SimpleGraph.continuousOn_twoCoreMean`,
  `SimpleGraph.strictMonoOn_twoCoreMean`, `SimpleGraph.deriv_twoCoreMean_strictMonoOn`,
  `SimpleGraph.strictConvexOn_twoCoreMean`, `SimpleGraph.tendsto_twoCoreMean_zero`,
  `SimpleGraph.tendsto_twoCoreMean_atTop`: truncated-Poisson cumulant, mean degree, and limits.
- `SimpleGraph.twoCoreLambda`, `SimpleGraph.twoCoreLambda_pos`,
  `SimpleGraph.twoCoreMean_twoCoreLambda`, `SimpleGraph.twoCoreLambda_unique`,
  `SimpleGraph.twoCoreLambda_cuckooRoot`, `SimpleGraph.twoCoreLambda_strictMonoOn`,
  `SimpleGraph.twoCoreLambda_lt_cuckooRoot`: inverse truncated-Poisson parameter on `(2, ∞)`.
- `SimpleGraph.twoCoreRate`, `SimpleGraph.twoCoreRate_beta_one_nonpos`,
  `SimpleGraph.exists_z_twoCoreRate_le`: 2-core orientability rate function and bounds.
- `SimpleGraph.cuckooDensityFunc`, `SimpleGraph.cuckooDensityFunc_cuckooRoot`,
  `SimpleGraph.strictMonoOn_cuckooDensityFunc`, `SimpleGraph.exists_subcritical_twoCore_params`:
  density monotonicity on `[k - 1, ∞)` and subcritical peeling constants.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Nat

namespace SimpleGraph

/-! ### 0. Elementary calculus helpers -/

section CalculusHelpers

private lemma strictMonoOn_Ici_of_pos {f f' : ℝ → ℝ} {a : ℝ} (hcont : ContinuousOn f (Ici a))
    (hd : ∀ x > a, HasDerivAt f (f' x) x) (hp : ∀ x > a, 0 < f' x) : StrictMonoOn f (Ici a) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ici a) hcont
    (fun x hx ↦ (hd x (by rwa [interior_Ici] at hx)).hasDerivWithinAt)
    (fun x hx ↦ hp x (by rwa [interior_Ici] at hx))

private lemma strictMonoOn_Ioi_of_pos {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x > a, HasDerivAt f (f' x) x) (hp : ∀ x > a, 0 < f' x) : StrictMonoOn f (Ioi a) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioi a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (by rwa [interior_Ioi] at hx)).hasDerivWithinAt)
    (fun x hx ↦ hp x (by rwa [interior_Ioi] at hx))

private lemma strictAntiOn_Ioi_of_neg {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x > a, HasDerivAt f (f' x) x) (hn : ∀ x > a, f' x < 0) : StrictAntiOn f (Ioi a) :=
  strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioi a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (by rwa [interior_Ioi] at hx)).hasDerivWithinAt)
    (fun x hx ↦ hn x (by rwa [interior_Ioi] at hx))

private lemma pos_of_zero_of_hasDerivAt_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hcont : ContinuousOn f (Ici 0)) (hd : ∀ x > 0, HasDerivAt f (f' x) x)
    (hp : ∀ x > 0, 0 < f' x) {z : ℝ} (hz : 0 < z) : 0 < f z := by
  rw [← h0]; exact strictMonoOn_Ici_of_pos hcont hd hp (le_rfl : (0 : ℝ) ∈ Ici 0) hz.le hz

private lemma exp_neg_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
  simpa using ((hasDerivAt_id t).neg).exp

private lemma three_le_cast {k : ℕ} (hk : 3 ≤ k) : (3 : ℝ) ≤ k := by exact_mod_cast hk

private lemma hasDerivAt_exp_sub_one_sub (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t - 1 - t) (Real.exp z - 1) z :=
  (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).congr_deriv (by ring)

private lemma polyExp_step {a b c d e f g p q r : ℝ} (h0 : c + g + r = 0)
    (hpos : ∀ t > 0,
      0 < (a * t ^ 2 + (2 * a + b) * t + (b + c)) * Real.exp t +
        (3 * d * t ^ 2 + 2 * e * t + f) +
        (-p * t ^ 2 + (2 * p - q) * t + (q - r)) * Real.exp (-t))
    {z : ℝ} (hz : 0 < z) :
    0 < (a * z ^ 2 + b * z + c) * Real.exp z + (d * z ^ 3 + e * z ^ 2 + f * z + g) +
      (p * z ^ 2 + q * z + r) * Real.exp (-z) := by
  refine pos_of_zero_of_hasDerivAt_pos
    (f := fun u ↦ (a * u ^ 2 + b * u + c) * Real.exp u +
      (d * u ^ 3 + e * u ^ 2 + f * u + g) + (p * u ^ 2 + q * u + r) * Real.exp (-u))
    (f' := fun u ↦ (a * u ^ 2 + (2 * a + b) * u + (b + c)) * Real.exp u +
      (3 * d * u ^ 2 + 2 * e * u + f) + (-p * u ^ 2 + (2 * p - q) * u + (q - r)) * Real.exp (-u))
    (by simp [h0]) (by fun_prop) (fun u _ ↦ ?_) hpos hz
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * u + b) u :=
    ((((hasDerivAt_pow 2 u).const_mul a).add ((hasDerivAt_id u).const_mul b)).add_const c
      ).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ d * s ^ 3 + e * s ^ 2 + f * s + g)
      (3 * d * u ^ 2 + 2 * e * u + f) u :=
    (((((hasDerivAt_pow 3 u).const_mul d).add ((hasDerivAt_pow 2 u).const_mul e)).add
      ((hasDerivAt_id u).const_mul f)).add_const g).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ p * s ^ 2 + q * s + r) (2 * p * u + q) u :=
    ((((hasDerivAt_pow 2 u).const_mul p).add ((hasDerivAt_id u).const_mul q)).add_const r
      ).congr_deriv (by ring)
  exact (((h1.mul (Real.hasDerivAt_exp u)).add h2).add (h3.mul (exp_neg_deriv u))).congr_deriv
    (by ring)

private lemma hasDerivAt_of_strictMonoOn_inv {f f' g : ℝ → ℝ} {a b : ℝ}
    (hf_mono : StrictMonoOn f (Ioi 0)) (hf_deriv : ∀ z > 0, HasDerivAt f (f' z) z)
    (hf'_pos : ∀ z > 0, 0 < f' z) (hg_pos : ∀ y ∈ Ioi a, 0 < g y)
    (hfg : ∀ y ∈ Ioi a, f (g y) = y) (hb : a < b) :
    HasDerivAt g (f' (g b))⁻¹ b := by
  have hgb : 0 < g b := hg_pos b hb
  have hfg_b : f (g b) = b := hfg b hb
  have hg_cont : ContinuousAt g b := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set δ := min (ε / 2) (g b / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hgb)
    have hlo : 0 < g b - δ := by linarith [min_le_right (ε / 2) (g b / 2)]
    have hhi : 0 < g b + δ := by linarith
    have hflo : f (g b - δ) < b := (hf_mono hlo hgb (by linarith)).trans_eq hfg_b
    have hfhi : b < f (g b + δ) := hfg_b.symm.trans_lt (hf_mono hgb hhi (by linarith))
    set η := min (min (b - f (g b - δ)) (f (g b + δ) - b)) (b - a)
    refine ⟨η, lt_min (lt_min (sub_pos.mpr hflo) (sub_pos.mpr hfhi)) (sub_pos.mpr hb),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := (abs_lt.mp hy).1
    have h2 := (abs_lt.mp hy).2
    have hη1 : η ≤ b - a := min_le_right _ _
    have hη2 : η ≤ b - f (g b - δ) := (min_le_left _ _).trans (min_le_left _ _)
    have hη3 : η ≤ f (g b + δ) - b := (min_le_left _ _).trans (min_le_right _ _)
    have hya : a < y := by linarith
    have hgy : 0 < g y := hg_pos y hya
    have hflo' : f (g b - δ) < f (g y) := by rw [hfg y hya]; linarith
    have hfhi' : f (g y) < f (g b + δ) := by rw [hfg y hya]; linarith
    have hgy_lo : g b - δ < g y := by
      by_contra h; push Not at h; linarith [hf_mono.monotoneOn hgy hlo h]
    have hgy_hi : g y < g b + δ := by
      by_contra h; push Not at h; linarith [hf_mono.monotoneOn hhi hgy h]
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    rw [abs_lt]; constructor <;> linarith
  exact (hf_deriv (g b) hgb).of_local_left_inverse hg_cont (hf'_pos (g b) hgb).ne'
    (by filter_upwards [Ioi_mem_nhds hb] with y hy; exact hfg y hy)

end CalculusHelpers

/-! ### 1. Truncated-Poisson cumulant, mean degree, and inverse parameter -/

section CumulantAndMean

/-- Log-cumulant `ψ(z) = log (e^z - 1 - z)` of a Poisson random variable conditioned to be `≥ 2`. -/
noncomputable def twoCorePsi (z : ℝ) : ℝ :=
  Real.log (Real.exp z - 1 - z)

/-- Definitional unfolding of `twoCorePsi`. -/
theorem twoCorePsi_def (z : ℝ) : twoCorePsi z = Real.log (Real.exp z - 1 - z) := by rfl

/-- Mean degree `m(z) = z (e^z - 1) / (e^z - 1 - z)` of a Poisson(`z`) variable conditioned to be
at least `2`. -/
noncomputable def twoCoreMean (z : ℝ) : ℝ :=
  z * (Real.exp z - 1) / (Real.exp z - 1 - z)

/-- Definitional unfolding of `twoCoreMean`. -/
theorem twoCoreMean_def (z : ℝ) :
    twoCoreMean z = z * (Real.exp z - 1) / (Real.exp z - 1 - z) := by rfl

private noncomputable def twoCoreMeanDeriv (z : ℝ) : ℝ :=
  ((Real.exp z) ^ 2 - (2 + z ^ 2) * Real.exp z + 1) / (Real.exp z - 1 - z) ^ 2

private lemma half_sq_le_exp_sub_one_sub {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / 2 ≤ Real.exp z - 1 - z := by
  have hsum := Real.sum_le_exp_of_nonneg hz 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum; linarith

/-- Positivity `0 < e^z - 1 - z` for all `z > 0`. -/
theorem exp_sub_one_sub_pos {z : ℝ} (hz : 0 < z) : 0 < Real.exp z - 1 - z := by
  linarith [half_sq_le_exp_sub_one_sub hz.le, show 0 < z ^ 2 / 2 by positivity]

/-- Additive decomposition `m(z) = z + z^2 / (e^z - 1 - z)` for `z > 0`. -/
theorem twoCoreMean_eq_add {z : ℝ} (hz : 0 < z) :
    twoCoreMean z = z + z ^ 2 / (Real.exp z - 1 - z) := by
  rw [twoCoreMean_def]; field_simp [(exp_sub_one_sub_pos hz).ne']; ring

private lemma exp_sub_one_div_eq_twoCoreMean_div {z : ℝ} (hz : 0 < z) :
    (Real.exp z - 1) / (Real.exp z - 1 - z) = twoCoreMean z / z := by
  rw [twoCoreMean_def]; field_simp [hz.ne', (exp_sub_one_sub_pos hz).ne']

private lemma two_lt_twoCoreMean_aux {z : ℝ} (hz : 0 < z) :
    0 < (z - 2) * Real.exp z + z + 2 := by
  have hd1 : ∀ x > 0, 0 < (x - 1) * Real.exp x + 1 := fun x hx ↦
    pos_of_zero_of_hasDerivAt_pos (f := fun t ↦ (t - 1) * Real.exp t + 1)
      (f' := fun t ↦ t * Real.exp t) (by norm_num) (by fun_prop)
      (fun t _ ↦ ((((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1
        ).congr_deriv (by dsimp only [id_eq]; ring))
      (fun t ht ↦ by positivity) hx
  exact pos_of_zero_of_hasDerivAt_pos (f := fun t ↦ (t - 2) * Real.exp t + t + 2)
    (f' := fun t ↦ (t - 1) * Real.exp t + 1) (by norm_num) (by fun_prop)
    (fun t _ ↦ (((((hasDerivAt_id t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id t)).add_const 2).congr_deriv (by dsimp only [id_eq]; ring)) hd1 hz

/-- Strict lower bound `2 < twoCoreMean z` for every `z > 0`. -/
theorem two_lt_twoCoreMean {z : ℝ} (hz : 0 < z) : 2 < twoCoreMean z := by
  rw [twoCoreMean_def, lt_div_iff₀ (exp_sub_one_sub_pos hz)]
  linarith [two_lt_twoCoreMean_aux hz]

/-- At the critical cuckoo root `ξ*_k` (`k ≥ 3`), the truncated-Poisson mean equals `k`. -/
theorem twoCoreMean_cuckooRoot {k : ℕ} (hk : 3 ≤ k) : twoCoreMean (cuckooRoot k) = k := by
  set ξ := cuckooRoot k
  have h0 := cuckooThresholdAux_cuckooRoot hk
  rw [cuckooThresholdAux_eq_exp_mul] at h0
  have hfac : ((k : ℝ) - ξ) * Real.exp ξ - ((k : ℝ) + ((k : ℝ) - 1) * ξ) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (Real.exp_pos (-ξ)).ne'
  rw [twoCoreMean_def, div_eq_iff (exp_sub_one_sub_pos (cuckooRoot_pos hk)).ne']
  linarith

/-- Derivative of `twoCorePsi` on `(0, ∞)`. -/
theorem hasDerivAt_twoCorePsi {z : ℝ} (hz : 0 < z) :
    HasDerivAt twoCorePsi ((Real.exp z - 1) / (Real.exp z - 1 - z)) z :=
  ((((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).congr_deriv (by ring)).log
    (exp_sub_one_sub_pos hz).ne'

/-- Derivative of `twoCoreMean` on `(0, ∞)`. -/
theorem hasDerivAt_twoCoreMean {z : ℝ} (hz : 0 < z) :
    HasDerivAt twoCoreMean
      (((Real.exp z) ^ 2 - (2 + z ^ 2) * Real.exp z + 1) / (Real.exp z - 1 - z) ^ 2) z := by
  have hu := (hasDerivAt_id z).mul ((Real.hasDerivAt_exp z).sub_const 1)
  refine (hu.fun_div (hasDerivAt_exp_sub_one_sub z) (exp_sub_one_sub_pos hz).ne').congr_deriv ?_
  dsimp only [Pi.mul_apply, id_eq]; congr 1; ring

private lemma hasDerivAt_twoCoreMean_num (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Real.exp u) ^ 2 - (2 + u ^ 2) * Real.exp u + 1)
      (Real.exp t * (2 * Real.exp t - 2 - 2 * t - t ^ 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (Real.exp u) ^ 2) (2 * Real.exp t * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).fun_pow' 2).congr_deriv (by simp [Finset.sum_range_succ]; ring)
  have h2 := ((hasDerivAt_pow 2 t).const_add (2 : ℝ)).mul (Real.hasDerivAt_exp t)
  exact ((h1.sub h2).add_const 1).congr_deriv (by ring)

private lemma twoCoreMean_deriv_pos {z : ℝ} (hz : 0 < z) : 0 < twoCoreMeanDeriv z := by
  refine div_pos ?_ (pow_pos (exp_sub_one_sub_pos hz) 2)
  refine pos_of_zero_of_hasDerivAt_pos
    (f := fun t ↦ (Real.exp t) ^ 2 - (2 + t ^ 2) * Real.exp t + 1)
    (f' := fun t ↦ Real.exp t * (2 * Real.exp t - 2 - 2 * t - t ^ 2))
    (by norm_num) (by fun_prop) (fun t _ ↦ hasDerivAt_twoCoreMean_num t) (fun t ht ↦ ?_) hz
  refine mul_pos (Real.exp_pos t) ?_
  have hsum := Real.sum_le_exp_of_nonneg ht.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum; linarith [show 0 < t ^ 3 / 6 by positivity]

/-- Continuity of `twoCoreMean` on `(0, ∞)`. -/
theorem continuousOn_twoCoreMean : ContinuousOn twoCoreMean (Ioi 0) := fun _ hz ↦
  (hasDerivAt_twoCoreMean hz).continuousAt.continuousWithinAt

/-- Strict monotonicity of `twoCoreMean` on `(0, ∞)`. -/
theorem strictMonoOn_twoCoreMean : StrictMonoOn twoCoreMean (Ioi 0) :=
  strictMonoOn_Ioi_of_pos (fun _ hz ↦ hasDerivAt_twoCoreMean hz)
    (fun _ hz ↦ twoCoreMean_deriv_pos hz)

private lemma twoCoreMean_deriv2_num_pos {z : ℝ} (hz : 0 < z) :
    0 < (2 - 4 * z + z ^ 2) * (Real.exp z) ^ 2 +
      (-4 + 4 * z + z ^ 2 + z ^ 3) * Real.exp z + 2 := by
  have hf0 : 0 < (1 * z ^ 2 + (-4) * z + 2) * Real.exp z +
      (1 * z ^ 3 + 1 * z ^ 2 + 4 * z + (-4)) + (0 * z ^ 2 + 0 * z + 2) * Real.exp (-z) := by
    refine polyExp_step (by norm_num) (fun t₁ ht₁ ↦ ?_) hz
    refine polyExp_step (a := 1) (b := -2) (c := -2) (d := 0) (e := 3) (f := 2) (g := 4)
      (p := 0) (q := 0) (r :=
        -2) (by norm_num) (fun t₂ ht₂ ↦ ?_) ht₁ |> fun h ↦ by convert h using 1; ring
    refine polyExp_step (a := 1) (b := 0) (c := -4) (d := 0) (e := 0) (f := 6) (g := 2)
      (p := 0) (q := 0) (r :=
        2) (by norm_num) (fun t₃ ht₃ ↦ ?_) ht₂ |> fun h ↦ by convert h using 1; ring
    refine polyExp_step (a := 1) (b := 2) (c := -4) (d := 0) (e := 0) (f := 0) (g := 6)
      (p := 0) (q := 0) (r :=
        -2) (by norm_num) (fun t₄ ht₄ ↦ ?_) ht₃ |> fun h ↦ by convert h using 1; ring
    refine polyExp_step (a := 1) (b := 4) (c := -2) (d := 0) (e := 0) (f := 0) (g := 0)
      (p := 0) (q := 0) (r :=
        2) (by norm_num) (fun u hu ↦ ?_) ht₄ |> fun h ↦ by convert h using 1; ring
    have he1 := Real.one_lt_exp_iff.mpr hu
    have he2 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have hpoly : (2 : ℝ) < u ^ 2 + 6 * u + 2 := by nlinarith
    rw [show (1 * u ^ 2 + (2 * 1 + 4) * u + (4 + -2)) * Real.exp u +
      (3 * 0 * u ^ 2 + 2 * 0 * u + 0) + (-0 * u ^ 2 + (2 * 0 - 0) * u + (0 - 2)) * Real.exp (-u) =
      (u ^ 2 + 6 * u + 2) * Real.exp u - 2 * Real.exp (-u) by ring]
    nlinarith
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_pos (Real.exp_pos z) hf0
  have heq : Real.exp z * ((1 * z ^ 2 + (-4) * z + 2) * Real.exp z +
      (1 * z ^ 3 + 1 * z ^ 2 + 4 * z + (-4)) + (0 * z ^ 2 + 0 * z + 2) * Real.exp (-z)) =
      (2 - 4 * z + z ^ 2) * (Real.exp z) ^ 2 + (-4 + 4 * z + z ^ 2 + z ^ 3) * Real.exp z + 2 := by
    linear_combination 2 * hexp
  linarith

/-- The derivative of `twoCoreMean` is strictly increasing on `(0, ∞)`. -/
theorem deriv_twoCoreMean_strictMonoOn : StrictMonoOn (deriv twoCoreMean) (Ioi 0) := by
  have h_eq : EqOn (deriv twoCoreMean) twoCoreMeanDeriv (Ioi 0) := fun _ ht ↦
    (hasDerivAt_twoCoreMean ht).deriv
  have hd_mono : StrictMonoOn twoCoreMeanDeriv (Ioi 0) :=
    strictMonoOn_Ioi_of_pos (fun t ht ↦ by
      have hden : Real.exp t - 1 - t ≠ 0 := (exp_sub_one_sub_pos ht).ne'
      have hv : HasDerivAt (fun u : ℝ ↦ (Real.exp u - 1 - u) ^ 2)
          (2 * (Real.exp t - 1 - t) * (Real.exp t - 1)) t :=
        ((hasDerivAt_exp_sub_one_sub t).fun_pow' 2).congr_deriv
          (by simp [Finset.sum_range_succ]; ring)
      refine ((hasDerivAt_twoCoreMean_num t).fun_div hv (pow_ne_zero 2 hden)).congr_deriv ?_
      field_simp [hden]; ring)
      (fun t ht ↦ div_pos (twoCoreMean_deriv2_num_pos ht) (pow_pos (exp_sub_one_sub_pos ht) 3))
  exact hd_mono.congr h_eq.symm

/-- Strict convexity of `twoCoreMean` on `(0, ∞)`. -/
theorem strictConvexOn_twoCoreMean : StrictConvexOn ℝ (Ioi 0) twoCoreMean :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) continuousOn_twoCoreMean
    (by rw [interior_Ioi]; exact deriv_twoCoreMean_strictMonoOn)

/-- Right limit `lim_{z → 0+} twoCoreMean z = 2`. -/
theorem tendsto_twoCoreMean_zero : Tendsto twoCoreMean (𝓝[>] 0) (𝓝 2) := by
  have hlo : ∀ᶠ z in 𝓝[>] (0 : ℝ), (2 : ℝ) ≤ twoCoreMean z := by
    filter_upwards [self_mem_nhdsWithin] with z hz; exact (two_lt_twoCoreMean hz).le
  have hhi : ∀ᶠ z in 𝓝[>] (0 : ℝ), twoCoreMean z ≤ z + 2 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [twoCoreMean_eq_add hz]
    have hdiv : z ^ 2 / (Real.exp z - 1 - z) ≤ 2 :=
      (div_le_iff₀ (exp_sub_one_sub_pos hz)).mpr (by linarith [half_sq_le_exp_sub_one_sub hz.le])
    linarith
  have ht_hi : Tendsto (fun z : ℝ ↦ z + 2) (𝓝[>] 0) (𝓝 2) := by
    have h : ContinuousAt (fun z : ℝ ↦ z + 2) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi hlo hhi

/-- Divergence `twoCoreMean z → ∞` as `z → ∞`. -/
theorem tendsto_twoCoreMean_atTop : Tendsto twoCoreMean atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [twoCoreMean_eq_add hz]; dsimp only [id_eq]
  linarith [div_pos (pow_pos hz 2) (exp_sub_one_sub_pos hz)]

private lemma existsUnique_twoCoreMean_eq {r : ℝ} (hr : 2 < r) :
    ∃! z : ℝ, 0 < z ∧ twoCoreMean z = r := by
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((tendsto_twoCoreMean_zero.eventually (Iio_mem_nhds hr)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hb_gt_a⟩ :=
    ((tendsto_twoCoreMean_atTop.eventually (Ioi_mem_atTop r)).and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn twoCoreMean (Icc a b) :=
    continuousOn_twoCoreMean.mono (fun _ ht ↦ lt_of_lt_of_le ha_pos ht.1)
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Ioo hb_gt_a.le hcont ⟨ha_lt, hb_gt⟩
  exact ⟨z, ⟨ha_pos.trans hz_mem.1, hz_eq⟩, fun _ ⟨hw_pos, hw_eq⟩ ↦
    strictMonoOn_twoCoreMean.injOn hw_pos (ha_pos.trans hz_mem.1) (hw_eq.trans hz_eq.symm)⟩

/-- Inverse truncated-Poisson parameter `λ(r)` on `(2, ∞)`, equal to the unique `z > 0` with
`twoCoreMean z = r` when `2 < r`, and `0` otherwise. -/
noncomputable def twoCoreLambda (r : ℝ) : ℝ :=
  if hr : 2 < r then (existsUnique_twoCoreMean_eq hr).exists.choose else 0

/-- Default value `twoCoreLambda r = 0` for `r ≤ 2`. -/
@[simp]
theorem twoCoreLambda_eq_zero_of_le_two {r : ℝ} (hr : r ≤ 2) : twoCoreLambda r = 0 := by
  rw [twoCoreLambda]; split_ifs with h <;> [linarith; rfl]

/-- Positivity `0 < twoCoreLambda r` for `2 < r`. -/
theorem twoCoreLambda_pos {r : ℝ} (hr : 2 < r) : 0 < twoCoreLambda r := by
  simp only [twoCoreLambda, hr, ↓reduceDIte]
  exact (existsUnique_twoCoreMean_eq hr).exists.choose_spec.1

/-- Inversion identity `twoCoreMean (twoCoreLambda r) = r` for `2 < r`. -/
theorem twoCoreMean_twoCoreLambda {r : ℝ} (hr : 2 < r) : twoCoreMean (twoCoreLambda r) = r := by
  simp only [twoCoreLambda, hr, ↓reduceDIte]
  exact (existsUnique_twoCoreMean_eq hr).exists.choose_spec.2

/-- Uniqueness characterization of `twoCoreLambda`. -/
theorem twoCoreLambda_unique {r z : ℝ} (hz : 0 < z) (h : twoCoreMean z = r) :
    twoCoreLambda r = z := by
  have hr : 2 < r := h ▸ two_lt_twoCoreMean hz
  simp only [twoCoreLambda, hr, ↓reduceDIte]
  exact (existsUnique_twoCoreMean_eq hr).unique
    (existsUnique_twoCoreMean_eq hr).exists.choose_spec ⟨hz, h⟩

/-- Left-inverse identity `twoCoreLambda (twoCoreMean z) = z` for `z > 0`. -/
theorem twoCoreLambda_twoCoreMean {z : ℝ} (hz : 0 < z) : twoCoreLambda (twoCoreMean z) = z :=
  twoCoreLambda_unique hz rfl

/-- At `r = k` (`k ≥ 3`), `twoCoreLambda k = cuckooRoot k`. -/
theorem twoCoreLambda_cuckooRoot {k : ℕ} (hk : 3 ≤ k) : twoCoreLambda k = cuckooRoot k :=
  twoCoreLambda_unique (cuckooRoot_pos hk) (twoCoreMean_cuckooRoot hk)

/-- Strict monotonicity of `twoCoreLambda` on `(2, ∞)`. -/
theorem twoCoreLambda_strictMonoOn : StrictMonoOn twoCoreLambda (Ioi 2) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra hle; push Not at hle
  have h1 := strictMonoOn_twoCoreMean.monotoneOn (twoCoreLambda_pos hr₂) (twoCoreLambda_pos hr₁) hle
  rw [twoCoreMean_twoCoreLambda hr₂, twoCoreMean_twoCoreLambda hr₁] at h1; linarith

/-- Strict upper bound `twoCoreLambda r < cuckooRoot k` for `2 < r < k` (`k ≥ 3`). -/
theorem twoCoreLambda_lt_cuckooRoot {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (h2 : 2 < r) (hr : r < k) :
    twoCoreLambda r < cuckooRoot k := by
  rw [← twoCoreLambda_cuckooRoot hk]
  exact twoCoreLambda_strictMonoOn h2 (show (2 : ℝ) < k by linarith [three_le_cast hk]) hr

end CumulantAndMean

/-! ### 2. Concavity of the auxiliary potential and the 2-core rate function -/

section RateFunction

private noncomputable def twoCoreB (z : ℝ) : ℝ :=
  2 * Real.log z - twoCorePsi z + z

private lemma hasDerivAt_twoCoreB {z : ℝ} (hz : 0 < z) :
    HasDerivAt twoCoreB (2 / z - z / (Real.exp z - 1 - z)) z := by
  have h1 := ((Real.hasDerivAt_log hz.ne').const_mul 2).sub (hasDerivAt_twoCorePsi hz)
  refine (h1.add (hasDerivAt_id z)).congr_deriv ?_
  field_simp [hz.ne', (exp_sub_one_sub_pos hz).ne']; ring

private lemma twoCoreB_deriv2_neg_num_pos {z : ℝ} (hz : 0 < z) :
    0 < 2 * (Real.exp z) ^ 2 - (4 + 4 * z - z ^ 2 + z ^ 3) * Real.exp z +
      (2 + 4 * z + z ^ 2) := by
  have hs0 : 0 < (0 * z ^ 2 + 0 * z + 2) * Real.exp z +
      ((-1) * z ^ 3 + 1 * z ^ 2 + (-4) * z + (-4)) + (1 * z ^ 2 + 4 * z + 2) * Real.exp (-z) := by
    refine polyExp_step (by norm_num) (fun t₁ ht₁ ↦ ?_) hz
    refine polyExp_step (a := 0) (b := 0) (c := 2) (d := 0) (e := -3) (f := 2) (g := -4)
      (p := -1) (q := -2) (r := 2) (by norm_num) (fun t₂ ht₂ ↦ ?_) ht₁ |> fun h ↦ by
        convert h using 1; ring
    refine polyExp_step (a := 0) (b := 0) (c := 2) (d := 0) (e := 0) (f := -6) (g := 2)
      (p := 1) (q := 0) (r := -4) (by norm_num) (fun t₃ ht₃ ↦ ?_) ht₂ |> fun h ↦ by
        convert h using 1; ring
    refine polyExp_step (a := 0) (b := 0) (c := 2) (d := 0) (e := 0) (f := 0) (g := -6)
      (p := -1) (q := 2) (r := 4) (by norm_num) (fun t₄ ht₄ ↦ ?_) ht₃ |> fun h ↦ by
        convert h using 1; ring
    refine polyExp_step (a := 0) (b := 0) (c := 2) (d := 0) (e := 0) (f := 0) (g := 0)
      (p := 1) (q := -4) (r := -2) (by norm_num) (fun u hu ↦ ?_) ht₄ |> fun h ↦ by
        convert h using 1; ring
    have hexp : Real.exp (-u) * Real.exp (2 * u) = Real.exp u := by
      rw [← Real.exp_add]; ring_nf
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have hmul := mul_pos (Real.exp_pos (-u))
      (show 0 < 2 * Real.exp (2 * u) - u ^ 2 + 6 * u - 2 by nlinarith)
    have heq : Real.exp (-u) * (2 * Real.exp (2 * u) - u ^ 2 + 6 * u - 2) =
        (0 * u ^ 2 + (2 * 0 + 0) * u + (0 + 2)) * Real.exp u +
          (3 * 0 * u ^ 2 + 2 * 0 * u + 0) +
          (-1 * u ^ 2 + (2 * 1 - -4) * u + (-4 - -2)) * Real.exp (-u) := by
      linear_combination 2 * hexp
    linarith
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_pos (Real.exp_pos z) hs0
  have heq : Real.exp z * ((0 * z ^ 2 + 0 * z + 2) * Real.exp z +
      ((-1) * z ^ 3 + 1 * z ^ 2 + (-4) * z + (-4)) + (1 * z ^ 2 + 4 * z + 2) * Real.exp (-z)) =
      2 * (Real.exp z) ^ 2 - (4 + 4 * z - z ^ 2 + z ^ 3) * Real.exp z + (2 + 4 * z + z ^ 2) := by
    linear_combination (z ^ 2 + 4 * z + 2) * hexp
  linarith

private lemma strictAntiOn_deriv_twoCoreB :
    StrictAntiOn (fun t : ℝ ↦ 2 / t - t / (Real.exp t - 1 - t)) (Ioi 0) :=
  strictAntiOn_Ioi_of_neg
    (f' := fun t ↦ -(2 * (Real.exp t) ^ 2 - (4 + 4 * t - t ^ 2 + t ^ 3) * Real.exp t +
      (2 + 4 * t + t ^ 2)) / (t ^ 2 * (Real.exp t - 1 - t) ^ 2))
    (fun t ht ↦ by
      have hden := (exp_sub_one_sub_pos ht).ne'
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 / u) (-2 / t ^ 2) t :=
        ((hasDerivAt_const t (2 : ℝ)).fun_div (hasDerivAt_id t) ht.ne').congr_deriv
          (by dsimp only [id_eq]; field_simp [ht.ne']; ring)
      refine (h1.sub ((hasDerivAt_id t).fun_div (hasDerivAt_exp_sub_one_sub t) hden)).congr_deriv ?_
      dsimp only [id_eq]; field_simp [ht.ne', hden]; ring)
    (fun t ht ↦ div_neg_of_neg_of_pos (neg_lt_zero.mpr (twoCoreB_deriv2_neg_num_pos ht))
      (mul_pos (pow_pos ht 2) (pow_pos (exp_sub_one_sub_pos ht) 2)))

private lemma tendsto_sq_div_exp_sub_one_sub :
    Tendsto (fun z : ℝ ↦ z ^ 2 / (Real.exp z - 1 - z)) (𝓝[>] 0) (𝓝 2) := by
  have hhi : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ^ 2 / (Real.exp z - 1 - z) ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine (div_le_iff₀ (exp_sub_one_sub_pos hz)).mpr ?_
    linarith [half_sq_le_exp_sub_one_sub hz.le]
  have hlo : ∀ᶠ z in 𝓝[>] (0 : ℝ), 1 / (1 / 2 + 2 / 9 * z) ≤ z ^ 2 / (Real.exp z - 1 - z) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
    have hb := Real.exp_bound' hz.1.le hz.2.le (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    rw [div_le_div_iff₀ (by linarith [hz.1]) (exp_sub_one_sub_pos hz.1)]; nlinarith [hz.1]
  have ht_lo : Tendsto (fun z : ℝ ↦ 1 / (1 / 2 + 2 / 9 * z)) (𝓝[>] 0) (𝓝 2) := by
    have h : ContinuousAt (fun z : ℝ ↦ 1 / (1 / 2 + 2 / 9 * z)) 0 :=
      ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
    convert h.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds hlo hhi

private lemma tendsto_twoCoreB_zero : Tendsto twoCoreB (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have h_eq : ∀ᶠ z in 𝓝[>] (0 : ℝ),
      twoCoreB z = Real.log (z ^ 2 / (Real.exp z - 1 - z)) + z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [twoCoreB, twoCorePsi_def,
      Real.log_div (pow_ne_zero 2 hz.ne') (exp_sub_one_sub_pos hz).ne', Real.log_pow]
    push_cast; ring
  have h_sum : Tendsto (fun z : ℝ ↦ Real.log (z ^ 2 / (Real.exp z - 1 - z)) + z)
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    simpa using ((Real.continuousAt_log (by norm_num)).tendsto.comp
      tendsto_sq_div_exp_sub_one_sub).add (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  exact h_sum.congr' (h_eq.mono fun _ h ↦ h.symm)

private noncomputable def twoCoreH (k : ℕ) (z : ℝ) : ℝ :=
  ((k : ℝ) - 2) * Real.log ((k : ℝ) - twoCoreMean z) + twoCoreB z +
    twoCorePsi (cuckooRoot k) - (k : ℝ) * Real.log (cuckooRoot k)

private lemma twoCoreH_limit_pos_three :
    1 < 2 * (Real.exp (cuckooRoot 3) - 1 - cuckooRoot 3) / (cuckooRoot 3) ^ 3 := by
  set ξ := cuckooRoot 3
  have hlo := twenty_one_tenths_lt_cuckooRoot_three
  have hhi := cuckooRoot_three_lt_twenty_two_tenths
  have hξ : 0 < ξ := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hξ.le 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  rw [one_lt_div (pow_pos hξ 3)]
  have hsq : (21 / 10 : ℝ) ^ 2 < ξ ^ 2 := by nlinarith
  have hcu : (21 / 10 : ℝ) ^ 3 < ξ ^ 3 := by nlinarith
  have h2 : ξ < 1 + ξ / 3 + ξ ^ 2 / 12 + ξ ^ 3 / 60 := by nlinarith
  have : 0 < ξ ^ 2 := pow_pos hξ 2
  nlinarith

private lemma exp_div_pow_ge {k : ℕ} (hk : 1 ≤ k) {ξ : ℝ} (hξ : 0 < ξ) :
    (Real.exp 1 / (k : ℝ)) ^ k ≤ Real.exp ξ / ξ ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h2 : Real.exp 1 * (ξ / k) ≤ Real.exp (ξ / k) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show ξ / k ≤ Real.exp (ξ / k - 1) by linarith [Real.add_one_le_exp (ξ / k - 1)])
      (Real.exp_pos 1).le
    rwa [← Real.exp_add, add_sub_cancel] at hmul
  have hpow := pow_le_pow_left₀ (by positivity) h2 k
  rw [← Real.exp_natCast_mul, mul_div_cancel₀ ξ hk_pos.ne'] at hpow
  rw [le_div_iff₀ (pow_pos hξ k)]
  calc
    (Real.exp 1 / k) ^ k * ξ ^ k = (Real.exp 1 * (ξ / k)) ^ k := by rw [← mul_pow]; congr 1; ring
    _ ≤ Real.exp ξ := hpow

private lemma one_sub_one_add_mul_exp_neg_ge {k : ℕ} (hk : 3 ≤ k) :
    1 - (k : ℝ) * Real.exp (-((k : ℝ) - 1)) <
      1 - (1 + cuckooRoot k) * Real.exp (-cuckooRoot k) := by
  have hanti : StrictAntiOn (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (Ici 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ -(t * Real.exp (-t))) (convex_Ici 0)
      (by fun_prop)
      (fun t _ ↦ ((((hasDerivAt_id t).const_add 1).mul (exp_neg_deriv t)).congr_deriv
        (by dsimp only [id_eq]; ring)).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; linarith [mul_pos ht (Real.exp_pos (-t))])
  have hlt := hanti (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith [three_le_cast hk])
    (cuckooRoot_pos hk).le (cuckooRoot_gt_sub_one hk)
  dsimp only at hlt
  rw [show 1 + ((k : ℝ) - 1) = k by ring] at hlt; linarith

private lemma twoCoreH_limit_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < ((k : ℝ) - 2) * Real.log ((k : ℝ) - 2) + Real.log 2 +
      twoCorePsi (cuckooRoot k) - (k : ℝ) * Real.log (cuckooRoot k) := by
  set ξ := cuckooRoot k
  have hξ_pos : 0 < ξ := cuckooRoot_pos hk
  have hden_pos := exp_sub_one_sub_pos hξ_pos
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith [three_le_cast hk]
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have hrew : ((k : ℝ) - 2) * Real.log ((k : ℝ) - 2) + Real.log 2 +
      twoCorePsi ξ - (k : ℝ) * Real.log ξ =
      Real.log (2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp ξ - 1 - ξ) / ξ ^ k) := by
    rw [twoCorePsi_def, Real.log_div (by positivity) (pow_ne_zero k hξ_pos.ne'),
      Real.log_mul (by positivity) hden_pos.ne',
      Real.log_mul (by norm_num) (pow_ne_zero (k - 2) hk2_pos.ne'),
      Real.log_pow, Real.log_pow, hk2_cast]
    ring
  rw [hrew]; refine Real.log_pos ?_
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have h3 := twoCoreH_limit_pos_three; dsimp only [ξ]; norm_num at h3 ⊢; exact h3
  have hk4' : 4 ≤ k := hk4
  have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk4'
  have hfactor : Real.exp ξ - 1 - ξ = Real.exp ξ * (1 - (1 + ξ) * Real.exp (-ξ)) := by
    have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (1 + ξ) * hexp
  have htail_pos : 0 < 1 - (k : ℝ) * Real.exp (-((k : ℝ) - 1)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    rw [Real.exp_neg, sub_pos, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; nlinarith
  have hmain : 2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp 1 / k) ^ k *
      (1 - (k : ℝ) * Real.exp (-((k : ℝ) - 1))) <
      2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp ξ - 1 - ξ) / ξ ^ k := by
    rw [show 2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp ξ - 1 - ξ) / ξ ^ k =
      2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp ξ / ξ ^ k) * (1 - (1 + ξ) * Real.exp (-ξ)) by
        rw [hfactor]; ring]
    have h1 := mul_le_mul_of_nonneg_left (exp_div_pow_ge (by omega : 1 ≤ k) hξ_pos)
      (show 0 ≤ 2 * ((k : ℝ) - 2) ^ (k - 2) by positivity)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 htail_pos.le)
      (mul_lt_mul_of_pos_left (one_sub_one_add_mul_exp_neg_ge hk) (by positivity))
  refine lt_of_le_of_lt ?_ hmain
  rcases eq_or_lt_of_le hk4' with rfl | hk5
  · have he1 : (65 : ℝ) / 24 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hinv3 : Real.exp (-(3 : ℝ)) ≤ (((65 : ℝ) / 24) ^ 3)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity)
        (by simpa [← Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he1 3)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show (65 / 24 : ℝ) / 4 ≤ Real.exp 1 / 4 by linarith) 4)
      (show (0 : ℝ) ≤ 2 * ((4 : ℝ) - 2) ^ 2 by norm_num))
      (show 1 - 4 * (((65 : ℝ) / 24) ^ 3)⁻¹ ≤ 1 - 4 * Real.exp (-(3 : ℝ)) by linarith)
      (by norm_num) (by positivity)
    have hnum : (1 : ℝ) ≤ 2 * ((4 : ℝ) - 2) ^ 2 * ((65 / 24 : ℝ) / 4) ^ 4 *
        (1 - 4 * (((65 : ℝ) / 24) ^ 3)⁻¹) := by norm_num
    norm_num at hnum hprod ⊢; linarith
  · have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hpow_ge : Real.exp (-2) ≤ (((k : ℝ) - 2) / k) ^ (k - 2) := by
      have h1 : (k : ℝ) / ((k : ℝ) - 2) ≤ Real.exp (2 / ((k : ℝ) - 2)) := by
        have h := Real.add_one_le_exp (2 / ((k : ℝ) - 2))
        have : 2 / ((k : ℝ) - 2) + 1 = k / ((k : ℝ) - 2) := by field_simp [hk2_pos.ne']; ring
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 (k - 2)
      rw [← Real.exp_natCast_mul, hk2_cast, mul_div_cancel₀ _ hk2_pos.ne'] at h2
      rw [Real.exp_neg]
      simpa [← inv_pow, inv_div] using inv_anti₀ (by positivity) h2
    have htail_ge : (3 : ℝ) / 4 ≤ 1 - (k : ℝ) * Real.exp (-((k : ℝ) - 1)) := by
      set m := (k : ℝ) - 1
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ m by linarith) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have h4k : 4 * (k : ℝ) ≤ Real.exp m := by
        have : 0 ≤ (m - 4) * (m ^ 2 + 7 * m + 10) + 22 := by nlinarith
        rw [show (k : ℝ) = m + 1 by ring]; linarith
      rw [Real.exp_neg]
      have : (k : ℝ) * (Real.exp m)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos m) (by norm_num)]; linarith
      linarith
    have hexp_k2 : 2 * (k : ℝ) ^ 2 ≤ 3 * Real.exp ((k : ℝ) - 2) := by
      set m := (k : ℝ) - 2; set t := m - 3
      have ht : 0 ≤ t := by linarith
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ m by linarith) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have h_id : 40 * (3 * (1 + m + m ^ 2 / 2 + m ^ 3 / 6 + m ^ 4 / 24 + m ^ 5 / 120) -
          2 * (m + 2) ^ 2) = t ^ 5 + 20 * t ^ 4 + 170 * t ^ 3 + 700 * t ^ 2 + 1165 * t + 208 := by
        dsimp only [t]; ring
      have : 0 ≤ t ^ 5 + 20 * t ^ 4 + 170 * t ^ 3 + 700 * t ^ 2 + 1165 * t + 208 := by positivity
      rw [show (k : ℝ) = m + 2 by ring]; linarith
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hsplit : 2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp 1 / k) ^ k =
        2 * (((k : ℝ) - 2) / k) ^ (k - 2) * (Real.exp k / k ^ 2) := by
      have hk_pow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 2) * (k : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
      rw [div_pow, div_pow, show Real.exp 1 ^ k =
          Real.exp k by rw [← Real.exp_natCast_mul, mul_one],
        hk_pow]
      field_simp [hk_ne, pow_ne_zero (k - 2) hk_ne]
    have hlb : 2 * Real.exp ((k : ℝ) - 2) / (k : ℝ) ^ 2 ≤
        2 * ((k : ℝ) - 2) ^ (k - 2) * (Real.exp 1 / k) ^ k := by
      rw [hsplit]
      have hcomb : Real.exp (-2) * Real.exp k = Real.exp ((k : ℝ) - 2) := by
        rw [← Real.exp_add]; ring_nf
      calc
        2 * Real.exp ((k : ℝ) - 2) / k ^ 2 = 2 * Real.exp (-2) * (Real.exp k / k ^ 2) := by
          rw [← hcomb]; ring
        _ ≤ 2 * (((k : ℝ) - 2) / k) ^ (k - 2) * (Real.exp k / k ^ 2) := by gcongr
    have hprod := mul_le_mul hlb htail_ge (by norm_num) (by positivity)
    have hge1 : (1 : ℝ) ≤ (2 * Real.exp ((k : ℝ) - 2) / (k : ℝ) ^ 2) * ((3 : ℝ) / 4) := by
      rw [show (2 * Real.exp ((k : ℝ) - 2) / k ^ 2) * ((3 : ℝ) / 4) =
        (3 * Real.exp ((k : ℝ) - 2)) / (2 * k ^ 2) by ring, one_le_div (by positivity)]
      exact hexp_k2
    linarith

private lemma hasDerivAt_twoCoreH {k : ℕ} (hk : 3 ≤ k) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z < cuckooRoot k) :
    HasDerivAt (twoCoreH k)
      (-((k : ℝ) - 2) * twoCoreMeanDeriv z / ((k : ℝ) - twoCoreMean z) +
        (2 / z - z / (Real.exp z - 1 - z))) z := by
  have hsub_pos : 0 < (k : ℝ) - twoCoreMean z := sub_pos.mpr (by
    rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean hz0 (cuckooRoot_pos hk) hz1)
  have h1 := ((hasDerivAt_twoCoreMean hz0).const_sub (k : ℝ)).log hsub_pos.ne'
  have h2 := (((h1.const_mul ((k : ℝ) - 2)).add (hasDerivAt_twoCoreB hz0)).add_const
    (twoCorePsi (cuckooRoot k))).sub_const ((k : ℝ) * Real.log (cuckooRoot k))
  exact h2.congr_deriv (by dsimp only [twoCoreMeanDeriv]; ring)

private lemma strictAntiOn_deriv_twoCoreH {k : ℕ} (hk : 3 ≤ k) :
    StrictAntiOn (deriv (twoCoreH k)) (Ioo 0 (cuckooRoot k)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith [three_le_cast hk]
  rw [(hasDerivAt_twoCoreH hk hz₁.1 hz₁.2).deriv, (hasDerivAt_twoCoreH hk hz₂.1 hz₂.2).deriv]
  have hm1_lt := strictMonoOn_twoCoreMean hz₁.1 hz₂.1 hlt
  have hm2_lt : twoCoreMean z₂ < k := by
    rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean hz₂.1 (cuckooRoot_pos hk) hz₂.2
  have hd_lt : twoCoreMeanDeriv z₁ < twoCoreMeanDeriv z₂ := by
    have h := deriv_twoCoreMean_strictMonoOn hz₁.1 hz₂.1 hlt
    rwa [(hasDerivAt_twoCoreMean hz₁.1).deriv, (hasDerivAt_twoCoreMean hz₂.1).deriv] at h
  have hfrac : twoCoreMeanDeriv z₁ / ((k : ℝ) - twoCoreMean z₁) <
      twoCoreMeanDeriv z₂ / ((k : ℝ) - twoCoreMean z₂) := by
    have hp1 := twoCoreMean_deriv_pos hz₁.1
    have hp2 := twoCoreMean_deriv_pos hz₂.1
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hB := strictAntiOn_deriv_twoCoreB hz₁.1 hz₂.1 hlt
  have hmul := mul_lt_mul_of_pos_left hfrac hk2_pos
  have h1 : -((k : ℝ) - 2) * twoCoreMeanDeriv z₁ / ((k : ℝ) - twoCoreMean z₁) =
      -((k : ℝ) - 2) * (twoCoreMeanDeriv z₁ / ((k : ℝ) - twoCoreMean z₁)) := by ring
  have h2 : -((k : ℝ) - 2) * twoCoreMeanDeriv z₂ / ((k : ℝ) - twoCoreMean z₂) =
      -((k : ℝ) - 2) * (twoCoreMeanDeriv z₂ / ((k : ℝ) - twoCoreMean z₂)) := by ring
  linarith

private lemma exists_sign_change_twoCoreH {k : ℕ} (hk : 3 ≤ k) :
    ∃ z₀ ∈ Ioo 0 (cuckooRoot k),
      (∀ z ∈ Ioo 0 z₀, 0 < twoCoreH k z) ∧ (∀ z ∈ Ioo z₀ (cuckooRoot k), twoCoreH k z < 0) := by
  set ξ := cuckooRoot k
  have hξ_pos := cuckooRoot_pos hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith [three_le_cast hk]
  have ht0 : Tendsto (twoCoreH k) (𝓝[>] 0)
      (𝓝 (((k : ℝ) - 2) * Real.log ((k : ℝ) - 2) + Real.log 2 +
        twoCorePsi ξ - (k : ℝ) * Real.log ξ)) := by
    have hlog := (Real.continuousAt_log hk2_pos.ne').tendsto.comp
      ((tendsto_const_nhds (x := (k : ℝ))).sub tendsto_twoCoreMean_zero)
    exact (((hlog.const_mul ((k : ℝ) - 2)).add tendsto_twoCoreB_zero).add
      tendsto_const_nhds).sub tendsto_const_nhds
  have ht1 : Tendsto (twoCoreH k) (𝓝[<] ξ) atBot := by
    have hm_ξ : Tendsto twoCoreMean (𝓝[<] ξ) (𝓝 (k : ℝ)) := by
      have h : Tendsto twoCoreMean (𝓝[<] ξ) (𝓝 (twoCoreMean ξ)) :=
        (hasDerivAt_twoCoreMean hξ_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [twoCoreMean_cuckooRoot hk] at h
    have hsub : Tendsto (fun z ↦ (k : ℝ) - twoCoreMean z) (𝓝[<] ξ) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (k : ℝ))).sub hm_ξ
      · filter_upwards [Ioo_mem_nhdsLT hξ_pos] with z hz
        rw [mem_Ioi, sub_pos, ← twoCoreMean_cuckooRoot hk]
        exact strictMonoOn_twoCoreMean hz.1 hξ_pos hz.2
    have hlog := Tendsto.const_mul_atBot hk2_pos (Real.tendsto_log_nhdsGT_zero.comp hsub)
    have hB : Tendsto (fun z ↦ twoCoreB z + twoCorePsi ξ - (k : ℝ) * Real.log ξ) (𝓝[<] ξ)
        (𝓝 (twoCoreB ξ + twoCorePsi ξ - (k : ℝ) * Real.log ξ)) :=
      (((hasDerivAt_twoCoreB hξ_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
        tendsto_const_nhds).sub tendsto_const_nhds
    exact (hlog.atBot_add hB).congr (fun z ↦ by
      dsimp only [Function.comp_apply, ξ]; simp only [twoCoreH]; ring)
  have hpos_ev : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < twoCoreH k z :=
    ht0.eventually (Ioi_mem_nhds (twoCoreH_limit_pos hk))
  have hcont_sub : ∀ {u v : ℝ}, 0 < u → v < ξ → ContinuousOn (twoCoreH k) (Icc u v) :=
    fun hu hv _ ht ↦ (hasDerivAt_twoCoreH hk (lt_of_lt_of_le hu ht.1)
      (lt_of_le_of_lt ht.2 hv)).continuousAt.continuousWithinAt
  have hdiff_sub : ∀ {u v : ℝ}, 0 < u → v < ξ → DifferentiableOn ℝ (twoCoreH k) (Ioo u v) :=
    fun hu hv _ ht ↦ (hasDerivAt_twoCoreH hk (hu.trans ht.1)
      (ht.2.trans hv)).differentiableAt.differentiableWithinAt
  have hno_dip : ∀ {u v w : ℝ}, 0 < u → u < v → v < w → w < ξ →
      twoCoreH k v < twoCoreH k u → twoCoreH k v ≤ twoCoreH k w → False := by
    intro u v w hu huv hvw hw h1 h2
    obtain ⟨c₁, hc₁, heq₁⟩ := exists_deriv_eq_slope (twoCoreH k) huv
      (hcont_sub hu (hvw.trans hw)) (hdiff_sub hu (hvw.trans hw))
    obtain ⟨c₂, hc₂, heq₂⟩ := exists_deriv_eq_slope (twoCoreH k) hvw
      (hcont_sub (hu.trans huv) hw) (hdiff_sub (hu.trans huv) hw)
    have hd1 : deriv (twoCoreH k) c₁ < 0 := by
      rw [heq₁]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr huv)
    have hd2 : 0 ≤ deriv (twoCoreH k) c₂ := by
      rw [heq₂]; exact div_nonneg (by linarith) (sub_pos.mpr hvw).le
    have hanti := strictAntiOn_deriv_twoCoreH hk
      ⟨hu.trans hc₁.1, hc₁.2.trans (hvw.trans hw)⟩
      ⟨(hu.trans huv).trans hc₂.1, hc₂.2.trans hw⟩ (hc₁.2.trans hc₂.1)
    linarith
  have hlt_mem : ∀ {u : ℝ}, 0 < u → ∀ᶠ z in 𝓝[>] (0 : ℝ), z < u := fun hu ↦
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)
  obtain ⟨a, ⟨ha_H, ha_pos⟩, ha_lt⟩ :=
    ((hpos_ev.and self_mem_nhdsWithin).and (hlt_mem hξ_pos)).exists
  obtain ⟨b, hb_neg, hb_mem⟩ :=
    ((ht1.eventually (Iio_mem_atBot 0)).and (Ioo_mem_nhdsLT ha_lt)).exists
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ :=
    intermediate_value_Ioo' hb_mem.1.le (hcont_sub ha_pos hb_mem.2) ⟨hb_neg, ha_H⟩
  have hz₀_Ioo : z₀ ∈ Ioo 0 ξ := ⟨ha_pos.trans hz₀_mem.1, hz₀_mem.2.trans hb_mem.2⟩
  refine ⟨z₀, hz₀_Ioo, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨w, ⟨hw_H, hw_pos⟩, hw_lt⟩ :=
      ((hpos_ev.and self_mem_nhdsWithin).and (hlt_mem hz.1)).exists
    exact hno_dip hw_pos hw_lt hz.2 hz₀_Ioo.2 (by linarith) (by linarith)
  · by_contra hge; push Not at hge
    obtain ⟨w, ⟨hw_H, hw_pos⟩, hw_lt⟩ :=
      ((hpos_ev.and self_mem_nhdsWithin).and (hlt_mem hz₀_Ioo.1)).exists
    exact hno_dip hw_pos hw_lt hz.1 hz.2 (by linarith) (by linarith)

/-- First-moment rate function governing 2-core orientability at edge-to-vertex ratio `β`,
violating-set fraction `x`, and saddle-point parameter `z`. -/
noncomputable def twoCoreRate (k : ℕ) (β x z : ℝ) : ℝ :=
  -((k : ℝ) - 1) * β * Real.binEntropy (x / β) + Real.binEntropy x +
    x * (twoCorePsi (cuckooRoot k) - (k : ℝ) * Real.log (cuckooRoot k)) +
    (1 - x) * twoCorePsi z + x * z - (k : ℝ) * (β - x) * Real.log z -
    (twoCorePsi (twoCoreLambda ((k : ℝ) * β)) -
      (k : ℝ) * β * Real.log (twoCoreLambda ((k : ℝ) * β)))

/-- Definitional unfolding of `twoCoreRate`. -/
theorem twoCoreRate_def (k : ℕ) (β x z : ℝ) :
    twoCoreRate k β x z =
      -((k : ℝ) - 1) * β * Real.binEntropy (x / β) + Real.binEntropy x +
        x * (twoCorePsi (cuckooRoot k) - (k : ℝ) * Real.log (cuckooRoot k)) +
        (1 - x) * twoCorePsi z + x * z - (k : ℝ) * (β - x) * Real.log z -
        (twoCorePsi (twoCoreLambda ((k : ℝ) * β)) -
          (k : ℝ) * β * Real.log (twoCoreLambda ((k : ℝ) * β))) := by rfl

private noncomputable def twoCoreParamX (k : ℕ) (z : ℝ) : ℝ :=
  ((k : ℝ) - twoCoreMean z) / ((k : ℝ) - twoCoreMean z + z)

private lemma twoCoreParamX_mem_Ioo {k : ℕ} (hk : 3 ≤ k) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z < cuckooRoot k) : twoCoreParamX k z ∈ Ioo 0 1 := by
  have hm_lt : twoCoreMean z < k := by
    rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean hz0 (cuckooRoot_pos hk) hz1
  exact ⟨div_pos (sub_pos.mpr hm_lt) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma hasDerivAt_twoCoreParamX {k : ℕ} (hk : 3 ≤ k) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z < cuckooRoot k) : ∃ x' < 0, HasDerivAt (twoCoreParamX k) x' z := by
  have hm_lt : twoCoreMean z < k := by
    rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean hz0 (cuckooRoot_pos hk) hz1
  have hden : 0 < (k : ℝ) - twoCoreMean z + z := by linarith
  have hm'_pos := twoCoreMean_deriv_pos hz0
  have hu : HasDerivAt (fun t ↦ (k : ℝ) - twoCoreMean t) (-twoCoreMeanDeriv z) z :=
    (hasDerivAt_twoCoreMean hz0).const_sub (k : ℝ)
  refine ⟨_, ?_, hu.fun_div (hu.add (hasDerivAt_id z)) hden.ne'⟩
  have hnum : -twoCoreMeanDeriv z * ((k : ℝ) - twoCoreMean z + z) -
      ((k : ℝ) - twoCoreMean z) * (-twoCoreMeanDeriv z + 1) =
      -((k : ℝ) - twoCoreMean z + z * twoCoreMeanDeriv z) := by ring
  rw [hnum]; exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos hden 2)

private lemma twoCoreRate_beta_one_eq_G {k : ℕ} (hk : 3 ≤ k) (x z : ℝ) :
    twoCoreRate k 1 x z =
      -((k : ℝ) - 2) * Real.binEntropy x -
        (1 - x) * (twoCorePsi (cuckooRoot k) - (k : ℝ) * Real.log (cuckooRoot k)) +
        (1 - x) * twoCorePsi z + x * z - (k : ℝ) * (1 - x) * Real.log z := by
  rw [twoCoreRate_def, mul_one, div_one, mul_one, twoCoreLambda_cuckooRoot hk]; ring

/-- At `β = 1`, the 2-core orientability rate function is non-positive along the saddle-point
curve `(1 - x) m(z) + x z = k (1 - x)`. -/
theorem twoCoreRate_beta_one_nonpos {k : ℕ} (hk : 3 ≤ k) {x z : ℝ}
    (hz0 : 0 < z) (hz_lt : z < cuckooRoot k)
    (hsaddle : (1 - x) * twoCoreMean z + x * z = (k : ℝ) * (1 - x)) :
    twoCoreRate k 1 x z ≤ 0 := by
  set ξ := cuckooRoot k
  have hξ_pos := cuckooRoot_pos hk
  have hx_eq : x = twoCoreParamX k z := by
    have hm_lt : twoCoreMean z < k := by
      rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean hz0 hξ_pos hz_lt
    rw [twoCoreParamX, eq_div_iff (show (k : ℝ) - twoCoreMean z + z ≠ 0 by linarith)]; linarith
  rw [hx_eq]
  let G : ℝ → ℝ := fun t ↦ twoCoreRate k 1 (twoCoreParamX k t) t
  have hG_deriv : ∀ t ∈ Ioo 0 ξ, ∃ x' < 0, HasDerivAt G (x' * twoCoreH k t) t := by
    intro t ht
    obtain ⟨x', hx'_neg, hx'_d⟩ := hasDerivAt_twoCoreParamX hk ht.1 ht.2
    have hxt := twoCoreParamX_mem_Ioo hk ht.1 ht.2
    have hH_d := (Real.hasDerivAt_binEntropy hxt.1.ne' hxt.2.ne).comp t hx'_d
    have h1x_d : HasDerivAt (fun u ↦ 1 - twoCoreParamX k u) (-x') t := hx'_d.const_sub 1
    have hlast : HasDerivAt G _ t :=
      ((((((hH_d.const_mul (-((k : ℝ) - 2))).sub
          (h1x_d.mul_const (twoCorePsi ξ - (k : ℝ) * Real.log ξ))).add
        (h1x_d.mul (hasDerivAt_twoCorePsi ht.1))).add (hx'_d.mul (hasDerivAt_id t))).sub
        ((h1x_d.const_mul (k : ℝ)).mul (Real.hasDerivAt_log ht.1.ne'))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          dsimp only [G, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq]
          exact twoCoreRate_beta_one_eq_G hk (twoCoreParamX k u) u))
    refine ⟨x', hx'_neg, hlast.congr_deriv ?_⟩
    dsimp only [Function.comp_apply, id_eq]
    have hm_lt : twoCoreMean t < k := by
      rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean ht.1 hξ_pos ht.2
    have hsub : 0 < (k : ℝ) - twoCoreMean t := sub_pos.mpr hm_lt
    have hden : 0 < (k : ℝ) - twoCoreMean t + t := by linarith [ht.1]
    have h1x_eq : 1 - twoCoreParamX k t = t / ((k : ℝ) - twoCoreMean t + t) := by
      rw [twoCoreParamX]; field_simp [hden.ne']; ring
    have hlog_ratio : Real.log (1 - twoCoreParamX k t) - Real.log (twoCoreParamX k t) =
        Real.log t - Real.log ((k : ℝ) - twoCoreMean t) := by
      rw [← Real.log_div (sub_pos.mpr hxt.2).ne' hxt.1.ne',
        show (1 - twoCoreParamX k t) / twoCoreParamX k t = t / ((k : ℝ) - twoCoreMean t) by
          rw [h1x_eq, twoCoreParamX]; field_simp [hden.ne', hsub.ne'],
        Real.log_div ht.1.ne' hsub.ne']
    have hcancel : (1 - twoCoreParamX k t) * ((Real.exp t - 1) / (Real.exp t - 1 - t)) +
        twoCoreParamX k t - (k : ℝ) * (1 - twoCoreParamX k t) * t⁻¹ = 0 := by
      rw [exp_sub_one_div_eq_twoCoreMean_div ht.1, h1x_eq, twoCoreParamX]
      field_simp [ht.1.ne', hden.ne']; ring
    simp only [twoCoreH, twoCoreB]
    linear_combination -((k : ℝ) - 2) * x' * hlog_ratio + hcancel
  have hG_lim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith [three_le_cast hk]
    have hnum := (tendsto_const_nhds (x := (k : ℝ))).sub tendsto_twoCoreMean_zero
    have hden : Tendsto (fun t ↦ (k : ℝ) - twoCoreMean t + t) (𝓝[>] 0) (𝓝 ((k : ℝ) - 2)) := by
      simpa using hnum.add (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    have hx_lim : Tendsto (twoCoreParamX k) (𝓝[>] 0) (𝓝 1) := by
      have h := hnum.div hden hk2_pos.ne'
      rw [div_self hk2_pos.ne'] at h
      exact h.congr (fun _ ↦ rfl)
    have h1x_lim : Tendsto (fun t ↦ 1 - twoCoreParamX k t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim
    have hH_lim : Tendsto (fun t ↦ Real.binEntropy (twoCoreParamX k t)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.binEntropy_continuous.continuousAt (x := (1 : ℝ))).tendsto.comp hx_lim
      rw [Real.binEntropy_one] at h; exact h
    have hmul_log : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have hlog_rat : Tendsto (fun t : ℝ ↦ Real.log ((Real.exp t - 1 - t) / t ^ 2))
        (𝓝[>] 0) (𝓝 (Real.log (2⁻¹ : ℝ))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp
        ((tendsto_sq_div_exp_sub_one_sub.inv₀ (by norm_num)).congr'
          (by filter_upwards [self_mem_nhdsWithin] with t _; rw [inv_div]))
    have h_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t =
        -((k : ℝ) - 2) * Real.binEntropy (twoCoreParamX k t) -
          (1 - twoCoreParamX k t) * (twoCorePsi ξ - (k : ℝ) * Real.log ξ) +
          twoCoreParamX k t * t +
          (1 - twoCoreParamX k t) * Real.log ((Real.exp t - 1 - t) / t ^ 2) -
          ((k : ℝ) - 2) * ((t * Real.log t) / ((k : ℝ) - twoCoreMean t + t)) := by
      filter_upwards [Ioo_mem_nhdsGT hξ_pos] with t ht
      have hm_lt : twoCoreMean t < k := by
        rw [← twoCoreMean_cuckooRoot hk]; exact strictMonoOn_twoCoreMean ht.1 hξ_pos ht.2
      have h1x_eq : 1 - twoCoreParamX k t = t / ((k : ℝ) - twoCoreMean t + t) := by
        rw [twoCoreParamX]
        field_simp [show (k : ℝ) - twoCoreMean t + t ≠ 0 by linarith [ht.1]]
        ring
      have hpsi_split : twoCorePsi t - (k : ℝ) * Real.log t =
          Real.log ((Real.exp t - 1 - t) / t ^ 2) - ((k : ℝ) - 2) * Real.log t := by
        rw [twoCorePsi_def,
          Real.log_div (exp_sub_one_sub_pos ht.1).ne' (pow_ne_zero 2 ht.1.ne'), Real.log_pow]
        push_cast; ring
      have h2 : (1 - twoCoreParamX k t) * (((k : ℝ) - 2) * Real.log t) =
          ((k : ℝ) - 2) * ((t * Real.log t) / ((k : ℝ) - twoCoreMean t + t)) := by
        rw [h1x_eq]; ring
      dsimp only [G, ξ]; rw [twoCoreRate_beta_one_eq_G hk]
      linear_combination (1 - twoCoreParamX k t) * hpsi_split - h2
    have ht_all : Tendsto (fun t ↦
        -((k : ℝ) - 2) * Real.binEntropy (twoCoreParamX k t) -
          (1 - twoCoreParamX k t) * (twoCorePsi ξ - (k : ℝ) * Real.log ξ) +
          twoCoreParamX k t * t +
          (1 - twoCoreParamX k t) * Real.log ((Real.exp t - 1 - t) / t ^ 2) -
          ((k : ℝ) - 2) * ((t * Real.log t) / ((k : ℝ) - twoCoreMean t + t))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((((hH_lim.const_mul (-((k : ℝ) - 2))).sub
        (h1x_lim.mul_const (twoCorePsi ξ - (k : ℝ) * Real.log ξ))).add
        (hx_lim.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))).add
        (h1x_lim.mul hlog_rat)).sub ((hmul_log.div hden hk2_pos.ne').const_mul ((k : ℝ) - 2))
    exact ht_all.congr' (h_eq.mono fun _ h ↦ h.symm)
  have hG_lim1 : Tendsto G (𝓝[<] ξ) (𝓝 0) := by
    have hm_lim : Tendsto twoCoreMean (𝓝[<] ξ) (𝓝 (k : ℝ)) := by
      have h : Tendsto twoCoreMean (𝓝[<] ξ) (𝓝 (twoCoreMean ξ)) :=
        (hasDerivAt_twoCoreMean hξ_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [twoCoreMean_cuckooRoot hk] at h
    have hnum : Tendsto (fun t ↦ (k : ℝ) - twoCoreMean t) (𝓝[<] ξ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ))).sub hm_lim
    have hden : Tendsto (fun t ↦ (k : ℝ) - twoCoreMean t + t) (𝓝[<] ξ) (𝓝 ξ) := by
      simpa using hnum.add (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    have hx_lim : Tendsto (twoCoreParamX k) (𝓝[<] ξ) (𝓝 0) := by
      have h := hnum.div hden hξ_pos.ne'
      rw [zero_div] at h
      exact h.congr (fun _ ↦ rfl)
    have h1x_lim : Tendsto (fun t ↦ 1 - twoCoreParamX k t) (𝓝[<] ξ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim
    have hH_lim : Tendsto (fun t ↦ Real.binEntropy (twoCoreParamX k t)) (𝓝[<] ξ) (𝓝 0) := by
      have h := (Real.binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hx_lim
      rw [Real.binEntropy_zero] at h; exact h
    have hpsi := (hasDerivAt_twoCorePsi hξ_pos).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio ξ))
    have hlog := (Real.continuousAt_log hξ_pos.ne').tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio ξ))
    have ht_all : Tendsto (fun t ↦
        -((k : ℝ) - 2) * Real.binEntropy (twoCoreParamX k t) -
          (1 - twoCoreParamX k t) * (twoCorePsi ξ - (k : ℝ) * Real.log ξ) +
          (1 - twoCoreParamX k t) * twoCorePsi t + twoCoreParamX k t * t -
          (k : ℝ) * (1 - twoCoreParamX k t) * Real.log t) (𝓝[<] ξ) (𝓝 0) := by
      have h := ((((hH_lim.const_mul (-((k : ℝ) - 2))).sub
        (h1x_lim.mul_const (twoCorePsi ξ - (k : ℝ) * Real.log ξ))).add (h1x_lim.mul hpsi)).add
        (hx_lim.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))).sub
        ((h1x_lim.const_mul (k : ℝ)).mul hlog)
      have hval : -((k : ℝ) - 2) * 0 - 1 * (twoCorePsi ξ - (k : ℝ) * Real.log ξ) +
          1 * twoCorePsi ξ + 0 * ξ - (k : ℝ) * 1 * Real.log ξ = 0 := by ring
      dsimp only [ξ] at h hval ⊢
      simpa [hval] using h
    exact ht_all.congr (fun t ↦ (twoCoreRate_beta_one_eq_G hk _ _).symm)
  obtain ⟨z₀, hz₀_Ioo, hH_pos, hH_neg⟩ := exists_sign_change_twoCoreH hk
  have hG_cont : ContinuousOn G (Ioo 0 ξ) := fun t ht ↦ by
    obtain ⟨_, _, hd⟩ := hG_deriv t ht; exact hd.continuousAt.continuousWithinAt
  rcases le_or_gt z z₀ with hle | hgt
  · have hanti : AntitoneOn G (Ioc 0 z₀) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 z₀)
      (hG_cont.mono (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hz₀_Ioo.2⟩))
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        obtain ⟨_, _, hd⟩ := hG_deriv t ⟨ht.1, ht.2.trans hz₀_Ioo.2⟩
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        obtain ⟨x', hx'_neg, hd⟩ := hG_deriv t ⟨ht.1, ht.2.trans hz₀_Ioo.2⟩
        rw [hd.deriv]; exact mul_nonpos_of_nonpos_of_nonneg hx'_neg.le (hH_pos t ht).le)
    exact ge_of_tendsto hG_lim0 (by
      filter_upwards [Ioo_mem_nhdsGT hz0] with w hw
      exact hanti ⟨hw.1, hw.2.le.trans hle⟩ ⟨hz0, hle⟩ hw.2.le)
  · have hmono : MonotoneOn G (Ico z₀ ξ) := monotoneOn_of_deriv_nonneg (convex_Ico z₀ ξ)
      (hG_cont.mono (fun _ ht ↦ ⟨hz₀_Ioo.1.trans_le ht.1, ht.2⟩))
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        obtain ⟨_, _, hd⟩ := hG_deriv t ⟨hz₀_Ioo.1.trans ht.1, ht.2⟩
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        obtain ⟨x', hx'_neg, hd⟩ := hG_deriv t ⟨hz₀_Ioo.1.trans ht.1, ht.2⟩
        rw [hd.deriv]; exact mul_nonneg_of_nonpos_of_nonpos hx'_neg.le (hH_neg t ht).le)
    exact ge_of_tendsto hG_lim1 (by
      filter_upwards [Ioo_mem_nhdsLT hz_lt] with w hw
      exact hmono ⟨hgt.le, hz_lt⟩ ⟨hgt.le.trans hw.1.le, hw.2⟩ hw.1.le)

private lemma strictAntiOn_sq_div_exp_sub_one_sub :
    StrictAntiOn (fun z : ℝ ↦ z ^ 2 / (Real.exp z - 1 - z)) (Ioi 0) :=
  strictAntiOn_Ioi_of_neg
    (f' := fun z ↦ -(z * ((z - 2) * Real.exp z + z + 2)) / (Real.exp z - 1 - z) ^ 2)
    (fun z hz ↦
      ((hasDerivAt_pow 2 z).fun_div (hasDerivAt_exp_sub_one_sub z)
        (exp_sub_one_sub_pos hz).ne').congr_deriv (by ring))
    (fun z hz ↦ div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hz (two_lt_twoCoreMean_aux hz)))
      (pow_pos (exp_sub_one_sub_pos hz) 2))

private lemma hasDerivAt_beta_mul_binEntropy {x b : ℝ} (hx : 0 < x) (hxb : x < b) :
    HasDerivAt (fun u : ℝ ↦ u * Real.binEntropy (x / u)) (Real.log (b / (b - x))) b := by
  have hb : 0 < b := hx.trans hxb
  have hsub : 0 < b - x := sub_pos.mpr hxb
  have hH_ev : (fun u ↦ u * Real.binEntropy (x / u)) =ᶠ[𝓝 b]
      (fun u ↦ u * Real.log u - x * Real.log x - (u - x) * Real.log (u - x)) := by
    filter_upwards [Ioi_mem_nhds hxb] with u hu
    have hu_pos : 0 < u := hx.trans hu
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      show 1 - x / u = (u - x) / u by field_simp [hu_pos.ne'],
      Real.log_div hx.ne' hu_pos.ne', Real.log_div (sub_pos.mpr hu).ne' hu_pos.ne']
    field_simp [hu_pos.ne']; ring
  have hd1 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log b + 1) b :=
    ((hasDerivAt_id b).mul (Real.hasDerivAt_log hb.ne')).congr_deriv
      (by dsimp only [id_eq]; field_simp [hb.ne'])
  have hd2 : HasDerivAt (fun u : ℝ ↦ (u - x) * Real.log (u - x)) (Real.log (b - x) + 1) b := by
    have hlin : HasDerivAt (fun u : ℝ ↦ u - x) 1 b := (hasDerivAt_id b).sub_const x
    have h : HasDerivAt (fun u : ℝ ↦ (u - x) * Real.log (u - x)) _ b :=
      (hlin.mul ((Real.hasDerivAt_log hsub.ne').comp b hlin)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact h.congr_deriv (by dsimp only [Function.comp_apply]; field_simp [hsub.ne'])
  exact (((hd1.sub_const (x * Real.log x)).sub hd2).congr_deriv
    (by rw [Real.log_div hb.ne' hsub.ne']; ring)).congr_of_eventuallyEq hH_ev

private lemma hasDerivAt_lambda_legendre {k : ℕ} {b : ℝ} (hb : 2 < (k : ℝ) * b) :
    HasDerivAt (fun u ↦ twoCorePsi (twoCoreLambda ((k : ℝ) * u)) -
      (k : ℝ) * u * Real.log (twoCoreLambda ((k : ℝ) * u)))
      (-(k : ℝ) * Real.log (twoCoreLambda ((k : ℝ) * b))) b := by
  have hl := twoCoreLambda_pos hb
  have hlam_d := (hasDerivAt_of_strictMonoOn_inv strictMonoOn_twoCoreMean
    (fun _ hz ↦ hasDerivAt_twoCoreMean hz) (fun _ hz ↦ twoCoreMean_deriv_pos hz)
    (fun _ hr ↦ twoCoreLambda_pos hr) (fun _ hr ↦ twoCoreMean_twoCoreLambda hr) hb).comp b
    (show HasDerivAt (fun u : ℝ ↦ (k : ℝ) * u) (k : ℝ) b by
      simpa using (hasDerivAt_id b).const_mul (k : ℝ))
  have hlin : HasDerivAt (fun u : ℝ ↦ (k : ℝ) * u) (k : ℝ) b := by
    simpa using (hasDerivAt_id b).const_mul (k : ℝ)
  refine (((hasDerivAt_twoCorePsi hl).comp b hlam_d).sub
    (hlin.mul ((Real.hasDerivAt_log hl.ne').comp b hlam_d))).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [exp_sub_one_div_eq_twoCoreMean_div hl, twoCoreMean_twoCoreLambda hb]
  have hcancel : (k : ℝ) * b / twoCoreLambda ((k : ℝ) * b) -
      (k : ℝ) * b * (twoCoreLambda ((k : ℝ) * b))⁻¹ = 0 := by field_simp [hl.ne']; ring
  linear_combination _ * hcancel

private lemma existsUnique_saddle_root {x r : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr : 2 * (1 - x) < r) : ∃! z : ℝ, 0 < z ∧ (1 - x) * twoCoreMean z + x * z = r := by
  let F : ℝ → ℝ := fun z ↦ (1 - x) * twoCoreMean z + x * z
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hF_mono : StrictMonoOn F (Ioi 0) := fun _ ha _ hb hab ↦ by
    dsimp only [F]
    linarith [mul_lt_mul_of_pos_left (strictMonoOn_twoCoreMean ha hb hab) h1x,
      mul_lt_mul_of_pos_left hab hx0]
  have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 (2 * (1 - x))) := by
    have h2 : Tendsto (fun z : ℝ ↦ x * z) (𝓝[>] 0) (𝓝 (x * 0)) :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).const_mul x
    simpa [mul_comm] using (tendsto_twoCoreMean_zero.const_mul (1 - x)).add h2
  have hF_top : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    dsimp only [F, id_eq]
    have : z < twoCoreMean z := by
      rw [twoCoreMean_eq_add hz]; linarith [div_pos (pow_pos hz 2) (exp_sub_one_sub_pos hz)]
    nlinarith
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((hF_lim0.eventually (Iio_mem_nhds hr)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hb_gt_a⟩ :=
    ((hF_top.eventually (Ioi_mem_atTop r)).and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn F (Icc a b) := by
    have hm : ContinuousOn twoCoreMean (Icc a b) :=
      continuousOn_twoCoreMean.mono (fun _ (ht : _ ∈ Icc a b) ↦ lt_of_lt_of_le ha_pos ht.1)
    exact (hm.const_mul (1 - x)).add (continuousOn_id.const_mul x)
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Ioo hb_gt_a.le hcont ⟨ha_lt, hb_gt⟩
  exact ⟨z, ⟨ha_pos.trans hz_mem.1, hz_eq⟩, fun _ ⟨hw_pos, hw_eq⟩ ↦
    hF_mono.injOn hw_pos (ha_pos.trans hz_mem.1) (hw_eq.trans hz_eq.symm)⟩

/-- Uniform strictly negative upper bound on the 2-core orientability rate function for
subcritical densities `β ∈ (2 / k, 1)` and `x ∈ [x_min, β)` with `2 (1 - x) < k (β - x)`. -/
theorem exists_z_twoCoreRate_le {k : ℕ} (hk : 3 ≤ k) {β x x_min : ℝ}
    (hβ_lo : 2 / (k : ℝ) < β) (hβ_hi : β < 1)
    (hx_min_pos : 0 < x_min) (hx_lo : x_min ≤ x) (hx_hi : x < β)
    (hrem : 2 * (1 - x) < (k : ℝ) * (β - x)) :
    ∃ z : ℝ, 0 < z ∧ twoCoreRate k β x z ≤ -(1 - β) * Real.log (1 / (1 - x_min)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := hx_min_pos.trans_le hx_lo
  have hx1 : x < 1 := hx_hi.trans hβ_hi
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let F : ℝ → ℝ := fun z ↦ (1 - x) * twoCoreMean z + x * z
  let F' : ℝ → ℝ := fun z ↦ (1 - x) * twoCoreMeanDeriv z + x
  have hF_mono : StrictMonoOn F (Ioi 0) := fun _ ha _ hb hab ↦ by
    dsimp only [F]
    linarith [mul_lt_mul_of_pos_left (strictMonoOn_twoCoreMean ha hb hab) h1x,
      mul_lt_mul_of_pos_left hab hx0]
  have hF_deriv : ∀ z > 0, HasDerivAt F (F' z) z := fun z hz ↦ by
    have h := ((hasDerivAt_twoCoreMean hz).const_mul (1 - x)).add ((hasDerivAt_id z).const_mul x)
    have h' : HasDerivAt F _ z := h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact h'.congr_deriv (by dsimp only [F', twoCoreMeanDeriv]; ring)
  have hF'_pos : ∀ z > 0, 0 < F' z := fun _ hz ↦ by
    have := twoCoreMean_deriv_pos hz; dsimp only [F']; positivity
  let zInv : ℝ → ℝ := fun r ↦
    if hr : 2 * (1 - x) < r then (existsUnique_saddle_root hx0 hx1 hr).exists.choose else 0
  have hzInv_pos : ∀ r ∈ Ioi (2 * (1 - x)), 0 < zInv r := fun r (hr : 2 * (1 - x) < r) ↦ by
    simp only [zInv, hr, ↓reduceDIte]
    exact (existsUnique_saddle_root hx0 hx1 hr).exists.choose_spec.1
  have hFzInv : ∀ r ∈ Ioi (2 * (1 - x)), F (zInv r) = r := fun r (hr : 2 * (1 - x) < r) ↦ by
    simp only [zInv, hr, ↓reduceDIte]
    exact (existsUnique_saddle_root hx0 hx1 hr).exists.choose_spec.2
  let zOpt : ℝ → ℝ := fun b ↦ zInv ((k : ℝ) * (b - x))
  let Φ : ℝ → ℝ := fun b ↦ twoCoreRate k b x (zOpt b)
  have hβ_rem : ∀ b ∈ Icc β 1, 2 * (1 - x) < (k : ℝ) * (b - x) := fun b hb ↦ by
    linarith [mul_le_mul_of_nonneg_left (show β - x ≤ b - x by linarith [hb.1]) hk_pos.le]
  have hβ_gt2 : ∀ b ∈ Icc β 1, 2 < (k : ℝ) * b := fun b hb ↦ by
    have h1 : 2 < (k : ℝ) * β := by rwa [div_lt_iff₀' hk_pos] at hβ_lo
    linarith [mul_le_mul_of_nonneg_left hb.1 hk_pos.le]
  have hzOpt_lt : ∀ b ∈ Icc β 1, zOpt b < ((b - x) / b) * twoCoreLambda ((k : ℝ) * b) := by
    intro b hb
    set l := twoCoreLambda ((k : ℝ) * b)
    have hl : 0 < l := twoCoreLambda_pos (hβ_gt2 b hb)
    have hb_pos : 0 < b := hx0.trans (hx_hi.trans_le hb.1)
    set t := (b - x) / b
    have ht_pos : 0 < t := div_pos (sub_pos.mpr (hx_hi.trans_le hb.1)) hb_pos
    have ht_lt1 : t < 1 := (div_lt_one hb_pos).mpr (by linarith)
    have ht_le : t ≤ 1 - x := by
      rw [show t = 1 - x / b by dsimp only [t]; field_simp [hb_pos.ne']]
      have hxb : x ≤ x / b := (le_div_iff₀ hb_pos).mpr (by nlinarith [hb.2])
      linarith
    have htl_pos : 0 < t * l := mul_pos ht_pos hl
    have hw_lt := strictAntiOn_sq_div_exp_sub_one_sub htl_pos hl (mul_lt_of_lt_one_left hl ht_lt1)
    have hw_pos : 0 < (t * l) ^ 2 / (Real.exp (t * l) - 1 - t * l) :=
      div_pos (pow_pos htl_pos 2) (exp_sub_one_sub_pos htl_pos)
    have hF_tl : F (zOpt b) < F (t * l) := by
      rw [hFzInv _ (hβ_rem b hb)]; dsimp only [F]; rw [twoCoreMean_eq_add htl_pos]
      have hml : l + l ^ 2 / (Real.exp l - 1 - l) = (k : ℝ) * b := by
        rw [← twoCoreMean_eq_add hl, twoCoreMean_twoCoreLambda (hβ_gt2 b hb)]
      rw [show (k : ℝ) * (b - x) = t * ((k : ℝ) * b) by dsimp only [t]; field_simp [hb_pos.ne'],
        ← hml]
      nlinarith
    have hz_pos := hzInv_pos _ (hβ_rem b hb)
    by_contra hge; push Not at hge; linarith [hF_mono.monotoneOn htl_pos hz_pos hge]
  have hΦ_deriv : ∀ b ∈ Icc β 1, HasDerivAt Φ
      (-((k : ℝ) - 1) * Real.log (b / (b - x)) +
        (k : ℝ) * Real.log (twoCoreLambda ((k : ℝ) * b) / zOpt b)) b := by
    intro b hb
    have hrem_b := hβ_rem b hb
    have hgt2_b := hβ_gt2 b hb
    have hz_b := hzInv_pos _ hrem_b
    have hl_b := twoCoreLambda_pos hgt2_b
    have hlin_x : HasDerivAt (fun u : ℝ ↦ (k : ℝ) * (u - x)) (k : ℝ) b := by
      simpa using ((hasDerivAt_id b).sub_const x).const_mul (k : ℝ)
    have hz_d := (hasDerivAt_of_strictMonoOn_inv hF_mono hF_deriv hF'_pos hzInv_pos hFzInv
      hrem_b).comp b hlin_x
    have hT1 := (hasDerivAt_beta_mul_binEntropy hx0 (hx_hi.trans_le hb.1)).const_mul (-((k : ℝ) -
      1))
    have hT2 := hasDerivAt_const b (Real.binEntropy x +
      x * (twoCorePsi (cuckooRoot k) - (k : ℝ) * Real.log (cuckooRoot k)))
    have hT3 : HasDerivAt (fun u ↦ (1 - x) * twoCorePsi (zOpt u) + x * zOpt u -
        (k : ℝ) * (u - x) * Real.log (zOpt u)) (-(k : ℝ) * Real.log (zOpt b)) b := by
      refine (((((hasDerivAt_twoCorePsi hz_b).comp b hz_d).const_mul (1 - x)).add
        (hz_d.const_mul x)).sub (hlin_x.mul ((Real.hasDerivAt_log hz_b.ne').comp b hz_d))
        ).congr_deriv ?_
      dsimp only [Function.comp_apply]
      have hF_eq := hFzInv _ hrem_b; dsimp only [F] at hF_eq
      rw [exp_sub_one_div_eq_twoCoreMean_div hz_b]
      have hcancel : (1 - x) * (twoCoreMean (zOpt b) / zOpt b) + x -
          (k : ℝ) * (b - x) * (zOpt b)⁻¹ = 0 := by
        dsimp only [zOpt]; field_simp [hz_b.ne']; linarith
      linear_combination ((F' (zOpt b))⁻¹ * (k : ℝ)) * hcancel
    have hcomb : HasDerivAt Φ
        (-((k : ℝ) - 1) * Real.log (b / (b - x)) + 0 + -(k : ℝ) * Real.log (zOpt b) -
          -(k : ℝ) * Real.log (twoCoreLambda ((k : ℝ) * b))) b :=
      (((hT1.add hT2).add hT3).sub (hasDerivAt_lambda_legendre hgt2_b)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          dsimp only [Φ, Pi.add_apply, Pi.sub_apply]; rw [twoCoreRate_def]; ring)
    exact hcomb.congr_deriv (by rw [Real.log_div hl_b.ne' hz_b.ne']; ring)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope Φ hβ_hi
    (fun b hb ↦ (hΦ_deriv b hb).continuousAt.continuousWithinAt)
    (fun b hb ↦ (hΦ_deriv b ⟨hb.1.le, hb.2.le⟩).differentiableAt.differentiableWithinAt)
  have hc_Icc : c ∈ Icc β 1 := ⟨hc_mem.1.le, hc_mem.2.le⟩
  have hc_pos : 0 < c := hx0.trans (hx_hi.trans hc_mem.1)
  have hsub_c : 0 < c - x := sub_pos.mpr (hx_hi.trans hc_mem.1)
  have hz_c := hzInv_pos _ (hβ_rem c hc_Icc)
  have hratio_c : c / (c - x) < twoCoreLambda ((k : ℝ) * c) / zOpt c := by
    rw [div_lt_div_iff₀ hsub_c hz_c]
    have hmul := (lt_div_iff₀ hc_pos).mp (calc
      zOpt c < ((c - x) / c) * twoCoreLambda ((k : ℝ) * c) := hzOpt_lt c hc_Icc
      _ = ((c - x) * twoCoreLambda ((k : ℝ) * c)) / c := by ring)
    linarith
  have hlog_cmp := Real.log_lt_log (div_pos hc_pos hsub_c) hratio_c
  have hlog_xmin : Real.log (1 / (1 - x_min)) ≤ Real.log (c / (c - x)) := by
    have h1xm : 0 < 1 - x_min := by linarith
    refine Real.log_le_log (div_pos one_pos h1xm) ?_
    rw [div_le_div_iff₀ h1xm hsub_c]; nlinarith [hc_mem.2]
  have hd_ge : Real.log (1 / (1 - x_min)) ≤ deriv Φ c := by
    rw [(hΦ_deriv c hc_Icc).deriv]; nlinarith
  have hΦ1_nonpos : Φ 1 ≤ 0 := by
    have h1_Icc : (1 : ℝ) ∈ Icc β 1 := ⟨hβ_hi.le, le_rfl⟩
    have hz1_lt : zOpt 1 < cuckooRoot k := by
      have h := hzOpt_lt 1 h1_Icc
      rw [mul_one, twoCoreLambda_cuckooRoot hk, div_one] at h
      exact h.trans (mul_lt_of_lt_one_left (cuckooRoot_pos hk) (by linarith))
    exact twoCoreRate_beta_one_nonpos hk (hzInv_pos _ (hβ_rem 1 h1_Icc)) hz1_lt
      (hFzInv _ (hβ_rem 1 h1_Icc))
  rw [hc_eq, le_div_iff₀ (sub_pos.mpr hβ_hi)] at hd_ge
  refine ⟨zOpt β, hzInv_pos _ (hβ_rem β ⟨le_rfl, hβ_hi.le⟩), ?_⟩
  change Φ β ≤ _; linarith

end RateFunction

/-! ### 3. Density function and subcritical 2-core peeling parameters -/

section DensityAndPeeling

/-- Density function `d_k(ξ) = ξ / (k (1 - e^{-ξ})^{k - 1})` parametrizing the `k`-ary 2-core
branching threshold. -/
noncomputable def cuckooDensityFunc (k : ℕ) (ξ : ℝ) : ℝ :=
  ξ / ((k : ℝ) * (1 - Real.exp (-ξ)) ^ (k - 1))

/-- Definitional unfolding of `cuckooDensityFunc`. -/
theorem cuckooDensityFunc_def (k : ℕ) (ξ : ℝ) :
    cuckooDensityFunc k ξ = ξ / ((k : ℝ) * (1 - Real.exp (-ξ)) ^ (k - 1)) := by rfl

/-- Evaluation at the critical root gives `cuckooThreshold k` (`k ≥ 3`). -/
theorem cuckooDensityFunc_cuckooRoot {k : ℕ} (hk : 3 ≤ k) :
    cuckooDensityFunc k (cuckooRoot k) = cuckooThreshold k := by
  rw [cuckooDensityFunc_def, cuckooThreshold_eq_of_three_le hk]

private lemma hasDerivAt_cuckooDensityFunc {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (cuckooDensityFunc k)
      (Real.exp (-ξ) * (Real.exp ξ - 1 - ((k : ℝ) - 1) * ξ) /
        ((k : ℝ) * (1 - Real.exp (-ξ)) ^ k)) ξ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < 1 - Real.exp (-ξ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hξ))
  have hy_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-ξ)) ξ :=
    ((exp_neg_deriv ξ).const_sub 1).congr_deriv (by ring)
  have hv_d : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * (1 - Real.exp (-t)) ^ (k - 1))
      ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 - Real.exp (-ξ)) ^ (k - 1 - 1) * Real.exp (-ξ))) ξ :=
    (((hasDerivAt_pow (k - 1) (1 - Real.exp (-ξ))).comp ξ hy_d).const_mul (k : ℝ)).congr_deriv
      (by ring)
  refine ((hasDerivAt_id ξ).fun_div hv_d
    (mul_ne_zero hk_pos.ne' (pow_ne_zero (k - 1) hy_pos.ne'))).congr_deriv ?_
  dsimp only [id_eq]
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hpow1 : (1 - Real.exp (-ξ)) ^ (k - 1) =
      (1 - Real.exp (-ξ)) ^ (k - 1 - 1) * (1 - Real.exp (-ξ)) := by
    conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, pow_succ]
  have hpow2 : (1 - Real.exp (-ξ)) ^ k = (1 - Real.exp (-ξ)) ^ (k - 1) * (1 - Real.exp (-ξ)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hexp : Real.exp (-ξ) * Real.exp ξ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hk1_cast, hpow2, hpow1]
  field_simp [hk_pos.ne', hy_pos.ne', pow_ne_zero (k - 1 - 1) hy_pos.ne']
  linear_combination -hexp

/-- Strict monotonicity of `cuckooDensityFunc k` on `[k - 1, ∞)` for `k ≥ 3`. -/
theorem strictMonoOn_cuckooDensityFunc {k : ℕ} (hk : 3 ≤ k) :
    StrictMonoOn (cuckooDensityFunc k) (Ici ((k : ℝ) - 1)) := by
  have hm_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [three_le_cast hk]
  refine strictMonoOn_Ici_of_pos
    (f' := fun ξ ↦ Real.exp (-ξ) * (Real.exp ξ - 1 - ((k : ℝ) - 1) * ξ) /
      ((k : ℝ) * (1 - Real.exp (-ξ)) ^ k))
    (fun _ hξ ↦ (hasDerivAt_cuckooDensityFunc hk (lt_of_lt_of_le hm_pos hξ)).continuousAt
      |>.continuousWithinAt)
    (fun _ hξ ↦ hasDerivAt_cuckooDensityFunc hk (hm_pos.trans hξ)) (fun ξ hξ ↦ ?_)
  have hξ_pos : 0 < ξ := hm_pos.trans hξ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < 1 - Real.exp (-ξ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hξ_pos))
  refine div_pos (mul_pos (Real.exp_pos (-ξ)) ?_) (mul_pos hk_pos (pow_pos hy_pos k))
  have hsum := Real.sum_le_exp_of_nonneg hξ_pos.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  set m := (k : ℝ) - 1
  have : 1 + m / 2 + m ^ 2 / 6 - m ≤ 1 + ξ / 2 + ξ ^ 2 / 6 - m := by nlinarith [hξ]
  have : (0 : ℝ) < (m - 3 / 2) ^ 2 + 15 / 4 := by positivity
  nlinarith

private lemma peeling_drift_sign {k : ℕ} (hk : 3 ≤ k) {α₁ q : ℝ} (hα₁ : 0 < α₁) (hq : 0 < q) :
    let L := (k : ℝ) * α₁ * q ^ ((k : ℝ) / ((k : ℝ) - 1)) -
      (k : ℝ) * α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q))
    (0 < L ↔ α₁ < cuckooDensityFunc k ((k : ℝ) * α₁ * q)) ∧
    (L < 0 ↔ cuckooDensityFunc k ((k : ℝ) * α₁ * q) < α₁) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [three_le_cast hk]
  have hξ_pos : 0 < (k : ℝ) * α₁ * q := mul_pos (mul_pos hk_pos hα₁) hq
  have hy_pos : 0 < 1 - Real.exp (-(k : ℝ) * α₁ * q) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hpow_split : q ^ ((k : ℝ) / ((k : ℝ) - 1)) = q * q ^ ((k : ℝ) - 1)⁻¹ := by
    rw [show (k : ℝ) / ((k : ℝ) - 1) = 1 + ((k : ℝ) - 1)⁻¹ by field_simp [hk1_pos.ne']; ring,
      Real.rpow_add hq, Real.rpow_one]
  have hpow_inv : (q ^ ((k : ℝ) - 1)⁻¹) ^ (k - 1) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num,
      inv_mul_cancel₀ hk1_pos.ne', Real.rpow_one]
  have hd_eq : cuckooDensityFunc k ((k : ℝ) * α₁ * q) =
      α₁ * q / (1 - Real.exp (-(k : ℝ) * α₁ * q)) ^ (k - 1) := by
    rw [cuckooDensityFunc_def, show -((k : ℝ) * α₁ * q) = -(k : ℝ) * α₁ * q by ring]
    field_simp [hk_pos.ne', pow_ne_zero (k - 1) hy_pos.ne']
  have hL_eq : (k : ℝ) * α₁ * q ^ ((k : ℝ) / ((k : ℝ) - 1)) -
      (k : ℝ) * α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q)) =
      (k : ℝ) * α₁ * q * (q ^ ((k : ℝ) - 1)⁻¹ - (1 - Real.exp (-(k : ℝ) * α₁ * q))) := by
    rw [hpow_split]; ring
  have hk1_nat : k - 1 ≠ 0 := by omega
  constructor
  · rw [hL_eq, hd_eq, mul_pos_iff_of_pos_left hξ_pos, sub_pos,
      lt_div_iff₀ (pow_pos hy_pos (k - 1)), mul_lt_mul_iff_right₀ hα₁]
    refine ⟨fun h ↦ by simpa [hpow_inv] using pow_lt_pow_left₀ h hy_pos.le hk1_nat, fun h ↦ ?_⟩
    by_contra hle; push Not at hle
    have h' := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) hle (k - 1)
    rw [hpow_inv] at h'; linarith
  · rw [hL_eq, hd_eq,
      show (k : ℝ) * α₁ * q * (q ^ ((k : ℝ) - 1)⁻¹ - (1 - Real.exp (-(k : ℝ) * α₁ * q))) < 0 ↔
        q ^ ((k : ℝ) - 1)⁻¹ < 1 - Real.exp (-(k : ℝ) * α₁ * q) by
          constructor <;> intro h <;> nlinarith,
      div_lt_iff₀ (pow_pos hy_pos (k - 1)), mul_lt_mul_iff_right₀ hα₁]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [hpow_inv] using pow_lt_pow_left₀ h (Real.rpow_nonneg hq.le _) hk1_nat
    · by_contra hge; push Not at hge
      have h' := pow_le_pow_left₀ hy_pos.le hge (k - 1)
      rw [hpow_inv] at h'; linarith

/-- Extraction of subcritical 2-core peeling and density parameters for any `k ≥ 3` and
`α < cuckooThreshold k`. -/
theorem exists_subcritical_twoCore_params {k : ℕ} (hk : 3 ≤ k) {α : ℝ}
    (hα_lt : α < cuckooThreshold k) :
    ∃ ξ₀ α₁ qStar δq cPos cNeg c₀ βMin ε₀ : ℝ,
      ((k : ℝ) - 1 < ξ₀ ∧ ξ₀ < cuckooRoot k) ∧
      (α₁ = cuckooDensityFunc k ξ₀ ∧ α < α₁ ∧ α₁ < cuckooThreshold k) ∧
      (qStar = (1 - Real.exp (-ξ₀)) ^ (k - 1) ∧ 0 < qStar ∧ qStar < 1) ∧
      (0 < δq ∧ δq < qStar / 2 ∧ qStar + δq < 1) ∧
      (0 < cPos ∧ 0 < cNeg ∧ 0 < c₀ ∧ 2 / (k : ℝ) < βMin ∧ 0 < ε₀ ∧ βMin < 1 - ε₀) ∧
      (∀ q ∈ Icc (qStar + δq) 1,
        cPos ≤ (k : ℝ) * α₁ * q ^ ((k : ℝ) / ((k : ℝ) - 1)) -
          (k : ℝ) * α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q))) ∧
      ((k : ℝ) * α₁ * (qStar - δq) ^ ((k : ℝ) / ((k : ℝ) - 1)) -
          (k : ℝ) * α₁ * (qStar - δq) * (1 - Real.exp (-(k : ℝ) * α₁ * (qStar - δq))) ≤ -cNeg) ∧
      (∀ q ∈ Icc (qStar - δq) (qStar + δq),
        let v := 1 - Real.exp (-(k : ℝ) * α₁ * q) -
          (k : ℝ) * α₁ * q * Real.exp (-(k : ℝ) * α₁ * q)
        let e := α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q))
        2 * c₀ ≤ v ∧ (βMin + ε₀) * v ≤ e ∧ e ≤ (1 - 2 * ε₀) * v) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_lt := cuckooRoot_gt_sub_one hk
  have h_ev_α : ∀ᶠ ξ in 𝓝[<] (cuckooRoot k), α < cuckooDensityFunc k ξ := by
    have h : Tendsto (cuckooDensityFunc k) (𝓝[<] (cuckooRoot k)) (𝓝 (cuckooThreshold k)) := by
      rw [← cuckooDensityFunc_cuckooRoot hk]
      exact (hasDerivAt_cuckooDensityFunc hk (cuckooRoot_pos hk)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact h.eventually (Ioi_mem_nhds hα_lt)
  obtain ⟨ξ₀, hξ₀_α, hξ₀_mem⟩ := (h_ev_α.and (Ioo_mem_nhdsLT hm_lt)).exists
  have hξ₀_pos : 0 < ξ₀ := by linarith [three_le_cast hk, hξ₀_mem.1]
  set α₁ := cuckooDensityFunc k ξ₀
  have hα₁_lt : α₁ < cuckooThreshold k := by
    rw [← cuckooDensityFunc_cuckooRoot hk]
    exact strictMonoOn_cuckooDensityFunc hk hξ₀_mem.1.le hm_lt.le hξ₀_mem.2
  have hy₀_pos : 0 < 1 - Real.exp (-ξ₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hξ₀_pos))
  have hα₁_pos : 0 < α₁ := div_pos hξ₀_pos (mul_pos hk_pos (pow_pos hy₀_pos (k - 1)))
  set qStar := (1 - Real.exp (-ξ₀)) ^ (k - 1)
  have hqStar_pos : 0 < qStar := pow_pos hy₀_pos (k - 1)
  have hqStar_lt1 : qStar < 1 :=
    pow_lt_one₀ hy₀_pos.le (by linarith [Real.exp_pos (-ξ₀)]) (by omega)
  have hkaq : (k : ℝ) * α₁ * qStar = ξ₀ := by
    dsimp only [α₁, qStar]; rw [cuckooDensityFunc_def]; field_simp [hk_pos.ne', hqStar_pos.ne']
  let vFn : ℝ → ℝ := fun q ↦
    1 - Real.exp (-(k : ℝ) * α₁ * q) - (k : ℝ) * α₁ * q * Real.exp (-(k : ℝ) * α₁ * q)
  let eFn : ℝ → ℝ := fun q ↦ α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q))
  have hexp0 : Real.exp (-ξ₀) * Real.exp ξ₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hv_qStar : vFn qStar = Real.exp (-ξ₀) * (Real.exp ξ₀ - 1 - ξ₀) := by
    dsimp only [vFn]; rw [show -(k : ℝ) * α₁ * qStar = -ξ₀ by linarith [hkaq], hkaq]
    linear_combination -hexp0
  have hv_pos : 0 < vFn qStar := by
    rw [hv_qStar]; exact mul_pos (Real.exp_pos (-ξ₀)) (exp_sub_one_sub_pos hξ₀_pos)
  have he_qStar : eFn qStar = (ξ₀ / k) * (1 - Real.exp (-ξ₀)) := by
    dsimp only [eFn]
    rw [show -(k : ℝ) * α₁ * qStar = -ξ₀ by linarith [hkaq],
      show α₁ * qStar = ξ₀ / k by field_simp [hk_pos.ne']; linarith [hkaq]]
  set rStar := eFn qStar / vFn qStar
  have hratio_eq : rStar = twoCoreMean ξ₀ / k := by
    dsimp only [rStar]
    rw [he_qStar, hv_qStar, twoCoreMean_def,
      show 1 - Real.exp (-ξ₀) = Real.exp (-ξ₀) * (Real.exp ξ₀ - 1) by linear_combination -hexp0]
    field_simp [hk_pos.ne', (Real.exp_pos (-ξ₀)).ne', (exp_sub_one_sub_pos hξ₀_pos).ne']
  have hr_lo : 2 / (k : ℝ) < rStar := by
    rw [hratio_eq]; exact div_lt_div_of_pos_right (two_lt_twoCoreMean hξ₀_pos) hk_pos
  have hr_hi : rStar < 1 := by
    rw [hratio_eq, div_lt_one hk_pos, ← twoCoreMean_cuckooRoot hk]
    exact strictMonoOn_twoCoreMean hξ₀_pos (cuckooRoot_pos hk) hξ₀_mem.2
  set c₀ := vFn qStar / 4
  set ε₀ := min ((rStar - 2 / (k : ℝ)) / 4) ((1 - rStar) / 4)
  set βMin := (2 / (k : ℝ) + rStar) / 2
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hβMin_lo : 2 / (k : ℝ) < βMin := by dsimp only [βMin]; linarith
  have hβMin_add : βMin + ε₀ < rStar := by
    have := min_le_left ((rStar - 2 / (k : ℝ)) / 4) ((1 - rStar) / 4); dsimp only [βMin]; linarith
  have hr_sub : rStar < 1 - 2 * ε₀ := by
    have := min_le_right ((rStar - 2 / (k : ℝ)) / 4) ((1 - rStar) / 4); linarith
  have hv_cont : Continuous vFn := by dsimp only [vFn]; fun_prop
  have he_cont : Continuous eFn := by dsimp only [eFn]; fun_prop
  have hev_eq : eFn qStar = rStar * vFn qStar := (div_eq_iff hv_pos.ne').mp rfl
  have hnbhd1 : ∀ᶠ q in 𝓝 qStar, 2 * c₀ < vFn q :=
    hv_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds (by dsimp only [c₀]; linarith))
  have hnbhd2 : ∀ᶠ q in 𝓝 qStar, (βMin + ε₀) * vFn q < eFn q := by
    have hcont : Continuous (fun q ↦ eFn q - (βMin + ε₀) * vFn q) :=
      he_cont.sub (hv_cont.const_mul _)
    filter_upwards [hcont.continuousAt.tendsto.eventually (Ioi_mem_nhds (a := 0) (by nlinarith))]
      with q hq; linarith
  have hnbhd3 : ∀ᶠ q in 𝓝 qStar, eFn q < (1 - 2 * ε₀) * vFn q := by
    have hcont : Continuous (fun q ↦ (1 - 2 * ε₀) * vFn q - eFn q) :=
      (hv_cont.const_mul _).sub he_cont
    filter_upwards [hcont.continuousAt.tendsto.eventually (Ioi_mem_nhds (a := 0) (by nlinarith))]
      with q hq; linarith
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp (hnbhd1.and (hnbhd2.and hnbhd3))
  set δq := min (min (qStar / 4) ((1 - qStar) / 2))
    (min ((1 - ((k : ℝ) - 1) / ξ₀) * qStar / 2) (η / 2))
  have hfrac_pos : 0 < 1 - ((k : ℝ) - 1) / ξ₀ := sub_pos.mpr ((div_lt_one hξ₀_pos).mpr hξ₀_mem.1)
  have hδq_pos : 0 < δq := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by positivity) (by linarith))
  have hδq_half : δq < qStar / 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδq_one : qStar + δq < 1 := by
    have hle : δq ≤ (1 - qStar) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδq_eta : δq < η :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hδq_sub : (k : ℝ) - 1 ≤ (k : ℝ) * α₁ * (qStar - δq) := by
    have hle : δq ≤ (1 - ((k : ℝ) - 1) / ξ₀) * qStar / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h1 : ((k : ℝ) - 1) / ξ₀ * qStar ≤ qStar - δq := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hk_pos hα₁_pos).le
    rw [show (k : ℝ) * α₁ * (((k : ℝ) - 1) / ξ₀ * qStar) =
      (((k : ℝ) - 1) / ξ₀) * ((k : ℝ) * α₁ * qStar) by ring, hkaq,
      div_mul_cancel₀ _ hξ₀_pos.ne'] at h2
    exact h2
  let L : ℝ → ℝ := fun q ↦
    (k : ℝ) * α₁ * q ^ ((k : ℝ) / ((k : ℝ) - 1)) -
      (k : ℝ) * α₁ * q * (1 - Real.exp (-(k : ℝ) * α₁ * q))
  have hL_cont : ContinuousOn L (Icc (qStar + δq) 1) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun q hq ↦
      Or.inl (show q ≠ 0 by linarith [hq.1]))).sub
      ((continuous_const.mul continuous_id).mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  obtain ⟨qMin, hqMin_mem, hqMin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, hδq_one.le, le_rfl⟩ hL_cont
  have hcPos_pos : 0 < L qMin := by
    rw [(peeling_drift_sign hk hα₁_pos (by linarith [hqMin_mem.1])).1]
    have hgt : ξ₀ < (k : ℝ) * α₁ * qMin := by
      rw [← hkaq]; exact mul_lt_mul_of_pos_left (by linarith [hqMin_mem.1]) (mul_pos hk_pos hα₁_pos)
    exact strictMonoOn_cuckooDensityFunc hk hξ₀_mem.1.le (hξ₀_mem.1.le.trans hgt.le) hgt
  have hL_neg : L (qStar - δq) < 0 := by
    rw [(peeling_drift_sign hk hα₁_pos (by linarith)).2]
    have hlt : (k : ℝ) * α₁ * (qStar - δq) < ξ₀ := by
      rw [← hkaq]; exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hk_pos hα₁_pos)
    exact strictMonoOn_cuckooDensityFunc hk hδq_sub hξ₀_mem.1.le hlt
  refine ⟨ξ₀, α₁, qStar, δq, L qMin, -L (qStar - δq), c₀, βMin, ε₀,
    hξ₀_mem, ⟨rfl, hξ₀_α, hα₁_lt⟩, ⟨rfl, hqStar_pos, hqStar_lt1⟩, ⟨hδq_pos, hδq_half, hδq_one⟩,
    ⟨hcPos_pos, neg_pos.mpr hL_neg, by positivity, hβMin_lo, hε₀_pos, by linarith⟩,
    fun q hq ↦ hqMin_le hq, by linarith, fun q hq ↦ ?_⟩
  have hdist : dist q qStar < η := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2]
  obtain ⟨h1, h2, h3⟩ := hη_sub hdist
  exact ⟨h1.le, h2.le, h3.le⟩

end DensityAndPeeling

end SimpleGraph
