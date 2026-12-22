/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Stability of Interior Denjoy–Wolff Convergence for Left Iterated Function Systems

Develops left-composition iterated function systems (`Complex.leftIFS`) of holomorphic self-maps of
the open unit disc `Metric.ball (0 : ℂ) 1` and proves the Christodoulou–Short stability theorem
for interior Denjoy–Wolff fixed points under standard Lean axioms, using hyperbolic geometry and
the generalized Schwarz lemma rather than normal families:

1. **Left iterated function systems (`Complex.leftIFS`)**:
   definition (`leftIFS`, `leftIFS_def`, `leftIFS_zero`, `leftIFS_succ`), invariance and
   holomorphicity (`leftIFS_mapsTo`, `leftIFS_differentiableOn`), tail-splitting and block
   composition identities (`leftIFS_add`, `leftIFS_split`, `leftIFS_split_range`,
   `leftIFS_block_comp`), constant-sequence specialization (`leftIFS_const`), and Möbius
   conjugation equivariance (`leftIFS_conj_mobiusInvolution`).
2. **Christodoulou–Short stability theorem
   (`Complex.tendstoLocallyUniformlyOn_leftIFS_of_fixedPt_of_not_isEllipticAut`)**:
   if `F n → f` locally uniformly on `Metric.ball (0 : ℂ) 1` where `f` and all `F n` are
   holomorphic self-maps of `ball 0 1`, `f` fixes `z₀ ∈ ball 0 1`, and `¬ IsEllipticAut f`, then
   `leftIFS F` converges locally uniformly on `ball 0 1` to the constant `z₀`.
3. **Positive and negative sharpness witnesses**:
   explicit rational/linear contraction sequence `F n z = (1 / 2 + 1 / (n + 4)) * z` converging
   to `z ↦ z / 2` (`tendstoLocallyUniformlyOn_leftIFS_witness`), and the elliptic automorphism
   `id` illustrating failure of constant-limit convergence when `IsEllipticAut f` holds
   (`not_tendstoLocallyUniformlyOn_leftIFS_id`).

## References

* Argyrios Christodoulou, *A note on the boundary dynamics of holomorphic iterated function
  systems*, arXiv:2507.16358 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Section 1: Left Iterated Function Systems -/

section LeftIFS

/-- Left-composition iterated function system (outer/backward composition):
`leftIFS f 0 = f 0` and `leftIFS f (n + 1) = f (n + 1) ∘ leftIFS f n`. -/
def leftIFS (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ :=
  Nat.rec (f 0) (fun n g ↦ f (n + 1) ∘ g)

/-- Defining formula for `Complex.leftIFS`. -/
theorem leftIFS_def (f : ℕ → ℂ → ℂ) :
    leftIFS f = Nat.rec (f 0) (fun n g ↦ f (n + 1) ∘ g) := by rfl

/-- Base step of `Complex.leftIFS`. -/
@[simp, grind =]
theorem leftIFS_zero (f : ℕ → ℂ → ℂ) : leftIFS f 0 = f 0 := by rfl

/-- Inductive step of `Complex.leftIFS`. -/
@[simp, grind =]
theorem leftIFS_succ (f : ℕ → ℂ → ℂ) (n : ℕ) :
    leftIFS f (n + 1) = f (n + 1) ∘ leftIFS f n := by rfl

/-- Forward invariance of a set `s` under `leftIFS f n` when every map `f k` maps `s` into `s`. -/
theorem leftIFS_mapsTo {f : ℕ → ℂ → ℂ} {s : Set ℂ} (hmaps : ∀ n, MapsTo (f n) s s) (n : ℕ) :
    MapsTo (leftIFS f n) s s := by
  induction n with
  | zero => exact hmaps 0
  | succ n ih => exact (hmaps (n + 1)).comp ih

/-- Holomorphicity of `leftIFS f n` on `s` when every `f k` is holomorphic on `s` and maps `s`
into `s`. -/
theorem leftIFS_differentiableOn {f : ℕ → ℂ → ℂ} {s : Set ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) s) (hmaps : ∀ n, MapsTo (f n) s s) (n : ℕ) :
    DifferentiableOn ℂ (leftIFS f n) s := by
  induction n with
  | zero => exact hdiff 0
  | succ n ih => exact (hdiff (n + 1)).comp ih (leftIFS_mapsTo hmaps n)

/-- Additive splitting identity for `Complex.leftIFS`. -/
theorem leftIFS_add (f : ℕ → ℂ → ℂ) (k r : ℕ) (z : ℂ) :
    leftIFS f (k + 1 + r) z = leftIFS (fun j ↦ f (j + (k + 1))) r (leftIFS f k z) := by
  induction r with
  | zero => simp [leftIFS_zero, leftIFS_succ]
  | succ r ih =>
      rw [← add_assoc, leftIFS_succ, leftIFS_succ]
      simp only [Function.comp_apply, ih, show k + 1 + r + 1 = r + 1 + (k + 1) by omega]

/-- Tail-splitting identity for `Complex.leftIFS`: for `m ≥ k + 1`,
`leftIFS f m z = leftIFS (fun j ↦ f (j + (k + 1))) (m - (k + 1)) (leftIFS f k z)`. -/
theorem leftIFS_split (f : ℕ → ℂ → ℂ) {k m : ℕ} (hm : k + 1 ≤ m) (z : ℂ) :
    leftIFS f m z = leftIFS (fun j ↦ f (j + (k + 1))) (m - (k + 1)) (leftIFS f k z) := by
  have heq : m = k + 1 + (m - (k + 1)) := by omega
  conv_lhs => rw [heq]
  exact leftIFS_add f k (m - (k + 1)) z

/-- Range-splitting block-composition identity for `Complex.leftIFS`: for `a ≤ b` and `b + 1 ≤ m`,
composing `f a` through `f m` splits at `b` into the initial block `f a` through `f b` followed
by the tail block `f (b + 1)` through `f m`. -/
theorem leftIFS_split_range (f : ℕ → ℂ → ℂ) {a b m : ℕ} (hab : a ≤ b) (hbm : b + 1 ≤ m)
    (z : ℂ) :
    leftIFS (fun j ↦ f (j + a)) (m - a) z =
      leftIFS (fun j ↦ f (j + (b + 1))) (m - (b + 1))
        (leftIFS (fun j ↦ f (j + a)) (b - a) z) := by
  have h := leftIFS_split (fun j ↦ f (j + a)) (k := b - a) (m := m - a) (by omega) z
  have h1 : ∀ j, f (j + (b - a + 1) + a) = f (j + (b + 1)) := fun j ↦ by
    congr 1; omega
  simpa only [h1, show m - a - (b - a + 1) = m - (b + 1) by omega] using h

/-- General block-composition identity: grouping `f` along any strictly increasing index sequence
`b : ℕ → ℕ` with `b 0 = 0` into block maps
`k ↦ leftIFS (fun j ↦ f (j + b k)) (b (k + 1) - b k - 1)` recovers `leftIFS f (b (n + 1) - 1)`
at every step `n`. -/
theorem leftIFS_block_comp (f : ℕ → ℂ → ℂ) {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_mono : StrictMono b) (n : ℕ) (z : ℂ) :
    leftIFS (fun k ↦ leftIFS (fun j ↦ f (j + b k)) (b (k + 1) - b k - 1)) n z =
      leftIFS f (b (n + 1) - 1) z := by
  induction n with
  | zero => simp [hb0]
  | succ n ih =>
      have hk : b (n + 1) - 1 + 1 ≤ b (n + 2) - 1 := by
        have h1 : b 0 < b (n + 1) := hb_mono (Nat.succ_pos n)
        have h2 : b (n + 1) < b (n + 2) := hb_mono (Nat.lt_succ_self (n + 1))
        omega
      have hs := leftIFS_split f hk z
      have h1 : ∀ j, f (j + (b (n + 1) - 1 + 1)) = f (j + b (n + 1)) := fun j ↦ by
        have : b 0 < b (n + 1) := hb_mono (Nat.succ_pos n)
        congr 1; omega
      have h2 : b (n + 2) - 1 - (b (n + 1) - 1 + 1) = b (n + 2) - b (n + 1) - 1 := by
        have : b 0 < b (n + 1) := hb_mono (Nat.succ_pos n)
        have : b (n + 1) < b (n + 2) := hb_mono (Nat.lt_succ_self (n + 1))
        omega
      rw [leftIFS_succ, Function.comp_apply, ih, hs]
      simp only [h1, h2]

/-- Constant-sequence specialization: for `n ↦ g`, `leftIFS (fun _ ↦ g) n` coincides with the
classical iterate `g^[n + 1]`. -/
theorem leftIFS_const (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    leftIFS (fun _ ↦ g) n z = g^[n + 1] z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [leftIFS_succ, Function.comp_apply, ih, ← Function.iterate_succ_apply' g (n + 1)]

/-- Möbius conjugation equivariance of `Complex.leftIFS` on `Metric.ball (0 : ℂ) 1`: if
`z₀ ∈ ball 0 1` and every `F n` maps `ball 0 1` into itself, then `leftIFS` of the
`mobiusInvolution z₀` conjugates equals the `mobiusInvolution z₀` conjugate of `leftIFS F` on
`ball 0 1`. -/
theorem leftIFS_conj_mobiusInvolution {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {F : ℕ → ℂ → ℂ} (hF_maps : ∀ n, MapsTo (F n) (ball 0 1) (ball 0 1)) (n : ℕ) :
    EqOn (leftIFS (fun k ↦ mobiusInvolution z₀ ∘ F k ∘ mobiusInvolution z₀) n)
      (mobiusInvolution z₀ ∘ leftIFS F n ∘ mobiusInvolution z₀) (ball (0 : ℂ) 1) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  intro z hz
  have hψz : mobiusInvolution z₀ z ∈ ball (0 : ℂ) 1 := mapsTo_mobiusInvolution_ball hz₀ hz
  induction n with
  | zero => rfl
  | succ n ih =>
      have hmem : leftIFS F n (mobiusInvolution z₀ z) ∈ ball (0 : ℂ) 1 :=
        leftIFS_mapsTo hF_maps n hψz
      rw [leftIFS_succ, Function.comp_apply, ih]
      simp only [Function.comp_apply,
        mobiusInvolution_involutive hz₀_lt (mem_ball_zero_iff.mp hmem).le]
      rfl

end LeftIFS

/-! ### Section 2: Christodoulou–Short Stability Theorem -/

section Stability

private lemma leftIFS_hyperbolicDist_le {g : ℕ → ℂ → ℂ}
    (hg_maps : ∀ k, MapsTo (g k) (ball 0 1) (ball 0 1)) {R δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ k, ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (g k w) 0 ≤ max R (TauCeti.hyperbolicDist w 0 - δ)) :
    ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (leftIFS g k y) 0 ≤
        max R (TauCeti.hyperbolicDist y 0 - ((k : ℝ) + 1) * δ) := fun k y hy ↦ by
  induction k with
  | zero => simpa using hstep 0 y hy
  | succ k ih =>
      rw [leftIFS_succ, Function.comp_apply]
      have h1 := hstep (k + 1) (leftIFS g k y) (leftIFS_mapsTo hg_maps k hy)
      refine h1.trans (max_le (le_max_left _ _) ?_)
      have h2 := sub_le_sub_right ih δ
      rw [← max_sub_sub_right] at h2
      refine h2.trans (max_le ((sub_le_self R hδ.le).trans (le_max_left _ _)) ?_)
      refine le_trans ?_ (le_max_right R _)
      push_cast
      linarith

private lemma tendstoLocallyUniformlyOn_leftIFS_zero_of_fixedPt_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) (hnot : ¬ IsEllipticAut f) {F : ℕ → ℂ → ℂ}
    (hF_diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hF_maps : ∀ n, MapsTo (F n) (ball 0 1) (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) :
    TendstoLocallyUniformlyOn (leftIFS F) (fun _ ↦ (0 : ℂ)) atTop (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hderiv_le : ‖deriv f 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hf
      (fun _ hw ↦ hf0.symm ▸ ball_subset_closedBall (hmaps hw)) one_pos
  have hderiv_lt : ‖deriv f 0‖ < 1 := hderiv_le.lt_of_ne fun heq ↦
    hnot ((isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hf hmaps).mpr ⟨0, h0, hf0, heq⟩)
  have hnotrot : ∀ c : ℂ, ‖c‖ = 1 → ¬ EqOn f (fun z ↦ c * z) (ball 0 1) := fun c hc heq ↦ by
    have hd : HasDerivAt f c 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) heq)
    rw [← hd.deriv] at hc
    linarith
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_cpt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ h ↦ h.elim
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_eps : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let θ : ℝ := ‖deriv f 0‖
  have hθ0 : 0 ≤ θ := norm_nonneg _
  let r₁ : ℝ := r * (r + θ) / (1 + r * θ)
  have hr₁_pos : 0 < r₁ := div_pos (mul_pos hr0 (by linarith)) (by positivity)
  have hr₁_lt : r₁ < r := by
    rw [div_lt_iff₀ (by positivity)]
    have : 0 < r * (1 - r) * (1 - θ) :=
      mul_pos (mul_pos hr0 (sub_pos.mpr hr1)) (sub_pos.mpr hderiv_lt)
    nlinarith
  have hf_ball : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ r₁ := fun z hz ↦ by
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
    have hbd := norm_le_mul_div_of_mapsTo_ball_zero hf hmaps hf0 hnotrot hz_ball
    refine hbd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 0 ≤ (r - ‖z‖) * (r + ‖z‖ + θ * (1 + r * ‖z‖)) :=
      mul_nonneg (sub_nonneg.mpr hzr) (by positivity)
    linarith
  let r₂ : ℝ := (r₁ + r) / 2
  let η : ℝ := (r - r₁) / 2
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have hr₂_lt : r₂ < r := by dsimp only [r₂]; linarith
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let R : ℝ := Real.artanh r
  let R₂ : ℝ := Real.artanh r₂
  let δ : ℝ := R - R₂
  have hR_pos : 0 < R := Real.artanh_pos ⟨hr0, hr1⟩
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.artanh_lt_artanh (by linarith) hr1 hr₂_lt)
  have hF_unif : TendstoUniformlyOn F f atTop (closedBall (0 : ℂ) r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv _
      (closedBall_subset_ball hr1) (isCompact_closedBall 0 r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hF_unif η hη_pos)
  have hclose : ∀ n ≥ N, ∀ u ∈ closedBall (0 : ℂ) r,
      TauCeti.hyperbolicDist (F n u) 0 ≤ R - δ := fun n hn u hu ↦ by
    have hdist : ‖F n u - f u‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hN n hn u hu
    have hFn_le : ‖F n u‖ ≤ r₂ := by
      have htri : ‖F n u‖ ≤ ‖f u‖ + ‖F n u - f u‖ := norm_le_norm_add_norm_sub' _ _
      have hfu := hf_ball u hu
      dsimp only [r₂, η] at hdist ⊢
      linarith
    rw [TauCeti.hyperbolicDist_zero_right, show R - δ = Real.artanh r₂ by dsimp only [δ, R₂]; ring]
    exact Real.artanh_le_artanh (by linarith [norm_nonneg (F n u)]) (hr₂_lt.trans hr1) hFn_le
  have hstep : ∀ n ≥ N, ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (F n w) 0 ≤ max R (TauCeti.hyperbolicDist w 0 - δ) :=
    fun n hn w hw ↦ by
      by_cases hwr : ‖w‖ ≤ r
      · exact (hclose n hn w (mem_closedBall_zero_iff.mpr hwr)).trans
          ((sub_le_self R hδ_pos.le).trans (le_max_left _ _))
      · push Not at hwr
        have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        let t : ℝ := r / ‖w‖
        let u : ℂ := (t : ℂ) * w
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hr0.le (norm_nonneg w), (div_le_one (hr0.trans hwr)).mpr hwr.le⟩
        have hu_norm : ‖u‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact div_mul_cancel₀ r (hr0.trans hwr).ne'
        have hu_cl : u ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr hu_norm.le
        have hu_ball : u ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hu_cl
        have hgeo := TauCeti.hyperbolicDist_zero_add_hyperbolicDist_ofReal_mul hw_lt ht
        change TauCeti.hyperbolicDist 0 u + TauCeti.hyperbolicDist u w =
          TauCeti.hyperbolicDist 0 w at hgeo
        have h0u : TauCeti.hyperbolicDist 0 u = R := by
          rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, hu_norm]
        have htri := TauCeti.hyperbolicDist_triangle (hF_maps n hw) h0 (hF_maps n hu_ball)
        have hsp := TauCeti.hyperbolicDist_map_le (hF_diff n) (hF_maps n) hw hu_ball
        have hcu := hclose n hn u hu_cl
        rw [TauCeti.hyperbolicDist_comm w u] at hsp
        rw [TauCeti.hyperbolicDist_comm 0 w] at hgeo
        have hle : TauCeti.hyperbolicDist (F n w) 0 ≤ TauCeti.hyperbolicDist w 0 - δ := by
          linarith
        exact hle.trans (le_max_right _ _)
  let S : Set ℂ := leftIFS F N '' K
  have hS_cpt : IsCompact S := hK_cpt.image_of_continuousOn
    (((leftIFS_differentiableOn hF_diff hF_maps N).continuousOn).mono hK_sub)
  have hS_ne : S.Nonempty := hKne.image _
  have hS_sub : S ⊆ ball (0 : ℂ) 1 :=
    image_subset_iff.mpr fun _ hz ↦ leftIFS_mapsTo hF_maps N (hK_sub hz)
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuous_norm.continuousOn
  have hy₀_lt : ‖y₀‖ < 1 := mem_ball_zero_iff.mp (hS_sub hy₀_mem)
  let M : ℝ := Real.artanh ‖y₀‖
  have hM_bound : ∀ z ∈ K, TauCeti.hyperbolicDist (leftIFS F N z) 0 ≤ M := fun z hz ↦ by
    rw [TauCeti.hyperbolicDist_zero_right]
    exact Real.artanh_le_artanh (by linarith [norm_nonneg (leftIFS F N z)]) hy₀_lt
      (hy₀_max (mem_image_of_mem _ hz))
  let k₀ : ℕ := Nat.ceil (M / δ)
  refine eventually_atTop.mpr ⟨N + 1 + k₀, fun m hm z hz ↦ ?_⟩
  have hsplit := leftIFS_split F (k := N) (m := m) (by omega) z
  let g : ℕ → ℂ → ℂ := fun j ↦ F (j + (N + 1))
  have hg_maps : ∀ j, MapsTo (g j) (ball 0 1) (ball 0 1) := fun j ↦ hF_maps (j + (N + 1))
  have hg_step : ∀ j, ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (g j w) 0 ≤ max R (TauCeti.hyperbolicDist w 0 - δ) := fun j w hw ↦
    hstep (j + (N + 1)) (by omega) w hw
  have hiter := leftIFS_hyperbolicDist_le hg_maps hδ_pos hg_step (m - (N + 1))
    (leftIFS F N z) (leftIFS_mapsTo hF_maps N (hK_sub hz))
  rw [← hsplit] at hiter
  have hk_ge : M / δ ≤ ((m - (N + 1) : ℕ) : ℝ) := by
    refine (Nat.le_ceil (M / δ)).trans ?_
    exact_mod_cast (by omega : k₀ ≤ m - (N + 1))
  have hk_mul : M ≤ ((m - (N + 1) : ℕ) : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hk_ge
  have hdist_le_R : TauCeti.hyperbolicDist (leftIFS F m z) 0 ≤ R := by
    refine hiter.trans (max_le le_rfl ?_)
    have hMz := hM_bound z hz
    linarith
  have hnorm_le : ‖leftIFS F m z‖ ≤ r := by
    have hm_ball : leftIFS F m z ∈ ball (0 : ℂ) 1 := leftIFS_mapsTo hF_maps m (hK_sub hz)
    have htanh := (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (mem_ball_zero_iff.mp hm_ball) R).mp hdist_le_R
    rwa [Real.tanh_artanh ⟨by linarith, hr1⟩] at htanh
  rw [dist_zero_left]
  exact hnorm_le.trans_lt hr_eps

/-- **Christodoulou–Short Stability Theorem** for interior Denjoy–Wolff fixed points:
if `f` and each `F n` are holomorphic self-maps of `Metric.ball (0 : ℂ) 1`, `f` fixes
`z₀ ∈ ball 0 1`, `f` is not an elliptic automorphism of `ball 0 1`, and `F n → f` locally
uniformly on `ball 0 1`, then the left-composition iterates `leftIFS F` converge locally uniformly
on `ball 0 1` to the constant function `z₀`. -/
theorem tendstoLocallyUniformlyOn_leftIFS_of_fixedPt_of_not_isEllipticAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfz₀ : f z₀ = z₀) (hnot : ¬ IsEllipticAut f)
    {F : ℕ → ℂ → ℂ} (hF_diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hF_maps : ∀ n, MapsTo (F n) (ball 0 1) (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) :
    TendstoLocallyUniformlyOn (leftIFS F) (fun _ ↦ z₀) atTop (ball 0 1) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let ψ₀ : ℂ → ℂ := mobiusInvolution z₀
  have hψ_diff : DifferentiableOn ℂ ψ₀ (ball 0 1) := differentiableOn_mobiusInvolution hz₀_lt
  have hψ_maps : MapsTo ψ₀ (ball 0 1) (ball 0 1) := mapsTo_mobiusInvolution_ball hz₀
  have hψ_inv : ∀ w ∈ ball (0 : ℂ) 1, ψ₀ (ψ₀ w) = w := fun w hw ↦
    mobiusInvolution_involutive hz₀_lt (mem_ball_zero_iff.mp hw).le
  let g : ℂ → ℂ := ψ₀ ∘ f ∘ ψ₀
  let G : ℕ → ℂ → ℂ := fun n ↦ ψ₀ ∘ F n ∘ ψ₀
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    hψ_diff.comp (hf.comp hψ_diff hψ_maps) (hmaps.comp hψ_maps)
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := hψ_maps.comp (hmaps.comp hψ_maps)
  have hg0 : g 0 = 0 := by
    simp [g, ψ₀, hfz₀]
  have hg_not : ¬ IsEllipticAut g := fun hg_ell ↦ by
    have hψ_bij : BijOn ψ₀ (ball 0 1) (ball 0 1) :=
      ⟨hψ_maps,
        fun x hx y hy hxy ↦ by simpa [hψ_inv x hx, hψ_inv y hy] using congrArg ψ₀ hxy,
        fun y hy ↦ ⟨ψ₀ y, hψ_maps hy, hψ_inv y hy⟩⟩
    have hbij_comp : BijOn (ψ₀ ∘ g ∘ ψ₀) (ball 0 1) (ball 0 1) :=
      hψ_bij.comp ((isEllipticAut_iff.mp hg_ell).2.1.comp hψ_bij)
    have hbij_f : BijOn f (ball 0 1) (ball 0 1) := hbij_comp.congr fun z hz ↦ by
      simp only [g, Function.comp_apply, hψ_inv z hz, hψ_inv (f z) (hmaps hz)]
    exact hnot (isEllipticAut_iff.mpr ⟨hf, hbij_f, z₀, hz₀, hfz₀⟩)
  have hG_diff : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1) := fun n ↦
    hψ_diff.comp ((hF_diff n).comp hψ_diff hψ_maps) ((hF_maps n).comp hψ_maps)
  have hG_maps : ∀ n, MapsTo (G n) (ball 0 1) (ball 0 1) := fun n ↦
    hψ_maps.comp ((hF_maps n).comp hψ_maps)
  have hψ_ucont : UniformContinuousOn ψ₀ (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (continuousOn_mobiusInvolution_closedBall hz₀_lt)
  have hG_conv : TendstoLocallyUniformlyOn G g atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_cpt
    have hK₁_cpt : IsCompact (ψ₀ '' K) :=
      hK_cpt.image_of_continuousOn (hψ_diff.continuousOn.mono hK_sub)
    have hK₁_sub : ψ₀ '' K ⊆ ball (0 : ℂ) 1 :=
      image_subset_iff.mpr fun _ hz ↦ hψ_maps (hK_sub hz)
    have hF_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv _
      hK₁_sub hK₁_cpt
    rw [Metric.tendstoUniformlyOn_iff] at hF_unif ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hψ_ucont ε hε
    filter_upwards [hF_unif δ hδ_pos] with n hn z hz
    have hFz_cl : F n (ψ₀ z) ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (hF_maps n (hψ_maps (hK_sub hz)))
    have hfz_cl : f (ψ₀ z) ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (hmaps (hψ_maps (hK_sub hz)))
    exact hδ_spec (f (ψ₀ z)) hfz_cl (F n (ψ₀ z)) hFz_cl (hn (ψ₀ z) (mem_image_of_mem _ hz))
  have hG_lim := tendstoLocallyUniformlyOn_leftIFS_zero_of_fixedPt_zero hg_diff hg_maps hg0 hg_not
    hG_diff hG_maps hG_conv
  have hψ0_cont : ContinuousAt ψ₀ 0 :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_cpt
  have hK₁_cpt : IsCompact (ψ₀ '' K) :=
    hK_cpt.image_of_continuousOn (hψ_diff.continuousOn.mono hK_sub)
  have hK₁_sub : ψ₀ '' K ⊆ ball (0 : ℂ) 1 :=
    image_subset_iff.mpr fun _ hz ↦ hψ_maps (hK_sub hz)
  have hG_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG_lim _
    hK₁_sub hK₁_cpt
  rw [Metric.tendstoUniformlyOn_iff] at hG_unif ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hψ0_cont ε hε
  filter_upwards [hG_unif δ hδ_pos] with n hn z hz
  have hF_eq : leftIFS F n z = ψ₀ (leftIFS G n (ψ₀ z)) := by
    have h1 : ψ₀ (leftIFS G n (ψ₀ z)) = ψ₀ (ψ₀ (leftIFS F n (ψ₀ (ψ₀ z)))) := by
      rw [leftIFS_conj_mobiusInvolution hz₀ hF_maps n (hψ_maps (hK_sub hz))]
      rfl
    rw [h1, hψ_inv z (hK_sub hz), hψ_inv (leftIFS F n z) (leftIFS_mapsTo hF_maps n (hK_sub hz))]
  rw [hF_eq, show z₀ = ψ₀ 0 by simp [ψ₀], dist_comm]
  exact hδ_spec (by simpa [dist_comm] using hn (ψ₀ z) (mem_image_of_mem _ hz))

end Stability

/-! ### Section 3: Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive witness for
`Complex.tendstoLocallyUniformlyOn_leftIFS_of_fixedPt_of_not_isEllipticAut`:
the contracting affine maps `F n z = (1 / 2 + 1 / (n + 4)) * z` converge locally uniformly on
`Metric.ball (0 : ℂ) 1` to `z ↦ z / 2`, and `leftIFS F` converges locally uniformly on
`ball 0 1` to `0`. -/
theorem tendstoLocallyUniformlyOn_leftIFS_witness :
    TendstoLocallyUniformlyOn
      (leftIFS (fun n z ↦ (1 / 2 + 1 / ((n : ℂ) + 4)) * z))
      (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1) := by
  let f : ℂ → ℂ := fun z ↦ z / 2
  let F : ℕ → ℂ → ℂ := fun n z ↦ (1 / 2 + 1 / ((n : ℂ) + 4)) * z
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := differentiableOn_id.div_const 2
  have hf_maps : MapsTo f (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    simpa [f, norm_div] using by linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hf_not : ¬ IsEllipticAut f := fun hell ↦ by
    obtain ⟨w, _, _, hderiv⟩ :=
      (isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hf_diff hf_maps).mp hell
    have hd : HasDerivAt f (1 / 2 : ℂ) w := by
      simpa [f] using (hasDerivAt_id w).div_const (2 : ℂ)
    rw [hd.deriv] at hderiv
    norm_num at hderiv
  have hF_diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1) := fun n ↦
    differentiableOn_id.const_mul _
  have hF_maps : ∀ n, MapsTo (F n) (ball 0 1) (ball 0 1) := fun n z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have hcoeff : ((1 / 2 + 1 / ((n : ℝ) + 4) : ℝ) : ℂ) = 1 / 2 + 1 / ((n : ℂ) + 4) := by
      push_cast; ring
    have hcnorm : ‖(1 / 2 + 1 / ((n : ℂ) + 4))‖ = 1 / 2 + 1 / ((n : ℝ) + 4) := by
      rw [← hcoeff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : 1 / 2 + 1 / ((n : ℝ) + 4) ≤ 3 / 4 := by
      have : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    rw [show F n z = (1 / 2 + 1 / ((n : ℂ) + 4)) * z from rfl, norm_mul, hcnorm]
    nlinarith [norm_nonneg z]
  have hconv : TendstoLocallyUniformlyOn F f atTop (ball 0 1) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub : f z - F n z = -(1 / ((n : ℂ) + 4)) * z := by
      dsimp only [f, F]; ring
    have hnorm : dist (f z) (F n z) = 1 / ((n : ℝ) + 4) * ‖z‖ := by
      rw [dist_eq_norm, hsub, norm_mul, norm_neg, norm_div, norm_one]
      have hcast : (((n : ℝ) + 4 : ℝ) : ℂ) = (n : ℂ) + 4 := by push_cast; ring
      rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    have hle1 : 1 / ((n : ℝ) + 4) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 4))
    have hle2 : 1 / ((n : ℝ) + 4) * ‖z‖ ≤ 1 / ((n : ℝ) + 4) :=
      mul_le_of_le_one_right (by positivity) hz_lt.le
    rw [hnorm]
    exact hle2.trans_lt (hle1.trans_lt hN)
  exact tendstoLocallyUniformlyOn_leftIFS_of_fixedPt_of_not_isEllipticAut hf_diff hf_maps
    (mem_ball_self one_pos) hf0 hf_not hF_diff hF_maps hconv

/-- Negative sharpness witness: when the limit `f = id` is an elliptic automorphism
(`Complex.isEllipticAut_id`), the constant sequence `F n = id` converges locally uniformly to `id`
fixing `0`, yet `leftIFS F n (1 / 2) = 1 / 2` does not converge to `0` and `leftIFS F` does not
converge locally uniformly to any constant function on `Metric.ball (0 : ℂ) 1`. -/
theorem not_tendstoLocallyUniformlyOn_leftIFS_id :
    IsEllipticAut id ∧
    TendstoLocallyUniformlyOn (fun _ : ℕ ↦ (id : ℂ → ℂ)) id atTop (ball (0 : ℂ) 1) ∧
    ¬ Tendsto (fun n ↦ leftIFS (fun _ : ℕ ↦ (id : ℂ → ℂ)) n (1 / 2)) atTop (𝓝 0) ∧
    ∀ c : ℂ, ¬ TendstoLocallyUniformlyOn (leftIFS (fun _ : ℕ ↦ (id : ℂ → ℂ)))
      (fun _ ↦ c) atTop (ball (0 : ℂ) 1) := by
  have hconst : ∀ n (z : ℂ), leftIFS (fun _ : ℕ ↦ (id : ℂ → ℂ)) n z = z := fun n z ↦ by
    rw [leftIFS_const]; simp
  have hlim_half : ¬ Tendsto (fun n ↦ leftIFS (fun _ : ℕ ↦ (id : ℂ → ℂ)) n (1 / 2))
      atTop (𝓝 0) := fun h ↦ by
    have h1 := tendsto_nhds_unique (h.congr fun n ↦ hconst n (1 / 2))
      (tendsto_const_nhds (x := (1 / 2 : ℂ)))
    norm_num at h1
  have hconv_id : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ (id : ℂ → ℂ)) id atTop (ball 0 1) :=
    TendstoUniformlyOn.tendstoLocallyUniformlyOn <|
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ _ ↦ by
        simpa using hε⟩
  refine ⟨isEllipticAut_id, hconv_id, hlim_half, fun c hc ↦ ?_⟩
  have hc0 : c = 0 := tendsto_nhds_unique (hc.tendsto_at (mem_ball_self one_pos))
    (tendsto_const_nhds.congr fun n ↦ (hconst n 0).symm)
  have hc_half : c = 1 / 2 := tendsto_nhds_unique
    (hc.tendsto_at (by rw [mem_ball_zero_iff]; norm_num))
    (tendsto_const_nhds.congr fun n ↦ (hconst n (1 / 2)).symm)
  rw [hc0] at hc_half
  norm_num at hc_half

end Witnesses

end Complex
