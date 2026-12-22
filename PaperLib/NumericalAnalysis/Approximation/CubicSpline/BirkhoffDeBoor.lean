module

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.HolladayMinimumCurvature
public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Clamped
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.HermiteBasis
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Birkhoff--de Boor (1964) Cubic Spline Derivative and Uniform Error Bounds
Mesh ratio `meshRatio`, factor `3 * M * (1 + M) ^ 2`, uniform-mesh Rolle recursion, clamped eq.
(27) & eq. (29) `O(h^4)` bounds, `IsNaturalCubicSpline` bridge & `O(h^4)` bound, and witnesses.

## References

* J. S. C. Prentice, *Enhancing the accuracy of the Taylor polynomial by determining the
  remainder term*, arXiv:2302.09216 (2023) (source licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory Set Topology
open scoped Polynomial
namespace NumericalAnalysis

/-! ### 1. Mesh Ratio and Birkhoff--de Boor Factor -/
section MeshRatio
/-- Global mesh ratio `max_i h_i / min_i h_i` of a nonempty finite family of step sizes `h`. -/
@[expose] noncomputable def meshRatio {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h / Finset.univ.inf' Finset.univ_nonempty h

theorem meshRatio_def {ι : Type*} [Fintype ι] [Nonempty ι] : (meshRatio : (ι → ℝ) → ℝ) = fun h ↦
    Finset.univ.sup' Finset.univ_nonempty h / Finset.univ.inf' Finset.univ_nonempty h := rfl

@[simp] theorem meshRatio_apply {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℝ) : meshRatio h =
    Finset.univ.sup' Finset.univ_nonempty h / Finset.univ.inf' Finset.univ_nonempty h := rfl

private lemma pos_inf'_of_forall_pos {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → ℝ}
    (hh : ∀ i : ι, 0 < h i) : 0 < Finset.univ.inf' Finset.univ_nonempty h :=
  let ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h; hi₀ ▸ hh i₀

/-- On a uniform mesh `h _ = c` with `c ≠ 0`, `meshRatio h = 1`. -/
theorem meshRatio_uniform_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hu : ∀ i : ι, h i = c) : meshRatio h = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [meshRatio_apply, le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hu i).le)
    ((hu i₀).symm.le.trans (Finset.le_sup' h (by simp))), le_antisymm ((Finset.inf'_le h
    (by simp)).trans (hu i₀).le) (Finset.le_inf' _ _ fun i _ ↦ (hu i).ge), div_self hc]

/-- For strictly positive step sizes `h`, `1 ≤ meshRatio h`. -/
theorem one_le_meshRatio {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → ℝ}
    (hh : ∀ i : ι, 0 < h i) : 1 ≤ meshRatio h := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [meshRatio_apply, one_le_div (pos_inf'_of_forall_pos hh)]
  exact (Finset.inf'_le h (Finset.mem_univ i₀)).trans (Finset.le_sup' h (Finset.mem_univ i₀))

/-- The maximum step size is bounded by `meshRatio h * h i` for every index `i`. -/
theorem max_step_le_meshRatio_mul {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → ℝ}
    (hh : ∀ j : ι, 0 < h j) (i : ι) :
    Finset.univ.sup' Finset.univ_nonempty h ≤ meshRatio h * h i := by
  have hmin := pos_inf'_of_forall_pos hh
  rw [← div_mul_cancel₀ (Finset.univ.sup' Finset.univ_nonempty h) hmin.ne', ← meshRatio_apply]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le h (Finset.mem_univ i))
    (div_pos ((hh i).trans_le (Finset.le_sup' h (Finset.mem_univ i))) hmin).le

/-- Birkhoff--de Boor (1964, eq. (27)) third-derivative factor `3 * M * (1 + M) ^ 2`. -/
@[expose] def birkhoffDeBoorThirdDerivFactor (M : ℝ) : ℝ := 3 * M * (1 + M) ^ 2

theorem birkhoffDeBoorThirdDerivFactor_def :
    birkhoffDeBoorThirdDerivFactor = fun M : ℝ ↦ 3 * M * (1 + M) ^ 2 := rfl

@[simp] theorem birkhoffDeBoorThirdDerivFactor_apply (M : ℝ) :
    birkhoffDeBoorThirdDerivFactor M = 3 * M * (1 + M) ^ 2 := rfl

theorem birkhoffDeBoorThirdDerivFactor_one : birkhoffDeBoorThirdDerivFactor 1 = 12 := by norm_num

theorem one_add_sq_div_two_le_birkhoffDeBoorThirdDerivFactor {M : ℝ} (hM : 1 ≤ M) :
    1 + M ^ 2 / 2 ≤ birkhoffDeBoorThirdDerivFactor M := by
  rw [birkhoffDeBoorThirdDerivFactor_apply]; nlinarith [sq_nonneg (M - 1)]
end MeshRatio

/-! ### 2. Uniform-Mesh Three-Step Rolle Derivative Recursion -/
section UniformRecursion
private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} {n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) {k : ℕ} (hk : k < n) {z : ℝ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := by
  have h1 := hf.hasDerivAt_iteratedDerivWithin (mod_cast hk) (hU.mem_nhds hz)
  rw [iteratedDerivWithin_of_isOpen hU hz] at h1
  exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz)
    fun _ hy ↦ (iteratedDerivWithin_of_isOpen hU hy).symm)

private lemma continuousOn_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {U S : Set ℝ} {n : ℕ}
    (hU : IsOpen U) (hSU : S ⊆ U) (hf : ContDiffOn ℝ n f U) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (iteratedDeriv k f) S :=
  ((hf.continuousOn_iteratedDerivWithin (mod_cast hk) hU.uniqueDiffOn).congr
    fun _ hz ↦ (iteratedDerivWithin_of_isOpen hU hz).symm).mono hSU

private lemma abs_sub_le_of_hasDerivAt_on_Ioo {g g' : ℝ → ℝ} {u v C : ℝ}
    (hc : ContinuousOn g (Icc u v)) (hd : ∀ z ∈ Ioo u v, HasDerivAt g (g' z) z)
    (hb : ∀ z ∈ Ioo u v, |g' z| ≤ C) {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    |g x - g y| ≤ C * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  obtain ⟨c, hc', hs⟩ := exists_hasDerivAt_eq_slope g g' hlt (hc.mono (Icc_subset_Icc hx.1 hy.2))
    fun z hz ↦ hd z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
  rw [abs_sub_comm, show g y - g x = g' c * (y - x) by
    rw [hs, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')], abs_mul, abs_of_pos (sub_pos.mpr hlt),
    show |x - y| = y - x by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]]
  exact mul_le_mul_of_nonneg_right (hb c ⟨hx.1.trans_lt hc'.1, hc'.2.trans_le hy.2⟩)
    (sub_pos.mpr hlt).le

private lemma abs_le_of_hasDerivAt_vanish {g g' : ℝ → ℝ} {u v C L : ℝ}
    (hc : ContinuousOn g (Icc u v)) (hd : ∀ z ∈ Ioo u v, HasDerivAt g (g' z) z)
    (hb : ∀ z ∈ Ioo u v, |g' z| ≤ C) {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (hy0 : g y = 0) (hxy : |x - y| ≤ L) (hC : 0 ≤ C) : |g x| ≤ C * L := by
  simpa [hy0] using (abs_sub_le_of_hasDerivAt_on_Ioo hc hd hb hx hy).trans
    (mul_le_mul_of_nonneg_left hxy hC)

/-- **Birkhoff--de Boor uniform-mesh Rolle recursion** on `x_k = a + k * h` (`n ≥ 2`, `h > 0`). -/
theorem birkhoffDeBoor_uniform_recursion {n : ℕ} (hn : 2 ≤ n) {a h B₃ : ℝ} (hh : 0 < h)
    {e : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a (a + n * h) ⊆ U)
    (he : ContDiffOn ℝ 2 e U) (he_knots : ∀ k : Fin (n + 1), e (a + (k : ℝ) * h) = 0)
    (he3_diff : ∀ i : Fin n, DifferentiableOn ℝ (iteratedDeriv 2 e)
      (Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)))
    (he3_bound : ∀ i : Fin n, ∀ z ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
      |iteratedDeriv 3 e z| ≤ B₃) {t : ℝ} (ht : t ∈ Icc a (a + n * h)) :
    |iteratedDeriv 2 e t| ≤ 3 * B₃ * h ∧ |deriv e t| ≤ 2 * (3 * B₃ * h) * h ∧
      |e t| ≤ 6 * B₃ * h ^ 3 := by
  have hB₃ : 0 ≤ B₃ := (abs_nonneg _).trans (he3_bound ⟨0, by omega⟩ (a + h / 2) (by
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]; constructor <;> linarith))
  let x (k : ℕ) := a + (k : ℝ) * h; let I := Icc a (a + n * h); let D2 := iteratedDeriv 2 e
  obtain ⟨j, hj⟩ := exists_panel_mem_Icc (by omega : 1 ≤ n) (fun k : Fin (n + 1) ↦ x k)
    (by simpa [x] using ht)
  let i : ℕ := if j.val + 1 < n then j.val else n - 2
  have ⟨hi_b, hj_ge, hj_le⟩ : i + 2 ≤ n ∧ i ≤ j.val ∧ j.val ≤ i + 1 := by
      dsimp [i]; split_ifs <;> omega
  have hx_mono : Monotone x := fun _ _ h ↦ by dsimp [x]; gcongr
  have hx_lt (k) : x k < x (k + 1) := by dsimp [x]; push_cast; linarith
  have hlen (k) : x (k + 1) - x k = h := by dsimp [x]; push_cast; ring
  have hxk (k) (hk : k ≤ n) : e (x k) = 0 := by simpa [x] using he_knots ⟨k, by omega⟩
  have hsub_c (k) (hk : k < n) : Icc (x k) (x (k + 1)) ⊆ I := Icc_subset_Icc
    (by simpa [x] using hx_mono (Nat.zero_le k)) (by simpa [x] using hx_mono (by omega : k + 1 ≤ n))
  have hcd (k) (hk : k ≤ 2) := continuousOn_iteratedDeriv_of_contDiffOn hU hsub he hk
  have he0_c : ContinuousOn e I := by simpa [iteratedDeriv_zero] using hcd 0 (by omega)
  have he1_c : ContinuousOn (deriv e) I := by simpa [iteratedDeriv_one] using hcd 1 (by omega)
  have he1_hd (z) (hz : z ∈ I) : HasDerivAt e (deriv e z) z := by
    simpa using hasDerivAt_iteratedDeriv_of_contDiffOn hU he (n := 2) (k := 0) (by omega) (hsub hz)
  have he2_hd (z) (hz : z ∈ I) : HasDerivAt (deriv e) (D2 z) z := by
    simpa [D2, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffOn hU he (n := 2) (k := 1) (by omega) (hsub hz)
  have hrolle1 (k) (hk : k < n) : ∃ ξ ∈ Ioo (x k) (x (k + 1)), deriv e ξ = 0 :=
    exists_hasDerivAt_eq_zero (hx_lt k) (he0_c.mono (hsub_c k hk)) ((hxk k hk.le).trans
      (hxk (k + 1) hk).symm) fun z hz ↦ he1_hd z (hsub_c k hk (Ioo_subset_Icc_self hz))
  obtain ⟨ξ₁, hξ₁, hd₁⟩ := hrolle1 i (by omega); obtain ⟨ξ₂, hξ₂, hd₂⟩ := hrolle1 (i + 1) (by omega)
  have hI_blk : Icc (x i) (x (i + 2)) ⊆ I := Icc_subset_Icc (hsub_c i (by omega)
    (left_mem_Icc.mpr (hx_lt i).le)).1 (hsub_c (i + 1) (by omega) (right_mem_Icc.mpr
    (hx_lt (i + 1)).le)).2
  have hI_ξ : Icc ξ₁ ξ₂ ⊆ Icc (x i) (x (i + 2)) := Icc_subset_Icc hξ₁.1.le hξ₂.2.le
  obtain ⟨η, hη, hd2_η⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1)
    (he1_c.mono (hI_ξ.trans hI_blk)) (hd₁.trans hd₂.symm)
    fun z hz ↦ he2_hd z (hI_blk (hI_ξ (Ioo_subset_Icc_self hz)))
  have hcell_b (k) (hk : k < n) {u v : ℝ} (hu : u ∈ Icc (x k) (x (k + 1)))
      (hv : v ∈ Icc (x k) (x (k + 1))) : |D2 u - D2 v| ≤ B₃ * h := by
    have hIoo : Ioo (x k) (x (k + 1)) = Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) := by
      simp [x, Nat.cast_add]
    exact (abs_sub_le_of_hasDerivAt_on_Ioo ((hcd 2 le_rfl).mono (hsub_c k hk)) (fun z hz ↦
      (((he3_diff ⟨k, hk⟩ z (hIoo ▸ hz)).differentiableAt (isOpen_Ioo.mem_nhds
        (hIoo ▸ hz))).hasDerivAt).congr_deriv (congrFun (iteratedDeriv_succ (n := 2)).symm z))
      (fun z hz ↦ he3_bound ⟨k, hk⟩ z (hIoo ▸ hz)) hu hv).trans (mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1, hlen k], by linarith [hv.2, hu.1, hlen k]⟩)
        hB₃)
  have hd2_bd (z) (hz : z ∈ Icc (x i) (x (i + 2))) : |D2 z| ≤ 3 * B₃ * h := by
    have hmid (w) (hw : w ∈ Icc (x i) (x (i + 2))) : |D2 w - D2 (x (i + 1))| ≤ B₃ * h :=
      (le_total w (x (i + 1))).elim
        (fun hL ↦ hcell_b i (by omega) ⟨hw.1, hL⟩ (right_mem_Icc.mpr (hx_lt i).le))
        (fun hR ↦ hcell_b (i + 1) (by omega) ⟨hR, hw.2⟩ (left_mem_Icc.mpr (hx_lt (i + 1)).le))
    have hmid_η : |D2 (x (i + 1)) - D2 η| ≤ B₃ * h := by
      rw [abs_sub_comm]; exact hmid η (hI_ξ (Ioo_subset_Icc_self hη))
    have h2 : |D2 z - D2 η| ≤ 2 * B₃ * h :=
      (abs_sub_le _ (D2 (x (i + 1))) _).trans ((add_le_add (hmid z hz) hmid_η).trans_eq (by ring))
    rw [hd2_η, sub_zero] at h2; exact h2.trans (by nlinarith)
  have hj_blk := Icc_subset_Icc (hx_mono hj_ge) (hx_mono (by omega : j.val + 1 ≤ i + 2))
  have ht_j : t ∈ Icc (x j.val) (x (j.val + 1)) := by
      simpa [Fin.val_castSucc, Fin.val_succ] using hj
  obtain ⟨ξ, hξ, hd_ξ⟩ := hrolle1 j.val j.isLt
  have hd1_bd (z) (hz : z ∈ Icc (x j.val) (x (j.val + 1))) : |deriv e z| ≤ 2 * (3 * B₃ * h) * h :=
    (abs_le_of_hasDerivAt_vanish (L := h) (he1_c.mono (hsub_c j.val j.isLt)) (fun w hw ↦ he2_hd w
      (hsub_c j.val j.isLt (Ioo_subset_Icc_self hw))) (fun w hw ↦ hd2_bd w (hj_blk
      (Ioo_subset_Icc_self hw))) hz (Ioo_subset_Icc_self hξ) hd_ξ (abs_sub_le_iff.mpr
      ⟨by linarith [hz.2, hξ.1, hlen j.val], by linarith [hξ.2, hz.1, hlen j.val]⟩)
      (by positivity)).trans (by nlinarith [mul_nonneg hB₃ hh.le])
  have ht_d0 : |e t| ≤ 6 * B₃ * h ^ 3 := (abs_le_of_hasDerivAt_vanish (L := h) (he0_c.mono
    (hsub_c j.val j.isLt)) (fun w hw ↦ he1_hd w (hsub_c j.val j.isLt (Ioo_subset_Icc_self hw)))
        (fun w hw ↦
    hd1_bd w (Ioo_subset_Icc_self hw)) ht_j (left_mem_Icc.mpr (hx_lt j.val).le)
        (hxk j.val j.isLt.le)
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht_j.1)]; linarith [ht_j.2, hlen j.val])
    (by positivity)).trans_eq (by ring)
  exact ⟨hd2_bd t (hj_blk ht_j), hd1_bd t ht_j, ht_d0⟩
end UniformRecursion

/-! ### 3. Third-Derivative Error Bounds for Hermite Panels and Clamped Cubic Splines -/
section ClampedThirdDeriv
private lemma panel_sub_Icc {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (i : Fin N) :
    Icc (x i.castSucc) (x i.succ) ⊆ Icc (x 0) (x (Fin.last N)) :=
  Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))

private lemma uniform_knot_ends {N : ℕ} {a h : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) : x 0 = a ∧ x (Fin.last N) = a + N * h :=
  ⟨by simp [hx 0], by simp [hx _]⟩

private lemma uniform_knot_step {N : ℕ} {a h : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) (j : Fin N) :
    x j.succ - x j.castSucc = h := by
  rw [hx j.succ, hx j.castSucc]; simp [Fin.val_succ, Fin.val_castSucc]; ring

private lemma derivWithin_Icc_eq_deriv {f : ℝ → ℝ} {U : Set ℝ} {a b z : ℝ} (hab : a < b)
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U) (hz : z ∈ Icc a b) :
    derivWithin f (Icc a b) z = deriv f z :=
  ((hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt
    (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab z hz)

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {U : Set ℝ} {a b z : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    {k : ℕ} (hk : k ≤ 4) (hz : z ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) z = iteratedDeriv k f z :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf.contDiffAt (hU.mem_nhds (hsub hz))).of_le (mod_cast hk)) hz

private lemma abs_hermite_right_residual_le' {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) :
    |3 * (f b - f a) / (b - a) - 2 * deriv f a - deriv f b -
        (b - a) / 2 * iteratedDeriv 2 f a| ≤ M₄ / 24 * (b - a) ^ 3 := by
  have hM₄' : ∀ z ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf le_rfl hz]; exact hM₄ z hz
  have h := _root_.CubicSpline.abs_panel_peano_right_le le_rfl hab le_rfl (hf.mono hsub) hM₄'
  dsimp only at h
  rw [derivWithin_Icc_eq_deriv hab hU hsub hf (left_mem_Icc.mpr hab.le),
    derivWithin_Icc_eq_deriv hab hU hsub hf (right_mem_Icc.mpr hab.le),
    iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf (by omega)
      (left_mem_Icc.mpr hab.le)] at h
  simpa [mul_div_assoc', sub_right_comm] using h

private lemma abs_hermite_left_residual_le' {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) :
    |3 * (f b - f a) / (b - a) - deriv f a - 2 * deriv f b +
        (b - a) / 2 * iteratedDeriv 2 f b| ≤ M₄ / 24 * (b - a) ^ 3 := by
  have hM₄' : ∀ z ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf le_rfl hz]; exact hM₄ z hz
  have h := _root_.CubicSpline.abs_panel_peano_left_le le_rfl hab le_rfl (hf.mono hsub) hM₄'
  dsimp only at h
  rw [derivWithin_Icc_eq_deriv hab hU hsub hf (left_mem_Icc.mpr hab.le),
    derivWithin_Icc_eq_deriv hab hU hsub hf (right_mem_Icc.mpr hab.le),
    iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf (by omega)
      (right_mem_Icc.mpr hab.le)] at h
  simpa [mul_div_assoc'] using h

private lemma extendSlopes_splineSlopes_eq_splineDerivs {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) (k : Fin (m + 2)) :
    extendSlopes df₀ dfN (splineSlopes x y df₀ dfN) k =
      _root_.CubicSpline.splineDerivs x y df₀ dfN k := by
  let I := Icc (x 0) (x (Fin.last (m + 1)))
  have hx0N : x 0 < x (Fin.last (m + 1)) := hx (Fin.lt_def.mpr (by simp))
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hx0N
  have hkI : x k ∈ I := ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
  have hcd := _root_.CubicSpline.contDiff_two_clampedSpline hx y df₀ dfN
  have hs : IsClampedCubicSplineOn x y df₀ dfN (_root_.CubicSpline.clampedSpline x y df₀ dfN) := by
    refine ⟨hcd.contDiffOn, ?_, _root_.CubicSpline.clampedSpline_apply_knot hx y df₀ dfN, ?_, ?_⟩
    · intro r
      refine ⟨PaperLib.CubicSpline.panelHermitePoly x y
          (_root_.CubicSpline.splineDerivs x y df₀ dfN) r, ?_, fun t ht ↦ ?_⟩
      · rw [PaperLib.CubicSpline.panelHermitePoly_def]
        exact PaperLib.CubicSpline.natDegree_hermitePoly_le ..
      · exact _root_.CubicSpline.clampedSpline_eq_eval_panelHermitePoly hx y df₀ dfN r ht
    · have h0 := (hcd.differentiable (by norm_num) (x 0)).hasDerivAt
      rw [_root_.CubicSpline.deriv_clampedSpline_zero hx y df₀ dfN] at h0
      exact h0.hasDerivWithinAt
    · have hN := (hcd.differentiable (by norm_num) (x (Fin.last (m + 1)))).hasDerivAt
      rw [_root_.CubicSpline.deriv_clampedSpline_last hx y df₀ dfN] at hN
      exact hN.hasDerivWithinAt
  have heq := eqOn_of_isClampedCubicSplineOn (by omega : 1 ≤ m + 1) hx hs
  have h1 : HasDerivWithinAt (_root_.CubicSpline.clampedSpline x y df₀ dfN)
      (_root_.CubicSpline.splineDerivs x y df₀ dfN k) I (x k) := by
    have hd := (hcd.differentiable (by norm_num) (x k)).hasDerivAt
    rw [_root_.CubicSpline.deriv_clampedSpline_apply_knot hx y df₀ dfN k] at hd
    exact hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt (clampedCubicSpline x y df₀ dfN)
      (extendSlopes df₀ dfN (splineSlopes x y df₀ dfN) k) I (x k) := by
    rw [clampedCubicSpline_def]
    exact (hasDerivAt_piecewiseCubicHermite_node (by omega : 1 ≤ m + 1) hx y _
      k).hasDerivWithinAt
  exact (h2.derivWithin (huniq (x k) hkI)).symm.trans
    ((derivWithin_congr heq (heq hkI)).symm.trans (h1.derivWithin (huniq (x k) hkI)))

private lemma abs_deriv_sub_splineSlopes_le' {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h) (k : Fin (N + 1)) :
    |deriv f (x k) - extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last N)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N)))) k| ≤
      M₄ / 24 * h ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hx0N : x 0 < x (Fin.last (m + 1)) := hx (Fin.lt_def.mpr (by simp))
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ (x 0) (left_mem_Icc.mpr hx0N.le))
  have hL : ∀ z ∈ Icc (x 0) (x (Fin.last (m + 1))),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last (m + 1)))) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hx0N hU hsub hf le_rfl hz]; exact hM₄ z hz
  have hbd := _root_.CubicSpline.abs_splineDerivs_sub_derivWithin_le hx (hf.mono hsub) hL k
  have hkI : ∀ j : Fin (m + 2), x j ∈ Icc (x 0) (x (Fin.last (m + 1))) := fun j ↦
    ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩
  dsimp only at hbd
  rw [derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI 0),
    derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI (Fin.last (m + 1))),
    derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI k),
    ← extendSlopes_splineSlopes_eq_splineDerivs hx (fun j ↦ f (x j)) (deriv f (x 0))
      (deriv f (x (Fin.last (m + 1)))) k,
    abs_sub_comm] at hbd
  have hmax : _root_.CubicSpline.maxSplineStep x ≤ h :=
    _root_.CubicSpline.maxSplineStep_le_iff.mpr fun j ↦ by
      rw [_root_.CubicSpline.splineStep_def]; exact hh j
  exact hbd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (_root_.CubicSpline.maxSplineStep_nonneg hx) hmax 3)
    (div_nonneg hM₄_nn (by norm_num)))

/-- Single-panel third-derivative bound `|f'''(t) - H'''(t)| ≤ M₄ * (b - a)` on `(a, b)`. -/
theorem abs_iteratedDeriv_three_sub_hermiteCubicPanel_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) {t : ℝ} (ht : t ∈ Ioo a b) :
    |iteratedDeriv 3 f t -
        iteratedDeriv 3 (hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b)) t| ≤
      M₄ * (b - a) := by
  let P := hermiteCubicPanelPoly a b (f a) (f b) (deriv f a) (deriv f b)
  let H := hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b); let g := fun z ↦ f z - H z
  have hH : ContDiff ℝ 4 H := (contDiff_hermiteCubicPanel ..).of_le (by simp)
  have hg : ContDiffOn ℝ 4 g U := hf.sub hH.contDiffOn
  have hf_at (z) (hz : z ∈ Icc a b) := hf.contDiffAt (hU.mem_nhds (hsub hz))
  have hrolle (k) (hk : k < 4) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v)
      (h0 : iteratedDeriv k g u = 0) (h1 : iteratedDeriv k g v = 0) :
      ∃ c ∈ Ioo u v, iteratedDeriv (k + 1) g c = 0 := exists_hasDerivAt_eq_zero huv
    (continuousOn_iteratedDeriv_of_contDiffOn hU ((Icc_subset_Icc hu.1 hv.2).trans hsub) hg hk.le)
    (h0.trans h1.symm) fun z hz ↦ hasDerivAt_iteratedDeriv_of_contDiffOn hU hg hk
      (hsub ((Icc_subset_Icc hu.1 hv.2) (Ioo_subset_Icc_self hz)))
  have hg1 (z) (hz : z ∈ Icc a b) : iteratedDeriv 1 g z = deriv f z - deriv H z := by
    dsimp [g]; rw [iteratedDeriv_fun_sub ((hf_at z hz).of_le (mod_cast (by omega : 1 ≤ 4)))
      (hH.contDiffAt.of_le (mod_cast (by omega : 1 ≤ 4))), iteratedDeriv_one, iteratedDeriv_one]
  obtain ⟨c, hc, hgc⟩ := hrolle 0 (by omega) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    hab (by simp [g, H]) (by simp [g, H, hermiteCubicPanel_right hab.ne])
  obtain ⟨d₁, hd₁, hgd₁⟩ := hrolle 1 (by omega) (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hc)
    hc.1 (by rw [hg1 a (left_mem_Icc.mpr hab.le), deriv_hermiteCubicPanel_left hab.ne,
      sub_self]) hgc
  obtain ⟨d₂, hd₂, hgd₂⟩ := hrolle 1 (by omega) (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr hab.le)
    hc.2 hgc (by rw [hg1 b (right_mem_Icc.mpr hab.le), deriv_hermiteCubicPanel_right hab.ne,
      sub_self])
  obtain ⟨ξ, hξ, hgξ⟩ := hrolle 2 (by omega) ⟨hd₁.1.le, hd₁.2.le.trans hc.2.le⟩
    ⟨hc.1.le.trans hd₂.1.le, hd₂.2.le⟩ (hd₁.2.trans hd₂.1) hgd₁ hgd₂
  have hξ_mem : ξ ∈ Icc a b := ⟨(hd₁.1.trans hξ.1).le, (hξ.2.trans hd₂.2).le⟩
  have hH4 (z : ℝ) : iteratedDeriv 4 H z = 0 := by
    rw [show H = fun u ↦ P.eval u from funext fun u ↦ hermiteCubicPanel_def ..]
    have hpoly : ∀ (n : ℕ) (Q : ℝ[X]) (w : ℝ),
        iteratedDeriv n (fun u ↦ Q.eval u) w = (Polynomial.derivative^[n] Q).eval w := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro Q w
        rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih Q.derivative]
        exact congrArg (fun g ↦ iteratedDeriv n g w) (funext fun u ↦ (Q.hasDerivAt u).deriv)
    rw [hpoly, Polynomial.iterate_derivative_eq_zero
      ((natDegree_hermiteCubicPanelPoly_le ..).trans_lt (by norm_num : 3 < 4))]; simp
  change |iteratedDeriv 3 f t - iteratedDeriv 3 H t| ≤ _
  rw [show iteratedDeriv 3 f t - iteratedDeriv 3 H t = iteratedDeriv 3 g t from
    (iteratedDeriv_fun_sub ((hf_at t (Ioo_subset_Icc_self ht)).of_le (mod_cast (by omega : 3 ≤ 4)))
      (hH.contDiffAt.of_le (mod_cast (by omega : 3 ≤ 4)))).symm]
  exact abs_le_of_hasDerivAt_vanish (L := b - a)
    (continuousOn_iteratedDeriv_of_contDiffOn hU hsub hg (n := 4) (k := 3) (by omega))
    (fun z hz ↦ hasDerivAt_iteratedDeriv_of_contDiffOn hU hg (n := 4) (k := 3) (by omega)
      (hsub (Ioo_subset_Icc_self hz))) (fun z hz ↦ by
      have h4 := iteratedDeriv_fun_sub (hf_at z (Ioo_subset_Icc_self hz)) hH.contDiffAt
      change |iteratedDeriv 4 (fun u ↦ f u - H u) z| ≤ M₄
      rw [h4, hH4 z, sub_zero]; exact hM₄ z (Ioo_subset_Icc_self hz)) (Ioo_subset_Icc_self ht)
    hξ_mem hgξ (abs_sub_le_iff.mpr ⟨by linarith [ht.2, hξ_mem.1], by linarith [hξ_mem.2, ht.1]⟩)
    ((abs_nonneg _).trans (hM₄ a (left_mem_Icc.mpr hab.le)))

private lemma iteratedDeriv_three_hermiteCubicPanel {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ t : ℝ) : iteratedDeriv 3 (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) t =
      (12 * (y₀ - y₁) / (x₁ - x₀) + 6 * (m₀ + m₁)) / (x₁ - x₀) ^ 2 := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  let c₃ := (2 * (y₀ - y₁) / (x₁ - x₀) + m₀ + m₁) / (x₁ - x₀) ^ 2
  let c₂ := (3 * (y₁ - y₀) / (x₁ - x₀) - 2 * m₀ - m₁) / (x₁ - x₀); let d u := u - x₀
  let q : ℝ → ℝ := fun u ↦ c₃ * d u ^ 3 + c₂ * d u ^ 2 + m₀ * d u + y₀
  have hdu (u) : HasDerivAt d 1 u := (hasDerivAt_id u).sub_const x₀
  have hq : hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ = q := by
    ext u; simp only [hermiteCubicPanel_def, hermiteCubicPanelPoly_def, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, q, d, c₃, c₂]; field_simp [hne]; ring
  have hd1 : deriv q = fun u ↦ 3 * c₃ * d u ^ 2 + 2 * c₂ * d u + m₀ := funext fun u ↦
    (((((hdu u).pow 3).const_mul c₃).add (((hdu u).pow 2).const_mul c₂)).add ((hdu u).const_mul m₀)
      |>.add_const y₀).congr_deriv (by ring) |>.deriv
  have hd2 : deriv (deriv q) = fun u ↦ 6 * c₃ * d u + 2 * c₂ := funext fun u ↦ by
    rw [hd1]; exact (((((hdu u).pow 2).const_mul (3 * c₃)).add
      ((hdu u).const_mul (2 * c₂))).add_const m₀).congr_deriv (by ring) |>.deriv
  have hd3 : deriv (deriv (deriv q)) t = 6 * c₃ := by
    rw [hd2]; exact (((hdu t).const_mul (6 * c₃)).add_const (2 * c₂)).congr_deriv (by simp) |>.deriv
  rw [hq, show (3 : ℕ) = 1 + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
    iteratedDeriv_one, hd3]; dsimp only [c₃]; field_simp [hne]; ring

private lemma abs_iteratedDeriv_three_sub_hermitePanel_of_slopes_le
    {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ E m₀ m₁ : ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ 4 f U) (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄)
    (hm₀ : |deriv f a - m₀| ≤ E) (hm₁ : |deriv f b - m₁| ≤ E) {t : ℝ} (ht : t ∈ Ioo a b) :
    |iteratedDeriv 3 f t - iteratedDeriv 3 (hermiteCubicPanel a b (f a) (f b) m₀ m₁) t| ≤
      M₄ * (b - a) + 12 * E / (b - a) ^ 2 := by
  let Hf := hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b)
  let Hs := hermiteCubicPanel a b (f a) (f b) m₀ m₁
  have h2 : |iteratedDeriv 3 Hf t - iteratedDeriv 3 Hs t| ≤ 12 * E / (b - a) ^ 2 := by
    rw [show iteratedDeriv 3 Hf t - iteratedDeriv 3 Hs t = 6 * ((deriv f a - m₀) +
        (deriv f b - m₁)) / (b - a) ^ 2 by
      dsimp [Hf, Hs]; rw [iteratedDeriv_three_hermiteCubicPanel hab.ne,
        iteratedDeriv_three_hermiteCubicPanel hab.ne]; field_simp [(sub_pos.mpr hab).ne']; ring]
    rw [abs_div, abs_of_pos (sq_pos_of_pos (sub_pos.mpr hab)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hsum := (abs_add_le (deriv f a - m₀) (deriv f b - m₁)).trans (add_le_add hm₀ hm₁)
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  calc |iteratedDeriv 3 f t - iteratedDeriv 3 Hs t| = |(iteratedDeriv 3 f t - iteratedDeriv 3 Hf t)
      + (iteratedDeriv 3 Hf t - iteratedDeriv 3 Hs t)| := by ring_nf
    _ ≤ M₄ * (b - a) + 12 * E / (b - a) ^ 2 := (abs_add_le _ _).trans
        (add_le_add (abs_iteratedDeriv_three_sub_hermiteCubicPanel_le hab hU hsub hf hM₄ ht) h2)

/-- Sharper Birkhoff--de Boor third-derivative bound `(1 + M ^ 2 / 2) * M₄ * h_max`. -/
theorem abs_iteratedDeriv_three_sub_clampedCubicSpline_sharp_le {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) {f s : ℝ → ℝ} {U : Set ℝ} {M₄ : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hs : IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s) :
    let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    ∀ i : Fin N, ∀ t ∈ Ioo (x i.castSucc) (x i.succ),
      |iteratedDeriv 3 f t - iteratedDeriv 3 s t| ≤
        (1 + (meshRatio (fun j : Fin N ↦ x j.succ - x j.castSucc)) ^ 2 / 2) * M₄ *
          (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ x j.succ - x j.castSucc)) := by
  intro _ i t ht; let hVec : Fin N → ℝ := fun j ↦ x j.succ - x j.castSucc
  let M := meshRatio hVec; let hMax := Finset.univ.sup' Finset.univ_nonempty hVec
  have hh_pos (j : Fin N) : 0 < hVec j := sub_pos.mpr (hx j.castSucc_lt_succ)
  have hh_le (j : Fin N) : hVec j ≤ hMax := Finset.le_sup' hVec (Finset.mem_univ j)
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans
    (hM₄ (x 0) (left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))))
  let m_s := extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last N)))
    (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))))
  have hs_eq : EqOn s (hermiteCubicPanel (x i.castSucc) (x i.succ) (f (x i.castSucc))
      (f (x i.succ)) (m_s i.castSucc) (m_s i.succ)) (Icc (x i.castSucc) (x i.succ)) := fun u hu ↦
    by rw [eqOn_of_isClampedCubicSplineOn hN hx hs (panel_sub_Icc hx i hu), clampedCubicSpline_def]
       exact piecewiseCubicHermite_eq_panel hN hx (f ∘ x) m_s i hu
  rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
    fun _ hz ↦ hs_eq (Ioo_subset_Icc_self hz)).iteratedDeriv_eq 3]
  have hbase := abs_iteratedDeriv_three_sub_hermitePanel_of_slopes_le (hx i.castSucc_lt_succ)
    hU ((panel_sub_Icc hx i).trans hsub) hf (fun z hz ↦ hM₄ z (panel_sub_Icc hx i hz))
    (abs_deriv_sub_splineSlopes_le' hN hx hU hsub hf hM₄ hh_le i.castSucc)
    (abs_deriv_sub_splineSlopes_le' hN hx hU hsub hf hM₄ hh_le i.succ) ht
  have hmax_pos : 0 < hMax := (hh_pos i).trans_le (hh_le i)
  have hterm1 : M₄ * hVec i ≤ M₄ * hMax := mul_le_mul_of_nonneg_left (hh_le i) hM₄_nn
  have hratio_sq : (hMax / hVec i) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (div_pos hmax_pos
    (hh_pos i)).le ((div_le_iff₀ (hh_pos i)).mpr (max_step_le_meshRatio_mul hh_pos i)) 2
  have hterm2 : 12 * (M₄ / 24 * hMax ^ 3) / hVec i ^ 2 ≤ (M ^ 2 / 2) * M₄ * hMax := by
    rw [show 12 * (M₄ / 24 * hMax ^ 3) / hVec i ^ 2 = ((hMax / hVec i) ^ 2 / 2) * M₄ * hMax by
      field_simp [(hh_pos i).ne']; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hratio_sq (by norm_num)) hM₄_nn) hmax_pos.le
  change |iteratedDeriv 3 f t - _| ≤ (1 + M ^ 2 / 2) * M₄ * hMax; linarith

/-- **Birkhoff--de Boor (1964, eq. (27))**: third-derivative error bound for clamped splines. -/
theorem abs_iteratedDeriv_three_sub_clampedCubicSpline_le {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) {f s : ℝ → ℝ} {U : Set ℝ} {M₄ : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hs : IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s) :
    let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    ∀ i : Fin N, ∀ t ∈ Ioo (x i.castSucc) (x i.succ),
      |iteratedDeriv 3 f t - iteratedDeriv 3 s t| ≤ birkhoffDeBoorThirdDerivFactor
        (meshRatio (fun j : Fin N ↦ x j.succ - x j.castSucc)) * M₄ *
          (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ x j.succ - x j.castSucc)) := by
  intro _ i t ht; let hVec : Fin N → ℝ := fun j ↦ x j.succ - x j.castSucc
  have hh_pos (j : Fin N) : 0 < hVec j := sub_pos.mpr (hx j.castSucc_lt_succ)
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans
    (hM₄ (x 0) (left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))))
  exact (abs_iteratedDeriv_three_sub_clampedCubicSpline_sharp_le hN hx hU hsub hf hM₄ hs i t
    ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (one_add_sq_div_two_le_birkhoffDeBoorThirdDerivFactor (one_le_meshRatio hh_pos)) hM₄_nn)
      ((hh_pos i).le.trans (Finset.le_sup' hVec (Finset.mem_univ i))))

private lemma strictMono_of_uniform_knots {N : ℕ} {a h : ℝ} (hh : 0 < h)
    {x : Fin (N + 1) → ℝ} (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) :
    StrictMono x := fun i j hij ↦ by
  rw [hx i, hx j]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij); nlinarith

/-- Uniform-grid third-derivative error bound for clamped cubic splines (`2 ≤ N`, `0 < h`). -/
theorem abs_iteratedDeriv_three_sub_clampedCubicSpline_uniform_le {N : ℕ} (hN : 2 ≤ N)
    {a h M₄ : ℝ} (hh : 0 < h) {x : Fin (N + 1) → ℝ}
    (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) {f s : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Icc a (a + N * h) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a (a + N * h), |iteratedDeriv 4 f z| ≤ M₄)
    (hs : IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s)
    (i : Fin N) {t : ℝ} (ht : t ∈ Ioo (x i.castSucc) (x i.succ)) :
    |iteratedDeriv 3 f t - iteratedDeriv 3 s t| ≤ (3 / 2 : ℝ) * M₄ * h ∧
      |iteratedDeriv 3 f t - iteratedDeriv 3 s t| ≤ 12 * M₄ * h := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩; have ⟨hx0, hxN⟩ := uniform_knot_ends hx
  have hsharp := abs_iteratedDeriv_three_sub_clampedCubicSpline_sharp_le (by omega : 1 ≤ N)
    (strictMono_of_uniform_knots hh hx) hU (by simpa [hx0, hxN] using hsub) hf
    (by simpa [hx0, hxN] using hM₄) hs i t ht; have hstep := uniform_knot_step hx
  have hmax_eq : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ x j.succ - x j.castSucc) =
      h := le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hstep j).le) ((hstep i).symm.le.trans
    (Finset.le_sup' (fun j : Fin N ↦ x j.succ - x j.castSucc) (Finset.mem_univ i)))
  rw [meshRatio_uniform_eq_one hh.ne' hstep, hmax_eq] at hsharp
  have h1 : |iteratedDeriv 3 f t - iteratedDeriv 3 s t| ≤ (3 / 2 : ℝ) * M₄ * h := by linarith
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans
    (hM₄ a (left_mem_Icc.mpr (by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])))
  exact ⟨h1, h1.trans (by nlinarith [mul_nonneg hM₄_nn hh.le])⟩

private lemma abs_sub_clamped_uniform_of_slope_bound {N : ℕ} (hN : 2 ≤ N)
    {a h M₄ m₀ mN : ℝ} (hh : 0 < h) {x : Fin (N + 1) → ℝ}
    (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) {f s : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Icc a (a + N * h) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a (a + N * h), |iteratedDeriv 4 f z| ≤ M₄)
    (hs : IsClampedCubicSplineOn x (f ∘ x) m₀ mN s)
    (hm_err : ∀ k : Fin (N + 1), |deriv f (x k) - extendSlopes m₀ mN
      (splineSlopes x (f ∘ x) m₀ mN) k| ≤ M₄ / 24 * h ^ 3)
    {t : ℝ} (ht : t ∈ Icc a (a + N * h)) : |f t - s t| ≤ 72 * M₄ * h ^ 4 := by
  have hx_strict := strictMono_of_uniform_knots hh hx; have ⟨hx0, hxN⟩ := uniform_knot_ends hx
  let s₀ := clampedCubicSpline x (f ∘ x) m₀ mN; let e : ℝ → ℝ := fun z ↦ f z - s₀ z
  let m := extendSlopes m₀ mN (splineSlopes x (f ∘ x) m₀ mN); let I := Icc a (a + N * h)
  let H (i : Fin N) := hermiteCubicPanel (x i.castSucc) (x i.succ) (f (x i.castSucc))
    (f (x i.succ)) (m i.castSucc) (m i.succ)
  have hI_i (i : Fin N) : Icc (x i.castSucc) (x i.succ) ⊆ I := by
    simpa [I, hx0, hxN] using panel_sub_Icc hx_strict i
  have hz_oo (i : Fin N) {z} (hz : z ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)) :
      z ∈ Ioo (x i.castSucc) (x i.succ) := by
    simpa [hx i.castSucc, hx i.succ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add] using hz
  have he_eq (i : Fin N) {w} (hw : w ∈ Ioo (x i.castSucc) (x i.succ)) :
      e =ᶠ[𝓝 w] fun u ↦ f u - H i u := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw)
    fun u hu ↦ by
      dsimp [e, s₀, H]; rw [clampedCubicSpline_def, piecewiseCubicHermite_eq_panel (by omega : 1 ≤
        N)
        hx_strict (f ∘ x) m i (Ioo_subset_Icc_self hu)]; rfl
  have he3_diff (i : Fin N) : DifferentiableOn ℝ (iteratedDeriv 2 e)
      (Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)) := fun z hz ↦ by
    have hcd3 : ContDiffOn ℝ 3 (fun u ↦ f u - H i u) (Ioo (x i.castSucc) (x i.succ)) :=
      ((hf.mono ((Ioo_subset_Icc_self.trans (hI_i i)).trans hsub)).of_le (by norm_num)).sub
        ((contDiff_hermiteCubicPanel ..).of_le (by simp)).contDiffOn
    exact ((hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd3 (n := 3) (k := 2) (by omega)
      (hz_oo i hz)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds
        (hz_oo i hz)) fun w hw ↦ (he_eq i hw).iteratedDeriv_eq
          2)).differentiableAt.differentiableWithinAt
  have he3_bound (i : Fin N) (z) (hz : z ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)) :
      |iteratedDeriv 3 e z| ≤ 12 * M₄ * h := by
    have h3e : iteratedDeriv 3 e z = iteratedDeriv 3 f z - iteratedDeriv 3 (H i) z :=
      ((he_eq i (hz_oo i hz)).iteratedDeriv_eq 3).trans (iteratedDeriv_fun_sub ((hf.contDiffAt
        (hU.mem_nhds (hsub ((hI_i i) (Ioo_subset_Icc_self (hz_oo i hz)))))).of_le (by norm_num))
        ((contDiff_hermiteCubicPanel ..).contDiffAt.of_le (by simp)))
    have hbd := abs_iteratedDeriv_three_sub_hermitePanel_of_slopes_le (hx_strict i.castSucc_lt_succ)
      hU ((hI_i i).trans hsub) hf (fun w hw ↦ hM₄ w ((hI_i i) hw)) (hm_err i.castSucc)
      (hm_err i.succ) (hz_oo i hz); rw [uniform_knot_step hx i] at hbd
    have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ a (left_mem_Icc.mpr
      (by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])))
    have h12 : M₄ * h + 12 * (M₄ / 24 * h ^ 3) / h ^ 2 = (3 / 2 : ℝ) * M₄ * h := by
      field_simp [hh.ne']; ring
    rw [h3e]; exact hbd.trans (h12 ▸ by nlinarith [mul_nonneg hM₄_nn hh.le])
  have hrec := (birkhoffDeBoor_uniform_recursion hN hh hU hsub ((hf.of_le (by norm_num)).sub
    (contDiff_two_clampedCubicSpline (by omega : 1 ≤ N) hx_strict _ _ _).contDiffOn)
    (fun k ↦ by rw [← hx k, clampedCubicSpline_node (by omega : 1 ≤ N) hx_strict]; simp)
    he3_diff he3_bound ht).2.2
  rw [eqOn_of_isClampedCubicSplineOn (by omega : 1 ≤ N) hx_strict hs (by simpa [hx0, hxN] using
    ht)]; exact hrec.trans_eq (by ring)

/-- **Birkhoff--de Boor (1964, eq. (29))** uniform-grid `O(h^4)` bound for clamped splines. -/
theorem abs_sub_clampedCubicSpline_birkhoffDeBoor_uniform {N : ℕ} (hN : 2 ≤ N)
    {a h M₄ : ℝ} (hh : 0 < h) {x : Fin (N + 1) → ℝ}
    (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) {f s : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Icc a (a + N * h) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a (a + N * h), |iteratedDeriv 4 f z| ≤ M₄)
    (hs : IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s)
    {t : ℝ} (ht : t ∈ Icc a (a + N * h)) : |f t - s t| ≤ 72 * M₄ * h ^ 4 :=
  let ⟨hx0, hxN⟩ := uniform_knot_ends hx
  abs_sub_clamped_uniform_of_slope_bound hN hh hx hU hsub hf hM₄ hs
    (abs_deriv_sub_splineSlopes_le' (by omega : 1 ≤ N) (strictMono_of_uniform_knots hh hx) hU
      (by simpa [hx0, hxN] using hsub) hf (by simpa [hx0, hxN] using hM₄)
      fun i ↦ (uniform_knot_step hx i).le) ht
end ClampedThirdDeriv

/-! ### 4. Natural Cubic Spline Bridge and Uniform Birkhoff--de Boor Error Bound -/
section NaturalCubicSpline
private lemma eq_of_deriv_zero_Icc {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hc : ContinuousOn g (Icc u v)) (hd : ∀ w ∈ Ioo u v, HasDerivAt g 0 w) : g v = g u := by
  rcases huv.eq_or_lt with rfl | hlt; · rfl
  obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hc hd
  rw [eq_comm, div_eq_zero_iff] at hs
  exact hs.elim sub_eq_zero.mp (absurd · (sub_ne_zero.mpr hlt.ne'))

private lemma naturalCubicSpline_eq_poly_panel {s s₁ : ℝ → ℝ} {a b u₀ u₁ α β : ℝ}
    (hI_ab : Icc u₀ u₁ ⊆ Icc a b) (hs_c : ContinuousOn s (Icc a b))
    (hs1_c : ContinuousOn s₁ (Icc a b)) (hs_hd : ∀ z ∈ Ioo u₀ u₁, HasDerivAt s (s₁ z) z)
    (hs1_hd : ∀ z ∈ Ioo u₀ u₁, HasDerivAt s₁ (α * z + β) z) :
    ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ t ∈ Icc u₀ u₁, s t = p.eval t := by
  let C : ℝ → ℝ[X] := Polynomial.C; let X₀ := Polynomial.X - C u₀
  let p : ℝ[X] := C (s u₀) + C (s₁ u₀) * X₀ + C ((α * u₀ + β) / 2) * X₀ ^ 2 + C (α / 6) * X₀ ^ 3
  have hX : X₀.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp [C])
  have hC (c : ℝ) {r : ℝ[X]} {d : ℕ} (hr : r.natDegree ≤ d) : (C c * r).natDegree ≤ d :=
    Polynomial.natDegree_mul_le.trans (by simpa [C] using hr)
  have hp_deg : p.natDegree ≤ 3 := (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp [C]) (hC _ (hX.trans (by norm_num))))) (hC _
      (Polynomial.natDegree_pow_le.trans (by omega)))))
    (hC _ (Polynomial.natDegree_pow_le.trans (by omega))))
  have hp2 (w : ℝ) : p.derivative.derivative.eval w = α * w + β := by
    simp [p, X₀, C, Polynomial.derivative_X_sub_C_pow]; ring
  refine ⟨p, hp_deg, fun t ht ↦ ?_⟩
  have hd1 (z) (hz : z ∈ Icc u₀ t) : s₁ z = p.derivative.eval z := by
    have h0 := eq_of_deriv_zero_Icc hz.1 (ContinuousOn.fun_sub (hs1_c.mono ((Icc_subset_Icc le_rfl
      (hz.2.trans ht.2)).trans hI_ab)) fun w _ ↦
      (p.derivative.hasDerivAt w).continuousAt.continuousWithinAt) fun w hw ↦ by
      simpa [hp2 w] using (hs1_hd w ⟨hw.1, hw.2.trans_le (hz.2.trans ht.2)⟩).fun_sub
        (p.derivative.hasDerivAt w)
    have hp0 : p.derivative.eval u₀ = s₁ u₀ := by simp [p, X₀, C, Polynomial.derivative_X_sub_C_pow]
    linarith
  have h0 := eq_of_deriv_zero_Icc ht.1 (ContinuousOn.fun_sub (hs_c.mono ((Icc_subset_Icc le_rfl
    ht.2).trans hI_ab)) fun w _ ↦ (p.hasDerivAt w).continuousAt.continuousWithinAt) fun w hw ↦ by
    simpa using ((hs_hd w ⟨hw.1, hw.2.trans_le ht.2⟩).congr_deriv
      (hd1 w (Ioo_subset_Icc_self hw))).fun_sub (p.hasDerivAt w)
  have hp0 : p.eval u₀ = s u₀ := by simp [p, X₀, C]
  linarith

/-- Bridge from `DirichletCurvature.IsNaturalCubicSpline` to `IsClampedCubicSplineOn`. -/
theorem isClampedCubicSplineOn_of_isNaturalCubicSpline {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = a)
    (hxN : x (Fin.last N) = b) {s : ℝ → ℝ} (hs : DirichletCurvature.IsNaturalCubicSpline a b x s) :
    IsClampedCubicSplineOn x (s ∘ x) (derivWithin s (Icc a b) a)
      (derivWithin s (Icc a b) b) s := by
  have hab : a < b := hx0 ▸ hxN ▸ hx (Fin.mk_lt_mk.mpr hN); have huniq := uniqueDiffOn_Icc hab
  let s₁ := derivWithin s (Icc a b); let s₂ := derivWithin s₁ (Icc a b)
  have hs_hd (z) (hz : z ∈ Icc a b) : HasDerivWithinAt s (s₁ z) (Icc a b) z :=
    DirichletCurvature.hasDerivWithinAt_derivWithin_of_ac hab hs.1 hs.2.1 hz
  have hs₁_hd (z) (hz : z ∈ Icc a b) : HasDerivWithinAt s₁ (s₂ z) (Icc a b) z := by
    have hs₁_c : ContinuousOn s₁ (Icc a b) := uIcc_of_le hab.le ▸ hs.2.1.continuousOn
    have hs₂_c : ContinuousOn s₂ (Icc a b) := hs.2.2.1
    refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hs₁_c hs₂_c (fun w hw ↦ ?_) hz
    have hw_sub : uIcc a w ⊆ Icc a b := uIcc_of_le hw.1.le ▸ Icc_subset_Icc le_rfl hw.2.le
    have h_int : IntervalIntegrable s₂ volume a w := (hs₂_c.mono hw_sub).intervalIntegrable
    have h_meas : StronglyMeasurableAtFilter s₂ (𝓝 w) volume :=
      (hs₂_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw
    have h_der : HasDerivAt (fun u ↦ s₁ a + ∫ t in a..u, s₂ t) (s₂ w) w :=
      ((hasDerivAt_const w (s₁ a)).add (intervalIntegral.integral_hasDerivAt_right h_int h_meas
        (hs₂_c.continuousAt (Icc_mem_nhds hw.1 hw.2)))).congr_deriv (zero_add _)
    exact h_der.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Icc_mem_nhds hw.1 hw.2)
      fun t ht ↦ by
        rw [← DirichletCurvature.derivWithin_sub_eq_intervalIntegral_derivWithin_derivWithin
          hab hs.2.1 ht]; ring)
  have hs_cd2 : ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last N))) := by
    have hs₁_cd1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) s₁ (Icc a b) := by
      rw [contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun z hz ↦ (hs₁_hd z hz).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
      rw [contDiffOn_zero]; exact hs.2.2.1.congr fun z hz ↦ (hs₁_hd z hz).derivWithin (huniq z hz)
    have hcd : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) s (Icc a b) := by
      rw [contDiffOn_succ_iff_derivWithin huniq]
      exact ⟨fun z hz ↦ (hs_hd z hz).differentiableWithinAt, fun h ↦ by simp at h, by simpa⟩
    rw [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] at hcd; exact hx0 ▸ hxN ▸ hcd
  have hpoly (i : Fin N) : ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      s t = p.eval t := by
    obtain ⟨α, β, hαβ⟩ := hs.2.2.2.2.2 i
    have hI_ab : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b := hx0 ▸ hxN ▸ panel_sub_Icc hx i
    have hw_n (w) (hw : w ∈ Ioo (x i.castSucc) (x i.succ)) : Icc a b ∈ 𝓝 w := Icc_mem_nhds
      (hx0 ▸ (hx.monotone (Fin.zero_le _)).trans_lt hw.1)
      (hxN ▸ hw.2.trans_le (hx.monotone (Fin.le_last _)))
    exact naturalCubicSpline_eq_poly_panel hI_ab (uIcc_of_le hab.le ▸ hs.1.continuousOn)
      (uIcc_of_le hab.le ▸ hs.2.1.continuousOn)
      (fun w hw ↦ (hs_hd w (hI_ab (Ioo_subset_Icc_self hw))).hasDerivAt (hw_n w hw))
      (fun w hw ↦ by
        have h1 := (hs₁_hd w (hI_ab (Ioo_subset_Icc_self hw))).hasDerivAt (hw_n w hw)
        dsimp [s₂] at h1; rwa [hαβ w (Ioo_subset_Icc_self hw)] at h1)
  refine ⟨hs_cd2, hpoly, fun _ ↦ rfl, ?_, ?_⟩
  · rw [hx0, hxN]; exact hs_hd a (left_mem_Icc.mpr hab.le)
  · rw [hx0, hxN]; exact hs_hd b (right_mem_Icc.mpr hab.le)

private lemma derivWithin_derivWithin_eq_hermite_d2 {N : ℕ} (hN : 1 ≤ N) {a b m₀ mN : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = a) (hxN : x (Fin.last N) = b)
    {f s : ℝ → ℝ} (hs_c : IsClampedCubicSplineOn x (f ∘ x) m₀ mN s) (i : Fin N)
    {z : ℝ} (hz : z ∈ Icc (x i.castSucc) (x i.succ)) :
    derivWithin (derivWithin s (Icc a b)) (Icc a b) z = iteratedDeriv 2 (hermiteCubicPanel
      (x i.castSucc) (x i.succ) (f (x i.castSucc)) (f (x i.succ))
      (extendSlopes m₀ mN (splineSlopes x (f ∘ x) m₀ mN) i.castSucc)
      (extendSlopes m₀ mN (splineSlopes x (f ∘ x) m₀ mN) i.succ)) z := by
  let m := extendSlopes m₀ mN (splineSlopes x (f ∘ x) m₀ mN)
  let s₀ := clampedCubicSpline x (f ∘ x) m₀ mN; let H := hermiteCubicPanel (x i.castSucc)
    (x i.succ) (f (x i.castSucc)) (f (x i.succ)) (m i.castSucc) (m i.succ)
  have hab : a < b := hx0 ▸ hxN ▸ hx (Fin.mk_lt_mk.mpr hN)
  have hs_s0 : EqOn s s₀ (Icc a b) := fun w hw ↦
    eqOn_of_isClampedCubicSplineOn hN hx hs_c (by simpa [hx0, hxN] using hw)
  have hs₀_c2 : ContDiff ℝ 2 s₀ := contDiff_two_clampedCubicSpline hN hx (f ∘ x) m₀ mN
  have hs1_eq (w) (hw : w ∈ Icc a b) : derivWithin s (Icc a b) w = deriv s₀ w :=
    (derivWithin_congr hs_s0 (hs_s0 hw)).trans ((hs₀_c2.differentiable (by norm_num)
      w).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab w hw))
  have hI : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b := hx0 ▸ hxN ▸ panel_sub_Icc hx i
  have huniq_i := uniqueDiffOn_Icc (hx i.castSucc_lt_succ)
  have hs0_H : EqOn s₀ H (Icc (x i.castSucc) (x i.succ)) := fun u hu ↦ by
    dsimp [s₀]; rw [clampedCubicSpline_def]
    exact piecewiseCubicHermite_eq_panel hN hx (f ∘ x) m i hu
  have hs1_H : EqOn (deriv s₀) (deriv H) (Icc (x i.castSucc) (x i.succ)) := fun u hu ↦
    ((hs₀_c2.differentiable (by norm_num) u).hasDerivAt.hasDerivWithinAt.derivWithin
      (huniq_i u hu)).symm.trans ((derivWithin_congr hs0_H (hs0_H hu)).trans
      (((contDiff_hermiteCubicPanel ..).differentiable (by norm_num)
        u).hasDerivAt.hasDerivWithinAt.derivWithin (huniq_i u hu)))
  have hs1_d : HasDerivWithinAt (deriv s₀) (iteratedDeriv 2 s₀ z) (Icc a b) z := by
    simpa [iteratedDeriv_one] using (hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_univ
      hs₀_c2.contDiffOn (k := 1) (by norm_num) (mem_univ z)).hasDerivWithinAt
  have hH1_d : HasDerivWithinAt (deriv H) (iteratedDeriv 2 H z)
      (Icc (x i.castSucc) (x i.succ)) z := by
    simpa [iteratedDeriv_one] using (hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_univ
      ((contDiff_hermiteCubicPanel ..).of_le (by simp)).contDiffOn (n := 2) (k := 1) (by norm_num)
      (mem_univ z)).hasDerivWithinAt
  exact ((derivWithin_congr hs1_eq (hs1_eq z (hI hz))).trans (hs1_d.derivWithin (uniqueDiffOn_Icc
    hab z (hI hz)))).trans (((hs1_d.mono hI).derivWithin (huniq_i z hz)).symm.trans
    ((derivWithin_congr hs1_H (hs1_H hz)).trans (hH1_d.derivWithin (huniq_i z hz))))

private lemma abs_derivWithin_sub_naturalCubicSpline_le {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = a)
    (hxN : x (Fin.last N) = b) {f s : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) (hf2a : iteratedDeriv 2 f a = 0)
    (hf2b : iteratedDeriv 2 f b = 0) (hs : DirichletCurvature.IsNaturalCubicSpline a b x s)
    (hs_interp : ∀ k : Fin (N + 1), s (x k) = f (x k))
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h) :
    let m₀ := derivWithin s (Icc a b) a; let mN := derivWithin s (Icc a b) b
    ∀ k : Fin (N + 1), |deriv f (x k) -
      extendSlopes m₀ mN (splineSlopes x (f ∘ x) m₀ mN) k| ≤ M₄ / 24 * h ^ 3 := by
  intro m₀ mN; let m := extendSlopes m₀ mN (splineSlopes x (f ∘ x) m₀ mN)
  have hs_c : IsClampedCubicSplineOn x (f ∘ x) m₀ mN s := (funext hs_interp : s ∘ x = f ∘ x) ▸
    isClampedCubicSplineOn_of_isNaturalCubicSpline hN hx hx0 hxN hs
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans
    (hM₄ a (left_mem_Icc.mpr (hx0 ▸ hxN ▸ hx (Fin.mk_lt_mk.mpr hN)).le))
  have hI_sub (i : Fin N) : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b :=
    hx0 ▸ hxN ▸ panel_sub_Icc hx i
  have hpow (i : Fin N) : M₄ / 24 * (x i.succ - x i.castSucc) ^ 3 ≤ M₄ / 24 * h ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (hx i.castSucc_lt_succ).le)
      (hh i) 3) (div_nonneg hM₄_nn (by norm_num))
  let e (k : Fin (N + 1)) := deriv f (x k) - m k
  let k1 : Fin (N + 1) := ⟨1, by omega⟩; let kP : Fin (N + 1) := ⟨N - 1, by omega⟩
  have hrow0 : |2 * e 0 + e k1| ≤ M₄ / 24 * h ^ 3 := by
    have hx01 : x 0 < x k1 := hx (Fin.lt_def.mpr (by simp [k1]))
    have hd2 := derivWithin_derivWithin_eq_hermite_d2 hN hx hx0 hxN hs_c ⟨0, hN⟩
      (left_mem_Icc.mpr hx01.le)
    rw [show (⟨0, hN⟩ : Fin N).castSucc = 0 from Fin.ext rfl, show (⟨0, hN⟩ : Fin N).succ = k1
      from Fin.ext rfl, show derivWithin (derivWithin s (Icc a b)) (Icc a b) (x 0) = 0 from
      hx0 ▸ hs.2.2.2.1, iteratedDeriv_two_hermiteCubicPanel_left hx01.ne] at hd2
    have hm_rel : 3 * (f (x k1) - f (x 0)) / (x k1 - x 0) - 2 * m 0 - m k1 = 0 := by
      have hne := (sub_pos.mpr hx01).ne'; field_simp [hne] at hd2 ⊢; linarith
    have hres := abs_hermite_right_residual_le' hx01 hU ((hI_sub ⟨0, hN⟩).trans hsub) hf
      (fun z hz ↦ hM₄ z (hI_sub ⟨0, hN⟩ hz)); rw [hx0, hf2a, mul_zero, sub_zero, ← hx0] at hres
    rw [show 2 * e 0 + e k1 = -(3 * (f (x k1) - f (x 0)) / (x k1 - x 0) - 2 * deriv f (x 0) -
      deriv f (x k1)) from by dsimp [e]; linear_combination hm_rel, abs_neg]
    exact hres.trans (hpow ⟨0, hN⟩)
  have hrowN : |e kP + 2 * e (Fin.last N)| ≤ M₄ / 24 * h ^ 3 := by
    let iN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    have hiN_c : iN.castSucc = kP := Fin.ext rfl
    have hiN_s : iN.succ = Fin.last N := Fin.ext (by simp [iN]; omega)
    have hxN1 : x kP < x (Fin.last N) := hx (Fin.lt_def.mpr (by simp [kP]; omega))
    have hd2 := derivWithin_derivWithin_eq_hermite_d2 hN hx hx0 hxN hs_c iN
      (right_mem_Icc.mpr (hx iN.castSucc_lt_succ).le)
    rw [hiN_c, hiN_s, show derivWithin (derivWithin s (Icc a b)) (Icc a b) (x (Fin.last N)) = 0
      from hxN ▸ hs.2.2.2.2.1, iteratedDeriv_two_hermiteCubicPanel_right hxN1.ne] at hd2
    have hm_rel : 3 * (f (x (Fin.last N)) - f (x kP)) / (x (Fin.last N) - x kP) - m kP -
        2 * m (Fin.last N) = 0 := by
      have hne := (sub_pos.mpr hxN1).ne'; field_simp [hne] at hd2 ⊢; linarith
    have hres := abs_hermite_left_residual_le' hxN1 hU ((hiN_c ▸ hiN_s ▸ hI_sub iN).trans hsub) hf
      (fun z hz ↦ hM₄ z ((hiN_c ▸ hiN_s ▸ hI_sub iN) hz)); rw [hxN, hf2b, mul_zero, add_zero,
        ← hxN] at hres
    rw [show e kP + 2 * e (Fin.last N) = -(3 * (f (x (Fin.last N)) - f (x kP)) /
      (x (Fin.last N) - x kP) - deriv f (x kP) - 2 * deriv f (x (Fin.last N))) from by
        dsimp [e]; linear_combination hm_rel, abs_neg]
    exact hres.trans (by simpa [hiN_c, hiN_s] using hpow iN)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ |e k|) ⟨0, Finset.mem_univ 0⟩
  refine fun k ↦ (hk₀ k (Finset.mem_univ k)).trans ?_
  by_cases hk0 : k₀.val = 0
  · obtain rfl : k₀ = 0 := Fin.ext hk0; have := hk₀ k1 (Finset.mem_univ _)
    have h2 := abs_sub (2 * e 0 + e k1) (e k1)
    simp only [add_sub_cancel_right, abs_mul] at h2; norm_num at h2; linarith
  by_cases hkN : k₀.val = N
  · obtain rfl : k₀ = Fin.last N := Fin.ext hkN; have := hk₀ kP (Finset.mem_univ _)
    have h2 := abs_sub (e kP + 2 * e (Fin.last N)) (e kP)
    simp only [add_sub_cancel_left, abs_mul] at h2; norm_num at h2; linarith
  let j : Fin (N - 1) := ⟨k₀.val - 1, by omega⟩; let kL : Fin (N + 1) := ⟨j.val, by omega⟩
  let kM : Fin (N + 1) := ⟨j.val + 1, by omega⟩; let kR : Fin (N + 1) := ⟨j.val + 2, by omega⟩
  have hek : e k₀ = e kM := congrArg e (Fin.ext (by dsimp [kM, j]; omega))
  let xL := x kL; let xM := x kM; let xR := x kR
  have hxLM : xL < xM := hx (Fin.lt_def.mpr (by simp [kL, kM]))
  have hxMR : xM < xR := hx (Fin.lt_def.mpr (by simp [kM, kR]))
  have hL := (abs_hermite_left_residual_le' hxLM hU ((hI_sub ⟨j.val, by omega⟩).trans hsub) hf
    fun z hz ↦ hM₄ z (hI_sub ⟨j.val, by omega⟩ hz)).trans (hpow ⟨j.val, by omega⟩)
  have hR := (abs_hermite_right_residual_le' hxMR hU ((hI_sub ⟨j.val + 1, by omega⟩).trans hsub) hf
    fun z hz ↦ hM₄ z (hI_sub ⟨j.val + 1, by omega⟩ hz)).trans (hpow ⟨j.val + 1, by omega⟩)
  have hop := congrFun (splineSlopeOperator_splineSlopes hx (f ∘ x) m₀ mN) j
  rw [splineSlopeOperator_apply,
    splineSlopeRHS_apply] at hop; simp only [Function.comp_apply] at hop
  let μ := splineSlopeMu x j; let lam := splineSlopeLambda x j
  have hmu := splineSlopeMu_pos hx j; have hlam := splineSlopeLambda_pos hx j
  have hsum : μ + lam = 1 := splineSlopeMu_add_splineSlopeLambda hx j
  have hcancel : μ * (xM - xL) - lam * (xR - xM) = 0 := by
    have hT := (sub_pos.mpr (hxLM.trans hxMR)).ne'
    simp only [μ, lam, splineSlopeMu_def, splineSlopeLambda_def, xL, xM, xR, kL, kM, kR]
    field_simp [hT]; ring
  have hm_sys : μ * m kL + 2 * m kM + lam * m kR = 3 * μ * ((f xM - f xL) / (xM - xL)) +
      3 * lam * ((f xR - f xM) / (xR - xM)) := by
    have hs (k : Fin (N + 1)) : extendSlopes 0 0 (splineSlopes x (f ∘ x) m₀ mN) k +
        extendSlopes m₀ mN (0 : Fin (N - 1) → ℝ) k = m k := by
      simp only [m, extendSlopes_def]; split_ifs <;> simp
    rw [← hs kL, ← hs kR]; dsimp [m, kM]; rw [extendSlopes_interior m₀ mN _ j]
    dsimp [μ, lam, xL, xM, xR, kL, kM, kR]; linear_combination hop
  let R := μ * e kL + 2 * e kM + lam * e kR; let S := μ * e kL + lam * e kR
  have hconv {u v C : ℝ} (hu : |u| ≤ C) (hv : |v| ≤ C) : |μ * u + lam * v| ≤ C :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_pos hlam]
      exact (add_le_add (mul_le_mul_of_nonneg_left hu hmu.le)
        (mul_le_mul_of_nonneg_left hv hlam.le)).trans_eq (by rw [← add_mul, hsum, one_mul]))
  have hrow_bd : |R| ≤ M₄ / 24 * h ^ 3 := by
    rw [show R = μ * (-(3 * (f xM - f xL) / (xM - xL) - deriv f xL - 2 * deriv f xM +
      (xM - xL) / 2 *
        iteratedDeriv 2 f xM)) + lam * (-(3 * (f xR - f xM) / (xR - xM) - 2 * deriv f xM -
        deriv f xR - (xR - xM) / 2 * iteratedDeriv 2 f xM)) by
      dsimp [R, e, xL, xM, xR] at hm_sys ⊢
      linear_combination -hm_sys - (2 * deriv f xM) * hsum + (iteratedDeriv 2 f xM / 2) * hcancel]
    exact hconv ((abs_neg _).trans_le hL) ((abs_neg _).trans_le hR)
  have htri : |S| ≤ |e k₀| := hconv (hk₀ _ (Finset.mem_univ _)) (hk₀ _ (Finset.mem_univ _))
  have hsub_id := abs_sub R S; rw [show R - S = 2 * e kM by dsimp [R, S]; ring, ← hek, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub_id; linarith

/-- **Birkhoff--de Boor** uniform-grid `O(h^4)` bound for natural cubic splines on `[a, a+N*h]`. -/
theorem abs_sub_naturalCubicSpline_birkhoffDeBoor_uniform {N : ℕ} (hN : 2 ≤ N)
    {a h M₄ : ℝ} (hh : 0 < h) {x : Fin (N + 1) → ℝ}
    (hx : ∀ k : Fin (N + 1), x k = a + (k : ℝ) * h) {f s : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Icc a (a + N * h) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a (a + N * h), |iteratedDeriv 4 f z| ≤ M₄) (hf2a : iteratedDeriv 2 f a = 0)
    (hf2b : iteratedDeriv 2 f (a + N * h) = 0)
    (hs : DirichletCurvature.IsNaturalCubicSpline a (a + N * h) x s)
    (hs_interp : ∀ k : Fin (N + 1), s (x k) = f (x k))
    {t : ℝ} (ht : t ∈ Icc a (a + N * h)) : |f t - s t| ≤ 72 * M₄ * h ^ 4 :=
  let hx_strict := strictMono_of_uniform_knots hh hx; let ⟨hx0, hxN⟩ := uniform_knot_ends hx
  abs_sub_clamped_uniform_of_slope_bound hN hh hx hU hsub hf hM₄
    ((funext hs_interp : s ∘ x = f ∘ x) ▸ isClampedCubicSplineOn_of_isNaturalCubicSpline
      (by omega : 1 ≤ N) hx_strict hx0 hxN hs)
    (abs_derivWithin_sub_naturalCubicSpline_le (by omega : 1 ≤ N) hx_strict hx0 hxN hU hsub hf
      hM₄ hf2a hf2b hs hs_interp fun i ↦ (uniform_knot_step hx i).le) ht
end NaturalCubicSpline

/-! ### 5. Two-Panel Non-Vacuity Witnesses -/
section Witnesses
/-- Two-panel (`N = 2`, `h = 1`) non-vacuity witness for clamped cubic spline bounds. -/
theorem clampedCubicSpline_birkhoffDeBoor_twoPanel_witness :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ); let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧ meshRatio (fun j : Fin 2 ↦ x j.succ - x j.castSucc) = 1 ∧
      (∀ i : Fin 2, ∀ t ∈ Ioo (x i.castSucc) (x i.succ), |iteratedDeriv 3 f t -
        iteratedDeriv 3 (clampedCubicSplineFn x f) t| ≤ (3 / 2 : ℝ) * 24 * 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, |f t - clampedCubicSplineFn x f t| ≤ 72 * 24 * 1 ^ 4) := by
  intro x f; have hx_unif (k : Fin 3) : x k = 0 + (k : ℝ) * 1 := (by simp [x])
  have hx_s := strictMono_of_uniform_knots one_pos hx_unif; have hf4 : ContDiffOn ℝ 4 f univ :=
    ((contDiff_id (𝕜 := ℝ)).pow 4).contDiffOn
  have hM₄ (z) (_ : z ∈ Icc (0 : ℝ) (0 + (2 : ℕ) * 1)) : |iteratedDeriv 4 f z| ≤ 24 := by
    dsimp [f]; rw [iteratedDeriv_pow]; norm_num
  have hs := isClampedCubicSplineOn_clampedCubicSpline (by omega : 1 ≤ 2) hx_s (f ∘ x)
    (deriv f (x 0)) (deriv f (x (Fin.last 2)))
  refine ⟨hx_s, meshRatio_uniform_eq_one one_ne_zero (fun j ↦ by simp [x]), fun i t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [clampedCubicSplineFn_def]
    exact (abs_iteratedDeriv_three_sub_clampedCubicSpline_uniform_le le_rfl one_pos hx_unif
      isOpen_univ (subset_univ _) hf4 hM₄ hs i ht).1
  · rw [clampedCubicSplineFn_def]
    exact abs_sub_clampedCubicSpline_birkhoffDeBoor_uniform le_rfl one_pos hx_unif isOpen_univ
      (subset_univ _) hf4 hM₄ hs (by simpa using ht)

/-- Two-panel (`N = 2`, `h = 1`) non-vacuity witness for natural cubic spline bounds. -/
theorem naturalCubicSpline_birkhoffDeBoor_twoPanel_witness :
    let f : ℝ → ℝ := fun t ↦ (t ^ 4 - 4 * t ^ 3 + 8 * t) / 10
    (∀ k : Fin 3, DirichletCurvature.threeKnotSpline (DirichletCurvature.threeKnotPartition k) =
        f (DirichletCurvature.threeKnotPartition k)) ∧
      iteratedDeriv 2 f 0 = 0 ∧ iteratedDeriv 2 f 2 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) 2,
        |f t - DirichletCurvature.threeKnotSpline t| ≤ 72 * (12 / 5 : ℝ) * 1 ^ 4) := by
  intro f; let p : ℝ[X] := Polynomial.C (1 / 10 : ℝ) * (Polynomial.X ^ 4 -
    Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X)
  have hfn : f = fun u ↦ p.eval u := (by ext u; simp [f, p]; ring)
  have hpoly : ∀ (n : ℕ) (Q : ℝ[X]) (w : ℝ),
      iteratedDeriv n (fun u ↦ Q.eval u) w = (Polynomial.derivative^[n] Q).eval w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro Q w
      rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih Q.derivative]
      exact congrArg (fun g ↦ iteratedDeriv n g w) (funext fun u ↦ (Q.hasDerivAt u).deriv)
  have h_i (k : Fin 3) : DirichletCurvature.threeKnotSpline
      (DirichletCurvature.threeKnotPartition k) = f (DirichletCurvature.threeKnotPartition k) :=
    (by fin_cases k <;> norm_num [f])
  have hf2a : iteratedDeriv 2 f 0 = 0 :=
    (by rw [hfn, hpoly]; simp [p, Function.iterate_succ_apply'])
  have hf2b : iteratedDeriv 2 f 2 = 0 :=
    (by rw [hfn, hpoly]; simp [p, Function.iterate_succ_apply']; norm_num)
  have hf4 : ContDiffOn ℝ 4 f univ := (by dsimp [f]; fun_prop : ContDiff ℝ 4 f).contDiffOn
  refine ⟨h_i, hf2a, hf2b, fun t ht ↦ abs_sub_naturalCubicSpline_birkhoffDeBoor_uniform le_rfl
    one_pos (fun k ↦ by fin_cases k <;> norm_num) isOpen_univ (subset_univ _) hf4 (fun z _ ↦ by
      rw [hfn, hpoly]; simp [p, Function.iterate_succ_apply']; norm_num)
    hf2a (by simpa using hf2b) (by rw [show (0 : ℝ) + (2 : ℕ) * 1 = 2 by norm_num]; exact
      DirichletCurvature.isNaturalCubicSpline_threeKnotSpline) h_i (by simpa using ht)⟩
end Witnesses
end NumericalAnalysis
