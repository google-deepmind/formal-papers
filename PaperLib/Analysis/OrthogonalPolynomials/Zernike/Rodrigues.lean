module

public import PaperLib.Analysis.OrthogonalPolynomials.ComplexHermite
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs

/-!
# Wirtinger Rodrigues Formulas, Weighted Lowering, and Hermite Scaling Limit for Zernike Polynomials

This module develops the open-disk Wirtinger differential calculus of generalized two-dimensional
Zernike (disk) polynomials `Complex.zernikePoly γ m n` on `Metric.ball (0 : ℂ) 1` and their
parabolic scaling contraction to Itô's two-dimensional complex Hermite polynomials
`Complex.complexHermitePoly m n`:

1. **Local/open-set iterated planar Wirtinger calculus**: germ invariance of arbitrary iterates
   `Complex.planarWirtingerDeriv^[k]` and `Complex.planarWirtingerDerivBar^[k]`, preservation of
   `ContDiffOn ℝ ∞` on open subsets of `ℂ`, iterated commutation `∂_z^m ∂_{\bar z}^n =
   ∂_{\bar z}^n ∂_z^m` on `C^∞(Ω)`, and open-set iterated Leibniz product rules.
2. **Smoothness and iterated Wirtinger derivatives of radial disk weights**: for every `α : ℝ`,
   `z ↦ (1 - ‖z‖ ^ 2) ^ α` is `C^∞` on `Metric.ball (0 : ℂ) 1`, with explicit single-step and
   `k`-th order holomorphic and antiholomorphic Wirtinger derivatives in terms of rising Pochhammer
   symbols.
3. **Half-Rodrigues, full Wirtinger Rodrigues, and weighted potential lowering identities**:
   establishes both half-Rodrigues formulas and both operator orders of the full Wirtinger
   Rodrigues formula on `Metric.ball (0 : ℂ) 1` for all `γ : ℝ` and `m, n : ℕ`, and deduces the
   first-order weighted potential lowering identities
   `∂_{\bar z}((1 - ‖z‖^2)^{γ + 1} Z_{m,n}^{γ + 1}(z)) = -(1 - ‖z‖^2)^γ Z_{m, n + 1}^γ(z)` and
   `∂_z((1 - ‖z‖^2)^{γ + 1} Z_{m,n}^{γ + 1}(z)) = -(1 - ‖z‖^2)^γ Z_{m + 1, n}^γ(z)`.
4. **Parabolic Zernike-to-Hermite scaling contraction**: proves that as `ρ → +∞`,
   `ρ^{-(m + n)} Z_{m,n}^{ρ^2}(z / ρ)` converges uniformly on every compact subset `K ⊆ ℂ` (and
   pointwise on `ℂ`) to `Complex.complexHermitePoly m n z`.

## Main declarations

* `Filter.EventuallyEq.iterate_planarWirtingerDeriv_nhds`,
  `Filter.EventuallyEq.iterate_planarWirtingerDerivBar_nhds`,
  `Filter.EventuallyEq.iterate_planarWirtingerDeriv`,
  `Filter.EventuallyEq.iterate_planarWirtingerDerivBar`,
  `ContDiffOn.iterate_planarWirtingerDeriv_of_isOpen`,
  `ContDiffOn.iterate_planarWirtingerDerivBar_of_isOpen`,
  `Complex.iterate_planarWirtingerDeriv_iterate_planarWirtingerDerivBar_eqOn_of_isOpen`,
  `Complex.iterate_planarWirtingerDeriv_fun_mul_of_isOpen`,
  `Complex.iterate_planarWirtingerDerivBar_fun_mul_of_isOpen`.
* `Complex.contDiffAt_one_sub_norm_sq_rpow`, `Complex.contDiffOn_one_sub_norm_sq_rpow`,
  `Complex.planarWirtingerDeriv_one_sub_norm_sq_rpow`,
  `Complex.planarWirtingerDerivBar_one_sub_norm_sq_rpow`,
  `Complex.iterate_planarWirtingerDeriv_one_sub_norm_sq_rpow`,
  `Complex.iterate_planarWirtingerDerivBar_one_sub_norm_sq_rpow`.
* `Complex.zernikePoly_eq_half_rodrigues_left`, `Complex.zernikePoly_eq_half_rodrigues_right`,
  `Complex.zernikePoly_eq_rodrigues`, `Complex.zernikePoly_eq_rodrigues_comm`,
  `Complex.planarWirtingerDerivBar_weight_mul_zernikePoly`,
  `Complex.planarWirtingerDeriv_weight_mul_zernikePoly`.
* `Complex.tendstoUniformlyOn_zernikePoly_div_pow_complexHermitePoly`,
  `Complex.tendsto_zernikePoly_div_pow_complexHermitePoly`.

## References

* A. El Hamyani, A. Ghanmi, A. Intissar, *Generalized Zernike polynomials: Integral
  representation and Cauchy transform*, arXiv:1605.00281 (2016) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Complex

open Filter Finset Function Metric Polynomial Set
open scoped ComplexConjugate ContDiff Nat Topology

/-! ### 1. Open-Set and Germ-Local Iterated Planar Wirtinger Calculus -/

section OpenWirtinger

/-- Neighborhood germ invariance of `Complex.planarWirtingerDeriv`. -/
theorem _root_.Filter.EventuallyEq.planarWirtingerDeriv_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) :
    planarWirtingerDeriv f₁ =ᶠ[𝓝 z] planarWirtingerDeriv f₂ :=
  h.eventuallyEq_nhds.mono fun _ hw ↦ hw.planarWirtingerDeriv

/-- Neighborhood germ invariance of `Complex.planarWirtingerDerivBar`. -/
theorem _root_.Filter.EventuallyEq.planarWirtingerDerivBar_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) :
    planarWirtingerDerivBar f₁ =ᶠ[𝓝 z] planarWirtingerDerivBar f₂ :=
  h.eventuallyEq_nhds.mono fun _ hw ↦ hw.planarWirtingerDerivBar

/-- Neighborhood germ invariance of any iterate `Complex.planarWirtingerDeriv^[k]`. -/
theorem _root_.Filter.EventuallyEq.iterate_planarWirtingerDeriv_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    planarWirtingerDeriv^[k] f₁ =ᶠ[𝓝 z] planarWirtingerDeriv^[k] f₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.planarWirtingerDeriv_nhds

/-- Neighborhood germ invariance of any iterate `Complex.planarWirtingerDerivBar^[k]`. -/
theorem _root_.Filter.EventuallyEq.iterate_planarWirtingerDerivBar_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    planarWirtingerDerivBar^[k] f₁ =ᶠ[𝓝 z] planarWirtingerDerivBar^[k] f₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.planarWirtingerDerivBar_nhds

/-- Pointwise germ invariance of any iterate `Complex.planarWirtingerDeriv^[k]`. -/
theorem _root_.Filter.EventuallyEq.iterate_planarWirtingerDeriv {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    (planarWirtingerDeriv^[k] f₁) z = (planarWirtingerDeriv^[k] f₂) z :=
  (h.iterate_planarWirtingerDeriv_nhds k).self_of_nhds

/-- Pointwise germ invariance of any iterate `Complex.planarWirtingerDerivBar^[k]`. -/
theorem _root_.Filter.EventuallyEq.iterate_planarWirtingerDerivBar {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    (planarWirtingerDerivBar^[k] f₁) z = (planarWirtingerDerivBar^[k] f₂) z :=
  (h.iterate_planarWirtingerDerivBar_nhds k).self_of_nhds

/-- Smoothness (`ContDiffOn ℝ ∞`) on an open set `s ⊆ ℂ` is preserved by any iterate
`Complex.planarWirtingerDeriv^[m]`. -/
theorem _root_.ContDiffOn.iterate_planarWirtingerDeriv_of_isOpen {f : ℂ → ℂ} {s : Set ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (m : ℕ) :
    ContDiffOn ℝ ∞ (planarWirtingerDeriv^[m] f) s := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.planarWirtingerDeriv_of_isOpen hs (by simp)

/-- Smoothness (`ContDiffOn ℝ ∞`) on an open set `s ⊆ ℂ` is preserved by any iterate
`Complex.planarWirtingerDerivBar^[n]`. -/
theorem _root_.ContDiffOn.iterate_planarWirtingerDerivBar_of_isOpen {f : ℂ → ℂ} {s : Set ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (n : ℕ) :
    ContDiffOn ℝ ∞ (planarWirtingerDerivBar^[n] f) s := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.planarWirtingerDerivBar_of_isOpen hs (by simp)

private lemma eqOn_planarWirtingerDeriv_of_eqOn {f₁ f₂ : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (h : EqOn f₁ f₂ s) :
    EqOn (planarWirtingerDeriv f₁) (planarWirtingerDeriv f₂) s :=
  fun _ hz ↦ (eventuallyEq_of_mem (hs.mem_nhds hz) h).planarWirtingerDeriv

private lemma eqOn_planarWirtingerDerivBar_of_eqOn {f₁ f₂ : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (h : EqOn f₁ f₂ s) :
    EqOn (planarWirtingerDerivBar f₁) (planarWirtingerDerivBar f₂) s :=
  fun _ hz ↦ (eventuallyEq_of_mem (hs.mem_nhds hz) h).planarWirtingerDerivBar

private lemma planarWirtingerDeriv_iterate_planarWirtingerDerivBar_eqOn_of_isOpen (n : ℕ)
    {f : ℂ → ℂ} {s : Set ℂ} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    EqOn (planarWirtingerDeriv (planarWirtingerDerivBar^[n] f))
      (planarWirtingerDerivBar^[n] (planarWirtingerDeriv f)) s := by
  induction n with
  | zero => exact eqOn_refl _ _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hcomm : EqOn (planarWirtingerDeriv (planarWirtingerDerivBar
        (planarWirtingerDerivBar^[n] f)))
        (planarWirtingerDerivBar (planarWirtingerDeriv (planarWirtingerDerivBar^[n] f))) s :=
      fun z hz ↦ planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm
        (((hf.iterate_planarWirtingerDerivBar_of_isOpen hs n).contDiffAt
          (hs.mem_nhds hz)).of_le (by simp))
    exact hcomm.trans (eqOn_planarWirtingerDerivBar_of_eqOn hs ih)

/-- Iterated commutation `∂_z^m (∂_{\bar z}^n f) = ∂_{\bar z}^n (∂_z^m f)` on any open subset
`s ⊆ ℂ` where `f` is smooth (`ContDiffOn ℝ ∞ f s`). -/
theorem iterate_planarWirtingerDeriv_iterate_planarWirtingerDerivBar_eqOn_of_isOpen (m n : ℕ)
    {f : ℂ → ℂ} {s : Set ℂ} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    EqOn (planarWirtingerDeriv^[m] (planarWirtingerDerivBar^[n] f))
      (planarWirtingerDerivBar^[n] (planarWirtingerDeriv^[m] f)) s := by
  induction m with
  | zero => exact eqOn_refl _ _
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact (eqOn_planarWirtingerDeriv_of_eqOn hs ih).trans
      (planarWirtingerDeriv_iterate_planarWirtingerDerivBar_eqOn_of_isOpen n
        (hf.iterate_planarWirtingerDeriv_of_isOpen hs m) hs)

/-- Iterated Leibniz product rule for `∂_z^m (u * v)` on smooth maps (`ContDiffOn ℝ ∞`) on an open
subset `s ⊆ ℂ`. -/
theorem iterate_planarWirtingerDeriv_fun_mul_of_isOpen (m : ℕ) {u v : ℂ → ℂ} {s : Set ℂ}
    (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s) (hs : IsOpen s) {z : ℂ} (hz : z ∈ s) :
    (planarWirtingerDeriv^[m] (fun w ↦ u w * v w)) z =
      ∑ j ∈ range (m + 1),
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) z *
          (planarWirtingerDeriv^[m - j] v) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hev : planarWirtingerDeriv^[m] (fun w ↦ u w * v w) =ᶠ[𝓝 z]
        fun w ↦ ∑ j ∈ range (m + 1), (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w :=
      eventuallyEq_of_mem (hs.mem_nhds hz) fun _ hw ↦ ih hw
    rw [Function.iterate_succ_apply', hev.planarWirtingerDeriv]
    have hdiff : ∀ j ∈ range (m + 1), DifferentiableAt ℝ
        (fun w ↦ (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w) z := fun j _ ↦
      ((differentiableAt_const _).mul
        (((hu.iterate_planarWirtingerDeriv_of_isOpen hs j).contDiffAt
          (hs.mem_nhds hz)).differentiableAt (by simp))).mul
        (((hv.iterate_planarWirtingerDeriv_of_isOpen hs (m - j)).contDiffAt
          (hs.mem_nhds hz)).differentiableAt (by simp))
    rw [planarWirtingerDeriv_fun_sum (range (m + 1)) hdiff]
    have hstep : ∀ j ∈ range (m + 1),
        planarWirtingerDeriv (fun w ↦ (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w) z =
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z +
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) z *
          (planarWirtingerDeriv^[m - j + 1] v) z := by
      intro j _
      have hu_j := ((hu.iterate_planarWirtingerDeriv_of_isOpen hs j).contDiffAt
        (hs.mem_nhds hz)).differentiableAt (by simp)
      have hv_j := ((hv.iterate_planarWirtingerDeriv_of_isOpen hs (m - j)).contDiffAt
        (hs.mem_nhds hz)).differentiableAt (by simp)
      rw [show (fun w ↦ (m.choose j : ℂ) * (planarWirtingerDeriv^[j] u) w *
          (planarWirtingerDeriv^[m - j] v) w) = fun w ↦ (m.choose j : ℂ) *
            ((planarWirtingerDeriv^[j] u) w * (planarWirtingerDeriv^[m - j] v) w) from
            funext fun _ ↦ by ring,
        planarWirtingerDeriv_const_mul, planarWirtingerDeriv_fun_mul hu_j hv_j]
      simp only [Function.iterate_succ_apply']; ring
    rw [sum_congr rfl hstep, sum_add_distrib, sum_range_succ, sum_range_succ',
      sum_range_succ (n := m + 1), sum_range_succ' _ m]
    have hmid : ∑ j ∈ range m, (m.choose (j + 1) : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
        (planarWirtingerDeriv^[m - (j + 1) + 1] v) z =
        ∑ j ∈ range m, (m.choose (j + 1) : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z :=
      sum_congr rfl fun j hj ↦ by
        rw [show m - (j + 1) + 1 = m - j by have := mem_range.mp hj; omega]
    have hrhs : ∑ j ∈ range m, ((m + 1).choose (j + 1) : ℂ) *
        (planarWirtingerDeriv^[j + 1] u) z * (planarWirtingerDeriv^[m + 1 - (j + 1)] v) z =
        ∑ j ∈ range m, ((m.choose j : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z +
         (m.choose (j + 1) : ℂ) * (planarWirtingerDeriv^[j + 1] u) z *
          (planarWirtingerDeriv^[m - j] v) z) :=
      sum_congr rfl fun j _ ↦ by
        rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hmid, hrhs, sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply,
      Nat.sub_zero, Nat.choose_self, tsub_self]
    abel

/-- Iterated Leibniz product rule for `∂_{\bar z}^n (u * v)` on smooth maps (`ContDiffOn ℝ ∞`) on an
open subset `s ⊆ ℂ`. -/
theorem iterate_planarWirtingerDerivBar_fun_mul_of_isOpen (n : ℕ) {u v : ℂ → ℂ} {s : Set ℂ}
    (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s) (hs : IsOpen s) {z : ℂ} (hz : z ∈ s) :
    (planarWirtingerDerivBar^[n] (fun w ↦ u w * v w)) z =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * (planarWirtingerDerivBar^[j] u) z *
          (planarWirtingerDerivBar^[n - j] v) z := by
  have hu' : ContDiffOn ℝ ∞ (fun w ↦ conj (u w)) s := conjCLE.contDiff.comp_contDiffOn hu
  have hv' : ContDiffOn ℝ ∞ (fun w ↦ conj (v w)) s := conjCLE.contDiff.comp_contDiffOn hv
  have h := congrArg conj (iterate_planarWirtingerDeriv_fun_mul_of_isOpen n hu' hv' hs hz)
  rw [← iterate_planarWirtingerDerivBar_conj_comp,
    show (fun w ↦ conj (conj (u w) * conj (v w))) = fun w ↦ u w * v w from
      funext fun _ ↦ by simp] at h
  rw [h, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iterate_planarWirtingerDeriv_conj_comp, iterate_planarWirtingerDeriv_conj_comp]; simp

end OpenWirtinger

/-! ### 2. Smoothness and Iterated Wirtinger Calculus of Radial Disk Weights -/

section RadialDiskWeight

private lemma ascPochhammer_eval_add (j k : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (j + k)).eval x =
      (ascPochhammer ℝ j).eval x * (ascPochhammer ℝ k).eval (x + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]
    ring

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have hnorm : ‖z‖ < 1 := by simpa using hz
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  linarith

private lemma contDiff_one_sub_norm_sq : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) = fun z : ℂ ↦ 1 - (z.re * z.re + z.im * z.im) := by
    ext z; rw [← normSq_eq_norm_sq, normSq_apply]
  rw [heq]
  exact contDiff_const.sub
    ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff))

/-- Pointwise `C^∞` smoothness of the radial disk weight `w ↦ ((1 - ‖w‖ ^ 2) ^ α : ℂ)` at any point
`z ∈ Metric.ball (0 : ℂ) 1`, for all `α : ℝ`. -/
theorem contDiffAt_one_sub_norm_sq_rpow (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) z := by
  have hne : 1 - ‖z‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos hz).ne'
  have hrpow : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ α) z :=
    contDiff_one_sub_norm_sq.contDiffAt.rpow contDiffAt_const hne
  exact ofRealCLM.contDiff.contDiffAt.comp z hrpow

/-- Smoothness (`ContDiffOn ℝ ∞`) of the radial disk weight `z ↦ ((1 - ‖z‖ ^ 2) ^ α : ℂ)` on the
open unit disk `Metric.ball (0 : ℂ) 1` for every real exponent `α : ℝ`. -/
theorem contDiffOn_one_sub_norm_sq_rpow (α : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ)) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (contDiffAt_one_sub_norm_sq_rpow α hz).contDiffWithinAt

/-- Single-step holomorphic Wirtinger derivative of the radial disk weight on `Metric.ball 0 1`:
`∂_z ((1 - ‖z‖ ^ 2) ^ α) = -α * conj z * (1 - ‖z‖ ^ 2) ^ (α - 1)`. -/
theorem planarWirtingerDeriv_one_sub_norm_sq_rpow (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) z =
      -(α : ℂ) * conj z * (((1 - ‖z‖ ^ 2) ^ (α - 1) : ℝ) : ℂ) := by
  have hne : 1 - ‖z‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos hz).ne'
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α)
      (-α * (1 - ‖z‖ ^ 2) ^ (α - 1)) (‖z‖ ^ 2) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (‖z‖ ^ 2) := by
      simpa using (hasDerivAt_const (‖z‖ ^ 2) (1 : ℝ)).fun_sub (hasDerivAt_id (‖z‖ ^ 2))
    simpa [mul_comm, mul_assoc] using hsub.rpow_const (Or.inl hne)
  rw [planarWirtingerDeriv_ofReal_comp_norm_sq hderiv]
  push_cast
  ring

/-- Single-step antiholomorphic Wirtinger derivative of the radial disk weight on `Metric.ball 0 1`:
`∂_{\bar z} ((1 - ‖z‖ ^ 2) ^ α) = -α * z * (1 - ‖z‖ ^ 2) ^ (α - 1)`. -/
theorem planarWirtingerDerivBar_one_sub_norm_sq_rpow (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) z =
      -(α : ℂ) * z * (((1 - ‖z‖ ^ 2) ^ (α - 1) : ℝ) : ℂ) := by
  have hne : 1 - ‖z‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos hz).ne'
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α)
      (-α * (1 - ‖z‖ ^ 2) ^ (α - 1)) (‖z‖ ^ 2) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (‖z‖ ^ 2) := by
      simpa using (hasDerivAt_const (‖z‖ ^ 2) (1 : ℝ)).fun_sub (hasDerivAt_id (‖z‖ ^ 2))
    simpa [mul_comm, mul_assoc] using hsub.rpow_const (Or.inl hne)
  rw [planarWirtingerDerivBar_ofReal_comp_norm_sq hderiv]
  push_cast
  ring

/-- Iterated antiholomorphic Wirtinger derivative of the radial disk weight on `Metric.ball 0 1`:
`∂_{\bar z}^k ((1 - ‖z‖ ^ 2) ^ α) = (-1)^k (α - k + 1)_k z^k (1 - ‖z‖ ^ 2) ^ (α - k)`. -/
theorem iterate_planarWirtingerDerivBar_one_sub_norm_sq_rpow (k : ℕ) (α : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (planarWirtingerDerivBar^[k] (fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ))) z =
      (-1 : ℂ) ^ k * (((ascPochhammer ℝ k).eval (α - (k : ℝ) + 1) : ℝ) : ℂ) * z ^ k *
        (((1 - ‖z‖ ^ 2) ^ (α - (k : ℝ)) : ℝ) : ℂ) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hev : planarWirtingerDerivBar^[k] (fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ ((-1 : ℂ) ^ k * (((ascPochhammer ℝ k).eval (α - (k : ℝ) + 1) : ℝ) : ℂ)) *
          (w ^ k * (((1 - ‖w‖ ^ 2) ^ (α - (k : ℝ)) : ℝ) : ℂ)) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by rw [ih hw]; ring
    have hpow_diff : DifferentiableAt ℝ (fun w : ℂ ↦ w ^ k) z := by fun_prop
    have hw_diff : DifferentiableAt ℝ
        (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2) ^ (α - (k : ℝ)) : ℝ) : ℂ)) z :=
      (contDiffAt_one_sub_norm_sq_rpow (α - (k : ℝ)) hz).differentiableAt (by simp)
    rw [Function.iterate_succ_apply', hev.planarWirtingerDerivBar,
      planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_fun_mul hpow_diff hw_diff,
      planarWirtingerDerivBar_pow, zero_mul, zero_add,
      planarWirtingerDerivBar_one_sub_norm_sq_rpow (α - (k : ℝ)) hz]
    have hpoch : (ascPochhammer ℝ (k + 1)).eval (α - ((k + 1 : ℕ) : ℝ) + 1) =
        (α - (k : ℝ)) * (ascPochhammer ℝ k).eval (α - (k : ℝ) + 1) := by
      have hadd := ascPochhammer_eval_add 1 k (α - (k : ℝ))
      simp only [ascPochhammer_one, Polynomial.eval_X, Nat.cast_one] at hadd
      rw [show α - ((k + 1 : ℕ) : ℝ) + 1 = α - (k : ℝ) by push_cast; ring,
        show k + 1 = 1 + k by omega]
      exact hadd
    have hpoch_c : (((ascPochhammer ℝ (k + 1)).eval (α - ((k + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) =
        ((α - (k : ℝ) : ℝ) : ℂ) * (((ascPochhammer ℝ k).eval (α - (k : ℝ) + 1) : ℝ) : ℂ) := by
      exact_mod_cast hpoch
    have hexp : α - (k : ℝ) - 1 = α - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hpoch_c, hexp, pow_succ (-1 : ℂ), pow_succ z]
    push_cast
    ring

/-- Iterated holomorphic Wirtinger derivative of the radial disk weight on `Metric.ball 0 1`:
`∂_z^k ((1 - ‖z‖ ^ 2) ^ α) = (-1)^k (α - k + 1)_k (conj z)^k (1 - ‖z‖ ^ 2) ^ (α - k)`. -/
theorem iterate_planarWirtingerDeriv_one_sub_norm_sq_rpow (k : ℕ) (α : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (planarWirtingerDeriv^[k] (fun w ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ))) z =
      (-1 : ℂ) ^ k * (((ascPochhammer ℝ k).eval (α - (k : ℝ) + 1) : ℝ) : ℂ) * conj z ^ k *
        (((1 - ‖z‖ ^ 2) ^ (α - (k : ℝ)) : ℝ) : ℂ) := by
  have h := congrArg conj (iterate_planarWirtingerDerivBar_one_sub_norm_sq_rpow k α hz)
  rw [← iterate_planarWirtingerDeriv_conj_comp] at h
  have hfun : (fun w : ℂ ↦ conj (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) =
      fun w : ℂ ↦ (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ) :=
    funext fun _ ↦ conj_ofReal _
  rw [hfun] at h
  simpa only [map_mul, map_pow, map_neg, map_one, conj_ofReal] using h

end RadialDiskWeight

/-! ### 3. Half-Rodrigues, Full Wirtinger Rodrigues, and Weighted Lowering Identities -/

section RodriguesAndLowering

private lemma descFactorial_mul_sub_factorial_nat {n j : ℕ} (hj : j ≤ n) :
    n.descFactorial j * (n - j)! = n ! := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j < n := Nat.lt_of_succ_le hj
    calc n.descFactorial (j + 1) * (n - (j + 1))!
        = n.descFactorial j * ((n - j) * (n - j - 1)!) := by
            rw [Nat.descFactorial_succ, Nat.sub_add_eq]; ring
      _ = n.descFactorial j * (n - j)! := by
            rw [Nat.mul_factorial_pred (Nat.sub_ne_zero_of_lt hjn)]
      _ = n ! := ih hjn.le

/-- **Holomorphic half-Rodrigues formula** for generalized 2D Zernike polynomials on the open unit
disk `Metric.ball (0 : ℂ) 1`:
`Z_{m,n}^γ(z) = (-1)^m (γ + m + 1)_n (1 - ‖z‖^2)^{-γ} ∂_z^m (w ↦ w^n (1 - ‖w‖^2)^{γ + m})(z)`. -/
theorem zernikePoly_eq_half_rodrigues_left (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ m * (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
        (planarWirtingerDeriv^[m]
          (fun w ↦ w ^ n * (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ)) : ℝ) : ℂ))) z := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hu : ContDiffOn ℝ ∞ (fun w : ℂ ↦ w ^ n) (ball (0 : ℂ) 1) :=
    (contDiff_id.pow n).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ)) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) :=
    contDiffOn_one_sub_norm_sq_rpow (γ + (m : ℝ))
  rw [iterate_planarWirtingerDeriv_fun_mul_of_isOpen m hu hv isOpen_ball hz]
  have htrunc : ∑ j ∈ range (m + 1),
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j] (fun w : ℂ ↦ w ^ n)) z *
          (planarWirtingerDeriv^[m - j]
            (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ)) : ℝ) : ℂ))) z =
      ∑ j ∈ range (min m n + 1),
        (m.choose j : ℂ) * (planarWirtingerDeriv^[j] (fun w : ℂ ↦ w ^ n)) z *
          (planarWirtingerDeriv^[m - j]
            (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ)) : ℝ) : ℂ))) z := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left m n))) fun j hj hnot ↦ ?_
    have hgt : n < j := by
      have := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have : ¬ j ≤ min m n := fun h ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le h))
      omega
    rw [iterate_planarWirtingerDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
  rw [htrunc, zernikePoly_def, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjm : j ≤ m := hle.trans (min_le_left m n)
  have hjn : j ≤ n := hle.trans (min_le_right m n)
  rw [iterate_planarWirtingerDeriv_pow,
    iterate_planarWirtingerDeriv_one_sub_norm_sq_rpow (m - j) (γ + (m : ℝ)) hz]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j) = (-1 : ℂ) ^ j := by
    rw [← pow_add, show m + (m - j) = j + 2 * (m - j) by omega, pow_add, pow_mul]
    norm_num
  have hrpow : (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (γ + (m : ℝ) - ((m - j : ℕ) : ℝ)) : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add hpos, Nat.cast_sub hjm,
      show -γ + (γ + (m : ℝ) - ((m : ℝ) - (j : ℝ))) = (j : ℝ) by ring, Real.rpow_natCast]
  have hpoch_real : (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
      (ascPochhammer ℝ (m - j)).eval (γ + (m : ℝ) - ((m - j : ℕ) : ℝ) + 1) =
      (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) := by
    have hadd := ascPochhammer_eval_add (m - j) n (γ + 1 + (j : ℝ))
    rw [show m - j + n = m + n - j by omega,
      show γ + 1 + (j : ℝ) + ((m - j : ℕ) : ℝ) = γ + (m : ℝ) + 1 by
        rw [Nat.cast_sub hjm]; ring,
      mul_comm] at hadd
    rw [show γ + (m : ℝ) - ((m - j : ℕ) : ℝ) + 1 = γ + 1 + (j : ℝ) by
      rw [Nat.cast_sub hjm]; ring]
    exact hadd.symm
  have hpoch : (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
      (((ascPochhammer ℝ (m - j)).eval (γ + (m : ℝ) - ((m - j : ℕ) : ℝ) + 1) : ℝ) : ℂ) =
      (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hpoch_real
  have hm_eq : (m.choose j : ℂ) * (j ! : ℂ) * ((m - j)! : ℂ) = (m ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
  have hn_eq : (n.descFactorial j : ℂ) * ((n - j)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast descFactorial_mul_sub_factorial_nat hjn
  have hden : (j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero))
      (Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero)
  have hcoef : (m ! : ℂ) * (n ! : ℂ) / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ)) =
      (m.choose j : ℂ) * (n.descFactorial j : ℂ) := by
    rw [div_eq_iff hden, ← hm_eq, ← hn_eq]; ring
  calc (m ! : ℂ) * (n ! : ℂ) *
        ((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) /
          ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ)) *
          (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j))
      = ((m ! : ℂ) * (n ! : ℂ) / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
          ((-1 : ℂ) ^ j) *
          (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j) := by ring
    _ = _ := by rw [hcoef, ← hsign, ← hpoch, ← hrpow]; ring

/-- **Antiholomorphic half-Rodrigues formula** for generalized 2D Zernike polynomials on the open
unit disk `Metric.ball (0 : ℂ) 1`:
`Z_{m,n}^γ(z) = (-1)^n (γ + n + 1)_m (1 - ‖z‖^2)^{-γ}
  ∂_{\bar z}^n (w ↦ \bar w^m (1 - ‖w‖^2)^{γ + n})(z)`. -/
theorem zernikePoly_eq_half_rodrigues_right (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ n * (((ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
        (planarWirtingerDerivBar^[n]
          (fun w ↦ conj w ^ m * (((1 - ‖w‖ ^ 2) ^ (γ + (n : ℝ)) : ℝ) : ℂ))) z := by
  have h := congrArg conj (zernikePoly_eq_half_rodrigues_left γ n m hz)
  rw [conj_zernikePoly] at h
  simp only [map_mul, map_pow, map_neg, map_one, conj_ofReal] at h
  rw [← iterate_planarWirtingerDerivBar_conj_comp] at h
  have hfun : (fun w : ℂ ↦ conj (w ^ m * (((1 - ‖w‖ ^ 2) ^ (γ + (n : ℝ)) : ℝ) : ℂ))) =
      fun w : ℂ ↦ conj w ^ m * (((1 - ‖w‖ ^ 2) ^ (γ + (n : ℝ)) : ℝ) : ℂ) :=
    funext fun _ ↦ by simp [conj_ofReal]
  rwa [hfun] at h

/-- **Full Wirtinger Rodrigues formula** for generalized 2D Zernike polynomials on the open unit
disk `Metric.ball (0 : ℂ) 1`:
`Z_{m,n}^γ(z) = (-1)^{m + n} (1 - ‖z‖^2)^{-γ} ∂_z^m ∂_{\bar z}^n ((1 - ‖z‖^2)^{γ + m + n})`. -/
theorem zernikePoly_eq_rodrigues (γ : ℝ) (m n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ (m + n) * (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
        (planarWirtingerDeriv^[m]
          (planarWirtingerDerivBar^[n]
            (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ) + (n : ℝ)) : ℝ) : ℂ)))) z := by
  have hev : planarWirtingerDerivBar^[n]
        (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ) + (n : ℝ)) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ ((-1 : ℂ) ^ n * (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ)) *
        (w ^ n * (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ)) : ℝ) : ℂ)) := by
    refine eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ?_
    rw [iterate_planarWirtingerDerivBar_one_sub_norm_sq_rpow n (γ + (m : ℝ) + (n : ℝ)) hw,
      show γ + (m : ℝ) + (n : ℝ) - (n : ℝ) + 1 = γ + (m : ℝ) + 1 by ring,
      show γ + (m : ℝ) + (n : ℝ) - (n : ℝ) = γ + (m : ℝ) by ring]
    ring
  rw [hev.iterate_planarWirtingerDeriv m,
    congrFun (iterate_planarWirtingerDeriv_const_mul m _ _) z,
    zernikePoly_eq_half_rodrigues_left γ m n hz]
  have hsign : (-1 : ℂ) ^ (m + n) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ m := by
    rw [← pow_add, show m + n + n = m + 2 * n by omega, pow_add, pow_mul]
    norm_num
  linear_combination ((((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
    (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
    (planarWirtingerDeriv^[m]
      (fun w ↦ w ^ n * (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ)) : ℝ) : ℂ))) z) * hsign.symm

/-- **Commuted full Wirtinger Rodrigues formula** for generalized 2D Zernike polynomials on the open
unit disk `Metric.ball (0 : ℂ) 1`:
`Z_{m,n}^γ(z) = (-1)^{m + n} (1 - ‖z‖^2)^{-γ} ∂_{\bar z}^n ∂_z^m ((1 - ‖z‖^2)^{γ + m + n})`. -/
theorem zernikePoly_eq_rodrigues_comm (γ : ℝ) (m n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ (m + n) * (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
        (planarWirtingerDerivBar^[n]
          (planarWirtingerDeriv^[m]
            (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + (m : ℝ) + (n : ℝ)) : ℝ) : ℂ)))) z := by
  rw [zernikePoly_eq_rodrigues γ m n hz,
    iterate_planarWirtingerDeriv_iterate_planarWirtingerDerivBar_eqOn_of_isOpen m n
      (contDiffOn_one_sub_norm_sq_rpow (γ + (m : ℝ) + (n : ℝ))) isOpen_ball hz]

/-- **Holomorphic weighted Wirtinger potential lowering identity** on `Metric.ball (0 : ℂ) 1`:
`∂_z ((1 - ‖z‖ ^ 2) ^ (γ + 1) * Z_{m,n}^{γ + 1}(z)) = -(1 - ‖z‖ ^ 2) ^ γ * Z_{m + 1, n}^γ(z)`. -/
theorem planarWirtingerDeriv_weight_mul_zernikePoly (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv
        (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m n w) z =
      -(((1 - ‖z‖ ^ 2) ^ γ : ℝ) : ℂ) * zernikePoly γ (m + 1) n z := by
  have hev : (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m n w) =ᶠ[𝓝 z]
      fun w ↦ (-1 : ℂ) ^ (m + n) *
        (planarWirtingerDeriv^[m]
          (planarWirtingerDerivBar^[n]
            (fun u ↦ (((1 - ‖u‖ ^ 2) ^ (γ + ((m + 1 : ℕ) : ℝ) + (n : ℝ)) : ℝ) : ℂ)))) w := by
    refine eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ?_
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw
    have hcancel : (((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
        (((1 - ‖w‖ ^ 2) ^ (-(γ + 1)) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, ofReal_one]
    rw [zernikePoly_eq_rodrigues (γ + 1) m n hw,
      show γ + 1 + (m : ℝ) + (n : ℝ) = γ + ((m + 1 : ℕ) : ℝ) + (n : ℝ) by push_cast; ring]
    linear_combination ((-1 : ℂ) ^ (m + n) *
      (planarWirtingerDeriv^[m]
        (planarWirtingerDerivBar^[n]
          (fun u ↦ (((1 - ‖u‖ ^ 2) ^ (γ + ((m + 1 : ℕ) : ℝ) + (n : ℝ)) : ℝ) : ℂ)))) w) * hcancel
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hz_cancel : (((1 - ‖z‖ ^ 2) ^ γ : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero, ofReal_one]
  rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_const_mul,
    ← Function.iterate_succ_apply' planarWirtingerDeriv m,
    zernikePoly_eq_rodrigues γ (m + 1) n hz]
  have hsign : -((-1 : ℂ) ^ (m + 1 + n)) = (-1 : ℂ) ^ (m + n) := by
    rw [show m + 1 + n = (m + n) + 1 by omega, pow_succ]
    ring
  linear_combination ((-1 : ℂ) ^ (m + 1 + n) *
    (planarWirtingerDeriv^[m + 1]
      (planarWirtingerDerivBar^[n]
        (fun u ↦ (((1 - ‖u‖ ^ 2) ^ (γ + ((m + 1 : ℕ) : ℝ) + (n : ℝ)) : ℝ) : ℂ)))) z) * hz_cancel +
    ((planarWirtingerDeriv^[m + 1]
      (planarWirtingerDerivBar^[n]
        (fun u ↦ (((1 - ‖u‖ ^ 2) ^ (γ + ((m + 1 : ℕ) : ℝ) + (n : ℝ)) : ℝ) : ℂ)))) z) * hsign.symm

/-- **Antiholomorphic weighted Wirtinger potential lowering identity** on `Metric.ball (0 : ℂ) 1`:
`∂_{\bar z} ((1 - ‖z‖^2)^{γ + 1} * Z_{m,n}^{γ + 1}(z)) = -(1 - ‖z‖^2)^γ * Z_{m, n + 1}^γ(z)`. -/
theorem planarWirtingerDerivBar_weight_mul_zernikePoly (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar
        (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m n w) z =
      -(((1 - ‖z‖ ^ 2) ^ γ : ℝ) : ℂ) * zernikePoly γ m (n + 1) z := by
  have h := congrArg conj (planarWirtingerDeriv_weight_mul_zernikePoly γ n m hz)
  rw [← planarWirtingerDerivBar_conj_comp] at h
  have hfun : (fun w : ℂ ↦ conj ((((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
        zernikePoly (γ + 1) n m w)) =
      fun w : ℂ ↦ (((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m n w :=
    funext fun _ ↦ by simp [conj_ofReal, conj_zernikePoly]
  rw [hfun] at h
  simpa only [map_neg, map_mul, conj_ofReal, conj_zernikePoly] using h

end RodriguesAndLowering

/-! ### 4. Zernike-to-Complex-Hermite Parabolic Scaling Contraction -/

section HermiteScalingLimit

private lemma tendsto_ascPochhammer_sq_add_div_pow (d : ℝ) (k : ℕ) :
    Tendsto (fun ρ : ℝ ↦ (ascPochhammer ℝ k).eval (ρ ^ 2 + d) / (ρ ^ 2) ^ k) atTop (𝓝 1) := by
  have hbase : Tendsto (fun t : ℝ ↦ (ascPochhammer ℝ k).eval (t + d) / t ^ k) atTop (𝓝 1) := by
    induction k with
    | zero =>
      simp only [ascPochhammer_zero, Polynomial.eval_one, pow_zero, div_one]
      exact tendsto_const_nhds
    | succ l ih =>
      have hfac : Tendsto (fun t : ℝ ↦ 1 + (d + (l : ℝ)) / t) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := d + (l : ℝ))).div_atTop tendsto_id)
      have hmul : Tendsto (fun t : ℝ ↦ ((ascPochhammer ℝ l).eval (t + d) / t ^ l) *
          (1 + (d + (l : ℝ)) / t)) atTop (𝓝 1) := by
        simpa using ih.mul hfac
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [ascPochhammer_succ_eval, pow_succ]
      field_simp [ht.ne']
      ring
  exact hbase.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun ρ ↦ ∑ i ∈ s, f i ρ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha]
    simpa using (hf a (mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma abs_one_sub_pow_sub_one_le (j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t) ^ j - 1| ≤ (j : ℝ) * t := by
  have hle1 : (1 - t) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hge : 1 - (j : ℝ) * t ≤ (1 - t) ^ j := by
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -t) (by linarith) j
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **Zernike-to-complex-Hermite parabolic scaling contraction on compact sets**:
for every `m, n : ℕ` and every compact subset `K ⊆ ℂ`,
`ρ^{-(m + n)} * Z_{m,n}^{ρ^2}(z / ρ) → H_{m,n}(z)` uniformly for `z ∈ K` as `ρ → +∞`. -/
theorem tendstoUniformlyOn_zernikePoly_div_pow_complexHermitePoly (m n : ℕ) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (ρ : ℝ) (z : ℂ) ↦ zernikePoly (ρ ^ 2) m n (z / (ρ : ℂ)) / (ρ : ℂ) ^ (m + n))
      (complexHermitePoly m n) atTop K := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set B : ℝ := max R 0
  have hKB : ∀ z ∈ K, ‖z‖ ≤ B := fun z hz ↦ by
    have h1 : ‖z‖ ≤ R := by simpa using hKR hz
    exact h1.trans (le_max_left R 0)
  let c : ℕ → ℂ := fun j ↦
    (m ! : ℂ) * (n ! : ℂ) * ((-1 : ℂ) ^ j / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ)))
  let a : ℕ → ℝ → ℝ := fun j ρ ↦
    (ascPochhammer ℝ (m + n - j)).eval (ρ ^ 2 + (1 + (j : ℝ))) / (ρ ^ 2) ^ (m + n - j)
  let E : ℝ → ℝ := fun ρ ↦
    ∑ j ∈ range (min m n + 1),
      ‖c j‖ * B ^ (m - j) * B ^ (n - j) *
        (|a j ρ| * ((j : ℝ) * (B ^ 2 / ρ ^ 2)) + |a j ρ - 1|)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (range (min m n + 1)) fun j _ ↦ ?_
    have ha1 : Tendsto (a j) atTop (𝓝 1) :=
      tendsto_ascPochhammer_sq_add_div_pow (1 + (j : ℝ)) (m + n - j)
    have ha_sub : Tendsto (fun ρ ↦ |a j ρ - 1|) atTop (𝓝 0) := by
      simpa using (ha1.sub_const 1).abs
    have hsq0 : Tendsto (fun ρ : ℝ ↦ (j : ℝ) * (B ^ 2 / ρ ^ 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := B ^ 2)).div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (j : ℝ)
    have hinter : Tendsto (fun ρ ↦ |a j ρ| * ((j : ℝ) * (B ^ 2 / ρ ^ 2)) + |a j ρ - 1|)
        atTop (𝓝 0) := by
      simpa using (ha1.abs.mul hsq0).add ha_sub
    simpa using hinter.const_mul (‖c j‖ * B ^ (m - j) * B ^ (n - j))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (B + 1), hE_lim.eventually (gt_mem_nhds hε)] with ρ hρB hρE
    z hzK
  have hρ_pos : 0 < ρ := by linarith [le_max_right R 0]
  have hzB : ‖z‖ ≤ B := hKB z hzK
  have hdecomp : zernikePoly (ρ ^ 2) m n (z / (ρ : ℂ)) / (ρ : ℂ) ^ (m + n) -
        complexHermitePoly m n z =
      ∑ j ∈ range (min m n + 1),
        c j * conj z ^ (m - j) * z ^ (n - j) *
          (((a j ρ * (1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1 : ℝ) : ℂ)) := by
    rw [zernikePoly_def, congrFun (complexHermitePoly_def m n) z, mul_sum, mul_sum, sum_div,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hnorm_div : ‖z / (ρ : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / ρ ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, div_pow]
    have hpow_comb : (ρ : ℂ) ^ (m - j) * (ρ : ℂ) ^ (n - j) * (ρ : ℂ) ^ (m + n) =
        (((ρ ^ 2) ^ (m + n - j) : ℝ) : ℂ) := by
      have hjm : j ≤ m := hle.trans (min_le_left m n)
      have hjn : j ≤ n := hle.trans (min_le_right m n)
      rw [ofReal_pow, ofReal_pow, ← pow_mul, ← pow_add, ← pow_add,
        show m - j + (n - j) + (m + n) = 2 * (m + n - j) by omega]
    rw [hnorm_div, map_div₀, conj_ofReal, div_pow, div_pow]
    have hpoch_shift : ρ ^ 2 + 1 + (j : ℝ) = ρ ^ 2 + (1 + (j : ℝ)) := by ring
    have ha_c : ((a j ρ : ℝ) : ℂ) =
        (((ascPochhammer ℝ (m + n - j)).eval (ρ ^ 2 + 1 + (j : ℝ)) : ℝ) : ℂ) /
          (((ρ ^ 2) ^ (m + n - j) : ℝ) : ℂ) := by
      simp only [a, hpoch_shift, ofReal_div]
    rw [ofReal_sub, ofReal_mul, ofReal_one, ha_c, ← hpow_comb]
    dsimp only [c]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [dist_eq_norm_sub', hdecomp]
  calc ‖∑ j ∈ range (min m n + 1),
          c j * conj z ^ (m - j) * z ^ (n - j) *
            (((a j ρ * (1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1 : ℝ) : ℂ))‖
      ≤ ∑ j ∈ range (min m n + 1),
          ‖c j * conj z ^ (m - j) * z ^ (n - j) *
            (((a j ρ * (1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1 : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ E ρ := by
        refine sum_le_sum fun j _ ↦ ?_
        simp only [norm_mul, norm_pow, norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have ht0 : 0 ≤ ‖z‖ ^ 2 / ρ ^ 2 := by positivity
        have htB : ‖z‖ ^ 2 / ρ ^ 2 ≤ B ^ 2 / ρ ^ 2 := by
          gcongr
        have ht1 : ‖z‖ ^ 2 / ρ ^ 2 ≤ 1 := by
          have hBρ : B ≤ ρ := by linarith
          have hsq_le : ‖z‖ ^ 2 ≤ ρ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg z) (hzB.trans hBρ) 2
          rwa [div_le_one (by positivity)]
        have hscal : |a j ρ * (1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1| ≤
            |a j ρ| * ((j : ℝ) * (B ^ 2 / ρ ^ 2)) + |a j ρ - 1| := by
          calc |a j ρ * (1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1|
              = |a j ρ * ((1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1) + (a j ρ - 1)| := by ring_nf
            _ ≤ |a j ρ * ((1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1)| + |a j ρ - 1| := abs_add_le _ _
            _ = |a j ρ| * |(1 - ‖z‖ ^ 2 / ρ ^ 2) ^ j - 1| + |a j ρ - 1| := by rw [abs_mul]
            _ ≤ |a j ρ| * ((j : ℝ) * (‖z‖ ^ 2 / ρ ^ 2)) + |a j ρ - 1| := by
                  gcongr
                  exact abs_one_sub_pow_sub_one_le j ht0 ht1
            _ ≤ |a j ρ| * ((j : ℝ) * (B ^ 2 / ρ ^ 2)) + |a j ρ - 1| := by gcongr
        have hz_pow1 : ‖z‖ ^ (m - j) ≤ B ^ (m - j) :=
          pow_le_pow_left₀ (norm_nonneg z) hzB _
        have hz_pow2 : ‖z‖ ^ (n - j) ≤ B ^ (n - j) :=
          pow_le_pow_left₀ (norm_nonneg z) hzB _
        gcongr
    _ < ε := hρE

/-- **Pointwise Zernike-to-complex-Hermite parabolic scaling contraction**:
for every `m, n : ℕ` and `z : ℂ`,
`ρ^{-(m + n)} * Z_{m,n}^{ρ^2}(z / ρ) → H_{m,n}(z)` as `ρ → +∞`. -/
theorem tendsto_zernikePoly_div_pow_complexHermitePoly (m n : ℕ) (z : ℂ) :
    Tendsto
      (fun ρ : ℝ ↦ zernikePoly (ρ ^ 2) m n (z / (ρ : ℂ)) / (ρ : ℂ) ^ (m + n))
      atTop (𝓝 (complexHermitePoly m n z)) :=
  (tendstoUniformlyOn_zernikePoly_div_pow_complexHermitePoly m n
    (isCompact_singleton (x := z))).tendsto_at (mem_singleton z)

end HermiteScalingLimit

end Complex
