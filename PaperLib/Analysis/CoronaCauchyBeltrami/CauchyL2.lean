module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchySchur
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyTesting
import PaperLib.Analysis.Harmonic.DyadicCarleson.Embedding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform $L^2(\mathbb{R})$ Boundedness of the Smooth Cauchy Operator on Lipschitz Graphs

This module completes the $T(1)$ proof of uniform $L^2(\mathbb{R})$ boundedness for the smooth
truncated Cauchy singular integral `Complex.lipschitzCauchyOp` on any $L_0$-Lipschitz graph
$\{t + i \varphi(t) : t \in \mathbb{R}\}$, with operator norm depending only on $L_0$ and
independent of the truncation scale $\varepsilon > 0$.

Combining:
1. the testing bound on interval indicators from `CauchyTesting`,
2. the dyadic Carleson packing estimate for the Haar coefficients of
   $T_{\varphi, \varepsilon}(\mathbf{1}_W)$,
3. the dyadic Carleson embedding theorem (`MeasureTheory.tsum_mul_setLAverage_rpow_le_lintegral`)
   transferred to $\mathbb{R}$ via `MeasureTheory.volume_preserving_funUnique`, and
4. the disjoint and nested off-diagonal Schur bounds from `CauchySchur`,

we establish a uniform bilinear bound on finite dyadic Haar polynomials, deduce the
$L^2(\mathbb{R})$ bound on finite Haar polynomials by self-approximation, and extend to all
$f \in L^2(\mathbb{R})$ by Haar density and Fatou's lemma.

## Main declarations

* `Complex.integrable_smoothCauchyKernel_lipschitz_mul`,
  `Complex.lipschitzCauchyOp_add_of_memLp`, `Complex.lipschitzCauchyOp_sub_of_memLp`,
  `Complex.lipschitzCauchyOp_const_mul`: $L^2$-linearity of `Complex.lipschitzCauchyOp`.
* `Complex.carlesonPackingConst`, `Complex.carleson_packing_lipschitzCauchyOp_indicator`:
  dyadic Carleson packing bound for Haar coefficients of $T_{\varphi, \varepsilon}(\mathbf{1}_W)$.
* `Complex.lipschitzCauchyL2Const`, `Complex.lipschitzCauchyL2Const_nonneg`: explicit
  scale-independent $L^2(\mathbb{R})$ operator bound depending only on $L_0$.
* `Complex.eLpNorm_lipschitzCauchyOp_le`, `Complex.memLp_two_lipschitzCauchyOp`: uniform
  $L^2(\mathbb{R})$ boundedness of `Complex.lipschitzCauchyOp φ ε` for every $L_0$-Lipschitz
  function $\varphi$ and every $\varepsilon > 0$.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. $L^2$ kernel integrability and linearity of `lipschitzCauchyOp` -/

/-- For every $f \in L^2(\mathbb{R})$ and $x \in \mathbb{R}$, the smooth Cauchy kernel against
$f$ is integrable on $\mathbb{R}$. -/
theorem integrable_smoothCauchyKernel_lipschitz_mul {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y) volume := by
  have hγ : Continuous (lipschitzGraphPt φ) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have hK_cont : Continuous (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)) :=
    (continuous_smoothCauchyKernel hε).comp (hγ.sub continuous_const)
  have hK_mem : MemLp (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hK_cont.aestronglyMeasurable]
    have hfin : ∫⁻ y : ℝ,
        ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ ^ (2 : ℝ) < ∞ := by
      simpa only [ENNReal.rpow_two] using
        (lintegral_sq_smoothCauchyKernel_lipschitz_le φ hε x).trans_lt ENNReal.ofReal_lt_top
    simpa [ENNReal.toReal_ofNat] using ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  exact hK_mem.integrable_mul hf

theorem lipschitzCauchyOp_add_of_memLp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ) :
    lipschitzCauchyOp φ ε (fun y ↦ f y + g y) x =
      lipschitzCauchyOp φ ε f x + lipschitzCauchyOp φ ε g x := by
  rw [lipschitzCauchyOp_def, lipschitzCauchyOp_def, lipschitzCauchyOp_def]
  have hfun : (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * (f y + g y)) =
      fun y ↦ smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y +
        smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * g y := by
    ext y; ring
  rw [hfun]
  exact integral_add (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hf x)
    (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hg x)

theorem lipschitzCauchyOp_sub_of_memLp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ) :
    lipschitzCauchyOp φ ε (fun y ↦ f y - g y) x =
      lipschitzCauchyOp φ ε f x - lipschitzCauchyOp φ ε g x := by
  rw [lipschitzCauchyOp_def, lipschitzCauchyOp_def, lipschitzCauchyOp_def]
  have hfun : (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * (f y - g y)) =
      fun y ↦ smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y -
        smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * g y := by
    ext y; ring
  rw [hfun]
  exact integral_sub (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hf x)
    (integrable_smoothCauchyKernel_lipschitz_mul hφ hε hg x)

theorem lipschitzCauchyOp_const_mul (φ : ℝ → ℝ) (ε : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    lipschitzCauchyOp φ ε (fun y ↦ c * f y) x = c * lipschitzCauchyOp φ ε f x := by
  rw [lipschitzCauchyOp_def, lipschitzCauchyOp_def, ← integral_const_mul]
  congr 1; ext y; ring

theorem lipschitzCauchyOp_finset_sum_of_memLp {ι : Type*} {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, MemLp (f i) 2 volume) (x : ℝ) :
    lipschitzCauchyOp φ ε (fun y ↦ ∑ i ∈ S, f i y) x =
      ∑ i ∈ S, lipschitzCauchyOp φ ε (f i) x := by
  rw [lipschitzCauchyOp_def]
  have hfun : (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * ∑ i ∈ S, f i y) =
      fun y ↦ ∑ i ∈ S,
        smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f i y := by
    ext y; rw [Finset.mul_sum]
  rw [hfun]
  exact integral_finsetSum S fun i hi ↦
    integrable_smoothCauchyKernel_lipschitz_mul hφ hε (hf i hi) x

private lemma memLp_two_indicator_const {E : Set ℝ} (hE : MeasurableSet E)
    (hfin : volume E < ∞) (c : ℂ) :
    MemLp (Set.indicator E (fun _ : ℝ ↦ c)) 2 volume := by
  have hmeas : Measurable (Set.indicator E (fun _ : ℝ ↦ c)) := measurable_const.indicator hE
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ ‖Set.indicator E (fun _ : ℝ ↦ c) x‖ ^ 2) =
      Set.indicator E (fun _ : ℝ ↦ ‖c‖ ^ 2) := by
    ext x; by_cases hx : x ∈ E <;> simp [hx]
  rw [heq]
  exact (integrableOn_const (hs := hfin.ne)).integrable_indicator hE

private lemma memLp_two_finset_haarFun (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    MemLp (fun x : ℝ ↦ ∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)) 2 volume :=
  memLp_finsetSum S fun q _ ↦ (memLp_two_haarFun q.1 q.2).const_mul (a q)

/-! ### 2. Dyadic Carleson packing for Haar coefficients of $T(\mathbf{1}_W)$ -/

private lemma sum_quarter_pow_le (D : ℕ) :
    ∑ d ∈ Finset.range D, (1 / 4 : ℝ) ^ d ≤ 2 := by
  have hid : ∀ n : ℕ, (∑ d ∈ Finset.range n, (1 / 4 : ℝ) ^ d) +
      (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ n = 4 / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hnn : (0 : ℝ) ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ D := by positivity
  linarith [hid D]

/-- Explicit scale-independent Carleson packing constant for the Haar coefficients of
$T_{\varphi, \varepsilon}(\mathbf{1}_{[-R, R]})$. -/
noncomputable def carlesonPackingConst (L₀ : ℝ≥0) : ℝ :=
  2 * ((104 * (L₀ : ℝ) ^ 2 + 64) * (4 * (1 + (L₀ : ℝ)) + 1) + 18)

theorem carlesonPackingConst_def (L₀ : ℝ≥0) :
    carlesonPackingConst L₀ =
      2 * ((104 * (L₀ : ℝ) ^ 2 + 64) * (4 * (1 + (L₀ : ℝ)) + 1) + 18) := rfl

theorem carlesonPackingConst_nonneg (L₀ : ℝ≥0) : 0 ≤ carlesonPackingConst L₀ := by
  unfold carlesonPackingConst; positivity

/-- **Dyadic Carleson packing bound** for the Haar coefficients
$\beta(q) = \int T_{\varphi, \varepsilon}(\mathbf{1}_{[-R, R]})(y)\, h_q(y)\, dy$ over any finite
family $S$ of dyadic intervals inside $[-R, R]$. -/
theorem carleson_packing_lipschitzCauchyOp_indicator {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (S : Finset (ℤ × ℤ))
    (hSW : ∀ q ∈ S, dyadicIco q.1 q.2 ⊆ Set.Icc (-R) R) (k₀ m₀ : ℤ) :
    ∑ q ∈ S.filter (fun q ↦ dyadicSub q (k₀, m₀)),
        ‖∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))) y *
          (haarFun q.1 q.2 y : ℂ)‖ ^ 2 ≤
      carlesonPackingConst L₀ * (2 : ℝ) ^ k₀ := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set W : Set ℝ := Set.Icc (-R) R
  set F := S.filter (fun q ↦ dyadicSub q (k₀, m₀))
  set a₀ : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ k₀
  set b₀ : ℝ := ((m₀ : ℝ) + 1) * (2 : ℝ) ^ k₀
  set a' : ℝ := max (-R) (a₀ - 2 * L₁ * (2 : ℝ) ^ k₀)
  set b' : ℝ := min R (b₀ + 2 * L₁ * (2 : ℝ) ^ k₀)
  have h2k₀ : (0 : ℝ) < (2 : ℝ) ^ k₀ := zpow_pos two_pos k₀
  have hL₁ : 1 ≤ L₁ := by simp [L₁]
  by_cases hab' : a' ≤ b'
  · set W' : Set ℝ := Set.Icc a' b'
    have hW'_sub_W : W' ⊆ W := fun x hx ↦
      ⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
    have hF_sub_W' : ∀ q ∈ F, dyadicIco q.1 q.2 ⊆ W' := by
      intro q hq x hx
      have hqS := (Finset.mem_filter.mp hq).1
      have hqQ := dyadicSub_iff.mp (Finset.mem_filter.mp hq).2 hx
      have hxW := hSW q hqS hx
      refine ⟨max_le hxW.1 ?_, le_min hxW.2 ?_⟩
      · have : a₀ ≤ x := hqQ.1
        linarith [show (0 : ℝ) ≤ 2 * L₁ * (2 : ℝ) ^ k₀ by positivity]
      · have : x < b₀ := hqQ.2
        linarith [show (0 : ℝ) ≤ 2 * L₁ * (2 : ℝ) ^ k₀ by positivity]
    have hlen_W' : b' - a' ≤ (4 * L₁ + 1) * (2 : ℝ) ^ k₀ := by
      have h1 : a₀ - 2 * L₁ * (2 : ℝ) ^ k₀ ≤ a' := le_max_right _ _
      have h2 : b' ≤ b₀ + 2 * L₁ * (2 : ℝ) ^ k₀ := min_le_right _ _
      dsimp [a₀, b₀] at h1 h2
      linarith
    have hW_mem : MemLp (Set.indicator W (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
      memLp_two_indicator_const measurableSet_Icc measure_Icc_lt_top 1
    have hW'_mem : MemLp (Set.indicator W' (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
      memLp_two_indicator_const measurableSet_Icc measure_Icc_lt_top 1
    have hWd_meas : MeasurableSet (W \ W') := measurableSet_Icc.diff measurableSet_Icc
    have hWd_mem : MemLp (Set.indicator (W \ W') (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
      memLp_two_indicator_const hWd_meas
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_Icc_lt_top) 1
    have hTW'_mem :
        MemLp (lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ)))) 2 volume := by
      refine memLp_two_lipschitzCauchyOp_of_compact_bdd hφ hε
        (measurable_const.indicator measurableSet_Icc) (show (0 : ℝ) ≤ 1 by norm_num) hR
        (fun y ↦ by by_cases hy : y ∈ W' <;> simp [hy])
        (fun y hy ↦ Set.indicator_of_notMem (fun hy' ↦ by
          have := abs_le.mpr (hW'_sub_W hy'); linarith) _)
    have hTWd_mem :
        MemLp (lipschitzCauchyOp φ ε (Set.indicator (W \ W') (fun _ ↦ (1 : ℂ)))) 2 volume := by
      refine memLp_two_lipschitzCauchyOp_of_compact_bdd hφ hε
        (measurable_const.indicator hWd_meas) (show (0 : ℝ) ≤ 1 by norm_num) hR
        (fun y ↦ by by_cases hy : y ∈ W \ W' <;> simp [hy])
        (fun y hy ↦ Set.indicator_of_notMem (fun hy' ↦ by
          have := abs_le.mpr hy'.1; linarith) _)
    have hT_split : ∀ y : ℝ,
        lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y =
          lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ))) y +
            lipschitzCauchyOp φ ε (Set.indicator (W \ W') (fun _ ↦ (1 : ℂ))) y := by
      intro y
      have h1 : Set.indicator W (fun _ : ℝ ↦ (1 : ℂ)) =
          fun t ↦ Set.indicator W' (fun _ ↦ (1 : ℂ)) t +
            Set.indicator (W \ W') (fun _ ↦ (1 : ℂ)) t := by
        ext t
        by_cases ht' : t ∈ W'
        · have htW : t ∈ W := hW'_sub_W ht'
          have htd : t ∉ W \ W' := fun h ↦ h.2 ht'
          rw [Set.indicator_of_mem htW, Set.indicator_of_mem ht', Set.indicator_of_notMem htd,
            add_zero]
        · by_cases htW : t ∈ W
          · have htd : t ∈ W \ W' := ⟨htW, ht'⟩
            rw [Set.indicator_of_mem htW, Set.indicator_of_notMem ht', Set.indicator_of_mem htd,
              zero_add]
          · have htd : t ∉ W \ W' := fun h ↦ htW h.1
            rw [Set.indicator_of_notMem htW, Set.indicator_of_notMem ht',
              Set.indicator_of_notMem htd, add_zero]
      rw [h1]
      exact lipschitzCauchyOp_add_of_memLp hφ hε hW'_mem hWd_mem y
    set β_near : ℤ × ℤ → ℂ := fun q ↦
      ∫ y : ℝ, Set.indicator W' (lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ)))) y *
        (haarFun q.1 q.2 y : ℂ)
    set β_far : ℤ × ℤ → ℂ := fun q ↦
      ∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator (W \ W') (fun _ ↦ (1 : ℂ))) y *
        (haarFun q.1 q.2 y : ℂ)
    have hβ_split : ∀ q ∈ F,
        ∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y *
          (haarFun q.1 q.2 y : ℂ) = β_near q + β_far q := by
      intro q hq
      have hint1 : Integrable (fun y : ℝ ↦
          lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ))) y *
            (haarFun q.1 q.2 y : ℂ)) volume :=
        hTW'_mem.integrable_mul (memLp_two_haarFun q.1 q.2)
      have hint2 : Integrable (fun y : ℝ ↦
          lipschitzCauchyOp φ ε (Set.indicator (W \ W') (fun _ ↦ (1 : ℂ))) y *
            (haarFun q.1 q.2 y : ℂ)) volume :=
        hTWd_mem.integrable_mul (memLp_two_haarFun q.1 q.2)
      have hfun : (fun y : ℝ ↦ lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y *
            (haarFun q.1 q.2 y : ℂ)) =
          fun y ↦ lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ))) y *
            (haarFun q.1 q.2 y : ℂ) +
            lipschitzCauchyOp φ ε (Set.indicator (W \ W') (fun _ ↦ (1 : ℂ))) y *
              (haarFun q.1 q.2 y : ℂ) := by
        ext y; rw [hT_split y, add_mul]
      rw [hfun, integral_add hint1 hint2]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ dyadicIco q.1 q.2
      · rw [Set.indicator_of_mem (hF_sub_W' q hq hy)]
      · rw [haarFun_eq_zero_of_not_mem hy, Complex.ofReal_zero, mul_zero, mul_zero]
    have hnear_sum : ∑ q ∈ F, ‖β_near q‖ ^ 2 ≤
        (104 * (L₀ : ℝ) ^ 2 + 64) * (4 * L₁ + 1) * (2 : ℝ) ^ k₀ := by
      have hf_mem : MemLp
          (Set.indicator W' (lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ)))))
          2 volume := hTW'_mem.indicator measurableSet_Icc.nullMeasurableSet
      have hbess := bessel_haarFun F hf_mem
      have htest := lintegral_enorm_sq_lipschitzCauchyOp_indicator_le hφ hε hab'
      have hint_sq : Integrable (fun x : ℝ ↦
          ‖Set.indicator W' (lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ)))) x‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem
      have hofReal : ENNReal.ofReal (∫ x : ℝ,
            ‖Set.indicator W'
              (lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ)))) x‖ ^ 2) =
          ∫⁻ x in W',
            ‖lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ))) x‖ₑ ^ 2 := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
          ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ W'
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero,
            zero_pow two_ne_zero, ENNReal.ofReal_zero]
      have hint_le : ∫ x : ℝ,
            ‖Set.indicator W' (lipschitzCauchyOp φ ε (Set.indicator W' (fun _ ↦ (1 : ℂ)))) x‖ ^ 2 ≤
          (104 * (L₀ : ℝ) ^ 2 + 64) * (b' - a') := by
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (sub_nonneg.mpr hab')),
          hofReal]
        exact htest
      calc ∑ q ∈ F, ‖β_near q‖ ^ 2
          ≤ (104 * (L₀ : ℝ) ^ 2 + 64) * (b' - a') := hbess.trans hint_le
        _ ≤ (104 * (L₀ : ℝ) ^ 2 + 64) * ((4 * L₁ + 1) * (2 : ℝ) ^ k₀) :=
            mul_le_mul_of_nonneg_left hlen_W' (by positivity)
        _ = (104 * (L₀ : ℝ) ^ 2 + 64) * (4 * L₁ + 1) * (2 : ℝ) ^ k₀ := by ring
    have hfar_pt : ∀ q ∈ F,
        ‖β_far q‖ ≤ 3 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀ := by
      intro q hq
      have hqsub : dyadicSub q (k₀, m₀) := (Finset.mem_filter.mp hq).2
      have hk_le : q.1 ≤ k₀ := hqsub.1
      have h2q : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos q.1
      have h2q_le : (2 : ℝ) ^ q.1 ≤ (2 : ℝ) ^ k₀ :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
      set c_q : ℝ := ((q.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ q.1
      have hcq_mem : c_q ∈ dyadicIco k₀ m₀ := by
        refine dyadicSub_iff.mp hqsub ?_
        rw [dyadicIco_def, Set.mem_Ico]
        exact ⟨by dsimp [c_q]; linarith, by dsimp [c_q]; linarith⟩
      have hskew : β_far q = -∫ x in W \ W',
          lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x := by
        obtain ⟨Rq, hRq, hsupp_q⟩ := haarFun_supp_bound q
        set M' : ℝ := max 1 (Real.sqrt ((2 : ℝ) ^ q.1))⁻¹
        have hg_meas : Measurable (fun z : ℝ ↦ (haarFun q.1 q.2 z : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_haarFun q.1 q.2)
        have hs := integral_lipschitzCauchyOp_mul_skew hφ hε
          (measurable_const.indicator hWd_meas) hg_meas
          (show 0 ≤ M' by positivity) (le_trans hR.le (le_max_left R Rq))
          (fun y ↦ by
            by_cases hy : y ∈ W \ W'
            · rw [Set.indicator_of_mem hy, norm_one]; exact le_max_left _ _
            · rw [Set.indicator_of_notMem hy, norm_zero]; positivity)
          (fun x ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact (abs_haarFun_le q.1 q.2 x).trans (le_max_right _ _))
          (fun y hy ↦ Set.indicator_of_notMem (fun hy' ↦ by
            have := abs_le.mpr hy'.1; linarith [le_max_left R Rq]) _)
          (fun x hx ↦ hsupp_q x (lt_of_le_of_lt (le_max_right R Rq) hx))
        dsimp [β_far]
        rw [hs, ← integral_indicator hWd_meas]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ W \ W'
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
      set uL : ℝ := a₀ - 2 * L₁ * (2 : ℝ) ^ k₀
      set vR : ℝ := b₀ + 2 * L₁ * (2 : ℝ) ^ k₀
      have hWd_sub : W \ W' ⊆ Set.Icc (-R) uL ∪ Set.Icc vR R := by
        intro x hx
        have hxW : -R ≤ x ∧ x ≤ R := hx.1
        have hnot : ¬ (a' ≤ x ∧ x ≤ b') := hx.2
        rw [not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · have hxa : x < uL := by
            have hle : -R ≤ uL := by
              by_contra hlt
              push Not at hlt
              have ha_eq : a' = -R := max_eq_left hlt.le
              linarith
            have : a' = uL := max_eq_right hle
            linarith
          exact Or.inl ⟨hxW.1, hxa.le⟩
        · have hxb : vR < x := by
            have hle : vR ≤ R := by
              by_contra hlt
              push Not at hlt
              have hb_eq : b' = R := min_eq_left hlt.le
              linarith
            have : b' = vR := min_eq_right hle
            linarith
          exact Or.inr ⟨hxb.le, hxW.2⟩
      have hL_int : ∫⁻ x in Set.Icc (-R) uL,
          ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ ≤
          ENNReal.ofReal (3 / 2 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) := by
        by_cases hRu : -R ≤ uL
        · have hfar : uL ≤ c_q - L₁ * (2 : ℝ) ^ q.1 := by
            have : a₀ ≤ c_q := hcq_mem.1
            dsimp [uL]
            nlinarith
          refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_left hφ hε q.1 q.2 hRu hfar).trans
            (ENNReal.ofReal_le_ofReal ?_)
          have hcu : 2 * L₁ * (2 : ℝ) ^ k₀ ≤ c_q - uL := by
            have : a₀ ≤ c_q := hcq_mem.1; dsimp [uL]; linarith
          have hcu_pos : 0 < c_q - uL := lt_of_lt_of_le (by positivity) hcu
          have hcR_pos : 0 < c_q - (-R) := lt_of_lt_of_le hcu_pos (by linarith)
          have hfrac : (uL - (-R)) / ((c_q - uL) * (c_q - (-R))) ≤
              (2 * L₁ * (2 : ℝ) ^ k₀)⁻¹ := by
            calc (uL - (-R)) / ((c_q - uL) * (c_q - (-R)))
                ≤ (c_q - (-R)) / ((c_q - uL) * (c_q - (-R))) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ = (c_q - uL)⁻¹ := by field_simp [hcu_pos.ne', hcR_pos.ne']
              _ ≤ (2 * L₁ * (2 : ℝ) ^ k₀)⁻¹ := (inv_le_inv₀ hcu_pos (by positivity)).mpr hcu
          calc 3 * L₁ * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) * (uL - (-R)) /
                  ((c_q - uL) * (c_q - (-R)))
              = 3 * L₁ * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) *
                  ((uL - (-R)) / ((c_q - uL) * (c_q - (-R)))) := by ring
            _ ≤ 3 * L₁ * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) *
                  (2 * L₁ * (2 : ℝ) ^ k₀)⁻¹ :=
                mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = 3 / 2 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀ := by
                field_simp [(by positivity : (0 : ℝ) < L₁).ne', h2k₀.ne']
        · rw [Set.Icc_eq_empty hRu, setLIntegral_empty]; exact bot_le
      have hR_int : ∫⁻ x in Set.Icc vR R,
          ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ ≤
          ENNReal.ofReal (3 / 2 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) := by
        by_cases hvR : vR ≤ R
        · have hfar : c_q + L₁ * (2 : ℝ) ^ q.1 ≤ vR := by
            have : c_q < b₀ := hcq_mem.2
            dsimp [vR]
            nlinarith
          refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_right hφ hε q.1 q.2 hfar hvR).trans
            (ENNReal.ofReal_le_ofReal ?_)
          have hvc : 2 * L₁ * (2 : ℝ) ^ k₀ ≤ vR - c_q := by
            have : c_q < b₀ := hcq_mem.2; dsimp [vR]; linarith
          have hvc_pos : 0 < vR - c_q := lt_of_lt_of_le (by positivity) hvc
          have hRc_pos : 0 < R - c_q := lt_of_lt_of_le hvc_pos (by linarith)
          have hfrac : (R - vR) / ((vR - c_q) * (R - c_q)) ≤
              (2 * L₁ * (2 : ℝ) ^ k₀)⁻¹ := by
            calc (R - vR) / ((vR - c_q) * (R - c_q))
                ≤ (R - c_q) / ((vR - c_q) * (R - c_q)) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ = (vR - c_q)⁻¹ := by field_simp [hvc_pos.ne', hRc_pos.ne']
              _ ≤ (2 * L₁ * (2 : ℝ) ^ k₀)⁻¹ := (inv_le_inv₀ hvc_pos (by positivity)).mpr hvc
          calc 3 * L₁ * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) * (R - vR) /
                  ((vR - c_q) * (R - c_q))
              = 3 * L₁ * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) *
                  ((R - vR) / ((vR - c_q) * (R - c_q))) := by ring
            _ ≤ 3 * L₁ * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) *
                  (2 * L₁ * (2 : ℝ) ^ k₀)⁻¹ :=
                mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = 3 / 2 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀ := by
                field_simp [(by positivity : (0 : ℝ) < L₁).ne', h2k₀.ne']
        · rw [Set.Icc_eq_empty hvR, setLIntegral_empty]; exact bot_le
      have hen : ‖β_far q‖ₑ ≤
          ENNReal.ofReal (3 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) := by
        rw [hskew, eNorm_neg]
        calc ‖∫ x in W \ W', lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ
            ≤ ∫⁻ x in W \ W', ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ x in Set.Icc (-R) uL ∪ Set.Icc vR R,
                ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ :=
              lintegral_mono_set hWd_sub
          _ ≤ (∫⁻ x in Set.Icc (-R) uL,
                  ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ) +
                ∫⁻ x in Set.Icc vR R,
                  ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun q.1 q.2 y : ℂ)) x‖ₑ :=
              lintegral_union_le _ _ _
          _ ≤ ENNReal.ofReal (3 / 2 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) +
                ENNReal.ofReal (3 / 2 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) :=
              add_le_add hL_int hR_int
          _ = ENNReal.ofReal (3 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
      exact hen
    have hfar_sum : ∑ q ∈ F, ‖β_far q‖ ^ 2 ≤ 18 * (2 : ℝ) ^ k₀ := by
      set D : ℕ := F.sup (fun q ↦ (k₀ - q.1).toNat) + 1
      have hgroup : ∑ q ∈ F, ‖β_far q‖ ^ 2 ≤
          ∑ d ∈ Finset.range D,
            ∑ q ∈ F.filter (fun q ↦ q.1 = k₀ - (d : ℤ)), ‖β_far q‖ ^ 2 := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
          intro q hq
          have hk_le : q.1 ≤ k₀ := (Finset.mem_filter.mp hq).2.1
          refine Finset.mem_biUnion.mpr ⟨(k₀ - q.1).toNat, ?_, ?_⟩
          · have hsup := Finset.le_sup (f := fun q : ℤ × ℤ ↦ (k₀ - q.1).toNat) hq
            exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_filter.mpr ⟨hq, by omega⟩
        · intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (by omega)
      have hlevel : ∀ d : ℕ,
          ∑ q ∈ F.filter (fun q ↦ q.1 = k₀ - (d : ℤ)), ‖β_far q‖ ^ 2 ≤
            9 * (2 : ℝ) ^ k₀ * (1 / 4 : ℝ) ^ d := by
        intro d
        set Fd := F.filter (fun q ↦ q.1 = k₀ - (d : ℤ))
        have hcard : Fd.card ≤ 2 ^ d := by
          set P : ℤ := m₀ * 2 ^ d
          have himg : Fd.image (fun q ↦ (q.2 - P).toNat) ⊆ Finset.range (2 ^ d) := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
            have hqsub := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            have heq := (Finset.mem_filter.mp hq).2
            have hd_eq : (k₀ - q.1).toNat = d := by omega
            have hlo : P ≤ q.2 := by have h := hqsub.2.1; dsimp only at h; rw [hd_eq] at h; exact h
            have hhi : q.2 < (m₀ + 1) * 2 ^ d := by
              have h := hqsub.2.2; dsimp only at h; rw [hd_eq] at h; exact h
            have hQP : (m₀ + 1) * (2 : ℤ) ^ d - P = (2 ^ d : ℕ) := by dsimp [P]; ring
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun q : ℤ × ℤ ↦ (q.2 - P).toNat) (Fd : Set (ℤ × ℤ)) := by
            intro q₁ hq₁ q₂ hq₂ heq
            dsimp only at heq
            have e1 := (Finset.mem_filter.mp hq₁).2
            have e2 := (Finset.mem_filter.mp hq₂).2
            have s1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
            have s2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
            have hd1 : (k₀ - q₁.1).toNat = d := by omega
            have hd2 : (k₀ - q₂.1).toNat = d := by omega
            have h1lo : P ≤ q₁.2 := by have h := s1.2.1; dsimp only at h; rw [hd1] at h; exact h
            have h2lo : P ≤ q₂.2 := by have h := s2.2.1; dsimp only at h; rw [hd2] at h; exact h
            exact Prod.ext (by omega) (by omega)
          calc Fd.card = (Fd.image (fun q ↦ (q.2 - P).toNat)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (2 ^ d)).card := Finset.card_le_card himg
            _ = 2 ^ d := Finset.card_range (2 ^ d)
        have hterm : ∀ q ∈ Fd, ‖β_far q‖ ^ 2 ≤ 9 * (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ d)⁻¹ ^ 3 := by
          intro q hq
          have hqF := (Finset.mem_filter.mp hq).1
          have heq := (Finset.mem_filter.mp hq).2
          have h2q : (2 : ℝ) ^ q.1 = (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ d)⁻¹ := by
            rw [heq, zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv]
          have hbd := hfar_pt q hqF
          have hsq : ‖β_far q‖ ^ 2 ≤
              (3 * (2 : ℝ) ^ q.1 * Real.sqrt ((2 : ℝ) ^ q.1) / (2 : ℝ) ^ k₀) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hbd 2
          refine hsq.trans_eq ?_
          have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos q.1
          rw [mul_div_assoc, mul_pow, mul_pow, div_pow, Real.sq_sqrt h2q_pos.le, h2q]
          field_simp [h2k₀.ne', (pow_pos (two_pos : (0 : ℝ) < 2) d).ne']
          ring
        calc ∑ q ∈ Fd, ‖β_far q‖ ^ 2
            ≤ ∑ _ ∈ Fd, (9 * (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ d)⁻¹ ^ 3) := Finset.sum_le_sum hterm
          _ = (Fd.card : ℝ) * (9 * (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ d)⁻¹ ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ d : ℕ) : ℝ) * (9 * (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ d)⁻¹ ^ 3) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 9 * (2 : ℝ) ^ k₀ * (1 / 4 : ℝ) ^ d := by
              push_cast
              have h2d : (2 : ℝ) ^ d ≠ 0 := (pow_pos two_pos d).ne'
              have h4 : (1 / 4 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ ^ 2 := by
                rw [← inv_pow, ← pow_mul, mul_comm d 2, pow_mul]
                norm_num
              rw [h4]
              field_simp [h2d]
      calc ∑ q ∈ F, ‖β_far q‖ ^ 2
          ≤ ∑ d ∈ Finset.range D, (9 * (2 : ℝ) ^ k₀ * (1 / 4 : ℝ) ^ d) :=
            hgroup.trans (Finset.sum_le_sum fun d _ ↦ hlevel d)
        _ = 9 * (2 : ℝ) ^ k₀ * ∑ d ∈ Finset.range D, (1 / 4 : ℝ) ^ d := by rw [← Finset.mul_sum]
        _ ≤ 9 * (2 : ℝ) ^ k₀ * 2 :=
            mul_le_mul_of_nonneg_left (sum_quarter_pow_le D) (by positivity)
        _ = 18 * (2 : ℝ) ^ k₀ := by ring
    have hcomb : ∑ q ∈ F,
        ‖∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y *
          (haarFun q.1 q.2 y : ℂ)‖ ^ 2 ≤
        2 * (∑ q ∈ F, ‖β_near q‖ ^ 2) + 2 * (∑ q ∈ F, ‖β_far q‖ ^ 2) := by
      calc ∑ q ∈ F,
              ‖∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y *
                (haarFun q.1 q.2 y : ℂ)‖ ^ 2
          ≤ ∑ q ∈ F, (2 * ‖β_near q‖ ^ 2 + 2 * ‖β_far q‖ ^ 2) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            rw [hβ_split q hq]
            have htri := norm_add_le (β_near q) (β_far q)
            nlinarith [sq_nonneg (‖β_near q‖ - ‖β_far q‖), norm_nonneg (β_near q + β_far q)]
        _ = 2 * (∑ q ∈ F, ‖β_near q‖ ^ 2) + 2 * (∑ q ∈ F, ‖β_far q‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [carlesonPackingConst, L₁] at hnear_sum ⊢
    linarith
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hqS := (Finset.mem_filter.mp hq).1
      have hqQ := dyadicSub_iff.mp (Finset.mem_filter.mp hq).2
      have hmem : (q.2 : ℝ) * (2 : ℝ) ^ q.1 ∈ dyadicIco q.1 q.2 := by
        rw [dyadicIco_def, Set.mem_Ico]
        exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) q.1]⟩
      have hxW := hSW q hqS hmem
      have hxQ := hqQ hmem
      have ha_le : a' ≤ (q.2 : ℝ) * (2 : ℝ) ^ q.1 :=
        max_le hxW.1 (by
          have := hxQ.1
          linarith [show (0 : ℝ) ≤ 2 * L₁ * (2 : ℝ) ^ k₀ by positivity])
      have hb_ge : (q.2 : ℝ) * (2 : ℝ) ^ q.1 ≤ b' :=
        le_min hxW.2 (by
          have := hxQ.2
          linarith [show (0 : ℝ) ≤ 2 * L₁ * (2 : ℝ) ^ k₀ by positivity])
      exact hab' (ha_le.trans hb_ge)
    rw [hF_empty, Finset.sum_empty]
    exact mul_nonneg (carlesonPackingConst_nonneg L₀) h2k₀.le

/-! ### 3. Paraproduct bound via Dyadic Carleson Embedding -/

private lemma dyadicSub_child_of_lt' {I J : ℤ × ℤ} (hlt : I.1 < J.1) (hsub : dyadicSub I J) :
    dyadicIco I.1 I.2 ⊆ haarChild I J := by
  have hsub' : dyadicIco I.1 I.2 ⊆ dyadicIco J.1 J.2 := dyadicSub_iff.mp hsub
  have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
    rw [dyadicIco_def, Set.mem_Ico]
    exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
  have hchild : dyadicIco I.1 I.2 ⊆ dyadicIco (J.1 - 1) (2 * J.2) ∨
      dyadicIco I.1 I.2 ⊆ dyadicIco (J.1 - 1) (2 * J.2 + 1) := by
    have hsplit := dyadicIco_split J.1 J.2
    have hmemJ : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco (J.1 - 1) (2 * J.2) ∪
        dyadicIco (J.1 - 1) (2 * J.2 + 1) := by rw [← hsplit]; exact hsub' hmem
    rcases hmemJ with hl | hr
    · rcases dyadicIco_subset_or_disjoint (show I.1 ≤ J.1 - 1 by omega) I.2 (2 * J.2) with h | hd
      · exact Or.inl h
      · exact (Set.disjoint_left.mp hd hmem hl).elim
    · rcases dyadicIco_subset_or_disjoint (show I.1 ≤ J.1 - 1 by omega) I.2 (2 * J.2 + 1) with
        h | hd
      · exact Or.inr h
      · exact (Set.disjoint_left.mp hd hmem hr).elim
  rw [haarChild_def]
  split_ifs with hleft
  · exact dyadicSub_iff.mp hleft
  · rcases hchild with hl | hr
    · exact (hleft (dyadicSub_iff.mpr hl)).elim
    · exact hr

private lemma average_haarFun_eq (I J : ℤ × ℤ) :
    (((2 : ℝ) ^ I.1)⁻¹ : ℂ) * ∫ x in dyadicIco I.1 I.2, (haarFun J.1 J.2 x : ℂ) =
      if I.1 < J.1 ∧ dyadicSub I J then ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ)
      else 0 := by
  have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
  split_ifs with hcond
  · have hsub := dyadicSub_child_of_lt' hcond.1 hcond.2
    have hconst : ∀ x ∈ dyadicIco I.1 I.2, (haarFun J.1 J.2 x : ℂ) =
        ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) := by
      intro x hx
      have hxc := hsub hx
      rw [haarChild_def] at hxc
      rw [haarSign_def]
      split_ifs at hxc ⊢
      · rw [haarFun_on_left hxc]; push_cast; ring
      · rw [haarFun_on_right hxc]; push_cast; ring
    rw [setIntegral_congr_fun (measurableSet_dyadicIco I.1 I.2) hconst, setIntegral_const,
      Measure.real_def, volume_dyadicIco, ENNReal.toReal_ofReal h2I.le, Complex.real_smul,
      ← mul_assoc]
    have hinv : (((2 : ℝ) ^ I.1)⁻¹ : ℂ) * (((2 : ℝ) ^ I.1 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h2I.ne', Complex.ofReal_one]
    rw [hinv, one_mul]
  · have hzero : ∫ x in dyadicIco I.1 I.2, (haarFun J.1 J.2 x : ℂ) = 0 := by
      rcases lt_or_ge I.1 J.1 with hlt | hge
      · have hnot : ¬ dyadicSub I J := fun hs ↦ hcond ⟨hlt, hs⟩
        have hdisj : Disjoint (dyadicIco I.1 I.2) (dyadicIco J.1 J.2) := by
          rcases dyadicIco_subset_or_disjoint hlt.le I.2 J.2 with hs | hd
          · exact (hnot (dyadicSub_iff.mpr hs)).elim
          · exact hd
        have hpt : ∀ x ∈ dyadicIco I.1 I.2, (haarFun J.1 J.2 x : ℂ) = 0 := fun x hx ↦ by
          rw [haarFun_eq_zero_of_not_mem (Set.disjoint_left.mp hdisj hx), Complex.ofReal_zero]
        rw [setIntegral_congr_fun (measurableSet_dyadicIco I.1 I.2) hpt, integral_zero]
      · rcases dyadicIco_subset_or_disjoint hge J.2 I.2 with hsub | hdisj
        · rw [← integral_indicator (measurableSet_dyadicIco I.1 I.2)]
          have heq : Set.indicator (dyadicIco I.1 I.2) (fun x : ℝ ↦ (haarFun J.1 J.2 x : ℂ)) =
              fun x ↦ (haarFun J.1 J.2 x : ℂ) := by
            ext x
            by_cases hx : x ∈ dyadicIco I.1 I.2
            · exact Set.indicator_of_mem hx _
            · rw [Set.indicator_of_notMem hx,
                haarFun_eq_zero_of_not_mem (fun hJ ↦ hx (hsub hJ)), Complex.ofReal_zero]
          rw [heq, integral_complex_ofReal, integral_haarFun, Complex.ofReal_zero]
        · have hpt : ∀ x ∈ dyadicIco I.1 I.2, (haarFun J.1 J.2 x : ℂ) = 0 := fun x hx ↦ by
            rw [haarFun_eq_zero_of_not_mem (Set.disjoint_right.mp hdisj hx), Complex.ofReal_zero]
          rw [setIntegral_congr_fun (measurableSet_dyadicIco I.1 I.2) hpt, integral_zero]
    rw [hzero, mul_zero]

private lemma average_finset_haarFun_eq (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) (I : ℤ × ℤ) :
    (((2 : ℝ) ^ I.1)⁻¹ : ℂ) *
        ∫ x in dyadicIco I.1 I.2, (∑ J ∈ S, b J * (haarFun J.1 J.2 x : ℂ)) =
      ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        b J * ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) else 0 := by
  have hint : ∀ J ∈ S, IntegrableOn (fun x : ℝ ↦ b J * (haarFun J.1 J.2 x : ℂ))
      (dyadicIco I.1 I.2) volume := fun J _ ↦
    ((integrable_haarFun J.1 J.2).ofReal.const_mul (b J)).integrableOn
  rw [integral_finsetSum S hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul, mul_left_comm, average_haarFun_eq]
  split_ifs <;> simp

private lemma dyadicCube_fin1_eq_preimage (k : ℤ) (m : Fin 1 → ℤ) :
    TauCeti.dyadicCube k m =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (dyadicIco k (m 0)) := by
  ext x
  rw [TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi, Set.mem_preimage, dyadicIco_def]
  constructor
  · intro h; exact h 0
  · intro h i; rw [Fin.eq_zero i]; exact h

private lemma sum_paraproduct_haarMatrix_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (S : Finset (ℤ × ℤ))
    (hSW : ∀ q ∈ S, dyadicIco q.1 q.2 ⊆ Set.Icc (-R) R) (a b : ℤ × ℤ → ℂ) :
    ‖∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * (-(((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))) y *
            (haarFun I.1 I.2 y : ℂ))) else 0‖ ≤
      2 * Real.sqrt (carlesonPackingConst L₀) *
        Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
  set W : Set ℝ := Set.Icc (-R) R
  set β : ℤ × ℤ → ℂ := fun I ↦
    ∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y * (haarFun I.1 I.2 y : ℂ)
  set g : ℝ → ℂ := fun x ↦ ∑ J ∈ S, b J * (haarFun J.1 J.2 x : ℂ)
  set avg : ℤ × ℤ → ℂ := fun I ↦ (((2 : ℝ) ^ I.1)⁻¹ : ℂ) * ∫ x in dyadicIco I.1 I.2, g x
  have hfactor : (∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * (-(((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) * β I)) else 0) =
      -∑ I ∈ S, a I * β I * avg I := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [show avg I = ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        b J * ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) else 0 from
      average_finset_haarFun_eq S b I, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> ring
  set e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  set eqIdx : (ℤ × (Fin 1 → ℤ)) ≃ (ℤ × ℤ) :=
    Equiv.prodCongr (Equiv.refl ℤ) (Equiv.funUnique (Fin 1) ℤ)
  set lam : ℤ × (Fin 1 → ℤ) → ℝ≥0∞ := fun p ↦
    if eqIdx p ∈ S then ENNReal.ofReal (‖β (eqIdx p)‖ ^ 2) else 0
  have hCarl :
      MeasureTheory.dyadicCarlesonConst lam ≤ ENNReal.ofReal (carlesonPackingConst L₀) := by
    rw [MeasureTheory.dyadicCarlesonConst_le_iff]
    intro k₀ m₀
    have hvol : volume (TauCeti.dyadicCube k₀ m₀) = ENNReal.ofReal ((2 : ℝ) ^ k₀) := by
      rw [dyadicCube_fin1_eq_preimage, he.measure_preimage_emb e.measurableEmbedding,
        volume_dyadicIco]
    have hsub_iff : ∀ p : ℤ × (Fin 1 → ℤ),
        (TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀) ↔
          dyadicSub (eqIdx p) (k₀, m₀ 0) := by
      intro p
      rw [dyadicCube_fin1_eq_preimage, dyadicCube_fin1_eq_preimage,
        e.surjective.preimage_subset_preimage_iff]
      exact (dyadicSub_iff (I := eqIdx p) (J := (k₀, m₀ 0))).symm
    have htsum_eq : (∑' p : ℤ × (Fin 1 → ℤ),
          if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0) =
        ENNReal.ofReal (∑ q ∈ S.filter (fun q ↦ dyadicSub q (k₀, m₀ 0)), ‖β q‖ ^ 2) := by
      rw [← Equiv.tsum_eq eqIdx.symm]
      have hrew : (fun q : ℤ × ℤ ↦
            if TauCeti.dyadicCube (eqIdx.symm q).1 (eqIdx.symm q).2 ⊆ TauCeti.dyadicCube k₀ m₀
            then lam (eqIdx.symm q) else 0) =
          fun q ↦ if q ∈ S.filter (fun q ↦ dyadicSub q (k₀, m₀ 0))
            then ENNReal.ofReal (‖β q‖ ^ 2) else 0 := by
        ext q
        simp only [hsub_iff, Equiv.apply_symm_apply, lam, Finset.mem_filter]
        by_cases h1 : dyadicSub q (k₀, m₀ 0) <;> by_cases h2 : q ∈ S <;> simp [h1, h2]
      rw [hrew, tsum_eq_sum (s := S.filter (fun q ↦ dyadicSub q (k₀, m₀ 0)))
        (fun q hq ↦ by simp [hq])]
      simp only [Finset.sum_ite_mem, Finset.inter_self,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    rw [htsum_eq, hvol, ← ENNReal.ofReal_mul (carlesonPackingConst_nonneg L₀)]
    exact ENNReal.ofReal_le_ofReal (carleson_packing_lipschitzCauchyOp_indicator hφ hε hR S hSW
      k₀ (m₀ 0))
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum S fun J _ ↦ measurable_const.mul ?_
    exact Complex.continuous_ofReal.measurable.comp (measurable_haarFun J.1 J.2)
  have hemb := MeasureTheory.tsum_mul_setLAverage_rpow_le_lintegral lam
    (f := fun y : Fin 1 → ℝ ↦ g (e y))
    (hg_meas.comp e.measurable).eNorm.aemeasurable (by norm_num : (1 : ℝ) < 2)
  have havg_le : ∀ I : ℤ × ℤ, ‖avg I‖ₑ ≤
      ⨍⁻ y in TauCeti.dyadicCube (eqIdx.symm I).1 (eqIdx.symm I).2, ‖g (e y)‖ₑ ∂volume := by
    intro I
    have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
    have hvol : volume (TauCeti.dyadicCube (eqIdx.symm I).1 (eqIdx.symm I).2) =
        ENNReal.ofReal ((2 : ℝ) ^ I.1) := by
      rw [dyadicCube_fin1_eq_preimage, he.measure_preimage_emb e.measurableEmbedding]
      exact volume_dyadicIco I.1 I.2
    have hlint : ∫⁻ y in TauCeti.dyadicCube (eqIdx.symm I).1 (eqIdx.symm I).2,
        ‖g (e y)‖ₑ ∂volume = ∫⁻ x in dyadicIco I.1 I.2, ‖g x‖ₑ ∂volume := by
      rw [dyadicCube_fin1_eq_preimage]
      exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun x ↦ ‖g x‖ₑ)
        (dyadicIco I.1 I.2)
    rw [setLAverage_eq, hlint, hvol, ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos h2I]
    dsimp [avg]
    rw [eNorm_mul]
    have hcoeff : ‖((2 : ℂ) ^ I.1)⁻¹‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ I.1)⁻¹ := by
      rw [show ((2 : ℂ) ^ I.1)⁻¹ = ((((2 : ℝ) ^ I.1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2I)]
    rw [hcoeff]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  have hrhs_g : ∫⁻ y : Fin 1 → ℝ, ‖g (e y)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (∑ J ∈ S, ‖b J‖ ^ 2) := by
    rw [he.lintegral_comp_emb e.measurableEmbedding (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))]
    have hg_mem := memLp_two_finset_haarFun S b
    have hint_sq : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
    rw [← integral_sq_finset_haarFun S b,
      ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum_en : ENNReal.ofReal (∑ I ∈ S, ‖β I * avg I‖ ^ 2) ≤
      ENNReal.ofReal (4 * carlesonPackingConst L₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by
    have h1 : ENNReal.ofReal (∑ I ∈ S, ‖β I * avg I‖ ^ 2) ≤
        ∑' p : ℤ × (Fin 1 → ℤ), lam p *
          (⨍⁻ y in TauCeti.dyadicCube p.1 p.2, ‖g (e y)‖ₑ ∂volume) ^ (2 : ℝ) := by
      rw [← Equiv.tsum_eq eqIdx.symm, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      calc ∑ I ∈ S, ENNReal.ofReal (‖β I * avg I‖ ^ 2)
          ≤ ∑ I ∈ S, lam (eqIdx.symm I) *
              (⨍⁻ y in TauCeti.dyadicCube (eqIdx.symm I).1 (eqIdx.symm I).2,
                ‖g (e y)‖ₑ ∂volume) ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            dsimp [lam]
            simp only [Equiv.apply_symm_apply, hI, ↓reduceIte]
            rw [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.rpow_two,
              ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ofReal_norm]
            exact mul_le_mul_right (pow_le_pow_left (havg_le I) 2) _
        _ ≤ ∑' I : ℤ × ℤ, lam (eqIdx.symm I) *
              (⨍⁻ y in TauCeti.dyadicCube (eqIdx.symm I).1 (eqIdx.symm I).2,
                ‖g (e y)‖ₑ ∂volume) ^ (2 : ℝ) :=
            sum_le_tsum S
    have h2 : ENNReal.ofReal (((2 : ℝ) / (2 - 1)) ^ (2 : ℝ)) *
          MeasureTheory.dyadicCarlesonConst lam *
          ∫⁻ y : Fin 1 → ℝ, ‖g (e y)‖ₑ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (4 * carlesonPackingConst L₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by
      have hfour : (((2 : ℝ) / (2 - 1)) ^ (2 : ℝ)) = 4 := by norm_num
      rw [hfour, hrhs_g]
      calc ENNReal.ofReal 4 * MeasureTheory.dyadicCarlesonConst lam *
              ENNReal.ofReal (∑ J ∈ S, ‖b J‖ ^ 2)
          ≤ ENNReal.ofReal 4 * ENNReal.ofReal (carlesonPackingConst L₀) *
              ENNReal.ofReal (∑ J ∈ S, ‖b J‖ ^ 2) := by
            gcongr
        _ = ENNReal.ofReal (4 * carlesonPackingConst L₀ * ∑ J ∈ S, ‖b J‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (carlesonPackingConst_nonneg L₀))]
    exact h1.trans (hemb.trans h2)
  have hsum_real : ∑ I ∈ S, ‖β I * avg I‖ ^ 2 ≤
      4 * carlesonPackingConst L₀ * ∑ J ∈ S, ‖b J‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num)
      (carlesonPackingConst_nonneg L₀)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mp hsum_en
  rw [hfactor, norm_neg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun I ↦ ‖a I‖) (fun I ↦ ‖β I * avg I‖)
  have hsq : (∑ I ∈ S, ‖a I‖ * ‖β I * avg I‖) ^ 2 ≤
      (2 * Real.sqrt (carlesonPackingConst L₀) *
        Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2 := by
    calc (∑ I ∈ S, ‖a I‖ * ‖β I * avg I‖) ^ 2
        ≤ (∑ I ∈ S, ‖a I‖ ^ 2) * ∑ I ∈ S, ‖β I * avg I‖ ^ 2 := hcs
      _ ≤ (∑ I ∈ S, ‖a I‖ ^ 2) * (4 * carlesonPackingConst L₀ * ∑ J ∈ S, ‖b J‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_real (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (2 * Real.sqrt (carlesonPackingConst L₀) *
            Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (carlesonPackingConst_nonneg L₀),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          ring
  have hle_sum : ∑ I ∈ S, ‖a I‖ * ‖β I * avg I‖ ≤
      2 * Real.sqrt (carlesonPackingConst L₀) *
        Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_sq (by positivity)] at h1
    exact h1
  calc ‖∑ I ∈ S, a I * β I * avg I‖
      ≤ ∑ I ∈ S, ‖a I * β I * avg I‖ := norm_sum_le _ _
    _ = ∑ I ∈ S, ‖a I‖ * ‖β I * avg I‖ := by
        refine Finset.sum_congr rfl fun I _ ↦ by rw [mul_assoc, norm_mul]
    _ ≤ 2 * Real.sqrt (carlesonPackingConst L₀) *
          Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := hle_sum

/-! ### 4. Bilinear bound on finite Haar polynomials and $L^2(\mathbb{R})$ boundedness -/

/-- Explicit scale-independent $L^2(\mathbb{R})$ operator bound for `Complex.lipschitzCauchyOp` on
any $L_0$-Lipschitz graph. -/
noncomputable def lipschitzCauchyL2Const (L₀ : ℝ≥0) : ℝ :=
  2 * disjointSchurConst L₀ + 2 * nestedSchurConst L₀ + 4 * Real.sqrt (carlesonPackingConst L₀)

theorem lipschitzCauchyL2Const_def (L₀ : ℝ≥0) :
    lipschitzCauchyL2Const L₀ =
      2 * disjointSchurConst L₀ + 2 * nestedSchurConst L₀ +
        4 * Real.sqrt (carlesonPackingConst L₀) := rfl

theorem lipschitzCauchyL2Const_nonneg (L₀ : ℝ≥0) : 0 ≤ lipschitzCauchyL2Const L₀ := by
  unfold lipschitzCauchyL2Const
  have h1 := disjointSchurConst_nonneg L₀
  have h2 := nestedSchurConst_nonneg L₀
  positivity

private lemma sum_nested_haarMatrix_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (S : Finset (ℤ × ℤ))
    (hSW : ∀ q ∈ S, dyadicIco q.1 q.2 ⊆ Set.Icc (-R) R) (a b : ℤ × ℤ → ℂ) :
    ‖∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * haarMatrix φ ε I J else 0‖ ≤
      (nestedSchurConst L₀ + 2 * Real.sqrt (carlesonPackingConst L₀)) *
        Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
  set β : ℤ × ℤ → ℂ := fun I ↦
    ∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))) y *
      (haarFun I.1 I.2 y : ℂ)
  have hsplit : (∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * haarMatrix φ ε I J else 0) =
      (∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * (-(((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) * β I)) else 0) +
      (∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then
        a I * b J * haarMatrixNestedRem φ ε R I J else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    split_ifs
    · rw [haarMatrix_eq_paraproduct_add_rem hφ hε hR (hSW J hJ)]; ring
    · simp
  rw [hsplit]
  have h1 := sum_paraproduct_haarMatrix_le hφ hε hR S hSW a b
  have h2 := sum_nested_rem_haarMatrix_le hφ hε hR S hSW a b
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt (carlesonPackingConst L₀) *
          Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) +
        nestedSchurConst L₀ *
          Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := add_le_add h1 h2
    _ = (nestedSchurConst L₀ + 2 * Real.sqrt (carlesonPackingConst L₀)) *
          Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by ring

private lemma bilinear_haarPoly_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) :
    ‖∫ x : ℝ, lipschitzCauchyOp φ ε (fun y ↦ ∑ I ∈ S, a I * (haarFun I.1 I.2 y : ℂ)) x *
        (∑ J ∈ S, b J * (haarFun J.1 J.2 x : ℂ))‖ ≤
      lipschitzCauchyL2Const L₀ *
        Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) * Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2) := by
  set R : ℝ := 1 + ∑ q ∈ S, (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1
  have hR : 0 < R := by
    have hnn : 0 ≤ ∑ q ∈ S, (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 :=
      Finset.sum_nonneg fun q _ ↦ by positivity
    dsimp [R]; linarith
  have hSW : ∀ q ∈ S, dyadicIco q.1 q.2 ⊆ Set.Icc (-R) R := by
    intro q hq x hx
    rw [dyadicIco_def, Set.mem_Ico] at hx
    have h2q : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos q.1
    have hle_term : (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 ≤
        ∑ r ∈ S, (|(r.2 : ℝ)| + 1) * (2 : ℝ) ^ r.1 :=
      Finset.single_le_sum (f := fun r : ℤ × ℤ ↦ (|(r.2 : ℝ)| + 1) * (2 : ℝ) ^ r.1)
        (fun r _ ↦ by positivity) hq
    have hx_abs : |x| ≤ (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 := by
      rw [abs_le]; constructor
      · nlinarith [neg_abs_le (q.2 : ℝ)]
      · nlinarith [le_abs_self (q.2 : ℝ)]
    have : |x| ≤ R := by dsimp [R]; linarith
    exact abs_le.mp this
  have hT_mem : ∀ I : ℤ × ℤ,
      MemLp (lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ))) 2 volume := by
    intro I
    obtain ⟨RI, hRI, hsuppI⟩ := haarFun_supp_bound I
    exact memLp_two_lipschitzCauchyOp_of_compact_bdd hφ hε
      (Complex.continuous_ofReal.measurable.comp (measurable_haarFun I.1 I.2))
      (show 0 ≤ (Real.sqrt ((2 : ℝ) ^ I.1))⁻¹ by positivity)
      (show 0 < max RI 1 by positivity)
      (fun y ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_haarFun_le I.1 I.2 y)
      (fun y hy ↦ hsuppI y (lt_of_le_of_lt (le_max_left RI 1) hy))
  have hexpand : (∫ x : ℝ,
        lipschitzCauchyOp φ ε (fun y ↦ ∑ I ∈ S, a I * (haarFun I.1 I.2 y : ℂ)) x *
          (∑ J ∈ S, b J * (haarFun J.1 J.2 x : ℂ))) =
      ∑ I ∈ S, ∑ J ∈ S, a I * b J * haarMatrix φ ε I J := by
    have hfun : (fun x : ℝ ↦
          lipschitzCauchyOp φ ε (fun y ↦ ∑ I ∈ S, a I * (haarFun I.1 I.2 y : ℂ)) x *
            (∑ J ∈ S, b J * (haarFun J.1 J.2 x : ℂ))) =
        fun x ↦ ∑ I ∈ S, ∑ J ∈ S,
          (a I * b J) * (lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x *
            (haarFun J.1 J.2 x : ℂ)) := by
      ext x
      rw [lipschitzCauchyOp_finset_sum_of_memLp hφ hε S
        (fun I y ↦ a I * (haarFun I.1 I.2 y : ℂ))
        (fun I _ ↦ (memLp_two_haarFun I.1 I.2).const_mul (a I))]
      simp_rw [lipschitzCauchyOp_const_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
    have hint : ∀ I J : ℤ × ℤ, Integrable (fun x : ℝ ↦
        (a I * b J) * (lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x *
          (haarFun J.1 J.2 x : ℂ))) volume := fun I J ↦
      ((hT_mem I).integrable_mul (memLp_two_haarFun J.1 J.2)).const_mul (a I * b J)
    rw [hfun, integral_finsetSum S fun I _ ↦ integrable_finsetSum S fun J _ ↦ hint I J]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum S fun J _ ↦ hint I J]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [integral_const_mul, haarMatrix_def]
  rw [hexpand]
  have hpart : ∀ I J : ℤ × ℤ,
      a I * b J * haarMatrix φ ε I J =
        (if dyadicDisjLe I J then a I * b J * haarMatrix φ ε I J else 0) +
        (if I.1 < J.1 ∧ dyadicSub I J then a I * b J * haarMatrix φ ε I J else 0) +
        (if J.1 < I.1 ∧ dyadicDisjLe J I then a I * b J * haarMatrix φ ε I J else 0) +
        (if J.1 < I.1 ∧ dyadicSub J I then a I * b J * haarMatrix φ ε I J else 0) := by
    intro I J
    rcases lt_trichotomy I.1 J.1 with hlt | heq | hgt
    · have hnot3 : ¬ (J.1 < I.1 ∧ dyadicDisjLe J I) := fun h ↦ by omega
      have hnot4 : ¬ (J.1 < I.1 ∧ dyadicSub J I) := fun h ↦ by omega
      rcases dyadicIco_subset_or_disjoint hlt.le I.2 J.2 with hsub | hdisj
      · have hs : dyadicSub I J := dyadicSub_iff.mpr hsub
        have hnd : ¬ dyadicDisjLe I J := fun hd ↦ by
          have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
            rw [dyadicIco_def, Set.mem_Ico]
            exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
          exact Set.disjoint_left.mp (dyadicDisjLe_iff.mp hd).2 hmem (hsub hmem)
        simp only [hnd, hlt, hs, and_self, hnot3, hnot4, ↓reduceIte]; ring
      · have hd : dyadicDisjLe I J := dyadicDisjLe_iff.mpr ⟨hlt.le, hdisj⟩
        have hns : ¬ (I.1 < J.1 ∧ dyadicSub I J) := fun h ↦ by
          have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
            rw [dyadicIco_def, Set.mem_Ico]
            exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
          exact Set.disjoint_left.mp hdisj hmem (dyadicSub_iff.mp h.2 hmem)
        simp only [hd, hns, hnot3, hnot4, ↓reduceIte]; ring
    · have hnot2 : ¬ (I.1 < J.1 ∧ dyadicSub I J) := fun h ↦ by omega
      have hnot3 : ¬ (J.1 < I.1 ∧ dyadicDisjLe J I) := fun h ↦ by omega
      have hnot4 : ¬ (J.1 < I.1 ∧ dyadicSub J I) := fun h ↦ by omega
      by_cases hm : I.2 = J.2
      · have hIJ : I = J := Prod.ext heq hm
        subst hIJ
        have hnd : ¬ dyadicDisjLe I I := fun hd ↦ by
          have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
            rw [dyadicIco_def, Set.mem_Ico]
            exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
          exact Set.disjoint_left.mp (dyadicDisjLe_iff.mp hd).2 hmem hmem
        simp only [hnd, lt_self_iff_false, false_and, ↓reduceIte,
          haarMatrix_diag_eq_zero hφ hε I, mul_zero, add_zero]
      · have hd : dyadicDisjLe I J := by
          rw [dyadicDisjLe_iff]
          refine ⟨heq.le, ?_⟩
          rw [heq]
          exact disjoint_dyadicIco_of_ne (k := J.1) hm
        simp only [hd, hnot2, hnot3, hnot4, ↓reduceIte]; ring
    · have hnot1 : ¬ dyadicDisjLe I J := fun h ↦ by have := h.1; omega
      have hnot2 : ¬ (I.1 < J.1 ∧ dyadicSub I J) := fun h ↦ by omega
      rcases dyadicIco_subset_or_disjoint hgt.le J.2 I.2 with hsub | hdisj
      · have hs : dyadicSub J I := dyadicSub_iff.mpr hsub
        have hnd : ¬ dyadicDisjLe J I := fun hd ↦ by
          have hmem : (J.2 : ℝ) * (2 : ℝ) ^ J.1 ∈ dyadicIco J.1 J.2 := by
            rw [dyadicIco_def, Set.mem_Ico]
            exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) J.1]⟩
          exact Set.disjoint_left.mp (dyadicDisjLe_iff.mp hd).2 hmem (hsub hmem)
        simp only [hnot1, hnot2, hnd, hgt, hs, and_self, and_false, ↓reduceIte]; ring
      · have hd : dyadicDisjLe J I := dyadicDisjLe_iff.mpr ⟨hgt.le, hdisj⟩
        have hns : ¬ dyadicSub J I := fun h ↦ by
          have hmem : (J.2 : ℝ) * (2 : ℝ) ^ J.1 ∈ dyadicIco J.1 J.2 := by
            rw [dyadicIco_def, Set.mem_Ico]
            exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) J.1]⟩
          exact Set.disjoint_left.mp hdisj hmem (dyadicSub_iff.mp h hmem)
        simp only [hnot1, hnot2, hgt, hd, and_self, hns, and_false, ↓reduceIte]; ring
  have hsum_split : (∑ I ∈ S, ∑ J ∈ S, a I * b J * haarMatrix φ ε I J) =
      (∑ I ∈ S, ∑ J ∈ S, if dyadicDisjLe I J then a I * b J * haarMatrix φ ε I J else 0) +
      (∑ I ∈ S, ∑ J ∈ S, if I.1 < J.1 ∧ dyadicSub I J then a I * b J * haarMatrix φ ε I J else 0) +
      (∑ I ∈ S, ∑ J ∈ S,
        if J.1 < I.1 ∧ dyadicDisjLe J I then a I * b J * haarMatrix φ ε I J else 0) +
      (∑ I ∈ S, ∑ J ∈ S,
        if J.1 < I.1 ∧ dyadicSub J I then a I * b J * haarMatrix φ ε I J else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ hpart I J
  rw [hsum_split]
  set A := Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2)
  set B := Real.sqrt (∑ J ∈ S, ‖b J‖ ^ 2)
  have hB1 : ‖∑ I ∈ S, ∑ J ∈ S, if dyadicDisjLe I J then a I * b J * haarMatrix φ ε I J else 0‖ ≤
      disjointSchurConst L₀ * A * B :=
    sum_disjoint_haarMatrix_le hφ hε S dyadicDisjLe (fun _ _ h ↦ h) a b
  have hB2 : ‖∑ I ∈ S, ∑ J ∈ S,
        if I.1 < J.1 ∧ dyadicSub I J then a I * b J * haarMatrix φ ε I J else 0‖ ≤
      (nestedSchurConst L₀ + 2 * Real.sqrt (carlesonPackingConst L₀)) * A * B :=
    sum_nested_haarMatrix_le hφ hε hR S hSW a b
  have hB3 : ‖∑ I ∈ S, ∑ J ∈ S,
        if J.1 < I.1 ∧ dyadicDisjLe J I then a I * b J * haarMatrix φ ε I J else 0‖ ≤
      disjointSchurConst L₀ * A * B := by
    have hswap : (∑ I ∈ S, ∑ J ∈ S,
          if J.1 < I.1 ∧ dyadicDisjLe J I then a I * b J * haarMatrix φ ε I J else 0) =
        -(∑ J ∈ S, ∑ I ∈ S,
          if J.1 < I.1 ∧ dyadicDisjLe J I then b J * a I * haarMatrix φ ε J I else 0) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs
      · rw [haarMatrix_skew hφ hε J I]; ring
      · simp
    rw [hswap, norm_neg]
    have h := sum_disjoint_haarMatrix_le hφ hε S (fun J I ↦ J.1 < I.1 ∧ dyadicDisjLe J I)
      (fun _ _ h ↦ h.2) b a
    linarith
  have hB4 : ‖∑ I ∈ S, ∑ J ∈ S,
        if J.1 < I.1 ∧ dyadicSub J I then a I * b J * haarMatrix φ ε I J else 0‖ ≤
      (nestedSchurConst L₀ + 2 * Real.sqrt (carlesonPackingConst L₀)) * A * B := by
    have hswap : (∑ I ∈ S, ∑ J ∈ S,
          if J.1 < I.1 ∧ dyadicSub J I then a I * b J * haarMatrix φ ε I J else 0) =
        -(∑ J ∈ S, ∑ I ∈ S,
          if J.1 < I.1 ∧ dyadicSub J I then b J * a I * haarMatrix φ ε J I else 0) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs
      · rw [haarMatrix_skew hφ hε J I]; ring
      · simp
    rw [hswap, norm_neg]
    have h := sum_nested_haarMatrix_le hφ hε hR S hSW b a
    linarith
  set S1 := ∑ I ∈ S, ∑ J ∈ S, if dyadicDisjLe I J then a I * b J * haarMatrix φ ε I J else 0
  set S2 := ∑ I ∈ S, ∑ J ∈ S,
    if I.1 < J.1 ∧ dyadicSub I J then a I * b J * haarMatrix φ ε I J else 0
  set S3 := ∑ I ∈ S, ∑ J ∈ S,
    if J.1 < I.1 ∧ dyadicDisjLe J I then a I * b J * haarMatrix φ ε I J else 0
  set S4 := ∑ I ∈ S, ∑ J ∈ S,
    if J.1 < I.1 ∧ dyadicSub J I then a I * b J * haarMatrix φ ε I J else 0
  have htri : ‖S1 + S2 + S3 + S4‖ ≤ ‖S1‖ + ‖S2‖ + ‖S3‖ + ‖S4‖ := by
    calc ‖S1 + S2 + S3 + S4‖ ≤ ‖S1 + S2 + S3‖ + ‖S4‖ := norm_add_le _ _
      _ ≤ (‖S1 + S2‖ + ‖S3‖) + ‖S4‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖S1‖ + ‖S2‖) + ‖S3‖) + ‖S4‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ‖S1‖ + ‖S2‖ + ‖S3‖ + ‖S4‖ := by ring
  dsimp [lipschitzCauchyL2Const]
  linarith

private lemma eLpNorm_two_toReal_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hint_sq : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have heq : eLpNorm f 2 volume =
      (ENNReal.ofReal (∫ x : ℝ, ‖f x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma eLpNorm_lipschitzCauchyOp_haarPoly_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    eLpNorm (lipschitzCauchyOp φ ε (fun y ↦ ∑ I ∈ S, a I * (haarFun I.1 I.2 y : ℂ))) 2 volume ≤
      ENNReal.ofReal (lipschitzCauchyL2Const L₀) *
        eLpNorm (fun y ↦ ∑ I ∈ S, a I * (haarFun I.1 I.2 y : ℂ)) 2 volume := by
  set f : ℝ → ℂ := fun y ↦ ∑ I ∈ S, a I * (haarFun I.1 I.2 y : ℂ)
  set Tf : ℝ → ℂ := lipschitzCauchyOp φ ε f
  set C : ℝ := lipschitzCauchyL2Const L₀
  have hC_nn : 0 ≤ C := lipschitzCauchyL2Const_nonneg L₀
  have hf_mem : MemLp f 2 volume := memLp_two_finset_haarFun S a
  have hTf_mem : MemLp Tf 2 volume := by
    set R : ℝ := 1 + ∑ q ∈ S, (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1
    set M : ℝ := ∑ q ∈ S, ‖a q‖ * (Real.sqrt ((2 : ℝ) ^ q.1))⁻¹
    have hR : 0 < R := by
      have : 0 ≤ ∑ q ∈ S, (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp [R]; linarith
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hf_meas : Measurable f := Finset.measurable_sum S fun q _ ↦
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_haarFun q.1 q.2))
    refine memLp_two_lipschitzCauchyOp_of_compact_bdd hφ hε hf_meas (M := M) hM hR ?_ ?_
    · intro y
      calc ‖f y‖ ≤ ∑ q ∈ S, ‖a q * (haarFun q.1 q.2 y : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ S, ‖a q‖ * (Real.sqrt ((2 : ℝ) ^ q.1))⁻¹ := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (abs_haarFun_le q.1 q.2 y) (norm_nonneg _)
    · intro y hy
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnot : y ∉ dyadicIco q.1 q.2 := by
        intro hmem
        rw [dyadicIco_def, Set.mem_Ico] at hmem
        have h2q : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos q.1
        have hle1 : |y| ≤ (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 := by
          rw [abs_le]; constructor
          · nlinarith [neg_abs_le (q.2 : ℝ)]
          · nlinarith [le_abs_self (q.2 : ℝ)]
        have hle2 : (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 ≤
            ∑ r ∈ S, (|(r.2 : ℝ)| + 1) * (2 : ℝ) ^ r.1 :=
          Finset.single_le_sum (f := fun r : ℤ × ℤ ↦ (|(r.2 : ℝ)| + 1) * (2 : ℝ) ^ r.1)
            (fun _ _ ↦ by positivity) hq
        linarith
      rw [haarFun_eq_zero_of_not_mem hnot, Complex.ofReal_zero, mul_zero]
  set M_norm : ℝ := (eLpNorm Tf 2 volume).toReal
  set A_norm : ℝ := (eLpNorm f 2 volume).toReal
  have hM_sq : M_norm ^ 2 = ∫ x : ℝ, ‖Tf x‖ ^ 2 := eLpNorm_two_toReal_sq hTf_mem
  have hA_sq : A_norm ^ 2 = ∑ I ∈ S, ‖a I‖ ^ 2 := by
    rw [eLpNorm_two_toReal_sq hf_mem, integral_sq_finset_haarFun]
  have hA_eq : A_norm = Real.sqrt (∑ I ∈ S, ‖a I‖ ^ 2) := by
    rw [← hA_sq, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hstep : ∀ δ : ℝ, 0 < δ → M_norm ^ 2 ≤ C * A_norm * (M_norm + δ) + M_norm * δ := by
    intro δ hδ
    have hconj_mem : MemLp (fun x : ℝ ↦ starRingEnd ℂ (Tf x)) 2 volume := by
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ starRingEnd ℂ (Tf x)) volume :=
        Complex.continuous_conj.comp_aestronglyMeasurable hTf_mem.aestronglyMeasurable
      have hnorm : eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (Tf x)) 2 volume = eLpNorm Tf 2 volume :=
        eLpNorm_congr_norm_ae hmeas hTf_mem.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ Complex.norm_conj (Tf x))
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), hnorm]
      exact hTf_mem.eLpNorm_lt_top
    obtain ⟨S', b', happrox⟩ := exists_finset_haarFun_eLpNorm_sub_le hconj_mem hδ
    set g : ℝ → ℂ := fun x ↦ ∑ J ∈ S', b' J * (haarFun J.1 J.2 x : ℂ)
    have hg_mem : MemLp g 2 volume := memLp_two_finset_haarFun S' b'
    set U : Finset (ℤ × ℤ) := S ∪ S'
    set aU : ℤ × ℤ → ℂ := fun I ↦ if I ∈ S then a I else 0
    set bU : ℤ × ℤ → ℂ := fun J ↦ if J ∈ S' then b' J else 0
    have hfU : f = fun y ↦ ∑ I ∈ U, aU I * (haarFun I.1 I.2 y : ℂ) := by
      ext y
      dsimp [f, aU]
      have : (∑ I ∈ U, (if I ∈ S then a I else 0) * (haarFun I.1 I.2 y : ℂ)) =
          ∑ I ∈ U, if I ∈ S then a I * (haarFun I.1 I.2 y : ℂ) else 0 :=
        Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
      rw [this, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
    have hgU : g = fun x ↦ ∑ J ∈ U, bU J * (haarFun J.1 J.2 x : ℂ) := by
      ext x
      dsimp [g, bU]
      have : (∑ J ∈ U, (if J ∈ S' then b' J else 0) * (haarFun J.1 J.2 x : ℂ)) =
          ∑ J ∈ U, if J ∈ S' then b' J * (haarFun J.1 J.2 x : ℂ) else 0 :=
        Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> simp
      rw [this, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_right]
    have haU_sq : ∑ I ∈ U, ‖aU I‖ ^ 2 = ∑ I ∈ S, ‖a I‖ ^ 2 := by
      dsimp [aU]
      have : (∑ I ∈ U, ‖if I ∈ S then a I else 0‖ ^ 2) =
          ∑ I ∈ U, if I ∈ S then ‖a I‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
      rw [this, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
    have hbU_sq : ∑ J ∈ U, ‖bU J‖ ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 := by
      rw [eLpNorm_two_toReal_sq hg_mem, hgU, integral_sq_finset_haarFun]
    have hbil : ‖∫ x : ℝ, Tf x * g x‖ ≤ C * A_norm * (eLpNorm g 2 volume).toReal := by
      have h := bilinear_haarPoly_le hφ hε U aU bU
      have hgU' : ∀ x : ℝ, (∑ J ∈ U, bU J * (haarFun J.1 J.2 x : ℂ)) = g x :=
        fun x ↦ (congrFun hgU x).symm
      rw [← hfU, haU_sq, hbU_sq, Real.sqrt_sq ENNReal.toReal_nonneg, ← hA_eq] at h
      simpa only [hgU'] using h
    have hg_norm : (eLpNorm g 2 volume).toReal ≤ M_norm + δ := by
      have htri : eLpNorm g 2 volume ≤
          eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (Tf x)) 2 volume +
            eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (Tf x) - g x) 2 volume := by
        have hsub_eq : g = (fun x ↦ starRingEnd ℂ (Tf x)) -
            (fun x ↦ starRingEnd ℂ (Tf x) - g x) := by ext x; simp
        calc eLpNorm g 2 volume
            = eLpNorm ((fun x ↦ starRingEnd ℂ (Tf x)) -
                (fun x ↦ starRingEnd ℂ (Tf x) - g x)) 2 volume := by rw [← hsub_eq]
          _ ≤ eLpNorm (fun x ↦ starRingEnd ℂ (Tf x)) 2 volume +
                eLpNorm (fun x ↦ starRingEnd ℂ (Tf x) - g x) 2 volume :=
              eLpNorm_sub_le one_le_two
      have hconj_eq : eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (Tf x)) 2 volume =
          eLpNorm Tf 2 volume :=
        eLpNorm_congr_norm_ae hconj_mem.aestronglyMeasurable hTf_mem.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ Complex.norm_conj (Tf x))
      rw [hconj_eq] at htri
      have hle := htri.trans (add_le_add le_rfl happrox)
      have hfin : eLpNorm Tf 2 volume + ENNReal.ofReal δ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hTf_mem.eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩
      have htr := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_add hTf_mem.eLpNorm_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ.le] at htr
    have herr : ‖∫ x : ℝ, Tf x * (starRingEnd ℂ (Tf x) - g x)‖ ≤ M_norm * δ := by
      have hd_mem : MemLp (fun x : ℝ ↦ starRingEnd ℂ (Tf x) - g x) 2 volume := hconj_mem.sub hg_mem
      have hcs : ∫⁻ x : ℝ, ‖Tf x * (starRingEnd ℂ (Tf x) - g x)‖ₑ ≤
          eLpNorm Tf 2 volume * eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (Tf x) - g x) 2 volume := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          hTf_mem.aestronglyMeasurable.eNorm hd_mem.aestronglyMeasurable.eNorm
        have he1 : (∫⁻ x : ℝ, ‖Tf x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm Tf 2 volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hTf_mem.aestronglyMeasurable, ENNReal.toReal_ofNat]
        have he2 : (∫⁻ x : ℝ, ‖starRingEnd ℂ (Tf x) - g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
            eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (Tf x) - g x) 2 volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hd_mem.aestronglyMeasurable, ENNReal.toReal_ofNat]
        simpa only [Pi.mul_apply, eNorm_mul, he1, he2] using h
      have hen : ‖∫ x : ℝ, Tf x * (starRingEnd ℂ (Tf x) - g x)‖ₑ ≤
          ENNReal.ofReal (M_norm * δ) := by
        calc ‖∫ x : ℝ, Tf x * (starRingEnd ℂ (Tf x) - g x)‖ₑ
            ≤ ∫⁻ x : ℝ, ‖Tf x * (starRingEnd ℂ (Tf x) - g x)‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ eLpNorm Tf 2 volume * ENNReal.ofReal δ :=
              hcs.trans (mul_le_mul_right happrox _)
          _ = ENNReal.ofReal (M_norm * δ) := by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hTf_mem.eLpNorm_ne_top]
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hδ.le)]
        at hen
      exact hen
    have hM2_eq : ((M_norm ^ 2 : ℝ) : ℂ) =
        (∫ x : ℝ, Tf x * g x) + ∫ x : ℝ, Tf x * (starRingEnd ℂ (Tf x) - g x) := by
      have hi1 : Integrable (fun x : ℝ ↦ Tf x * g x) volume := hTf_mem.integrable_mul hg_mem
      have hi2 : Integrable (fun x : ℝ ↦ Tf x * (starRingEnd ℂ (Tf x) - g x)) volume :=
        hTf_mem.integrable_mul (hconj_mem.sub hg_mem)
      rw [← integral_add hi1 hi2]
      have hfun : (fun x : ℝ ↦ Tf x * g x + Tf x * (starRingEnd ℂ (Tf x) - g x)) =
          fun x ↦ ((‖Tf x‖ ^ 2 : ℝ) : ℂ) := by
        ext x
        have : Tf x * g x + Tf x * (starRingEnd ℂ (Tf x) - g x) = Tf x * starRingEnd ℂ (Tf x) := by
          ring
        rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfun, integral_complex_ofReal, hM_sq]
    have hM2_norm : M_norm ^ 2 = ‖((M_norm ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc M_norm ^ 2 = ‖(∫ x : ℝ, Tf x * g x) + ∫ x : ℝ, Tf x * (starRingEnd ℂ (Tf x) - g x)‖ := by
          rw [hM2_norm, hM2_eq]
      _ ≤ ‖∫ x : ℝ, Tf x * g x‖ + ‖∫ x : ℝ, Tf x * (starRingEnd ℂ (Tf x) - g x)‖ :=
          norm_add_le _ _
      _ ≤ C * A_norm * (eLpNorm g 2 volume).toReal + M_norm * δ := add_le_add hbil herr
      _ ≤ C * A_norm * (M_norm + δ) + M_norm * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hg_norm (mul_nonneg hC_nn ENNReal.toReal_nonneg))
            le_rfl
  have hM_le : M_norm ≤ C * A_norm := by
    by_contra hgt
    push Not at hgt
    have hM_pos : 0 < M_norm := lt_of_le_of_lt (mul_nonneg hC_nn ENNReal.toReal_nonneg) hgt
    set δ : ℝ := (M_norm - C * A_norm) * M_norm / (2 * (C * A_norm + M_norm + 1))
    have hδ_pos : 0 < δ := by
      have hCA_nn : 0 ≤ C * A_norm := mul_nonneg hC_nn ENNReal.toReal_nonneg
      have hden : 0 < 2 * (C * A_norm + M_norm + 1) := by linarith
      exact div_pos (mul_pos (sub_pos.mpr hgt) hM_pos) hden
    have hbound := hstep δ hδ_pos
    have hCA_nn : 0 ≤ C * A_norm := mul_nonneg hC_nn ENNReal.toReal_nonneg
    have hden_pos : 0 < C * A_norm + M_norm + 1 := by linarith
    have hlt : (C * A_norm + M_norm) * δ < (M_norm - C * A_norm) * M_norm := by
      dsimp [δ]
      have hmul : (C * A_norm + M_norm) * ((M_norm - C * A_norm) * M_norm /
          (2 * (C * A_norm + M_norm + 1))) =
          ((C * A_norm + M_norm) / (2 * (C * A_norm + M_norm + 1))) *
            ((M_norm - C * A_norm) * M_norm) := by ring
      rw [hmul]
      have hfrac : (C * A_norm + M_norm) / (2 * (C * A_norm + M_norm + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      nlinarith [mul_pos (sub_pos.mpr hgt) hM_pos]
    nlinarith
  calc eLpNorm Tf 2 volume
      = ENNReal.ofReal M_norm := (ENNReal.ofReal_toReal hTf_mem.eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal (C * A_norm) := ENNReal.ofReal_le_ofReal hM_le
    _ = ENNReal.ofReal C * eLpNorm f 2 volume := by
        rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_toReal hf_mem.eLpNorm_ne_top]

/-- **Uniform $L^2(\mathbb{R})$ boundedness** of the smooth truncated Cauchy operator
`Complex.lipschitzCauchyOp` on any $L_0$-Lipschitz graph: for every $f \in L^2(\mathbb{R})$ and
every $\varepsilon > 0$,
$\|\mathcal{C}_{\varphi, \varepsilon} f\|_{L^2(\mathbb{R})} \le C(L_0) \|f\|_{L^2(\mathbb{R})}$. -/
theorem eLpNorm_lipschitzCauchyOp_le {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (lipschitzCauchyOp φ ε f) 2 volume ≤
      ENNReal.ofReal (lipschitzCauchyL2Const L₀) * eLpNorm f 2 volume := by
  set C : ℝ := lipschitzCauchyL2Const L₀
  have hC_nn : 0 ≤ C := lipschitzCauchyL2Const_nonneg L₀
  have hex : ∀ n : ℕ, ∃ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      eLpNorm (fun x : ℝ ↦ f x - ∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)) 2 volume ≤
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := fun n ↦
    exists_finset_haarFun_eLpNorm_sub_le hf (by positivity)
  choose S a happrox using hex
  set fn : ℕ → ℝ → ℂ := fun n x ↦ ∑ q ∈ S n, a n q * (haarFun q.1 q.2 x : ℂ)
  have hfn_mem : ∀ n : ℕ, MemLp (fn n) 2 volume := fun n ↦ memLp_two_finset_haarFun (S n) (a n)
  have htend : ∀ x : ℝ,
      Tendsto (fun n : ℕ ↦ ‖lipschitzCauchyOp φ ε (fn n) x‖ₑ ^ (2 : ℝ)) atTop
        (nhds (‖lipschitzCauchyOp φ ε f x‖ₑ ^ (2 : ℝ))) := by
    intro x
    have hpt : Tendsto (fun n : ℕ ↦ lipschitzCauchyOp φ ε (fn n) x) atTop
        (nhds (lipschitzCauchyOp φ ε f x)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Real.sqrt ε)⁻¹ / η)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← lipschitzCauchyOp_sub_of_memLp hφ hε (hfn_mem n) hf x]
      have hsym : ‖lipschitzCauchyOp φ ε (fun y ↦ fn n y - f y) x‖ =
          ‖lipschitzCauchyOp φ ε (fun y ↦ f y - fn n y) x‖ := by
        have : (fun y ↦ fn n y - f y) = fun y ↦ (-1 : ℂ) * (f y - fn n y) := by ext y; ring
        rw [this, lipschitzCauchyOp_const_mul, norm_mul, norm_neg, norm_one, one_mul]
      rw [hsym]
      have hbd := norm_lipschitzCauchyOp_le_mul_eLpNorm hφ hε (hf.sub (hfn_mem n)) x
      have htr : (eLpNorm (fun y ↦ f y - fn n y) 2 volume).toReal ≤ ((n + 1 : ℝ)⁻¹) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (happrox n)
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hN_lt : (2 * (Real.sqrt ε)⁻¹) / η < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc ‖lipschitzCauchyOp φ ε (fun y ↦ f y - fn n y) x‖
          ≤ 2 * (Real.sqrt ε)⁻¹ * ((n + 1 : ℝ)⁻¹) :=
            hbd.trans (mul_le_mul_of_nonneg_left htr (by positivity))
        _ = (2 * (Real.sqrt ε)⁻¹) / ((n : ℝ) + 1) := by rw [div_eq_mul_inv]
        _ < η := (div_lt_iff₀ hn1_pos).mpr ((div_lt_iff₀ hη).mp hN_lt |>.trans_eq (mul_comm _ _))
    exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
      continuous_eNorm).continuousAt.tendsto.comp hpt
  have hfn_meas : ∀ n : ℕ, Measurable (fun x : ℝ ↦ ‖lipschitzCauchyOp φ ε (fn n) x‖ₑ ^ (2 : ℝ)) :=
    fun n ↦ ((stronglyMeasurable_lipschitzCauchyOp hφ hε
      (hfn_mem n).aestronglyMeasurable).eNorm).pow_const 2
  have hfatou : ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ₑ ^ (2 : ℝ) ≤
      liminf (fun n : ℕ ↦ ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε (fn n) x‖ₑ ^ (2 : ℝ)) atTop := by
    have hlim_eq : (fun x : ℝ ↦ ‖lipschitzCauchyOp φ ε f x‖ₑ ^ (2 : ℝ)) =
        fun x ↦ liminf (fun n : ℕ ↦ ‖lipschitzCauchyOp φ ε (fn n) x‖ₑ ^ (2 : ℝ)) atTop := by
      ext x; exact (htend x).liminf_eq.symm
    rw [hlim_eq]
    exact lintegral_liminf_le hfn_meas
  have hfn_bound : ∀ n : ℕ,
      ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε (fn n) x‖ₑ ^ (2 : ℝ) ≤
        (ENNReal.ofReal C * (eLpNorm f 2 volume + ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) ^ (2 : ℝ) := by
    intro n
    have hle1 := eLpNorm_lipschitzCauchyOp_haarPoly_le hφ hε (S n) (a n)
    have hle2 : eLpNorm (fn n) 2 volume ≤ eLpNorm f 2 volume + ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      have hsub_eq : fn n = f - (fun x ↦ f x - fn n x) := by ext x; simp
      calc eLpNorm (fn n) 2 volume
          = eLpNorm (f - (fun x ↦ f x - fn n x)) 2 volume := by rw [← hsub_eq]
        _ ≤ eLpNorm f 2 volume + eLpNorm (fun x ↦ f x - fn n x) 2 volume :=
            eLpNorm_sub_le one_le_two
        _ ≤ eLpNorm f 2 volume + ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := add_le_add le_rfl (happrox n)
    have hcomb := hle1.trans (mul_le_mul_right hle2 _)
    have hpow := ENNReal.rpow_le_rpow hcomb (by norm_num : (0 : ℝ) ≤ 2)
    have hmeas_n : AEStronglyMeasurable (lipschitzCauchyOp φ ε (fn n)) volume :=
      (stronglyMeasurable_lipschitzCauchyOp hφ hε
        (hfn_mem n).aestronglyMeasurable).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_n,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one] at hpow
    exact hpow
  have htend_rhs : Tendsto
      (fun n : ℕ ↦ (ENNReal.ofReal C * (eLpNorm f 2 volume +
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) ^ (2 : ℝ)) atTop
      (nhds ((ENNReal.ofReal C * eLpNorm f 2 volume) ^ (2 : ℝ))) := by
    have hinv_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [one_div] using h
    have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv_r
    have hadd : Tendsto (fun n : ℕ ↦ eLpNorm f 2 volume + ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop
        (nhds (eLpNorm f 2 volume)) := by
      simpa [add_zero] using tendsto_const_nhds.add hinv
    have hmul : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C *
        (eLpNorm f 2 volume + ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) atTop
        (nhds (ENNReal.ofReal C * eLpNorm f 2 volume)) :=
      ENNReal.Tendsto.const_mul hadd (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hmul
  have hlint_le : ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal C * eLpNorm f 2 volume) ^ (2 : ℝ) := by
    refine hfatou.trans ?_
    calc liminf (fun n : ℕ ↦ ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε (fn n) x‖ₑ ^ (2 : ℝ)) atTop
        ≤ liminf (fun n : ℕ ↦ (ENNReal.ofReal C * (eLpNorm f 2 volume +
            ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) ^ (2 : ℝ)) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall hfn_bound)
      _ = (ENNReal.ofReal C * eLpNorm f 2 volume) ^ (2 : ℝ) := htend_rhs.liminf_eq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (stronglyMeasurable_lipschitzCauchyOp hφ hε hf.aestronglyMeasurable).aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  calc (∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((ENNReal.ofReal C * eLpNorm f 2 volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal C * eLpNorm f 2 volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]

/-- Membership in $L^2(\mathbb{R})$ of `Complex.lipschitzCauchyOp φ ε f` for every
$f \in L^2(\mathbb{R})$. -/
theorem memLp_two_lipschitzCauchyOp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (lipschitzCauchyOp φ ε f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 <|
    (eLpNorm_lipschitzCauchyOp_le hφ hε hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

end Complex
