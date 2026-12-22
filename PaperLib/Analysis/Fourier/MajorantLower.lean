module

public import PaperLib.Analysis.Fourier.Majorant
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt

import PaperLib.Analysis.Fourier.ValleePoussin
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Lower Fourier Majorant Property, Exact $L^2$ Majorants, and $L^p$ Parseval on `AddCircle T`

This module extends `PaperLib.Analysis.Fourier.Majorant` with the Hardy–Littlewood lower
majorant property (`AddCircle.HasLowerMajorantProperty`), the $L^2$ exact majorant
(`AddCircle.exactMajorantL2`), the $L^1$ lower majorant theorem via measurable square-root
factorization (`AddCircle.hasLowerMajorantProperty_one`), $L^{2k}$ and $L^\infty$ upper majorant
inequalities for general `MemLp` functions, and $L^p$ symmetric partial-sum convergence and
$L^p$–$L^{p'}$ Parseval identities for `1 < p < ∞`.

## Main declarations

* `AddCircle.HasLowerMajorantProperty`, `AddCircle.hasLowerMajorantProperty_iff`:
  the Hardy–Littlewood lower majorant property in $L^p(\mathbb{T}_T)$ with constant $L$.
* `AddCircle.exactMajorantL2`, `AddCircle.memLp_exactMajorantL2`,
  `AddCircle.fourierCoeff_exactMajorantL2`, `AddCircle.isFourierMajorant_exactMajorantL2`,
  `AddCircle.eLpNorm_exactMajorantL2`, `AddCircle.hasLowerMajorantProperty_two`:
  the $L^2$ exact majorant with $\widehat{E_2(f)}(n) = |\widehat{f}(n)|$ and $L(2) = 1$.
* `AddCircle.hasLowerMajorantProperty_one`:
  the $L^1$ lower majorant theorem with $L(1) = 1$.
* `AddCircle.IsFourierMajorant.pow_of_memLp`,
  `AddCircle.IsFourierMajorant.integral_norm_pow_two_mul_le_of_memLp`,
  `AddCircle.IsFourierMajorant.eLpNorm_pow_two_mul_le`,
  `AddCircle.IsFourierMajorant.eLpNorm_top_le`:
  even-integer $L^{2k}$ and $L^\infty$ upper majorant inequalities for `MemLp` functions.
* `AddCircle.tendsto_eLpNorm_circlePartialSum_sub`,
  `AddCircle.tendsto_sum_fourierCoeff_mul_conj`, `AddCircle.norm_lim_sum_fourierCoeff_le`:
  $L^p$ convergence of symmetric Fourier partial sums and $L^p$–$L^{p'}$ Parseval duality for
  $1 < p < \infty$.

## References

* John J. F. Fournier, *Fourier majorants that match norms*, arXiv:2105.11642 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Finset NNReal

namespace AddCircle

section LowerMajorantDef

/-- **Hardy–Littlewood Lower Majorant Property** on `AddCircle T`: `0 ≤ L` and every
`f : AddCircle T → ℂ` with `MemLp f (ENNReal.ofReal p) haarAddCircle` admits a Fourier majorant
`F` in the same `L^p` space with `‖F‖_{L^p} ≤ L * ‖f‖_{L^p}`. -/
def HasLowerMajorantProperty (T : ℝ) [Fact (0 < T)] (p L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ f : AddCircle T → ℂ, MemLp f (ENNReal.ofReal p) haarAddCircle →
    ∃ F : AddCircle T → ℂ, MemLp F (ENNReal.ofReal p) haarAddCircle ∧
      IsFourierMajorant f F ∧
      eLpNorm F (ENNReal.ofReal p) haarAddCircle ≤
        ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal p) haarAddCircle

/-- Definitional characterization of `AddCircle.HasLowerMajorantProperty`. -/
@[simp, grind =] theorem hasLowerMajorantProperty_iff (T : ℝ) [Fact (0 < T)] (p L : ℝ) :
    HasLowerMajorantProperty T p L ↔
      0 ≤ L ∧ ∀ f : AddCircle T → ℂ, MemLp f (ENNReal.ofReal p) haarAddCircle →
        ∃ F : AddCircle T → ℂ, MemLp F (ENNReal.ofReal p) haarAddCircle ∧
          IsFourierMajorant f F ∧
          eLpNorm F (ENNReal.ofReal p) haarAddCircle ≤
            ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal p) haarAddCircle :=
  Iff.rfl

end LowerMajorantDef

section ExactMajorantL2

variable {T : ℝ} [Fact (0 < T)]

lemma memℓp_norm_fourierCoeff (f : AddCircle T → ℂ) (hf : MemLp f 2 haarAddCircle) :
    Memℓp (fun n : ℤ ↦ ((‖fourierCoeff f n‖ : ℝ) : ℂ)) 2 := by
  have hmem : Memℓp ((fourierBasis (T := T)).repr (hf.toLp f) : ℤ → ℂ) 2 :=
    ((fourierBasis (T := T)).repr (hf.toLp f)).memℓp
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem ⊢
  refine hmem.congr fun n ↦ ?_
  simp [fourierBasis_repr, fourierCoeff_congr_ae hf.coeFn_toLp, Complex.norm_real]

/-- The **$L^2$ exact majorant** $E_2(f)$ of `f : AddCircle T → ℂ` (`MemLp f 2 haarAddCircle`),
synthesized from the Hilbert basis `fourierBasis` with Fourier coefficients
$\widehat{E_2(f)}(n) = |\widehat{f}(n)|$. -/
noncomputable def exactMajorantL2 (f : AddCircle T → ℂ) (hf : MemLp f 2 haarAddCircle) :
    AddCircle T → ℂ :=
  ⇑((fourierBasis (T := T)).repr.symm
    ⟨fun n ↦ ((‖fourierCoeff f n‖ : ℝ) : ℂ), memℓp_norm_fourierCoeff f hf⟩)

/-- Square-integrability of `AddCircle.exactMajorantL2`. -/
theorem memLp_exactMajorantL2 (f : AddCircle T → ℂ) (hf : MemLp f 2 haarAddCircle) :
    MemLp (exactMajorantL2 f hf) 2 haarAddCircle :=
  Lp.memLp ((fourierBasis (T := T)).repr.symm
    ⟨fun n ↦ ((‖fourierCoeff f n‖ : ℝ) : ℂ), memℓp_norm_fourierCoeff f hf⟩)

/-- Exact Fourier coefficients $\widehat{E_2(f)}(n) = |\widehat{f}(n)|$ of
`AddCircle.exactMajorantL2`. -/
@[simp, grind =] theorem fourierCoeff_exactMajorantL2 (f : AddCircle T → ℂ)
    (hf : MemLp f 2 haarAddCircle) (n : ℤ) :
    fourierCoeff (exactMajorantL2 f hf) n = ((‖fourierCoeff f n‖ : ℝ) : ℂ) := by
  let v : lp (fun _ : ℤ ↦ ℂ) 2 :=
    ⟨fun m ↦ ((‖fourierCoeff f m‖ : ℝ) : ℂ), memℓp_norm_fourierCoeff f hf⟩
  have h1 : fourierCoeff (exactMajorantL2 f hf) n =
      fourierCoeff ((fourierBasis (T := T)).repr.symm v) n := rfl
  rw [h1, ← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- `AddCircle.exactMajorantL2 f hf` is a Fourier majorant of `f`. -/
theorem isFourierMajorant_exactMajorantL2 (f : AddCircle T → ℂ) (hf : MemLp f 2 haarAddCircle) :
    IsFourierMajorant f (exactMajorantL2 f hf) := by
  rw [isFourierMajorant_iff]
  refine ⟨hf.integrable one_le_two, (memLp_exactMajorantL2 f hf).integrable one_le_two, fun n ↦ ?_⟩
  rw [fourierCoeff_exactMajorantL2]
  simp

/-- `AddCircle.exactMajorantL2 f hf` has the exact same $L^2$ seminorm as `f`. -/
theorem eLpNorm_exactMajorantL2 (f : AddCircle T → ℂ) (hf : MemLp f 2 haarAddCircle) :
    eLpNorm (exactMajorantL2 f hf) 2 haarAddCircle = eLpNorm f 2 haarAddCircle := by
  let v : lp (fun _ : ℤ ↦ ℂ) 2 :=
    ⟨fun m ↦ ((‖fourierCoeff f m‖ : ℝ) : ℂ), memℓp_norm_fourierCoeff f hf⟩
  have hnorm : ‖(fourierBasis (T := T)).repr.symm v‖ = ‖hf.toLp f‖ := by
    rw [← (fourierBasis (T := T)).repr.norm_map,
      ← (fourierBasis (T := T)).repr.norm_map (hf.toLp f),
      LinearIsometryEquiv.apply_symm_apply,
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 2; ext n
    rw [fourierBasis_repr, fourierCoeff_congr_ae hf.coeFn_toLp]
    simp [v, Complex.norm_real]
  have hG_lp : ‖(fourierBasis (T := T)).repr.symm v‖ =
      (eLpNorm (exactMajorantL2 f hf) 2 haarAddCircle).toReal := Lp.norm_def _
  have hf_lp : ‖hf.toLp f‖ = (eLpNorm f 2 haarAddCircle).toReal := Lp.norm_toLp f hf
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) hf.eLpNorm_lt_top.ne).mp
    (hG_lp.symm.trans (hnorm.trans hf_lp))

/-- **$L^2$ Lower Majorant Theorem**: $L^2(\mathbb{T}_T)$ satisfies
`AddCircle.HasLowerMajorantProperty` with constant $L(2) = 1$. -/
theorem hasLowerMajorantProperty_two : HasLowerMajorantProperty T 2 1 := by
  refine ⟨zero_le_one, fun f hf ↦ ?_⟩
  rw [ENNReal.ofReal_ofNat] at hf ⊢
  refine ⟨exactMajorantL2 f hf, memLp_exactMajorantL2 f hf,
    isFourierMajorant_exactMajorantL2 f hf, ?_⟩
  rw [ENNReal.ofReal_one, one_mul, eLpNorm_exactMajorantL2]

end ExactMajorantL2

section LowerMajorantL1

/-- **$L^1$ Lower Majorant Theorem**: $L^1(\mathbb{T}_T)$ satisfies
`AddCircle.HasLowerMajorantProperty` with constant $L(1) = 1$, constructed by factoring
$f = g^2$ with $g \in L^2(\mathbb{T}_T)$, taking $G = E_2(g)$, and setting $F = G^2$. -/
theorem hasLowerMajorantProperty_one {T : ℝ} [Fact (0 < T)] :
    HasLowerMajorantProperty T 1 1 := by
  refine ⟨zero_le_one, fun f hf ↦ ?_⟩
  rw [ENNReal.ofReal_one] at hf ⊢
  let g : AddCircle T → ℂ := fun x ↦ Complex.sqrt (f x)
  have hg_meas : AEStronglyMeasurable g haarAddCircle :=
    (hf.aemeasurable.pow_const (2⁻¹ : ℂ)).aestronglyMeasurable
  have hg_norm_sq : ∀ x : AddCircle T, ‖g x‖ ^ 2 = ‖f x‖ := fun x ↦ by
    dsimp [g]; rw [← norm_pow, Complex.sq_sqrt]
  have hg2 : MemLp g 2 haarAddCircle := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    simpa [hg_norm_sq] using
      hf.integrable_norm_rpow one_ne_zero ENNReal.one_ne_top
  let G : AddCircle T → ℂ := exactMajorantL2 g hg2
  have hG2 : MemLp G 2 haarAddCircle := memLp_exactMajorantL2 g hg2
  let F : AddCircle T → ℂ := G * G
  have hF1 : MemLp F 1 haarAddCircle := by
    rw [memLp_one_iff_integrable]
    exact hG2.integrable_mul hG2
  have hfg : f = g * g := by
    ext x; dsimp [g]; rw [← sq, Complex.sq_sqrt]
  have hmaj : IsFourierMajorant f F := by
    rw [hfg]
    exact (isFourierMajorant_exactMajorantL2 g hg2).mul_of_memLp_two hg2 hG2 hg2 hG2
      (isFourierMajorant_exactMajorantL2 g hg2)
  have hnorm_F : (∫ x : AddCircle T, ‖F x‖ ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖f x‖ ∂haarAddCircle := by
    have h1 : (∫ x : AddCircle T, ‖F x‖ ∂haarAddCircle) =
        ∫ x : AddCircle T, ‖G x‖ ^ 2 ∂haarAddCircle := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [F, sq]
    have h2 : (∫ x : AddCircle T, ‖G x‖ ^ 2 ∂haarAddCircle) =
        ∫ x : AddCircle T, ‖g x‖ ^ 2 ∂haarAddCircle := by
      have hG_eq := eLpNorm_exactMajorantL2 g hg2
      have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
      have hnnG : 0 ≤ ∫ x, ‖G x‖ ^ (2 : ℝ≥0∞).toReal ∂haarAddCircle :=
        integral_nonneg fun _ ↦ by positivity
      have hnng : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ≥0∞).toReal ∂haarAddCircle :=
        integral_nonneg fun _ ↦ by positivity
      rw [hG2.eLpNorm_eq_integral_rpow_norm two_ne_zero h2_top,
        hg2.eLpNorm_eq_integral_rpow_norm two_ne_zero h2_top] at hG_eq
      have hreal := congrArg ENNReal.toReal hG_eq
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnnG _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hnng _)] at hreal
      have hpow := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hreal
      rw [← Real.rpow_mul hnnG, ← Real.rpow_mul hnng] at hpow
      norm_num at hpow
      exact hpow
    rw [h1, h2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact hg_norm_sq x
  refine ⟨F, hF1, hmaj, ?_⟩
  rw [one_mul, eLpNorm_one_eq_lintegral_eNorm hF1.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hF1),
    ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hf), hnorm_F]

end LowerMajorantL1

section MemLpUpperMajorant

variable {T : ℝ} [Fact (0 < T)]

private lemma memLp_pow_two_of_memLp_two_mul {u : AddCircle T → ℂ} {k m : ℕ} (hk : 1 ≤ k)
    (hu : MemLp u ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle) (hm : m ≤ k) :
    MemLp (u ^ m) 2 haarAddCircle := by
  have hmeas : AEStronglyMeasurable (u ^ m) haarAddCircle := hu.aestronglyMeasurable.pow m
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hlt : eLpNorm (u ^ m) 2 haarAddCircle < ∞ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero h2_top hmeas).mpr ?_
    simp only [ENNReal.toReal_ofNat]
    have hu_int := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
      hu.aestronglyMeasurable).mp hu.eLpNorm_lt_top
    simp only [ENNReal.toReal_natCast] at hu_int
    have hdom : (∫⁻ x : AddCircle T, ‖(u ^ m) x‖ₑ ^ (2 : ℝ) ∂haarAddCircle) ≤
        ∫⁻ x : AddCircle T, (1 + ‖u x‖ₑ ^ ((2 * k : ℕ) : ℝ)) ∂haarAddCircle := by
      refine lintegral_mono fun x ↦ ?_
      simp only [Pi.pow_apply, eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        Nat.cast_mul, Nat.cast_ofNat]
      have hexp : (m : ℝ) * 2 ≤ 2 * (k : ℝ) := by exact_mod_cast (show m * 2 ≤ 2 * k by omega)
      rcases le_or_gt ‖u x‖ₑ 1 with hx1 | hx1
      · calc ‖u x‖ₑ ^ ((m : ℝ) * 2) ≤ (1 : ℝ≥0∞) ^ ((m : ℝ) * 2) :=
              ENNReal.rpow_le_rpow hx1 (by positivity)
          _ = 1 := ENNReal.one_rpow _
          _ ≤ 1 + ‖u x‖ₑ ^ (2 * (k : ℝ)) := le_self_add
      · calc ‖u x‖ₑ ^ ((m : ℝ) * 2) ≤ ‖u x‖ₑ ^ (2 * (k : ℝ)) :=
              ENNReal.rpow_le_rpow_of_exponent_le hx1.le hexp
          _ ≤ 1 + ‖u x‖ₑ ^ (2 * (k : ℝ)) := le_add_self
    refine lt_of_le_of_lt hdom ?_
    rw [lintegral_add_left measurable_const]
    have h1 : (∫⁻ _ : AddCircle T, (1 : ℝ≥0∞) ∂haarAddCircle) = 1 := by simp
    rw [h1]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hu_int⟩
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hlt

/-- **Positive power closure of `AddCircle.IsFourierMajorant` in $L^{2k}$**: for every integer
$k \ge 1$ and $f, g \in L^{2k}(\mathbb{T}_T)$ with `IsFourierMajorant f g`, the $k$-th powers
satisfy `IsFourierMajorant (f ^ k) (g ^ k)`. -/
theorem IsFourierMajorant.pow_of_memLp {f g : AddCircle T → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hf : MemLp f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle)
    (hg : MemLp g ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle)
    (h : IsFourierMajorant f g) :
    IsFourierMajorant (f ^ k) (g ^ k) := by
  have hf1 : MemLp f 2 haarAddCircle := by
    simpa only [pow_one] using memLp_pow_two_of_memLp_two_mul hk hf hk
  have hg1 : MemLp g 2 haarAddCircle := by
    simpa only [pow_one] using memLp_pow_two_of_memLp_two_mul hk hg hk
  have haux : ∀ m : ℕ, 1 ≤ m → m ≤ k → IsFourierMajorant (f ^ m) (g ^ m) := by
    intro m hm hmk
    induction m, hm using Nat.le_induction with
    | base => simpa only [pow_one] using h
    | succ n hn ih =>
        rw [pow_succ, pow_succ]
        exact (ih (Nat.le_of_succ_le hmk)).mul_of_memLp_two
          (memLp_pow_two_of_memLp_two_mul hk hf (Nat.le_of_succ_le hmk))
          (memLp_pow_two_of_memLp_two_mul hk hg (Nat.le_of_succ_le hmk)) hf1 hg1 h
  exact haux k hk le_rfl

/-- **Hardy–Littlewood Even-Integer Majorization (Integral Form in $L^{2k}$)**: for $k \ge 1$ and
$f, g \in L^{2k}(\mathbb{T}_T)$ with `IsFourierMajorant f g`, $\int \|f\|^{2k} \le \int \|g\|^{2k}$.
-/
theorem IsFourierMajorant.integral_norm_pow_two_mul_le_of_memLp {f g : AddCircle T → ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hf : MemLp f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle)
    (hg : MemLp g ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle)
    (h : IsFourierMajorant f g) :
    (∫ x : AddCircle T, ‖f x‖ ^ (2 * k) ∂haarAddCircle) ≤
      ∫ x : AddCircle T, ‖g x‖ ^ (2 * k) ∂haarAddCircle := by
  have hpow := h.pow_of_memLp hk hf hg
  have hfk2 := memLp_pow_two_of_memLp_two_mul hk hf le_rfl
  have hgk2 := memLp_pow_two_of_memLp_two_mul hk hg le_rfl
  have hint_sq : ∀ {v : AddCircle T → ℂ}, MemLp v 2 haarAddCircle →
      (∫ x : AddCircle T, ‖v x‖ ^ 2 ∂haarAddCircle) = ∑' n : ℤ, ‖fourierCoeff v n‖ ^ 2 := by
    intro v hv
    have h1 : (∫ x : AddCircle T, ‖(hv.toLp v) x‖ ^ 2 ∂haarAddCircle) =
        ∫ x : AddCircle T, ‖v x‖ ^ 2 ∂haarAddCircle :=
      integral_congr_ae (hv.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [← h1, ← tsum_sq_fourierCoeff (hv.toLp v)]
    congr 1; ext n; rw [fourierCoeff_congr_ae hv.coeFn_toLp]
  have hsum_sq : ∀ {v : AddCircle T → ℂ}, MemLp v 2 haarAddCircle →
      Summable fun n : ℤ ↦ ‖fourierCoeff v n‖ ^ 2 := fun {v} hv ↦
    ((hasSum_sq_fourierCoeff (hv.toLp v)).congr_fun fun n ↦ by
      rw [fourierCoeff_congr_ae hv.coeFn_toLp]).summable
  have hrew : ∀ v : AddCircle T → ℂ, (∫ x, ‖v x‖ ^ (2 * k) ∂haarAddCircle) =
      ∫ x, ‖(v ^ k) x‖ ^ 2 ∂haarAddCircle := fun v ↦ integral_congr_ae (Eventually.of_forall
    fun _ ↦ by dsimp only; rw [Pi.pow_apply, norm_pow, ← pow_mul, mul_comm])
  rw [hrew f, hrew g, hint_sq hfk2, hint_sq hgk2]
  exact (hsum_sq hfk2).tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((hpow.norm_fourierCoeff_le_re n).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2)
    (hsum_sq hgk2)

/-- **Hardy–Littlewood Even-Integer Majorization (`eLpNorm` Form in $L^{2k}$)**: for $k \ge 1$ and
$f, g \in L^{2k}(\mathbb{T}_T)$ with `IsFourierMajorant f g`,
`eLpNorm f (2 * k) haarAddCircle ≤ eLpNorm g (2 * k) haarAddCircle`. -/
theorem IsFourierMajorant.eLpNorm_pow_two_mul_le {f g : AddCircle T → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hf : MemLp f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle)
    (hg : MemLp g ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle)
    (h : IsFourierMajorant f g) :
    eLpNorm f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      eLpNorm g ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
  have h_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hnn_f : 0 ≤ ∫ x, ‖f x‖ ^ (2 * k) ∂haarAddCircle :=
    integral_nonneg fun _ ↦ by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm h_ne0 h_top, hg.eLpNorm_eq_integral_rpow_norm h_ne0 h_top,
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact Real.rpow_le_rpow hnn_f
    (h.integral_norm_pow_two_mul_le_of_memLp hk hf hg) (by positivity)

omit [Fact (0 < T)] in
private lemma continuous_fourierSeries_of_summable {c : ℤ → ℂ}
    (hc : Summable fun k : ℤ ↦ ‖c k‖) :
    Continuous fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier k x :=
  continuous_tsum (fun k ↦ continuous_const.mul (fourier k).continuous) hc
    fun k x ↦ by rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

private lemma tendsto_finset_sum_real {ι : Type*} (S : Finset ι) (a : ι → ℕ → ℝ) (L : ι → ℝ)
    (hL : ∀ i ∈ S, Tendsto (a i) atTop (𝓝 (L i))) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ S, a i m) atTop (𝓝 (∑ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hL b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

private lemma sum_re_fourierCoeff_le_eLpNorm_top {f g : AddCircle T → ℂ}
    (hg : MemLp g ⊤ haarAddCircle) (h : IsFourierMajorant f g) (S : Finset ℤ) :
    ∑ k ∈ S, (fourierCoeff g k).re ≤ (eLpNorm g ⊤ haarAddCircle).toReal := by
  let M : ℝ := (eLpNorm g ⊤ haarAddCircle).toReal
  have hg_ae : ∀ᵐ y ∂haarAddCircle, ‖g y‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := haarAddCircle)] with y hy
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at hy
    exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne hy
  have hcesaro_le : ∀ N : ℕ, 0 < N →
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / (N : ℝ)) * (fourierCoeff g k).re ≤ M := by
    intro N hN
    have hsum_eq : (circleCesaroMean (T := T) N g 0).re =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          (1 - |(k : ℝ)| / (N : ℝ)) * (fourierCoeff g k).re := by
      rw [circleCesaroMean_eq_sum]
      simp only [smul_eq_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hf0 : fourier k (0 : AddCircle T) = 1 := by
        rw [← AddCircle.coe_zero, fourier_coe_apply]; simp
      rw [hf0, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hsum_eq]
    have hconv : (∫ y : AddCircle T, circleFejerKernel N y * g (-y) ∂haarAddCircle) =
        ∫ y : AddCircle T, circleFejerKernel N (-y) * g y ∂haarAddCircle := by
      have hmp := Measure.measurePreserving_neg (haarAddCircle (T := T))
      have hemb := (MeasurableEquiv.neg (AddCircle T)).measurableEmbedding
      simpa only [neg_neg] using hmp.integral_comp hemb (fun y ↦ circleFejerKernel N (-y) * g y)
    calc (circleCesaroMean (T := T) N g 0).re
        ≤ ‖circleCesaroMean (T := T) N g 0‖ := Complex.re_le_norm _
      _ = ‖∫ y : AddCircle T, circleFejerKernel N (-y) * g y ∂haarAddCircle‖ := by
          rw [circleCesaroMean_eq_circleConv N (hg.integrable le_top), circleConv_apply]
          simp only [zero_sub, smul_eq_mul]
          rw [hconv]
      _ ≤ ∫ y : AddCircle T, ‖circleFejerKernel N (-y)‖ * M ∂haarAddCircle := by
          have hker_int : Integrable (fun y : AddCircle T ↦ ‖circleFejerKernel N (-y)‖)
              haarAddCircle :=
            ((continuous_circleFejerKernel N).comp
              continuous_neg).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
          refine norm_integral_le_of_norm_le (hker_int.mul_const M) ?_
          filter_upwards [hg_ae] with y hy
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = M * ∫ y : AddCircle T, ‖circleFejerKernel N (-y)‖ ∂haarAddCircle := by
          rw [integral_mul_const, mul_comm]
      _ = M := by
          have hmp := Measure.measurePreserving_neg (haarAddCircle (T := T))
          have hemb := (MeasurableEquiv.neg (AddCircle T)).measurableEmbedding
          have hneg : (∫ y : AddCircle T, ‖circleFejerKernel N (-y)‖ ∂haarAddCircle) =
              ∫ y : AddCircle T, ‖circleFejerKernel N y‖ ∂haarAddCircle :=
            hmp.integral_comp hemb (fun y ↦ ‖circleFejerKernel N y‖)
          rw [hneg, integral_norm_circleFejerKernel hN, mul_one]
  let K : ℕ := S.sup Int.natAbs
  have htend : Tendsto (fun m : ℕ ↦
      ∑ k ∈ S, (1 - |(k : ℝ)| / ((K + m + 1 : ℕ) : ℝ)) * (fourierCoeff g k).re) atTop
      (𝓝 (∑ k ∈ S, (fourierCoeff g k).re)) := by
    refine tendsto_finset_sum_real S _ _ fun k _ ↦ ?_
    have hden : Tendsto (fun m : ℕ ↦ ((K + m + 1 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ (K : ℝ) + ((m : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (K : ℝ)
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      refine h1.congr fun m ↦ ?_
      push_cast
      ring
    have hdiv : Tendsto (fun m : ℕ ↦ |(k : ℝ)| / ((K + m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const (fourierCoeff g k).re
  refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  let N := K + m + 1
  have hN : 0 < N := by omega
  have hsub : S ⊆ Finset.Ioo (-(N : ℤ)) N := by
    intro k hk
    have hkK : k.natAbs ≤ K := Finset.le_sup hk
    rw [Finset.mem_Ioo]
    omega
  calc ∑ k ∈ S, (1 - |(k : ℝ)| / (N : ℝ)) * (fourierCoeff g k).re
      ≤ ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          (1 - |(k : ℝ)| / (N : ℝ)) * (fourierCoeff g k).re := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
        rw [Finset.mem_Ioo] at hk
        have hkN : |(k : ℝ)| ≤ (N : ℝ) := by
          rw [abs_le]
          exact ⟨by exact_mod_cast (by omega : -(N : ℤ) ≤ k),
            by exact_mod_cast (by omega : k ≤ N)⟩
        have h1 : 0 ≤ 1 - |(k : ℝ)| / (N : ℝ) :=
          sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr hkN)
        exact mul_nonneg h1 (h.re_fourierCoeff_nonneg k)
    _ ≤ M := hcesaro_le N hN

private lemma fourierCoeff_tsum_fourier {c : ℤ → ℂ} (hc : Summable fun m : ℤ ↦ ‖c m‖) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ ∑' m : ℤ, c m * fourier m x) k = c k := by
  change ∫ x : AddCircle T, fourier (-k) x •
      (∑' m : ℤ, c m * fourier m x) ∂haarAddCircle = c k
  have hpt : (fun x : AddCircle T ↦
      fourier (-k) x • (∑' m : ℤ, c m * fourier m x)) =
      fun x : AddCircle T ↦
        ∑' m : ℤ, c m * (fourier (-k) x • fourier m x) := by
    ext x
    have hsumm_x : Summable fun m : ℤ ↦ c m * fourier m x :=
      Summable.of_norm (hc.congr fun m ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one])
    have hclm := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (fourier (-k) x)).map_tsum hsumm_x
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] at hclm ⊢
    rw [mul_comm, hclm]
    refine tsum_congr fun m ↦ by ring
  have hint_m : ∀ m : ℤ, Integrable
      (fun x : AddCircle T ↦ c m * (fourier (-k) x • fourier m x))
      haarAddCircle := fun m ↦
    ((fourier (-k)).continuous.smul (fourier m).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _) |>.const_mul _
  have hsum_int : Summable fun m : ℤ ↦
      ∫ x : AddCircle T, ‖c m * (fourier (-k) x • fourier m x)‖
        ∂haarAddCircle := by
    refine hc.congr fun m ↦ ?_
    have hn : (fun x : AddCircle T ↦ ‖c m * (fourier (-k) x • fourier m x)‖) =
        fun _ ↦ ‖c m‖ := by
      ext x
      rw [norm_mul, norm_smul, fourier_apply, Circle.norm_coe, fourier_apply,
        Circle.norm_coe, mul_one, mul_one]
    simp_rw [hn, integral_const, probReal_univ, one_smul]
  rw [hpt, ← integral_tsum_of_summable_integral_norm hint_m hsum_int]
  have hterm : ∀ m : ℤ,
      (∫ x : AddCircle T, c m * (fourier (-k) x • fourier m x) ∂haarAddCircle) =
        if k = m then c m else 0 := fun m ↦ by
    rw [integral_const_mul]
    change c m * fourierCoeff (fourier m) k = _
    rw [fourierCoeff_fourier, Pi.single_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  simpa only [eq_comm] using tsum_ite_eq k c

/-- **$L^\infty$ Upper Majorant Inequality**: if $f, g \in L^\infty(\mathbb{T}_T)$ satisfy
`IsFourierMajorant f g`, then `eLpNorm f ⊤ haarAddCircle ≤ eLpNorm g ⊤ haarAddCircle`. -/
theorem IsFourierMajorant.eLpNorm_top_le {f g : AddCircle T → ℂ}
    (_hf : MemLp f ⊤ haarAddCircle) (hg : MemLp g ⊤ haarAddCircle)
    (h : IsFourierMajorant f g) :
    eLpNorm f ⊤ haarAddCircle ≤ eLpNorm g ⊤ haarAddCircle := by
  let M : ℝ := (eLpNorm g ⊤ haarAddCircle).toReal
  have hsumm_g : Summable fun k : ℤ ↦ (fourierCoeff g k).re :=
    summable_of_sum_le (fun k ↦ h.re_fourierCoeff_nonneg k)
      (sum_re_fourierCoeff_le_eLpNorm_top hg h)
  have hsumm_f : Summable fun k : ℤ ↦ ‖fourierCoeff f k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ h.norm_fourierCoeff_le_re k) hsumm_g
  have htsum_f : ∑' k : ℤ, ‖fourierCoeff f k‖ ≤ M :=
    (hsumm_f.tsum_le_tsum (fun k ↦ h.norm_fourierCoeff_le_re k) hsumm_g).trans
      (hsumm_g.tsum_le_of_sum_le (sum_re_fourierCoeff_le_eLpNorm_top hg h))
  let hfn : AddCircle T → ℂ := fun x ↦ ∑' m : ℤ, fourierCoeff f m * fourier m x
  have hh_cont : Continuous hfn := continuous_fourierSeries_of_summable hsumm_f
  have hae : f =ᵐ[haarAddCircle] hfn :=
    h.integrable_left.ae_eq_of_forall_fourierCoeff_eq
      (hh_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      fun k ↦ (fourierCoeff_tsum_fourier hsumm_f k).symm
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hh_cont.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (calc
    ‖hfn x‖ ≤ ∑' k : ℤ, ‖fourierCoeff f k * fourier k x‖ :=
        norm_tsum_le_tsum_norm (hsumm_f.congr fun k ↦ by
          rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one])
    _ = ∑' k : ℤ, ‖fourierCoeff f k‖ := by
        congr 1; ext k; rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    _ ≤ M := htsum_f)

end MemLpUpperMajorant

section LpPartialSumParseval

variable {T : ℝ} [Fact (0 < T)]

/-- **$L^p$ Convergence of Symmetric Fourier Partial Sums (`1 < p < ∞`)**: for every
$1 < p < \infty$ and every $f \in L^p(\mathbb{T}_T)$, the symmetric partial sums
`circlePartialSum N f` converge to `f` in $L^p(\mathbb{T}_T)$ as $N \to \infty$. -/
theorem tendsto_eLpNorm_circlePartialSum_sub {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    Tendsto (fun N : ℕ ↦ eLpNorm (circlePartialSum N f - f) p haarAddCircle) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_circlePartialSum_le (T := T) hp hp_top
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let C1 : ℝ≥0∞ := (C : ℝ≥0∞) + 1
  have hC1_pos : 0 < C1 := by positivity
  have hC1_top : C1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
  have hcesaro := ENNReal.tendsto_atTop_zero.mp
    (tendsto_eLpNorm_circleCesaroMean_sub (T := T) hp.le hp_top hf) (ε / C1)
    (ENNReal.div_pos hε.ne' hC1_top)
  obtain ⟨M, hM⟩ := hcesaro
  refine ⟨M, fun N hN ↦ ?_⟩
  let P : AddCircle T → ℂ := circleCesaroMean M f
  have hP_mem : MemLp P p haarAddCircle :=
    (continuous_circleCesaroMean M f).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hP_fixed : circlePartialSum N P = P := by
    ext x
    have hP_eq : P = fun y ↦ ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
        (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) * fourier k y := by
      ext y; rw [show P y = circleCesaroMean M f y from rfl, circleCesaroMean_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]; ring
    rw [hP_eq, circlePartialSum_eq_self_of_finset_sum _ _
      (Finset.sup_le fun k hk ↦ by rw [Finset.mem_Ioo] at hk; omega) x]
  have hsplit : circlePartialSum N f - f = circlePartialSum N (f - P) + (P - f) := by
    ext x
    rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply,
      circlePartialSum_sub N (hf.integrable hp.le) (hP_mem.integrable hp.le), hP_fixed]
    ring
  calc eLpNorm (circlePartialSum N f - f) p haarAddCircle
      = eLpNorm (circlePartialSum N (f - P) + (P - f)) p haarAddCircle := by rw [hsplit]
    _ ≤ eLpNorm (circlePartialSum N (f - P)) p haarAddCircle +
          eLpNorm (P - f) p haarAddCircle :=
        eLpNorm_add_le hp.le
    _ ≤ (C : ℝ≥0∞) * eLpNorm (f - P) p haarAddCircle + eLpNorm (P - f) p haarAddCircle :=
        add_le_add_left (hC (f - P) (hf.sub hP_mem) N) _
    _ = C1 * eLpNorm (P - f) p haarAddCircle := by
        rw [show eLpNorm (f - P) p haarAddCircle = eLpNorm (P - f) p haarAddCircle by
          rw [← eLpNorm_neg (P - f), neg_sub], add_mul, one_mul]
    _ ≤ C1 * (ε / C1) := mul_le_mul_of_nonneg_left (hM M le_rfl) (zero_le (a := C1))
    _ = ε := ENNReal.mul_div_cancel hC1_pos.ne' hC1_top

private lemma integral_mul_norm_le_of_conjExponent {p : ℝ≥0∞} (hp : 1 < p) (_hp_top : p ≠ ∞)
    {u v : AddCircle T → ℂ} (hu : MemLp u p haarAddCircle)
    (hv : MemLp v p.conjExponent haarAddCircle) :
    Integrable (fun x ↦ u x * v x) haarAddCircle ∧
      ∫ x : AddCircle T, ‖u x * v x‖ ∂haarAddCircle ≤
        (eLpNorm u p haarAddCircle).toReal * (eLpNorm v p.conjExponent haarAddCircle).toReal := by
  have : ENNReal.HolderConjugate p p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.le
  have huv : MemLp (fun x ↦ u x * v x) 1 haarAddCircle := hu.mul hv
  refine ⟨memLp_one_iff_integrable.mp huv, ?_⟩
  have henorm : eLpNorm (fun x ↦ u x * v x) 1 haarAddCircle ≤
      eLpNorm u p haarAddCircle * eLpNorm v p.conjExponent haarAddCircle :=
    eLpNorm_smul_le_mul_eLpNorm hu.aestronglyMeasurable hv.aestronglyMeasurable
  have h1 := memLp_one_iff_integrable.mp huv
  rw [eLpNorm_one_eq_lintegral_eNorm huv.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm h1] at henorm
  have hbound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne) henorm
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul] at hbound

/-- **$L^p$–$L^{p'}$ Symmetric Partial-Sum Parseval Identity (`1 < p < ∞`)**: for
$1 < p < \infty$, $f \in L^p(\mathbb{T}_T)$, and $g \in L^{p'}(\mathbb{T}_T)$, the symmetric
Fourier bilinear partial sums $\sum_{n = -N}^N \widehat{f}(n)\,\overline{\widehat{g}(n)}$
converge as $N \to \infty$ to $\int_{\mathbb{T}_T} f\,\overline{g}\,\mathrm{d}\mu_T$. -/
theorem tendsto_sum_fourierCoeff_mul_conj {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f g : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle)
    (hg : MemLp g p.conjExponent haarAddCircle) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff f n * starRingEnd ℂ (fourierCoeff g n)) atTop
      (𝓝 (∫ x : AddCircle T, f x * starRingEnd ℂ (g x) ∂haarAddCircle)) := by
  have hq_one : 1 ≤ p.conjExponent := le_self_add
  have hg_conj : MemLp (fun x ↦ starRingEnd ℂ (g x)) p.conjExponent haarAddCircle := hg.star
  have hsum_int : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f n * starRingEnd ℂ (fourierCoeff g n)) =
        ∫ x : AddCircle T, circlePartialSum N f x * starRingEnd ℂ (g x) ∂haarAddCircle := by
    intro N
    have hfun : (fun x : AddCircle T ↦ circlePartialSum N f x * starRingEnd ℂ (g x)) =
        fun x : AddCircle T ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          fourierCoeff f n * (fourier n x * starRingEnd ℂ (g x)) := by
      ext x; simp only [circlePartialSum_apply, Finset.sum_mul, smul_eq_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hfc : starRingEnd ℂ (fourierCoeff g n) =
          ∫ x : AddCircle T, fourier n x * starRingEnd ℂ (g x) ∂haarAddCircle := by
        change starRingEnd ℂ (∫ x : AddCircle T, fourier (-n) x • g x ∂haarAddCircle) = _
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, map_mul]
        have hsf : starRingEnd ℂ (fourier (-n) x) = fourier n x := by
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
          rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
          congr 1
          simp only [Int.cast_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
            map_neg, map_intCast, Complex.conj_ofNat]
          ring
        rw [hsf]
      exact hfc
    · intro n _
      exact ((Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (hg.integrable hq_one)).bdd_mul
        (fourier n).continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])).const_mul _
  simp_rw [hsum_int]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N : ℕ,
      ‖(∫ x : AddCircle T, circlePartialSum N f x * starRingEnd ℂ (g x) ∂haarAddCircle) -
        ∫ x : AddCircle T, f x * starRingEnd ℂ (g x) ∂haarAddCircle‖ ≤
        (eLpNorm (circlePartialSum N f - f) p haarAddCircle).toReal *
          (eLpNorm g p.conjExponent haarAddCircle).toReal := by
    intro N
    have h1 := (integral_mul_norm_le_of_conjExponent hp hp_top
      ((continuous_circlePartialSum N f).memLp_of_hasCompactSupport (.of_compactSpace _))
      hg_conj).1
    have h2 := (integral_mul_norm_le_of_conjExponent hp hp_top hf hg_conj).1
    rw [← integral_sub h1 h2]
    have hsub_eq : (fun x : AddCircle T ↦
        circlePartialSum N f x * starRingEnd ℂ (g x) - f x * starRingEnd ℂ (g x)) =
        fun x : AddCircle T ↦ (circlePartialSum N f - f) x * starRingEnd ℂ (g x) := by
      ext x; simp [sub_mul]
    rw [hsub_eq]
    have hsn_mem : MemLp (circlePartialSum N f - f) p haarAddCircle :=
      ((continuous_circlePartialSum N f).memLp_of_hasCompactSupport (.of_compactSpace _)).sub hf
    calc ‖∫ x : AddCircle T, (circlePartialSum N f - f) x * starRingEnd ℂ (g x) ∂haarAddCircle‖
        ≤ ∫ x : AddCircle T, ‖(circlePartialSum N f - f) x * starRingEnd ℂ (g x)‖
            ∂haarAddCircle := norm_integral_le_integral_norm _
      _ ≤ (eLpNorm (circlePartialSum N f - f) p haarAddCircle).toReal *
            (eLpNorm (fun x ↦ starRingEnd ℂ (g x)) p.conjExponent haarAddCircle).toReal :=
          (integral_mul_norm_le_of_conjExponent hp hp_top hsn_mem hg_conj).2
      _ = (eLpNorm (circlePartialSum N f - f) p haarAddCircle).toReal *
            (eLpNorm g p.conjExponent haarAddCircle).toReal := by
          congr 2
          exact eLpNorm_congr_norm_ae hg_conj.aestronglyMeasurable hg.aestronglyMeasurable
            (Eventually.of_forall fun x ↦ RCLike.norm_conj _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have ht0 : Tendsto (fun N : ℕ ↦ (eLpNorm (circlePartialSum N f - f) p haarAddCircle).toReal)
      atTop (𝓝 0) := by
    have hcomp : Tendsto (ENNReal.toReal ∘
        fun N : ℕ ↦ eLpNorm (circlePartialSum N f - f) p haarAddCircle) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (tendsto_eLpNorm_circlePartialSum_sub hp hp_top hf))
    exact hcomp
  simpa using ht0.mul_const (eLpNorm g p.conjExponent haarAddCircle).toReal

/-- **$L^p$–$L^{p'}$ Parseval–Hölder Bound (`1 < p < ∞`)**: for $1 < p < \infty$,
$f \in L^p(\mathbb{T}_T)$, and $g \in L^{p'}(\mathbb{T}_T)$,
`‖∫ x, f x * starRingEnd ℂ (g x)‖ ≤ (eLpNorm f p).toReal * (eLpNorm g p.conjExponent).toReal`.
-/
theorem norm_lim_sum_fourierCoeff_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f g : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle)
    (hg : MemLp g p.conjExponent haarAddCircle) :
    ‖∫ x : AddCircle T, f x * starRingEnd ℂ (g x) ∂haarAddCircle‖ ≤
      (eLpNorm f p haarAddCircle).toReal * (eLpNorm g p.conjExponent haarAddCircle).toReal := by
  have hg_conj : MemLp (fun x ↦ starRingEnd ℂ (g x)) p.conjExponent haarAddCircle := hg.star
  calc ‖∫ x : AddCircle T, f x * starRingEnd ℂ (g x) ∂haarAddCircle‖
      ≤ ∫ x : AddCircle T, ‖f x * starRingEnd ℂ (g x)‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
    _ ≤ (eLpNorm f p haarAddCircle).toReal *
          (eLpNorm (fun x ↦ starRingEnd ℂ (g x)) p.conjExponent haarAddCircle).toReal :=
        (integral_mul_norm_le_of_conjExponent hp hp_top hf hg_conj).2
    _ = (eLpNorm f p haarAddCircle).toReal * (eLpNorm g p.conjExponent haarAddCircle).toReal := by
        congr 2
        exact eLpNorm_congr_norm_ae hg_conj.aestronglyMeasurable hg.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ RCLike.norm_conj _)

end LpPartialSumParseval

end AddCircle
