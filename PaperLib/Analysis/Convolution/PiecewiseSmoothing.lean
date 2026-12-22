module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Convolution.Basic

/-!
# Half-Line Jump-Discontinuous Convolutions and Piecewise-$C^1$ Smoothing

Quantitative Lipschitz smoothing and Leibniz differentiation for one-dimensional convolutions of
jump-discontinuous causal profiles with bounded or clamped piecewise-$C^1$ functions, together with
truncated linear Leibniz identities and perturbed strong convexity criteria on compact intervals.

## Main declarations

* `MeasureTheory.intervalClamp`, `LipschitzOnWith.intervalClamp`,
  `MeasureTheory.IsPiecewiseLipDerivDecomp`, `MeasureTheory.HasPiecewiseLipDerivOn`,
  `MeasureTheory.piecewiseClampDeriv`, `MeasureTheory.posPartExpectation`,
  `MeasureTheory.upperTruncLinearIntegral`, `MeasureTheory.lowerTruncLinearIntegral`,
  `MeasureTheory.twoSidedTruncLinear`.
* `MeasureTheory.abs_convolution_sub_le_of_halfLine_lipschitz`,
  `MeasureTheory.IsPiecewiseLipDerivDecomp.lipschitzWith_intervalClamp`,
  `MeasureTheory.IsPiecewiseLipDerivDecomp.hasDerivAt_convolution_intervalClamp`,
  `MeasureTheory.HasPiecewiseLipDerivOn.lipschitzWith_convolution_deriv_intervalClamp`.
* `MeasureTheory.hasDerivAt_twoSidedTruncLinear`, `MeasureTheory.strongConvexOn_Icc_of_deriv2_ge`,
  `MeasureTheory.strongConvexOn_twoSidedTruncLinear`,
  `MeasureTheory.strongConvexOn_perturbed_posPartExpectation`,
  `MeasureTheory.convexOn_perturbed_posPartExpectation`, `MeasureTheory.causalExpDensity`,
  `MeasureTheory.strongConvexOn_causalExpDensity_witness`.
-/

public section
noncomputable section
namespace MeasureTheory
open ContinuousLinearMap Filter Set Topology
open scoped Convolution NNReal

/-! ### Section 1: Clamped Extensions, Piecewise-$C^1$ Regularity, and Truncated Expectations -/
section Definitions
/-- Interval clamped extension $F_{[a, b]}(x) = F(\min(\max(x, a), b))$ on $\mathbb{R}$. -/
def intervalClamp (a b : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := F (min (max x a) b)

/-- Definitional formula for `MeasureTheory.intervalClamp`. -/
theorem intervalClamp_def (a b : ℝ) (F : ℝ → ℝ) :
    intervalClamp a b F = fun x ↦ F (min (max x a) b) := by rfl

/-- Pointwise evaluation of `MeasureTheory.intervalClamp`. -/
@[simp, grind =] theorem intervalClamp_apply (a b : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    intervalClamp a b F x = F (min (max x a) b) := by rfl

/-- Inside $[a, b]$, `intervalClamp a b F` agrees with `F`. -/
theorem intervalClamp_of_mem_Icc {a b x : ℝ} (F : ℝ → ℝ) (hx : x ∈ Icc a b) :
    intervalClamp a b F x = F x := by rw [intervalClamp_apply, max_eq_left hx.1, min_eq_left hx.2]

/-- Below $a$ (when $a \le b$), `intervalClamp a b F` takes the constant value `F a`. -/
theorem intervalClamp_of_le {a b x : ℝ} (F : ℝ → ℝ) (hab : a ≤ b) (hx : x ≤ a) :
    intervalClamp a b F x = F a := by rw [intervalClamp_apply, max_eq_right hx, min_eq_left hab]

/-- Above $b$, `intervalClamp a b F` takes the constant value `F b`. -/
theorem intervalClamp_of_ge {a b x : ℝ} (F : ℝ → ℝ) (hx : b ≤ x) : intervalClamp a b F x = F b := by
  rw [intervalClamp_apply, min_eq_right (hx.trans (le_max_left x a))]

/-- Clamping a $K$-Lipschitz function on $[a, b]$ ($a \le b$) gives a globally $K$-Lipschitz map. -/
theorem _root_.LipschitzOnWith.intervalClamp {a b : ℝ} {K : ℝ≥0} {F : ℝ → ℝ} (hab : a ≤ b)
    (hF : LipschitzOnWith K F (Icc a b)) : LipschitzWith K (intervalClamp a b F) := fun x y ↦ by
  have hm : ∀ t : ℝ, min (max t a) b ∈ Icc a b :=
    fun t ↦ ⟨le_min (le_max_right t a) hab, min_le_right _ b⟩
  calc edist (F (min (max x a) b)) (F (min (max y a) b))
      ≤ K * edist (min (max x a) b) (min (max y a) b) := hF (hm x) (hm y)
    _ ≤ K * (1 * edist x y) := by gcongr; exact ((LipschitzWith.id.max_const a).min_const b) x y
    _ = K * edist x y := by rw [one_mul]

/-- Explicit knot-piece decomposition witnessing that $F$ is piecewise-$C^1$ on $[a, b]$ with
Lipschitz piece derivatives bounded in absolute value by $M$. -/
def IsPiecewiseLipDerivDecomp (m : ℕ) (a b M : ℝ) (z : Fin (m + 1) → ℝ)
    (Fp Fp' : Fin m → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  z 0 = a ∧ z (Fin.last m) = b ∧ StrictMono z ∧ 0 ≤ M ∧
    ∀ i : Fin m, EqOn F (Fp i) (Icc (z i.castSucc) (z i.succ)) ∧
      (∀ x ∈ Icc (z i.castSucc) (z i.succ),
        HasDerivWithinAt (Fp i) (Fp' i x) (Icc (z i.castSucc) (z i.succ)) x) ∧
      (∀ x ∈ Icc (z i.castSucc) (z i.succ), |Fp' i x| ≤ M) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (Fp' i) (Icc (z i.castSucc) (z i.succ))

/-- Definitional characterization of `MeasureTheory.IsPiecewiseLipDerivDecomp`. -/
@[simp, grind =] theorem isPiecewiseLipDerivDecomp_iff {m : ℕ} {a b M : ℝ}
    {z : Fin (m + 1) → ℝ} {Fp Fp' : Fin m → ℝ → ℝ} {F : ℝ → ℝ} :
    IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F ↔
      z 0 = a ∧ z (Fin.last m) = b ∧ StrictMono z ∧ 0 ≤ M ∧
        ∀ i : Fin m, EqOn F (Fp i) (Icc (z i.castSucc) (z i.succ)) ∧
          (∀ x ∈ Icc (z i.castSucc) (z i.succ),
            HasDerivWithinAt (Fp i) (Fp' i x) (Icc (z i.castSucc) (z i.succ)) x) ∧
          (∀ x ∈ Icc (z i.castSucc) (z i.succ), |Fp' i x| ≤ M) ∧
          ∃ K : ℝ≥0, LipschitzOnWith K (Fp' i) (Icc (z i.castSucc) (z i.succ)) := by rfl

/-- Convenience constructor for `IsPiecewiseLipDerivDecomp` from global `LipschitzWith` piece
derivatives. -/
theorem IsPiecewiseLipDerivDecomp.of_lipschitzWith {m : ℕ} {a b M : ℝ} {z : Fin (m + 1) → ℝ}
    {Fp Fp' : Fin m → ℝ → ℝ} {F : ℝ → ℝ} (hz0 : z 0 = a) (hzm : z (Fin.last m) = b)
    (hmono : StrictMono z) (hM : 0 ≤ M)
    (heq : ∀ i : Fin m, EqOn F (Fp i) (Icc (z i.castSucc) (z i.succ)))
    (hderiv : ∀ i : Fin m, ∀ x ∈ Icc (z i.castSucc) (z i.succ),
      HasDerivWithinAt (Fp i) (Fp' i x) (Icc (z i.castSucc) (z i.succ)) x)
    (hbdd : ∀ i : Fin m, ∀ x ∈ Icc (z i.castSucc) (z i.succ), |Fp' i x| ≤ M)
    (hlip : ∀ i : Fin m, ∃ K : ℝ≥0, LipschitzWith K (Fp' i)) :
    IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F :=
  ⟨hz0, hzm, hmono, hM, fun i ↦ ⟨heq i, hderiv i, hbdd i,
    let ⟨K, hK⟩ := hlip i; ⟨K, hK.lipschitzOnWith⟩⟩⟩

private def knotSeq {m : ℕ} (z : Fin (m + 1) → ℝ) (b : ℝ) (k : ℕ) : ℝ :=
  if hk : k < m + 1 then z ⟨k, hk⟩ else b

private lemma knotSeq_zero {m : ℕ} {a b : ℝ} {z : Fin (m + 1) → ℝ} (h0 : z 0 = a) :
    knotSeq z b 0 = a := by simp [knotSeq, h0]

private lemma knotSeq_last {m : ℕ} {b : ℝ} {z : Fin (m + 1) → ℝ} (hm : z (Fin.last m) = b) :
    knotSeq z b m = b := by simp only [knotSeq, Nat.lt_succ_self m, ↓reduceDIte]; exact hm

private lemma knotSeq_castSucc {m : ℕ} (z : Fin (m + 1) → ℝ) (b : ℝ) {k : ℕ} (hk : k < m) :
    knotSeq z b k = z (⟨k, hk⟩ : Fin m).castSucc := by
  simp only [knotSeq, Nat.lt_succ_of_lt hk, ↓reduceDIte, Fin.castSucc_mk]

private lemma knotSeq_succ {m : ℕ} (z : Fin (m + 1) → ℝ) (b : ℝ) {k : ℕ} (hk : k < m) :
    knotSeq z b (k + 1) = z (⟨k, hk⟩ : Fin m).succ := by
  simp only [knotSeq, Nat.succ_lt_succ hk, ↓reduceDIte, Fin.succ_mk]

namespace IsPiecewiseLipDerivDecomp
variable {m : ℕ} {a b M : ℝ} {z : Fin (m + 1) → ℝ} {Fp Fp' : Fin m → ℝ → ℝ} {F : ℝ → ℝ}
/-- Derivative bound $M$ in `IsPiecewiseLipDerivDecomp` is nonnegative. -/
theorem nonneg (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) : 0 ≤ M := h.2.2.2.1

/-- Interval endpoints satisfy $a \le b$ under `IsPiecewiseLipDerivDecomp`. -/
theorem le (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) : a ≤ b := by
  rw [← h.1, ← h.2.1]; exact h.2.2.1.monotone (Fin.zero_le _)

private lemma knot_mem_Icc (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) (j : Fin (m + 1)) :
    z j ∈ Icc a b := by
  rw [← h.1, ← h.2.1]; exact ⟨h.2.2.1.monotone (Fin.zero_le j), h.2.2.1.monotone (Fin.le_last j)⟩

private lemma contDiffOn_piece (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) (i : Fin m) :
    ContDiffOn ℝ 1 F (Icc (z i.castSucc) (z i.succ)) := by
  obtain ⟨heq, hd, _, K, hK⟩ := h.2.2.2.2 i
  refine (TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := fun j ↦ match j with | 0 => Fp i | 1 => Fp' i | _ + 2 => 0)
    (eqOn_refl (Fp i) _) (fun j hj ↦ ?_) (fun j hj x hx ↦ ?_)).congr heq
  · interval_cases j; · exact fun x hx ↦ (hd x hx).continuousWithinAt
    · exact hK.continuousOn
  · interval_cases j; exact (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Every quantitative `IsPiecewiseLipDerivDecomp` induces qualitative `TauCeti.IsPiecewiseC1On`. -/
theorem isPiecewiseC1On (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) :
    TauCeti.IsPiecewiseC1On F a b := by
  have hchain := TauCeti.IsPiecewiseC1On.trans_iterate (γ := F) (t := knotSeq z b) (n := m)
    fun k hk ↦ by
      rw [knotSeq_castSucc z b hk, knotSeq_succ z b hk]
      refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
      rw [uIcc_of_le (h.2.2.1 Fin.castSucc_lt_succ).le]; exact h.contDiffOn_piece ⟨k, hk⟩
  rwa [knotSeq_zero h.1, knotSeq_last h.2.1] at hchain
end IsPiecewiseLipDerivDecomp

/-- Existential predicate asserting that $F$ is piecewise-$C^1$ on $[a, b]$ with Lipschitz piece
derivatives bounded in absolute value by $M$. -/
def HasPiecewiseLipDerivOn (a b M : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (z : Fin (m + 1) → ℝ) (Fp Fp' : Fin m → ℝ → ℝ),
    IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F

/-- Definitional characterization of `MeasureTheory.HasPiecewiseLipDerivOn`. -/
@[simp, grind =] theorem hasPiecewiseLipDerivOn_iff {a b M : ℝ} {F : ℝ → ℝ} :
    HasPiecewiseLipDerivOn a b M F ↔ ∃ (m : ℕ) (z : Fin (m + 1) → ℝ) (Fp Fp' : Fin m → ℝ → ℝ),
      IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F := by rfl

/-- Derivative bound $M$ in `HasPiecewiseLipDerivOn` is nonnegative. -/
theorem HasPiecewiseLipDerivOn.nonneg {a b M : ℝ} {F : ℝ → ℝ} (h : HasPiecewiseLipDerivOn a b M F) :
    0 ≤ M := let ⟨_, _, _, _, hd⟩ := h; hd.nonneg

/-- Interval endpoints satisfy $a \le b$ under `HasPiecewiseLipDerivOn`. -/
theorem HasPiecewiseLipDerivOn.le {a b M : ℝ} {F : ℝ → ℝ} (h : HasPiecewiseLipDerivOn a b M F) :
    a ≤ b := let ⟨_, _, _, _, hd⟩ := h; hd.le

/-- Quantitative `HasPiecewiseLipDerivOn` implies qualitative `TauCeti.IsPiecewiseC1On`. -/
theorem HasPiecewiseLipDerivOn.isPiecewiseC1On {a b M : ℝ} {F : ℝ → ℝ}
    (h : HasPiecewiseLipDerivOn a b M F) : TauCeti.IsPiecewiseC1On F a b :=
  let ⟨_, _, _, _, hd⟩ := h; hd.isPiecewiseC1On

/-- Clamped piecewise derivative $D_{z, F'}(u) = \sum_i \mathbf{1}_{(z_i, z_{i+1}]}(u)\,F'_i(u)$. -/
def piecewiseClampDeriv (m : ℕ) (z : Fin (m + 1) → ℝ) (Fp' : Fin m → ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin m, (Ioc (z i.castSucc) (z i.succ)).indicator (Fp' i) u

/-- Definitional formula for `MeasureTheory.piecewiseClampDeriv`. -/
theorem piecewiseClampDeriv_def (m : ℕ) (z : Fin (m + 1) → ℝ) (Fp' : Fin m → ℝ → ℝ) :
    piecewiseClampDeriv m z Fp' =
      fun u ↦ ∑ i : Fin m, (Ioc (z i.castSucc) (z i.succ)).indicator (Fp' i) u := by rfl

/-- Pointwise evaluation of `MeasureTheory.piecewiseClampDeriv`. -/
@[simp, grind =]
theorem piecewiseClampDeriv_apply (m : ℕ) (z : Fin (m + 1) → ℝ) (Fp' : Fin m → ℝ → ℝ) (u : ℝ) :
    piecewiseClampDeriv m z Fp' u =
      ∑ i : Fin m, (Ioc (z i.castSucc) (z i.succ)).indicator (Fp' i) u := by rfl

/-- Positive-part expectation $\mathcal{E}_+(F, \rho)(z) = \int F(\max(z - w, 0))\,\rho(w)$. -/
def posPartExpectation (F ρ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ w : ℝ, F (max (z - w) 0) * ρ w

/-- Definitional formula for `MeasureTheory.posPartExpectation`. -/
theorem posPartExpectation_def (F ρ : ℝ → ℝ) :
    posPartExpectation F ρ = fun z ↦ ∫ w : ℝ, F (max (z - w) 0) * ρ w := by rfl

/-- Pointwise evaluation of `MeasureTheory.posPartExpectation`. -/
@[simp, grind =] theorem posPartExpectation_apply (F ρ : ℝ → ℝ) (z : ℝ) :
    posPartExpectation F ρ z = ∫ w : ℝ, F (max (z - w) 0) * ρ w := by rfl

/-- Upper truncated linear integral $U_\rho(z) = \int_{[z, \infty)} (z - w)\,\rho(w)$. -/
def upperTruncLinearIntegral (ρ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ w in Ici z, (z - w) * ρ w

/-- Definitional formula for `MeasureTheory.upperTruncLinearIntegral`. -/
theorem upperTruncLinearIntegral_def (ρ : ℝ → ℝ) :
    upperTruncLinearIntegral ρ = fun z ↦ ∫ w in Ici z, (z - w) * ρ w := by rfl

/-- Pointwise evaluation of `MeasureTheory.upperTruncLinearIntegral`. -/
@[simp, grind =] theorem upperTruncLinearIntegral_apply (ρ : ℝ → ℝ) (z : ℝ) :
    upperTruncLinearIntegral ρ z = ∫ w in Ici z, (z - w) * ρ w := by rfl

/-- Lower truncated linear integral $L_\rho(z) = \int_{(-\infty, z]} (z - w)\,\rho(w)$. -/
def lowerTruncLinearIntegral (ρ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ w in Iic z, (z - w) * ρ w

/-- Definitional formula for `MeasureTheory.lowerTruncLinearIntegral`. -/
theorem lowerTruncLinearIntegral_def (ρ : ℝ → ℝ) :
    lowerTruncLinearIntegral ρ = fun z ↦ ∫ w in Iic z, (z - w) * ρ w := by rfl

/-- Pointwise evaluation of `MeasureTheory.lowerTruncLinearIntegral`. -/
@[simp, grind =] theorem lowerTruncLinearIntegral_apply (ρ : ℝ → ℝ) (z : ℝ) :
    lowerTruncLinearIntegral ρ z = ∫ w in Iic z, (z - w) * ρ w := by rfl

/-- Two-sided truncated linear combination $\mathcal{N}_{p, q, \rho} = -p U_\rho + q L_\rho$. -/
def twoSidedTruncLinear (p q : ℝ) (ρ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -p * upperTruncLinearIntegral ρ z + q * lowerTruncLinearIntegral ρ z

/-- Definitional formula for `MeasureTheory.twoSidedTruncLinear`. -/
theorem twoSidedTruncLinear_def (p q : ℝ) (ρ : ℝ → ℝ) :
    twoSidedTruncLinear p q ρ =
      fun z ↦ -p * upperTruncLinearIntegral ρ z + q * lowerTruncLinearIntegral ρ z := by rfl

/-- Pointwise evaluation of `MeasureTheory.twoSidedTruncLinear`. -/
@[simp, grind =] theorem twoSidedTruncLinear_apply (p q : ℝ) (ρ : ℝ → ℝ) (z : ℝ) :
    twoSidedTruncLinear p q ρ z =
      -p * upperTruncLinearIntegral ρ z + q * lowerTruncLinearIntegral ρ z := by rfl
end Definitions

/-! ### Section 2: Jump-Discontinuous Lipschitz Convolution and Piecewise-$C^1$ Smoothing -/
section HalfLineSmoothing
private lemma nonneg_of_halfLine_lip {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ u ≥ 0, ∀ v ≥ 0, |f u - f v| ≤ L * |u - v|) : 0 ≤ L := by
  have h01 := h 0 le_rfl 1 zero_le_one; norm_num at h01; linarith [abs_nonneg (f 0 - f 1)]

private lemma aestronglyMeasurable_of_halfLine_lip {f : ℝ → ℝ} {L : ℝ} (hf_neg : ∀ u < 0, f u = 0)
    (hf_lip : ∀ u ≥ 0, ∀ v ≥ 0, |f u - f v| ≤ L * |u - v|) : AEStronglyMeasurable f volume := by
  have hlip : LipschitzOnWith L.toNNReal f (Ici 0) := LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦
    by simpa [Real.dist_eq, Real.coe_toNNReal L (nonneg_of_halfLine_lip hf_lip)] using
      hf_lip u hu v hv
  have heq : f = (Ici (0 : ℝ)).indicator f := funext fun u ↦ by
    by_cases hu : 0 ≤ u; · simp [hu]
    · simp [hu, hf_neg u (not_le.mp hu)]
  rw [heq]; exact (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
    (hlip.continuousOn.aestronglyMeasurable measurableSet_Ici)

private lemma convolution_mul_eq_integral_sub (f g : ℝ → ℝ) (x : ℝ) :
    (f ⋆[mul ℝ ℝ, volume] g) x = ∫ z : ℝ, f (x - z) * g z := by
  rw [convolution_eq_swap]; rfl

/-- Half-line jump-discontinuous Lipschitz convolution estimate: if $f$ vanishes on $(-\infty, 0)$,
$|f| \le M$, $f$ is $L$-Lipschitz on $[0, \infty)$, and $g \in L^1(\mathbb{R})$ satisfies
$|g| \le P$, then $|(f * g)(x) - (f * g)(y)| \le (L \int |g| + M P)\,|x - y|$. -/
theorem abs_convolution_sub_le_of_halfLine_lipschitz {f g : ℝ → ℝ} {L M P : ℝ}
    (hg_int : Integrable g volume) (hf_neg : ∀ u < 0, f u = 0) (hf_bdd : ∀ u, |f u| ≤ M)
    (hf_lip : ∀ u ≥ 0, ∀ v ≥ 0, |f u - f v| ≤ L * |u - v|) (hg_bdd : ∀ z, |g z| ≤ P) (x y : ℝ) :
    |(f ⋆[mul ℝ ℝ, volume] g) x - (f ⋆[mul ℝ ℝ, volume] g) y| ≤
      (L * (∫ z, |g z|) + M * P) * |x - y| := by
  have hL := nonneg_of_halfLine_lip hf_lip; have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hint : ∀ w : ℝ, Integrable (fun z ↦ f (w - z) * g z) volume := fun w ↦ by
    simpa only [mul_apply', sub_sub_cancel] using
      (convolutionExists_of_ae_norm_le_of_integrable (M := M) (mul ℝ ℝ)
        (aestronglyMeasurable_of_halfLine_lip hf_neg hf_lip)
        (Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hf_bdd u)
        hg_int w).integrable.comp_sub_left w
  suffices h_ord : ∀ u v : ℝ, u ≤ v → |(f ⋆[mul ℝ ℝ, volume] g) u - (f ⋆[mul ℝ ℝ, volume] g) v| ≤
      (L * (∫ z, |g z|) + M * P) * (v - u) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact h_ord x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]; exact h_ord y x hyx
  intro u v huv; rcases huv.eq_or_lt with rfl | huv_lt; · simp
  let h : ℝ → ℝ := fun z ↦ (f (u - z) - f (v - z)) * g z
  have hh_int : Integrable h volume := by
    rw [show h = fun z ↦ f (u - z) * g z - f (v - z) * g z by ext z; ring]
    exact (hint u).sub (hint v)
  have hdiff : (f ⋆[mul ℝ ℝ, volume] g) u - (f ⋆[mul ℝ ℝ, volume] g) v = ∫ z, h z := by
    rw [convolution_mul_eq_integral_sub, convolution_mul_eq_integral_sub,
      ← integral_sub (hint u) (hint v)]; congr 1 with z; ring
  have hsupp : ∀ z ∉ Iic v, h z = 0 := fun z hz ↦ by
    simp [h, hf_neg (u - z) (by linarith [not_le.mp hz]),
      hf_neg (v - z) (by linarith [not_le.mp hz])]
  have hsplit : ∫ z, h z = (∫ z in Iic u, h z) + ∫ z in Ioc u v, h z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← Iic_union_Ioc_eq_Iic huv,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hh_int.integrableOn hh_int.integrableOn]
  have h1 : |∫ z in Iic u, h z| ≤ L * (∫ z, |g z|) * (v - u) := by
    have hle : ∀ z ∈ Iic u, ‖h z‖ ≤ L * (v - u) * |g z| := fun z hz ↦ by
      have hu0 : 0 ≤ u - z := sub_nonneg.mpr hz
      have hfl := hf_lip (u - z) hu0 (v - z) (by linarith [hu0])
      rw [show (u - z) - (v - z) = -(v - u) by ring, abs_neg,
        abs_of_pos (sub_pos.mpr huv_lt)] at hfl
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hfl (abs_nonneg (g z))
    have hstep : |∫ z in Iic u, h z| ≤ ∫ z in Iic u, L * (v - u) * |g z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
        (hg_int.abs.const_mul (L * (v - u))).integrableOn
        (ae_restrict_of_forall_mem measurableSet_Iic hle)
    rw [integral_const_mul] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hg_int.abs (Eventually.of_forall fun z ↦ abs_nonneg (g z)))
      (mul_nonneg hL (sub_nonneg.mpr huv))).trans_eq (by ring))
  have h2 : |∫ z in Ioc u v, h z| ≤ M * P * (v - u) := by
    have hle : ∀ z ∈ Ioc u v, ‖h z‖ ≤ M * P := fun z hz ↦ by
      rw [Real.norm_eq_abs]
      simp only [h, hf_neg (u - z) (sub_lt_zero.mpr hz.1), zero_sub, neg_mul, abs_neg, abs_mul]
      exact mul_le_mul (hf_bdd (v - z)) (hg_bdd z) (abs_nonneg (g z)) hM
    have hstep : |∫ z in Ioc u v, h z| ≤ ∫ _ in Ioc u v, M * P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
        (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc hle)
    exact hstep.trans_eq (by rw [setIntegral_const, Real.volume_real_Ioc_of_le huv]; ring)
  rw [hdiff, hsplit]; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- `LipschitzWith` formulation of `abs_convolution_sub_le_of_halfLine_lipschitz`. -/
theorem lipschitzWith_convolution_of_halfLine_lipschitz {f g : ℝ → ℝ} {L M P : ℝ}
    (hg_int : Integrable g volume) (hf_neg : ∀ u < 0, f u = 0) (hf_bdd : ∀ u, |f u| ≤ M)
    (hf_lip : ∀ u ≥ 0, ∀ v ≥ 0, |f u - f v| ≤ L * |u - v|) (hg_bdd : ∀ z, |g z| ≤ P) :
    LipschitzWith (L * (∫ z, |g z|) + M * P).toNNReal (f ⋆[mul ℝ ℝ, volume] g) := by
  have hK : 0 ≤ L * (∫ z, |g z|) + M * P := add_nonneg
    (mul_nonneg (nonneg_of_halfLine_lip hf_lip) (integral_nonneg fun z ↦ abs_nonneg (g z)))
    (mul_nonneg ((abs_nonneg (f 0)).trans (hf_bdd 0)) ((abs_nonneg (g 0)).trans (hg_bdd 0)))
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, Real.coe_toNNReal _ hK] using
      abs_convolution_sub_le_of_halfLine_lipschitz hg_int hf_neg hf_bdd hf_lip hg_bdd x y

private lemma integrable_and_integral_abs_le_of_supp_Icc {g : ℝ → ℝ} {a b M' : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_supp : ∀ z ∉ Icc a b, g z = 0)
    (hab : a ≤ b) (hg_bdd : ∀ z, |g z| ≤ M') :
    Integrable g volume ∧ (∫ z, |g z|) ≤ (b - a) * M' := by
  have hdom : Integrable ((Icc a b).indicator fun _ : ℝ ↦ M') volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hle : ∀ z, ‖g z‖ ≤ (Icc a b).indicator (fun _ : ℝ ↦ M') z := fun z ↦ by
    by_cases hz : z ∈ Icc a b <;> simp [hz, Real.norm_eq_abs, hg_bdd z, hg_supp z]
  have hg_int : Integrable g volume := hdom.mono' hg_meas (Eventually.of_forall hle)
  refine ⟨hg_int, (integral_mono hg_int.abs hdom fun z ↦ ?_).trans_eq ?_⟩
  · simpa only [Real.norm_eq_abs] using hle z
  · rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hab, smul_eq_mul]

/-- `[0, c]`-supported specialization of `abs_convolution_sub_le_of_halfLine_lipschitz`. -/
theorem abs_convolution_sub_le_of_halfLine_lipschitz_Icc {f g : ℝ → ℝ} {L M c M' : ℝ}
    (hf_neg : ∀ u < 0, f u = 0) (hf_bdd : ∀ u, |f u| ≤ M)
    (hf_lip : ∀ u ≥ 0, ∀ v ≥ 0, |f u - f v| ≤ L * |u - v|)
    (hg_meas : AEStronglyMeasurable g volume) (hg_supp : ∀ z ∉ Icc 0 c, g z = 0)
    (hc : 0 ≤ c) (hg_bdd : ∀ z, |g z| ≤ M') (x y : ℝ) :
    |(f ⋆[mul ℝ ℝ, volume] g) x - (f ⋆[mul ℝ ℝ, volume] g) y| ≤ (L * c + M) * M' * |x - y| := by
  obtain ⟨hg_int, hg_l1⟩ := integrable_and_integral_abs_le_of_supp_Icc hg_meas hg_supp hc hg_bdd
  rw [sub_zero] at hg_l1
  exact (abs_convolution_sub_le_of_halfLine_lipschitz hg_int hf_neg hf_bdd hf_lip hg_bdd x y).trans
    ((mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left hg_l1 (nonneg_of_halfLine_lip hf_lip)) (M * M'))
      (abs_nonneg _)).trans_eq (by ring))

/-- `LipschitzWith` formulation of `abs_convolution_sub_le_of_halfLine_lipschitz_Icc`. -/
theorem lipschitzWith_convolution_of_halfLine_lipschitz_Icc {f g : ℝ → ℝ} {L M c M' : ℝ}
    (hf_neg : ∀ u < 0, f u = 0) (hf_bdd : ∀ u, |f u| ≤ M)
    (hf_lip : ∀ u ≥ 0, ∀ v ≥ 0, |f u - f v| ≤ L * |u - v|)
    (hg_meas : AEStronglyMeasurable g volume) (hg_supp : ∀ z ∉ Icc 0 c, g z = 0)
    (hc : 0 ≤ c) (hg_bdd : ∀ z, |g z| ≤ M') :
    LipschitzWith ((L * c + M) * M').toNNReal (f ⋆[mul ℝ ℝ, volume] g) := by
  have hK := mul_nonneg (add_nonneg (mul_nonneg (nonneg_of_halfLine_lip hf_lip) hc)
    ((abs_nonneg (f 0)).trans (hf_bdd 0))) ((abs_nonneg (g 0)).trans (hg_bdd 0))
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, Real.coe_toNNReal _ hK] using
      abs_convolution_sub_le_of_halfLine_lipschitz_Icc
        hf_neg hf_bdd hf_lip hg_meas hg_supp hc hg_bdd x y

private lemma lipschitzOnWith_Icc_trans {u v w : ℝ} {K : ℝ≥0} {F : ℝ → ℝ} (huv : u ≤ v)
    (hvw : v ≤ w) (h1 : LipschitzOnWith K F (Icc u v)) (h2 : LipschitzOnWith K F (Icc v w)) :
    LipschitzOnWith K F (Icc u w) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  suffices hord : ∀ p ∈ Icc u w, ∀ q ∈ Icc u w, p ≤ q → dist (F p) (F q) ≤ K * dist p q by
    rcases le_total x y with hxy | hyx
    · exact hord x hx y hy hxy
    · rw [dist_comm (F x) (F y), dist_comm x y]; exact hord y hy x hx hyx
  intro p hp q hq hpq
  by_cases hqv : q ≤ v; · exact h1.dist_le_mul p ⟨hp.1, hpq.trans hqv⟩ q ⟨hq.1, hqv⟩
  by_cases hvp : v ≤ p; · exact h2.dist_le_mul p ⟨hvp, hp.2⟩ q ⟨hvp.trans hpq, hq.2⟩
  push Not at hqv hvp
  refine (dist_triangle _ (F v) _).trans ((add_le_add (h1.dist_le_mul p ⟨hp.1, hvp.le⟩ v
    ⟨huv, le_rfl⟩) (h2.dist_le_mul v ⟨le_rfl, hvw⟩ q ⟨hqv.le, hq.2⟩)).trans_eq ?_)
  rw [Real.dist_eq p v, Real.dist_eq v q, Real.dist_eq p q, abs_of_nonpos (sub_nonpos.mpr hvp.le),
    abs_of_nonpos (sub_nonpos.mpr hqv.le), abs_of_nonpos (sub_nonpos.mpr hpq)]; ring

private lemma lipschitzOnWith_Icc_chain {K : ℝ≥0} {F : ℝ → ℝ} {t : ℕ → ℝ} :
    ∀ {n : ℕ}, (∀ k < n, t k ≤ t (k + 1)) →
      (∀ k < n, LipschitzOnWith K F (Icc (t k) (t (k + 1)))) →
      t 0 ≤ t n ∧ LipschitzOnWith K F (Icc (t 0) (t n))
  | 0, _, _ => ⟨le_rfl, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Icc_self, mem_singleton_iff] at hx hy; subst hx; subst hy; simp⟩
  | n + 1, hle, hlip => by
      obtain ⟨h0n, hln⟩ := lipschitzOnWith_Icc_chain
        (fun k hk ↦ hle k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hlip k (Nat.lt_succ_of_lt hk))
      have hnn1 := hle n (Nat.lt_succ_self n)
      exact ⟨h0n.trans hnn1, lipschitzOnWith_Icc_trans h0n hnn1 hln (hlip n (Nat.lt_succ_self n))⟩

private lemma exists_mem_Ioo_of_notMem_range :
    ∀ {m : ℕ} (z : Fin (m + 1) → ℝ), StrictMono z → ∀ {u : ℝ},
      z 0 < u → u < z (Fin.last m) → u ∉ Set.range z →
      ∃ i : Fin m, u ∈ Ioo (z i.castSucc) (z i.succ)
  | 0, z, _, _, h0, hm, _ => absurd (h0.trans hm) (lt_irrefl (z 0))
  | m + 1, z, hz, u, h0, hm, hnot => by
      rcases lt_or_gt_of_ne (fun heq : u = z (Fin.last m).castSucc ↦
          hnot ⟨(Fin.last m).castSucc, heq.symm⟩) with hlt | hgt
      · obtain ⟨i, hi⟩ := exists_mem_Ioo_of_notMem_range (fun j ↦ z j.castSucc)
          (fun _ _ hj ↦ hz (Fin.castSucc_lt_castSucc_iff.mpr hj)) h0 hlt
          (fun ⟨j, hj⟩ ↦ hnot ⟨j.castSucc, hj⟩)
        exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last m, hgt, hm⟩

private lemma piecewiseClampDeriv_of_le {m : ℕ} {z : Fin (m + 1) → ℝ} {Fp' : Fin m → ℝ → ℝ}
    (hz : StrictMono z) {u : ℝ} (hu : u ≤ z 0) : piecewiseClampDeriv m z Fp' u = 0 := by
  rw [piecewiseClampDeriv_apply]; refine Finset.sum_eq_zero fun _ _ ↦ indicator_of_notMem ?_ _
  exact fun hm ↦ absurd (hu.trans_lt ((hz.monotone (Fin.zero_le _)).trans_lt hm.1)) (lt_irrefl u)

private lemma piecewiseClampDeriv_of_gt {m : ℕ} {z : Fin (m + 1) → ℝ} {Fp' : Fin m → ℝ → ℝ}
    (hz : StrictMono z) {u : ℝ} (hu : z (Fin.last m) < u) : piecewiseClampDeriv m z Fp' u = 0 := by
  rw [piecewiseClampDeriv_apply]; refine Finset.sum_eq_zero fun _ _ ↦ indicator_of_notMem ?_ _
  exact fun hm ↦ absurd ((hm.2.trans (hz.monotone (Fin.le_last _))).trans_lt hu) (lt_irrefl u)

private lemma piecewiseClampDeriv_of_mem_Ioc {m : ℕ} {z : Fin (m + 1) → ℝ} {Fp' : Fin m → ℝ → ℝ}
    (hz : StrictMono z) {i : Fin m} {u : ℝ} (hu : u ∈ Ioc (z i.castSucc) (z i.succ)) :
    piecewiseClampDeriv m z Fp' u = Fp' i u := by
  rw [piecewiseClampDeriv_apply, Finset.sum_eq_single i]
  · exact indicator_of_mem hu _
  · intro j _ hji; refine indicator_of_notMem (fun hm ↦ ?_) _
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact absurd (hm.2.trans_lt
        ((hz.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans_lt hu.1)) (lt_irrefl u)
    · exact absurd ((hu.2.trans (hz.monotone (Fin.succ_le_castSucc_iff.mpr hgt))).trans_lt
        hm.1) (lt_irrefl u)
  · intro hi; exact absurd (Finset.mem_univ i) hi

namespace IsPiecewiseLipDerivDecomp
variable {m : ℕ} {a b M : ℝ} {z : Fin (m + 1) → ℝ} {Fp Fp' : Fin m → ℝ → ℝ} {F : ℝ → ℝ}
private lemma lipschitzOnWith_Icc (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) :
    LipschitzOnWith M.toNNReal F (Icc a b) := by
  have hpiece : ∀ i : Fin m, LipschitzOnWith M.toNNReal F (Icc (z i.castSucc) (z i.succ)) := by
    intro i; obtain ⟨heq, hd, hbdd, _⟩ := h.2.2.2.2 i
    have hFp : LipschitzOnWith M.toNNReal (Fp i) (Icc (z i.castSucc) (z i.succ)) :=
      (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd fun x hx ↦ by
        simpa [← NNReal.coe_le_coe, Real.coe_toNNReal M h.nonneg, Real.norm_eq_abs] using hbdd x hx
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [heq hx, heq hy]; exact hFp.dist_le_mul x hx y hy
  have hchain := (lipschitzOnWith_Icc_chain (t := knotSeq z b) (n := m)
    (fun k hk ↦ by
      rw [knotSeq_castSucc z b hk, knotSeq_succ z b hk]; exact (h.2.2.1 Fin.castSucc_lt_succ).le)
    (fun k hk ↦ by rw [knotSeq_castSucc z b hk, knotSeq_succ z b hk]; exact hpiece ⟨k, hk⟩)).2
  rwa [knotSeq_zero h.1, knotSeq_last h.2.1] at hchain

/-- Clamped extension `intervalClamp a b F` is globally $M$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_intervalClamp (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) :
    LipschitzWith M.toNNReal (intervalClamp a b F) := h.lipschitzOnWith_Icc.intervalClamp h.le

/-- Pointwise global Lipschitz bound $|F_{[a, b]}(x) - F_{[a, b]}(y)| \le M\,|x - y|$. -/
theorem abs_intervalClamp_sub_le (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) (x y : ℝ) :
    |intervalClamp a b F x - intervalClamp a b F y| ≤ M * |x - y| := by
  simpa [Real.dist_eq, Real.coe_toNNReal M h.nonneg] using
    h.lipschitzWith_intervalClamp.dist_le_mul x y

/-- Off `Set.range z`, `intervalClamp a b F` has derivative `piecewiseClampDeriv m z Fp' u`. -/
theorem hasDerivAt_intervalClamp (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) {u : ℝ}
    (hu : u ∉ Set.range z) :
    HasDerivAt (intervalClamp a b F) (piecewiseClampDeriv m z Fp' u) u := by
  have hub : u ≠ b := fun heq ↦ hu ⟨Fin.last m, h.2.1.trans heq.symm⟩
  rcases lt_or_gt_of_ne (fun heq : u = a ↦ hu ⟨0, h.1.trans heq.symm⟩) with hlt_a | hgt_a
  · rw [piecewiseClampDeriv_of_le h.2.2.1 (h.1 ▸ hlt_a.le)]
    refine (hasDerivAt_const u (F a)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt_a] with x hx using intervalClamp_of_le F h.le hx.le
  · rcases gt_or_lt_of_ne hub with hgt_b | hlt_b
    · rw [piecewiseClampDeriv_of_gt h.2.2.1 (h.2.1 ▸ hgt_b)]
      refine (hasDerivAt_const u (F b)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt_b] with x hx using intervalClamp_of_ge F hx.le
    · obtain ⟨i, hi⟩ := exists_mem_Ioo_of_notMem_range z h.2.2.1 (h.1 ▸ hgt_a) (h.2.1 ▸ hlt_b) hu
      obtain ⟨heq, hd, _, _⟩ := h.2.2.2.2 i
      rw [piecewiseClampDeriv_of_mem_Ioc h.2.2.1 (Ioo_subset_Ioc_self hi)]
      refine ((hd u (Ioo_subset_Icc_self hi)).hasDerivAt
        (Icc_mem_nhds hi.1 hi.2)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hi.1 hi.2] with x hx
      have hx_p : x ∈ Icc (z i.castSucc) (z i.succ) := Ioo_subset_Icc_self hx
      rw [intervalClamp_of_mem_Icc F ⟨(h.knot_mem_Icc i.castSucc).1.trans hx_p.1,
        hx_p.2.trans (h.knot_mem_Icc i.succ).2⟩, heq hx_p]

/-- Off `Set.range z`, `deriv (intervalClamp a b F) u = piecewiseClampDeriv m z Fp' u`. -/
theorem deriv_intervalClamp_eq (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) {u : ℝ}
    (hu : u ∉ Set.range z) : deriv (intervalClamp a b F) u = piecewiseClampDeriv m z Fp' u :=
  (h.hasDerivAt_intervalClamp hu).deriv

/-- `deriv (intervalClamp a b F)` agrees almost everywhere with `piecewiseClampDeriv m z Fp'`. -/
theorem deriv_intervalClamp_ae_eq (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) :
    deriv (intervalClamp a b F) =ᵐ[volume] piecewiseClampDeriv m z Fp' := by
  have hnull : (Set.range z)ᶜ ∈ ae volume :=
    mem_ae_iff.mpr (by simpa using (Set.finite_range z).measure_zero volume)
  filter_upwards [hnull] with u hu using h.deriv_intervalClamp_eq hu

private lemma deriv_intervalClamp_eq_zero_of_notMem_Icc
    (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) {u : ℝ} (hu : u ∉ Icc a b) :
    deriv (intervalClamp a b F) u = 0 := by
  rw [h.deriv_intervalClamp_eq (fun ⟨j, hj⟩ ↦ hu (hj ▸ h.knot_mem_Icc j))]
  rcases not_and_or.mp hu with ha | hb
  · exact piecewiseClampDeriv_of_le h.2.2.1 (h.1 ▸ (not_le.mp ha).le)
  · exact piecewiseClampDeriv_of_gt h.2.2.1 (h.2.1 ▸ not_le.mp hb)

private lemma abs_deriv_intervalClamp_le (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F)
    (u : ℝ) : |deriv (intervalClamp a b F) u| ≤ M := by
  simpa [Real.norm_eq_abs, Real.coe_toNNReal M h.nonneg] using
    norm_deriv_le_of_lipschitz (x₀ := u) h.lipschitzWith_intervalClamp

/-- `deriv (intervalClamp a b F)` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_deriv_intervalClamp (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) :
    Integrable (deriv (intervalClamp a b F)) volume := by
  have hmeas_p : AEStronglyMeasurable (piecewiseClampDeriv m z Fp') volume := by
    rw [piecewiseClampDeriv_def]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    obtain ⟨_, _, _, K, hK⟩ := h.2.2.2.2 i
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      ((hK.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  exact (integrable_and_integral_abs_le_of_supp_Icc
    (hmeas_p.congr h.deriv_intervalClamp_ae_eq.symm)
    (fun _ hu ↦ h.deriv_intervalClamp_eq_zero_of_notMem_Icc hu)
    h.le h.abs_deriv_intervalClamp_le).1

/-- `piecewiseClampDeriv m z Fp'` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_piecewiseClampDeriv (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F) :
    Integrable (piecewiseClampDeriv m z Fp') volume :=
  h.integrable_deriv_intervalClamp.congr h.deriv_intervalClamp_ae_eq

private lemma convolutionExists_intervalClamp (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ volume) :
    ConvolutionExists (intervalClamp a b F) ρ (mul ℝ ℝ) volume := by
  refine convolutionExists_of_ae_norm_le_of_integrable (M := |F a| + M * (b - a)) (mul ℝ ℝ)
    h.lipschitzWith_intervalClamp.continuous.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_) hρ
  have hmem : min (max u a) b ∈ Icc a b := ⟨le_min (le_max_right u a) h.le, min_le_right _ b⟩
  have hlip := h.abs_intervalClamp_sub_le (min (max u a) b) a
  rw [intervalClamp_of_mem_Icc F hmem, intervalClamp_of_mem_Icc F ⟨le_rfl, h.le⟩,
    abs_of_nonneg (sub_nonneg.mpr hmem.1)] at hlip
  rw [Real.norm_eq_abs, intervalClamp_apply]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hmem.2 a) h.nonneg,
    abs_sub_abs_le_abs_sub (F (min (max u a) b)) (F a)]

/-- Dominated Leibniz differentiation of `intervalClamp a b F ⋆[mul ℝ ℝ, volume] ρ`. -/
theorem hasDerivAt_convolution_intervalClamp (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ volume) (x : ℝ) :
    HasDerivAt (intervalClamp a b F ⋆[mul ℝ ℝ, volume] ρ)
      ((deriv (intervalClamp a b F) ⋆[mul ℝ ℝ, volume] ρ) x) x := by
  let G := intervalClamp a b F
  have hG_cont : Continuous G := h.lipschitzWith_intervalClamp.continuous
  have hsub_mp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hF_int : Integrable (fun w ↦ G (x - w) * ρ w) volume := by
    simpa only [mul_apply', sub_sub_cancel] using
      (h.convolutionExists_intervalClamp hρ x).integrable.comp_sub_left x
  have h_lip : ∀ᵐ w ∂volume,
      LipschitzOnWith (Real.nnabs (M * |ρ w|)) (fun y ↦ G (y - w) * ρ w) univ := by
    refine Eventually.of_forall fun w ↦ LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg h.nonneg (abs_nonneg (ρ w))), ← sub_mul, abs_mul]
    have hGl := h.abs_intervalClamp_sub_le (y₁ - w) (y₂ - w)
    rw [show (y₁ - w) - (y₂ - w) = y₁ - y₂ by ring] at hGl
    exact (mul_le_mul_of_nonneg_right hGl (abs_nonneg (ρ w))).trans_eq (by ring)
  have h_diff : ∀ᵐ w ∂volume, HasDerivAt (fun y ↦ G (y - w) * ρ w) (deriv G (x - w) * ρ w) x := by
    let S : Set ℝ := (fun t ↦ x - t) '' Set.range z
    have hS_null : Sᶜ ∈ ae volume :=
      mem_ae_iff.mpr (by simpa [S] using ((Set.finite_range z).image _).measure_zero volume)
    filter_upwards [hS_null] with w hw
    have hnot : x - w ∉ Set.range z := fun hmem ↦ hw ⟨x - w, hmem, sub_sub_cancel x w⟩
    have hdG : HasDerivAt G (deriv G (x - w)) (x - w) := by
      rw [h.deriv_intervalClamp_eq hnot]; exact h.hasDerivAt_intervalClamp hnot
    have hcomp := HasDerivAt.comp (h₂ := G) (h := fun y : ℝ ↦ y - w) x hdG
      ((hasDerivAt_id' x).sub_const w)
    rw [mul_one] at hcomp; exact hcomp.mul_const (ρ w)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun y w ↦ G (y - w) * ρ w) (F' := fun w ↦ deriv G (x - w) * ρ w)
    (bound := fun w ↦ M * |ρ w|) (s := univ) univ_mem
    (Eventually.of_forall fun y ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hρ.aestronglyMeasurable) hF_int
    ((h.integrable_deriv_intervalClamp.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsub_mp).mul hρ.aestronglyMeasurable) h_lip (hρ.abs.const_mul M) h_diff).2
  simpa only [G, funext (convolution_mul_eq_integral_sub G ρ),
    convolution_mul_eq_integral_sub (deriv G) ρ] using hparam

/-- Convolving `deriv (intervalClamp a b F)` with $\rho$ agrees with convolving
`piecewiseClampDeriv m z Fp'` with $\rho$. -/
theorem convolution_deriv_intervalClamp_eq (h : IsPiecewiseLipDerivDecomp m a b M z Fp Fp' F)
    (ρ : ℝ → ℝ) (x : ℝ) : (deriv (intervalClamp a b F) ⋆[mul ℝ ℝ, volume] ρ) x =
      (piecewiseClampDeriv m z Fp' ⋆[mul ℝ ℝ, volume] ρ) x := by
  rw [convolution_mul_eq_integral_sub, convolution_mul_eq_integral_sub]
  have hsub := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  exact integral_congr_ae (by
    filter_upwards [hsub.ae h.deriv_intervalClamp_ae_eq] with w hw using congrArg (· * ρ w) hw)
end IsPiecewiseLipDerivDecomp

/-- For $\rho$ vanishing on $(-\infty, 0)$ and $0 \le c$,
`posPartExpectation F ρ z = (intervalClamp 0 c F ⋆ ρ) z` whenever $z \le c$. -/
theorem posPartExpectation_eq_convolution_intervalClamp {c z : ℝ} (F : ℝ → ℝ) {ρ : ℝ → ℝ}
    (hc : 0 ≤ c) (hρ_neg : ∀ w < 0, ρ w = 0) (hz : z ≤ c) :
    posPartExpectation F ρ z = (intervalClamp 0 c F ⋆[mul ℝ ℝ, volume] ρ) z := by
  rw [posPartExpectation_apply, convolution_mul_eq_integral_sub]; congr 1 with w
  by_cases hw : w < 0; · simp [hρ_neg w hw]
  · push Not at hw; rw [intervalClamp_apply, min_eq_left (max_le (by linarith) hc)]

namespace IsPiecewiseLipDerivDecomp
variable {m : ℕ} {c M : ℝ} {z : Fin (m + 1) → ℝ} {Fp Fp' : Fin m → ℝ → ℝ} {F ρ : ℝ → ℝ}
/-- Within-interval derivative of `posPartExpectation F ρ` on $[0, c]$ for causal $\rho \in L^1$. -/
theorem hasDerivWithinAt_posPartExpectation_Icc (h : IsPiecewiseLipDerivDecomp m 0 c M z Fp Fp' F)
    (hρ : Integrable ρ volume) (hρ_neg : ∀ w < 0, ρ w = 0) {x : ℝ} (hx : x ∈ Icc 0 c) :
    HasDerivWithinAt (posPartExpectation F ρ)
      ((deriv (intervalClamp 0 c F) ⋆[mul ℝ ℝ, volume] ρ) x) (Icc 0 c) x :=
  ((h.hasDerivAt_convolution_intervalClamp hρ x).hasDerivWithinAt (s := Icc 0 c)).congr
    (fun _ hy ↦ posPartExpectation_eq_convolution_intervalClamp F h.le hρ_neg hy.2)
    (posPartExpectation_eq_convolution_intervalClamp F h.le hρ_neg hx.2)

/-- For causal $\rho$, `(deriv (intervalClamp 0 c F) ⋆ ρ) x` is a set integral over $[0, x]$. -/
theorem convolution_deriv_intervalClamp_eq_setIntegral_Icc
    (h : IsPiecewiseLipDerivDecomp m 0 c M z Fp Fp' F) (hρ_neg : ∀ w < 0, ρ w = 0) (x : ℝ) :
    (deriv (intervalClamp 0 c F) ⋆[mul ℝ ℝ, volume] ρ) x =
      ∫ w in Icc 0 x, deriv (intervalClamp 0 c F) (x - w) * ρ w := by
  rw [convolution_mul_eq_integral_sub]; symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
  rcases not_and_or.mp hw with hw0 | hwx; · simp [hρ_neg w (not_le.mp hw0)]
  · have hxw : x - w < 0 := sub_lt_zero.mpr (not_le.mp hwx)
    simp [h.deriv_intervalClamp_eq_zero_of_notMem_Icc
      (fun hm ↦ absurd (hxw.trans_le hm.1) (lt_irrefl _))]

/-- Jump-discontinuous Lipschitz smoothing of `(deriv (intervalClamp 0 c F)) ⋆ ρ`. -/
theorem abs_convolution_deriv_intervalClamp_sub_le
    (h : IsPiecewiseLipDerivDecomp m 0 c M z Fp Fp' F) {L P : ℝ} (hρ_neg : ∀ w < 0, ρ w = 0)
    (hρ_bdd : ∀ w, |ρ w| ≤ P) (hρ_lip : ∀ u ≥ 0, ∀ v ≥ 0, |ρ u - ρ v| ≤ L * |u - v|) (x y : ℝ) :
    |(deriv (intervalClamp 0 c F) ⋆[mul ℝ ℝ, volume] ρ) x -
        (deriv (intervalClamp 0 c F) ⋆[mul ℝ ℝ, volume] ρ) y| ≤ (L * c + P) * M * |x - y| := by
  rw [convolution_symm (mul ℝ ℝ) flip_mul]
  exact abs_convolution_sub_le_of_halfLine_lipschitz_Icc hρ_neg hρ_bdd hρ_lip
    h.integrable_deriv_intervalClamp.aestronglyMeasurable
    (fun _ hu ↦ h.deriv_intervalClamp_eq_zero_of_notMem_Icc hu)
    h.le h.abs_deriv_intervalClamp_le x y

/-- `LipschitzWith` formulation of `abs_convolution_deriv_intervalClamp_sub_le`. -/
theorem lipschitzWith_convolution_deriv_intervalClamp
    (h : IsPiecewiseLipDerivDecomp m 0 c M z Fp Fp' F) {L P : ℝ} (hρ_neg : ∀ w < 0, ρ w = 0)
    (hρ_bdd : ∀ w, |ρ w| ≤ P) (hρ_lip : ∀ u ≥ 0, ∀ v ≥ 0, |ρ u - ρ v| ≤ L * |u - v|) :
    LipschitzWith ((L * c + P) * M).toNNReal
      (deriv (intervalClamp 0 c F) ⋆[mul ℝ ℝ, volume] ρ) := by
  rw [convolution_symm (mul ℝ ℝ) flip_mul]
  exact lipschitzWith_convolution_of_halfLine_lipschitz_Icc hρ_neg hρ_bdd hρ_lip
    h.integrable_deriv_intervalClamp.aestronglyMeasurable
    (fun _ hu ↦ h.deriv_intervalClamp_eq_zero_of_notMem_Icc hu) h.le h.abs_deriv_intervalClamp_le
end IsPiecewiseLipDerivDecomp

namespace HasPiecewiseLipDerivOn
/-- Global $((L c + P) M)$-Lipschitz bound for `(deriv (intervalClamp 0 c F)) ⋆ ρ`. -/
theorem lipschitzWith_convolution_deriv_intervalClamp {c M L P : ℝ} {F ρ : ℝ → ℝ}
    (h : HasPiecewiseLipDerivOn 0 c M F) (hρ_neg : ∀ w < 0, ρ w = 0) (hρ_bdd : ∀ w, |ρ w| ≤ P)
    (hρ_lip : ∀ u ≥ 0, ∀ v ≥ 0, |ρ u - ρ v| ≤ L * |u - v|) :
    LipschitzWith ((L * c + P) * M).toNNReal (deriv (intervalClamp 0 c F) ⋆[mul ℝ ℝ, volume] ρ) :=
  let ⟨_, _, _, _, hd⟩ := h; hd.lipschitzWith_convolution_deriv_intervalClamp hρ_neg hρ_bdd hρ_lip
end HasPiecewiseLipDerivOn
end HalfLineSmoothing

/-! ### Section 3: Truncated Linear Leibniz Rules and Perturbed Strong Convexity -/
section PerturbedStrongConvexity
private lemma integrable_sub_mul_of_moment {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    (hwρ : Integrable (fun w ↦ w * ρ w) volume) (z : ℝ) :
    Integrable (fun w ↦ (z - w) * ρ w) volume := by
  rw [show (fun w ↦ (z - w) * ρ w) = fun w ↦ z * ρ w - w * ρ w by ext w; ring]
  exact (hρ.const_mul z).sub hwρ

private lemma lowerTruncLinearIntegral_eq_integral_max (ρ : ℝ → ℝ) (z : ℝ) :
    lowerTruncLinearIntegral ρ z = ∫ w : ℝ, max (z - w) 0 * ρ w := by
  rw [lowerTruncLinearIntegral_apply, ← integral_indicator measurableSet_Iic]; congr 1 with w
  by_cases hw : w ∈ Iic z
  · rw [indicator_of_mem hw, max_eq_left (sub_nonneg.mpr hw)]
  · rw [indicator_of_notMem hw, max_eq_right (sub_nonpos.mpr (not_le.mp hw).le), zero_mul]

private lemma upperTruncLinearIntegral_add_lowerTruncLinearIntegral {ρ : ℝ → ℝ}
    (hρ : Integrable ρ volume) (hwρ : Integrable (fun w ↦ w * ρ w) volume) (z : ℝ) :
    upperTruncLinearIntegral ρ z + lowerTruncLinearIntegral ρ z =
      z * (∫ w, ρ w) - ∫ w, w * ρ w := by
  have hint := integrable_sub_mul_of_moment hρ hwρ z
  rw [upperTruncLinearIntegral_apply, integral_Ici_eq_integral_Ioi, lowerTruncLinearIntegral_apply,
    add_comm, intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    show (fun w ↦ (z - w) * ρ w) = fun w ↦ z * ρ w - w * ρ w by ext w; ring,
    integral_sub (hρ.const_mul z) hwρ, integral_const_mul]

/-- Leibniz rule for `lowerTruncLinearIntegral`: if $\rho, w\rho \in L^1(\mathbb{R})$, then
$L'_\rho(z_0) = \int_{(-\infty, z_0]} \rho(w)\,\mathrm{d}w$. -/
theorem hasDerivAt_lowerTruncLinearIntegral {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    (hwρ : Integrable (fun w ↦ w * ρ w) volume) (z₀ : ℝ) :
    HasDerivAt (lowerTruncLinearIntegral ρ) (∫ w in Iic z₀, ρ w) z₀ := by
  have hF_int : Integrable (fun w ↦ max (z₀ - w) 0 * ρ w) volume := by
    rw [show (fun w ↦ max (z₀ - w) 0 * ρ w) = (Iic z₀).indicator (fun w ↦ (z₀ - w) * ρ w) by
      ext w; by_cases hw : w ∈ Iic z₀
      · rw [indicator_of_mem hw, max_eq_left (sub_nonneg.mpr hw)]
      · rw [indicator_of_notMem hw, max_eq_right (sub_nonpos.mpr (not_le.mp hw).le), zero_mul]]
    exact (integrable_sub_mul_of_moment hρ hwρ z₀).integrableOn.integrable_indicator
      measurableSet_Iic
  have h_lip : ∀ᵐ w ∂volume,
      LipschitzOnWith (Real.nnabs |ρ w|) (fun z ↦ max (z - w) 0 * ρ w) univ := by
    refine Eventually.of_forall fun w ↦ LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_abs, ← sub_mul, abs_mul, mul_comm |ρ w|]
    have hm := abs_max_sub_max_le_abs (z₁ - w) (z₂ - w) 0
    rw [show (z₁ - w) - (z₂ - w) = z₁ - z₂ by ring] at hm
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg (ρ w))
  have h_diff : ∀ᵐ w ∂volume,
      HasDerivAt (fun z ↦ max (z - w) 0 * ρ w) ((Iic z₀).indicator ρ w) z₀ := by
    filter_upwards [mem_ae_iff.mpr (by simp : volume ({z₀}ᶜ)ᶜ = 0)] with w hw
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hw) with hlt | hgt
    · rw [indicator_of_mem hlt.le]
      have hd := ((hasDerivAt_id' z₀).sub_const w).mul_const (ρ w)
      rw [one_mul] at hd; refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hlt] with z hz using by rw [max_eq_left (sub_nonneg.mpr hz.le)]
    · rw [indicator_of_notMem (not_le.mpr hgt)]
      refine (hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hgt] with z hz
      rw [max_eq_right (sub_nonpos.mpr hz.le), zero_mul]
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun z w ↦ max (z - w) 0 * ρ w) (F' := (Iic z₀).indicator ρ)
    (bound := fun w ↦ |ρ w|) (s := univ) univ_mem
    (Eventually.of_forall fun z ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hρ.aestronglyMeasurable) hF_int
    (hρ.aestronglyMeasurable.indicator measurableSet_Iic) h_lip hρ.abs h_diff).2
  rw [integral_indicator measurableSet_Iic] at hparam
  simpa only [funext (lowerTruncLinearIntegral_eq_integral_max ρ)] using hparam

/-- Leibniz rule for `upperTruncLinearIntegral`: if $\rho, w\rho \in L^1(\mathbb{R})$, then
$U'_\rho(z_0) = \int_{[z_0, \infty)} \rho(w)\,\mathrm{d}w$. -/
theorem hasDerivAt_upperTruncLinearIntegral {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    (hwρ : Integrable (fun w ↦ w * ρ w) volume) (z₀ : ℝ) :
    HasDerivAt (upperTruncLinearIntegral ρ) (∫ w in Ici z₀, ρ w) z₀ := by
  have hlin : HasDerivAt (fun z ↦ z * (∫ w, ρ w) - ∫ w, w * ρ w) (∫ w, ρ w) z₀ := by
    simpa only [one_mul, sub_zero] using
      ((hasDerivAt_id' z₀).mul_const (∫ w, ρ w)).sub_const (∫ w, w * ρ w)
  have hsub := hlin.fun_sub (hasDerivAt_lowerTruncLinearIntegral hρ hwρ z₀)
  rw [show (∫ w, ρ w) - ∫ w in Iic z₀, ρ w = ∫ w in Ici z₀, ρ w by
    rw [integral_Ici_eq_integral_Ioi,
      ← intervalIntegral.integral_Iic_add_Ioi hρ.integrableOn hρ.integrableOn, add_sub_cancel_left]]
    at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only; linarith [upperTruncLinearIntegral_add_lowerTruncLinearIntegral hρ hwρ z])

/-- First derivative of `twoSidedTruncLinear p q ρ`. -/
theorem hasDerivAt_twoSidedTruncLinear (p q : ℝ) {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    (hwρ : Integrable (fun w ↦ w * ρ w) volume) (z₀ : ℝ) :
    HasDerivAt (twoSidedTruncLinear p q ρ)
      (-p * (∫ w in Ici z₀, ρ w) + q * (∫ w in Iic z₀, ρ w)) z₀ := by
  rw [twoSidedTruncLinear_def]
  exact ((hasDerivAt_upperTruncLinearIntegral hρ hwρ z₀).const_mul (-p)).fun_add
    ((hasDerivAt_lowerTruncLinearIntegral hρ hwρ z₀).const_mul q)

private lemma hasDerivAt_setIntegral_Iic_of_continuousAt {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    {z₀ : ℝ} (hcont : ContinuousAt ρ z₀) : HasDerivAt (fun z ↦ ∫ w in Iic z, ρ w) (ρ z₀) z₀ := by
  have hftc : HasDerivAt (fun z ↦ (∫ w in Iic z₀, ρ w) + ∫ w in z₀..z, ρ w) (ρ z₀) z₀ := by
    simpa only [zero_add] using (hasDerivAt_const z₀ (∫ w in Iic z₀, ρ w)).fun_add
      (intervalIntegral.integral_hasDerivAt_right hρ.intervalIntegrable
        hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hcont)
  exact hftc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only; linarith [intervalIntegral.integral_Iic_sub_Iic (f := ρ) (μ := volume)
      (a := z₀) (b := z) hρ.integrableOn hρ.integrableOn])

private lemma hasDerivAt_setIntegral_Ici_of_continuousAt {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    {z₀ : ℝ} (hcont : ContinuousAt ρ z₀) : HasDerivAt (fun z ↦ ∫ w in Ici z, ρ w) (-ρ z₀) z₀ := by
  have hftc : HasDerivAt (fun z ↦ (∫ w in Ici z₀, ρ w) - ∫ w in z₀..z, ρ w) (-ρ z₀) z₀ := by
    simpa only [zero_sub] using (hasDerivAt_const z₀ (∫ w in Ici z₀, ρ w)).fun_sub
      (intervalIntegral.integral_hasDerivAt_right hρ.intervalIntegrable
        hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hcont)
  exact hftc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only; linarith [intervalIntegral.integral_Ici_sub_Ici' (f := ρ) (μ := volume)
      (a := z₀) (b := z) hρ.integrableOn hρ.integrableOn])

/-- At a continuity point $z_0$ of $\rho \in L^1(\mathbb{R})$,
$z \mapsto -p \int_{[z, \infty)} \rho + q \int_{(-\infty, z]} \rho$ has derivative
$(p + q)\,\rho(z_0)$. -/
theorem hasDerivAt_twoSidedTruncLinear_deriv_expr (p q : ℝ) {ρ : ℝ → ℝ}
    (hρ : Integrable ρ volume) {z₀ : ℝ} (hcont : ContinuousAt ρ z₀) :
    HasDerivAt (fun z ↦ -p * (∫ w in Ici z, ρ w) + q * (∫ w in Iic z, ρ w))
      ((p + q) * ρ z₀) z₀ := by
  convert ((hasDerivAt_setIntegral_Ici_of_continuousAt hρ hcont).const_mul (-p)).fun_add
    ((hasDerivAt_setIntegral_Iic_of_continuousAt hρ hcont).const_mul q) using 1; ring

/-- Second derivative of `twoSidedTruncLinear p q ρ` at a continuity point $z_0$ of $\rho$. -/
theorem hasDerivAt_deriv_twoSidedTruncLinear (p q : ℝ) {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    (hwρ : Integrable (fun w ↦ w * ρ w) volume) {z₀ : ℝ} (hcont : ContinuousAt ρ z₀) :
    HasDerivAt (deriv (twoSidedTruncLinear p q ρ)) ((p + q) * ρ z₀) z₀ :=
  (hasDerivAt_twoSidedTruncLinear_deriv_expr p q hρ hcont).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (hasDerivAt_twoSidedTruncLinear p q hρ hwρ z).deriv)

/-- Second-derivative criterion for quadratic-shifted convexity on $[a, b]$. -/
theorem convexOn_sub_quad_of_deriv2_ge {a b m : ℝ} {H H' H'' : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc a b)) (hH' : ∀ x ∈ Ioo a b, HasDerivAt H (H' x) x)
    (hH'' : ∀ x ∈ Ioo a b, HasDerivAt H' (H'' x) x) (hm : ∀ x ∈ Ioo a b, m ≤ H'' x) :
    ConvexOn ℝ (Icc a b) (fun x ↦ H x - m / 2 * x ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (f' := fun x ↦ H' x - m * x)
    (f'' := fun x ↦ H'' x - m) (hH_cont.sub (Continuous.continuousOn (by fun_prop))) ?_ ?_ ?_
  · intro x hx; rw [interior_Icc] at hx
    exact ((hH' x hx).fun_sub (by
      convert (hasDerivAt_pow 2 x).const_mul (m / 2) using 1; ring)).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx
    exact ((hH'' x hx).fun_sub (by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul m)).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact sub_nonneg.mpr (hm x hx)

/-- Second-derivative criterion for `StrongConvexOn` on $[a, b]$. -/
theorem strongConvexOn_Icc_of_deriv2_ge {a b m : ℝ} {H H' H'' : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc a b)) (hH' : ∀ x ∈ Ioo a b, HasDerivAt H (H' x) x)
    (hH'' : ∀ x ∈ Ioo a b, HasDerivAt H' (H'' x) x) (hm : ∀ x ∈ Ioo a b, m ≤ H'' x) :
    StrongConvexOn (Icc a b) m H := by
  rw [strongConvexOn_iff_convex]
  simpa only [Real.norm_eq_abs, sq_abs] using convexOn_sub_quad_of_deriv2_ge hH_cont hH' hH'' hm

/-- Strong convexity of `twoSidedTruncLinear p q ρ` on $[a, b]$ when $\rho, w\rho \in L^1$,
$\rho$ is continuous on $[a, b]$ with $\rho \ge \rho_{\min}$, and $p + q \ge 0$. -/
theorem strongConvexOn_twoSidedTruncLinear {a b p q ρ_min : ℝ} {ρ : ℝ → ℝ}
    (hρ : Integrable ρ volume) (hwρ : Integrable (fun w ↦ w * ρ w) volume)
    (hρ_cont : ContinuousOn ρ (Icc a b)) (hρ_min : ∀ x ∈ Icc a b, ρ_min ≤ ρ x) (hpq : 0 ≤ p + q) :
    StrongConvexOn (Icc a b) ((p + q) * ρ_min) (twoSidedTruncLinear p q ρ) :=
  strongConvexOn_Icc_of_deriv2_ge ((continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_twoSidedTruncLinear p q hρ hwρ x).continuousAt).continuousOn)
    (fun x _ ↦ hasDerivAt_twoSidedTruncLinear p q hρ hwρ x)
    (fun x hx ↦ hasDerivAt_twoSidedTruncLinear_deriv_expr p q hρ
      ((hρ_cont x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)))
    fun x hx ↦ mul_le_mul_of_nonneg_left (hρ_min x (Ioo_subset_Icc_self hx)) hpq

/-- Perturbed strong convexity on $[0, c]$: if $H'' \ge m$ on $(0, c)$, $J$ satisfies
`HasPiecewiseLipDerivOn 0 c M J`, $\rho \in L^1(\mathbb{R})$ vanishes on $(-\infty, 0)$ with
$|\rho| \le P$ and $L$-Lipschitz regularity on $[0, \infty)$, and $\gamma \ge 0$, then
$z \mapsto c_0 z + H(z) + \gamma\,\mathcal{E}_+(J, \rho)(z)$ is
$(m - \gamma (L c + P) M)$-strongly convex on $[0, c]$. -/
theorem strongConvexOn_perturbed_posPartExpectation {c m M L P γ : ℝ} (c₀ : ℝ)
    {H H' H'' J ρ : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc 0 c))
    (hH' : ∀ x ∈ Ioo 0 c, HasDerivAt H (H' x) x)
    (hH'' : ∀ x ∈ Ioo 0 c, HasDerivAt H' (H'' x) x) (hm : ∀ x ∈ Ioo 0 c, m ≤ H'' x)
    (hJ : HasPiecewiseLipDerivOn 0 c M J) (hρ : Integrable ρ volume) (hρ_neg : ∀ w < 0, ρ w = 0)
    (hρ_bdd : ∀ w, |ρ w| ≤ P) (hρ_lip : ∀ u ≥ 0, ∀ v ≥ 0, |ρ u - ρ v| ≤ L * |u - v|) (hγ : 0 ≤ γ) :
    StrongConvexOn (Icc 0 c) (m - γ * (L * c + P) * M)
      (fun z ↦ c₀ * z + H z + γ * posPartExpectation J ρ z) := by
  obtain ⟨_, _, _, _, hdJ⟩ := hJ; rw [strongConvexOn_iff_convex]
  set K : ℝ := (L * c + P) * M; set μ : ℝ := m - γ * K
  let G := intervalClamp 0 c J ⋆[mul ℝ ℝ, volume] ρ
  let E' := deriv (intervalClamp 0 c J) ⋆[mul ℝ ℝ, volume] ρ
  let Ψ : ℝ → ℝ := fun z ↦ c₀ * z + H z + γ * G z - μ / 2 * z ^ 2
  have hG_deriv : ∀ z : ℝ, HasDerivAt G (E' z) z := hdJ.hasDerivAt_convolution_intervalClamp hρ
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt
  have hΨ_cont : ContinuousOn Ψ (Icc 0 c) :=
    (((Continuous.continuousOn (by fun_prop)).add hH_cont).add
      (hG_cont.continuousOn.const_mul γ)).sub (Continuous.continuousOn (by fun_prop))
  have hΨ_deriv : ∀ z ∈ Ioo 0 c, HasDerivAt Ψ (c₀ + H' z + γ * E' z - μ * z) z := fun z hz ↦
    (((show HasDerivAt (fun y : ℝ ↦ c₀ * y) c₀ z by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul c₀).fun_add
      (hH' z hz)).fun_add ((hG_deriv z).const_mul γ)).fun_sub
      (by convert (hasDerivAt_pow 2 z).const_mul (μ / 2) using 1; ring)
  have hmono_H : MonotoneOn (fun z ↦ H' z - m * z) (Ioo 0 c) := by
    have hd : ∀ z ∈ Ioo 0 c, HasDerivAt (fun y ↦ H' y - m * y) (H'' z - m) z :=
      fun z hz ↦ (hH'' z hz).fun_sub (by simpa only [mul_one] using (hasDerivAt_id' z).const_mul m)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 c)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt) ?_ fun z hz ↦ ?_
    · rw [isOpen_Ioo.interior_eq]
      exact fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq] at hz; rw [(hd z hz).deriv]; exact sub_nonneg.mpr (hm z hz)
  have hmono_E : Monotone (fun z ↦ E' z + K * z) := fun x y hxy ↦ by
    have hlip := hdJ.abs_convolution_deriv_intervalClamp_sub_le hρ_neg hρ_bdd hρ_lip x y
    rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hlip
    linarith [neg_le_of_abs_le hlip]
  have hΨ_conv : ConvexOn ℝ (Icc 0 c) Ψ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 c) hΨ_cont ?_ ?_
    · rw [interior_Icc]; exact fun z hz ↦ (hΨ_deriv z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx y hy hxy; rw [(hΨ_deriv x hx).deriv, (hΨ_deriv y hy).deriv]
      linarith [hmono_H hx hy hxy, mul_le_mul_of_nonneg_left (hmono_E hxy) hγ,
        show c₀ + H' x + γ * E' x - μ * x = c₀ + (H' x - m * x) + γ * (E' x + K * x) by
          simp only [μ]; ring,
        show c₀ + H' y + γ * E' y - μ * y = c₀ + (H' y - m * y) + γ * (E' y + K * y) by
          simp only [μ]; ring]
  refine hΨ_conv.congr fun z hz ↦ ?_
  simp only [Ψ, G, μ, K, Real.norm_eq_abs, sq_abs,
    posPartExpectation_eq_convolution_intervalClamp J hdJ.le hρ_neg hz.2]; ring

/-- Perturbed continuity and convexity on $[0, c]$ when $0 \le \gamma$ and
$\gamma (L c + P) M \le m$. -/
theorem convexOn_perturbed_posPartExpectation {c m M L P γ : ℝ} (c₀ : ℝ)
    {H H' H'' J ρ : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc 0 c))
    (hH' : ∀ x ∈ Ioo 0 c, HasDerivAt H (H' x) x)
    (hH'' : ∀ x ∈ Ioo 0 c, HasDerivAt H' (H'' x) x) (hm : ∀ x ∈ Ioo 0 c, m ≤ H'' x)
    (hJ : HasPiecewiseLipDerivOn 0 c M J) (hρ : Integrable ρ volume) (hρ_neg : ∀ w < 0, ρ w = 0)
    (hρ_bdd : ∀ w, |ρ w| ≤ P) (hρ_lip : ∀ u ≥ 0, ∀ v ≥ 0, |ρ u - ρ v| ≤ L * |u - v|)
    (hγ : 0 ≤ γ) (hγm : γ * (L * c + P) * M ≤ m) :
    ContinuousOn (fun z ↦ c₀ * z + H z + γ * posPartExpectation J ρ z) (Icc 0 c) ∧
      ConvexOn ℝ (Icc 0 c) (fun z ↦ c₀ * z + H z + γ * posPartExpectation J ρ z) := by
  obtain ⟨_, _, _, _, hdJ⟩ := hJ
  have hE_cont : ContinuousOn (posPartExpectation J ρ) (Icc 0 c) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hdJ.hasDerivAt_convolution_intervalClamp hρ x).continuousAt).continuousOn.congr fun z hz ↦
      posPartExpectation_eq_convolution_intervalClamp J hdJ.le hρ_neg hz.2
  refine ⟨((Continuous.continuousOn (by fun_prop)).add hH_cont).add (hE_cont.const_mul γ), ?_⟩
  rw [← strongConvexOn_zero]
  exact StrongConvexOn.mono (sub_nonneg.mpr hγm) (strongConvexOn_perturbed_posPartExpectation c₀
    hH_cont hH' hH'' hm ⟨_, _, _, _, hdJ⟩ hρ hρ_neg hρ_bdd hρ_lip hγ)
end PerturbedStrongConvexity

/-! ### Section 4: Positive, Negative, and Active Causal-Exponential Witnesses -/
section Witnesses
/-- The corner function $x \mapsto |x - 1/2|$ satisfies `HasPiecewiseLipDerivOn 0 1 1`. -/
theorem hasPiecewiseLipDerivOn_abs_sub_half :
    HasPiecewiseLipDerivOn 0 1 1 (fun x : ℝ ↦ |x - 1 / 2|) := by
  let z : Fin 3 → ℝ := fun k ↦ (k : ℝ) / 2
  let Fp : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 1 / 2 - x else x - 1 / 2
  let Fp' : Fin 2 → ℝ → ℝ := fun i _ ↦ if i = 0 then -1 else 1
  refine ⟨2, z, Fp, Fp', IsPiecewiseLipDerivDecomp.of_lipschitzWith (by simp [z])
    (by simp [z, Fin.last])
    (fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) zero_lt_two)
    zero_le_one (fun i x hx ↦ ?_) (fun i x _ ↦ ?_) (fun i x _ ↦ ?_)
    (fun _ ↦ ⟨0, LipschitzWith.const _⟩)⟩
  · fin_cases i <;> dsimp only [Fp, z] at hx ⊢
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact (abs_of_nonpos (by norm_num at hx ⊢; linarith [hx.2])).trans (by ring)
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact abs_of_nonneg (by norm_num at hx ⊢; linarith [hx.1])
  · fin_cases i
    · change HasDerivWithinAt (fun y : ℝ ↦ if (0 : Fin 2) = 0 then 1 / 2 - y else y - 1 / 2)
        (if (0 : Fin 2) = 0 then -1 else 1) _ x
      simp only [↓reduceIte]
      have hd := (hasDerivAt_const x (1 / 2 : ℝ)).fun_sub (hasDerivAt_id' x)
      rw [zero_sub] at hd; exact hd.hasDerivWithinAt
    · change HasDerivWithinAt (fun y : ℝ ↦ if (1 : Fin 2) = 0 then 1 / 2 - y else y - 1 / 2)
        (if (1 : Fin 2) = 0 then -1 else 1) _ x
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact ((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
  · fin_cases i <;> simp [Fp']

/-- The corner function $x \mapsto |x - 1/2|$ is not differentiable at $1/2$. -/
theorem not_differentiableAt_abs_sub_half :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1 / 2|) (1 / 2) := by
  intro hd
  have h1 : HasDerivWithinAt (fun x : ℝ ↦ |x - 1 / 2|) 1 (Ici (1 / 2)) (1 / 2) :=
    (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).hasDerivWithinAt).congr
      (fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr hx)) (by norm_num)
  have h2 : HasDerivWithinAt (fun x : ℝ ↦ |x - 1 / 2|) (-1) (Iic (1 / 2)) (1 / 2) := by
    have hsub := (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id' (1 / 2 : ℝ))
    rw [zero_sub] at hsub; exact hsub.hasDerivWithinAt.congr
      (fun _ hx ↦ (abs_of_nonpos (sub_nonpos.mpr hx)).trans (by ring)) (by norm_num)
  linarith [(uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h1,
    (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h2]

/-- Non-`C^1` witness satisfying `HasPiecewiseLipDerivOn 0 1 1` and non-differentiable at $1/2$. -/
theorem exists_hasPiecewiseLipDerivOn_not_differentiableAt :
    ∃ F : ℝ → ℝ, HasPiecewiseLipDerivOn 0 1 1 F ∧ ¬ DifferentiableAt ℝ F (1 / 2) :=
  ⟨fun x ↦ |x - 1 / 2|, hasPiecewiseLipDerivOn_abs_sub_half, not_differentiableAt_abs_sub_half⟩

/-- Negative witness: the discontinuous step function fails `HasPiecewiseLipDerivOn 0 1 M`. -/
theorem not_hasPiecewiseLipDerivOn_step_half (M : ℝ) :
    ¬ HasPiecewiseLipDerivOn 0 1 M (fun x : ℝ ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1) := by
  intro h
  have hcont_on : ContinuousOn (fun x : ℝ ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1) (Icc 0 1) := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using h.isPiecewiseC1On.continuousOn
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hcont_at := (hcont_on (1 / 2) (Ioo_subset_Icc_self hm)).continuousAt (Icc_mem_nhds hm.1 hm.2)
  have hlim0 : Tendsto (fun x : ℝ ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1) (𝓝[>] (1 / 2)) (𝓝 0) := by
    simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun x : ℝ ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1) (𝓝[>] (1 / 2)) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      split_ifs with hle; · exact absurd (mem_Ioi.mp hx) (not_lt.mpr hle)
      · rfl)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1; norm_num at h01

/-- Causal unit-rate exponential density $\rho(w) = e^{-w}\,\mathbf{1}_{[0, \infty)}(w)$. -/
def causalExpDensity (w : ℝ) : ℝ := if 0 ≤ w then Real.exp (-w) else 0

/-- Definitional formula for `MeasureTheory.causalExpDensity`. -/
theorem causalExpDensity_def :
    causalExpDensity = fun w ↦ if 0 ≤ w then Real.exp (-w) else 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.causalExpDensity`. -/
@[simp, grind =] theorem causalExpDensity_apply (w : ℝ) :
    causalExpDensity w = if 0 ≤ w then Real.exp (-w) else 0 := by rfl

private lemma causalExpDensity_of_neg {w : ℝ} (hw : w < 0) : causalExpDensity w = 0 := by
  simp [not_le.mpr hw]

private lemma abs_causalExpDensity_le_one (w : ℝ) : |causalExpDensity w| ≤ 1 := by
  rw [causalExpDensity_apply]; split_ifs with hw
  · rw [abs_of_pos (Real.exp_pos (-w))]; exact Real.exp_le_one_iff.mpr (by linarith)
  · norm_num

private lemma abs_causalExpDensity_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |causalExpDensity u - causalExpDensity v| ≤ 1 * |u - v| := by
  have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) :=
    (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun t ↦ -Real.exp (-t))
      (fun t _ ↦ by
        have hd := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).fun_neg
        rw [mul_neg_one] at hd; exact hd.hasDerivWithinAt)
      fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos (Real.exp_pos (-t))]
        exact Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
  simpa only [Real.dist_eq, NNReal.coe_one, causalExpDensity_apply, hu, hv, ↓reduceIte] using
    hlip.dist_le_mul u hu v hv

private lemma integrable_causalExpDensity : Integrable causalExpDensity volume := by
  have heq : causalExpDensity =ᵐ[volume] (Ioi (0 : ℝ)).indicator (fun w ↦ Real.exp (-w)) := by
    filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with w hw
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hw) with hlt | hgt
    · simp [causalExpDensity_apply, not_le.mpr hlt, not_lt.mpr hlt.le]
    · simp [causalExpDensity_apply, hgt.le, hgt]
  exact ((integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi).congr heq.symm

/-- Active perturbed strong convexity witness on $[0, 1]$ using $x \mapsto |x - 1/2|$ and
`causalExpDensity`. -/
theorem strongConvexOn_causalExpDensity_witness (c₀ : ℝ) :
    StrongConvexOn (Icc 0 1) 2 (fun z ↦ c₀ * z + 2 * z ^ 2 +
      posPartExpectation (fun x ↦ |x - 1 / 2|) causalExpDensity z) := by
  have hsc := strongConvexOn_perturbed_posPartExpectation (m := 4) (M := 1) (L := 1) (P := 1)
    (γ := 1) (H := fun z : ℝ ↦ 2 * z ^ 2) (H' := fun z : ℝ ↦ 4 * z) (H'' := fun _ ↦ 4) c₀
    (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring)
    (fun x _ ↦ by simpa only [mul_one] using (hasDerivAt_id' x).const_mul (4 : ℝ))
    (fun _ _ ↦ le_rfl) hasPiecewiseLipDerivOn_abs_sub_half integrable_causalExpDensity
    (fun _ hw ↦ causalExpDensity_of_neg hw) abs_causalExpDensity_le_one
    (fun _ hu _ hv ↦ abs_causalExpDensity_sub_le hu hv) zero_le_one
  convert hsc using 2 <;> norm_num

end Witnesses
end MeasureTheory
