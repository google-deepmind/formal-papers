module

public import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
public import PaperLib.Probability.RoughPath.PVariation.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two-Dimensional $p$-Variation and Dyadic 2D Young Covariance Integration

Two-dimensional rectangular increments, 2D $p$-variation (`twoDimEPVar`, `HasFiniteTwoDimPVar`,
`twoDimPVar`), dyadic multiscale 2D Young sums (left-point and trapezoidal), exact dyadic refinement
decompositions, quantitative $(t - s)^{4H}$ estimates for $H > 1 / 4$ (Friz–Victoir 2010, Ch. 6,
Thms. 6.8 & 6.18), four-term unanchored covariance decompositions, piecewise-linear dyadic path
bridges, and concrete positive and negative sharpness benchmarks.

## References

* Zhongmin Qian, Xingcheng Xu, *Lévy Area Analysis and Parameter Estimation for fOU Processes
  via Non-Geometric Rough Path Theory*, arXiv:1803.11039 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### 2D rectangular increments -/

section RectIncrement
variable {E : Type*} [AddCommGroup E]

/-- Rectangular increment $R(t, v) - R(s, v) - R(t, u) + R(s, u)$ over $[s, t] \times [u, v]$. -/
def rectIncrement (R : ℝ × ℝ → E) (st uv : ℝ × ℝ) : E :=
  R (st.2, uv.2) - R (st.1, uv.2) - R (st.2, uv.1) + R (st.1, uv.1)
/-- Explicit equational unfolding of `RoughPath.rectIncrement`. -/
theorem rectIncrement_def (R : ℝ × ℝ → E) (st uv : ℝ × ℝ) : rectIncrement R st uv =
    R (st.2, uv.2) - R (st.1, uv.2) - R (st.2, uv.1) + R (st.1, uv.1) := rfl
@[simp, grind =] theorem rectIncrement_apply (R : ℝ × ℝ → E) (s t u v : ℝ) :
    rectIncrement R (s, t) (u, v) = R (t, v) - R (s, v) - R (t, u) + R (s, u) := rfl
@[simp, grind =] theorem rectIncrement_self_left (R : ℝ × ℝ → E) (s : ℝ) (uv : ℝ × ℝ) :
    rectIncrement R (s, s) uv = 0 := by simp only [rectIncrement_def]; abel
@[simp, grind =] theorem rectIncrement_self_right (R : ℝ × ℝ → E) (st : ℝ × ℝ) (u : ℝ) :
    rectIncrement R st (u, u) = 0 := by simp only [rectIncrement_def]; abel
/-- `RoughPath.rectIncrement` vanishes whenever `st.1 = st.2`. -/
theorem rectIncrement_of_fst_eq (R : ℝ × ℝ → E) {st : ℝ × ℝ} (h : st.1 = st.2) (uv : ℝ × ℝ) :
    rectIncrement R st uv = 0 := by rw [rectIncrement_def, h]; abel
/-- `RoughPath.rectIncrement` vanishes whenever `uv.1 = uv.2`. -/
theorem rectIncrement_of_snd_eq (R : ℝ × ℝ → E) (st : ℝ × ℝ) {uv : ℝ × ℝ} (h : uv.1 = uv.2) :
    rectIncrement R st uv = 0 := by rw [rectIncrement_def, h]; abel
/-- Horizontal Chasles additivity of `RoughPath.rectIncrement`. -/
theorem rectIncrement_add_left (R : ℝ × ℝ → E) (s m t : ℝ) (uv : ℝ × ℝ) :
    rectIncrement R (s, t) uv = rectIncrement R (s, m) uv + rectIncrement R (m, t) uv := by
  simp only [rectIncrement_def]; abel
/-- Vertical Chasles additivity of `RoughPath.rectIncrement`. -/
theorem rectIncrement_add_right (R : ℝ × ℝ → E) (st : ℝ × ℝ) (u m v : ℝ) :
    rectIncrement R st (u, v) = rectIncrement R st (u, m) + rectIncrement R st (m, v) := by
  simp only [rectIncrement_def]; abel
@[simp, grind =] theorem rectIncrement_zero (st uv : ℝ × ℝ) :
    rectIncrement (0 : ℝ × ℝ → E) st uv = 0 := by simp [rectIncrement_def]
@[simp, grind =] theorem rectIncrement_neg (R : ℝ × ℝ → E) (st uv : ℝ × ℝ) :
    rectIncrement (-R) st uv = -rectIncrement R st uv := by
  simp only [rectIncrement_def, Pi.neg_apply]; abel
/-- Rectangular increment of a pointwise sum. -/
theorem rectIncrement_add (R₁ R₂ : ℝ × ℝ → E) (st uv : ℝ × ℝ) :
    rectIncrement (R₁ + R₂) st uv = rectIncrement R₁ st uv + rectIncrement R₂ st uv := by
  simp only [rectIncrement_def, Pi.add_apply]; abel
/-- Rectangular increment of a pointwise difference. -/
theorem rectIncrement_sub (R₁ R₂ : ℝ × ℝ → E) (st uv : ℝ × ℝ) :
    rectIncrement (R₁ - R₂) st uv = rectIncrement R₁ st uv - rectIncrement R₂ st uv := by
  simp only [rectIncrement_def, Pi.sub_apply]; abel
/-- Scalar linearity of `RoughPath.rectIncrement`. -/
theorem rectIncrement_smul {𝕜 : Type*} [Ring 𝕜] [Module 𝕜 E]
    (c : 𝕜) (R : ℝ × ℝ → E) (st uv : ℝ × ℝ) :
    rectIncrement (c • R) st uv = c • rectIncrement R st uv := by
  simp only [rectIncrement_def, Pi.smul_apply, smul_add, smul_sub]
/-- Rectangular increment under coordinate transposition `(x, y) ↦ R (y, x)`. -/
theorem rectIncrement_swap (R : ℝ × ℝ → E) (st uv : ℝ × ℝ) :
    rectIncrement (fun xy ↦ R (xy.2, xy.1)) st uv = rectIncrement R uv st := by
  simp only [rectIncrement_def]; abel
/-- Symmetry of `RoughPath.rectIncrement` for a symmetric function $R(x, y) = R(y, x)$. -/
theorem rectIncrement_symm {R : ℝ × ℝ → E} (hR : ∀ x y, R (x, y) = R (y, x))
    (st uv : ℝ × ℝ) : rectIncrement R st uv = rectIncrement R uv st := by
  simp only [rectIncrement_def, hR st.2 uv.2, hR st.1 uv.2, hR st.2 uv.1, hR st.1 uv.1]; abel
/-- Horizontal telescoping of `RoughPath.rectIncrement` along a finite grid `u 0, …, u m`. -/
theorem sum_rectIncrement_left (R : ℝ × ℝ → E) (m : ℕ) (u : ℕ → ℝ) (cd : ℝ × ℝ) :
    (∑ i ∈ Finset.range m, rectIncrement R (u i, u (i + 1)) cd) =
      rectIncrement R (u 0, u m) cd := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, ← rectIncrement_add_left R (u 0) (u m) _ cd]
/-- Vertical telescoping of `RoughPath.rectIncrement` along a finite grid `v 0, …, v n`. -/
theorem sum_rectIncrement_right (R : ℝ × ℝ → E) (ab : ℝ × ℝ) (n : ℕ) (v : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, rectIncrement R ab (v j, v (j + 1))) =
      rectIncrement R ab (v 0, v n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, ← rectIncrement_add_right R ab (v 0) (v n)]
/-- Product-grid telescoping of `rectIncrement R` over `(u 0, …, u m) × (v 0, …, v n)`. -/
theorem sum_rectIncrement_grid (R : ℝ × ℝ → E) (m n : ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))) =
      rectIncrement R (u 0, u m) (v 0, v n) := by
  simp_rw [sum_rectIncrement_right]; exact sum_rectIncrement_left R m u (v 0, v n)
/-- Rectangular increment of a factorized real map `(x, y) ↦ f x * g y`. -/
theorem rectIncrement_mul (f g : ℝ → ℝ) (st uv : ℝ × ℝ) :
    rectIncrement (fun xy ↦ f xy.1 * g xy.2) st uv = (f st.2 - f st.1) * (g uv.2 - g uv.1) := by
  simp only [rectIncrement_def]; ring
end RectIncrement

/-! ### Two-dimensional $p$-variation -/

section TwoDimPVar
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended 2D $p$-variation of $R : \mathbb{R} \times \mathbb{R} \to E$ on $[a, b] \times [c, d]$
as the supremum over monotone grids of $\sum_{i,j} \|R\binom{u_i,u_{i+1}}{v_j,v_{j+1}}\|^p$. -/
noncomputable def twoDimEPVar (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) : ℝ≥0∞ :=
  ⨆ q : ((m : ℕ) × { u : ℕ → ℝ // MonotoneOn u (Iic m) ∧ ∀ i ≤ m, u i ∈ Icc a b }) ×
        ((n : ℕ) × { v : ℕ → ℝ // MonotoneOn v (Iic n) ∧ ∀ j ≤ n, v j ∈ Icc c d }),
    ∑ i ∈ Finset.range q.1.1, ∑ j ∈ Finset.range q.2.1,
      ‖rectIncrement R (q.1.2.val i, q.1.2.val (i + 1)) (q.2.2.val j, q.2.2.val (j + 1))‖ₑ ^ p
/-- Explicit equational unfolding of `RoughPath.twoDimEPVar`. -/
theorem twoDimEPVar_def (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) : twoDimEPVar p R a b c d =
    ⨆ q : ((m : ℕ) × { u : ℕ → ℝ // MonotoneOn u (Iic m) ∧ ∀ i ≤ m, u i ∈ Icc a b }) ×
          ((n : ℕ) × { v : ℕ → ℝ // MonotoneOn v (Iic n) ∧ ∀ j ≤ n, v j ∈ Icc c d }),
      ∑ i ∈ Finset.range q.1.1, ∑ j ∈ Finset.range q.2.1,
        ‖rectIncrement R (q.1.2.val i, q.1.2.val (i + 1)) (q.2.2.val j, q.2.2.val (j +
            1))‖ₑ ^ p := rfl
/-- Predicate that $R$ has finite 2D $p$-variation on $[a, b] \times [c, d]$. -/
def HasFiniteTwoDimPVar (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) : Prop :=
  twoDimEPVar p R a b c d ≠ ⊤
/-- Explicit equational unfolding of `RoughPath.HasFiniteTwoDimPVar`. -/
theorem hasFiniteTwoDimPVar_def (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    HasFiniteTwoDimPVar p R a b c d = (twoDimEPVar p R a b c d ≠ ⊤) := rfl
@[simp, grind =] theorem hasFiniteTwoDimPVar_iff {p : ℝ} {R : ℝ × ℝ → E} {a b c d : ℝ} :
    HasFiniteTwoDimPVar p R a b c d ↔ twoDimEPVar p R a b c d ≠ ⊤ := Iff.rfl
/-- Real 2D $p$-variation seminorm `(twoDimEPVar p R a b c d).toReal ^ (1 / p)`. -/
noncomputable def twoDimPVar (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) : ℝ :=
  (twoDimEPVar p R a b c d).toReal ^ (1 / p)
/-- Explicit equational unfolding of `RoughPath.twoDimPVar`. -/
theorem twoDimPVar_def (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimPVar p R a b c d = (twoDimEPVar p R a b c d).toReal ^ (1 / p) := rfl
/-- Nonnegativity of `RoughPath.twoDimPVar`. -/
theorem twoDimPVar_nonneg (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    0 ≤ twoDimPVar p R a b c d := Real.rpow_nonneg ENNReal.toReal_nonneg _
/-- For $0 < p$, `twoDimPVar p R a b c d ^ p = (twoDimEPVar p R a b c d).toReal`. -/
theorem twoDimPVar_rpow {p : ℝ} (hp : 0 < p) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimPVar p R a b c d ^ p = (twoDimEPVar p R a b c d).toReal := by
  rw [twoDimPVar_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one]
/-- For $0 < p$ and finite 2D $p$-variation, `ofReal (twoDimPVar ^ p) = twoDimEPVar`. -/
theorem ofReal_twoDimPVar_rpow {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b c d : ℝ}
    (hR : HasFiniteTwoDimPVar p R a b c d) :
    ENNReal.ofReal (twoDimPVar p R a b c d ^ p) = twoDimEPVar p R a b c d := by
  rw [twoDimPVar_rpow hp, ENNReal.ofReal_toReal hR]
/-- For $0 < p$ and finite 2D $p$-variation, `ofReal (twoDimPVar) = twoDimEPVar ^ (1 / p)`. -/
theorem ofReal_twoDimPVar {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b c d : ℝ}
    (hR : HasFiniteTwoDimPVar p R a b c d) :
    ENNReal.ofReal (twoDimPVar p R a b c d) = twoDimEPVar p R a b c d ^ (1 / p) := by
  rw [twoDimPVar_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hR]

private lemma sum_enorm_rectIncrement_rpow_eq_ofReal {p : ℝ} (hp : 0 ≤ p) (R : ℝ × ℝ → E)
    (m n : ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ₑ ^ p) =
      ENNReal.ofReal (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ p) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
/-- Any product of finite monotone chains in $[a, b] \times [c, d]$ bounds `twoDimEPVar`. -/
theorem sum_enorm_rectIncrement_rpow_le_twoDimEPVar {p : ℝ} {R : ℝ × ℝ → E} {a b c d : ℝ}
    {m n : ℕ} {u v : ℕ → ℝ} (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc a b)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc c d) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ₑ ^ p) ≤
      twoDimEPVar p R a b c d := le_iSup_of_le (⟨m, u, hu, hus⟩, ⟨n, v, hv, hvs⟩) le_rfl
/-- Upper-bound characterization of `twoDimEPVar p R a b c d ≤ B`. -/
theorem twoDimEPVar_le_iff {p : ℝ} {R : ℝ × ℝ → E} {a b c d : ℝ} {B : ℝ≥0∞} :
    twoDimEPVar p R a b c d ≤ B ↔
      ∀ (m n : ℕ) (u v : ℕ → ℝ), MonotoneOn u (Iic m) → (∀ i ≤ m, u i ∈ Icc a b) →
        MonotoneOn v (Iic n) → (∀ j ≤ n, v j ∈ Icc c d) →
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ₑ ^ p ≤ B :=
  ⟨fun h _ _ _ _ hu hus hv hvs ↦
      (sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs).trans h,
    fun h ↦ iSup_le fun ⟨⟨m, u, hu, hus⟩, ⟨n, v, hv, hvs⟩⟩ ↦ h m n u v hu hus hv hvs⟩
/-- For $0 < p$ and finite 2D $p$-variation, real grid sums are bounded by `twoDimPVar ^ p`. -/
theorem HasFiniteTwoDimPVar.sum_norm_rectIncrement_rpow_le {p : ℝ} {R : ℝ × ℝ → E} {a b c d : ℝ}
    (hR : HasFiniteTwoDimPVar p R a b c d) (hp : 0 < p) {m n : ℕ} {u v : ℕ → ℝ}
    (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc a b)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc c d) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ p ≤ twoDimPVar p R a b c d ^ p := by
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (twoDimPVar_nonneg p R a b c d) p),
    ofReal_twoDimPVar_rpow hp hR, ← sum_enorm_rectIncrement_rpow_eq_ofReal hp.le]
  exact sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs
/-- Uniformly bounded real 2D $p$-variation grid sums imply `HasFiniteTwoDimPVar`. -/
theorem hasFiniteTwoDimPVar_of_sum_norm_rpow_le {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E}
    {a b c d C : ℝ}
    (hC : ∀ (m n : ℕ) (u v : ℕ → ℝ), MonotoneOn u (Iic m) → (∀ i ≤ m, u i ∈ Icc a b) →
      MonotoneOn v (Iic n) → (∀ j ≤ n, v j ∈ Icc c d) →
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ p ≤ C) :
    HasFiniteTwoDimPVar p R a b c d :=
  ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top <|
    twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦
      sum_enorm_rectIncrement_rpow_eq_ofReal hp.le R m n u v ▸
        ENNReal.ofReal_le_ofReal (hC m n u v hu hus hv hvs)
/-- Uniform bound $B^p$ ($0 < p$, $0 \le B$) on product grids gives `twoDimPVar ≤ B`. -/
theorem twoDimPVar_le_of_sum_norm_rpow_le {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E}
    {a b c d B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (m n : ℕ) (u v : ℕ → ℝ), MonotoneOn u (Iic m) → (∀ i ≤ m, u i ∈ Icc a b) →
      MonotoneOn v (Iic n) → (∀ j ≤ n, v j ∈ Icc c d) →
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ p ≤ B ^ p) :
    twoDimPVar p R a b c d ≤ B := by
  have hle : twoDimEPVar p R a b c d ≤ ENNReal.ofReal (B ^ p) :=
    twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦
      sum_enorm_rectIncrement_rpow_eq_ofReal hp.le R m n u v ▸
        ENNReal.ofReal_le_ofReal (h m n u v hu hus hv hvs)
  have htoReal : (twoDimEPVar p R a b c d).toReal ≤ B ^ p := by
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hB p)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)).trans_eq
    (by rw [← Real.rpow_mul hB, mul_one_div_cancel hp.ne', Real.rpow_one])
private lemma monotoneOn_twoPt {u v : ℝ} (huv : u ≤ v) :
    MonotoneOn (fun k : ℕ ↦ if k = 0 then u else v) (Iic 1) := by
  intro i hi j hj hij; rw [mem_Iic] at hi hj
  rcases i with _ | _ <;> rcases j with _ | _ <;> simp [huv] at hij ⊢
/-- Single-rectangle lower bound in `ℝ≥0∞`. -/
theorem enorm_rectIncrement_rpow_le_twoDimEPVar {p : ℝ} {R : ℝ × ℝ → E}
    {a b c d s t u v : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u ≤ v) :
    ‖rectIncrement R (s, t) (u, v)‖ₑ ^ p ≤ twoDimEPVar p R a b c d := by
  simpa only [Finset.sum_range_one, zero_add, one_ne_zero, ↓reduceIte] using
    sum_enorm_rectIncrement_rpow_le_twoDimEPVar (p := p) (R := R) (m := 1) (n := 1)
      (monotoneOn_twoPt hst) (fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi, hs, ht])
      (monotoneOn_twoPt huv) (fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj, hu, hv])
/-- Single-rectangle dominance ($0 < p$): `‖rectIncrement R (s, t) (u, v)‖ ≤ twoDimPVar`. -/
theorem norm_rectIncrement_le_twoDimPVar {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E}
    {a b c d s t u v : ℝ} (hR : HasFiniteTwoDimPVar p R a b c d)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u ≤ v) :
    ‖rectIncrement R (s, t) (u, v)‖ ≤ twoDimPVar p R a b c d := by
  have hpow := ENNReal.rpow_le_rpow
    (enorm_rectIncrement_rpow_le_twoDimEPVar (p := p) (R := R) hs ht hst hu hv huv)
    (one_div_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ofReal_twoDimPVar hp hR, ← ofReal_norm] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (twoDimPVar_nonneg p R a b c d)).mp hpow
@[simp, grind =] theorem twoDimEPVar_zero {p : ℝ} (hp : 0 < p) (a b c d : ℝ) :
    twoDimEPVar p (0 : ℝ × ℝ → E) a b c d = 0 :=
  nonpos_iff_eq_zero.mp <| twoDimEPVar_le_iff.mpr fun _ _ _ _ _ _ _ _ ↦ by
    simp [ENNReal.zero_rpow_of_pos hp]
@[simp, grind =] theorem twoDimPVar_zero {p : ℝ} (hp : 0 < p) (a b c d : ℝ) :
    twoDimPVar p (0 : ℝ × ℝ → E) a b c d = 0 := by
  rw [twoDimPVar_def, twoDimEPVar_zero hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]
/-- Rectangle monotonicity of `twoDimEPVar`. -/
theorem twoDimEPVar_mono_Icc {p : ℝ} (R : ℝ × ℝ → E) {a a' b' b c c' d' d : ℝ}
    (haa' : a ≤ a') (hb'b : b' ≤ b) (hcc' : c ≤ c') (hd'd : d' ≤ d) :
    twoDimEPVar p R a' b' c' d' ≤ twoDimEPVar p R a b c d :=
  twoDimEPVar_le_iff.mpr fun _ _ _ _ hu hus hv hvs ↦
    sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu (fun i hi ↦ Icc_subset_Icc haa' hb'b (hus i hi))
      hv (fun j hj ↦ Icc_subset_Icc hcc' hd'd (hvs j hj))
/-- Rectangle monotonicity of `HasFiniteTwoDimPVar`. -/
theorem HasFiniteTwoDimPVar.mono_Icc {p : ℝ} {R : ℝ × ℝ → E} {a a' b' b c c' d' d : ℝ}
    (hR : HasFiniteTwoDimPVar p R a b c d)
    (haa' : a ≤ a') (hb'b : b' ≤ b) (hcc' : c ≤ c') (hd'd : d' ≤ d) :
    HasFiniteTwoDimPVar p R a' b' c' d' :=
  ne_top_of_le_ne_top hR (twoDimEPVar_mono_Icc R haa' hb'b hcc' hd'd)
/-- Rectangle monotonicity of `twoDimPVar` ($0 < p$). -/
theorem twoDimPVar_mono_Icc {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a a' b' b c c' d' d : ℝ}
    (hR : HasFiniteTwoDimPVar p R a b c d)
    (haa' : a ≤ a') (hb'b : b' ≤ b) (hcc' : c ≤ c') (hd'd : d' ≤ d) :
    twoDimPVar p R a' b' c' d' ≤ twoDimPVar p R a b c d :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hR (twoDimEPVar_mono_Icc R haa' hb'b hcc' hd'd)) (one_div_nonneg.mpr hp.le)
/-- Transpose symmetry of `twoDimEPVar`. -/
theorem twoDimEPVar_swap (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimEPVar p (fun xy ↦ R (xy.2, xy.1)) c d a b = twoDimEPVar p R a b c d :=
  le_antisymm
    (twoDimEPVar_le_iff.mpr fun _ _ _ _ hu hus hv hvs ↦ by
      rw [Finset.sum_comm]; simpa only [rectIncrement_swap] using
        sum_enorm_rectIncrement_rpow_le_twoDimEPVar (p := p) (R := R) hv hvs hu hus)
    (twoDimEPVar_le_iff.mpr fun _ _ _ _ hu hus hv hvs ↦ by
      rw [Finset.sum_comm]; simpa only [rectIncrement_swap] using
        sum_enorm_rectIncrement_rpow_le_twoDimEPVar (p := p) (R := fun xy ↦ R (xy.2, xy.1))
          hv hvs hu hus)
/-- Transpose symmetry of `twoDimPVar`. -/
theorem twoDimPVar_swap (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimPVar p (fun xy ↦ R (xy.2, xy.1)) c d a b = twoDimPVar p R a b c d := by
  rw [twoDimPVar_def, twoDimPVar_def, twoDimEPVar_swap]
@[simp, grind =] theorem twoDimEPVar_neg (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimEPVar p (-R) a b c d = twoDimEPVar p R a b c d :=
  iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [rectIncrement_neg, eNorm_neg]
@[simp, grind =] theorem twoDimPVar_neg (p : ℝ) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimPVar p (-R) a b c d = twoDimPVar p R a b c d := by simp [twoDimPVar_def]
/-- Scalar homogeneity of `twoDimEPVar` ($0 \le p$). -/
theorem twoDimEPVar_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {p : ℝ} (hp : 0 ≤ p) (r : 𝕜) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimEPVar p (r • R) a b c d = ‖r‖ₑ ^ p * twoDimEPVar p R a b c d := by
  rw [twoDimEPVar_def, twoDimEPVar_def, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [rectIncrement_smul, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]
/-- Positive homogeneity of `twoDimPVar` under scalar multiplication ($0 < p$). -/
theorem twoDimPVar_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {p : ℝ} (hp : 0 < p) (r : 𝕜) (R : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimPVar p (r • R) a b c d = ‖r‖ * twoDimPVar p R a b c d := by
  rw [twoDimPVar_def, twoDimEPVar_const_smul hp.le, ENNReal.toReal_mul,
    Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← twoDimPVar_def]
  congr 1; rw [← ENNReal.toReal_rpow, toReal_eNorm, ← Real.rpow_mul (norm_nonneg r),
    mul_one_div_cancel hp.ne', Real.rpow_one]
/-- Scalar multiplication preserves `HasFiniteTwoDimPVar` ($0 \le p$). -/
theorem HasFiniteTwoDimPVar.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] {p : ℝ} {R : ℝ × ℝ → E} {a b c d : ℝ}
    (hR : HasFiniteTwoDimPVar p R a b c d) (hp : 0 ≤ p) (r : 𝕜) :
    HasFiniteTwoDimPVar p (r • R) a b c d := by
  rw [hasFiniteTwoDimPVar_iff, twoDimEPVar_const_smul hp]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top) hR
/-- Extended Minkowski inequality for `twoDimEPVar` ($1 \le p$). -/
theorem twoDimEPVar_add_rpow_one_div_le {p : ℝ} (hp : 1 ≤ p) (R₁ R₂ : ℝ × ℝ → E) (a b c d : ℝ) :
    twoDimEPVar p (R₁ + R₂) a b c d ^ (1 / p) ≤
      twoDimEPVar p R₁ a b c d ^ (1 / p) + twoDimEPVar p R₂ a b c d ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, ← one_div, twoDimEPVar_def]
  refine iSup_le fun ⟨⟨m, u, hu, hus⟩, ⟨n, v, hv, hvs⟩⟩ ↦ ?_
  let s := Finset.range m ×ˢ Finset.range n
  let f₁ : ℕ × ℕ → ℝ≥0∞ := fun ij ↦
    ‖rectIncrement R₁ (u ij.1, u (ij.1 + 1)) (v ij.2, v (ij.2 + 1))‖ₑ
  let f₂ : ℕ × ℕ → ℝ≥0∞ := fun ij ↦
    ‖rectIncrement R₂ (u ij.1, u (ij.1 + 1)) (v ij.2, v (ij.2 + 1))‖ₑ
  have hsum : ∀ R : ℝ × ℝ → E, (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ₑ ^ p) =
      ∑ ij ∈ s, ‖rectIncrement R (u ij.1, u (ij.1 + 1)) (v ij.2, v (ij.2 + 1))‖ₑ ^ p :=
    fun _ ↦ (Finset.sum_product' _ _ _).symm
  have hle : (∑ ij ∈ s, ‖rectIncrement (R₁ + R₂) (u ij.1, u (ij.1 + 1))
        (v ij.2, v (ij.2 + 1))‖ₑ ^ p) ^ (1 / p) ≤
      twoDimEPVar p R₁ a b c d ^ (1 / p) + twoDimEPVar p R₂ a b c d ^ (1 / p) :=
    calc _ ≤ (∑ ij ∈ s, (f₁ ij + f₂ ij) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun _ _ ↦ ENNReal.rpow_le_rpow
            (by rw [rectIncrement_add]; exact eNorm_add_le _ _) hp0.le) (one_div_nonneg.mpr hp0.le)
      _ ≤ (∑ ij ∈ s, f₁ ij ^ p) ^ (1 / p) + (∑ ij ∈ s, f₂ ij ^ p) ^ (1 / p) :=
          ENNReal.Lp_add_le s f₁ f₂ hp
      _ ≤ twoDimEPVar p R₁ a b c d ^ (1 / p) + twoDimEPVar p R₂ a b c d ^ (1 / p) := by
          rw [← hsum R₁, ← hsum R₂]
          exact add_le_add
            (ENNReal.rpow_le_rpow (sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs)
              (one_div_nonneg.mpr hp0.le))
            (ENNReal.rpow_le_rpow (sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs)
              (one_div_nonneg.mpr hp0.le))
  rw [hsum (R₁ + R₂)]; have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
/-- Pointwise addition preserves `HasFiniteTwoDimPVar` ($1 \le p$). -/
theorem HasFiniteTwoDimPVar.add {p : ℝ} {R₁ R₂ : ℝ × ℝ → E} {a b c d : ℝ}
    (h₁ : HasFiniteTwoDimPVar p R₁ a b c d) (h₂ : HasFiniteTwoDimPVar p R₂ a b c d) (hp : 1 ≤ p) :
    HasFiniteTwoDimPVar p (R₁ + R₂) a b c d := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le
    ((twoDimEPVar_add_rpow_one_div_le hp R₁ R₂ a b c d).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) h₁,
        ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) h₂⟩)).ne
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow; exact hpow.ne
/-- Pointwise subtraction preserves `HasFiniteTwoDimPVar` ($1 \le p$). -/
theorem HasFiniteTwoDimPVar.sub {p : ℝ} {R₁ R₂ : ℝ × ℝ → E} {a b c d : ℝ}
    (h₁ : HasFiniteTwoDimPVar p R₁ a b c d) (h₂ : HasFiniteTwoDimPVar p R₂ a b c d) (hp : 1 ≤ p) :
    HasFiniteTwoDimPVar p (R₁ - R₂) a b c d :=
  sub_eq_add_neg R₁ R₂ ▸ h₁.add (by simpa using h₂) hp
/-- Minkowski subadditivity of `twoDimPVar` under addition ($1 \le p$). -/
theorem twoDimPVar_add_le {p : ℝ} (hp : 1 ≤ p) {R₁ R₂ : ℝ × ℝ → E} {a b c d : ℝ}
    (h₁ : HasFiniteTwoDimPVar p R₁ a b c d) (h₂ : HasFiniteTwoDimPVar p R₂ a b c d) :
    twoDimPVar p (R₁ + R₂) a b c d ≤ twoDimPVar p R₁ a b c d + twoDimPVar p R₂ a b c d := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (twoDimPVar_nonneg p R₁ a b c d) (twoDimPVar_nonneg p R₂ a b c d)),
    ENNReal.ofReal_add (twoDimPVar_nonneg p R₁ a b c d) (twoDimPVar_nonneg p R₂ a b c d),
    ofReal_twoDimPVar hp0 (h₁.add h₂ hp), ofReal_twoDimPVar hp0 h₁, ofReal_twoDimPVar hp0 h₂]
  exact twoDimEPVar_add_rpow_one_div_le hp R₁ R₂ a b c d
/-- 1D slice dominance in `ℝ≥0∞`: for $u \le v$ in $[c, d]$, the 1D extended $p$-variation of
$x \mapsto R(x, v) - R(x, u)$ on $[a, b]$ is bounded by `twoDimEPVar`. -/
theorem ePVariationOn_slice_le_twoDimEPVar {p : ℝ} {R : ℝ × ℝ → E} {a b c d u v : ℝ}
    (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u ≤ v) :
    ePVariationOn p (fun x ↦ R (x, v) - R (x, u)) (Icc a b) ≤ twoDimEPVar p R a b c d :=
  ePVariationOn_le_iff.mpr fun m x hx hxs ↦
    le_trans (le_of_eq <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_range_one]; simp only [zero_add, one_ne_zero, ↓reduceIte, eDist_eq_eNorm_sub,
        rectIncrement_apply]; congr 2; abel)
      (sum_enorm_rectIncrement_rpow_le_twoDimEPVar (p := p) (R := R) (m := m) (n := 1) hx hxs
        (monotoneOn_twoPt huv) (fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj, hu, hv]))
/-- One-dimensional slice finiteness from `HasFiniteTwoDimPVar`. -/
theorem HasFiniteTwoDimPVar.hasFinitePVariationOn_slice {p : ℝ} {R : ℝ × ℝ → E}
    {a b c d u v : ℝ} (hR : HasFiniteTwoDimPVar p R a b c d)
    (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u ≤ v) :
    HasFinitePVariationOn p (fun x ↦ R (x, v) - R (x, u)) (Icc a b) :=
  hasFinitePVariationOn_iff.mpr <|
    ne_top_of_le_ne_top hR (ePVariationOn_slice_le_twoDimEPVar hu hv huv)
/-- One-dimensional slice $p$-variation dominance ($0 < p$). -/
theorem pVariationSeminorm_slice_le_twoDimPVar {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E}
    {a b c d u v : ℝ} (hR : HasFiniteTwoDimPVar p R a b c d)
    (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u ≤ v) :
    pVariationSeminorm p (fun x ↦ R (x, v) - R (x, u)) (Icc a b) ≤ twoDimPVar p R a b c d := by
  rw [pVariationSeminorm_def, twoDimPVar_def]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hR (ePVariationOn_slice_le_twoDimEPVar hu hv huv))
    (one_div_nonneg.mpr hp.le)
/-- Factorized 2D extended $p$-variation bound ($0 \le p$). -/
theorem twoDimEPVar_mul_le {p : ℝ} (hp : 0 ≤ p) (f g : ℝ → ℝ) (a b c d : ℝ) :
    twoDimEPVar p (fun xy ↦ f xy.1 * g xy.2) a b c d ≤
      ePVariationOn p f (Icc a b) * ePVariationOn p g (Icc c d) :=
  twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦
    calc _ = (∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i)) ^ p) *
            (∑ j ∈ Finset.range n, edist (g (v (j + 1))) (g (v j)) ^ p) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
            rw [rectIncrement_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp,
              eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
      _ ≤ ePVariationOn p f (Icc a b) * ePVariationOn p g (Icc c d) :=
          mul_le_mul' (ePVariationOn.sum_le_of_monotoneOn_Iic hu hus)
            (ePVariationOn.sum_le_of_monotoneOn_Iic hv hvs)
end TwoDimPVar

/-! ### Dyadic grid nodes and 2D Young Riemann–Stieltjes sums -/

section DyadicTwoDimSums

/-- Level-$N$ dyadic grid node $t^{(N)}_k = a + k \cdot (b - a) / 2^N$ on $[a, b]$. -/
noncomputable def dyadicPt (a b : ℝ) (N k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / (2 : ℝ) ^ N)
/-- Explicit equational unfolding of `RoughPath.dyadicPt`. -/
theorem dyadicPt_def (a b : ℝ) (N k : ℕ) :
    dyadicPt a b N k = a + (k : ℝ) * ((b - a) / (2 : ℝ) ^ N) := rfl
@[simp, grind =] theorem dyadicPt_zero (a b : ℝ) (N : ℕ) : dyadicPt a b N 0 = a := by
  simp [dyadicPt_def]
@[simp, grind =] theorem dyadicPt_two_pow (a b : ℝ) (N : ℕ) : dyadicPt a b N (2 ^ N) = b := by
  rw [dyadicPt_def, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (pow_ne_zero N two_ne_zero)]; ring
/-- Adjacent step size of `RoughPath.dyadicPt` equals $(b - a) / 2^N$. -/
theorem dyadicPt_succ_sub (a b : ℝ) (N k : ℕ) :
    dyadicPt a b N (k + 1) - dyadicPt a b N k = (b - a) / (2 : ℝ) ^ N := by
  rw [dyadicPt_def, dyadicPt_def, Nat.cast_add, Nat.cast_one]; ring
/-- Even nodes at level $N + 1$ coincide with nodes at level $N$. -/
theorem dyadicPt_succ_two_mul (a b : ℝ) (N k : ℕ) :
    dyadicPt a b (N + 1) (2 * k) = dyadicPt a b N k := by
  rw [dyadicPt_def, dyadicPt_def, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have h2 : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero; field_simp
/-- Even node `2 * k + 2` at level $N + 1$ coincides with `k + 1` at level $N$. -/
theorem dyadicPt_succ_two_mul_add_two (a b : ℝ) (N k : ℕ) :
    dyadicPt a b (N + 1) (2 * k + 2) = dyadicPt a b N (k + 1) := by
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, dyadicPt_succ_two_mul]
/-- Monotonicity of `dyadicPt a b N` when $a \le b$. -/
theorem monotone_dyadicPt {a b : ℝ} (hab : a ≤ b) (N : ℕ) : Monotone (dyadicPt a b N) :=
  fun _ _ hij ↦ add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg (sub_nonneg.mpr hab)
      (by positivity))) a
/-- Every node `dyadicPt a b N k` with $k \le 2^N$ belongs to $[a, b]$ when $a \le b$. -/
theorem dyadicPt_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) {k : ℕ} (hk : k ≤ 2 ^ N) :
    dyadicPt a b N k ∈ Icc a b :=
  ⟨by simpa only [dyadicPt_zero] using monotone_dyadicPt hab N (Nat.zero_le k),
    by simpa only [dyadicPt_two_pow] using monotone_dyadicPt hab N hk⟩

/-- Level-$N$ anchored left-point 2D dyadic Young sum on $[a, b] \times [c, d]$. -/
noncomputable def dyadicTwoDimYoungSum (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
    rectIncrement F (a, dyadicPt a b N i) (c, dyadicPt c d N j) *
      rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
        (dyadicPt c d N j, dyadicPt c d N (j + 1))
/-- Explicit equational unfolding of `RoughPath.dyadicTwoDimYoungSum`. -/
theorem dyadicTwoDimYoungSum_def (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) (N : ℕ) :
    dyadicTwoDimYoungSum F G a b c d N =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (a, dyadicPt a b N i) (c, dyadicPt c d N j) *
          rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
            (dyadicPt c d N j, dyadicPt c d N (j + 1)) := rfl
@[simp, grind =] theorem dyadicTwoDimYoungSum_zero (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    dyadicTwoDimYoungSum F G a b c d 0 = 0 := by simp [dyadicTwoDimYoungSum_def]

/-- Level-$N$ anchored trapezoidal (midpoint) 2D dyadic Young sum on $[a, b] \times [c, d]$. -/
noncomputable def dyadicTwoDimTrapSum (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
    ((1 / 4 : ℝ) * (rectIncrement F (a, dyadicPt a b N i) (c, dyadicPt c d N j) +
        rectIncrement F (a, dyadicPt a b N (i + 1)) (c, dyadicPt c d N j) +
        rectIncrement F (a, dyadicPt a b N i) (c, dyadicPt c d N (j + 1)) +
        rectIncrement F (a, dyadicPt a b N (i + 1)) (c, dyadicPt c d N (j + 1)))) *
      rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
        (dyadicPt c d N j, dyadicPt c d N (j + 1))
/-- Explicit equational unfolding of `RoughPath.dyadicTwoDimTrapSum`. -/
theorem dyadicTwoDimTrapSum_def (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) (N : ℕ) :
    dyadicTwoDimTrapSum F G a b c d N =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        ((1 / 4 : ℝ) * (rectIncrement F (a, dyadicPt a b N i) (c, dyadicPt c d N j) +
            rectIncrement F (a, dyadicPt a b N (i + 1)) (c, dyadicPt c d N j) +
            rectIncrement F (a, dyadicPt a b N i) (c, dyadicPt c d N (j + 1)) +
            rectIncrement F (a, dyadicPt a b N (i + 1)) (c, dyadicPt c d N (j + 1)))) *
          rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
            (dyadicPt c d N j, dyadicPt c d N (j + 1)) := rfl

/-- Exact bridge between trapezoidal/midpoint and left-point anchored 2D dyadic Young sums. -/
theorem dyadicTwoDimTrapSum_sub_youngSum (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) (N : ℕ) :
    dyadicTwoDimTrapSum F G a b c d N - dyadicTwoDimYoungSum F G a b c d N =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        ((1 / 2 : ℝ) * rectIncrement F (dyadicPt a b N i, dyadicPt a b N (i + 1))
            (c, dyadicPt c d N j) +
          (1 / 2 : ℝ) * rectIncrement F (a, dyadicPt a b N i)
            (dyadicPt c d N j, dyadicPt c d N (j + 1)) +
          (1 / 4 : ℝ) * rectIncrement F (dyadicPt a b N i, dyadicPt a b N (i + 1))
            (dyadicPt c d N j, dyadicPt c d N (j + 1))) *
        rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1)) := by
  rw [dyadicTwoDimTrapSum_def, dyadicTwoDimYoungSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [rectIncrement_apply]; ring

/-- Level-$N$ unanchored left-point 2D dyadic covariance double sum on $[s, t]^2$. -/
noncomputable def dyadicTwoDimFullSum (F G : ℝ × ℝ → ℝ) (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
    F (dyadicPt s t N i, dyadicPt s t N j) *
      rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
        (dyadicPt s t N j, dyadicPt s t N (j + 1))
/-- Explicit equational unfolding of `RoughPath.dyadicTwoDimFullSum`. -/
theorem dyadicTwoDimFullSum_def (F G : ℝ × ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    dyadicTwoDimFullSum F G s t N =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        F (dyadicPt s t N i, dyadicPt s t N j) *
          rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
            (dyadicPt s t N j, dyadicPt s t N (j + 1)) := rfl

/-- Level-$N$ unanchored trapezoidal/midpoint 2D dyadic covariance double sum on $[s, t]^2$. -/
noncomputable def dyadicTwoDimFullTrapSum (F G : ℝ × ℝ → ℝ) (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
    ((1 / 4 : ℝ) * (F (dyadicPt s t N i, dyadicPt s t N j) +
        F (dyadicPt s t N (i + 1), dyadicPt s t N j) +
        F (dyadicPt s t N i, dyadicPt s t N (j + 1)) +
        F (dyadicPt s t N (i + 1), dyadicPt s t N (j + 1)))) *
      rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
        (dyadicPt s t N j, dyadicPt s t N (j + 1))
/-- Explicit equational unfolding of `RoughPath.dyadicTwoDimFullTrapSum`. -/
theorem dyadicTwoDimFullTrapSum_def (F G : ℝ × ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    dyadicTwoDimFullTrapSum F G s t N =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        ((1 / 4 : ℝ) * (F (dyadicPt s t N i, dyadicPt s t N j) +
            F (dyadicPt s t N (i + 1), dyadicPt s t N j) +
            F (dyadicPt s t N i, dyadicPt s t N (j + 1)) +
            F (dyadicPt s t N (i + 1), dyadicPt s t N (j + 1)))) *
          rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
            (dyadicPt s t N j, dyadicPt s t N (j + 1)) := rfl

/-- Pointwise 1D midpoint-versus-left-point bridge on dyadic intervals. -/
theorem dyadicTrapPathSum_sub_leftPathSum (X Y : ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (2 ^ N),
        ((X (dyadicPt s t N k) + X (dyadicPt s t N (k + 1))) / 2) *
          (Y (dyadicPt s t N (k + 1)) - Y (dyadicPt s t N k))) -
      (∑ k ∈ Finset.range (2 ^ N),
        X (dyadicPt s t N k) * (Y (dyadicPt s t N (k + 1)) - Y (dyadicPt s t N k))) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ N),
        (X (dyadicPt s t N (k + 1)) - X (dyadicPt s t N k)) *
          (Y (dyadicPt s t N (k + 1)) - Y (dyadicPt s t N k)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact piecewise-linear dyadic path identity: square of the Stratonovich iterated integral
sum equals `dyadicTwoDimFullTrapSum` of $(u, v) \mapsto X(u) X(v)$ against $Y(u) Y(v)$. -/
theorem sq_dyadicTrapPathSum_eq_dyadicTwoDimFullTrapSum (X Y : ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (2 ^ N),
        ((X (dyadicPt s t N k) + X (dyadicPt s t N (k + 1))) / 2) *
          (Y (dyadicPt s t N (k + 1)) - Y (dyadicPt s t N k))) ^ 2 =
      dyadicTwoDimFullTrapSum (fun xy ↦ X xy.1 * X xy.2) (fun xy ↦ Y xy.1 * Y xy.2) s t N := by
  rw [sq, Finset.sum_mul, dyadicTwoDimFullTrapSum_def]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [rectIncrement_mul Y Y]; ring

/-- Exact anchored piecewise-linear dyadic path identity: square of the anchored trapezoidal
iterated integral equals `dyadicTwoDimTrapSum` of $X(u) X(v)$ against $Y(u) Y(v)$. -/
theorem sq_dyadicAnchoredTrapPathSum_eq_dyadicTwoDimTrapSum (X Y : ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (2 ^ N),
        (((X (dyadicPt s t N k) - X s) + (X (dyadicPt s t N (k + 1)) - X s)) / 2) *
          (Y (dyadicPt s t N (k + 1)) - Y (dyadicPt s t N k))) ^ 2 =
      dyadicTwoDimTrapSum (fun xy ↦ X xy.1 * X xy.2) (fun xy ↦ Y xy.1 * Y xy.2) s t s t N := by
  rw [sq, Finset.sum_mul, dyadicTwoDimTrapSum_def]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [rectIncrement_mul]; ring

/-- Exact four-term decomposition of `dyadicTwoDimFullSum F G s t N`. -/
theorem dyadicTwoDimFullSum_decomp (F G : ℝ × ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    dyadicTwoDimFullSum F G s t N =
      dyadicTwoDimYoungSum F G s t s t N +
      (∑ i ∈ Finset.range (2 ^ N), (F (dyadicPt s t N i, s) - F (s, s)) *
        rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1)) (s, t)) +
      (∑ j ∈ Finset.range (2 ^ N), (F (s, dyadicPt s t N j) - F (s, s)) *
        rectIncrement G (s, t) (dyadicPt s t N j, dyadicPt s t N (j + 1))) +
      F (s, s) * rectIncrement G (s, t) (s, t) := by
  have h1 : ∀ i, (F (dyadicPt s t N i, s) - F (s, s)) *
      rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1)) (s, t) =
      ∑ j ∈ Finset.range (2 ^ N), (F (dyadicPt s t N i, s) - F (s, s)) *
        rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
          (dyadicPt s t N j, dyadicPt s t N (j + 1)) := fun _ ↦ by
    rw [← Finset.mul_sum, sum_rectIncrement_right, dyadicPt_zero, dyadicPt_two_pow]
  have h2 : (∑ j ∈ Finset.range (2 ^ N), (F (s, dyadicPt s t N j) - F (s, s)) *
        rectIncrement G (s, t) (dyadicPt s t N j, dyadicPt s t N (j + 1))) =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        (F (s, dyadicPt s t N j) - F (s, s)) *
          rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
            (dyadicPt s t N j, dyadicPt s t N (j + 1)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, sum_rectIncrement_left, dyadicPt_zero, dyadicPt_two_pow]
  have h3 : F (s, s) * rectIncrement G (s, t) (s, t) =
      ∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        F (s, s) * rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1))
          (dyadicPt s t N j, dyadicPt s t N (j + 1)) := by
    simp_rw [← Finset.mul_sum]; rw [sum_rectIncrement_grid, dyadicPt_zero, dyadicPt_two_pow]
  rw [dyadicTwoDimFullSum_def, dyadicTwoDimYoungSum_def, h2, h3]; simp_rw [h1]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [rectIncrement_apply]; ring

/-- Anchored 2D dyadic Young integral on $[a, b] \times [c, d]$, defined as the limit of
`dyadicTwoDimYoungSum F G a b c d N` as $N \to \infty$ (defaulting to $0$ if non-convergent). -/
noncomputable def dyadicTwoDimYoungIntegral (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ := by
  classical
  exact if ∃ L : ℝ, Tendsto (dyadicTwoDimYoungSum F G a b c d) atTop (𝓝 L) then
    limUnder atTop (dyadicTwoDimYoungSum F G a b c d) else 0
/-- Explicit equational unfolding of `RoughPath.dyadicTwoDimYoungIntegral`. -/
theorem dyadicTwoDimYoungIntegral_def (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    dyadicTwoDimYoungIntegral F G a b c d =
      let _ := Classical.propDecidable
      if ∃ L : ℝ, Tendsto (dyadicTwoDimYoungSum F G a b c d) atTop (𝓝 L) then
        limUnder atTop (dyadicTwoDimYoungSum F G a b c d) else 0 := rfl
/-- Evaluation of `RoughPath.dyadicTwoDimYoungIntegral` when the dyadic sums converge to $L$. -/
theorem dyadicTwoDimYoungIntegral_of_tendsto {F G : ℝ × ℝ → ℝ} {a b c d L : ℝ}
    (hL : Tendsto (dyadicTwoDimYoungSum F G a b c d) atTop (𝓝 L)) :
    dyadicTwoDimYoungIntegral F G a b c d = L := by
  classical
  have hex : ∃ M, Tendsto (dyadicTwoDimYoungSum F G a b c d) atTop (𝓝 M) := ⟨L, hL⟩
  simp only [dyadicTwoDimYoungIntegral, hex, ↓reduceIte, hL.limUnder_eq]
/-- Guarded fallback `dyadicTwoDimYoungIntegral = 0` when the dyadic sums diverge. -/
theorem dyadicTwoDimYoungIntegral_of_not_tendsto {F G : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hnot : ¬ ∃ L, Tendsto (dyadicTwoDimYoungSum F G a b c d) atTop (𝓝 L)) :
    dyadicTwoDimYoungIntegral F G a b c d = 0 := by
  classical simp only [dyadicTwoDimYoungIntegral, hnot, ↓reduceIte]
end DyadicTwoDimSums

/-! ### Exact multiscale dyadic refinement decomposition and $(t - s)^{4H}$ estimates -/

section DyadicRefinementAndConvergence

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), f k) =
      ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Exact single-level dyadic refinement formula for `dyadicTwoDimYoungSum`. -/
theorem dyadicTwoDimYoungSum_succ_sub (F G : ℝ × ℝ → ℝ) (a b c d : ℝ) (N : ℕ) :
    dyadicTwoDimYoungSum F G a b c d (N + 1) - dyadicTwoDimYoungSum F G a b c d N =
      (∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (dyadicPt a b (N + 1) (2 * i), dyadicPt a b (N + 1) (2 * i + 1))
          (c, dyadicPt c d (N + 1) (2 * j)) *
        rectIncrement G (dyadicPt a b (N + 1) (2 * i + 1), dyadicPt a b (N + 1) (2 * i + 2))
          (dyadicPt c d (N + 1) (2 * j), dyadicPt c d (N + 1) (2 * j + 2))) +
      (∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (a, dyadicPt a b (N + 1) (2 * i))
          (dyadicPt c d (N + 1) (2 * j), dyadicPt c d (N + 1) (2 * j + 1)) *
        rectIncrement G (dyadicPt a b (N + 1) (2 * i), dyadicPt a b (N + 1) (2 * i + 2))
          (dyadicPt c d (N + 1) (2 * j + 1), dyadicPt c d (N + 1) (2 * j + 2))) +
      (∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (dyadicPt a b (N + 1) (2 * i), dyadicPt a b (N + 1) (2 * i + 1))
          (dyadicPt c d (N + 1) (2 * j), dyadicPt c d (N + 1) (2 * j + 1)) *
        rectIncrement G (dyadicPt a b (N + 1) (2 * i + 1), dyadicPt a b (N + 1) (2 * i + 2))
          (dyadicPt c d (N + 1) (2 * j + 1), dyadicPt c d (N + 1) (2 * j + 2))) := by
  rw [dyadicTwoDimYoungSum_def, dyadicTwoDimYoungSum_def,
    show 2 ^ (N + 1) = 2 * 2 ^ N by rw [pow_succ, mul_comm], sum_range_two_mul]
  simp_rw [sum_range_two_mul _ (2 ^ N), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← dyadicPt_succ_two_mul a b N i, ← dyadicPt_succ_two_mul_add_two a b N i,
    ← dyadicPt_succ_two_mul c d N j, ← dyadicPt_succ_two_mul_add_two c d N j]
  simp only [rectIncrement_apply]; ring

private lemma sum_dyadic_1d_eq_tel (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (2 ^ N),
        (f (dyadicPt a b N i) - f a) * (g (dyadicPt a b N (i + 1)) - g (dyadicPt a b N i))) =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
        (f (dyadicPt a b (n + 1) (2 * k + 1)) - f (dyadicPt a b (n + 1) (2 * k))) *
        (g (dyadicPt a b (n + 1) (2 * k + 2)) - g (dyadicPt a b (n + 1) (2 * k + 1))) := by
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range (2 ^ n),
    (f (dyadicPt a b n i) - f a) * (g (dyadicPt a b n (i + 1)) - g (dyadicPt a b n i))
  calc S N = ∑ n ∈ Finset.range N, (S (n + 1) - S n) := by
        rw [Finset.sum_range_sub, show S 0 = 0 by simp [S], sub_zero]
    _ = _ := Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [S]
        rw [show 2 ^ (n + 1) = 2 * 2 ^ n by rw [pow_succ, mul_comm], sum_range_two_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← dyadicPt_succ_two_mul a b n k, ← dyadicPt_succ_two_mul_add_two a b n k]; ring

private lemma rpow_div_two_pow_eq (u : ℝ) (hu : 0 ≤ u) (α : ℝ) (k : ℕ) :
    (u / (2 : ℝ) ^ k) ^ α = u ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
  rw [Real.div_rpow hu (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- Quantitative 1D dyadic telescoping bound under $2H$-Hölder increment control ($H > 1/4$). -/
theorem abs_sum_dyadic_1d_left_le {f g : ℝ → ℝ} {a b H Cf Cg : ℝ}
    (hab : a ≤ b) (hH : 1 / 4 < H) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |f v - f u| ≤ Cf * (v - u) ^ (2 * H))
    (hg : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |g v - g u| ≤ Cg * (v - u) ^ (2 * H))
    (N : ℕ) :
    |∑ i ∈ Finset.range (2 ^ N),
        (f (dyadicPt a b N i) - f a) * (g (dyadicPt a b N (i + 1)) - g (dyadicPt a b N i))| ≤
      Cf * Cg * (b - a) ^ (4 * H) * ((2 : ℝ) ^ (-(4 * H)) / (1 - (2 : ℝ) ^ (1 - 4 * H))) := by
  let r : ℝ := (2 : ℝ) ^ (1 - 4 * H); have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : (∑ n ∈ Finset.range N, r ^ n) ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      rw [show r - 1 = -(1 - r) by ring, div_neg]; ring]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (by positivity) N))
      (sub_pos.mpr hr).le
  have hpair : ∀ n : ℕ, |∑ k ∈ Finset.range (2 ^ n),
        (f (dyadicPt a b (n + 1) (2 * k + 1)) - f (dyadicPt a b (n + 1) (2 * k))) *
        (g (dyadicPt a b (n + 1) (2 * k + 2)) - g (dyadicPt a b (n + 1) (2 * k + 1)))| ≤
      Cf * Cg * (b - a) ^ (4 * H) * (2 : ℝ) ^ (-(4 * H)) * r ^ n := fun n ↦ by
    let x := dyadicPt a b (n + 1)
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        |(f (x (2 * k + 1)) - f (x (2 * k))) * (g (x (2 * k + 2)) - g (x (2 * k + 1)))| ≤
          Cf * Cg * ((b - a) / (2 : ℝ) ^ (n + 1)) ^ (4 * H) := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have h2 : 2 * k + 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
      have hf1 := hf (x (2 * k)) (dyadicPt_mem_Icc hab (n + 1) (by omega)) (x (2 * k + 1))
        (dyadicPt_mem_Icc hab (n + 1) (by omega)) (monotone_dyadicPt hab (n + 1) (by omega))
      have hg1 := hg (x (2 * k + 1)) (dyadicPt_mem_Icc hab (n + 1) (by omega)) (x (2 * k + 2))
        (dyadicPt_mem_Icc hab (n + 1) h2) (monotone_dyadicPt hab (n + 1) (by omega))
      rw [dyadicPt_succ_sub] at hf1
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, dyadicPt_succ_sub] at hg1; rw [abs_mul]
      calc _ ≤ (Cf * ((b - a) / (2 : ℝ) ^ (n + 1)) ^ (2 * H)) *
              (Cg * ((b - a) / (2 : ℝ) ^ (n + 1)) ^ (2 * H)) :=
            mul_le_mul hf1 hg1 (abs_nonneg _) (by positivity)
        _ = Cf * Cg * ((b - a) / (2 : ℝ) ^ (n + 1)) ^ (4 * H) := by
            rw [show ∀ u v : ℝ, (Cf * u) * (Cg * v) = Cf * Cg * (u * v) from fun _ _ ↦ by ring,
              ← Real.rpow_add' (div_nonneg hba (by positivity)) (by linarith)]; ring_nf
    calc _ ≤ ∑ _k ∈ Finset.range (2 ^ n), Cf * Cg * ((b - a) / (2 : ℝ) ^ (n + 1)) ^ (4 * H) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = Cf * Cg * (b - a) ^ (4 * H) * (2 : ℝ) ^ (-(4 * H)) *
            ((2 : ℝ) * (2 : ℝ) ^ (-(4 * H))) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            rpow_div_two_pow_eq (b - a) hba, pow_succ, mul_pow]; ring
      _ = Cf * Cg * (b - a) ^ (4 * H) * (2 : ℝ) ^ (-(4 * H)) * r ^ n := by
          congr 2; dsimp only [r]; nth_rw 1 [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
  rw [sum_dyadic_1d_eq_tel]
  calc _ ≤ Cf * Cg * (b - a) ^ (4 * H) * (2 : ℝ) ^ (-(4 * H)) * ∑ n ∈ Finset.range N, r ^ n := by
        rw [Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ hpair n)
    _ ≤ Cf * Cg * (b - a) ^ (4 * H) * (2 : ℝ) ^ (-(4 * H)) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

private lemma sum_inj_le_sum_range {k k' : ℕ} {φ : ℕ → ℕ} (g : ℕ → ℝ) (hφ : Function.Injective φ)
    (hlt : ∀ i < k', φ i < k) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ Finset.range k', g (φ i)) ≤ ∑ i ∈ Finset.range k, g i := by
  rw [← Finset.sum_image (f := g) (fun _ _ _ _ h ↦ hφ h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun i _ _ ↦ hg i)
  rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
  exact Finset.mem_range.mpr (hlt j' (Finset.mem_range.mp hj'))

private lemma sum_abs_rectIncrement_rpow_le_of_inj {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → ℝ}
    {a b c d : ℝ} (hR : HasFiniteTwoDimPVar p R a b c d)
    {m n m' n' : ℕ} {u v : ℕ → ℝ} {σ τ : ℕ → ℕ}
    (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc a b)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc c d)
    (hσ_inj : Function.Injective σ) (hσ_lt : ∀ i < m', σ i < m)
    (hτ_inj : Function.Injective τ) (hτ_lt : ∀ j < n', τ j < n) :
    (∑ i ∈ Finset.range m', ∑ j ∈ Finset.range n',
        |rectIncrement R (u (σ i), u (σ i + 1)) (v (τ j), v (τ j + 1))| ^ p) ≤
      twoDimPVar p R a b c d ^ p :=
  calc _ ≤ ∑ i ∈ Finset.range m', ∑ j ∈ Finset.range n,
          |rectIncrement R (u (σ i), u (σ i + 1)) (v j, v (j + 1))| ^ p :=
        Finset.sum_le_sum fun i _ ↦ sum_inj_le_sum_range
          (fun j ↦ |rectIncrement R (u (σ i), u (σ i + 1)) (v j, v (j + 1))| ^ p)
          hτ_inj hτ_lt (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ p :=
        sum_inj_le_sum_range
          (fun i ↦ ∑ j ∈ Finset.range n, |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ p)
          hσ_inj hσ_lt (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    _ ≤ twoDimPVar p R a b c d ^ p := by
        simpa only [Real.norm_eq_abs] using hR.sum_norm_rectIncrement_rpow_le hp hu hus hv hvs

private lemma mul_rpow_div_two_pow_le_max {M u L α : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u)
    (huL : u ≤ L) (hα : 0 < α) (k : ℕ) :
    M * (u / (2 : ℝ) ^ k) ^ α ≤ M * L ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
  rw [rpow_div_two_pow_eq u hu, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huL hα.le) hM) (by positivity)

private lemma abs_add_three_le (u v w : ℝ) : |u + v + w| ≤ |u| + |v| + |w| :=
  (abs_add_le (u + v) w).trans (add_le_add_left (abs_add_le u v) |w|)

private lemma hasSum_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun N : ℕ ↦ ((N + 1 : ℝ) * r ^ (N + 1))) (r / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hsum := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left r).add
    ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r)
  have hval : r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹ = r / (1 - r) ^ 2 := by
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'; field_simp; ring
  rw [hval] at hsum; exact hsum.congr_fun fun N ↦ by rw [pow_succ]; ring

private lemma summable_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun N : ℕ ↦ ((N + 1 : ℝ) * r ^ N)) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  exact ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.add
    (hasSum_geometric_of_lt_one hr0 hr1).summable).congr fun _ ↦ by ring

section DyadicConvergenceBounds
variable {F G : ℝ × ℝ → ℝ} {a b c d H C_hol : ℝ}
variable (hab : a ≤ b) (hcd : c ≤ d) (hH : 1 / 4 < H) (hChol : 0 ≤ C_hol)
variable (hF_var : HasFiniteTwoDimPVar (1 / (2 * H)) F a b c d)
variable (hG_var : HasFiniteTwoDimPVar (1 / (2 * H)) G a b c d)
variable (hF_hol : ∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ →
    ∀ v₁ ∈ Icc c d, ∀ v₂ ∈ Icc c d, v₁ ≤ v₂ →
    |rectIncrement F (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
variable (hG_hol : ∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ →
    ∀ v₁ ∈ Icc c d, ∀ v₂ ∈ Icc c d, v₁ ≤ v₂ →
    |rectIncrement G (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
include hH hChol hF_var hG_var hF_hol hG_hol

private lemma abs_sum_grid_mul_le {δ : ℝ} (hδ : 0 ≤ δ)
    {m n m' n' : ℕ} {u v : ℕ → ℝ} {σ₁ σ₂ τ₁ τ₂ : ℕ → ℕ}
    (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc a b)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc c d)
    (hσ₁_inj : Function.Injective σ₁) (hσ₁_lt : ∀ i < m', σ₁ i < m)
    (hσ₂_inj : Function.Injective σ₂) (hσ₂_lt : ∀ i < m', σ₂ i < m)
    (hτ₁_inj : Function.Injective τ₁) (hτ₁_lt : ∀ j < n', τ₁ j < n)
    (hτ₂_inj : Function.Injective τ₂) (hτ₂_lt : ∀ j < n', τ₂ j < n)
    (hδ₁ : ∀ i < m', ∀ j < n', min (u (σ₁ i + 1) - u (σ₁ i)) (v (τ₁ j + 1) - v (τ₁ j)) ≤ δ)
    (hδ₂ : ∀ i < m', ∀ j < n', min (u (σ₂ i + 1) - u (σ₂ i)) (v (τ₂ j + 1) - v (τ₂ j)) ≤ δ) :
    |∑ i ∈ Finset.range m', ∑ j ∈ Finset.range n',
        rectIncrement F (u (σ₁ i), u (σ₁ i + 1)) (v (τ₁ j), v (τ₁ j + 1)) *
        rectIncrement G (u (σ₂ i), u (σ₂ i + 1)) (v (τ₂ j), v (τ₂ j + 1))| ≤
      C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        δ ^ (4 * H - 1) := by
  let p : ℝ := 1 / (2 * H)
  let VF : ℝ := twoDimPVar p F a b c d; let VG : ℝ := twoDimPVar p G a b c d
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp2 : p < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hVF0 : 0 ≤ VF := twoDimPVar_nonneg p F a b c d
  have hVG0 : 0 ≤ VG := twoDimPVar_nonneg p G a b c d
  let aF : ℕ × ℕ → ℝ := fun ij ↦
    |rectIncrement F (u (σ₁ ij.1), u (σ₁ ij.1 + 1)) (v (τ₁ ij.2), v (τ₁ ij.2 + 1))|
  let bG : ℕ × ℕ → ℝ := fun ij ↦
    |rectIncrement G (u (σ₂ ij.1), u (σ₂ ij.1 + 1)) (v (τ₂ ij.2), v (τ₂ ij.2 + 1))|
  have hcell : ∀ {R : ℝ × ℝ → ℝ} {k l : ℕ},
      (∀ u₁ ∈ Icc a b, ∀ u₂ ∈ Icc a b, u₁ ≤ u₂ → ∀ v₁ ∈ Icc c d, ∀ v₂ ∈ Icc c d, v₁ ≤ v₂ →
        |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H)) →
      k < m → l < n → min (u (k + 1) - u k) (v (l + 1) - v l) ≤ δ →
      |rectIncrement R (u k, u (k + 1)) (v l, v (l + 1))| ≤ C_hol * δ ^ (2 * H) :=
    fun hR hk hl hmin ↦
      (hR _ (hus _ hk.le) _ (hus _ hk) (hu hk.le hk (Nat.le_succ _))
        _ (hvs _ hl.le) _ (hvs _ hl) (hv hl.le hl (Nat.le_succ _))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (le_min (sub_nonneg.mpr (hu hk.le hk (Nat.le_succ _)))
            (sub_nonneg.mpr (hv hl.le hl (Nat.le_succ _)))) hmin (by linarith)) hChol)
  have hM : ∀ ij ∈ Finset.range m' ×ˢ Finset.range n', aF ij * bG ij ≤
      C_hol ^ (2 - p) * δ ^ (4 * H - 1) * (aF ij ^ (p / 2) * bG ij ^ (p / 2)) := fun ij hij ↦ by
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    have haF := hcell hF_hol (hσ₁_lt ij.1 hi') (hτ₁_lt ij.2 hj') (hδ₁ ij.1 hi' ij.2 hj')
    have hbG := hcell hG_hol (hσ₂_lt ij.1 hi') (hτ₂_lt ij.2 hj') (hδ₂ ij.1 hi' ij.2 hj')
    have hab0 : 0 ≤ aF ij * bG ij := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hpow_le : (aF ij * bG ij) ^ (1 - p / 2) ≤ C_hol ^ (2 - p) * δ ^ (4 * H - 1) :=
      calc (aF ij * bG ij) ^ (1 - p / 2)
          ≤ ((C_hol * δ ^ (2 * H)) ^ 2) ^ (1 - p / 2) := Real.rpow_le_rpow hab0
            (by rw [sq]; exact mul_le_mul haF hbG (abs_nonneg _) (by positivity)) (by linarith)
        _ = (C_hol ^ (2 : ℝ)) ^ (1 - p / 2) * ((δ ^ (2 * H)) ^ (2 : ℝ)) ^ (1 - p / 2) := by
            rw [mul_pow, ← Real.rpow_natCast C_hol 2, ← Real.rpow_natCast (δ ^ (2 * H)) 2,
              Real.mul_rpow (by positivity) (by positivity)]; norm_cast
        _ = C_hol ^ (2 - p) * δ ^ (4 * H - 1) := by
            rw [← Real.rpow_mul hChol, ← Real.rpow_mul hδ, ← Real.rpow_mul hδ]
            congr 1; · congr 1; ring
            · congr 1; dsimp only [p]; field_simp; ring
    rw [show aF ij * bG ij = (aF ij * bG ij) ^ (1 - p / 2) * (aF ij ^ (p / 2) * bG ij ^ (p / 2)) by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← Real.rpow_add' hab0 (by linarith),
        show 1 - p / 2 + p / 2 = 1 by ring, Real.rpow_one]]
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hsq_half : ∀ f : ℕ × ℕ → ℝ, (∀ ij, 0 ≤ f ij) →
      (∑ ij ∈ Finset.range m' ×ˢ Finset.range n', (f ij ^ (p / 2)) ^ 2) =
        ∑ i ∈ Finset.range m', ∑ j ∈ Finset.range n', f (i, j) ^ p := fun f hf ↦ by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf (i, j))]; congr 1; ring
  have hcs : (∑ ij ∈ Finset.range m' ×ˢ Finset.range n',
      aF ij ^ (p / 2) * bG ij ^ (p / 2)) ≤ (VF * VG) ^ (1 / (4 * H)) := by
    refine le_of_sq_le_sq ?_ (Real.rpow_nonneg (mul_nonneg hVF0 hVG0) _)
    calc _ ≤ (∑ ij ∈ Finset.range m' ×ˢ Finset.range n', (aF ij ^ (p / 2)) ^ 2) *
            (∑ ij ∈ Finset.range m' ×ˢ Finset.range n', (bG ij ^ (p / 2)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ VF ^ p * VG ^ p := mul_le_mul
          (hsq_half aF (fun _ ↦ abs_nonneg _) ▸ sum_abs_rectIncrement_rpow_le_of_inj hp0 hF_var
            hu hus hv hvs hσ₁_inj hσ₁_lt hτ₁_inj hτ₁_lt)
          (hsq_half bG (fun _ ↦ abs_nonneg _) ▸ sum_abs_rectIncrement_rpow_le_of_inj hp0 hG_var
            hu hus hv hvs hσ₂_inj hσ₂_lt hτ₂_inj hτ₂_lt)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.rpow_nonneg hVF0 p)
      _ = ((VF * VG) ^ (1 / (4 * H))) ^ 2 := by
          rw [← Real.mul_rpow hVF0 hVG0, ← Real.rpow_natCast,
            ← Real.rpow_mul (mul_nonneg hVF0 hVG0)]; congr 1; dsimp only [p]; ring
  calc _ ≤ ∑ ij ∈ Finset.range m' ×ˢ Finset.range n', aF ij * bG ij :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _)).trans_eq <| by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ C_hol ^ (2 - p) * δ ^ (4 * H - 1) *
          ∑ ij ∈ Finset.range m' ×ˢ Finset.range n', aF ij ^ (p / 2) * bG ij ^ (p / 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hM
    _ ≤ C_hol ^ (2 - 1 / (2 * H)) * (VF * VG) ^ (1 / (4 * H)) * δ ^ (4 * H - 1) := by
        have hpos : 0 ≤ C_hol ^ (2 - p) * δ ^ (4 * H - 1) := by positivity
        linarith [mul_le_mul_of_nonneg_left hcs hpos]

include hab hcd

private lemma abs_dyadic_mixed_edge_sum_le {M_x m' N : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (hσ₁_inj : Function.Injective σ₁) (hσ₁_lt : ∀ i < m', σ₁ i < 2 ^ M_x)
    (hσ₂_inj : Function.Injective σ₂) (hσ₂_lt : ∀ i < m', σ₂ i < 2 ^ M_x) :
    |∑ i ∈ Finset.range m', ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (dyadicPt a b M_x (σ₁ i), dyadicPt a b M_x (σ₁ i + 1))
          (c, dyadicPt c d N j) *
        rectIncrement G (dyadicPt a b M_x (σ₂ i), dyadicPt a b M_x (σ₂ i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1))| ≤
      (N : ℝ) * (C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        ((b - a) / (2 : ℝ) ^ M_x) ^ (4 * H - 1)) := by
  let x := dyadicPt a b M_x; have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hinner : ∀ i, (∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (x (σ₁ i), x (σ₁ i + 1)) (c, dyadicPt c d N j) *
        rectIncrement G (x (σ₂ i), x (σ₂ i + 1)) (dyadicPt c d N j, dyadicPt c d N (j + 1))) =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
        rectIncrement F (x (σ₁ i), x (σ₁ i + 1))
          (dyadicPt c d (n + 1) (2 * k), dyadicPt c d (n + 1) (2 * k + 1)) *
        rectIncrement G (x (σ₂ i), x (σ₂ i + 1))
          (dyadicPt c d (n + 1) (2 * k + 1), dyadicPt c d (n + 1) (2 * k + 2)) := fun i ↦ by
    convert sum_dyadic_1d_eq_tel (fun w ↦ F (x (σ₁ i + 1), w) - F (x (σ₁ i), w))
      (fun w ↦ G (x (σ₂ i + 1), w) - G (x (σ₂ i), w)) c d N using 2 with j _ n _
    · simp only [rectIncrement_apply]; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp only [rectIncrement_apply]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _n ∈ Finset.range N, C_hol ^ (2 - 1 / (2 * H)) *
          (twoDimPVar (1 / (2 * H)) F a b c d *
            twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
          ((b - a) / (2 : ℝ) ^ M_x) ^ (4 * H - 1) :=
        Finset.sum_le_sum fun n _ ↦ by
          simpa only [show ∀ k, 2 * k + 1 + 1 = 2 * k + 2 from fun _ ↦ rfl] using
            abs_sum_grid_mul_le hH hChol hF_var hG_var hF_hol hG_hol
              (div_nonneg hba (by positivity))
              (m := 2 ^ M_x) (n := 2 ^ (n + 1)) (m' := m') (n' := 2 ^ n)
              (u := x) (v := dyadicPt c d (n + 1))
              (σ₁ := σ₁) (σ₂ := σ₂) (τ₁ := fun k ↦ 2 * k) (τ₂ := fun k ↦ 2 * k + 1)
              ((monotone_dyadicPt hab M_x).monotoneOn _) (fun i hi ↦ dyadicPt_mem_Icc hab _ hi)
              ((monotone_dyadicPt hcd (n + 1)).monotoneOn _) (fun k hk ↦ dyadicPt_mem_Icc hcd _ hk)
              hσ₁_inj hσ₁_lt hσ₂_inj hσ₂_lt
              (fun _ _ h ↦ by dsimp only at h; omega) (fun k hk ↦ by rw [pow_succ]; omega)
              (fun _ _ h ↦ by dsimp only at h; omega) (fun k hk ↦ by rw [pow_succ]; omega)
              (fun _ _ _ _ ↦ (min_le_left _ _).trans_eq (dyadicPt_succ_sub a b M_x _))
              (fun _ _ _ _ ↦ (min_le_left _ _).trans_eq (dyadicPt_succ_sub a b M_x _))
    _ = _ := by simp [Finset.sum_const]

omit hab hcd hH hF_var hG_var hF_hol hG_hol in
private lemma youngConst_nonneg :
    0 ≤ C_hol ^ (2 - 1 / (2 * H)) *
      (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) :=
  mul_nonneg (Real.rpow_nonneg hChol _)
    (Real.rpow_nonneg (mul_nonneg (twoDimPVar_nonneg _ _ _ _ _ _)
      (twoDimPVar_nonneg _ _ _ _ _ _)) _)

private lemma abs_dyadic_horiz_edge_le (M_x m' N : ℕ) {σ₁ σ₂ : ℕ → ℕ}
    (hσ₁_inj : Function.Injective σ₁) (hσ₁_lt : ∀ i < m', σ₁ i < 2 ^ M_x)
    (hσ₂_inj : Function.Injective σ₂) (hσ₂_lt : ∀ i < m', σ₂ i < 2 ^ M_x) :
    |∑ i ∈ Finset.range m', ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (dyadicPt a b M_x (σ₁ i), dyadicPt a b M_x (σ₁ i + 1))
          (c, dyadicPt c d N j) *
        rectIncrement G (dyadicPt a b M_x (σ₂ i), dyadicPt a b M_x (σ₂ i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1))| ≤
      (N : ℝ) * (C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ M_x) :=
  (abs_dyadic_mixed_edge_sum_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    hσ₁_inj hσ₁_lt hσ₂_inj hσ₂_lt).trans <| mul_le_mul_of_nonneg_left
      (mul_rpow_div_two_pow_le_max (youngConst_nonneg hChol)
        (sub_nonneg.mpr hab) (le_max_left _ _) (by linarith) M_x) (Nat.cast_nonneg N)

private lemma abs_dyadic_vert_edge_le (M_y n' N : ℕ) {τ₁ τ₂ : ℕ → ℕ}
    (hτ₁_inj : Function.Injective τ₁) (hτ₁_lt : ∀ j < n', τ₁ j < 2 ^ M_y)
    (hτ₂_inj : Function.Injective τ₂) (hτ₂_lt : ∀ j < n', τ₂ j < 2 ^ M_y) :
    |∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range n',
        rectIncrement F (a, dyadicPt a b N i)
          (dyadicPt c d M_y (τ₁ j), dyadicPt c d M_y (τ₁ j + 1)) *
        rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
          (dyadicPt c d M_y (τ₂ j), dyadicPt c d M_y (τ₂ j + 1))| ≤
      (N : ℝ) * (C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ M_y) := by
  have hraw := abs_dyadic_mixed_edge_sum_le hcd hab hH hChol
    (by rw [hasFiniteTwoDimPVar_iff, twoDimEPVar_swap]; exact hF_var)
    (by rw [hasFiniteTwoDimPVar_iff, twoDimEPVar_swap]; exact hG_var)
    (fun v₁ hv1 v₂ hv2 hv u₁ hu1 u₂ hu2 hu ↦ by
      rw [rectIncrement_swap, min_comm]; exact hF_hol u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv)
    (fun v₁ hv1 v₂ hv2 hv u₁ hu1 u₂ hu2 hu ↦ by
      rw [rectIncrement_swap, min_comm]; exact hG_hol u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv)
    (N := N) hτ₁_inj hτ₁_lt hτ₂_inj hτ₂_lt
  rw [twoDimPVar_swap, twoDimPVar_swap] at hraw; rw [Finset.sum_comm]
  refine (le_of_eq <| congrArg abs <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
    fun _ _ ↦ by simp only [rectIncrement_swap]).trans (hraw.trans <| mul_le_mul_of_nonneg_left
      (mul_rpow_div_two_pow_le_max (youngConst_nonneg hChol)
        (sub_nonneg.mpr hcd) (le_max_right _ _) (by linarith) M_y) (Nat.cast_nonneg N))

private lemma abs_dyadic_diag_grid_le (M m' n' : ℕ) {σ₁ σ₂ τ₁ τ₂ : ℕ → ℕ}
    (hσ₁_inj : Function.Injective σ₁) (hσ₁_lt : ∀ i < m', σ₁ i < 2 ^ M)
    (hσ₂_inj : Function.Injective σ₂) (hσ₂_lt : ∀ i < m', σ₂ i < 2 ^ M)
    (hτ₁_inj : Function.Injective τ₁) (hτ₁_lt : ∀ j < n', τ₁ j < 2 ^ M)
    (hτ₂_inj : Function.Injective τ₂) (hτ₂_lt : ∀ j < n', τ₂ j < 2 ^ M) :
    |∑ i ∈ Finset.range m', ∑ j ∈ Finset.range n',
        rectIncrement F (dyadicPt a b M (σ₁ i), dyadicPt a b M (σ₁ i + 1))
          (dyadicPt c d M (τ₁ j), dyadicPt c d M (τ₁ j + 1)) *
        rectIncrement G (dyadicPt a b M (σ₂ i), dyadicPt a b M (σ₂ i + 1))
          (dyadicPt c d M (τ₂ j), dyadicPt c d M (τ₂ j + 1))| ≤
      C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ M :=
  (abs_sum_grid_mul_le hH hChol hF_var hG_var hF_hol hG_hol
    (div_nonneg (sub_nonneg.mpr hab) (by positivity))
    ((monotone_dyadicPt hab M).monotoneOn _) (fun i hi ↦ dyadicPt_mem_Icc hab _ hi)
    ((monotone_dyadicPt hcd M).monotoneOn _) (fun j hj ↦ dyadicPt_mem_Icc hcd _ hj)
    hσ₁_inj hσ₁_lt hσ₂_inj hσ₂_lt hτ₁_inj hτ₁_lt hτ₂_inj hτ₂_lt
    (fun _ _ _ _ ↦ (min_le_left _ _).trans_eq (dyadicPt_succ_sub a b M _))
    (fun _ _ _ _ ↦ (min_le_left _ _).trans_eq (dyadicPt_succ_sub a b M _))).trans <|
    mul_rpow_div_two_pow_le_max (youngConst_nonneg hChol)
      (sub_nonneg.mpr hab) (le_max_left _ _) (by linarith) M

/-- Explicit dyadic decay bound for the single-level refinement of `dyadicTwoDimYoungSum` under
2D $\rho$-variation ($\rho = 1/(2H)$) and rectangular $2H$-Hölder increment control ($H > 1/4$). -/
theorem abs_dyadicTwoDimYoungSum_succ_sub_le (N : ℕ) :
    |dyadicTwoDimYoungSum F G a b c d (N + 1) - dyadicTwoDimYoungSum F G a b c d N| ≤
      2 * C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) *
        ((N + 1 : ℝ) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ (N + 1)) := by
  have h2i : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
  have h21i : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only at h; omega
  have h2lt : ∀ k < 2 ^ N, 2 * k < 2 ^ (N + 1) := fun k hk ↦ by rw [pow_succ]; omega
  have h21lt : ∀ k < 2 ^ N, 2 * k + 1 < 2 ^ (N + 1) := fun k hk ↦ by rw [pow_succ]; omega
  have hT1 := abs_dyadic_horiz_edge_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    (N + 1) (2 ^ N) N h2i h2lt h21i h21lt
  have hT2 := abs_dyadic_vert_edge_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    (N + 1) (2 ^ N) N h2i h2lt h21i h21lt
  have hT3 := abs_dyadic_diag_grid_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    (N + 1) (2 ^ N) (2 ^ N) h2i h2lt h21i h21lt h2i h2lt h21i h21lt
  rw [dyadicTwoDimYoungSum_succ_sub]
  simp only [show ∀ k, 2 * k + 1 + 1 = 2 * k + 2 from fun _ ↦ rfl,
    dyadicPt_succ_two_mul, dyadicPt_succ_two_mul_add_two] at hT1 hT2 hT3 ⊢
  have hB0 : 0 ≤ C_hol ^ (2 - 1 / (2 * H)) *
      (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
      max (b - a) (d - c) ^ (4 * H - 1) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ (N + 1) :=
    mul_nonneg (mul_nonneg (youngConst_nonneg hChol)
      (Real.rpow_nonneg (le_max_of_le_left (sub_nonneg.mpr hab)) _)) (by positivity)
  refine (abs_add_three_le _ _ _).trans ?_; linarith

/-- Explicit dyadic decay bound for the discrepancy between trapezoidal/midpoint and left-point
anchored 2D dyadic Young sums at level $N$ ($H > 1/4$). -/
theorem abs_dyadicTwoDimTrapSum_sub_youngSum_le (N : ℕ) :
    |dyadicTwoDimTrapSum F G a b c d N - dyadicTwoDimYoungSum F G a b c d N| ≤
      C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) *
        ((N + 1 : ℝ) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ N) := by
  have hid := Function.injective_id (α := ℕ)
  have hA := abs_dyadic_horiz_edge_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    N (2 ^ N) N hid (fun _ h ↦ h) hid (fun _ h ↦ h)
  have hB := abs_dyadic_vert_edge_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    N (2 ^ N) N hid (fun _ h ↦ h) hid (fun _ h ↦ h)
  have hC := abs_dyadic_diag_grid_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol
    N (2 ^ N) (2 ^ N) hid (fun _ h ↦ h) hid (fun _ h ↦ h) hid (fun _ h ↦ h) hid (fun _ h ↦ h)
  have hsplit : dyadicTwoDimTrapSum F G a b c d N - dyadicTwoDimYoungSum F G a b c d N =
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (dyadicPt a b N i, dyadicPt a b N (i + 1)) (c, dyadicPt c d N j) *
        rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1))) +
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (a, dyadicPt a b N i) (dyadicPt c d N j, dyadicPt c d N (j + 1)) *
        rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1))) +
      (1 / 4 : ℝ) * (∑ i ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range (2 ^ N),
        rectIncrement F (dyadicPt a b N i, dyadicPt a b N (i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1)) *
        rectIncrement G (dyadicPt a b N i, dyadicPt a b N (i + 1))
          (dyadicPt c d N j, dyadicPt c d N (j + 1))) := by
    rw [dyadicTwoDimTrapSum_sub_youngSum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB0 : 0 ≤ C_hol ^ (2 - 1 / (2 * H)) *
      (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
      max (b - a) (d - c) ^ (4 * H - 1) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ N :=
    mul_nonneg (mul_nonneg (youngConst_nonneg hChol)
      (Real.rpow_nonneg (le_max_of_le_left (sub_nonneg.mpr hab)) _)) (by positivity)
  rw [hsplit]; refine (abs_add_three_le _ _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), id_eq] at hA hB hC ⊢
  linarith

/-- Dyadic Cauchy convergence of `dyadicTwoDimYoungSum` in the Young regime $H > 1/4$. -/
theorem cauchySeq_dyadicTwoDimYoungSum : CauchySeq (dyadicTwoDimYoungSum F G a b c d) := by
  have hr1 : (2 : ℝ) ^ (-(4 * H - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbd : ∀ N : ℕ, dist (dyadicTwoDimYoungSum F G a b c d N)
      (dyadicTwoDimYoungSum F G a b c d (N + 1)) ≤
      (2 * C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1)) *
      ((N + 1 : ℝ) * ((2 : ℝ) ^ (-(4 * H - 1))) ^ (N + 1)) := fun N ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    exact abs_dyadicTwoDimYoungSum_succ_sub_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol N
  exact cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hbd
    ((hasSum_succ_mul_pow (by positivity) hr1).summable.mul_left _))

/-- Convergence of `dyadicTwoDimYoungSum` to `dyadicTwoDimYoungIntegral` ($H > 1/4$). -/
theorem tendsto_dyadicTwoDimYoungSum :
    Tendsto (dyadicTwoDimYoungSum F G a b c d) atTop
      (𝓝 (dyadicTwoDimYoungIntegral F G a b c d)) := by
  rcases cauchySeq_tendsto_of_complete
      (cauchySeq_dyadicTwoDimYoungSum hab hcd hH hChol hF_var hG_var hF_hol hG_hol) with ⟨L, hL⟩
  rwa [dyadicTwoDimYoungIntegral_of_tendsto hL]

/-- Convergence of `dyadicTwoDimTrapSum` to `dyadicTwoDimYoungIntegral` ($H > 1/4$). -/
theorem tendsto_dyadicTwoDimTrapSum :
    Tendsto (dyadicTwoDimTrapSum F G a b c d) atTop
      (𝓝 (dyadicTwoDimYoungIntegral F G a b c d)) := by
  have hr1 : (2 : ℝ) ^ (-(4 * H - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hdiff0 : Tendsto
      (fun N ↦ dyadicTwoDimTrapSum F G a b c d N - dyadicTwoDimYoungSum F G a b c d N)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_dyadicTwoDimTrapSum_sub_youngSum_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol N)
      ((summable_succ_mul_pow (by positivity) hr1).mul_left _).tendsto_atTop_zero
  simpa only [sub_add_cancel, zero_add] using
    hdiff0.add (tendsto_dyadicTwoDimYoungSum hab hcd hH hChol hF_var hG_var hF_hol hG_hol)

/-- Uniform quantitative bound on every level-$N$ anchored 2D dyadic Young sum ($H > 1/4$). -/
theorem abs_dyadicTwoDimYoungSum_le (N : ℕ) :
    |dyadicTwoDimYoungSum F G a b c d N| ≤
      (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
        C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) := by
  let r : ℝ := (2 : ℝ) ^ (-(4 * H - 1))
  have hhs := hasSum_succ_mul_pow (r := r) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let A : ℝ := 2 * C_hol ^ (2 - 1 / (2 * H)) *
    (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
    max (b - a) (d - c) ^ (4 * H - 1)
  have hA0 : 0 ≤ A := by
    have h2 : 0 ≤ 2 * (C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d *
          twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H))) :=
      mul_nonneg (by norm_num) (youngConst_nonneg hChol)
    dsimp only [A]; rw [mul_assoc (2 : ℝ)]
    exact mul_nonneg h2 (Real.rpow_nonneg (le_max_of_le_left (sub_nonneg.mpr hab)) _)
  rw [show dyadicTwoDimYoungSum F G a b c d N = ∑ n ∈ Finset.range N,
      (dyadicTwoDimYoungSum F G a b c d (n + 1) - dyadicTwoDimYoungSum F G a b c d n) by
    rw [Finset.sum_range_sub, dyadicTwoDimYoungSum_zero, sub_zero]]
  calc _ ≤ A * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) * r ^ (n + 1)) := by
        rw [Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
          abs_dyadicTwoDimYoungSum_succ_sub_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol n)
    _ ≤ A * (r / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left
        (by rw [← hhs.tsum_eq]; exact hhs.summable.sum_le_tsum _ fun _ _ ↦ by positivity) hA0
    _ = _ := by dsimp only [A, r]; ring

/-- Quantitative estimate for `dyadicTwoDimYoungIntegral F G a b c d` in terms of 2D
$1/(2H)$-variation and rectangular $2H$-Hölder constants ($H > 1/4$). -/
theorem abs_dyadicTwoDimYoungIntegral_le :
    |dyadicTwoDimYoungIntegral F G a b c d| ≤
      (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
        C_hol ^ (2 - 1 / (2 * H)) *
        (twoDimPVar (1 / (2 * H)) F a b c d * twoDimPVar (1 / (2 * H)) G a b c d) ^ (1 / (4 * H)) *
        max (b - a) (d - c) ^ (4 * H - 1) :=
  le_of_tendsto (tendsto_dyadicTwoDimYoungSum hab hcd hH hChol hF_var hG_var hF_hol hG_hol).abs
    (Eventually.of_forall fun N ↦
      abs_dyadicTwoDimYoungSum_le hab hcd hH hChol hF_var hG_var hF_hol hG_hol N)
end DyadicConvergenceBounds

private lemma square_young_bound_of_le {F G : ℝ × ℝ → ℝ} {s t H C_var C_hol x : ℝ}
    (hst : s ≤ t) (hH : 1 / 4 < H) (hCvar : 0 ≤ C_var) (hChol : 0 ≤ C_hol)
    (hF_vbd : twoDimPVar (1 / (2 * H)) F s t s t ^ (1 / (2 * H)) ≤ C_var * (t - s))
    (hG_vbd : twoDimPVar (1 / (2 * H)) G s t s t ^ (1 / (2 * H)) ≤ C_var * (t - s))
    (hx : x ≤ (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
      C_hol ^ (2 - 1 / (2 * H)) *
      (twoDimPVar (1 / (2 * H)) F s t s t * twoDimPVar (1 / (2 * H)) G s t s t) ^ (1 / (4 * H)) *
      max (t - s) (t - s) ^ (4 * H - 1)) :
    x ≤ (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
      C_hol ^ (2 - 1 / (2 * H)) * C_var * (t - s) ^ (4 * H) := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hVF0 : 0 ≤ twoDimPVar (1 / (2 * H)) F s t s t := twoDimPVar_nonneg _ _ _ _ _ _
  have hVG0 : 0 ≤ twoDimPVar (1 / (2 * H)) G s t s t := twoDimPVar_nonneg _ _ _ _ _ _
  have hvprod : (twoDimPVar (1 / (2 * H)) F s t s t *
      twoDimPVar (1 / (2 * H)) G s t s t) ^ (1 / (4 * H)) ≤ C_var * (t - s) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hCvar hts)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hVF0 hVG0),
      show 1 / (4 * H) * (2 : ℕ) = 1 / (2 * H) by push_cast; ring, Real.mul_rpow hVF0 hVG0, sq]
    exact mul_le_mul hF_vbd hG_vbd (Real.rpow_nonneg hVG0 _) (mul_nonneg hCvar hts)
  rw [max_self] at hx
  have hpow : (t - s) * (t - s) ^ (4 * H - 1) = (t - s) ^ (4 * H) := by
    nth_rw 1 [← Real.rpow_one (t - s)]; rw [← Real.rpow_add' hts (by linarith)]; congr 1; ring
  have hpref0 : 0 ≤ (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
      C_hol ^ (2 - 1 / (2 * H)) := by positivity
  calc x ≤ (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
          C_hol ^ (2 - 1 / (2 * H)) * (C_var * (t - s)) * (t - s) ^ (4 * H - 1) :=
        hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvprod hpref0)
          (Real.rpow_nonneg hts _))
    _ = _ := by rw [← hpow]; ring

section SquareBounds
variable {F G : ℝ × ℝ → ℝ} {s t H C_var C_hol : ℝ}
variable (hst : s ≤ t) (hH : 1 / 4 < H) (hCvar : 0 ≤ C_var) (hChol : 0 ≤ C_hol)
variable (hF_var : HasFiniteTwoDimPVar (1 / (2 * H)) F s t s t)
variable (hG_var : HasFiniteTwoDimPVar (1 / (2 * H)) G s t s t)
variable (hF_vbd : twoDimPVar (1 / (2 * H)) F s t s t ^ (1 / (2 * H)) ≤ C_var * (t - s))
variable (hG_vbd : twoDimPVar (1 / (2 * H)) G s t s t ^ (1 / (2 * H)) ≤ C_var * (t - s))
variable (hF_hol : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
    ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
    |rectIncrement F (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
variable (hG_hol : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
    ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
    |rectIncrement G (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
include hst hH hCvar hChol hF_var hG_var hF_vbd hG_vbd hF_hol hG_hol

/-- Quantitative $(t - s)^{4H}$ estimate on squares $[s, t]^2$ for $H > 1/4$ (in particular
$H \in (1/4, 1/2]$), with explicit constant depending only on
$H, C_{\mathrm{var}}, C_{\mathrm{hol}}$. -/
theorem abs_dyadicTwoDimYoungIntegral_square_le :
    |dyadicTwoDimYoungIntegral F G s t s t| ≤
      (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
        C_hol ^ (2 - 1 / (2 * H)) * C_var * (t - s) ^ (4 * H) :=
  square_young_bound_of_le hst hH hCvar hChol hF_vbd hG_vbd
    (abs_dyadicTwoDimYoungIntegral_le hst hst hH hChol hF_var hG_var hF_hol hG_hol)

/-- Quantitative four-term bound for `dyadicTwoDimFullSum F G s t N`: under 2D $1/(2H)$-variation,
rectangular $2H$-Hölder control, and boundary-slice $2H$-Hölder bounds on $u \mapsto F(u, s)$ and
$v \mapsto F(s, v)$, yields $K_1 (t - s)^{4H} + |F(s, s)| \cdot |G\binom{s, t}{s, t}|$. -/
theorem abs_dyadicTwoDimFullSum_le {C_bdy : ℝ} (hCbdy : 0 ≤ C_bdy)
    (hF_bdy1 : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      |F (u₂, s) - F (u₁, s)| ≤ C_bdy * (u₂ - u₁) ^ (2 * H))
    (hF_bdy2 : ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |F (s, v₂) - F (s, v₁)| ≤ C_bdy * (v₂ - v₁) ^ (2 * H))
    (N : ℕ) :
    |dyadicTwoDimFullSum F G s t N| ≤
      ((2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
          C_hol ^ (2 - 1 / (2 * H)) * C_var +
        2 * C_bdy * C_hol * ((2 : ℝ) ^ (-(4 * H)) / (1 - (2 : ℝ) ^ (1 - 4 * H)))) *
        (t - s) ^ (4 * H) +
      |F (s, s)| * |rectIncrement G (s, t) (s, t)| := by
  have hI := square_young_bound_of_le hst hH hCvar hChol hF_vbd hG_vbd
    (abs_dyadicTwoDimYoungSum_le hst hst hH hChol hF_var hG_var hF_hol hG_hol N)
  have hG1 : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      |(G (u₂, t) - G (u₂, s)) - (G (u₁, t) - G (u₁, s))| ≤ C_hol * (u₂ - u₁) ^ (2 * H) :=
    fun u₁ hu1 u₂ hu2 hu ↦ by
      have h := hG_hol u₁ hu1 u₂ hu2 hu s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
      rw [min_eq_left (sub_le_sub hu2.2 hu1.1), rectIncrement_apply] at h; convert h using 2; ring
  have hG2 : ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |(G (t, v₂) - G (s, v₂)) - (G (t, v₁) - G (s, v₁))| ≤ C_hol * (v₂ - v₁) ^ (2 * H) :=
    fun v₁ hv1 v₂ hv2 hv ↦ by
      have h := hG_hol s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst v₁ hv1 v₂ hv2 hv
      rw [min_eq_right (sub_le_sub hv2.2 hv1.1), rectIncrement_apply] at h; convert h using 2; ring
  have hII := abs_sum_dyadic_1d_left_le hst hH hCbdy hChol hF_bdy1 hG1 N
  have hIII := abs_sum_dyadic_1d_left_le hst hH hCbdy hChol hF_bdy2 hG2 N
  have hII' : (∑ i ∈ Finset.range (2 ^ N), (F (dyadicPt s t N i, s) - F (s, s)) *
      rectIncrement G (dyadicPt s t N i, dyadicPt s t N (i + 1)) (s, t)) =
      ∑ i ∈ Finset.range (2 ^ N), (F (dyadicPt s t N i, s) - F (s, s)) *
        ((G (dyadicPt s t N (i + 1), t) - G (dyadicPt s t N (i + 1), s)) -
          (G (dyadicPt s t N i, t) - G (dyadicPt s t N i, s))) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [rectIncrement_apply]; ring
  have hIII' : (∑ j ∈ Finset.range (2 ^ N), (F (s, dyadicPt s t N j) - F (s, s)) *
      rectIncrement G (s, t) (dyadicPt s t N j, dyadicPt s t N (j + 1))) =
      ∑ j ∈ Finset.range (2 ^ N), (F (s, dyadicPt s t N j) - F (s, s)) *
        ((G (t, dyadicPt s t N (j + 1)) - G (s, dyadicPt s t N (j + 1))) -
          (G (t, dyadicPt s t N j) - G (s, dyadicPt s t N j))) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [rectIncrement_apply]; ring
  rw [dyadicTwoDimFullSum_decomp, hII', hIII']
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_three_le _ _ _) _)).trans ?_
  rw [abs_mul]; linarith
end SquareBounds
end DyadicRefinementAndConvergence

/-! ### Concrete positive and negative sharpness benchmarks -/

section Benchmarks

/-- Exact factorization of `dyadicTwoDimYoungSum` for separable maps. -/
theorem dyadicTwoDimYoungSum_factorized (f₁ f₂ g₁ g₂ : ℝ → ℝ) (a b c d : ℝ) (N : ℕ) :
    dyadicTwoDimYoungSum (fun xy ↦ f₁ xy.1 * f₂ xy.2) (fun xy ↦ g₁ xy.1 * g₂ xy.2) a b c d N =
      (∑ i ∈ Finset.range (2 ^ N),
        (f₁ (dyadicPt a b N i) - f₁ a) * (g₁ (dyadicPt a b N (i + 1)) - g₁ (dyadicPt a b N i))) *
      (∑ j ∈ Finset.range (2 ^ N), (f₂ (dyadicPt c d N j) - f₂ c) *
        (g₂ (dyadicPt c d N (j + 1)) - g₂ (dyadicPt c d N j))) := by
  rw [dyadicTwoDimYoungSum_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [rectIncrement_mul]; ring

/-- Positive benchmark: separable maps with convergent 1D dyadic sums have integral $L_1 L_2$. -/
theorem dyadicTwoDimYoungIntegral_factorized {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b c d L₁ L₂ : ℝ}
    (h₁ : Tendsto (fun N ↦ ∑ i ∈ Finset.range (2 ^ N),
        (f₁ (dyadicPt a b N i) - f₁ a) * (g₁ (dyadicPt a b N (i + 1)) - g₁ (dyadicPt a b N i)))
      atTop (𝓝 L₁))
    (h₂ : Tendsto (fun N ↦ ∑ j ∈ Finset.range (2 ^ N),
        (f₂ (dyadicPt c d N j) - f₂ c) * (g₂ (dyadicPt c d N (j + 1)) - g₂ (dyadicPt c d N j)))
      atTop (𝓝 L₂)) :
    dyadicTwoDimYoungIntegral (fun xy ↦ f₁ xy.1 * f₂ xy.2)
      (fun xy ↦ g₁ xy.1 * g₂ xy.2) a b c d = L₁ * L₂ :=
  dyadicTwoDimYoungIntegral_of_tendsto <| by
    simpa only [← dyadicTwoDimYoungSum_factorized f₁ f₂ g₁ g₂ a b c d] using h₁.mul h₂

private lemma tendsto_dyadic_1d_id_mul_id (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (2 ^ N),
      (dyadicPt u v N i - u) * (dyadicPt u v N (i + 1) - dyadicPt u v N i))
      atTop (𝓝 ((v - u) ^ 2 / 2)) := by
  have hsum : ∀ N : ℕ, (∑ i ∈ Finset.range (2 ^ N),
      (dyadicPt u v N i - u) * (dyadicPt u v N (i + 1) - dyadicPt u v N i)) =
      (v - u) ^ 2 / 2 - ((v - u) ^ 2 / 2) * ((1 / 2 : ℝ) ^ N) := fun N ↦ by
    have hterm : ∀ i : ℕ, (dyadicPt u v N i - u) * (dyadicPt u v N (i + 1) - dyadicPt u v N i) =
        ((v - u) / (2 : ℝ) ^ N) ^ 2 * (i : ℝ) := fun _ ↦ by
      rw [dyadicPt_succ_sub, dyadicPt_def]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have htri : (∑ i ∈ Finset.range (2 ^ N), (i : ℝ)) =
        ((2 : ℝ) ^ N * ((2 : ℝ) ^ N - 1)) / 2 := by
      have hcast : ((2 * ∑ i ∈ Finset.range (2 ^ N), i : ℕ) : ℝ) =
          ((2 ^ N * (2 ^ N - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (by simpa only [mul_comm] using Finset.sum_range_id_mul_two (2 ^ N))
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow] at hcast
      push_cast at hcast; linarith
    rw [htri, one_div_pow]; have h2 : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero; field_simp
  simp_rw [hsum]
  simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))

/-- Closed-form positive benchmark: on $[a, b] \times [c, d]$, $(x, y) \mapsto x y$ integrated
against itself equals $\frac{(b - a)^2}{2} \cdot \frac{(d - c)^2}{2}$. -/
theorem dyadicTwoDimYoungIntegral_mul_coord (a b c d : ℝ) :
    dyadicTwoDimYoungIntegral (fun xy ↦ xy.1 * xy.2) (fun xy ↦ xy.1 * xy.2) a b c d =
      ((b - a) ^ 2 / 2) * ((d - c) ^ 2 / 2) :=
  dyadicTwoDimYoungIntegral_factorized (f₁ := id) (f₂ := id) (g₁ := id) (g₂ := id)
    (tendsto_dyadic_1d_id_mul_id a b) (tendsto_dyadic_1d_id_mul_id c d)

/-- Exact 2D $p$-variation evaluation for $(x, y) \mapsto x y$ on $[a, b] \times [c, d]$
($1 \le p$, $a \le b$, $c \le d$): equals $(b - a)(d - c)$. -/
theorem twoDimPVar_mul_coord {p : ℝ} (hp : 1 ≤ p) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    twoDimPVar p (fun xy ↦ xy.1 * xy.2) a b c d = (b - a) * (d - c) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab; have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hle_e : twoDimEPVar p (fun xy ↦ xy.1 * xy.2) a b c d ≤
      ENNReal.ofReal (((b - a) * (d - c)) ^ p) :=
    (twoDimEPVar_mul_le hp0.le id id a b c d).trans_eq <| by
      rw [ePVariationOn_id_Icc hp hab, ePVariationOn_id_Icc hp hcd,
        ENNReal.ofReal_rpow_of_nonneg hba hp0.le, ENNReal.ofReal_rpow_of_nonneg hdc hp0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hba p), Real.mul_rpow hba hdc]
  refine le_antisymm ?_ ?_
  · have htoReal : (twoDimEPVar p (fun xy ↦ xy.1 * xy.2) a b c d).toReal ≤
        ((b - a) * (d - c)) ^ p := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e).trans_eq
          (ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg hba hdc) p))
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp0.le)).trans_eq
      (by rw [← Real.rpow_mul (mul_nonneg hba hdc), mul_one_div_cancel hp0.ne', Real.rpow_one])
  · have hrect := norm_rectIncrement_le_twoDimPVar hp0
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_e) (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hcd
    rw [show rectIncrement (fun xy : ℝ × ℝ ↦ xy.1 * xy.2) (a, b) (c, d) = (b - a) * (d - c) by
      simp only [rectIncrement_apply]; ring, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hba hdc)] at hrect; exact hrect

/-- Negative sharpness benchmark: on $[a, b]^2$ ($a < b$), $R(x, y) = -\sqrt{|x - y|}$ fails to
have finite 2D $p$-variation for every $0 < p < 2$ (in particular $p = 1$). -/
theorem not_hasFiniteTwoDimPVar_neg_sqrt_abs {a b p : ℝ} (hab : a < b) (hp0 : 0 < p) (hp2 : p < 2) :
    ¬ HasFiniteTwoDimPVar p (fun xy : ℝ × ℝ ↦ -Real.sqrt |xy.1 - xy.2|) a b a b := by
  intro hfin
  let R : ℝ × ℝ → ℝ := fun xy ↦ -Real.sqrt |xy.1 - xy.2|; let h : ℝ := b - a
  have hh : 0 < h := sub_pos.mpr hab
  have hdiag : ∀ m : ℕ, 0 < m →
      (m : ℝ) ^ (1 - p / 2) * (2 * Real.sqrt h) ^ p ≤ twoDimPVar p R a b a b ^ p := fun m hm ↦ by
    let u : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (h / m); have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hu_mono : MonotoneOn u (Iic m) := fun _ _ _ _ hij ↦
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)) a
    have hu_mem : ∀ i ≤ m, u i ∈ Icc a b := fun i hi ↦ ⟨le_add_of_nonneg_right (by positivity), by
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (show 0 ≤ h / m by positivity)
      rw [mul_div_cancel₀ _ hm0.ne'] at h1; dsimp only [u, h] at h1 ⊢; linarith⟩
    have hdiag_le : (∑ i ∈ Finset.range m,
          |rectIncrement R (u i, u (i + 1)) (u i, u (i + 1))| ^ p) ≤
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          ‖rectIncrement R (u i, u (i + 1)) (u j, u (j + 1))‖ ^ p :=
      Finset.sum_le_sum fun i hi ↦ by
        simpa only [Real.norm_eq_abs] using Finset.single_le_sum
          (f := fun j ↦ ‖rectIncrement R (u i, u (i + 1)) (u j, u (j + 1))‖ ^ p)
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hi
    have hdiag_val : ∀ i : ℕ,
        |rectIncrement R (u i, u (i + 1)) (u i, u (i + 1))| = 2 * Real.sqrt (h / m) := fun i ↦ by
      have hstep : u (i + 1) - u i = h / m := by
        dsimp only [u]; rw [Nat.cast_add, Nat.cast_one]; ring
      rw [rectIncrement_apply]; dsimp only [R]
      rw [sub_self, sub_self, abs_zero, Real.sqrt_zero, hstep,
        show u i - u (i + 1) = -(h / m) by linarith, abs_neg,
        abs_of_nonneg (div_nonneg hh.le hm0.le),
        show -0 - -Real.sqrt (h / m) - -Real.sqrt (h / m) + -0 = 2 * Real.sqrt (h / m) by ring,
        abs_of_nonneg (by positivity)]
    have hlhs : (∑ i ∈ Finset.range m, |rectIncrement R (u i, u (i + 1)) (u i, u (i + 1))| ^ p) =
        (m : ℝ) ^ (1 - p / 2) * (2 * Real.sqrt h) ^ p := by
      simp_rw [hdiag_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Real.sqrt_div hh.le, ← mul_div_assoc, Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow (m : ℝ), ← Real.rpow_mul hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le]
      nth_rw 1 [← Real.rpow_one (m : ℝ)]
      calc _ = ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 2 * p))) * (2 * Real.sqrt h) ^ p := by ring
        _ = (m : ℝ) ^ (1 - p / 2) * (2 * Real.sqrt h) ^ p := by
            rw [← Real.rpow_add hm0]; congr 2; ring
    exact hlhs ▸ hdiag_le.trans
      (hfin.sum_norm_rectIncrement_rpow_le hp0 hu_mono hu_mem hu_mono hu_mem)
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - p / 2) * (2 * Real.sqrt h) ^ p) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - p / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity : 0 < (2 * Real.sqrt h) ^ p)
  rcases (Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp htend (twoDimPVar p R a b a b ^ p + 1))) with ⟨M, hM⟩
  linarith [hdiag (M + 1) (Nat.succ_pos M), hM (M + 1) (Nat.le_succ M)]

/-- Concrete critical witness: there exists a continuous function on $\mathbb{R} \times \mathbb{R}$
whose 2D $1$-variation on $[0, 1]^2$ is infinite. -/
theorem exists_continuous_not_hasFiniteTwoDimPVar_one :
    ∃ R : ℝ × ℝ → ℝ, Continuous R ∧ ¬ HasFiniteTwoDimPVar 1 R 0 1 0 1 :=
  ⟨fun xy ↦ -Real.sqrt |xy.1 - xy.2|, (continuous_fst.sub continuous_snd).abs.sqrt.neg,
    not_hasFiniteTwoDimPVar_neg_sqrt_abs zero_lt_one zero_lt_one one_lt_two⟩
end Benchmarks
end RoughPath
