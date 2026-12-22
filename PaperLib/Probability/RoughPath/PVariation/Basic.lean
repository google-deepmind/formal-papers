module

public import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
public import PaperLib.Probability.RoughPath.Coboundary

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Two-Parameter $p$-Variation and Bilinear Product Rules

This module develops two-parameter $p$-variation for maps $R : \mathbb{R} \times \mathbb{R} \to E$
over compact intervals $[a, b]$—including extended variation `twoParamEPVar`, finiteness
`HasFiniteTwoParamPVar`, the real seminorm `twoParamPVar`, exact identification with
`pVariationSeminorm` on chordal increments, Minkowski subadditivity, exponent monotonicity,
oscillation interpolation, and pointwise dominance—together with a bilinear product rule for
$1$-parameter $p$-variation ($1 \le p$).

## Main declarations

- `RoughPath.twoParamEPVar`, `RoughPath.HasFiniteTwoParamPVar`, `RoughPath.twoParamPVar`: extended
  and real two-parameter $p$-variation on $[a, b]$ with full structural, algebraic, monotonicity,
  and oscillation-interpolation API (`RoughPath.twoParamPVar_chordalIncrement`,
  `RoughPath.twoParamPVar_le_of_norm_le`, `RoughPath.twoParamPVar_le_of_le`).
- `RoughPath.hasFinitePVariationOn_bilinear`, `RoughPath.pVariationSeminorm_bilinear_le`: product
  rule for $1$-parameter $p$-variation ($1 \le p$) under continuous bilinear pairings.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### Two-parameter $p$-variation on compact intervals -/

section TwoParamPVar

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended two-parameter $p$-variation of $R : \mathbb{R} \times \mathbb{R} \to E$ on
$[a, b]$, defined as the supremum in $\mathbb{R}_{\ge 0}^\infty$ of
$\sum_{i=0}^{n-1} \|R(u_i, u_{i+1})\|_e^p$ over finite monotone chains
$u : \mathbb{N} \to \mathbb{R}$ on $\{0, \dots, n\}$ valued in $[a, b]$. -/
noncomputable def twoParamEPVar (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ q : (n : ℕ) × { u : ℕ → ℝ // MonotoneOn u (Iic n) ∧ ∀ i ≤ n, u i ∈ Icc a b },
    ∑ i ∈ Finset.range q.1, ‖R (q.2.val i, q.2.val (i + 1))‖ₑ ^ p

/-- Explicit equational unfolding of `RoughPath.twoParamEPVar`. -/
theorem twoParamEPVar_def (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamEPVar p R a b =
      ⨆ q : (n : ℕ) × { u : ℕ → ℝ // MonotoneOn u (Iic n) ∧ ∀ i ≤ n, u i ∈ Icc a b },
        ∑ i ∈ Finset.range q.1, ‖R (q.2.val i, q.2.val (i + 1))‖ₑ ^ p := rfl

/-- A two-parameter map $R : \mathbb{R} \times \mathbb{R} \to E$ has finite $p$-variation on
$[a, b]$ if `twoParamEPVar p R a b ≠ ⊤`. -/
def HasFiniteTwoParamPVar (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) : Prop :=
  twoParamEPVar p R a b ≠ ⊤

/-- Explicit equational unfolding of `RoughPath.HasFiniteTwoParamPVar`. -/
theorem hasFiniteTwoParamPVar_def (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) :
    HasFiniteTwoParamPVar p R a b = (twoParamEPVar p R a b ≠ ⊤) := rfl

@[simp, grind =]
theorem hasFiniteTwoParamPVar_iff {p : ℝ} {R : ℝ × ℝ → E} {a b : ℝ} :
    HasFiniteTwoParamPVar p R a b ↔ twoParamEPVar p R a b ≠ ⊤ := Iff.rfl

/-- Real two-parameter $p$-variation seminorm
$\|R\|_{p\text{-var};[a, b]} = (\mathrm{twoParamEPVar}\ p\ R\ a\ b).\mathrm{toReal}^{1/p}$. -/
noncomputable def twoParamPVar (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) : ℝ :=
  (twoParamEPVar p R a b).toReal ^ (1 / p)

/-- Explicit equational unfolding of `RoughPath.twoParamPVar`. -/
theorem twoParamPVar_def (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamPVar p R a b = (twoParamEPVar p R a b).toReal ^ (1 / p) := rfl

/-- Nonnegativity of `RoughPath.twoParamPVar`. -/
theorem twoParamPVar_nonneg (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) :
    0 ≤ twoParamPVar p R a b :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- For $0 < p$, `twoParamPVar p R a b ^ p = (twoParamEPVar p R a b).toReal`. -/
theorem twoParamPVar_rpow {p : ℝ} (hp : 0 < p) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamPVar p R a b ^ p = (twoParamEPVar p R a b).toReal := by
  rw [twoParamPVar_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- For $0 < p$ and finite two-parameter $p$-variation, `ofReal (twoParamPVar ^ p)` recovers
`twoParamEPVar`. -/
theorem ofReal_twoParamPVar_rpow {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) :
    ENNReal.ofReal (twoParamPVar p R a b ^ p) = twoParamEPVar p R a b := by
  rw [twoParamPVar_rpow hp, ENNReal.ofReal_toReal hR]

/-- For $0 < p$ and finite two-parameter $p$-variation, `ofReal (twoParamPVar)` equals
`twoParamEPVar ^ (1 / p)`. -/
theorem ofReal_twoParamPVar {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) :
    ENNReal.ofReal (twoParamPVar p R a b) = twoParamEPVar p R a b ^ (1 / p) := by
  rw [twoParamPVar_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hR]

/-- Conversion of finite chain sums of extended norms to `ENNReal.ofReal` of real norm sums. -/
theorem sum_enorm_rpow_eq_ofReal {p : ℝ} (hp : 0 ≤ p) (R : ℝ × ℝ → E) (n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ p) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-- Any finite monotone chain in $[a, b]$ bounds `twoParamEPVar p R a b` from below. -/
theorem sum_enorm_rpow_le_twoParamEPVar {p : ℝ} {R : ℝ × ℝ → E} {a b : ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ Icc a b) :
    (∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ p) ≤ twoParamEPVar p R a b :=
  le_iSup_of_le ⟨n, u, hu, hus⟩ le_rfl

/-- Upper-bound characterization of `twoParamEPVar p R a b ≤ B`. -/
theorem twoParamEPVar_le_iff {p : ℝ} {R : ℝ × ℝ → E} {a b : ℝ} {B : ℝ≥0∞} :
    twoParamEPVar p R a b ≤ B ↔ ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) →
      (∀ i ≤ n, u i ∈ Icc a b) → ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ p ≤ B :=
  ⟨fun h _ _ hu hus ↦ (sum_enorm_rpow_le_twoParamEPVar hu hus).trans h, fun h ↦ by
    rw [twoParamEPVar_def]; exact iSup_le fun ⟨n, u, hu, hus⟩ ↦ h n u hu hus⟩

/-- For $0 < p$ and finite two-parameter $p$-variation, real chain sums are bounded by
`twoParamPVar p R a b ^ p`. -/
theorem HasFiniteTwoParamPVar.sum_norm_rpow_le {p : ℝ} {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) (hp : 0 < p) {n : ℕ} {u : ℕ → ℝ}
    (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ Icc a b) :
    ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p ≤ twoParamPVar p R a b ^ p := by
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (twoParamPVar_nonneg p R a b) p),
    ofReal_twoParamPVar_rpow hp hR, ← sum_enorm_rpow_eq_ofReal hp.le]
  exact sum_enorm_rpow_le_twoParamEPVar hu hus

/-- Uniformly bounded real $p$-variation chain sums imply `HasFiniteTwoParamPVar p R a b`. -/
theorem hasFiniteTwoParamPVar_of_sum_norm_rpow_le {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b C : ℝ}
    (hC : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc a b) →
      ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p ≤ C) :
    HasFiniteTwoParamPVar p R a b :=
  ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top <|
    twoParamEPVar_le_iff.mpr fun n u hu hus ↦
      sum_enorm_rpow_eq_ofReal hp.le R n u ▸ ENNReal.ofReal_le_ofReal (hC n u hu hus)

/-- Uniform bound $B^p$ ($0 < p$, $0 \le B$) on monotone chains gives `twoParamPVar p R a b ≤ B`. -/
theorem twoParamPVar_le_of_sum_norm_rpow_le {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b B : ℝ}
    (hB : 0 ≤ B) (h : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc a b) →
      ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p ≤ B ^ p) :
    twoParamPVar p R a b ≤ B := by
  have hle : twoParamEPVar p R a b ≤ ENNReal.ofReal (B ^ p) :=
    twoParamEPVar_le_iff.mpr fun n u hu hus ↦
      sum_enorm_rpow_eq_ofReal hp.le R n u ▸ ENNReal.ofReal_le_ofReal (h n u hu hus)
  have htoReal : (twoParamEPVar p R a b).toReal ≤ B ^ p := by
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hB p)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)).trans_eq
    (by rw [← Real.rpow_mul hB, mul_one_div_cancel hp.ne', Real.rpow_one])

/-- Upper-bound characterization of `twoParamPVar p R a b ≤ B` ($0 < p$, $0 \le B$, finite
$p$-variation) via finite monotone chains in $[a, b]$. -/
theorem twoParamPVar_le_iff {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) {B : ℝ} (hB : 0 ≤ B) :
    twoParamPVar p R a b ≤ B ↔ ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) →
      (∀ i ≤ n, u i ∈ Icc a b) → ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p ≤ B ^ p :=
  ⟨fun h _ _ hu hus ↦ (hR.sum_norm_rpow_le hp hu hus).trans
    (Real.rpow_le_rpow (twoParamPVar_nonneg p R a b) h hp.le),
    twoParamPVar_le_of_sum_norm_rpow_le hp hB⟩

/-- Two-point lower bound: for $u \le v$ in $[a, b]$, `‖R (u, v)‖ₑ ^ p ≤ twoParamEPVar p R a b`. -/
theorem enorm_rpow_le_twoParamEPVar {p : ℝ} {R : ℝ × ℝ → E} {a b u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    ‖R (u, v)‖ₑ ^ p ≤ twoParamEPVar p R a b := by
  let w : ℕ → ℝ := fun n ↦ if n = 0 then u else v
  have hw : MonotoneOn w (Iic 1) := by
    intro i hi j hj hij
    rw [mem_Iic] at hi hj
    rcases i with _ | _ <;> rcases j with _ | _ <;> simp [w, huv] at hij ⊢
  have hws : ∀ i ≤ 1, w i ∈ Icc a b := fun i _ ↦ by by_cases hi : i = 0 <;> simp [w, hi, hu, hv]
  simpa only [Finset.sum_range_one, w, zero_add, one_ne_zero, ↓reduceIte] using
    sum_enorm_rpow_le_twoParamEPVar (p := p) (R := R) (n := 1) hw hws

/-- Pointwise bound ($0 < p$): for $u \le v$ in $[a, b]$, `‖R (u, v)‖ ≤ twoParamPVar p R a b`. -/
theorem norm_le_twoParamPVar {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b u v : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    ‖R (u, v)‖ ≤ twoParamPVar p R a b := by
  have hpow := ENNReal.rpow_le_rpow (enorm_rpow_le_twoParamEPVar (p := p) (R := R) hu hv huv)
    (one_div_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ofReal_twoParamPVar hp hR, ← ofReal_norm] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (twoParamPVar_nonneg p R a b)).mp hpow

/-- The extended two-parameter $p$-variation of the zero map vanishes for $0 < p$. -/
@[simp, grind =]
theorem twoParamEPVar_zero {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    twoParamEPVar p (0 : ℝ × ℝ → E) a b = 0 :=
  nonpos_iff_eq_zero.mp <| twoParamEPVar_le_iff.mpr fun _ _ _ _ ↦ by
    simp [ENNReal.zero_rpow_of_pos hp]

/-- The real two-parameter $p$-variation of the zero map vanishes for $0 < p$. -/
@[simp, grind =]
theorem twoParamPVar_zero {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    twoParamPVar p (0 : ℝ × ℝ → E) a b = 0 := by
  rw [twoParamPVar_def, twoParamEPVar_zero hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- When $R(t, t) = 0$ and $0 < p$, `twoParamEPVar p R t t = 0`. -/
theorem twoParamEPVar_self {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {t : ℝ} (hdiag : R (t, t) = 0) :
    twoParamEPVar p R t t = 0 :=
  nonpos_iff_eq_zero.mp <| twoParamEPVar_le_iff.mpr fun n u _ hus ↦ by
    refine le_of_eq (Finset.sum_eq_zero fun i hi ↦ ?_)
    have hi' : i < n := Finset.mem_range.mp hi
    have h1 : u i = t := le_antisymm (hus i hi'.le).2 (hus i hi'.le).1
    have h2 : u (i + 1) = t := le_antisymm (hus (i + 1) hi').2 (hus (i + 1) hi').1
    rw [h1, h2, hdiag, eNorm_zero, ENNReal.zero_rpow_of_pos hp]

/-- When $R(t, t) = 0$ and $0 < p$, `twoParamPVar p R t t = 0`. -/
theorem twoParamPVar_self {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {t : ℝ} (hdiag : R (t, t) = 0) :
    twoParamPVar p R t t = 0 := by
  rw [twoParamPVar_def, twoParamEPVar_self hp hdiag, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Interval monotonicity of `twoParamEPVar` for $[a', b'] \subseteq [a, b]$. -/
theorem twoParamEPVar_mono_Icc {p : ℝ} (R : ℝ × ℝ → E) {a a' b' b : ℝ}
    (haa' : a ≤ a') (hb'b : b' ≤ b) :
    twoParamEPVar p R a' b' ≤ twoParamEPVar p R a b :=
  twoParamEPVar_le_iff.mpr fun _ _ hu hus ↦
    sum_enorm_rpow_le_twoParamEPVar hu fun i hi ↦ Icc_subset_Icc haa' hb'b (hus i hi)

/-- Interval monotonicity of `HasFiniteTwoParamPVar` for $[a', b'] \subseteq [a, b]$. -/
theorem HasFiniteTwoParamPVar.mono_Icc {p : ℝ} {R : ℝ × ℝ → E} {a a' b' b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) (haa' : a ≤ a') (hb'b : b' ≤ b) :
    HasFiniteTwoParamPVar p R a' b' :=
  ne_top_of_le_ne_top hR (twoParamEPVar_mono_Icc R haa' hb'b)

/-- Interval monotonicity of `twoParamPVar` ($0 < p$, $[a', b'] \subseteq [a, b]$). -/
theorem twoParamPVar_mono_Icc {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a a' b' b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) (haa' : a ≤ a') (hb'b : b' ≤ b) :
    twoParamPVar p R a' b' ≤ twoParamPVar p R a b :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hR (twoParamEPVar_mono_Icc R haa' hb'b))
    (one_div_nonneg.mpr hp.le)

/-- Superadditivity of `twoParamEPVar` across adjacent intervals $[a, c]$ and $[c, b]$
($a \le c \le b$). -/
theorem twoParamEPVar_Icc_add_Icc_le {p : ℝ} (R : ℝ × ℝ → E) {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    twoParamEPVar p R a c + twoParamEPVar p R c b ≤ twoParamEPVar p R a b := by
  have hne1 : Nonempty ((n : ℕ) × { u : ℕ → ℝ // MonotoneOn u (Iic n) ∧ ∀ i ≤ n, u i ∈ Icc a c }) :=
    ⟨⟨0, fun _ ↦ a, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ left_mem_Icc.mpr hac⟩⟩
  have hne2 : Nonempty ((n : ℕ) × { u : ℕ → ℝ // MonotoneOn u (Iic n) ∧ ∀ i ≤ n, u i ∈ Icc c b }) :=
    ⟨⟨0, fun _ ↦ c, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ left_mem_Icc.mpr hcb⟩⟩
  rw [twoParamEPVar_def p R a c, twoParamEPVar_def p R c b]
  refine ENNReal.iSup_add_iSup_le fun ⟨n, ⟨u, hu, hus⟩⟩ ⟨m, ⟨v, hv, hvs⟩⟩ ↦ ?_
  let w : ℕ → ℝ := fun i ↦ if i ≤ n then u i else v (i - (n + 1))
  have hw_mono : MonotoneOn w (Iic (n + 1 + m)) := by
    intro i hi j hj hij
    rw [mem_Iic] at hi hj
    dsimp only [w]
    split_ifs with hin hjn hjn
    · exact hu (mem_Iic.mpr hin) (mem_Iic.mpr hjn) hij
    · exact (hus i hin).2.trans (hvs (j - (n + 1)) (by omega)).1
    · omega
    · exact hv (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
  have hw_mem : ∀ i ≤ n + 1 + m, w i ∈ Icc a b := fun i hi ↦ by
    dsimp only [w]
    split_ifs with hin
    · exact Icc_subset_Icc_right hcb (hus i hin)
    · exact Icc_subset_Icc_left hac (hvs (i - (n + 1)) (by omega))
  calc (∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ p) +
        ∑ i ∈ Finset.range m, ‖R (v i, v (i + 1))‖ₑ ^ p
      = (∑ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ₑ ^ p) +
        ∑ i ∈ Finset.range m, ‖R (w (n + 1 + i), w (n + 1 + i + 1))‖ₑ ^ p := by
        congr 1
        · exact Finset.sum_congr rfl fun i hi ↦ by
            have hi' : i < n := Finset.mem_range.mp hi
            simp [w, hi'.le, Nat.succ_le_of_lt hi']
        · exact Finset.sum_congr rfl fun i _ ↦ by
            have h1 : ¬ (n + 1 + i ≤ n) := by omega
            have h2 : ¬ (n + 1 + i + 1 ≤ n) := by omega
            simp [w, h1, h2, show n + 1 + i + 1 - (n + 1) = i + 1 by omega]
    _ = (∑ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ₑ ^ p) +
        ∑ i ∈ Finset.Ico (n + 1) (n + 1 + m), ‖R (w i, w (i + 1))‖ₑ ^ p := by
        congr 1; rw [Finset.range_eq_Ico]
        convert Finset.sum_Ico_add (fun i : ℕ ↦ ‖R (w i, w (i + 1))‖ₑ ^ p) 0 m (n + 1) using 3 <;>
          abel
    _ ≤ ∑ i ∈ Finset.range (n + 1 + m), ‖R (w i, w (i + 1))‖ₑ ^ p := by
        rw [← Finset.sum_union]
        · refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
          rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi
          rw [Finset.mem_range]; omega
        · exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
            rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
    _ ≤ twoParamEPVar p R a b := sum_enorm_rpow_le_twoParamEPVar hw_mono hw_mem

/-- Adjacent-interval superadditivity of `twoParamPVar ^ p` ($0 < p$, $a \le c \le b$). -/
theorem twoParamPVar_rpow_add_le {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hR : HasFiniteTwoParamPVar p R a b) :
    twoParamPVar p R a c ^ p + twoParamPVar p R c b ^ p ≤ twoParamPVar p R a b ^ p := by
  have h1 : HasFiniteTwoParamPVar p R a c := hR.mono_Icc le_rfl hcb
  have h2 : HasFiniteTwoParamPVar p R c b := hR.mono_Icc hac le_rfl
  rw [twoParamPVar_rpow hp, twoParamPVar_rpow hp, twoParamPVar_rpow hp,
    ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono hR (twoParamEPVar_Icc_add_Icc_le R hac hcb)

/-- Extended two-parameter $p$-variation of a chordal increment $\delta_1 f$ equals
`ePVariationOn p f (Set.Icc a b)`. -/
@[simp, grind =]
theorem twoParamEPVar_chordalIncrement (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    twoParamEPVar p (chordalIncrement f) a b = ePVariationOn p f (Icc a b) := by
  refine le_antisymm ?_ ?_
  · refine twoParamEPVar_le_iff.mpr fun n u hu hus ↦ ?_
    simpa only [chordalIncrement_apply, eDist_eq_eNorm_sub] using
      ePVariationOn.sum_le_of_monotoneOn_Iic (p := p) (f := f) hu hus
  · refine ePVariationOn_le_iff.mpr fun n u hu hus ↦ ?_
    simpa only [chordalIncrement_apply, eDist_eq_eNorm_sub] using
      sum_enorm_rpow_le_twoParamEPVar (p := p) (R := chordalIncrement f) hu hus

/-- Finiteness of two-parameter $p$-variation of a chordal increment $\delta_1 f$ is equivalent to
`HasFinitePVariationOn p f (Set.Icc a b)`. -/
@[grind =]
theorem hasFiniteTwoParamPVar_chordalIncrement_iff (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    HasFiniteTwoParamPVar p (chordalIncrement f) a b ↔ HasFinitePVariationOn p f (Icc a b) := by
  rw [hasFiniteTwoParamPVar_iff, hasFinitePVariationOn_iff, twoParamEPVar_chordalIncrement]

/-- Real two-parameter $p$-variation of a chordal increment $\delta_1 f$ equals
`pVariationSeminorm p f (Set.Icc a b)`. -/
@[simp, grind =]
theorem twoParamPVar_chordalIncrement (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    twoParamPVar p (chordalIncrement f) a b = pVariationSeminorm p f (Icc a b) := by
  rw [twoParamPVar_def, pVariationSeminorm_def, twoParamEPVar_chordalIncrement]

/-- Negation invariance of `twoParamEPVar`. -/
@[simp, grind =]
theorem twoParamEPVar_neg (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamEPVar p (-R) a b = twoParamEPVar p R a b := by
  rw [twoParamEPVar_def, twoParamEPVar_def]
  exact iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.neg_apply, eNorm_neg]

/-- Negation invariance of `twoParamPVar`. -/
@[simp, grind =]
theorem twoParamPVar_neg (p : ℝ) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamPVar p (-R) a b = twoParamPVar p R a b := by
  simp [twoParamPVar_def]

/-- Negation preserves `HasFiniteTwoParamPVar`. -/
theorem HasFiniteTwoParamPVar.neg {p : ℝ} {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) : HasFiniteTwoParamPVar p (-R) a b := by
  simpa using hR

/-- Extended Minkowski inequality for `twoParamEPVar` ($1 \le p$). -/
theorem twoParamEPVar_add_rpow_one_div_le {p : ℝ} (hp : 1 ≤ p) (R₁ R₂ : ℝ × ℝ → E) (a b : ℝ) :
    twoParamEPVar p (R₁ + R₂) a b ^ (1 / p) ≤
      twoParamEPVar p R₁ a b ^ (1 / p) + twoParamEPVar p R₂ a b ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, ← one_div, twoParamEPVar_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hle : (∑ i ∈ Finset.range n, ‖(R₁ + R₂) (u i, u (i + 1))‖ₑ ^ p) ^ (1 / p) ≤
      twoParamEPVar p R₁ a b ^ (1 / p) + twoParamEPVar p R₂ a b ^ (1 / p) :=
    calc (∑ i ∈ Finset.range n, ‖(R₁ + R₂) (u i, u (i + 1))‖ₑ ^ p) ^ (1 / p)
        ≤ (∑ i ∈ Finset.range n,
            (‖R₁ (u i, u (i + 1))‖ₑ + ‖R₂ (u i, u (i + 1))‖ₑ) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow
            (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le)
            (one_div_nonneg.mpr hp0.le)
      _ ≤ (∑ i ∈ Finset.range n, ‖R₁ (u i, u (i + 1))‖ₑ ^ p) ^ (1 / p) +
          (∑ i ∈ Finset.range n, ‖R₂ (u i, u (i + 1))‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.Lp_add_le _ _ _ hp
      _ ≤ twoParamEPVar p R₁ a b ^ (1 / p) + twoParamEPVar p R₂ a b ^ (1 / p) :=
          add_le_add
            (ENNReal.rpow_le_rpow (sum_enorm_rpow_le_twoParamEPVar hu hus)
              (one_div_nonneg.mpr hp0.le))
            (ENNReal.rpow_le_rpow (sum_enorm_rpow_le_twoParamEPVar hu hus)
              (one_div_nonneg.mpr hp0.le))
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Pointwise addition preserves `HasFiniteTwoParamPVar` ($1 \le p$). -/
theorem HasFiniteTwoParamPVar.add {p : ℝ} {R₁ R₂ : ℝ × ℝ → E} {a b : ℝ}
    (h₁ : HasFiniteTwoParamPVar p R₁ a b) (h₂ : HasFiniteTwoParamPVar p R₂ a b) (hp : 1 ≤ p) :
    HasFiniteTwoParamPVar p (R₁ + R₂) a b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htop : twoParamEPVar p (R₁ + R₂) a b ^ (1 / p) < ⊤ :=
    (twoParamEPVar_add_rpow_one_div_le hp R₁ R₂ a b).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) h₁,
        ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) h₂⟩)
  have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le htop.ne
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  exact hpow.ne

/-- Pointwise subtraction preserves `HasFiniteTwoParamPVar` ($1 \le p$). -/
theorem HasFiniteTwoParamPVar.sub {p : ℝ} {R₁ R₂ : ℝ × ℝ → E} {a b : ℝ}
    (h₁ : HasFiniteTwoParamPVar p R₁ a b) (h₂ : HasFiniteTwoParamPVar p R₂ a b) (hp : 1 ≤ p) :
    HasFiniteTwoParamPVar p (R₁ - R₂) a b :=
  sub_eq_add_neg R₁ R₂ ▸ h₁.add h₂.neg hp

/-- Minkowski subadditivity of `twoParamPVar` under addition ($1 \le p$). -/
theorem twoParamPVar_add_le {p : ℝ} (hp : 1 ≤ p) {R₁ R₂ : ℝ × ℝ → E} {a b : ℝ}
    (h₁ : HasFiniteTwoParamPVar p R₁ a b) (h₂ : HasFiniteTwoParamPVar p R₂ a b) :
    twoParamPVar p (R₁ + R₂) a b ≤ twoParamPVar p R₁ a b + twoParamPVar p R₂ a b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (twoParamPVar_nonneg p R₁ a b) (twoParamPVar_nonneg p R₂ a b)),
    ENNReal.ofReal_add (twoParamPVar_nonneg p R₁ a b) (twoParamPVar_nonneg p R₂ a b),
    ofReal_twoParamPVar hp0 (h₁.add h₂ hp), ofReal_twoParamPVar hp0 h₁, ofReal_twoParamPVar hp0 h₂]
  exact twoParamEPVar_add_rpow_one_div_le hp R₁ R₂ a b

/-- Minkowski subadditivity of `twoParamPVar` under subtraction ($1 \le p$). -/
theorem twoParamPVar_sub_le {p : ℝ} (hp : 1 ≤ p) {R₁ R₂ : ℝ × ℝ → E} {a b : ℝ}
    (h₁ : HasFiniteTwoParamPVar p R₁ a b) (h₂ : HasFiniteTwoParamPVar p R₂ a b) :
    twoParamPVar p (R₁ - R₂) a b ≤ twoParamPVar p R₁ a b + twoParamPVar p R₂ a b := by
  rw [sub_eq_add_neg, ← twoParamPVar_neg p R₂ a b]
  exact twoParamPVar_add_le hp h₁ h₂.neg

/-- Scalar homogeneity of `twoParamEPVar` ($0 \le p$). -/
theorem twoParamEPVar_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {p : ℝ} (hp : 0 ≤ p) (c : 𝕜) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamEPVar p (c • R) a b = ‖c‖ₑ ^ p * twoParamEPVar p R a b := by
  rw [twoParamEPVar_def, twoParamEPVar_def, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]

/-- Positive homogeneity of `twoParamPVar` under scalar multiplication ($0 < p$). -/
theorem twoParamPVar_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {p : ℝ} (hp : 0 < p) (c : 𝕜) (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamPVar p (c • R) a b = ‖c‖ * twoParamPVar p R a b := by
  rw [twoParamPVar_def, twoParamEPVar_const_smul hp.le, ENNReal.toReal_mul,
    Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← twoParamPVar_def]
  congr 1
  rw [← ENNReal.toReal_rpow, toReal_eNorm, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Scalar multiplication preserves `HasFiniteTwoParamPVar` ($0 \le p$). -/
theorem HasFiniteTwoParamPVar.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] {p : ℝ} {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) (hp : 0 ≤ p) (c : 𝕜) :
    HasFiniteTwoParamPVar p (c • R) a b := by
  rw [hasFiniteTwoParamPVar_iff, twoParamEPVar_const_smul hp]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top) hR

private lemma sum_rpow_le_rpow_sum_ennreal' {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) : (∑ i ∈ s, g i ^ r) ≤ (∑ i ∈ s, g i) ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
  | cons _ _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

/-- Exponent comparison for `twoParamEPVar` ($0 < p \le q$):
`twoParamEPVar q R a b ≤ twoParamEPVar p R a b ^ (q / p)`. -/
theorem twoParamEPVar_le_rpow_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (R : ℝ × ℝ → E) (a b : ℝ) :
    twoParamEPVar q R a b ≤ twoParamEPVar p R a b ^ (q / p) := by
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  refine twoParamEPVar_le_iff.mpr fun n u hu hus ↦ ?_
  have hcongr : (∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ q) =
      ∑ i ∈ Finset.range n, (‖R (u i, u (i + 1))‖ₑ ^ p) ^ (q / p) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
  rw [hcongr]
  exact (sum_rpow_le_rpow_sum_ennreal' _ _ hqp).trans
    (ENNReal.rpow_le_rpow (sum_enorm_rpow_le_twoParamEPVar hu hus) (zero_le_one.trans hqp))

/-- Exponent monotonicity of `HasFiniteTwoParamPVar` ($0 < p \le q$). -/
theorem HasFiniteTwoParamPVar.of_le {p q : ℝ} {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) (hp : 0 < p) (hpq : p ≤ q) :
    HasFiniteTwoParamPVar q R a b :=
  ((twoParamEPVar_le_rpow_of_le hp hpq R a b).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (hp.le.trans hpq) hp.le) hR)).ne

/-- Exponent monotonicity of `twoParamPVar` ($0 < p \le q$). -/
theorem twoParamPVar_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {R : ℝ × ℝ → E} {a b : ℝ}
    (hR : HasFiniteTwoParamPVar p R a b) :
    twoParamPVar q R a b ≤ twoParamPVar p R a b := by
  have hq : 0 < q := hp.trans_le hpq
  rw [← ENNReal.ofReal_le_ofReal_iff (twoParamPVar_nonneg p R a b),
    ofReal_twoParamPVar hq (hR.of_le hp hpq), ofReal_twoParamPVar hp hR]
  have hle := ENNReal.rpow_le_rpow (twoParamEPVar_le_rpow_of_le hp hpq R a b)
    (one_div_nonneg.mpr hq.le)
  have hexp : q / p * (1 / q) = 1 / p := by have := hq.ne'; field_simp
  rwa [← ENNReal.rpow_mul, hexp] at hle

/-- Oscillation interpolation for `twoParamPVar` ($0 < p \le q$): if $\|R(u, v)\| \le C$ for all
$u \le v$ in $[a, b]$ ($0 \le C$), then
$\|R\|_{q\text{-var};[a, b]} \le C^{1 - p/q} \|R\|_{p\text{-var};[a, b]}^{p/q}$. -/
theorem twoParamPVar_le_of_norm_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {R : ℝ × ℝ → E}
    {a b C : ℝ} (hC0 : 0 ≤ C) (hR : HasFiniteTwoParamPVar p R a b)
    (hC : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ‖R (u, v)‖ ≤ C) :
    twoParamPVar q R a b ≤ C ^ (1 - p / q) * twoParamPVar p R a b ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hle : twoParamEPVar q R a b ≤ ENNReal.ofReal C ^ (q - p) * twoParamEPVar p R a b := by
    refine twoParamEPVar_le_iff.mpr fun n u hu hus ↦ ?_
    calc ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ q
        = ∑ i ∈ Finset.range n,
            ‖R (u i, u (i + 1))‖ₑ ^ (q - p) * ‖R (u i, u (i + 1))‖ₑ ^ p :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hqp hp.le, sub_add_cancel]
      _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal C ^ (q - p) * ‖R (u i, u (i + 1))‖ₑ ^ p :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi' : i < n := Finset.mem_range.mp hi
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal
              (hC _ (hus i hi'.le) _ (hus (i + 1) hi') (hu hi'.le hi' (Nat.le_succ i)))
      _ = ENNReal.ofReal C ^ (q - p) * ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ p :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal C ^ (q - p) * twoParamEPVar p R a b := by
          gcongr; exact sum_enorm_rpow_le_twoParamEPVar hu hus
  have htop : ENNReal.ofReal C ^ (q - p) * twoParamEPVar p R a b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hqp ENNReal.ofReal_ne_top) hR
  have htoReal : (twoParamEPVar q R a b).toReal ≤ C ^ (q - p) * (twoParamEPVar p R a b).toReal := by
    have h1 := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC0] at h1
  calc twoParamPVar q R a b
      ≤ (C ^ (q - p) * (twoParamEPVar p R a b).toReal) ^ (1 / q) := by
        rw [twoParamPVar_def]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hq.le)
    _ = C ^ (1 - p / q) * twoParamPVar p R a b ^ (p / q) := by
        have hexp : 1 / p * (p / q) = 1 / q := by have := hp.ne'; field_simp
        rw [Real.mul_rpow (Real.rpow_nonneg hC0 _) ENNReal.toReal_nonneg, ← Real.rpow_mul hC0,
          sub_mul, mul_one_div_cancel hq.ne', mul_one_div, twoParamPVar_def,
          ← Real.rpow_mul ENNReal.toReal_nonneg, hexp]

/-- Postcomposition of a two-parameter map with a continuous linear map scales `twoParamEPVar` by
at most `‖L‖ₑ ^ p` ($0 \le p$). -/
theorem twoParamEPVar_comp_clm_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) (R : ℝ × ℝ → E) {p : ℝ} (hp : 0 ≤ p)
    (a b : ℝ) : twoParamEPVar p (L ∘ R) a b ≤ ‖L‖ₑ ^ p * twoParamEPVar p R a b := by
  refine twoParamEPVar_le_iff.mpr fun n u hu hus ↦ ?_
  calc ∑ i ∈ Finset.range n, ‖L (R (u i, u (i + 1)))‖ₑ ^ p
      ≤ ∑ i ∈ Finset.range n, (‖L‖ₑ * ‖R (u i, u (i + 1))‖ₑ) ^ p :=
        Finset.sum_le_sum fun _ _ ↦ ENNReal.rpow_le_rpow (by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (L.le_opNorm _)) hp
    _ = ‖L‖ₑ ^ p * ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ₑ ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ ‖L‖ₑ ^ p * twoParamEPVar p R a b := by
        gcongr; exact sum_enorm_rpow_le_twoParamEPVar hu hus

/-- Pointwise dominance bound on `twoParamEPVar` ($0 \le p$): if $\|R_1(u, v)\| \le C \|R_2(u, v)\|$
on ordered pairs in $[a, b]$, then
`twoParamEPVar p R₁ a b ≤ ENNReal.ofReal C ^ p * twoParamEPVar p R₂ a b`. -/
theorem twoParamEPVar_le_of_norm_le_mul {F : Type*} [SeminormedAddCommGroup F] {p C : ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) {R₁ : ℝ × ℝ → E} {R₂ : ℝ × ℝ → F} {a b : ℝ}
    (hle : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ‖R₁ (u, v)‖ ≤ C * ‖R₂ (u, v)‖) :
    twoParamEPVar p R₁ a b ≤ ENNReal.ofReal C ^ p * twoParamEPVar p R₂ a b := by
  refine twoParamEPVar_le_iff.mpr fun n u hu hus ↦ ?_
  calc ∑ i ∈ Finset.range n, ‖R₁ (u i, u (i + 1))‖ₑ ^ p
      ≤ ∑ i ∈ Finset.range n, (ENNReal.ofReal C * ‖R₂ (u i, u (i + 1))‖ₑ) ^ p :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi' : i < n := Finset.mem_range.mp hi
          refine ENNReal.rpow_le_rpow ?_ hp
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal
            (hle _ (hus i hi'.le) _ (hus (i + 1) hi') (hu hi'.le hi' (Nat.le_succ i)))
    _ = ENNReal.ofReal C ^ p * ∑ i ∈ Finset.range n, ‖R₂ (u i, u (i + 1))‖ₑ ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ ENNReal.ofReal C ^ p * twoParamEPVar p R₂ a b := by
        gcongr; exact sum_enorm_rpow_le_twoParamEPVar hu hus

/-- Pointwise dominance bound on `twoParamPVar` ($0 < p$). -/
theorem twoParamPVar_le_of_norm_le_mul {F : Type*} [SeminormedAddCommGroup F] {p C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) {R₁ : ℝ × ℝ → E} {R₂ : ℝ × ℝ → F} {a b : ℝ}
    (hR₂ : HasFiniteTwoParamPVar p R₂ a b)
    (hle : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ‖R₁ (u, v)‖ ≤ C * ‖R₂ (u, v)‖) :
    HasFiniteTwoParamPVar p R₁ a b ∧ twoParamPVar p R₁ a b ≤ C * twoParamPVar p R₂ a b := by
  have he := twoParamEPVar_le_of_norm_le_mul hp.le hC hle
  have htop : ENNReal.ofReal C ^ p * twoParamEPVar p R₂ a b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hR₂
  have hfin : HasFiniteTwoParamPVar p R₁ a b := ne_top_of_le_ne_top htop he
  refine ⟨hfin, ?_⟩
  have htoReal : (twoParamEPVar p R₁ a b).toReal ≤ C ^ p * (twoParamEPVar p R₂ a b).toReal := by
    have h1 := ENNReal.toReal_mono htop he
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC] at h1
  calc twoParamPVar p R₁ a b
      ≤ (C ^ p * (twoParamEPVar p R₂ a b).toReal) ^ (1 / p) := by
        rw [twoParamPVar_def]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)
    _ = C * twoParamPVar p R₂ a b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hC _) ENNReal.toReal_nonneg, ← Real.rpow_mul hC,
          mul_one_div_cancel hp.ne', Real.rpow_one, twoParamPVar_def]

end TwoParamPVar

/-! ### Bilinear product rule for 1-parameter $p$-variation -/

section BilinearProduct

variable {E₁ E₂ F : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Product rule for $1$-parameter $p$-variation ($1 \le p$): if $f$ and $g$ are bounded by $M_f$
and $M_g$ on $[a, b]$ and have finite $p$-variation on $[a, b]$, then $t \mapsto B(f(t), g(t))$
has finite $p$-variation on $[a, b]$ with quantitative seminorm bound. -/
theorem hasFinitePVariationOn_and_pVariationSeminorm_bilinear_le {p : ℝ} (hp : 1 ≤ p)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {f : ℝ → E₁} {g : ℝ → E₂} {a b M_f M_g : ℝ}
    (hMf0 : 0 ≤ M_f) (hMg0 : 0 ≤ M_g)
    (hMf : ∀ t ∈ Icc a b, ‖f t‖ ≤ M_f) (hMg : ∀ t ∈ Icc a b, ‖g t‖ ≤ M_g)
    (hf : HasFinitePVariationOn p f (Icc a b)) (hg : HasFinitePVariationOn p g (Icc a b)) :
    HasFinitePVariationOn p (fun t ↦ B (f t) (g t)) (Icc a b) ∧
      pVariationSeminorm p (fun t ↦ B (f t) (g t)) (Icc a b) ≤
        ‖B‖ * (M_f * pVariationSeminorm p g (Icc a b) +
          M_g * pVariationSeminorm p f (Icc a b)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  let C_bound : ℝ := ‖B‖ * (M_f * pVariationSeminorm p g (Icc a b) +
    M_g * pVariationSeminorm p f (Icc a b))
  have hC0 : 0 ≤ C_bound := mul_nonneg hB0 (add_nonneg
    (mul_nonneg hMf0 (pVariationSeminorm_nonneg p g (Icc a b)))
    (mul_nonneg hMg0 (pVariationSeminorm_nonneg p f (Icc a b))))
  have hchain : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc a b) →
      ∑ i ∈ Finset.range n, dist (B (f (u (i + 1))) (g (u (i + 1))))
        (B (f (u i)) (g (u i))) ^ p ≤ C_bound ^ p := by
    intro n u hu hus
    have hstep : ∀ i ∈ Finset.range n,
        dist (B (f (u (i + 1))) (g (u (i + 1)))) (B (f (u i)) (g (u i))) ≤
          ‖B‖ * M_f * dist (g (u (i + 1))) (g (u i)) +
            ‖B‖ * M_g * dist (f (u (i + 1))) (f (u i)) := fun i hi ↦ by
      have hi' : i < n := Finset.mem_range.mp hi
      have hsplit : B (f (u (i + 1))) (g (u (i + 1))) - B (f (u i)) (g (u i)) =
          B (f (u (i + 1))) (g (u (i + 1)) - g (u i)) +
            B (f (u (i + 1)) - f (u i)) (g (u i)) := by
        rw [map_sub, map_sub, sub_apply]; abel
      rw [dist_eq_norm, hsplit]
      have h1 : ‖B (f (u (i + 1))) (g (u (i + 1)) - g (u i))‖ ≤
          ‖B‖ * M_f * dist (g (u (i + 1))) (g (u i)) := by
        rw [dist_eq_norm]
        exact ((B (f (u (i + 1)))).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right ((B.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hMf _ (hus (i + 1) hi')) hB0)) (norm_nonneg _)))
      have h2 : ‖B (f (u (i + 1)) - f (u i)) (g (u i))‖ ≤
          ‖B‖ * M_g * dist (f (u (i + 1))) (f (u i)) := by
        rw [dist_eq_norm]
        calc ‖B (f (u (i + 1)) - f (u i)) (g (u i))‖
            ≤ ‖B (f (u (i + 1)) - f (u i))‖ * ‖g (u i)‖ := (B _).le_opNorm _
          _ ≤ (‖B‖ * ‖f (u (i + 1)) - f (u i)‖) * M_g :=
              mul_le_mul (B.le_opNorm _) (hMg _ (hus i hi'.le)) (norm_nonneg _) (by positivity)
          _ = ‖B‖ * M_g * ‖f (u (i + 1)) - f (u i)‖ := by ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hMink : (∑ i ∈ Finset.range n,
        dist (B (f (u (i + 1))) (g (u (i + 1)))) (B (f (u i)) (g (u i))) ^ p) ^ (1 / p) ≤
        C_bound := by
      have hlp := Real.Lp_add_le (Finset.range n)
        (fun i ↦ ‖B‖ * M_f * dist (g (u (i + 1))) (g (u i)))
        (fun i ↦ ‖B‖ * M_g * dist (f (u (i + 1))) (f (u i))) hp
      have hlp' : (∑ i ∈ Finset.range n,
            (‖B‖ * M_f * dist (g (u (i + 1))) (g (u i)) +
              ‖B‖ * M_g * dist (f (u (i + 1))) (f (u i))) ^ p) ^ (1 / p) ≤
          (∑ i ∈ Finset.range n, (‖B‖ * M_f * dist (g (u (i + 1))) (g (u i))) ^ p) ^ (1 / p) +
          (∑ i ∈ Finset.range n, (‖B‖ * M_g * dist (f (u (i + 1))) (f (u i))) ^ p) ^ (1 / p) := by
        simpa only [abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg hB0 hMf0) dist_nonneg)
            (mul_nonneg (mul_nonneg hB0 hMg0) dist_nonneg)),
          abs_of_nonneg (mul_nonneg (mul_nonneg hB0 hMf0) dist_nonneg),
          abs_of_nonneg (mul_nonneg (mul_nonneg hB0 hMg0) dist_nonneg)] using hlp
      calc (∑ i ∈ Finset.range n,
              dist (B (f (u (i + 1))) (g (u (i + 1)))) (B (f (u i)) (g (u i))) ^ p) ^ (1 / p)
          ≤ (∑ i ∈ Finset.range n,
              (‖B‖ * M_f * dist (g (u (i + 1))) (g (u i)) +
                ‖B‖ * M_g * dist (f (u (i + 1))) (f (u i))) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
              (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow dist_nonneg (hstep i hi) hp0.le)
              (one_div_nonneg.mpr hp0.le)
        _ ≤ (∑ i ∈ Finset.range n, (‖B‖ * M_f * dist (g (u (i + 1))) (g (u i))) ^ p) ^ (1 / p) +
            (∑ i ∈ Finset.range n, (‖B‖ * M_g * dist (f (u (i + 1))) (f (u i))) ^ p) ^ (1 / p) :=
            hlp'
        _ = ‖B‖ * M_f * (∑ i ∈ Finset.range n, dist (g (u (i + 1))) (g (u i)) ^ p) ^ (1 / p) +
            ‖B‖ * M_g * (∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p) ^ (1 / p) := by
            congr 1
            · rw [Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow (by positivity) dist_nonneg,
                ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
            · rw [Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow (by positivity) dist_nonneg,
                ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ ‖B‖ * M_f * pVariationSeminorm p g (Icc a b) +
            ‖B‖ * M_g * pVariationSeminorm p f (Icc a b) := by
            have hg_le : (∑ i ∈ Finset.range n, dist (g (u (i + 1))) (g (u i)) ^ p) ^ (1 / p) ≤
                pVariationSeminorm p g (Icc a b) :=
              (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
                (hg.sum_dist_rpow_le hp0 hu hus) (one_div_nonneg.mpr hp0.le)).trans_eq
                (by rw [← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _),
                  mul_one_div_cancel hp0.ne', Real.rpow_one])
            have hf_le : (∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p) ^ (1 / p) ≤
                pVariationSeminorm p f (Icc a b) :=
              (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
                (hf.sum_dist_rpow_le hp0 hu hus) (one_div_nonneg.mpr hp0.le)).trans_eq
                (by rw [← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _),
                  mul_one_div_cancel hp0.ne', Real.rpow_one])
            exact add_le_add (mul_le_mul_of_nonneg_left hg_le (by positivity))
              (mul_le_mul_of_nonneg_left hf_le (by positivity))
        _ = C_bound := by dsimp [C_bound]; ring
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) _) hMink hp0.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  exact ⟨hasFinitePVariationOn_of_sum_dist_rpow_le hp0 hchain,
    pVariationSeminorm_le_of_sum_dist_rpow_le hp0 hC0 hchain⟩

/-- Bilinear product finiteness for $1$-parameter $p$-variation ($1 \le p$). -/
theorem hasFinitePVariationOn_bilinear {p : ℝ} (hp : 1 ≤ p)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {f : ℝ → E₁} {g : ℝ → E₂} {a b M_f M_g : ℝ}
    (hMf0 : 0 ≤ M_f) (hMg0 : 0 ≤ M_g)
    (hMf : ∀ t ∈ Icc a b, ‖f t‖ ≤ M_f) (hMg : ∀ t ∈ Icc a b, ‖g t‖ ≤ M_g)
    (hf : HasFinitePVariationOn p f (Icc a b)) (hg : HasFinitePVariationOn p g (Icc a b)) :
    HasFinitePVariationOn p (fun t ↦ B (f t) (g t)) (Icc a b) :=
  (hasFinitePVariationOn_and_pVariationSeminorm_bilinear_le hp B hMf0 hMg0 hMf hMg hf hg).1

/-- Bilinear product seminorm estimate for $1$-parameter $p$-variation ($1 \le p$). -/
theorem pVariationSeminorm_bilinear_le {p : ℝ} (hp : 1 ≤ p)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {f : ℝ → E₁} {g : ℝ → E₂} {a b M_f M_g : ℝ}
    (hMf0 : 0 ≤ M_f) (hMg0 : 0 ≤ M_g)
    (hMf : ∀ t ∈ Icc a b, ‖f t‖ ≤ M_f) (hMg : ∀ t ∈ Icc a b, ‖g t‖ ≤ M_g)
    (hf : HasFinitePVariationOn p f (Icc a b)) (hg : HasFinitePVariationOn p g (Icc a b)) :
    pVariationSeminorm p (fun t ↦ B (f t) (g t)) (Icc a b) ≤
      ‖B‖ * (M_f * pVariationSeminorm p g (Icc a b) +
        M_g * pVariationSeminorm p f (Icc a b)) :=
  (hasFinitePVariationOn_and_pVariationSeminorm_bilinear_le hp B hMf0 hMg0 hMf hMg hf hg).2

end BilinearProduct

end RoughPath
