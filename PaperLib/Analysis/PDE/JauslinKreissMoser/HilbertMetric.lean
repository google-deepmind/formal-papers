module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio

/-!
# Hilbert's Projective Metric and Birkhoff's Contraction on Periodic Functions

Elementary Krein–Rutman theory (under standard Lean axioms) for positive linear operators on the
cone of strictly positive continuous $1$-periodic functions $C_{\mathrm{per}}^+(\mathbb{R})$,
proved via Hilbert's projective metric and Birkhoff's contraction theorem:

1. **Continuous periodic Hilbert projective metric**: `PDE.periodicHilbertDist`, defined via the
   supremum of logarithmic cross ratios over $[0, 1] \times [0, 1]$, together with nonnegativity,
   symmetry, scale invariance, triangle inequality, and proportionality characterization.
2. **Birkhoff's positive-cone contraction**: `PDE.periodicHilbertDist_map_le`, showing that any
   linear operator $P$ on continuous $1$-periodic functions satisfying two-sided integral bounds
   $m_0 \int_0^1 h \le P h \le M_0 \int_0^1 h$ ($0 < m_0 \le M_0$) contracts Hilbert's projective
   metric by the strict factor $(M_0 - m_0) / (M_0 + m_0) < 1$.
3. **Principal positive eigenfunction existence and uniqueness**:
   `PDE.exists_periodic_pos_eigenfunction`, applying Banach's fixed-point theorem on a complete
   normalized positive cone slice to construct a unique unit-mean positive eigenfunction
   $P \psi_0 = \rho \psi_0$ ($\rho > 0$) and establish uniqueness of the positive eigenray and
   eigenvalue.

## Main declarations

* `PDE.periodicHilbertDist`, `PDE.periodicHilbertDist_def`.
* `PDE.periodicHilbertDist_self`, `PDE.periodicHilbertDist_comm`,
  `PDE.periodicHilbertDist_const_mul_left`, `PDE.periodicHilbertDist_const_mul_right`,
  `PDE.periodicHilbertDist_nonneg`, `PDE.periodicHilbertDist_triangle`,
  `PDE.periodicHilbertDist_eq_zero_iff`.
* `PDE.periodicHilbertDist_map_le`.
* `PDE.exists_periodic_pos_eigenfunction`.



 following G. Birkhoff, *Extensions of Jentzsch's
  theorem*, Trans. Amer. Math. Soc. 85 (1957), 219–227, and P. J. Bushell, *Hilbert's metric and
  positive contraction mappings in a Banach space*, Arch. Rational Mech. Anal. 52 (1973), 330–338.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction Interval NNReal

/-! ### Hilbert's projective metric on continuous $1$-periodic functions -/

section HilbertDist

/-- Hilbert's projective metric on functions $f, g : \mathbb{R} \to \mathbb{R}$, defined as the
supremum over $(x, y) \in [0, 1] \times [0, 1]$ of the logarithmic cross ratio
$\log\bigl(f(x) g(y) / (g(x) f(y))\bigr)$. On strictly positive continuous $1$-periodic functions,
this is a projective pseudometric vanishing precisely on positive scalar multiples. -/
def periodicHilbertDist (f g : ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ Real.log (f p.1 * g p.2 / (g p.1 * f p.2))) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))

/-- Definitional expansion of `PDE.periodicHilbertDist`. -/
theorem periodicHilbertDist_def (f g : ℝ → ℝ) :
    periodicHilbertDist f g =
      sSup ((fun p : ℝ × ℝ ↦ Real.log (f p.1 * g p.2 / (g p.1 * f p.2))) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  rw [periodicHilbertDist]

private def crossRatioLog (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log (f p.1 * g p.2 / (g p.1 * f p.2))

private lemma compact_unitSquare : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  isCompact_Icc.prod isCompact_Icc

private lemma nonempty_unitSquare : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
  ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩

private lemma continuous_crossRatioLog {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) :
    Continuous (crossRatioLog f g) := by
  have hnum : Continuous fun p : ℝ × ℝ ↦ f p.1 * g p.2 :=
    (hf_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)
  have hden : Continuous fun p : ℝ × ℝ ↦ g p.1 * f p.2 :=
    (hg_cont.comp continuous_fst).mul (hf_cont.comp continuous_snd)
  have hden_ne : ∀ p : ℝ × ℝ, g p.1 * f p.2 ≠ 0 :=
    fun p ↦ mul_ne_zero (hg_pos p.1).ne' (hf_pos p.2).ne'
  have hrat_ne : ∀ p : ℝ × ℝ, f p.1 * g p.2 / (g p.1 * f p.2) ≠ 0 :=
    fun p ↦ div_ne_zero (mul_ne_zero (hf_pos p.1).ne' (hg_pos p.2).ne') (hden_ne p)
  exact (hnum.div hden hden_ne).log hrat_ne

private lemma bddAbove_crossRatioLog_unitSquare {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) :
    BddAbove (crossRatioLog f g '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
  (compact_unitSquare.image (continuous_crossRatioLog hf_cont hg_cont hf_pos hg_pos)).bddAbove

private lemma log_le_periodicHilbertDist_of_mem {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Real.log (f x * g y / (g x * f y)) ≤ periodicHilbertDist f g :=
  le_csSup (bddAbove_crossRatioLog_unitSquare hf_cont hg_cont hf_pos hg_pos)
    ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private lemma periodic_fract_eq {h : ℝ → ℝ} (hh : Function.Periodic h 1) (x : ℝ) :
    h (Int.fract x) = h x := by
  have h1 := hh.int_mul ⌊x⌋ (Int.fract x)
  rw [mul_one, Int.fract_add_floor] at h1
  exact h1.symm

private lemma log_le_periodicHilbertDist {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Function.Periodic f 1) (hg_per : Function.Periodic g 1)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) (x y : ℝ) :
    Real.log (f x * g y / (g x * f y)) ≤ periodicHilbertDist f g := by
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have h := log_le_periodicHilbertDist_of_mem hf_cont hg_cont hf_pos hg_pos hx hy
  rwa [periodic_fract_eq hf_per, periodic_fract_eq hg_per,
    periodic_fract_eq hg_per, periodic_fract_eq hf_per] at h

private lemma periodicHilbertDist_le {f g : ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Real.log (f x * g y / (g x * f y)) ≤ C) :
    periodicHilbertDist f g ≤ C := by
  refine csSup_le (nonempty_unitSquare.image _) ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact h x hx y hy

/-- Reflexivity: `PDE.periodicHilbertDist f f = 0` for every `f`. -/
@[simp]
theorem periodicHilbertDist_self (f : ℝ → ℝ) : periodicHilbertDist f f = 0 := by
  have himg : ((fun p : ℝ × ℝ ↦ Real.log (f p.1 * f p.2 / (f p.1 * f p.2))) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) = {0} := by
    ext r
    constructor
    · rintro ⟨⟨x, y⟩, _, rfl⟩
      simp only [mem_singleton_iff]
      rcases eq_or_ne (f x * f y) 0 with h0 | hne
      · simp [h0]
      · rw [div_self hne, Real.log_one]
    · rintro rfl
      refine ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
      rcases eq_or_ne (f 0 * f 0) 0 with h0 | hne
      · simp [h0]
      · simp [div_self hne]
  rw [periodicHilbertDist_def, himg, csSup_singleton]

/-- Symmetry of `PDE.periodicHilbertDist`. -/
theorem periodicHilbertDist_comm (f g : ℝ → ℝ) :
    periodicHilbertDist f g = periodicHilbertDist g f := by
  have himg : ((fun p : ℝ × ℝ ↦ Real.log (f p.1 * g p.2 / (g p.1 * f p.2))) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) =
      ((fun p : ℝ × ℝ ↦ Real.log (g p.1 * f p.2 / (f p.1 * g p.2))) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    ext r
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨(y, x), ⟨hy, hx⟩, by dsimp only; rw [mul_comm (g y), mul_comm (f y)]⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨(y, x), ⟨hy, hx⟩, by dsimp only; rw [mul_comm (f y), mul_comm (g y)]⟩
  rw [periodicHilbertDist_def, periodicHilbertDist_def, himg]

/-- Left scalar-multiplication invariance of `PDE.periodicHilbertDist` for nonzero scalars. -/
theorem periodicHilbertDist_const_mul_left {c : ℝ} (hc : c ≠ 0) (f g : ℝ → ℝ) :
    periodicHilbertDist (fun x ↦ c * f x) g = periodicHilbertDist f g := by
  rw [periodicHilbertDist_def, periodicHilbertDist_def]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    refine ⟨(x, y), hxy, congrArg Real.log ?_⟩
    rw [← mul_div_mul_left (f x * g y) (g x * f y) hc]
    ring
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    refine ⟨(x, y), hxy, congrArg Real.log ?_⟩
    rw [← mul_div_mul_left (f x * g y) (g x * f y) hc]
    ring

/-- Right scalar-multiplication invariance of `PDE.periodicHilbertDist` for nonzero scalars. -/
theorem periodicHilbertDist_const_mul_right {c : ℝ} (hc : c ≠ 0) (f g : ℝ → ℝ) :
    periodicHilbertDist f (fun x ↦ c * g x) = periodicHilbertDist f g := by
  rw [periodicHilbertDist_comm, periodicHilbertDist_const_mul_left hc, periodicHilbertDist_comm]

/-- Nonnegativity of `PDE.periodicHilbertDist` on strictly positive continuous functions. -/
theorem periodicHilbertDist_nonneg {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) :
    0 ≤ periodicHilbertDist f g := by
  have h := log_le_periodicHilbertDist_of_mem hf_cont hg_cont hf_pos hg_pos
    (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have h1 : f 0 * g 0 / (g 0 * f 0) = 1 := by
    rw [mul_comm (g 0)]
    exact div_self (mul_ne_zero (hf_pos 0).ne' (hg_pos 0).ne')
  rwa [h1, Real.log_one] at h

/-- Triangle inequality for `PDE.periodicHilbertDist` on strictly positive continuous functions. -/
theorem periodicHilbertDist_triangle {f g h : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hh_cont : Continuous h)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) (hh_pos : ∀ x : ℝ, 0 < h x) :
    periodicHilbertDist f h ≤ periodicHilbertDist f g + periodicHilbertDist g h := by
  refine periodicHilbertDist_le fun x hx y hy ↦ ?_
  have hprod : f x * h y / (h x * f y) =
      (f x * g y / (g x * f y)) * (g x * h y / (h x * g y)) := by
    have hgy : g x * g y ≠ 0 := mul_ne_zero (hg_pos x).ne' (hg_pos y).ne'
    rw [← mul_div_mul_left (f x * h y) (h x * f y) hgy]
    ring
  have hp1 : 0 < f x * g y / (g x * f y) :=
    div_pos (mul_pos (hf_pos x) (hg_pos y)) (mul_pos (hg_pos x) (hf_pos y))
  have hp2 : 0 < g x * h y / (h x * g y) :=
    div_pos (mul_pos (hg_pos x) (hh_pos y)) (mul_pos (hh_pos x) (hg_pos y))
  rw [hprod, Real.log_mul hp1.ne' hp2.ne']
  exact add_le_add (log_le_periodicHilbertDist_of_mem hf_cont hg_cont hf_pos hg_pos hx hy)
    (log_le_periodicHilbertDist_of_mem hg_cont hh_cont hg_pos hh_pos hx hy)

/-- On strictly positive continuous $1$-periodic functions, `PDE.periodicHilbertDist f g = 0` holds
if and only if `f` is a positive constant multiple of `g`. -/
theorem periodicHilbertDist_eq_zero_iff {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Function.Periodic f 1) (hg_per : Function.Periodic g 1)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) :
    periodicHilbertDist f g = 0 ↔ ∃ c > 0, f = fun x ↦ c * g x := by
  constructor
  · intro h0
    refine ⟨f 0 / g 0, div_pos (hf_pos 0) (hg_pos 0), funext fun x ↦ ?_⟩
    have hle1 : f x * g 0 ≤ g x * f 0 := by
      have hlog := (log_le_periodicHilbertDist hf_cont hg_cont hf_per hg_per hf_pos hg_pos x 0
        ).trans h0.le
      have hpos : 0 < f x * g 0 / (g x * f 0) :=
        div_pos (mul_pos (hf_pos x) (hg_pos 0)) (mul_pos (hg_pos x) (hf_pos 0))
      rwa [Real.log_nonpos_iff hpos.le, div_le_one (mul_pos (hg_pos x) (hf_pos 0))] at hlog
    have hle2 : f 0 * g x ≤ g 0 * f x := by
      have hlog := (log_le_periodicHilbertDist hf_cont hg_cont hf_per hg_per hf_pos hg_pos 0 x
        ).trans h0.le
      have hpos : 0 < f 0 * g x / (g 0 * f x) :=
        div_pos (mul_pos (hf_pos 0) (hg_pos x)) (mul_pos (hg_pos 0) (hf_pos x))
      rwa [Real.log_nonpos_iff hpos.le, div_le_one (mul_pos (hg_pos 0) (hf_pos x))] at hlog
    have heq : f x * g 0 = f 0 * g x := by linarith
    rw [div_mul_eq_mul_div, eq_div_iff (hg_pos 0).ne']
    linarith
  · rintro ⟨c, hc, rfl⟩
    rw [periodicHilbertDist_const_mul_left hc.ne', periodicHilbertDist_self]

end HilbertDist

/-! ### Birkhoff's positive-cone contraction theorem -/

section BirkhoffContraction

/-- **Birkhoff's contraction theorem on $C_{\mathrm{per}}^+(\mathbb{R})$:** let
$P : (\mathbb{R} \to \mathbb{R}) \to (\mathbb{R} \to \mathbb{R})$ act linearly on continuous
$1$-periodic functions and satisfy the two-sided positivity bounds
$m_0 \int_0^1 h \le P h \le M_0 \int_0^1 h$ ($0 < m_0 \le M_0$) for every nonnegative continuous
$1$-periodic $h$. Then for all strictly positive continuous $1$-periodic $f, g$, `P f` and `P g`
are strictly positive and
`periodicHilbertDist (P f) (P g) ≤ ((M₀ - m₀) / (M₀ + m₀)) * periodicHilbertDist f g`. -/
theorem periodicHilbertDist_map_le {P : (ℝ → ℝ) → (ℝ → ℝ)} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hmM : m₀ ≤ M₀)
    (hP_add : ∀ h₁ h₂ : ℝ → ℝ, Continuous h₁ → Function.Periodic h₁ 1 →
      Continuous h₂ → Function.Periodic h₂ 1 → P (h₁ + h₂) = P h₁ + P h₂)
    (hP_smul : ∀ (c : ℝ) (h : ℝ → ℝ), Continuous h → Function.Periodic h 1 →
      P (c • h) = c • P h)
    (hP_bounds : ∀ h : ℝ → ℝ, Continuous h → Function.Periodic h 1 → (∀ x : ℝ, 0 ≤ h x) →
      ∀ x : ℝ, m₀ * (∫ z in (0 : ℝ)..1, h z) ≤ P h x ∧ P h x ≤ M₀ * (∫ z in (0 : ℝ)..1, h z))
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Function.Periodic f 1) (hg_per : Function.Periodic g 1)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hg_pos : ∀ x : ℝ, 0 < g x) :
    (∀ x : ℝ, 0 < P f x) ∧ (∀ x : ℝ, 0 < P g x) ∧
      periodicHilbertDist (P f) (P g) ≤
        ((M₀ - m₀) / (M₀ + m₀)) * periodicHilbertDist f g := by
  have hM₀ : 0 < M₀ := hm₀.trans_le hmM
  have hint_pos : ∀ {h : ℝ → ℝ}, Continuous h → (∀ x : ℝ, 0 < h x) →
      0 < ∫ z in (0 : ℝ)..1, h z := fun {h} hh_c hh_p ↦
    intervalIntegral.intervalIntegral_pos_of_pos_on (hh_c.intervalIntegrable 0 1)
      (fun z _ ↦ hh_p z) zero_lt_one
  have hPf_pos : ∀ x : ℝ, 0 < P f x := fun x ↦
    (mul_pos hm₀ (hint_pos hf_cont hf_pos)).trans_le
      (hP_bounds f hf_cont hf_per (fun z ↦ (hf_pos z).le) x).1
  have hPg_pos : ∀ x : ℝ, 0 < P g x := fun x ↦
    (mul_pos hm₀ (hint_pos hg_cont hg_pos)).trans_le
      (hP_bounds g hg_cont hg_per (fun z ↦ (hg_pos z).le) x).1
  refine ⟨hPf_pos, hPg_pos, ?_⟩
  have hrat_cont : Continuous fun x : ℝ ↦ f x / g x :=
    hf_cont.div hg_cont fun x ↦ (hg_pos x).ne'
  have hrat_per : Function.Periodic (fun x : ℝ ↦ f x / g x) 1 := fun x ↦ by
    simp [hf_per x, hg_per x]
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hrat_cont.continuousOn
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hrat_cont.continuousOn
  set M : ℝ := f x_max / g x_max
  set m : ℝ := f x_min / g x_min
  have hm_pos : 0 < m := div_pos (hf_pos x_min) (hg_pos x_min)
  have hm_le_M : m ≤ M := hx_min hx_max_mem
  have hm_all : ∀ z : ℝ, m * g z ≤ f z := fun z ↦ by
    have hz_mem : Int.fract z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
    have h1 : m ≤ f (Int.fract z) / g (Int.fract z) := hx_min hz_mem
    rw [periodic_fract_eq hf_per, periodic_fract_eq hg_per] at h1
    exact (le_div_iff₀ (hg_pos z)).mp h1
  have hM_all : ∀ z : ℝ, f z ≤ M * g z := fun z ↦ by
    have hz_mem : Int.fract z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
    have h1 : f (Int.fract z) / g (Int.fract z) ≤ M := hx_max hz_mem
    rw [periodic_fract_eq hf_per, periodic_fract_eq hg_per] at h1
    exact (div_le_iff₀ (hg_pos z)).mp h1
  have hκ_nn : 0 ≤ (M₀ - m₀) / (M₀ + m₀) :=
    div_nonneg (sub_nonneg.mpr hmM) (by positivity)
  have hd_nn : 0 ≤ periodicHilbertDist f g :=
    periodicHilbertDist_nonneg hf_cont hg_cont hf_pos hg_pos
  rcases hm_le_M.eq_or_lt with hm_eq | hm_lt
  · have hfg_eq : f = m • g := funext fun z ↦ by
      have h1 := hm_all z
      have h2 := hM_all z
      rw [← hm_eq] at h2
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have hPfg : P f = fun z ↦ m * P g z := by
      rw [hfg_eq, hP_smul m g hg_cont hg_per]
      rfl
    rw [hPfg, periodicHilbertDist_const_mul_left hm_pos.ne', periodicHilbertDist_self]
    exact mul_nonneg hκ_nn hd_nn
  · set u : ℝ → ℝ := fun z ↦ f z - m * g z
    set v : ℝ → ℝ := fun z ↦ M * g z - f z
    have hu_cont : Continuous u := hf_cont.sub (continuous_const.mul hg_cont)
    have hv_cont : Continuous v := (continuous_const.mul hg_cont).sub hf_cont
    have hu_per : Function.Periodic u 1 := fun z ↦ by simp [u, hf_per z, hg_per z]
    have hv_per : Function.Periodic v 1 := fun z ↦ by simp [v, hf_per z, hg_per z]
    have hu_nn : ∀ z : ℝ, 0 ≤ u z := fun z ↦ sub_nonneg.mpr (hm_all z)
    have hv_nn : ∀ z : ℝ, 0 ≤ v z := fun z ↦ sub_nonneg.mpr (hM_all z)
    have hInt_u : 0 ≤ ∫ z in (0 : ℝ)..1, u z :=
      intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ hu_nn z
    have hInt_v : 0 ≤ ∫ z in (0 : ℝ)..1, v z :=
      intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ hv_nn z
    set l : ℝ := M₀ / m₀
    have hl_ge : 1 ≤ l := (one_le_div hm₀).mpr hmM
    set R : ℝ := M / m
    have hR_ge : 1 ≤ R := (one_le_div hm_pos).mpr hm_lt.le
    have hlogR_le : Real.log R ≤ periodicHilbertDist f g := by
      have hR_eq : R = f x_max * g x_min / (g x_max * f x_min) := by
        dsimp [R, M, m]
        field_simp [(hg_pos x_max).ne', (hg_pos x_min).ne', (hf_pos x_min).ne']
      rw [hR_eq]
      exact log_le_periodicHilbertDist_of_mem hf_cont hg_cont hf_pos hg_pos hx_max_mem hx_min_mem
    have hlin1 : P f = fun z ↦ P u z + m * P g z := by
      have heq : f = u + m • g := funext fun z ↦ by simp [u]
      have h1 := hP_add u (m • g) hu_cont hu_per (continuous_const.mul hg_cont)
        (fun z ↦ by simp [hg_per z])
      rw [← heq, hP_smul m g hg_cont hg_per] at h1
      exact h1
    have hlin2 : (fun z ↦ M * P g z) = fun z ↦ P u z + m * P g z + P v z := by
      have heq : M • g = f + v := funext fun z ↦ by simp [v]
      have h1 := hP_add f v hf_cont hf_per hv_cont hv_per
      rw [← heq, hP_smul M g hg_cont hg_per, hlin1] at h1
      exact h1
    refine periodicHilbertDist_le fun x _ x' _ ↦ ?_
    have hbu_x := hP_bounds u hu_cont hu_per hu_nn x
    have hbu_x' := hP_bounds u hu_cont hu_per hu_nn x'
    have hbv_x := hP_bounds v hv_cont hv_per hv_nn x
    have hbv_x' := hP_bounds v hv_cont hv_per hv_nn x'
    have hα_nn : 0 ≤ P u x := (mul_nonneg hm₀.le hInt_u).trans hbu_x.1
    have hβ_nn : 0 ≤ P v x := (mul_nonneg hm₀.le hInt_v).trans hbv_x.1
    have hβ'_nn : 0 ≤ P v x' := (mul_nonneg hm₀.le hInt_v).trans hbv_x'.1
    have hcross : P u x * P v x' ≤ l ^ 2 * (P v x * P u x') := by
      have hup : P u x * P v x' ≤
          (M₀ * ∫ z in (0 : ℝ)..1, u z) * (M₀ * ∫ z in (0 : ℝ)..1, v z) :=
        mul_le_mul hbu_x.2 hbv_x'.2 hβ'_nn (mul_nonneg hM₀.le hInt_u)
      have hlo : (m₀ * ∫ z in (0 : ℝ)..1, v z) * (m₀ * ∫ z in (0 : ℝ)..1, u z) ≤
          P v x * P u x' :=
        mul_le_mul hbv_x.1 hbu_x'.1 (mul_nonneg hm₀.le hInt_u) hβ_nn
      have hl_id : (M₀ * ∫ z in (0 : ℝ)..1, u z) * (M₀ * ∫ z in (0 : ℝ)..1, v z) =
          l ^ 2 * ((m₀ * ∫ z in (0 : ℝ)..1, v z) * (m₀ * ∫ z in (0 : ℝ)..1, u z)) := by
        dsimp [l]
        field_simp [hm₀.ne']
      exact hup.trans (hl_id.le.trans (mul_le_mul_of_nonneg_left hlo (sq_nonneg l)))
    have hbirk := TauCeti.log_birkhoff_cross_ratio_le hα_nn hβ_nn hβ'_nn hR_ge hl_ge hcross
    have hcomb : ∀ z : ℝ, R * P u z + P v z = ((M - m) / m) * P f z ∧
        P u z + P v z = (M - m) * P g z := fun z ↦ by
      have h1 : P f z = P u z + m * P g z := congrFun hlin1 z
      have h2 : M * P g z = P u z + m * P g z + P v z := congrFun hlin2 z
      have hvg : P u z + P v z = (M - m) * P g z := by linarith
      refine ⟨?_, hvg⟩
      have hPv : P v z = (M - m) * P g z - P u z := by linarith
      dsimp [R]
      rw [hPv, h1]
      field_simp [hm_pos.ne']
      ring
    have hratio_eq : (R * P u x + P v x) * (P u x' + P v x') /
        ((P u x + P v x) * (R * P u x' + P v x')) =
        P f x * P g x' / (P g x * P f x') := by
      rw [(hcomb x).1, (hcomb x).2, (hcomb x').1, (hcomb x').2]
      have hc_ne : ((M - m) / m) * (M - m) ≠ 0 := by
        have hMm : 0 < M - m := sub_pos.mpr hm_lt
        positivity
      rw [← mul_div_mul_left (P f x * P g x') (P g x * P f x') hc_ne]
      ring
    have hsl_eq : (l - 1) / (l + 1) = (M₀ - m₀) / (M₀ + m₀) := by
      dsimp [l]
      field_simp [hm₀.ne']
    rw [hratio_eq, hsl_eq] at hbirk
    exact hbirk.trans (mul_le_mul_of_nonneg_left hlogR_le hκ_nn)

end BirkhoffContraction

/-! ### Complete normalized cone slice and principal positive eigenfunction -/

section PrincipalEigenfunction

private structure NormalizedConeSlice (a b : ℝ) where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  periodic_toFun : Function.Periodic toFun 1
  lower_bound : ∀ x : ℝ, a ≤ toFun x
  upper_bound : ∀ x : ℝ, toFun x ≤ b
  integral_eq_one : ∫ x in (0 : ℝ)..1, toFun x = 1

@[ext]
private lemma NormalizedConeSlice.ext {a b : ℝ} {u v : NormalizedConeSlice a b}
    (h : u.toFun = v.toFun) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact h

private lemma NormalizedConeSlice.pos {a b : ℝ} (ha : 0 < a) (u : NormalizedConeSlice a b)
    (x : ℝ) : 0 < u.toFun x :=
  ha.trans_le (u.lower_bound x)

private def NormalizedConeSlice.toBCF {a b : ℝ} (ha : 0 < a) (u : NormalizedConeSlice a b) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup u.toFun u.continuous_toFun b fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (u.pos ha x)]
    exact u.upper_bound x

@[simp]
private lemma NormalizedConeSlice.toBCF_apply {a b : ℝ} (ha : 0 < a)
    (u : NormalizedConeSlice a b) (x : ℝ) :
    u.toBCF ha x = u.toFun x := rfl

private lemma NormalizedConeSlice.abs_sub_le_of_dist {a b : ℝ} (ha : 0 < a)
    (u v : NormalizedConeSlice a b) (x : ℝ) :
    |u.toFun x - v.toFun x| ≤ b * (Real.exp (periodicHilbertDist u.toFun v.toFun) - 1) := by
  have hd_nn : 0 ≤ periodicHilbertDist u.toFun v.toFun :=
    periodicHilbertDist_nonneg u.continuous_toFun v.continuous_toFun (u.pos ha) (v.pos ha)
  have hone_side : ∀ (w₁ w₂ : NormalizedConeSlice a b),
      w₁.toFun x - w₂.toFun x ≤
        b * (Real.exp (periodicHilbertDist w₁.toFun w₂.toFun) - 1) := by
    intro w₁ w₂
    have hexists_le : ∃ y ∈ Icc (0 : ℝ) 1, w₁.toFun y ≤ w₂.toFun y := by
      by_contra hall
      push Not at hall
      have hpos : 0 < ∫ y in (0 : ℝ)..1, (w₁.toFun y - w₂.toFun y) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          ((w₁.continuous_toFun.sub w₂.continuous_toFun).intervalIntegrable 0 1)
          (fun y hy ↦ sub_pos.mpr (hall y (Ioo_subset_Icc_self hy))) zero_lt_one
      rw [intervalIntegral.integral_sub (w₁.continuous_toFun.intervalIntegrable 0 1)
        (w₂.continuous_toFun.intervalIntegrable 0 1),
        w₁.integral_eq_one, w₂.integral_eq_one, sub_self] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨y, _, hy⟩ := hexists_le
    have hlog := log_le_periodicHilbertDist w₁.continuous_toFun w₂.continuous_toFun
      w₁.periodic_toFun w₂.periodic_toFun (w₁.pos ha) (w₂.pos ha) x y
    have hpos_cr : 0 < w₁.toFun x * w₂.toFun y / (w₂.toFun x * w₁.toFun y) :=
      div_pos (mul_pos (w₁.pos ha x) (w₂.pos ha y)) (mul_pos (w₂.pos ha x) (w₁.pos ha y))
    rw [Real.log_le_iff_le_exp hpos_cr,
      div_le_iff₀ (mul_pos (w₂.pos ha x) (w₁.pos ha y))] at hlog
    have h1 : w₁.toFun x * w₁.toFun y ≤ w₁.toFun x * w₂.toFun y :=
      mul_le_mul_of_nonneg_left hy (w₁.pos ha x).le
    have h2 : w₁.toFun x ≤ Real.exp (periodicHilbertDist w₁.toFun w₂.toFun) * w₂.toFun x :=
      le_of_mul_le_mul_right (h1.trans (by linarith)) (w₁.pos ha y)
    have hexp_ge1 : 1 ≤ Real.exp (periodicHilbertDist w₁.toFun w₂.toFun) :=
      Real.one_le_exp (periodicHilbertDist_nonneg w₁.continuous_toFun w₂.continuous_toFun
        (w₁.pos ha) (w₂.pos ha))
    calc w₁.toFun x - w₂.toFun x
        ≤ (Real.exp (periodicHilbertDist w₁.toFun w₂.toFun) - 1) * w₂.toFun x := by linarith
      _ ≤ (Real.exp (periodicHilbertDist w₁.toFun w₂.toFun) - 1) * b :=
          mul_le_mul_of_nonneg_left (w₂.upper_bound x) (sub_nonneg.mpr hexp_ge1)
      _ = b * (Real.exp (periodicHilbertDist w₁.toFun w₂.toFun) - 1) := mul_comm _ _
  rw [abs_le]
  refine ⟨?_, hone_side u v⟩
  have hrev := hone_side v u
  rw [periodicHilbertDist_comm v.toFun u.toFun] at hrev
  linarith

private lemma abs_log_sub_log_le_of_ge {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / a := by
  wlog hle : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge hle)
  have hv_pos : 0 < v := ha.trans_le hv
  have hu_pos : 0 < u := ha.trans_le hu
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hle)),
    abs_of_nonneg (sub_nonneg.mpr hle), ← Real.log_div hu_pos.ne' hv_pos.ne']
  have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
  have h2 : u / v - 1 = (u - v) / v := by field_simp [hv_pos.ne']
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) ha hv)

private lemma NormalizedConeSlice.dist_le_of_norm_sub {a b : ℝ} (ha : 0 < a)
    (u v : NormalizedConeSlice a b) :
    periodicHilbertDist u.toFun v.toFun ≤ (2 / a) * ‖u.toBCF ha - v.toBCF ha‖ := by
  refine periodicHilbertDist_le fun x _ y _ ↦ ?_
  have hux := u.pos ha x
  have huy := u.pos ha y
  have hvx := v.pos ha x
  have hvy := v.pos ha y
  have hlog_eq : Real.log (u.toFun x * v.toFun y / (v.toFun x * u.toFun y)) =
      (Real.log (u.toFun x) - Real.log (v.toFun x)) +
        (Real.log (v.toFun y) - Real.log (u.toFun y)) := by
    rw [Real.log_div (mul_ne_zero hux.ne' hvy.ne') (mul_ne_zero hvx.ne' huy.ne'),
      Real.log_mul hux.ne' hvy.ne', Real.log_mul hvx.ne' huy.ne']
    ring
  have hb1 : |Real.log (u.toFun x) - Real.log (v.toFun x)| ≤
      ‖u.toBCF ha - v.toBCF ha‖ / a := by
    refine (abs_log_sub_log_le_of_ge ha (u.lower_bound x) (v.lower_bound x)).trans ?_
    exact div_le_div_of_nonneg_right ((u.toBCF ha - v.toBCF ha).norm_coe_le_norm x) ha.le
  have hb2 : |Real.log (v.toFun y) - Real.log (u.toFun y)| ≤
      ‖u.toBCF ha - v.toBCF ha‖ / a := by
    rw [abs_sub_comm]
    refine (abs_log_sub_log_le_of_ge ha (u.lower_bound y) (v.lower_bound y)).trans ?_
    exact div_le_div_of_nonneg_right ((u.toBCF ha - v.toBCF ha).norm_coe_le_norm y) ha.le
  rw [hlog_eq]
  calc (Real.log (u.toFun x) - Real.log (v.toFun x)) +
        (Real.log (v.toFun y) - Real.log (u.toFun y))
      ≤ |Real.log (u.toFun x) - Real.log (v.toFun x)| +
          |Real.log (v.toFun y) - Real.log (u.toFun y)| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ ‖u.toBCF ha - v.toBCF ha‖ / a + ‖u.toBCF ha - v.toBCF ha‖ / a := add_le_add hb1 hb2
    _ = (2 / a) * ‖u.toBCF ha - v.toBCF ha‖ := by ring

private local instance instMetricSpaceNormalizedConeSlice {a b : ℝ} [Fact (0 < a)] :
    MetricSpace (NormalizedConeSlice a b) where
  dist u v := periodicHilbertDist u.toFun v.toFun
  dist_self u := periodicHilbertDist_self u.toFun
  dist_comm u v := periodicHilbertDist_comm u.toFun v.toFun
  dist_triangle u v w := periodicHilbertDist_triangle u.continuous_toFun v.continuous_toFun
    w.continuous_toFun (u.pos Fact.out) (v.pos Fact.out) (w.pos Fact.out)
  eq_of_dist_eq_zero {u v} h0 := by
    obtain ⟨c, _, hc⟩ := (periodicHilbertDist_eq_zero_iff u.continuous_toFun v.continuous_toFun
      u.periodic_toFun v.periodic_toFun (u.pos Fact.out) (v.pos Fact.out)).mp h0
    have hint : ∫ x in (0 : ℝ)..1, u.toFun x = c * ∫ x in (0 : ℝ)..1, v.toFun x := by
      rw [hc, intervalIntegral.integral_const_mul]
    rw [u.integral_eq_one, v.integral_eq_one, mul_one] at hint
    subst hint
    exact NormalizedConeSlice.ext (by simpa using hc)

/-- **Principal positive eigenfunction theorem** (Birkhoff–Jentzsch on
$C_{\mathrm{per}}(\mathbb{R})$): let
$P : (\mathbb{R} \to \mathbb{R}) \to (\mathbb{R} \to \mathbb{R})$ preserve continuity and
$1$-periodicity, act linearly on continuous $1$-periodic functions, and satisfy the two-sided
positivity bounds $m_0 \int_0^1 h \le P h \le M_0 \int_0^1 h$ ($0 < m_0 \le M_0$) for every
nonnegative continuous $1$-periodic $h$. Then there exist $\rho \in [m_0, M_0]$ ($\rho > 0$) and a
strictly positive continuous $1$-periodic eigenfunction $\psi_0$ with $\int_0^1 \psi_0 = 1$ and
$P \psi_0 = \rho \psi_0$; moreover, any strictly positive continuous $1$-periodic $f$ and $\mu > 0$
satisfying $P f = \mu f$ satisfy $\mu = \rho$ and
$f = \bigl(\int_0^1 f(z)\,dz\bigr) \cdot \psi_0$. -/
theorem exists_periodic_pos_eigenfunction {P : (ℝ → ℝ) → (ℝ → ℝ)} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hmM : m₀ ≤ M₀)
    (hP_cont : ∀ h : ℝ → ℝ, Continuous h → Function.Periodic h 1 → Continuous (P h))
    (hP_per : ∀ h : ℝ → ℝ, Continuous h → Function.Periodic h 1 → Function.Periodic (P h) 1)
    (hP_add : ∀ h₁ h₂ : ℝ → ℝ, Continuous h₁ → Function.Periodic h₁ 1 →
      Continuous h₂ → Function.Periodic h₂ 1 → P (h₁ + h₂) = P h₁ + P h₂)
    (hP_smul : ∀ (c : ℝ) (h : ℝ → ℝ), Continuous h → Function.Periodic h 1 →
      P (c • h) = c • P h)
    (hP_bounds : ∀ h : ℝ → ℝ, Continuous h → Function.Periodic h 1 → (∀ x : ℝ, 0 ≤ h x) →
      ∀ x : ℝ, m₀ * (∫ z in (0 : ℝ)..1, h z) ≤ P h x ∧ P h x ≤ M₀ * (∫ z in (0 : ℝ)..1, h z)) :
    ∃ (ρ : ℝ) (ψ₀ : ℝ → ℝ),
      m₀ ≤ ρ ∧ ρ ≤ M₀ ∧
      Continuous ψ₀ ∧ Function.Periodic ψ₀ 1 ∧
      (∀ x : ℝ, 0 < ψ₀ x) ∧
      (∫ x in (0 : ℝ)..1, ψ₀ x) = 1 ∧
      P ψ₀ = (fun x ↦ ρ * ψ₀ x) ∧
      ∀ (f : ℝ → ℝ) (μ : ℝ),
        Continuous f → Function.Periodic f 1 → (∀ x : ℝ, 0 < f x) → 0 < μ →
        P f = (fun x ↦ μ * f x) →
        μ = ρ ∧ f = fun x ↦ (∫ z in (0 : ℝ)..1, f z) * ψ₀ x := by
  have hM₀ : 0 < M₀ := hm₀.trans_le hmM
  set a : ℝ := m₀ / M₀
  set b : ℝ := M₀ / m₀
  have ha_pos : 0 < a := div_pos hm₀ hM₀
  have hfact_a : Fact (0 < a) := ⟨ha_pos⟩
  have hb_pos : 0 < b := div_pos hM₀ hm₀
  have ha_le_one : a ≤ 1 := (div_le_one hM₀).mpr hmM
  have hone_le_b : 1 ≤ b := (one_le_div hm₀).mpr hmM
  have hcomplete : CompleteSpace (NormalizedConeSlice a b) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hBCF_cauchy : CauchySeq fun n ↦ (u n).toBCF ha_pos := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      set δ : ℝ := Real.log (1 + ε / b)
      have hδ : 0 < δ := Real.log_pos (by linarith [div_pos hε hb_pos])
      obtain ⟨N, hN⟩ := hu δ hδ
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd := hN m hm n hn
      have hnorm : ‖(u m).toBCF ha_pos - (u n).toBCF ha_pos‖ ≤
          b * (Real.exp (dist (u m) (u n)) - 1) := by
        refine (BoundedContinuousFunction.norm_le
          (mul_nonneg hb_pos.le (sub_nonneg.mpr
            (Real.one_le_exp (periodicHilbertDist_nonneg (u m).continuous_toFun
              (u n).continuous_toFun ((u m).pos ha_pos) ((u n).pos ha_pos)))))).mpr fun x ↦ ?_
        simpa [Real.norm_eq_abs] using (u m).abs_sub_le_of_dist ha_pos (u n) x
      have hexp_lt : Real.exp (dist (u m) (u n)) < 1 + ε / b := by
        rw [← Real.exp_log (by positivity : 0 < 1 + ε / b)]
        exact Real.exp_lt_exp.mpr hd
      rw [dist_eq_norm]
      calc ‖(u m).toBCF ha_pos - (u n).toBCF ha_pos‖
          ≤ b * (Real.exp (dist (u m) (u n)) - 1) := hnorm
        _ < b * ((1 + ε / b) - 1) := mul_lt_mul_of_pos_left (by linarith) hb_pos
        _ = ε := by field_simp [hb_pos.ne']; ring
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hBCF_cauchy
    have hpt : ∀ x : ℝ, Tendsto (fun n ↦ (u n).toFun x) atTop (𝓝 (L x)) :=
      fun x ↦ ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto L).comp hL
    have hL_per : Function.Periodic L 1 := fun x ↦ by
      have h1 : Tendsto (fun n ↦ (u n).toFun (x + 1)) atTop (𝓝 (L (x + 1))) := hpt (x + 1)
      have h2 : Tendsto (fun n ↦ (u n).toFun (x + 1)) atTop (𝓝 (L x)) := by
        simp_rw [(u _).periodic_toFun x]
        exact hpt x
      exact tendsto_nhds_unique h1 h2
    have hL_lo : ∀ x : ℝ, a ≤ L x := fun x ↦
      ge_of_tendsto (hpt x) (Eventually.of_forall fun n ↦ (u n).lower_bound x)
    have hL_hi : ∀ x : ℝ, L x ≤ b := fun x ↦
      le_of_tendsto (hpt x) (Eventually.of_forall fun n ↦ (u n).upper_bound x)
    have hL_int : ∫ x in (0 : ℝ)..1, L x = 1 := by
      have hint_lim : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, (u n).toFun x) atTop
          (𝓝 (∫ x in (0 : ℝ)..1, L x)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq,
          ← intervalIntegral.integral_sub ((u n).continuous_toFun.intervalIntegrable 0 1)
            (L.continuous.intervalIntegrable 0 1)]
        have hle1 : |∫ x in (0 : ℝ)..1, ((u n).toFun x - L x)| ≤
            ∫ x in (0 : ℝ)..1, |(u n).toFun x - L x| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        have hle2 : ∫ x in (0 : ℝ)..1, |(u n).toFun x - L x| ≤
            ∫ _ in (0 : ℝ)..1, ‖(u n).toBCF ha_pos - L‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (((u n).continuous_toFun.sub L.continuous).abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun x _ ↦ ((u n).toBCF ha_pos - L).norm_coe_le_norm x
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle2
        have hn_lt : ‖(u n).toBCF ha_pos - L‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn
        linarith
      have hconst1 : (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, (u n).toFun x) = fun _ ↦ 1 :=
        funext fun n ↦ (u n).integral_eq_one
      rw [hconst1] at hint_lim
      exact tendsto_nhds_unique hint_lim tendsto_const_nhds
    let L_cone : NormalizedConeSlice a b :=
      ⟨L, L.continuous, hL_per, hL_lo, hL_hi, hL_int⟩
    refine ⟨L_cone, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (a * ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd_le := (u n).dist_le_of_norm_sub ha_pos L_cone
    have hnorm_eq : L_cone.toBCF ha_pos = L := by
      ext x
      rfl
    rw [hnorm_eq] at hd_le
    have hn_lt : ‖(u n).toBCF ha_pos - L‖ < a * ε / 4 := by simpa [dist_eq_norm] using hN n hn
    calc dist (u n) L_cone ≤ (2 / a) * ‖(u n).toBCF ha_pos - L‖ := hd_le
      _ < (2 / a) * (a * ε / 4) := mul_lt_mul_of_pos_left hn_lt (div_pos zero_lt_two ha_pos)
      _ = ε / 2 := by field_simp [ha_pos.ne']; ring
      _ < ε := half_lt_self hε
  have hnonempty : Nonempty (NormalizedConeSlice a b) :=
    ⟨⟨fun _ ↦ 1, continuous_const, fun _ ↦ rfl, fun _ ↦ ha_le_one, fun _ ↦ hone_le_b, by simp⟩⟩
  let T_map : NormalizedConeSlice a b → NormalizedConeSlice a b := fun u ↦
    let denom : ℝ := ∫ z in (0 : ℝ)..1, P u.toFun z
    have hPu_bds : ∀ x : ℝ, m₀ ≤ P u.toFun x ∧ P u.toFun x ≤ M₀ := fun x ↦ by
      have hb := hP_bounds u.toFun u.continuous_toFun u.periodic_toFun
        (fun z ↦ (u.pos ha_pos z).le) x
      rwa [u.integral_eq_one, mul_one, mul_one] at hb
    have hPu_cont : Continuous (P u.toFun) := hP_cont u.toFun u.continuous_toFun u.periodic_toFun
    have hdenom_lo : m₀ ≤ denom := by
      have h1 := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ m₀) volume 0 1)
        (hPu_cont.intervalIntegrable 0 1) fun z _ ↦ (hPu_bds z).1
      dsimp only [denom]
      simpa using h1
    have hdenom_hi : denom ≤ M₀ := by
      have h1 := intervalIntegral.integral_mono_on zero_le_one (hPu_cont.intervalIntegrable 0 1)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M₀) volume 0 1)
        fun z _ ↦ (hPu_bds z).2
      dsimp only [denom]
      simpa using h1
    have hdenom_pos : 0 < denom := hm₀.trans_le hdenom_lo
    { toFun := fun x ↦ denom⁻¹ * P u.toFun x
      continuous_toFun := continuous_const.mul hPu_cont
      periodic_toFun := fun x ↦ by
        simp [hP_per u.toFun u.continuous_toFun u.periodic_toFun x]
      lower_bound := fun x ↦ by
        rw [inv_mul_eq_div]
        exact div_le_div₀ (hm₀.le.trans (hPu_bds x).1) (hPu_bds x).1 hdenom_pos hdenom_hi
      upper_bound := fun x ↦ by
        rw [inv_mul_eq_div]
        exact div_le_div₀ hM₀.le (hPu_bds x).2 hm₀ hdenom_lo
      integral_eq_one := by
        rw [intervalIntegral.integral_const_mul]
        exact inv_mul_cancel₀ hdenom_pos.ne' }
  set κ : ℝ≥0 := ⟨(M₀ - m₀) / (M₀ + m₀), div_nonneg (sub_nonneg.mpr hmM) (by positivity)⟩
  have hκ_lt_one : κ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    change (M₀ - m₀) / (M₀ + m₀) < 1
    rw [div_lt_one (by positivity)]
    linarith
  have hcontract : ContractingWith κ T_map := by
    refine ⟨hκ_lt_one, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
    have hdenom_u_pos : 0 < ∫ z in (0 : ℝ)..1, P u.toFun z := by
      have hPu_cont := hP_cont u.toFun u.continuous_toFun u.periodic_toFun
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hPu_cont.intervalIntegrable 0 1)
        (fun z _ ↦ ?_) zero_lt_one
      have hb := (hP_bounds u.toFun u.continuous_toFun u.periodic_toFun
        (fun w ↦ (u.pos ha_pos w).le) z).1
      rw [u.integral_eq_one, mul_one] at hb
      exact hm₀.trans_le hb
    have hdenom_v_pos : 0 < ∫ z in (0 : ℝ)..1, P v.toFun z := by
      have hPv_cont := hP_cont v.toFun v.continuous_toFun v.periodic_toFun
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hPv_cont.intervalIntegrable 0 1)
        (fun z _ ↦ ?_) zero_lt_one
      have hb := (hP_bounds v.toFun v.continuous_toFun v.periodic_toFun
        (fun w ↦ (v.pos ha_pos w).le) z).1
      rw [v.integral_eq_one, mul_one] at hb
      exact hm₀.trans_le hb
    change periodicHilbertDist (T_map u).toFun (T_map v).toFun ≤
      ((M₀ - m₀) / (M₀ + m₀)) * periodicHilbertDist u.toFun v.toFun
    dsimp only [T_map]
    rw [periodicHilbertDist_const_mul_left (inv_ne_zero hdenom_u_pos.ne'),
      periodicHilbertDist_const_mul_right (inv_ne_zero hdenom_v_pos.ne')]
    exact (periodicHilbertDist_map_le hm₀ hmM hP_add hP_smul hP_bounds
      u.continuous_toFun v.continuous_toFun u.periodic_toFun v.periodic_toFun
      (u.pos ha_pos) (v.pos ha_pos)).2.2
  let ψ_slice : NormalizedConeSlice a b := hcontract.fixedPoint
  have hfp : T_map ψ_slice = ψ_slice := hcontract.fixedPoint_isFixedPt
  set ψ₀ : ℝ → ℝ := ψ_slice.toFun
  set ρ : ℝ := ∫ z in (0 : ℝ)..1, P ψ₀ z
  have hPψ_bds : ∀ x : ℝ, m₀ ≤ P ψ₀ x ∧ P ψ₀ x ≤ M₀ := fun x ↦ by
    have hb := hP_bounds ψ₀ ψ_slice.continuous_toFun ψ_slice.periodic_toFun
      (fun z ↦ (ψ_slice.pos ha_pos z).le) x
    rwa [ψ_slice.integral_eq_one, mul_one, mul_one] at hb
  have hPψ_cont : Continuous (P ψ₀) := hP_cont ψ₀ ψ_slice.continuous_toFun ψ_slice.periodic_toFun
  have hρ_lo : m₀ ≤ ρ := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ m₀) volume 0 1)
      (hPψ_cont.intervalIntegrable 0 1) fun z _ ↦ (hPψ_bds z).1
    dsimp only [ρ]
    simpa using h1
  have hρ_hi : ρ ≤ M₀ := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one (hPψ_cont.intervalIntegrable 0 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M₀) volume 0 1)
      fun z _ ↦ (hPψ_bds z).2
    dsimp only [ρ]
    simpa using h1
  have hρ_pos : 0 < ρ := hm₀.trans_le hρ_lo
  have hPψ_eq : P ψ₀ = fun x ↦ ρ * ψ₀ x := funext fun x ↦ by
    have hfx : (T_map ψ_slice).toFun x = ψ₀ x :=
      congrFun (congrArg NormalizedConeSlice.toFun hfp) x
    dsimp only [T_map, ψ₀, ρ] at hfx ⊢
    calc P ψ_slice.toFun x = ρ * (ρ⁻¹ * P ψ_slice.toFun x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
      _ = ρ * ψ_slice.toFun x := by rw [hfx]
  refine ⟨ρ, ψ₀, hρ_lo, hρ_hi, ψ_slice.continuous_toFun, ψ_slice.periodic_toFun,
    ψ_slice.pos ha_pos, ψ_slice.integral_eq_one, hPψ_eq, ?_⟩
  intro f μ hf_cont hf_per hf_pos hμ_pos hPf_eq
  have hd_contr := (periodicHilbertDist_map_le hm₀ hmM hP_add hP_smul hP_bounds
    hf_cont ψ_slice.continuous_toFun hf_per ψ_slice.periodic_toFun
    hf_pos (ψ_slice.pos ha_pos)).2.2
  rw [hPf_eq, hPψ_eq, periodicHilbertDist_const_mul_left hμ_pos.ne',
    periodicHilbertDist_const_mul_right hρ_pos.ne'] at hd_contr
  have hd_nn : 0 ≤ periodicHilbertDist f ψ₀ :=
    periodicHilbertDist_nonneg hf_cont ψ_slice.continuous_toFun hf_pos (ψ_slice.pos ha_pos)
  have h1_sub_pos : 0 < 1 - (M₀ - m₀) / (M₀ + m₀) := by
    have hlt : (M₀ - m₀) / (M₀ + m₀) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hd_zero : periodicHilbertDist f ψ₀ = 0 := by
    nlinarith
  obtain ⟨c, hc_pos, hfc⟩ := (periodicHilbertDist_eq_zero_iff hf_cont ψ_slice.continuous_toFun
    hf_per ψ_slice.periodic_toFun hf_pos (ψ_slice.pos ha_pos)).mp hd_zero
  have hc_int : ∫ z in (0 : ℝ)..1, f z = c := by
    rw [hfc, intervalIntegral.integral_const_mul, ψ_slice.integral_eq_one, mul_one]
  have hμ_eq : μ = ρ := by
    have h1 : P f 0 = μ * (c * ψ₀ 0) := by
      have h0 : P f 0 = μ * f 0 := congrFun hPf_eq 0
      have hfz : f 0 = c * ψ₀ 0 := congrFun hfc 0
      rw [hfz] at h0
      exact h0
    have h2 : P f 0 = c * (ρ * ψ₀ 0) := by
      have hfc_smul : f = c • ψ₀ := hfc
      rw [hfc_smul, hP_smul c ψ₀ ψ_slice.continuous_toFun ψ_slice.periodic_toFun,
        Pi.smul_apply, smul_eq_mul, hPψ_eq]
    have hψ0_pos : 0 < ψ₀ 0 := ψ_slice.pos ha_pos 0
    have hmul : (μ - ρ) * (c * ψ₀ 0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso; exact (mul_pos hc_pos hψ0_pos).ne' hprod
  exact ⟨hμ_eq, hc_int ▸ hfc⟩

end PrincipalEigenfunction

end PDE
