module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Topology.MetricSpace.Holder

/-!
# Calculus of Precisely Hölder Continuous Functions

Pointwise and global notions of precise $C^{0,\alpha}$ Hölder continuity for real-valued
functions on $\mathbb{R}$, together with their basic calculus:

- Characterization of `Real.IsPreciselyHolderAt` and `Real.IsPreciselyHolder` via extended-real
  limit superiors (`ENNReal.ofReal`) and local or global $\alpha$-Hölder bounds;
- Continuity, nonzero scalar multiplication, negation, and accumulation-point properties;
- Non-differentiability within a set and on $\mathbb{R}$ whenever $\alpha < 1$;
- Stability under adding differentiable functions (when $\alpha < 1$) or functions with strictly
  larger precise Hölder exponent, and preservation of the minimum exponent under finite sums with
  pairwise distinct exponents;
- Chain-rule dichotomy for compositions $f \circ u$ with $C^1$ and $C^{1,\gamma}$ maps $u$:
  preservation of precise $C^{0,\alpha}$ regularity when $u'(x_0) \neq 0$, and differentiability
  with zero derivative when $u'(x_0) = 0$ and $(1 + \gamma)\alpha > 1$.

All declarations in this module are proved using only standard Lean axioms.

## Main declarations

- **Core definitions and characterizations**:
  `Real.IsPreciselyHolderAt`, `Real.isPreciselyHolderAt_def`, `Real.isPreciselyHolderAt_iff`,
  `Real.IsPreciselyHolder`, `Real.isPreciselyHolder_def`, `Real.isPreciselyHolder_iff`,
  `Real.limsup_ofReal_lt_top_iff`, `Real.limsup_ofReal_eq_top_iff`,
  `Real.isPreciselyHolderAt_iff_exists_bound`.
- **Basic properties**:
  `Real.IsPreciselyHolder.isPreciselyHolderAt_of_mem_interior`,
  `Real.IsPreciselyHolder.isPreciselyHolderAt_univ`,
  `Real.IsPreciselyHolderAt.continuousWithinAt`,
  `Real.IsPreciselyHolderAt.continuousAt_of_mem_interior`,
  `Real.IsPreciselyHolder.continuous`,
  `Real.IsPreciselyHolderAt.const_mul`, `Real.IsPreciselyHolderAt.neg`,
  `Real.IsPreciselyHolderAt.pos`, `Real.IsPreciselyHolderAt.mem`,
  `Real.IsPreciselyHolderAt.limsup_lt_top`, `Real.IsPreciselyHolderAt.limsup_eq_top`,
  `Real.IsPreciselyHolderAt.exists_bound`, `Real.IsPreciselyHolderAt.frequently_gt`,
  `Real.IsPreciselyHolder.pos`, `Real.IsPreciselyHolder.exists_bound`,
  `Real.IsPreciselyHolder.limsup_eq_top`, `Real.IsPreciselyHolderAt.accPt`.
- **Non-differentiability**:
  `Real.IsPreciselyHolderAt.not_differentiableWithinAt`,
  `Real.IsPreciselyHolderAt.not_differentiableWithinAt_Icc`,
  `Real.IsPreciselyHolderAt.not_differentiableAt`,
  `Real.IsPreciselyHolder.not_differentiableAt`.
- **Perturbations and sums**:
  `Real.IsPreciselyHolderAt.add_differentiableWithinAt`,
  `Real.IsPreciselyHolderAt.differentiableWithinAt_add`,
  `Real.IsPreciselyHolderAt.add_differentiableAt`,
  `Real.IsPreciselyHolderAt.differentiableAt_add`,
  `Real.IsPreciselyHolderAt.add`, `Real.IsPreciselyHolderAt.sum`.
- **Composition with $C^1$ and $C^{1,\gamma}$ maps**:
  `Real.IsPreciselyHolderAt.comp_of_deriv_ne_zero`,
  `Real.hasDerivAt_comp_of_deriv_eq_zero`,
  `Real.differentiableAt_comp_of_deriv_eq_zero`,
  `Real.deriv_comp_of_deriv_eq_zero`.

## References

* Maria Girardi, Ralph Howard, *Continuous nowhere differentiable multivariate functions*,
  arXiv:2510.13061 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Real

section Definitions

/-- A real function `f : ℝ → ℝ` is **precisely `C^{0,\alpha}` at `x₀` relative to `I`** if
`0 < α`, `x₀ ∈ I`, the `α`-difference quotient `|f x - f x₀| / |x - x₀| ^ α` has finite `limsup`
along `𝓝[I \ {x₀}] x₀`, and for every `β > α`, the `β`-difference quotient has `limsup` equal to
`⊤` along `𝓝[I \ {x₀}] x₀`. -/
@[expose] def IsPreciselyHolderAt (α : ℝ) (I : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  0 < α ∧ x₀ ∈ I ∧
    Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ α)) (𝓝[I \ {x₀}] x₀) < ⊤ ∧
    ∀ β : ℝ, α < β →
      Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β)) (𝓝[I \ {x₀}] x₀) = ⊤

/-- Definitional unfolding of `Real.IsPreciselyHolderAt`. -/
theorem isPreciselyHolderAt_def (α : ℝ) (I : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    IsPreciselyHolderAt α I f x₀ =
      (0 < α ∧ x₀ ∈ I ∧
        Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ α))
          (𝓝[I \ {x₀}] x₀) < ⊤ ∧
        ∀ β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β))
            (𝓝[I \ {x₀}] x₀) = ⊤) := rfl

/-- Characterization of `Real.IsPreciselyHolderAt`. -/
@[grind =]
theorem isPreciselyHolderAt_iff (α : ℝ) (I : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    IsPreciselyHolderAt α I f x₀ ↔
      0 < α ∧ x₀ ∈ I ∧
        Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ α))
          (𝓝[I \ {x₀}] x₀) < ⊤ ∧
        ∀ β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β))
            (𝓝[I \ {x₀}] x₀) = ⊤ := Iff.rfl

/-- A real function `f : ℝ → ℝ` is globally **precisely `C^{0,\alpha}`** if `0 < α`, `f`
satisfies a global `α`-Hölder bound with some positive constant `C`, and at every `y : ℝ` and
every `β > α`, the `β`-difference quotient has `limsup` equal to `⊤` along `𝓝[≠] y`. -/
@[expose] def IsPreciselyHolder (α : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < α ∧ (∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ α) ∧
    ∀ y β : ℝ, α < β →
      Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f y| / |x - y| ^ β)) (𝓝[≠] y) = ⊤

/-- Definitional unfolding of `Real.IsPreciselyHolder`. -/
theorem isPreciselyHolder_def (α : ℝ) (f : ℝ → ℝ) :
    IsPreciselyHolder α f =
      (0 < α ∧ (∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ α) ∧
        ∀ y β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f y| / |x - y| ^ β))
            (𝓝[≠] y) = ⊤) := rfl

/-- Characterization of `Real.IsPreciselyHolder`. -/
@[grind =]
theorem isPreciselyHolder_iff (α : ℝ) (f : ℝ → ℝ) :
    IsPreciselyHolder α f ↔
      0 < α ∧ (∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ α) ∧
        ∀ y β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f y| / |x - y| ^ β))
            (𝓝[≠] y) = ⊤ := Iff.rfl

end Definitions

section BasicAPI

/-- The `ENNReal.ofReal` limsup of a real function `u` along a filter `l` is finite if and only
if `u` is eventually bounded above by some real constant along `l`. -/
theorem limsup_ofReal_lt_top_iff {α : Type*} {u : α → ℝ} {l : Filter α} :
    Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) l < ⊤ ↔ ∃ C : ℝ, ∀ᶠ x in l, u x ≤ C := by
  constructor
  · intro hlt
    have hne : Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) l ≠ ⊤ := hlt.ne
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hne
    have hlt' : Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) l < ((c + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← hc]
      exact ENNReal.coe_lt_coe.2 (lt_add_one c)
    have hev := Filter.eventually_lt_of_limsup_lt hlt'
    refine ⟨((c + 1 : ℝ≥0) : ℝ), hev.mono fun x hx ↦ ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < (c + 1 : ℝ≥0))).1 hx |>.le
  · rintro ⟨C, hC⟩
    have hle : ∀ᶠ x in l, ENNReal.ofReal (u x) ≤ (C.toNNReal : ℝ≥0∞) := by
      refine hC.mono fun x hx ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hx.trans (Real.le_coe_toNNReal C))
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hle).trans_lt ENNReal.coe_lt_top

/-- The `ENNReal.ofReal` limsup of a real function `u` along a filter `l` equals `⊤` if and only
if for every `M : ℝ`, `M < u x` holds frequently along `l`. -/
theorem limsup_ofReal_eq_top_iff {α : Type*} {u : α → ℝ} {l : Filter α} :
    Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) l = ⊤ ↔ ∀ M : ℝ, ∃ᶠ x in l, M < u x := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, limsup_ofReal_lt_top_iff]
  push Not
  exact Iff.rfl

/-- Equivalence between `Real.IsPreciselyHolderAt` and existence of a local `α`-Hölder bound on
`𝓝[I] x₀` together with `⊤` limsups for all `β > α`. -/
theorem isPreciselyHolderAt_iff_exists_bound {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ} :
    IsPreciselyHolderAt α I f x₀ ↔
      0 < α ∧ x₀ ∈ I ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[I] x₀, |f x - f x₀| ≤ C * |x - x₀| ^ α) ∧
        ∀ β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β))
            (𝓝[I \ {x₀}] x₀) = ⊤ := by
  simp only [isPreciselyHolderAt_iff, limsup_ofReal_lt_top_iff]
  refine and_congr_right fun hα ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 1, by positivity, ?_⟩
    rw [eventually_nhdsWithin_iff] at hC ⊢
    refine hC.mono fun x hx hxI ↦ ?_
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [Real.zero_rpow hα.ne']
    · have hpos : 0 < |x - x₀| ^ α := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne)) α
      have hdiv : |f x - f x₀| / |x - x₀| ^ α ≤ max C 1 :=
        (hx ⟨hxI, hne⟩).trans (le_max_left C 1)
      exact (div_le_iff₀ hpos).1 hdiv
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rw [eventually_nhdsWithin_iff] at hC ⊢
    refine hC.mono fun x hx ⟨hxI, hne⟩ ↦ ?_
    have hpos : 0 < |x - x₀| ^ α := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne)) α
    exact (div_le_iff₀ hpos).2 (hx hxI)

/-- A globally precisely `C^{0,\alpha}` function is precisely `C^{0,\alpha}` at any point `x₀`
in the interior of a set `I`. -/
theorem IsPreciselyHolder.isPreciselyHolderAt_of_mem_interior {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolder α f) (hx₀ : x₀ ∈ interior I) :
    IsPreciselyHolderAt α I f x₀ := by
  rcases hf with ⟨hα, ⟨C, hCpos, hC⟩, hlim⟩
  refine isPreciselyHolderAt_iff_exists_bound.2
    ⟨hα, interior_subset hx₀, ⟨C, hCpos, Eventually.of_forall fun x ↦ hC x x₀⟩, fun β hβ ↦ ?_⟩
  have hnhds : I ∈ 𝓝[{x₀}ᶜ] x₀ := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hx₀)
  have hfilt : 𝓝[I \ {x₀}] x₀ = 𝓝[≠] x₀ := by
    rw [sdiff_eq]
    exact nhdsWithin_inter_of_mem hnhds
  rw [hfilt]
  exact hlim x₀ β hβ

/-- A globally precisely `C^{0,\alpha}` function is precisely `C^{0,\alpha}` on `Set.univ`. -/
theorem IsPreciselyHolder.isPreciselyHolderAt_univ {α : ℝ} {f : ℝ → ℝ}
    (hf : IsPreciselyHolder α f) (x₀ : ℝ) : IsPreciselyHolderAt α univ f x₀ :=
  hf.isPreciselyHolderAt_of_mem_interior (by simp)

/-- A function that is precisely `C^{0,\alpha}` at `x₀` relative to `I` is continuous within `I`
at `x₀`. -/
theorem IsPreciselyHolderAt.continuousWithinAt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) : ContinuousWithinAt f I x₀ := by
  obtain ⟨hα, _, ⟨C, _, hbound⟩, _⟩ := isPreciselyHolderAt_iff_exists_bound.1 hf
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun x : ℝ ↦ C * |x - x₀| ^ α) (𝓝[I] x₀) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ |x - x₀|) (𝓝[I] x₀) (𝓝 0) := by
      have h := ((continuous_sub_right x₀).abs.tendsto x₀).mono_left
        (nhdsWithin_le_nhds (s := I) (a := x₀))
      simpa only [sub_self, abs_zero] using h
    simpa only [mul_zero] using (h0.rpow_const_nhds_zero hα).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  simpa only [Real.norm_eq_abs] using hbound

/-- A function that is precisely `C^{0,\alpha}` at `x₀` relative to `I` is continuous at `x₀`
whenever `x₀ ∈ interior I`. -/
theorem IsPreciselyHolderAt.continuousAt_of_mem_interior {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hx₀ : x₀ ∈ interior I) :
    ContinuousAt f x₀ :=
  hf.continuousWithinAt.continuousAt (mem_interior_iff_mem_nhds.1 hx₀)

/-- A globally precisely `C^{0,\alpha}` function is continuous on `ℝ`. -/
theorem IsPreciselyHolder.continuous {α : ℝ} {f : ℝ → ℝ} (hf : IsPreciselyHolder α f) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x₀ ↦
    (hf.isPreciselyHolderAt_univ x₀).continuousAt_of_mem_interior (by simp)

/-- Scaling a precisely `C^{0,\alpha}` function at `x₀` by a nonzero constant `c ≠ 0` preserves
being precisely `C^{0,\alpha}` at `x₀`. -/
theorem IsPreciselyHolderAt.const_mul {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ c : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) (hc : c ≠ 0) :
    IsPreciselyHolderAt α I (fun x ↦ c * f x) x₀ := by
  obtain ⟨hα, hx₀, ⟨C, hCpos, hbound⟩, hlim⟩ := isPreciselyHolderAt_iff_exists_bound.1 hf
  refine isPreciselyHolderAt_iff_exists_bound.2 ⟨hα, hx₀, ⟨|c| * C, by positivity, ?_⟩, ?_⟩
  · refine hbound.mono fun x hx ↦ ?_
    calc |c * f x - c * f x₀| = |c| * |f x - f x₀| := by rw [← mul_sub, abs_mul]
      _ ≤ |c| * (C * |x - x₀| ^ α) := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
      _ = |c| * C * |x - x₀| ^ α := (mul_assoc _ _ _).symm
  · intro β hβ
    rw [limsup_ofReal_eq_top_iff]
    intro M
    have hfreq := (limsup_ofReal_eq_top_iff.1 (hlim β hβ)) (M / |c|)
    refine hfreq.mono fun x hx ↦ ?_
    have hcpos : 0 < |c| := abs_pos.2 hc
    calc M = |c| * (M / |c|) := (mul_div_cancel₀ M hcpos.ne').symm
      _ < |c| * (|f x - f x₀| / |x - x₀| ^ β) := mul_lt_mul_of_pos_left hx hcpos
      _ = |c * f x - c * f x₀| / |x - x₀| ^ β := by
        rw [mul_div_assoc', ← abs_mul, mul_sub]

/-- Negating a precisely `C^{0,\alpha}` function at `x₀` preserves the property. -/
theorem IsPreciselyHolderAt.neg {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) : IsPreciselyHolderAt α I (fun x ↦ -f x) x₀ := by
  simpa only [neg_one_mul] using hf.const_mul (neg_ne_zero.2 one_ne_zero)

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, then `0 < α`. -/
theorem IsPreciselyHolderAt.pos {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) : 0 < α := hf.1

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, then `x₀ ∈ I`. -/
theorem IsPreciselyHolderAt.mem {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) : x₀ ∈ I := hf.2.1

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, then the `α`-difference
quotient has finite `limsup` along `𝓝[I \ {x₀}] x₀`. -/
theorem IsPreciselyHolderAt.limsup_lt_top {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ α)) (𝓝[I \ {x₀}] x₀) < ⊤ :=
  hf.2.2.1

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, then for any `β > α` the
`β`-difference quotient has `limsup` equal to `⊤` along `𝓝[I \ {x₀}] x₀`. -/
theorem IsPreciselyHolderAt.limsup_eq_top {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) {β : ℝ} (hβ : α < β) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β)) (𝓝[I \ {x₀}] x₀) = ⊤ :=
  hf.2.2.2 β hβ

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, there exists `C > 0` bounding
`|f x - f x₀| ≤ C * |x - x₀| ^ α` eventually along `𝓝[I] x₀`. -/
theorem IsPreciselyHolderAt.exists_bound {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[I] x₀, |f x - f x₀| ≤ C * |x - x₀| ^ α :=
  (isPreciselyHolderAt_iff_exists_bound.1 hf).2.2.1

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, then for any `β > α` and
`M : ℝ`, the `β`-difference quotient frequently exceeds `M` along `𝓝[I \ {x₀}] x₀`. -/
theorem IsPreciselyHolderAt.frequently_gt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) {β : ℝ} (hβ : α < β) (M : ℝ) :
    ∃ᶠ x in 𝓝[I \ {x₀}] x₀, M < |f x - f x₀| / |x - x₀| ^ β :=
  limsup_ofReal_eq_top_iff.1 (hf.limsup_eq_top hβ) M

/-- If `f` is globally precisely `C^{0,\alpha}`, then `0 < α`. -/
theorem IsPreciselyHolder.pos {α : ℝ} {f : ℝ → ℝ} (hf : IsPreciselyHolder α f) : 0 < α :=
  hf.1

/-- If `f` is globally precisely `C^{0,\alpha}`, then `f` satisfies a global `α`-Hölder bound
with some positive constant. -/
theorem IsPreciselyHolder.exists_bound {α : ℝ} {f : ℝ → ℝ} (hf : IsPreciselyHolder α f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ α :=
  hf.2.1

/-- If `f` is globally precisely `C^{0,\alpha}`, then at every `y : ℝ` and `β > α`, the
`β`-difference quotient has `limsup` equal to `⊤` along `𝓝[≠] y`. -/
theorem IsPreciselyHolder.limsup_eq_top {α : ℝ} {f : ℝ → ℝ}
    (hf : IsPreciselyHolder α f) (y : ℝ) {β : ℝ} (hβ : α < β) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f y| / |x - y| ^ β)) (𝓝[≠] y) = ⊤ :=
  hf.2.2 y β hβ

/-- If `f` is precisely `C^{0,\alpha}` at `x₀` relative to `I`, then `x₀` is an accumulation
point of `I`. -/
theorem IsPreciselyHolderAt.accPt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsPreciselyHolderAt α I f x₀) : AccPt x₀ (𝓟 I) := by
  rw [accPt_principal_iff_nhdsWithin, neBot_iff]
  intro hbot
  have htop := hf.limsup_eq_top (lt_add_one α)
  rw [hbot, Filter.limsup_bot] at htop
  exact ENNReal.zero_ne_top htop

end BasicAPI

section NonDiff

/-- A function that is precisely `C^{0,\alpha}` at `x₀` relative to `I` with `α < 1` is not
differentiable within `I` at `x₀`. -/
theorem IsPreciselyHolderAt.not_differentiableWithinAt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1) :
    ¬ DifferentiableWithinAt ℝ f I x₀ := by
  intro hdiff
  obtain ⟨C, hC⟩ := hdiff.isBigO_sub.bound
  have hbound : ∀ᶠ x in 𝓝[I \ {x₀}] x₀, |f x - f x₀| / |x - x₀| ^ (1 : ℝ) ≤ C := by
    have hsub : 𝓝[I \ {x₀}] x₀ ≤ 𝓝[I] x₀ := nhdsWithin_mono _ Set.sdiff_subset
    filter_upwards [hsub hC, self_mem_nhdsWithin] with x hx hmem
    have hpos : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hmem.2)
    rw [Real.rpow_one, div_le_iff₀ hpos]
    simpa only [Real.norm_eq_abs] using hx
  have hlt : Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ (1 : ℝ)))
      (𝓝[I \ {x₀}] x₀) < ⊤ :=
    limsup_ofReal_lt_top_iff.2 ⟨C, hbound⟩
  exact hlt.ne (hf.limsup_eq_top hα)

/-- A function that is precisely `C^{0,\alpha}` at `x₀` relative to `Icc a b` with `α < 1` is not
differentiable within `Icc a b` at `x₀`. -/
theorem IsPreciselyHolderAt.not_differentiableWithinAt_Icc {α a b : ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α (Icc a b) f x₀) (hα : α < 1) :
    ¬ DifferentiableWithinAt ℝ f (Icc a b) x₀ :=
  hf.not_differentiableWithinAt hα

/-- A function that is precisely `C^{0,\alpha}` at `x₀` relative to any set `I` with `α < 1` is
not differentiable at `x₀`. -/
theorem IsPreciselyHolderAt.not_differentiableAt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1) :
    ¬ DifferentiableAt ℝ f x₀ :=
  fun hdiff ↦ hf.not_differentiableWithinAt hα hdiff.differentiableWithinAt

/-- A globally precisely `C^{0,\alpha}` function with `α < 1` is nowhere differentiable on `ℝ`. -/
theorem IsPreciselyHolder.not_differentiableAt {α : ℝ} {f : ℝ → ℝ}
    (hf : IsPreciselyHolder α f) (hα : α < 1) (x₀ : ℝ) :
    ¬ DifferentiableAt ℝ f x₀ :=
  (hf.isPreciselyHolderAt_univ x₀).not_differentiableAt hα

end NonDiff

section PerturbationAndSum

private lemma isPreciselyHolderAt_add_of_eventually_le_rpow {α₁ θ C₂ : ℝ} {I : Set ℝ}
    {f₁ f₂ : ℝ → ℝ} {x₀ : ℝ} (hf₁ : IsPreciselyHolderAt α₁ I f₁ x₀) (hθ : α₁ < θ)
    (hC₂ : 0 ≤ C₂) (hf₂ : ∀ᶠ x in 𝓝[I] x₀, |f₂ x - f₂ x₀| ≤ C₂ * |x - x₀| ^ θ) :
    IsPreciselyHolderAt α₁ I (fun x ↦ f₁ x + f₂ x) x₀ := by
  have hα₁ : 0 < α₁ := hf₁.pos
  have hθ_pos : 0 < θ := hα₁.trans hθ
  obtain ⟨C₁, hC₁, hf₁_bound⟩ := hf₁.exists_bound
  have hball1 : ∀ᶠ x in 𝓝[I] x₀, |x - x₀| < 1 := by
    have hnhds : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ one_pos
    filter_upwards [nhdsWithin_le_nhds hnhds] with x hx
    simpa only [Metric.mem_ball, Real.dist_eq] using hx
  refine isPreciselyHolderAt_iff_exists_bound.2 ⟨hα₁, hf₁.mem, ⟨C₁ + C₂, by linarith, ?_⟩, ?_⟩
  · filter_upwards [hf₁_bound, hf₂, hball1] with x hx₁ hx₂ hbx
    have hrpow : |x - x₀| ^ θ ≤ |x - x₀| ^ α₁ :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hbx.le hα₁.le hθ.le
    calc |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)|
        = |(f₁ x - f₁ x₀) + (f₂ x - f₂ x₀)| := by ring_nf
      _ ≤ |f₁ x - f₁ x₀| + |f₂ x - f₂ x₀| := abs_add_le _ _
      _ ≤ C₁ * |x - x₀| ^ α₁ + C₂ * |x - x₀| ^ θ := add_le_add hx₁ hx₂
      _ ≤ C₁ * |x - x₀| ^ α₁ + C₂ * |x - x₀| ^ α₁ := by gcongr
      _ = (C₁ + C₂) * |x - x₀| ^ α₁ := by ring
  · intro β hβ
    rw [limsup_ofReal_eq_top_iff]
    intro M
    let β₀ : ℝ := min β ((α₁ + θ) / 2)
    have hα₁β₀ : α₁ < β₀ := lt_min hβ (by linarith)
    have hβ₀θ : β₀ < θ := (min_le_right _ _).trans_lt (by linarith)
    have hβ₀β : β₀ ≤ β := min_le_left _ _
    have hβ₀_pos : 0 < β₀ := hα₁.trans hα₁β₀
    have hsub : 𝓝[I \ {x₀}] x₀ ≤ 𝓝[I] x₀ := nhdsWithin_mono _ Set.sdiff_subset
    have hev : ∀ᶠ x in 𝓝[I \ {x₀}] x₀,
        |f₁ x - f₁ x₀| / |x - x₀| ^ β₀ - C₂ ≤
          |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| / |x - x₀| ^ β := by
      filter_upwards [hsub hf₂, hsub hball1, self_mem_nhdsWithin] with x hx₂ hbx hmem
      have hne : x ≠ x₀ := hmem.2
      have hpos : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hne)
      have hp0 : 0 < |x - x₀| ^ β₀ := Real.rpow_pos_of_pos hpos β₀
      have hpβ : 0 < |x - x₀| ^ β := Real.rpow_pos_of_pos hpos β
      have hrpow_β : |x - x₀| ^ β ≤ |x - x₀| ^ β₀ :=
        Real.rpow_le_rpow_of_exponent_ge hpos hbx.le hβ₀β
      have hrpow_θ : |x - x₀| ^ θ ≤ |x - x₀| ^ β₀ :=
        Real.rpow_le_rpow_of_exponent_ge hpos hbx.le hβ₀θ.le
      have hrem : |f₂ x - f₂ x₀| / |x - x₀| ^ β₀ ≤ C₂ := by
        rw [div_le_iff₀ hp0]
        calc |f₂ x - f₂ x₀| ≤ C₂ * |x - x₀| ^ θ := hx₂
          _ ≤ C₂ * |x - x₀| ^ β₀ := by gcongr
      have htri : |f₁ x - f₁ x₀| ≤ |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| + |f₂ x - f₂ x₀| := by
        have heq : f₁ x - f₁ x₀ = ((f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)) - (f₂ x - f₂ x₀) := by ring
        rw [heq]
        exact abs_sub _ _
      have hdiv1 : |f₁ x - f₁ x₀| / |x - x₀| ^ β₀ ≤
          |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| / |x - x₀| ^ β₀ + C₂ := by
        calc |f₁ x - f₁ x₀| / |x - x₀| ^ β₀
            ≤ (|(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| + |f₂ x - f₂ x₀|) / |x - x₀| ^ β₀ :=
              div_le_div_of_nonneg_right htri hp0.le
          _ = |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| / |x - x₀| ^ β₀ +
              |f₂ x - f₂ x₀| / |x - x₀| ^ β₀ := add_div _ _ _
          _ ≤ |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| / |x - x₀| ^ β₀ + C₂ :=
              add_le_add_right hrem _
      have hdiv2 : |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| / |x - x₀| ^ β₀ ≤
          |(f₁ x + f₂ x) - (f₁ x₀ + f₂ x₀)| / |x - x₀| ^ β :=
        div_le_div_of_nonneg_left (abs_nonneg _) hpβ hrpow_β
      linarith
    have hfreq := (hf₁.frequently_gt hα₁β₀ (M + C₂)).and_eventually hev
    exact hfreq.mono fun x hx ↦ by linarith [hx.1, hx.2]

/-- Adding a function `g` that is differentiable within `I` at `x₀` to a function `f` that is
precisely `C^{0,\alpha}` at `x₀` relative to `I` with `α < 1` preserves being precisely
`C^{0,\alpha}` at `x₀` relative to `I`. -/
theorem IsPreciselyHolderAt.add_differentiableWithinAt {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableWithinAt ℝ g I x₀) :
    IsPreciselyHolderAt α I (fun x ↦ f x + g x) x₀ := by
  obtain ⟨C, hCpos, hC⟩ := hg.isBigO_sub.exists_pos
  have hbound : ∀ᶠ x in 𝓝[I] x₀, |g x - g x₀| ≤ C * |x - x₀| ^ (1 : ℝ) := by
    filter_upwards [hC.bound] with x hx
    simpa only [Real.norm_eq_abs, Real.rpow_one] using hx
  exact isPreciselyHolderAt_add_of_eventually_le_rpow hf hα hCpos.le hbound

/-- Adding a function `f` that is precisely `C^{0,\alpha}` at `x₀` relative to `I` with `α < 1` to
a function `g` that is differentiable within `I` at `x₀` yields a function that is precisely
`C^{0,\alpha}` at `x₀` relative to `I`. -/
theorem IsPreciselyHolderAt.differentiableWithinAt_add {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableWithinAt ℝ g I x₀) :
    IsPreciselyHolderAt α I (fun x ↦ g x + f x) x₀ := by
  simpa only [add_comm] using hf.add_differentiableWithinAt hα hg

/-- Adding a function `g` differentiable at `x₀` to a function `f` that is precisely `C^{0,\alpha}`
at `x₀` relative to `I` with `α < 1` preserves being precisely `C^{0,\alpha}` at `x₀` relative
to `I`. -/
theorem IsPreciselyHolderAt.add_differentiableAt {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableAt ℝ g x₀) :
    IsPreciselyHolderAt α I (fun x ↦ f x + g x) x₀ :=
  hf.add_differentiableWithinAt hα hg.differentiableWithinAt

/-- Adding a function `f` that is precisely `C^{0,\alpha}` at `x₀` relative to `I` with `α < 1` to
a function `g` differentiable at `x₀` yields a function that is precisely `C^{0,\alpha}` at `x₀`
relative to `I`. -/
theorem IsPreciselyHolderAt.differentiableAt_add {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableAt ℝ g x₀) :
    IsPreciselyHolderAt α I (fun x ↦ g x + f x) x₀ :=
  hf.differentiableWithinAt_add hα hg.differentiableWithinAt

/-- The sum of two functions that are precisely `C^{0,\alpha₁}` and `C^{0,\alpha₂}` at `x₀`
relative to `I` with `α₁ < α₂` is precisely `C^{0,\alpha₁}` at `x₀` relative to `I`. -/
theorem IsPreciselyHolderAt.add {α₁ α₂ : ℝ} {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} {x₀ : ℝ}
    (hα : α₁ < α₂) (hf₁ : IsPreciselyHolderAt α₁ I f₁ x₀)
    (hf₂ : IsPreciselyHolderAt α₂ I f₂ x₀) :
    IsPreciselyHolderAt α₁ I (fun x ↦ f₁ x + f₂ x) x₀ := by
  obtain ⟨C₂, hC₂pos, hC₂⟩ := hf₂.exists_bound
  exact isPreciselyHolderAt_add_of_eventually_le_rpow hf₁ hα hC₂pos.le hC₂

/-- A finite nonempty sum of functions that are precisely `C^{0,\alpha j}` at `x₀` relative to `I`
with pairwise distinct exponents `α j` is precisely `C^{0,\min α}` at `x₀` relative to `I`. -/
theorem IsPreciselyHolderAt.sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {α : ι → ℝ} (hα : (s : Set ι).Pairwise (fun i j ↦ α i ≠ α j))
    {I : Set ℝ} {f : ι → ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ j ∈ s, IsPreciselyHolderAt (α j) I (f j) x₀) :
    IsPreciselyHolderAt (s.inf' hs α) I (fun x ↦ ∑ j ∈ s, f j x) x₀ := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image α hs
  have hinf : s.inf' hs α = α i₀ :=
    le_antisymm (Finset.inf'_le α hi₀) (Finset.le_inf' hs α hmin)
  rw [hinf]
  let t : Finset ι := s.erase i₀
  have hsum : ∀ x : ℝ, (∑ j ∈ s, f j x) = f i₀ x + ∑ j ∈ t, f j x :=
    fun x ↦ (Finset.add_sum_erase s (fun j ↦ f j x) hi₀).symm
  simp_rw [hsum]
  by_cases ht : t.Nonempty
  · let θ : ℝ := t.inf' ht α
    have hθ : α i₀ < θ := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hjs : j ∈ s := Finset.mem_of_mem_erase hj
      have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact lt_of_le_of_ne (hmin j hjs) (hα hi₀ hjs hne)
    choose! C hCpos hC using fun j (hj : j ∈ t) ↦ (hf j (Finset.mem_of_mem_erase hj)).exists_bound
    have hCsum : 0 ≤ ∑ j ∈ t, C j := Finset.sum_nonneg fun j hj ↦ (hCpos j hj).le
    have hball1 : ∀ᶠ x in 𝓝[I] x₀, |x - x₀| < 1 := by
      have hnhds : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ one_pos
      filter_upwards [nhdsWithin_le_nhds hnhds] with x hx
      simpa only [Metric.mem_ball, Real.dist_eq] using hx
    have hfall : ∀ᶠ x in 𝓝[I] x₀, ∀ j ∈ t, |f j x - f j x₀| ≤ C j * |x - x₀| ^ α j :=
      (Filter.eventually_all_finset t).2 hC
    have hbound : ∀ᶠ x in 𝓝[I] x₀,
        |(∑ j ∈ t, f j x) - (∑ j ∈ t, f j x₀)| ≤ (∑ j ∈ t, C j) * |x - x₀| ^ θ := by
      filter_upwards [hfall, hball1] with x hfx hbx
      calc |(∑ j ∈ t, f j x) - (∑ j ∈ t, f j x₀)|
          = |∑ j ∈ t, (f j x - f j x₀)| := by rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ j ∈ t, |f j x - f j x₀| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ t, C j * |x - x₀| ^ α j := Finset.sum_le_sum fun j hj ↦ hfx j hj
        _ ≤ ∑ j ∈ t, C j * |x - x₀| ^ θ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hθj : θ ≤ α j := Finset.inf'_le α hj
          have hθpos : 0 < θ := (hf i₀ hi₀).pos.trans hθ
          have hrpow : |x - x₀| ^ α j ≤ |x - x₀| ^ θ :=
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hbx.le hθpos.le hθj
          exact mul_le_mul_of_nonneg_left hrpow (hCpos j hj).le
        _ = (∑ j ∈ t, C j) * |x - x₀| ^ θ := (Finset.sum_mul _ _ _).symm
    exact isPreciselyHolderAt_add_of_eventually_le_rpow (hf i₀ hi₀) hθ hCsum hbound
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    simp only [ht, Finset.sum_empty, add_zero]
    exact hf i₀ hi₀

end PerturbationAndSum

section Composition

private lemma exists_deriv_abs_eq_between {u : ℝ → ℝ} {s : Set ℝ} (hu : ContinuousOn u s)
    (hdiff : DifferentiableOn ℝ u s) {x x₀ : ℝ} (hne : x ≠ x₀)
    (hsub : Icc (min x x₀) (max x x₀) ⊆ s) :
    ∃ ξ ∈ Ioo (min x x₀) (max x x₀),
      |u x - u x₀| = |deriv u ξ| * |x - x₀| ∧ |ξ - x₀| ≤ |x - x₀| := by
  have hlt : min x x₀ < max x x₀ := min_lt_max.2 hne
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hlt (hu.mono hsub)
    (hdiff.mono (Ioo_subset_Icc_self.trans hsub))
  have hne' : max x x₀ - min x x₀ ≠ 0 := sub_ne_zero.2 hlt.ne'
  have hdiff_eq : |u (max x x₀) - u (min x x₀)| = |u x - u x₀| := by
    rcases le_total x x₀ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
    · rw [max_eq_left hle, min_eq_right hle]
  have hlen : max x x₀ - min x x₀ = |x - x₀| := by
    rcases le_total x x₀ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
  have h1 : u (max x x₀) - u (min x x₀) = deriv u ξ * (max x x₀ - min x x₀) := by
    rw [hslope, div_mul_cancel₀ _ hne']
  have heq : |u x - u x₀| = |deriv u ξ| * |x - x₀| := by
    rw [← hdiff_eq, h1, abs_mul, abs_of_pos (sub_pos.2 hlt), hlen]
  have hdist : |ξ - x₀| ≤ |x - x₀| := by
    rw [abs_sub_le_iff]
    rcases le_total x x₀ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hξ
      rw [abs_of_nonpos (sub_nonpos.2 hle)]
      constructor <;> linarith [hξ.1, hξ.2]
    · rw [min_eq_right hle, max_eq_left hle] at hξ
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      constructor <;> linarith [hξ.1, hξ.2]
  exact ⟨ξ, hξ, heq, hdist⟩

/-- If `u` is `C^1` on `J` with `x₀ ∈ interior J`, maps `J` into `I`, and satisfies
`deriv u x₀ ≠ 0`, and if `f` is precisely `C^{0,\alpha}` at `u x₀` relative to `I`, then `f ∘ u`
is precisely `C^{0,\alpha}` at `x₀` relative to `J`. -/
theorem IsPreciselyHolderAt.comp_of_deriv_ne_zero {α : ℝ} {I J : Set ℝ} {f u : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f (u x₀)) (hx₀ : x₀ ∈ interior J)
    (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J) (hderiv : deriv u x₀ ≠ 0) :
    IsPreciselyHolderAt α J (f ∘ u) x₀ := by
  have hu_int : ContDiffOn ℝ 1 u (interior J) := hu.mono interior_subset
  have hcont_int : ContinuousOn u (interior J) := hu_int.continuousOn
  have hdiff_int : DifferentiableOn ℝ u (interior J) := hu_int.differentiableOn one_ne_zero
  have hcont_deriv : ContinuousOn (deriv u) (interior J) :=
    hu_int.continuousOn_deriv_of_isOpen isOpen_interior le_rfl
  have hcontAt_deriv : ContinuousAt (deriv u) x₀ :=
    hcont_deriv.continuousAt (isOpen_interior.mem_nhds hx₀)
  let c₀ : ℝ := |deriv u x₀|
  have hc₀ : 0 < c₀ := abs_pos.2 hderiv
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 hcontAt_deriv (c₀ / 2) (half_pos hc₀)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx₀)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let C : ℝ := max (2 / c₀) (2 * c₀)
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  have hCinv : C⁻¹ ≤ c₀ / 2 := by
    rw [inv_le_comm₀ hC (half_pos hc₀)]
    calc (c₀ / 2)⁻¹ = 2 / c₀ := by ring
      _ ≤ C := le_max_left _ _
  have hCupper : (3 / 2 : ℝ) * c₀ ≤ C :=
    le_trans (by linarith) (le_max_right (2 / c₀) (2 * c₀))
  have hsub_int : Ioo (x₀ - δ) (x₀ + δ) ⊆ interior J := by
    intro x hx
    refine hball₂ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx.1, hx.2, min_le_right δ₁ δ₂]
  have hderiv_bounds : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), C⁻¹ ≤ |deriv u x| ∧ |deriv u x| ≤ C := by
    intro x hx
    have hx₁ : dist x x₀ < δ₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx.1, hx.2, min_le_left δ₁ δ₂]
    have hdx : |deriv u x - deriv u x₀| < c₀ / 2 := by
      simpa only [Real.dist_eq] using hball₁ hx₁
    have hlow : c₀ / 2 < |deriv u x| := by
      have htri : c₀ ≤ |deriv u x₀ - deriv u x| + |deriv u x| := by
        simpa only [c₀, sub_add_cancel] using abs_add_le (deriv u x₀ - deriv u x) (deriv u x)
      rw [abs_sub_comm] at htri
      linarith
    have hup : |deriv u x| < (3 / 2 : ℝ) * c₀ := by
      have htri : |deriv u x| ≤ |deriv u x - deriv u x₀| + c₀ := by
        simpa only [c₀, sub_add_cancel] using abs_add_le (deriv u x - deriv u x₀) (deriv u x₀)
      linarith
    exact ⟨hCinv.trans hlow.le, hup.le.trans hCupper⟩
  have hderiv_sign : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ),
      (0 < deriv u x₀ → C⁻¹ ≤ deriv u x) ∧ (deriv u x₀ < 0 → deriv u x ≤ -C⁻¹) := by
    intro x hx
    have hx₁ : dist x x₀ < δ₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx.1, hx.2, min_le_left δ₁ δ₂]
    have hdx : |deriv u x - deriv u x₀| < c₀ / 2 := by
      simpa only [Real.dist_eq] using hball₁ hx₁
    rw [abs_sub_lt_iff] at hdx
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have hc₀_eq : c₀ = deriv u x₀ := abs_of_pos hpos
      linarith [hdx.2, hCinv]
    · have hc₀_eq : c₀ = -deriv u x₀ := abs_of_neg hneg
      linarith [hdx.1, hCinv]
  have hbilip : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ),
      C⁻¹ * |x - x₀| ≤ |u x - u x₀| ∧ |u x - u x₀| ≤ C * |x - x₀| := by
    intro x hx
    rcases eq_or_ne x x₀ with rfl | hne
    · simp
    · have hmin : x₀ - δ < min x x₀ := lt_min hx.1 (by linarith)
      have hmax : max x x₀ < x₀ + δ := max_lt hx.2 (by linarith)
      have hsub_oo : Icc (min x x₀) (max x x₀) ⊆ Ioo (x₀ - δ) (x₀ + δ) :=
        fun z hz ↦ ⟨hmin.trans_le hz.1, hz.2.trans_lt hmax⟩
      obtain ⟨ξ, hξ, heq, _⟩ :=
        exists_deriv_abs_eq_between hcont_int hdiff_int hne (hsub_oo.trans hsub_int)
      have hξ' : ξ ∈ Ioo (x₀ - δ) (x₀ + δ) := hsub_oo (Ioo_subset_Icc_self hξ)
      rw [heq]
      obtain ⟨hl, hu'⟩ := hderiv_bounds ξ hξ'
      exact ⟨mul_le_mul_of_nonneg_right hl (abs_nonneg _),
        mul_le_mul_of_nonneg_right hu' (abs_nonneg _)⟩
  have hivt : ∀ r : ℝ, 0 < r → r < δ →
      Icc (u x₀ - C⁻¹ * r) (u x₀ + C⁻¹ * r) ⊆ u '' Icc (x₀ - r) (x₀ + r) := by
    intro r hr hrδ
    have hsub_l : Icc (x₀ - r) x₀ ⊆ Ioo (x₀ - δ) (x₀ + δ) :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hsub_r : Icc x₀ (x₀ + r) ⊆ Ioo (x₀ - δ) (x₀ + δ) :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hsub_all : Icc (x₀ - r) (x₀ + r) ⊆ Ioo (x₀ - δ) (x₀ + δ) :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_deriv_eq_slope u (by linarith : x₀ - r < x₀)
      (hcont_int.mono (hsub_l.trans hsub_int))
      (hdiff_int.mono (Ioo_subset_Icc_self.trans (hsub_l.trans hsub_int)))
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_deriv_eq_slope u (by linarith : x₀ < x₀ + r)
      (hcont_int.mono (hsub_r.trans hsub_int))
      (hdiff_int.mono (Ioo_subset_Icc_self.trans (hsub_r.trans hsub_int)))
    have hξ₁' : ξ₁ ∈ Ioo (x₀ - δ) (x₀ + δ) := hsub_l (Ioo_subset_Icc_self hξ₁)
    have hξ₂' : ξ₂ ∈ Ioo (x₀ - δ) (x₀ + δ) := hsub_r (Ioo_subset_Icc_self hξ₂)
    have hcont_all : ContinuousOn u (Icc (x₀ - r) (x₀ + r)) :=
      hcont_int.mono (hsub_all.trans hsub_int)
    rcases lt_or_gt_of_ne hderiv with hneg | hpos
    · have hs₁ : deriv u ξ₁ ≤ -C⁻¹ := (hderiv_sign ξ₁ hξ₁').2 hneg
      have hs₂ : deriv u ξ₂ ≤ -C⁻¹ := (hderiv_sign ξ₂ hξ₂').2 hneg
      have hu1 : u x₀ + C⁻¹ * r ≤ u (x₀ - r) := by
        rw [hslope₁, show x₀ - (x₀ - r) = r from by ring, div_le_iff₀ hr] at hs₁
        linarith
      have hu2 : u (x₀ + r) ≤ u x₀ - C⁻¹ * r := by
        rw [hslope₂, show (x₀ + r) - x₀ = r from by ring, div_le_iff₀ hr] at hs₂
        linarith
      exact (Icc_subset_Icc hu2 hu1).trans (intermediate_value_Icc' (by linarith) hcont_all)
    · have hs₁ : C⁻¹ ≤ deriv u ξ₁ := (hderiv_sign ξ₁ hξ₁').1 hpos
      have hs₂ : C⁻¹ ≤ deriv u ξ₂ := (hderiv_sign ξ₂ hξ₂').1 hpos
      have hu1 : u (x₀ - r) ≤ u x₀ - C⁻¹ * r := by
        rw [hslope₁, show x₀ - (x₀ - r) = r from by ring, le_div_iff₀ hr] at hs₁
        linarith
      have hu2 : u x₀ + C⁻¹ * r ≤ u (x₀ + r) := by
        rw [hslope₂, show (x₀ + r) - x₀ = r from by ring, le_div_iff₀ hr] at hs₂
        linarith
      exact (Icc_subset_Icc hu1 hu2).trans (intermediate_value_Icc (by linarith) hcont_all)
  refine isPreciselyHolderAt_iff_exists_bound.2 ⟨hf.pos, interior_subset hx₀, ?_, ?_⟩
  · obtain ⟨K, hKpos, hK⟩ := hf.exists_bound
    have htend : Tendsto u (𝓝[J] x₀) (𝓝[I] (u x₀)) :=
      (hcont_int.continuousAt (isOpen_interior.mem_nhds hx₀)).continuousWithinAt.tendsto_nhdsWithin
        hmaps
    have hJoo : ∀ᶠ x in 𝓝[J] x₀, x ∈ Ioo (x₀ - δ) (x₀ + δ) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    refine ⟨K * C ^ α, by positivity, ?_⟩
    filter_upwards [htend hK, hJoo] with x hfx hxoo
    have hup : |u x - u x₀| ≤ C * |x - x₀| := (hbilip x hxoo).2
    calc |f (u x) - f (u x₀)| ≤ K * |u x - u x₀| ^ α := hfx
      _ ≤ K * (C * |x - x₀|) ^ α := by gcongr; exact hf.pos.le
      _ = (K * C ^ α) * |x - x₀| ^ α := by
        rw [Real.mul_rpow hC.le (abs_nonneg _), mul_assoc]
  · intro β hβ
    have hβ_pos : 0 < β := hf.pos.trans hβ
    rw [limsup_ofReal_eq_top_iff]
    intro M
    rw [Metric.nhdsWithin_basis_ball.frequently_iff]
    intro r hr
    let r' : ℝ := min (r / 2) (δ / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (half_pos hδ)
    have hr'r : r' < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hr'δ : r' < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hfreq_y := Metric.nhdsWithin_basis_ball.frequently_iff.1
      (hf.frequently_gt hβ (C ^ β * M)) (C⁻¹ * r') (by positivity)
    obtain ⟨y, ⟨hy_ball, hy_mem⟩, hy_gt⟩ := hfreq_y
    have hy_icc : y ∈ Icc (u x₀ - C⁻¹ * r') (u x₀ + C⁻¹ * r') := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hy_ball
      exact ⟨by linarith [hy_ball.2], by linarith [hy_ball.1]⟩
    obtain ⟨x, hx_icc, hux⟩ := hivt r' hr' hr'δ hy_icc
    have hx_oo : x ∈ Ioo (x₀ - δ) (x₀ + δ) :=
      ⟨by linarith [hx_icc.1, hr'δ], by linarith [hx_icc.2, hr'δ]⟩
    have hx_ne : x ≠ x₀ := fun h ↦ hy_mem.2 (hux ▸ h ▸ rfl)
    refine ⟨x, ⟨?_, ⟨interior_subset (hsub_int hx_oo), hx_ne⟩⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx_icc.1, hx_icc.2, hr'r]
    · have hx_pos : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hx_ne)
      have hlow : C⁻¹ * |x - x₀| ≤ |u x - u x₀| := (hbilip x hx_oo).1
      have hrpow : C⁻¹ ^ β * |x - x₀| ^ β ≤ |y - u x₀| ^ β := by
        rw [← hux, ← Real.mul_rpow (inv_nonneg.2 hC.le) hx_pos.le]
        exact Real.rpow_le_rpow (by positivity) hlow hβ_pos.le
      have hdiv : |f y - f (u x₀)| / |y - u x₀| ^ β ≤
          C ^ β * (|f (u x) - f (u x₀)| / |x - x₀| ^ β) := by
        have hp1 : 0 < C⁻¹ ^ β * |x - x₀| ^ β := by positivity
        have hstep : |f y - f (u x₀)| / |y - u x₀| ^ β ≤
            |f (u x) - f (u x₀)| / (C⁻¹ ^ β * |x - x₀| ^ β) := by
          rw [hux]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hp1 hrpow
        refine hstep.trans_eq ?_
        rw [Real.inv_rpow hC.le]
        field_simp
      have hCβ : 0 < C ^ β := Real.rpow_pos_of_pos hC β
      have hlt : C ^ β * M < C ^ β * (|(f ∘ u) x - (f ∘ u) x₀| / |x - x₀| ^ β) :=
        hy_gt.trans_le hdiv
      exact lt_of_mul_lt_mul_left hlt hCβ.le

/-- If `u` is `C^1` on `J` with `x₀ ∈ interior J`, maps `J` into `I`, satisfies a `γ`-Hölder
bound on `derivWithin u J` for `γ ∈ (0, 1]`, and `deriv u x₀ = 0`, and if `f` is precisely
`C^{0,\alpha}` at `u x₀` relative to `I` with `1 / (1 + γ) < α`, then `HasDerivAt (f ∘ u) 0 x₀`. -/
theorem hasDerivAt_comp_of_deriv_eq_zero {I J : Set ℝ} {u f : ℝ → ℝ} {α γ x₀ : ℝ}
    (hx₀ : x₀ ∈ interior J) (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J)
    (hγ : γ ∈ Ioc 0 1) (hα : 1 / (1 + γ) < α)
    (hhold : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ x ∈ J, ∀ y ∈ J, |derivWithin u J x - derivWithin u J y| ≤ ρ * |x - y| ^ γ)
    (hf : IsPreciselyHolderAt α I f (u x₀)) (hderiv : deriv u x₀ = 0) :
    HasDerivAt (f ∘ u) 0 x₀ := by
  obtain ⟨ρ, hρ, hbound_u⟩ := hhold
  have hu_int : ContDiffOn ℝ 1 u (interior J) := hu.mono interior_subset
  have hcont_int : ContinuousOn u (interior J) := hu_int.continuousOn
  have hdiff_int : DifferentiableOn ℝ u (interior J) := hu_int.differentiableOn one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx₀)
  have hsub_int : Ioo (x₀ - δ) (x₀ + δ) ⊆ interior J := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx.1, hx.2]
  have hderiv_at_int : ∀ ξ ∈ interior J, derivWithin u J ξ = deriv u ξ := fun ξ hξ ↦
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hξ)
  have hu_est : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), |u x - u x₀| ≤ ρ * |x - x₀| ^ (1 + γ) := by
    intro x hx
    rcases eq_or_ne x x₀ with rfl | hne
    · have hpos : 0 < 1 + γ := by linarith [hγ.1]
      simp [Real.zero_rpow hpos.ne']
    · have hmin : x₀ - δ < min x x₀ := lt_min hx.1 (by linarith)
      have hmax : max x x₀ < x₀ + δ := max_lt hx.2 (by linarith)
      have hsub_oo : Icc (min x x₀) (max x x₀) ⊆ Ioo (x₀ - δ) (x₀ + δ) :=
        fun z hz ↦ ⟨hmin.trans_le hz.1, hz.2.trans_lt hmax⟩
      have hsub_cc : Icc (min x x₀) (max x x₀) ⊆ interior J := hsub_oo.trans hsub_int
      obtain ⟨ξ, hξ, heq, hξ_dist⟩ := exists_deriv_abs_eq_between hcont_int hdiff_int hne hsub_cc
      have hξ_int : ξ ∈ interior J := hsub_cc (Ioo_subset_Icc_self hξ)
      have hdu : |deriv u ξ| ≤ ρ * |x - x₀| ^ γ := by
        calc |deriv u ξ| = |derivWithin u J ξ - derivWithin u J x₀| := by
              rw [hderiv_at_int ξ hξ_int, hderiv_at_int x₀ hx₀, hderiv, sub_zero]
          _ ≤ ρ * |ξ - x₀| ^ γ := hbound_u ξ (interior_subset hξ_int) x₀ (interior_subset hx₀)
          _ ≤ ρ * |x - x₀| ^ γ := by gcongr; exact hγ.1.le
      have hpos : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hne)
      calc |u x - u x₀| = |deriv u ξ| * |x - x₀| := heq
        _ ≤ (ρ * |x - x₀| ^ γ) * |x - x₀| := mul_le_mul_of_nonneg_right hdu (abs_nonneg _)
        _ = ρ * (|x - x₀| ^ γ * |x - x₀|) := mul_assoc _ _ _
        _ = ρ * |x - x₀| ^ (1 + γ) := by
          rw [add_comm 1 γ, Real.rpow_add hpos, Real.rpow_one]
  obtain ⟨K, hKpos, hK⟩ := hf.exists_bound
  have hcontAt_u : ContinuousAt u x₀ := hcont_int.continuousAt (isOpen_interior.mem_nhds hx₀)
  have htend_u : Tendsto u (𝓝 x₀) (𝓝[I] (u x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hcontAt_u
      (Filter.Eventually.mono (mem_interior_iff_mem_nhds.1 hx₀) fun _ hx ↦ hmaps hx)
  let ε : ℝ := (1 + γ) * α - 1
  have h1γ : 0 < 1 + γ := by linarith [hγ.1]
  have hε : 0 < ε := by
    have hmul : 1 < (1 + γ) * α := by
      have h := (div_lt_iff₀ h1γ).1 hα
      linarith
    linarith
  have hbound_ev : ∀ᶠ x in 𝓝 x₀,
      ‖x - x₀‖⁻¹ * ‖(f ∘ u) x - (f ∘ u) x₀ - (x - x₀) • (0 : ℝ)‖ ≤
        (K * ρ ^ α) * |x - x₀| ^ ε := by
    have hoo_nhds : Ioo (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [htend_u hK, hoo_nhds] with x hfx hxoo
    simp only [smul_zero, sub_zero, Function.comp_apply, Real.norm_eq_abs]
    rcases eq_or_ne x x₀ with rfl | hne
    · simp only [sub_self, abs_zero, inv_zero, mul_zero]
      positivity
    · have hpos : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hne)
      have hu_x : |u x - u x₀| ≤ ρ * |x - x₀| ^ (1 + γ) := hu_est x hxoo
      have hfu : |f (u x) - f (u x₀)| ≤ (K * ρ ^ α) * |x - x₀| ^ ((1 + γ) * α) := by
        calc |f (u x) - f (u x₀)| ≤ K * |u x - u x₀| ^ α := hfx
          _ ≤ K * (ρ * |x - x₀| ^ (1 + γ)) ^ α := by gcongr; exact hf.pos.le
          _ = (K * ρ ^ α) * |x - x₀| ^ ((1 + γ) * α) := by
            rw [Real.mul_rpow hρ (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), mul_assoc]
      calc |x - x₀|⁻¹ * |f (u x) - f (u x₀)|
          ≤ |x - x₀|⁻¹ * ((K * ρ ^ α) * |x - x₀| ^ ((1 + γ) * α)) :=
            mul_le_mul_of_nonneg_left hfu (inv_nonneg.2 hpos.le)
        _ = (K * ρ ^ α) * (|x - x₀| ^ (-1 : ℝ) * |x - x₀| ^ ((1 + γ) * α)) := by
          rw [Real.rpow_neg_one]; ring
        _ = (K * ρ ^ α) * |x - x₀| ^ ε := by
          rw [← Real.rpow_add hpos, show -1 + (1 + γ) * α = ε from by ring]
  have hrhs : Tendsto (fun x : ℝ ↦ (K * ρ ^ α) * |x - x₀| ^ ε) (𝓝 x₀) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ |x - x₀|) (𝓝 x₀) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (continuous_sub_right x₀).abs.tendsto x₀
    simpa only [mul_zero] using (h0.rpow_const_nhds_zero hε).const_mul (K * ρ ^ α)
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ by positivity) hbound_ev

/-- Under the hypotheses of `Real.hasDerivAt_comp_of_deriv_eq_zero`, the composition `f ∘ u` is
differentiable at `x₀`. -/
theorem differentiableAt_comp_of_deriv_eq_zero {I J : Set ℝ} {u f : ℝ → ℝ} {α γ x₀ : ℝ}
    (hx₀ : x₀ ∈ interior J) (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J)
    (hγ : γ ∈ Ioc 0 1) (hα : 1 / (1 + γ) < α)
    (hhold : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ x ∈ J, ∀ y ∈ J, |derivWithin u J x - derivWithin u J y| ≤ ρ * |x - y| ^ γ)
    (hf : IsPreciselyHolderAt α I f (u x₀)) (hderiv : deriv u x₀ = 0) :
    DifferentiableAt ℝ (f ∘ u) x₀ :=
  (hasDerivAt_comp_of_deriv_eq_zero hx₀ hmaps hu hγ hα hhold hf hderiv).differentiableAt

/-- Under the hypotheses of `Real.hasDerivAt_comp_of_deriv_eq_zero`, the derivative of `f ∘ u`
at `x₀` is `0`. -/
theorem deriv_comp_of_deriv_eq_zero {I J : Set ℝ} {u f : ℝ → ℝ} {α γ x₀ : ℝ}
    (hx₀ : x₀ ∈ interior J) (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J)
    (hγ : γ ∈ Ioc 0 1) (hα : 1 / (1 + γ) < α)
    (hhold : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ x ∈ J, ∀ y ∈ J, |derivWithin u J x - derivWithin u J y| ≤ ρ * |x - y| ^ γ)
    (hf : IsPreciselyHolderAt α I f (u x₀)) (hderiv : deriv u x₀ = 0) :
    deriv (f ∘ u) x₀ = 0 :=
  (hasDerivAt_comp_of_deriv_eq_zero hx₀ hmaps hu hγ hα hhold hf hderiv).deriv

end Composition

end Real
