module

public import PaperLib.Analysis.Asymptotics.KaramataInverse

/-!
# De Bruijn Conjugates: Definitions, Uniqueness, Stability, and Witnesses

This module introduces de Bruijn conjugate pairs of slowly varying functions at $+\infty$
(Bingham, Goldie, and Teugels, *Regular Variation*, Definition 1.5.13 and Section 1.5.7),
building on `PaperLib.Analysis.Asymptotics.Karamata` and
`PaperLib.Analysis.Asymptotics.KaramataInverse`:

1. **De Bruijn conjugates (`Asymptotics.IsDeBruijnConjugate`)**: characterization of conjugate
   pairs $(L, L^\#)$ of slowly varying functions satisfying $L(x) L^\#(x L(x)) \to 1$ and
   $L^\#(x) L(x L^\#(x)) \to 1$ as $x \to +\infty$, symmetry, eventual-equality congruence,
   asymptotic-inverse bridge to `Asymptotics.IsAsymptoticInverseAtTop`, uniqueness up to asymptotic
   equivalence (`Asymptotics.IsDeBruijnConjugate.isEquivalent`), stability under asymptotic
   equivalence and positive scaling, one-sided characterization, and polynomial growth/decay bounds.
2. **Inversion criterion and witnesses**: reciprocal criterion giving $L^\# = L^{-1}$ whenever
   $L(x L(x)) \sim L(x)$, together with constant, logarithmic, and exponential witnesses.

## Main declarations

- `Asymptotics.IsDeBruijnConjugate`, `Asymptotics.isDeBruijnConjugate_def`,
  `Asymptotics.isDeBruijnConjugate_iff`, `Asymptotics.IsDeBruijnConjugate.symm`,
  `Asymptotics.IsDeBruijnConjugate.isSlowlyVarying_left`,
  `Asymptotics.IsDeBruijnConjugate.isSlowlyVarying_right`,
  `Asymptotics.IsDeBruijnConjugate.comp_mul_isEquivalent_inv`,
  `Asymptotics.IsDeBruijnConjugate.isEquivalent_inv_comp_mul`,
  `Asymptotics.IsDeBruijnConjugate.isAsymptoticInverseAtTop_of_tendsto`,
  `Asymptotics.IsDeBruijnConjugate.isAsymptoticInverseAtTop`,
  `Asymptotics.IsDeBruijnConjugate.congr_left`, `Asymptotics.IsDeBruijnConjugate.congr_right`,
  `Asymptotics.IsDeBruijnConjugate.isEquivalent_of_tendsto`,
  `Asymptotics.IsDeBruijnConjugate.isEquivalent`, `Asymptotics.IsDeBruijnConjugate.unique`,
  `Asymptotics.IsDeBruijnConjugate.of_isEquivalent_right`,
  `Asymptotics.IsDeBruijnConjugate.of_isEquivalent_left`,
  `Asymptotics.IsDeBruijnConjugate.const_mul`,
  `Asymptotics.isDeBruijnConjugate_of_tendsto_mul_comp`,
  `Asymptotics.IsDeBruijnConjugate.tendsto_rpow_mul_atTop`,
  `Asymptotics.IsDeBruijnConjugate.tendsto_rpow_neg_mul_nhds_zero`.
- `Asymptotics.isDeBruijnConjugate_inv_of_comp_mul_isEquivalent`,
  `Asymptotics.isDeBruijnConjugate_const`, `Asymptotics.isDeBruijnConjugate_one_one`,
  `Asymptotics.isDeBruijnConjugate_log`, `Asymptotics.not_isDeBruijnConjugate_exp`,
  `Asymptotics.not_isDeBruijnConjugate_exp_right`,
  `Asymptotics.exists_isDeBruijnConjugate`, `Asymptotics.exists_not_isDeBruijnConjugate`.

## References

* Natalia Markovich, *Extremes of Sums and Maxima with Application to Random Networks*,
  arXiv:2110.04120 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. De Bruijn Conjugates, Uniqueness, and Stability -/

/-- A pair `(L, LSharp)` of real functions forms a de Bruijn conjugate pair if both are slowly
varying at $+\infty$ and satisfy $L(x) L^\#(x L(x)) \to 1$ and $L^\#(x) L(x L^\#(x)) \to 1$ as
$x \to +\infty$. -/
def IsDeBruijnConjugate (L LSharp : ℝ → ℝ) : Prop :=
  IsSlowlyVarying L ∧ IsSlowlyVarying LSharp ∧
    Tendsto (fun x ↦ L x * LSharp (x * L x)) atTop (𝓝 1) ∧
    Tendsto (fun x ↦ LSharp x * L (x * LSharp x)) atTop (𝓝 1)

/-- Definitional unfolding of `IsDeBruijnConjugate L LSharp`. -/
lemma isDeBruijnConjugate_def (L LSharp : ℝ → ℝ) :
    IsDeBruijnConjugate L LSharp =
      (IsSlowlyVarying L ∧ IsSlowlyVarying LSharp ∧
        Tendsto (fun x ↦ L x * LSharp (x * L x)) atTop (𝓝 1) ∧
        Tendsto (fun x ↦ LSharp x * L (x * LSharp x)) atTop (𝓝 1)) := rfl

/-- Characterization of `IsDeBruijnConjugate L LSharp` by slow variation and the two conjugate
inversion limits at $+\infty$. -/
@[simp, grind =]
lemma isDeBruijnConjugate_iff {L LSharp : ℝ → ℝ} :
    IsDeBruijnConjugate L LSharp ↔
      IsSlowlyVarying L ∧ IsSlowlyVarying LSharp ∧
        Tendsto (fun x ↦ L x * LSharp (x * L x)) atTop (𝓝 1) ∧
        Tendsto (fun x ↦ LSharp x * L (x * LSharp x)) atTop (𝓝 1) := Iff.rfl

/-- Slow variation of the first function in a de Bruijn conjugate pair. -/
lemma IsDeBruijnConjugate.isSlowlyVarying_left {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) : IsSlowlyVarying L := h.1

/-- Slow variation of the second function in a de Bruijn conjugate pair. -/
lemma IsDeBruijnConjugate.isSlowlyVarying_right {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) : IsSlowlyVarying LSharp := h.2.1

/-- Symmetry of the de Bruijn conjugate relation: if `LSharp` is conjugate to `L`, then `L` is
conjugate to `LSharp`. -/
theorem IsDeBruijnConjugate.symm {L LSharp : ℝ → ℝ} (h : IsDeBruijnConjugate L LSharp) :
    IsDeBruijnConjugate LSharp L :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Composing a de Bruijn conjugate along $x L(x)$ yields an asymptotic reciprocal of $L$:
$L^\#(x L(x)) \sim L(x)^{-1}$ as $x \to +\infty$. -/
theorem IsDeBruijnConjugate.comp_mul_isEquivalent_inv {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) :
    (fun x ↦ LSharp (x * L x)) ~[atTop] (fun x ↦ (L x)⁻¹) := by
  refine isEquivalent_of_tendsto_one ?_
  refine h.2.2.1.congr' (h.isSlowlyVarying_left.eventually_ne_zero.mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [div_inv_eq_mul, mul_comm]

/-- Symmetric composition reciprocal: $L(x L^\#(x)) \sim L^\#(x)^{-1}$ as $x \to +\infty$. -/
theorem IsDeBruijnConjugate.isEquivalent_inv_comp_mul {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) :
    (fun x ↦ L (x * LSharp x)) ~[atTop] (fun x ↦ (LSharp x)⁻¹) :=
  h.symm.comp_mul_isEquivalent_inv

private lemma tendsto_id_mul_of_isSlowlyVarying {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : Tendsto (fun x : ℝ ↦ x * L x) atTop atTop :=
  (hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by dsimp only; rw [Real.rpow_one])

/-- Under $x L^\#(x) \to +\infty$, $x \mapsto x L^\#(x)$ is an asymptotic inverse of
$x \mapsto x L(x)$ at $+\infty$. -/
theorem IsDeBruijnConjugate.isAsymptoticInverseAtTop_of_tendsto {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) (htop : Tendsto (fun x ↦ x * LSharp x) atTop atTop) :
    IsAsymptoticInverseAtTop (fun x ↦ x * L x) (fun x ↦ x * LSharp x) := by
  rw [isAsymptoticInverseAtTop_iff]
  refine ⟨htop, isEquivalent_of_tendsto_one ?_⟩
  refine h.2.2.2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply, id_eq]
  field_simp [hx.ne']

/-- If `(L, LSharp)` is a de Bruijn conjugate pair with `LSharp` Borel measurable, then
$x \mapsto x L^\#(x)$ is an asymptotic inverse of $x \mapsto x L(x)$ at $+\infty$. -/
theorem IsDeBruijnConjugate.isAsymptoticInverseAtTop {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) (hmeas : Measurable LSharp) :
    IsAsymptoticInverseAtTop (fun x ↦ x * L x) (fun x ↦ x * LSharp x) :=
  h.isAsymptoticInverseAtTop_of_tendsto
    (tendsto_id_mul_of_isSlowlyVarying h.isSlowlyVarying_right hmeas)

private lemma isDeBruijnConjugate_congr_left_of_tendsto {L₁ L₂ LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L₁ LSharp) (htop : Tendsto (fun x ↦ x * LSharp x) atTop atTop)
    (heq : L₁ =ᶠ[atTop] L₂) : IsDeBruijnConjugate L₂ LSharp := by
  refine ⟨h.isSlowlyVarying_left.congr heq, h.isSlowlyVarying_right, ?_, ?_⟩
  · refine h.2.2.1.congr' (heq.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  · refine h.2.2.2.congr' ((htop.eventually heq).mono fun x hx ↦ ?_)
    dsimp only [Function.comp_apply] at hx ⊢
    rw [hx]

/-- Invariance of `IsDeBruijnConjugate` under eventual equality in the left slot when the right
conjugate is Borel measurable. -/
theorem IsDeBruijnConjugate.congr_left {L₁ L₂ LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L₁ LSharp) (hmeas : Measurable LSharp) (heq : L₁ =ᶠ[atTop] L₂) :
    IsDeBruijnConjugate L₂ LSharp :=
  isDeBruijnConjugate_congr_left_of_tendsto h
    (tendsto_id_mul_of_isSlowlyVarying h.isSlowlyVarying_right hmeas) heq

/-- Invariance of `IsDeBruijnConjugate` under eventual equality in the right slot when the left
function is Borel measurable. -/
theorem IsDeBruijnConjugate.congr_right {L L₁Sharp L₂Sharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L L₁Sharp) (hmeas : Measurable L)
    (heq : L₁Sharp =ᶠ[atTop] L₂Sharp) :
    IsDeBruijnConjugate L L₂Sharp :=
  (h.symm.congr_left hmeas heq).symm

/-- Asymptotic uniqueness of de Bruijn conjugates (divergence-hypothesized form): if $L_1 \sim L_2$
with $L_1$ Borel measurable and $x L_1^\#(x), x L_2^\#(x) \to +\infty$, then
$L_1^\# \sim L_2^\#$. -/
theorem IsDeBruijnConjugate.isEquivalent_of_tendsto {L₁ L₂ L₁Sharp L₂Sharp : ℝ → ℝ}
    (h₁ : IsDeBruijnConjugate L₁ L₁Sharp) (h₂ : IsDeBruijnConjugate L₂ L₂Sharp)
    (hmeas₁ : Measurable L₁) (htop₁ : Tendsto (fun x ↦ x * L₁Sharp x) atTop atTop)
    (htop₂ : Tendsto (fun x ↦ x * L₂Sharp x) atTop atTop) (heq : L₁ ~[atTop] L₂) :
    L₁Sharp ~[atTop] L₂Sharp := by
  let f₁ : ℝ → ℝ := fun x ↦ x * L₁ x
  let f₂ : ℝ → ℝ := fun x ↦ x * L₂ x
  let g₁ : ℝ → ℝ := fun x ↦ x * L₁Sharp x
  let g₂ : ℝ → ℝ := fun x ↦ x * L₂Sharp x
  have hf₁_rv : IsRegularlyVarying f₁ 1 :=
    (h₁.isSlowlyVarying_left.rpow_mul 1).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by dsimp only; rw [Real.rpow_one])
  have hinv₁ := (isAsymptoticInverseAtTop_iff.mp (h₁.isAsymptoticInverseAtTop_of_tendsto htop₁)).2
  have hinv₂ := (isAsymptoticInverseAtTop_iff.mp (h₂.isAsymptoticInverseAtTop_of_tendsto htop₂)).2
  have hf_eq : f₁ ~[atTop] f₂ := IsEquivalent.refl.mul heq
  have hcomp : (fun x ↦ f₁ (g₁ x)) ~[atTop] (fun x ↦ f₁ (g₂ x)) :=
    hinv₁.trans ((hf_eq.comp_tendsto htop₂).trans hinv₂).symm
  have hg_eq : g₁ ~[atTop] g₂ :=
    hf₁_rv.isEquivalent_of_comp_isEquivalent (measurable_id.mul hmeas₁) one_ne_zero
      htop₁ htop₂ hcomp
  refine (hg_eq.div (IsEquivalent.refl (u := id))).congr_left ?_ |>.congr_right ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply, g₁, id_eq]
    exact mul_div_cancel_left₀ _ hx.ne'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply, g₂, id_eq]
    exact mul_div_cancel_left₀ _ hx.ne'

/-- Asymptotic uniqueness of de Bruijn conjugates (Bingham--Goldie--Teugels Theorem 1.5.13): if
$L_1 \sim L_2$ with $L_1$, $L_1^\#$, $L_2^\#$ Borel measurable, and $(L_1, L_1^\#)$,
$(L_2, L_2^\#)$ are de Bruijn conjugate pairs, then $L_1^\# \sim L_2^\#$ as $x \to +\infty$. -/
theorem IsDeBruijnConjugate.isEquivalent {L₁ L₂ L₁Sharp L₂Sharp : ℝ → ℝ}
    (h₁ : IsDeBruijnConjugate L₁ L₁Sharp) (h₂ : IsDeBruijnConjugate L₂ L₂Sharp)
    (hmeas₁ : Measurable L₁) (hmeas₁' : Measurable L₁Sharp) (hmeas₂' : Measurable L₂Sharp)
    (heq : L₁ ~[atTop] L₂) : L₁Sharp ~[atTop] L₂Sharp :=
  h₁.isEquivalent_of_tendsto h₂ hmeas₁
    (tendsto_id_mul_of_isSlowlyVarying h₁.isSlowlyVarying_right hmeas₁')
    (tendsto_id_mul_of_isSlowlyVarying h₂.isSlowlyVarying_right hmeas₂') heq

/-- Any two Borel measurable de Bruijn conjugates of the same Borel measurable slowly varying
function $L$ are asymptotically equivalent as $x \to +\infty$. -/
theorem IsDeBruijnConjugate.unique {L L₁Sharp L₂Sharp : ℝ → ℝ}
    (h₁ : IsDeBruijnConjugate L L₁Sharp) (h₂ : IsDeBruijnConjugate L L₂Sharp)
    (hmeas : Measurable L) (hmeas₁ : Measurable L₁Sharp) (hmeas₂ : Measurable L₂Sharp) :
    L₁Sharp ~[atTop] L₂Sharp :=
  h₁.isEquivalent h₂ hmeas hmeas₁ hmeas₂ IsEquivalent.refl

private lemma isEquivalent_comp_of_isSlowlyVarying {L f g : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) (hg : Tendsto g atTop atTop) (hfg : f ~[atTop] g) :
    (fun x ↦ L (f x)) ~[atTop] (fun x ↦ L (g x)) := by
  have hdiv : Tendsto (fun x ↦ f x / g x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg.eventually_ne_atTop 0)).mp hfg
  refine isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div hmeas (a := 1 / 2) (b := 2) (by norm_num)) ε hε)
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (hg.eventually (eventually_ge_atTop (max Y 1))).and <|
    hdiv.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hg_ge, hmem⟩ := hX x hx
  have hg_pos : 0 < g x := zero_lt_one.trans_le ((le_max_right _ _).trans hg_ge)
  have hstep := hY (g x) ((le_max_left _ _).trans hg_ge) (f x / g x) hmem
  rwa [div_mul_cancel₀ _ hg_pos.ne', dist_comm] at hstep

/-- Stability of `IsDeBruijnConjugate` under asymptotic equivalence in the right slot: if
`(L, LSharp)` is a Borel measurable de Bruijn conjugate pair and `L' ~[atTop] LSharp`, then
`(L, L')` is also a de Bruijn conjugate pair. -/
theorem IsDeBruijnConjugate.of_isEquivalent_right {L LSharp L' : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) (hmeasL : Measurable L) (hmeasS : Measurable LSharp)
    (heq : L' ~[atTop] LSharp) : IsDeBruijnConjugate L L' := by
  have hL := h.isSlowlyVarying_left
  have hS := h.isSlowlyVarying_right
  have hf_top : Tendsto (fun x ↦ x * L x) atTop atTop :=
    tendsto_id_mul_of_isSlowlyVarying hL hmeasL
  have hg_top : Tendsto (fun x ↦ x * LSharp x) atTop atTop :=
    tendsto_id_mul_of_isSlowlyVarying hS hmeasS
  have hdiv : Tendsto (fun x ↦ L' x / LSharp x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hS.eventually_ne_zero).mp heq
  have hg_eq : (fun x ↦ x * L' x) ~[atTop] (fun x ↦ x * LSharp x) := IsEquivalent.refl.mul heq
  have hL_comp : Tendsto (fun x ↦ L (x * L' x) / L (x * LSharp x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg_top.eventually hL.eventually_ne_zero)).mp
      (isEquivalent_comp_of_isSlowlyVarying hL hmeasL hg_top hg_eq)
  refine ⟨hL, hS.of_isEquivalent heq, ?_, ?_⟩
  · have hmul := h.2.2.1.mul (hdiv.comp hf_top)
    rw [mul_one] at hmul
    refine hmul.congr' ((hf_top.eventually hS.eventually_ne_zero).mono fun x hx ↦ ?_)
    dsimp only [Function.comp_apply] at hx ⊢
    calc L x * LSharp (x * L x) * (L' (x * L x) / LSharp (x * L x))
        = L x * (LSharp (x * L x) / LSharp (x * L x)) * L' (x * L x) := by ring
      _ = L x * L' (x * L x) := by rw [div_self hx, mul_one]
  · have hmul := (hdiv.mul h.2.2.2).mul hL_comp
    rw [one_mul, mul_one] at hmul
    refine hmul.congr' ((hS.eventually_ne_zero.and (hg_top.eventually hL.eventually_ne_zero)).mono
      fun x ⟨hxS, hxL⟩ ↦ ?_)
    calc (L' x / LSharp x) * (LSharp x * L (x * LSharp x)) * (L (x * L' x) / L (x * LSharp x))
        = L' x * (LSharp x / LSharp x) * (L (x * LSharp x) / L (x * LSharp x)) *
            L (x * L' x) := by ring
      _ = L' x * L (x * L' x) := by rw [div_self hxS, div_self hxL, mul_one, mul_one]

/-- Stability of `IsDeBruijnConjugate` under asymptotic equivalence in the left slot. -/
theorem IsDeBruijnConjugate.of_isEquivalent_left {L₁ L₂ LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L₁ LSharp) (hmeasL : Measurable L₁) (hmeasS : Measurable LSharp)
    (heq : L₂ ~[atTop] L₁) : IsDeBruijnConjugate L₂ LSharp :=
  (h.symm.of_isEquivalent_right hmeasS hmeasL heq).symm

/-- Scaling invariance of de Bruijn conjugates: if `(L, LSharp)` is a Borel measurable de Bruijn
conjugate pair and $c > 0$, then `(fun x ↦ c * L x, fun x ↦ c⁻¹ * LSharp x)` is also a de Bruijn
conjugate pair. -/
theorem IsDeBruijnConjugate.const_mul {L LSharp : ℝ → ℝ} (h : IsDeBruijnConjugate L LSharp)
    (hmeasL : Measurable L) (hmeasS : Measurable LSharp) {c : ℝ} (hc : 0 < c) :
    IsDeBruijnConjugate (fun x ↦ c * L x) (fun x ↦ c⁻¹ * LSharp x) := by
  have hL := h.isSlowlyVarying_left
  have hS := h.isSlowlyVarying_right
  have hf_top : Tendsto (fun x ↦ x * L x) atTop atTop :=
    tendsto_id_mul_of_isSlowlyVarying hL hmeasL
  have hg_top : Tendsto (fun x ↦ x * LSharp x) atTop atTop :=
    tendsto_id_mul_of_isSlowlyVarying hS hmeasS
  refine ⟨hL.const_mul hc, hS.const_mul (inv_pos.mpr hc), ?_, ?_⟩
  · have hmul := h.2.2.1.mul ((hS.tendsto_div hc).comp hf_top)
    rw [mul_one] at hmul
    refine hmul.congr' ((hf_top.eventually hS.eventually_ne_zero).mono fun x hx ↦ ?_)
    dsimp only [Function.comp_apply] at hx ⊢
    calc L x * LSharp (x * L x) * (LSharp (c * (x * L x)) / LSharp (x * L x))
        = (c * c⁻¹) * L x * (LSharp (x * L x) / LSharp (x * L x)) *
            LSharp (x * (c * L x)) := by
          rw [mul_inv_cancel₀ hc.ne', show x * (c * L x) = c * (x * L x) by ring]; ring
      _ = (c * L x) * (c⁻¹ * LSharp (x * (c * L x))) := by
          rw [div_self hx, mul_one]; ring
  · have hmul := h.2.2.2.mul ((hL.tendsto_div (inv_pos.mpr hc)).comp hg_top)
    rw [mul_one] at hmul
    refine hmul.congr' ((hg_top.eventually hL.eventually_ne_zero).mono fun x hx ↦ ?_)
    dsimp only [Function.comp_apply] at hx ⊢
    calc LSharp x * L (x * LSharp x) * (L (c⁻¹ * (x * LSharp x)) / L (x * LSharp x))
        = (c⁻¹ * c) * LSharp x * (L (x * LSharp x) / L (x * LSharp x)) *
            L (x * (c⁻¹ * LSharp x)) := by
          rw [inv_mul_cancel₀ hc.ne', show x * (c⁻¹ * LSharp x) = c⁻¹ * (x * LSharp x) by ring]
          ring
      _ = (c⁻¹ * LSharp x) * (c * L (x * (c⁻¹ * LSharp x))) := by
          rw [div_self hx, mul_one]; ring

/-- One-sided characterization for Borel measurable slowly varying functions: if $L$ and $L^\#$ are
Borel measurable slowly varying functions satisfying $L(x) L^\#(x L(x)) \to 1$ as $x \to +\infty$,
then $(L, L^\#)$ is a de Bruijn conjugate pair. -/
theorem isDeBruijnConjugate_of_tendsto_mul_comp {L LSharp : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hLSharp : IsSlowlyVarying LSharp)
    (hmeasL : Measurable L) (hmeasS : Measurable LSharp)
    (hlim : Tendsto (fun x ↦ L x * LSharp (x * L x)) atTop (𝓝 1)) :
    IsDeBruijnConjugate L LSharp := by
  let f : ℝ → ℝ := fun x ↦ x * L x
  let g : ℝ → ℝ := fun x ↦ x * LSharp x
  have hf_top : Tendsto f atTop atTop := tendsto_id_mul_of_isSlowlyVarying hL hmeasL
  have hg_top : Tendsto g atTop atTop := tendsto_id_mul_of_isSlowlyVarying hLSharp hmeasS
  have hg_rv : IsRegularlyVarying g 1 :=
    (hLSharp.rpow_mul 1).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by dsimp only; rw [Real.rpow_one])
  have hgf : (fun x ↦ g (f x)) ~[atTop] id := by
    refine isEquivalent_of_tendsto_one ?_
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Pi.div_apply, g, f, id_eq]
    field_simp [hx.ne']
  have hcomp : (fun y ↦ g (f (g y))) ~[atTop] g := hgf.comp_tendsto hg_top
  have hfg : (fun y ↦ f (g y)) ~[atTop] id :=
    hg_rv.isEquivalent_of_comp_isEquivalent (measurable_id.mul hmeasS) one_ne_zero
      (hf_top.comp hg_top) tendsto_id hcomp
  refine ⟨hL, hLSharp, hlim, ?_⟩
  have hq := (isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp hfg
  refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply, f, g, id_eq]
  field_simp [hx.ne']

/-- Polynomial growth of a Borel measurable de Bruijn conjugate: $x^\varepsilon L^\#(x) \to +\infty$
for every $\varepsilon > 0$. -/
theorem IsDeBruijnConjugate.tendsto_rpow_mul_atTop {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) (hmeas : Measurable LSharp) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ ε * LSharp x) atTop atTop :=
  h.isSlowlyVarying_right.tendsto_rpow_mul_atTop hmeas hε

/-- Polynomial decay of a Borel measurable de Bruijn conjugate: $x^{-\varepsilon} L^\#(x) \to 0$
for every $\varepsilon > 0$. -/
theorem IsDeBruijnConjugate.tendsto_rpow_neg_mul_nhds_zero {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) (hmeas : Measurable LSharp) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ (-ε) * LSharp x) atTop (𝓝 0) :=
  h.isSlowlyVarying_right.tendsto_rpow_neg_mul_nhds_zero hmeas hε

/-! ### 2. Self-Reciprocal Criterion and Concrete Witnesses -/

/-- Reciprocal de Bruijn conjugate criterion: if $L$ is Borel measurable and slowly varying and
satisfies $L(x L(x)) \sim L(x)$ as $x \to +\infty$, then $L^{-1}$ is a de Bruijn conjugate of
$L$. -/
theorem isDeBruijnConjugate_inv_of_comp_mul_isEquivalent {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) (heq : (fun x ↦ L (x * L x)) ~[atTop] L) :
    IsDeBruijnConjugate L (fun x ↦ (L x)⁻¹) := by
  refine isDeBruijnConjugate_of_tendsto_mul_comp hL hL.inv hmeas hmeas.inv ?_
  have hq : Tendsto (fun x ↦ L x / L (x * L x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      ((tendsto_id_mul_of_isSlowlyVarying hL hmeas).eventually hL.eventually_ne_zero)).mp heq.symm
  exact hq.congr fun x ↦ (div_eq_mul_inv _ _).symm

/-- Constant witness: for every $c > 0$, $(x \mapsto c, x \mapsto c^{-1})$ is a de Bruijn
conjugate pair. -/
theorem isDeBruijnConjugate_const {c : ℝ} (hc : 0 < c) :
    IsDeBruijnConjugate (fun _ ↦ c) (fun _ ↦ c⁻¹) :=
  ⟨isSlowlyVarying_const hc, isSlowlyVarying_const (inv_pos.mpr hc),
    by simpa only [mul_inv_cancel₀ hc.ne'] using tendsto_const_nhds,
    by simpa only [inv_mul_cancel₀ hc.ne'] using tendsto_const_nhds⟩

/-- Unit constant witness: `(fun _ ↦ 1, fun _ ↦ 1)` is a de Bruijn conjugate pair. -/
theorem isDeBruijnConjugate_one_one : IsDeBruijnConjugate (fun _ ↦ 1) (fun _ ↦ 1) := by
  simpa only [inv_one] using isDeBruijnConjugate_const zero_lt_one

/-- Nontrivial logarithmic witness: `(Real.log, fun x ↦ (Real.log x)⁻¹)` is a de Bruijn
conjugate pair. -/
theorem isDeBruijnConjugate_log : IsDeBruijnConjugate Real.log (fun x ↦ (Real.log x)⁻¹) := by
  refine isDeBruijnConjugate_inv_of_comp_mul_isEquivalent isSlowlyVarying_log Real.measurable_log ?_
  refine isEquivalent_of_tendsto_one ?_
  have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.log (Real.log x) / Real.log x) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, add_zero] using
      tendsto_const_nhds.add (hlog_div.comp Real.tendsto_log_atTop)
  refine h1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  dsimp only [Pi.div_apply]
  rw [Real.log_mul hx_pos.ne' hlog_pos.ne', add_div, div_self hlog_pos.ne']

/-- Non-tautology witness: the exponential function `Real.exp` has no de Bruijn conjugate. -/
theorem not_isDeBruijnConjugate_exp (LSharp : ℝ → ℝ) : ¬ IsDeBruijnConjugate Real.exp LSharp :=
  fun h ↦ not_isSlowlyVarying_exp h.isSlowlyVarying_left

/-- Symmetric non-tautology witness: no function has `Real.exp` as a de Bruijn conjugate. -/
theorem not_isDeBruijnConjugate_exp_right (L : ℝ → ℝ) : ¬ IsDeBruijnConjugate L Real.exp :=
  fun h ↦ not_isSlowlyVarying_exp h.isSlowlyVarying_right

/-- Non-vacuity witness for `IsDeBruijnConjugate`. -/
theorem exists_isDeBruijnConjugate : ∃ L LSharp : ℝ → ℝ, IsDeBruijnConjugate L LSharp :=
  ⟨Real.log, fun x ↦ (Real.log x)⁻¹, isDeBruijnConjugate_log⟩

/-- Non-tautology witness for `IsDeBruijnConjugate`. -/
theorem exists_not_isDeBruijnConjugate : ∃ L LSharp : ℝ → ℝ, ¬ IsDeBruijnConjugate L LSharp :=
  ⟨Real.exp, fun _ ↦ 1, not_isDeBruijnConjugate_exp _⟩

end Asymptotics
