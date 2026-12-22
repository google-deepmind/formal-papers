module

public import PaperLib.Topology.FixedPoint.ChoudhuryGauge
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Ansari $C$-Class Functions and Contraction Absorption Inequalities

This module develops Ansari's class $\mathcal{C}$ of two-variable $C$-class control functions on
$[0, \infty)^2$ (`IsCClassFunction`), its pointed subclass $\mathcal{C}_0$ vanishing at $(0, 0)$
(`IsPointedCClassFunction`), sequential limit-elimination and Choudhury-gauge contraction
absorption inequalities, convex-combination, lattice, and zero-detecting composition closure
properties, and the canonical subtractive, linear, rational-power, and logarithmic families
together with sharp parameter classifications and the failure of the unparenthesized quotient
$(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ on $[0, \infty)^2$.

## Main declarations

- `IsCClassFunction`, `isCClassFunction_iff`, `IsCClassFunction.lt_left`,
  `IsCClassFunction.map_zero_left_le`, `IsCClassFunction.right_eq_zero_of_tendsto_le`,
  `isCClassFunction_comp_toNNReal_iff`: Ansari $C$-class functions on $[0, \infty)^2$, strict
  contraction on $(0, \infty)^2$, sequential fixed-point elimination, and `ℝ≥0` bridge.
- `IsPointedCClassFunction`, `isPointedCClassFunction_iff`,
  `IsPointedCClassFunction.map_zero_left_eq_zero_iff`: Ansari's pointed subclass $\mathcal{C}_0$
  where $f(0, 0) = 0$, separated from $\mathcal{C}$ by shifted subtractive witnesses.
- `IsCClassFunction.convex_add`, `IsCClassFunction.finset_sum_mul`,
  `IsCClassFunction.comp_right_of_zero_iff`,
  `IsCClassFunction.continuousOn_comp_isZeroDetecting2`,
  `IsCClassFunction.eq_left_imp_comp_isZeroDetecting2`,
  `IsCClassFunction.continuousOn_comp_isZeroDetecting3`,
  `IsCClassFunction.eq_left_imp_comp_isZeroDetecting3`,
  `IsCClassFunction.comp_isChoudhuryGauge_right`: domination, convexity, lattice, and composition
  closure properties.
- `IsCClassFunction.le_div_one_sub_rpow_mul_of_le_apply_choudhuryGauge`,
  `IsCClassFunction.le_two_rpow_div_one_sub_rpow_mul_of_le_apply_choudhuryGauge`,
  `IsCClassFunction.eq_zero_of_le_apply_choudhuryGauge_mul`: step-absorption and fixed-point
  elimination inequalities for Choudhury-gauged $C$-class contractions.
- `isCClassFunction_sub_of_zero_iff`, `isCClassFunction_sub`, `isCClassFunction_const_mul_iff`,
  `isCClassFunction_div_one_add_rpow_iff`: canonical subtractive, linear, and rational-power
  $C$-class families with exact parameter characterizations.
- `ansariLogBaseCClass`, `isCClassFunction_ansariLogBaseCClass`, `ansariLogCClass`,
  `isCClassFunction_ansariLogCClass`, `logAddRpowDivOneAdd`,
  `not_isCClassFunction_logAddRpowDivOneAdd`, `isCClassFunction_logAddRpowDivOneAdd_iff`:
  Ansari's base-$a$ and natural-logarithm $C$-class families and complete refutation of the
  unparenthesized quotient $(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ on $[0, \infty)^2$.

## References

* D. K. Patel, P. R. Patle, L. Budhia, D. Gopal, *Coincidence point results involving a
  generalized class of simulation functions*, arXiv:1708.05693 (2017) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

section CClassDefinitions

open Set Filter
open scoped NNReal

/-- A two-variable real function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is an *Ansari
$C$-class function* on $[0, \infty)^2$ if $\mathrm{uncurry}\,f$ is continuous on $[0, \infty)^2$,
$f(s, t) \le s$ for all $s, t \ge 0$, and $f(s, t) = s$ implies $s = 0$ or $t = 0$ for all
$s, t \ge 0$. -/
def IsCClassFunction (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ici 0) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, f s t ≤ s) ∧
    ∀ s ≥ 0, ∀ t ≥ 0, f s t = s → s = 0 ∨ t = 0

/-- Unfolding characterization of `IsCClassFunction f`. -/
@[grind =]
lemma isCClassFunction_iff {f : ℝ → ℝ → ℝ} :
    IsCClassFunction f ↔
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ici 0) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, f s t ≤ s) ∧
        ∀ s ≥ 0, ∀ t ≥ 0, f s t = s → s = 0 ∨ t = 0 :=
  Iff.rfl

/-- Every $C$-class function is jointly continuous on $[0, \infty)^2$. -/
theorem IsCClassFunction.continuousOn {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) :
    ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ici 0) :=
  hf.1

/-- Every $C$-class function satisfies $f(s, t) \le s$ for all $s, t \ge 0$. -/
theorem IsCClassFunction.le_left {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : f s t ≤ s :=
  hf.2.1 s hs t ht

/-- If a $C$-class function satisfies $f(s, t) = s$ with $s, t \ge 0$, then $s = 0$ or $t = 0$. -/
theorem IsCClassFunction.eq_left_imp {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (heq : f s t = s) : s = 0 ∨ t = 0 :=
  hf.2.2 s hs t ht heq

/-- Equivalence between `IsCClassFunction` on $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$
(extended from $\mathbb{R}_{\ge 0}^2$ via `Real.toNNReal`) and continuous functions
$f_0 : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0} \to \mathbb{R}$ satisfying $f_0(s, t) \le s$
and $f_0(s, t) = s \implies s = 0 \lor t = 0$. -/
theorem isCClassFunction_comp_toNNReal_iff (f₀ : ℝ≥0 → ℝ≥0 → ℝ) :
    IsCClassFunction (fun s t : ℝ ↦ f₀ (Real.toNNReal s) (Real.toNNReal t)) ↔
      Continuous (Function.uncurry f₀) ∧
        (∀ s t : ℝ≥0, f₀ s t ≤ (s : ℝ)) ∧
        ∀ s t : ℝ≥0, f₀ s t = (s : ℝ) → s = 0 ∨ t = 0 := by
  constructor
  · rintro ⟨hcont, hle, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · have hemb : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
        (NNReal.continuous_coe.comp continuous_fst).prodMk
          (NNReal.continuous_coe.comp continuous_snd)
      have hcomp := hcont.comp_continuous hemb fun p : ℝ≥0 × ℝ≥0 ↦ ⟨p.1.val_nonneg, p.2.val_nonneg⟩
      exact hcomp.congr fun p ↦ by simp [Function.uncurry, Real.toNNReal_coe]
    · intro s t
      simpa [Real.toNNReal_coe] using hle s.val s.val_nonneg t.val t.val_nonneg
    · intro s t hst
      rcases heq s.val s.val_nonneg t.val t.val_nonneg
          (by simpa [Real.toNNReal_coe] using hst) with hs0 | ht0
      · exact Or.inl (NNReal.coe_eq_zero.mp hs0)
      · exact Or.inr (NNReal.coe_eq_zero.mp ht0)
  · rintro ⟨hcont, hle, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · have hproj : Continuous (fun p : ℝ × ℝ ↦ (Real.toNNReal p.1, Real.toNNReal p.2)) :=
        (continuous_real_toNNReal.comp continuous_fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd)
      exact (hcont.comp hproj).continuousOn
    · intro s hs t _
      simpa [Real.coe_toNNReal s hs] using hle (Real.toNNReal s) (Real.toNNReal t)
    · intro s hs t ht hst
      have hst' : f₀ (Real.toNNReal s) (Real.toNNReal t) = (Real.toNNReal s : ℝ) := by
        rwa [Real.coe_toNNReal s hs]
      rcases heq (Real.toNNReal s) (Real.toNNReal t) hst' with hs0 | ht0
      · exact Or.inl (le_antisymm (Real.toNNReal_eq_zero.mp hs0) hs)
      · exact Or.inr (le_antisymm (Real.toNNReal_eq_zero.mp ht0) ht)

/-- A two-variable real function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ belongs to
Ansari's pointed subclass $\mathcal{C}_0$ (`IsPointedCClassFunction`) if it is a $C$-class
function on $[0, \infty)^2$ satisfying $f(0, 0) = 0$. -/
def IsPointedCClassFunction (f : ℝ → ℝ → ℝ) : Prop :=
  IsCClassFunction f ∧ f 0 0 = 0

/-- Unfolding characterization of `IsPointedCClassFunction f`. -/
@[grind =]
lemma isPointedCClassFunction_iff {f : ℝ → ℝ → ℝ} :
    IsPointedCClassFunction f ↔ IsCClassFunction f ∧ f 0 0 = 0 :=
  Iff.rfl

/-- Every pointed $C$-class function in $\mathcal{C}_0$ is a $C$-class function in $\mathcal{C}$. -/
theorem IsPointedCClassFunction.isCClassFunction {f : ℝ → ℝ → ℝ}
    (hf : IsPointedCClassFunction f) : IsCClassFunction f :=
  hf.1

/-- Every pointed $C$-class function vanishes at $(0, 0)$. -/
theorem IsPointedCClassFunction.map_zero {f : ℝ → ℝ → ℝ}
    (hf : IsPointedCClassFunction f) : f 0 0 = 0 :=
  hf.2

/-- Congruence of `IsCClassFunction` under pointwise agreement on $[0, \infty)^2$. -/
theorem IsCClassFunction.congr {f₁ f₂ : ℝ → ℝ → ℝ} (hf : IsCClassFunction f₁)
    (heq : ∀ s ≥ 0, ∀ t ≥ 0, f₁ s t = f₂ s t) : IsCClassFunction f₂ := by
  refine ⟨hf.continuousOn.congr fun p hp ↦ (heq p.1 hp.1 p.2 hp.2).symm,
    fun s hs t ht ↦ heq s hs t ht ▸ hf.le_left hs ht,
    fun s hs t ht hst ↦ hf.eq_left_imp hs ht ((heq s hs t ht).trans hst)⟩

/-- Pointwise agreement on $[0, \infty)^2$ preserves `IsCClassFunction` in both directions. -/
theorem isCClassFunction_congr {f₁ f₂ : ℝ → ℝ → ℝ}
    (heq : ∀ s ≥ 0, ∀ t ≥ 0, f₁ s t = f₂ s t) :
    IsCClassFunction f₁ ↔ IsCClassFunction f₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr fun s hs t ht ↦ (heq s hs t ht).symm⟩

/-- Strict contraction on the open positive quadrant: if $f$ is a $C$-class function and
$s > 0$, $t > 0$, then $f(s, t) < s$. -/
theorem IsCClassFunction.lt_left {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : f s t < s := by
  refine lt_of_le_of_ne (hf.le_left hs.le ht.le) fun heq ↦ ?_
  rcases hf.eq_left_imp hs.le ht.le heq with hs0 | ht0
  · exact hs.ne' hs0
  · exact ht.ne' ht0

/-- If $f$ is a $C$-class function, $s > 0$, $t \ge 0$, and $f(s, t) = s$, then $t = 0$. -/
theorem IsCClassFunction.eq_zero_of_pos_of_eq_left {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (heq : f s t = s) : t = 0 :=
  (hf.eq_left_imp hs.le ht heq).resolve_left hs.ne'

/-- If $f$ is a $C$-class function, $s \ge 0$, $t > 0$, and $f(s, t) = s$, then $s = 0$. -/
theorem IsCClassFunction.left_eq_zero_of_pos_of_eq_left {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (heq : f s t = s) : s = 0 :=
  (hf.eq_left_imp hs ht.le heq).resolve_right ht.ne'

/-- Along the left boundary $s = 0$, every $C$-class function satisfies $f(0, t) \le 0$ for all
$t \ge 0$. -/
theorem IsCClassFunction.map_zero_left_le {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {t : ℝ} (ht : 0 ≤ t) : f 0 t ≤ 0 :=
  hf.le_left le_rfl ht

/-- Every $C$-class function satisfies $f(0, 0) \le 0$. -/
theorem IsCClassFunction.map_zero_zero_le {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) :
    f 0 0 ≤ 0 :=
  hf.map_zero_left_le le_rfl

/-- For any $C$-class function $f$, $f(0, 0) = 0$ holds if and only if $0 \le f(0, 0)$. -/
theorem IsCClassFunction.map_zero_zero_eq_zero_iff {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) :
    f 0 0 = 0 ↔ 0 ≤ f 0 0 :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hf.map_zero_zero_le h⟩

/-- Congruence of `IsPointedCClassFunction` under pointwise agreement on $[0, \infty)^2$. -/
theorem IsPointedCClassFunction.congr {f₁ f₂ : ℝ → ℝ → ℝ} (hf : IsPointedCClassFunction f₁)
    (heq : ∀ s ≥ 0, ∀ t ≥ 0, f₁ s t = f₂ s t) : IsPointedCClassFunction f₂ :=
  ⟨hf.isCClassFunction.congr heq, (heq 0 le_rfl 0 le_rfl).symm.trans hf.map_zero⟩

/-- Pointwise agreement on $[0, \infty)^2$ preserves `IsPointedCClassFunction` in both
directions. -/
theorem isPointedCClassFunction_congr {f₁ f₂ : ℝ → ℝ → ℝ}
    (heq : ∀ s ≥ 0, ∀ t ≥ 0, f₁ s t = f₂ s t) :
    IsPointedCClassFunction f₁ ↔ IsPointedCClassFunction f₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr fun s hs t ht ↦ (heq s hs t ht).symm⟩

/-- For any pointed $C$-class function $f \in \mathcal{C}_0$ and $t \ge 0$, $f(0, t) = 0$ holds
if and only if $0 \le f(0, t)$. -/
theorem IsPointedCClassFunction.map_zero_left_eq_zero_iff {f : ℝ → ℝ → ℝ}
    (hf : IsPointedCClassFunction f) {t : ℝ} (ht : 0 ≤ t) :
    f 0 t = 0 ↔ 0 ≤ f 0 t :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (hf.isCClassFunction.map_zero_left_le ht) h⟩

/-- If a pointed $C$-class function satisfies $f(0, t) \ne 0$ for some $t > 0$, then
$f(0, t) < 0$. -/
theorem IsPointedCClassFunction.map_zero_left_neg_of_pos {f : ℝ → ℝ → ℝ}
    (hf : IsPointedCClassFunction f) {t : ℝ} (ht : 0 < t) (hne : f 0 t ≠ 0) :
    f 0 t < 0 :=
  lt_of_le_of_ne (hf.isCClassFunction.map_zero_left_le ht.le) hne

/-- Shifted subtractive maps $(s, t) \mapsto s - t - c$ with $c > 0$ belong to Ansari's class
$\mathcal{C}$ despite having $f(0, 0) = -c < 0$. -/
theorem isCClassFunction_sub_add_neg_const {c : ℝ} (hc : 0 < c) :
    IsCClassFunction (fun s t : ℝ ↦ s - t - c) :=
  ⟨((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn,
    fun _ _ _ _ ↦ by linarith, fun _ _ _ _ heq ↦ False.elim (by linarith)⟩

/-- Shifted subtractive maps $(s, t) \mapsto s - t - c$ with $c > 0$ do not belong to Ansari's
pointed subclass $\mathcal{C}_0$, demonstrating the strict inclusion
$\mathcal{C}_0 \subsetneq \mathcal{C}$. -/
theorem not_isPointedCClassFunction_sub_add_neg_const {c : ℝ} (hc : 0 < c) :
    ¬ IsPointedCClassFunction (fun s t : ℝ ↦ s - t - c) := fun hf ↦ by
  have h0 := hf.map_zero
  linarith

end CClassDefinitions

section CClassLimitAndAbsorption

open Set Filter

/-- Sequential fixed-point elimination for $C$-class functions (right argument): if $s_n \ge 0$ and
$t_n \ge 0$ eventually along a proper filter $l$, $s_n \to L > 0$, $t_n \to M \ge 0$, and
eventually $a_n \le f(s_n, t_n)$ with $a_n \to L$, then $M = 0$. -/
theorem IsCClassFunction.right_eq_zero_of_tendsto_le {α : Type*} {l : Filter α} [l.NeBot]
    {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) {a s t : α → ℝ} {L M : ℝ}
    (hs0 : ∀ᶠ n in l, 0 ≤ s n) (ht0 : ∀ᶠ n in l, 0 ≤ t n) (hL : 0 < L) (hM : 0 ≤ M)
    (ha : Tendsto a l (nhds L)) (hs : Tendsto s l (nhds L)) (ht : Tendsto t l (nhds M))
    (hle : ∀ᶠ n in l, a n ≤ f (s n) (t n)) : M = 0 := by
  have hcont := hf.continuousOn (L, M) ⟨hL.le, hM⟩
  have hprod : Tendsto (fun n ↦ (s n, t n)) l (nhdsWithin (L, M) (Ici 0 ×ˢ Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs.prodMk_nhds ht) (hs0.and ht0)
  have hf_lim : Tendsto (fun n ↦ f (s n) (t n)) l (nhds (f L M)) := hcont.tendsto.comp hprod
  have hf_eq : f L M = L :=
    le_antisymm (hf.le_left hL.le hM) (le_of_tendsto_of_tendsto ha hf_lim hle)
  exact hf.eq_zero_of_pos_of_eq_left hL hM hf_eq

/-- Symmetric sequential elimination (left argument): if $s_n \ge 0$ and $t_n \ge 0$ eventually
along a proper filter $l$, $s_n \to L \ge 0$, $t_n \to M > 0$, and eventually
$a_n \le f(s_n, t_n)$ with $a_n \to L$, then $L = 0$. -/
theorem IsCClassFunction.left_eq_zero_of_tendsto_le {α : Type*} {l : Filter α} [l.NeBot]
    {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) {a s t : α → ℝ} {L M : ℝ}
    (hs0 : ∀ᶠ n in l, 0 ≤ s n) (ht0 : ∀ᶠ n in l, 0 ≤ t n) (hL : 0 ≤ L) (hM : 0 < M)
    (ha : Tendsto a l (nhds L)) (hs : Tendsto s l (nhds L)) (ht : Tendsto t l (nhds M))
    (hle : ∀ᶠ n in l, a n ≤ f (s n) (t n)) : L = 0 := by
  by_contra hL0
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  exact hM.ne' (hf.right_eq_zero_of_tendsto_le hs0 ht0 hLpos hM.le ha hs ht hle)

/-- Limit-zero elimination: if $(u_n)_{n \ge 0}$ and $(t_n)_{n \ge 0}$ are nonnegative sequences
satisfying $u_n \to L$, $t_n \to L$, and $u_{n+1} \le f(u_n, t_n)$ for all $n \in \mathbb{N}$,
then $L = 0$. -/
theorem IsCClassFunction.eq_zero_of_tendsto_of_le_apply {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {u t : ℕ → ℝ} {L : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (ht0 : ∀ n, 0 ≤ t n)
    (hu : Tendsto u atTop (nhds L)) (ht : Tendsto t atTop (nhds L))
    (hle : ∀ n, u (n + 1) ≤ f (u n) (t n)) : L = 0 := by
  have hL0 : 0 ≤ L := ge_of_tendsto' hu hu0
  by_contra hne
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
  exact hLpos.ne' (hf.right_eq_zero_of_tendsto_le (Eventually.of_forall hu0)
    (Eventually.of_forall ht0) hLpos hL0 ((tendsto_add_atTop_iff_nat 1).mpr hu) hu ht
    (Eventually.of_forall hle))

/-- One-step sequential squeeze to zero: if $(u_n)_{n \ge 0}$ and $(t_n)_{n \ge 0}$ are
nonnegative sequences with $u_n \to L$, $t_n \to L$, and $u_{n+1} \le f(u_n, t_n)$ for all
$n \in \mathbb{N}$, then $u_n \to 0$. -/
theorem IsCClassFunction.tendsto_zero_of_tendsto_of_le_apply {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {u t : ℕ → ℝ} {L : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (ht0 : ∀ n, 0 ≤ t n)
    (hu : Tendsto u atTop (nhds L)) (ht : Tendsto t atTop (nhds L))
    (hle : ∀ n, u (n + 1) ≤ f (u n) (t n)) :
    Tendsto u atTop (nhds 0) := by
  rwa [hf.eq_zero_of_tendsto_of_le_apply hu0 ht0 hu ht hle] at hu

/-- Two-term step absorption under a $C$-class function and a Choudhury gauge: if
$f \in \mathcal{C}$, $F$ is a Choudhury gauge of degree $s$, $\delta \in [0, 1)$, $a, b, w \ge 0$,
and $F(b) \le f(F(\delta(a + b)), w)$, then $F(b) \le \frac{\delta^s}{1 - \delta^s} F(a)$. -/
theorem IsCClassFunction.le_div_one_sub_rpow_mul_of_le_apply_choudhuryGauge
    {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {δ a b w : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hle : F b ≤ f (F (δ * (a + b))) w) :
    F b ≤ δ ^ s / (1 - δ ^ s) * F a := by
  have harg : 0 ≤ F (δ * (a + b)) := hF.map_nonneg (mul_nonneg hδ0 (add_nonneg ha hb))
  exact hF.le_div_one_sub_rpow_mul_of_le_map_mul_add hδ0 hδ1 ha hb
    (hle.trans (hf.le_left harg hw))

/-- Three-term step absorption under a $C$-class function and a Choudhury gauge: if
$f \in \mathcal{C}$, $F$ is a Choudhury gauge of degree $s$, $\delta \in [0, 1)$,
$a, b, c, w \ge 0$ with $c \le a$, and $F(b) \le f(F(\delta(a + b + c)), w)$, then
$F(b) \le \frac{2^s \delta^s}{1 - \delta^s} F(a)$. -/
theorem IsCClassFunction.le_two_rpow_div_one_sub_rpow_mul_of_le_apply_choudhuryGauge
    {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {δ a b c w : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hca : c ≤ a) (hw : 0 ≤ w) (hle : F b ≤ f (F (δ * (a + b + c))) w) :
    F b ≤ 2 ^ s * δ ^ s / (1 - δ ^ s) * F a := by
  have h1 : 0 < 1 - δ ^ s := sub_pos.mpr (hF.rpow_lt_one hδ0 hδ1)
  have hsum0 : 0 ≤ a + b + c := by positivity
  have harg : 0 ≤ F (δ * (a + b + c)) := hF.map_nonneg (mul_nonneg hδ0 hsum0)
  have hle_two : a + b + c ≤ 2 * a + b := by linarith
  have hstep : F b ≤ δ ^ s * (2 ^ s * F a + F b) := by
    calc
      F b ≤ f (F (δ * (a + b + c))) w := hle
      _ ≤ F (δ * (a + b + c)) := hf.le_left harg hw
      _ ≤ F (δ * (2 * a + b)) :=
        hF.monotoneOn (mul_nonneg hδ0 hsum0) (mul_nonneg hδ0 (by positivity))
          (mul_le_mul_of_nonneg_left hle_two hδ0)
      _ = δ ^ s * F (2 * a + b) := hF.map_mul hδ0 (by positivity)
      _ ≤ δ ^ s * (F (2 * a) + F b) :=
        mul_le_mul_of_nonneg_left (hF.map_add_le (by positivity) hb) (Real.rpow_nonneg hδ0 s)
      _ = δ ^ s * (2 ^ s * F a + F b) := by rw [hF.map_mul zero_le_two ha]
  have hsub : (1 - δ ^ s) * F b ≤ 2 ^ s * δ ^ s * F a := by linarith
  rwa [div_mul_eq_mul_div, le_div_iff₀ h1, mul_comm (F b)]

/-- Fixed-point and uniqueness elimination under a $C$-class function and Choudhury gauge:
if $f \in \mathcal{C}$, $F$ is a Choudhury gauge of degree $s$, $\delta \in [0, 1)$,
$u, w \ge 0$, and $F(u) \le f(F(\delta u), w)$, then $u = 0$. -/
theorem IsCClassFunction.eq_zero_of_le_apply_choudhuryGauge_mul
    {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f) {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {δ u w : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hle : F u ≤ f (F (δ * u)) w) : u = 0 := by
  have hFu_nonneg : 0 ≤ F u := hF.map_nonneg hu
  have harg : 0 ≤ F (δ * u) := hF.map_nonneg (mul_nonneg hδ0 hu)
  have hbound : F u ≤ δ ^ s * F u := by
    calc
      F u ≤ f (F (δ * u)) w := hle
      _ ≤ F (δ * u) := hf.le_left harg hw
      _ = δ ^ s * F u := hF.map_mul hδ0 hu
  have hlt1 : δ ^ s < 1 := hF.rpow_lt_one hδ0 hδ1
  exact (hF.map_eq_zero_iff hu).mp (by nlinarith)

end CClassLimitAndAbsorption

section CClassClosure

open Set

/-- Domination closure: any continuous function $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
on $[0, \infty)^2$ bounded pointwise above by a $C$-class function $f$ on $[0, \infty)^2$ is
itself a $C$-class function. -/
theorem IsCClassFunction.of_le_of_isCClassFunction {f g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ici 0))
    (hgle : ∀ s ≥ 0, ∀ t ≥ 0, g s t ≤ f s t) (hf : IsCClassFunction f) :
    IsCClassFunction g := by
  refine ⟨hg_cont, fun s hs t ht ↦ (hgle s hs t ht).trans (hf.le_left hs ht),
    fun s hs t ht hge ↦ ?_⟩
  exact hf.eq_left_imp hs ht (le_antisymm (hf.le_left hs ht) (hge.symm.trans_le (hgle s hs t ht)))

/-- Binary convex combinations of $C$-class functions are $C$-class functions: if $f_1, f_2 \in
\mathcal{C}$, $a, b \ge 0$, and $a + b = 1$, then $(s, t) \mapsto a f_1(s, t) + b f_2(s, t)$
belongs to $\mathcal{C}$. -/
theorem IsCClassFunction.convex_add {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : IsCClassFunction f₁) (hf₂ : IsCClassFunction f₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsCClassFunction (fun s t ↦ a * f₁ s t + b * f₂ s t) := by
  refine ⟨(continuousOn_const.mul hf₁.continuousOn).add
      (continuousOn_const.mul hf₂.continuousOn),
    fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
  · calc
      a * f₁ s t + b * f₂ s t ≤ a * s + b * s :=
        add_le_add (mul_le_mul_of_nonneg_left (hf₁.le_left hs ht) ha)
          (mul_le_mul_of_nonneg_left (hf₂.le_left hs ht) hb)
      _ = (a + b) * s := (add_mul a b s).symm
      _ = s := by rw [hab, one_mul]
  · have h1 : f₁ s t ≤ s := hf₁.le_left hs ht
    have h2 : f₂ s t ≤ s := hf₂.le_left hs ht
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1
      exact hf₂.eq_left_imp hs ht (by linarith)
    · exact hf₁.eq_left_imp hs ht (by nlinarith)

/-- Finite convex combinations of $C$-class functions are $C$-class functions. -/
theorem IsCClassFunction.finset_sum_mul {ι : Type*} (u : Finset ι) (w : ι → ℝ)
    (f : ι → ℝ → ℝ → ℝ) (hw0 : ∀ i ∈ u, 0 ≤ w i) (hw1 : ∑ i ∈ u, w i = 1)
    (hf : ∀ i ∈ u, IsCClassFunction (f i)) :
    IsCClassFunction (fun s t ↦ ∑ i ∈ u, w i * f i s t) := by
  have hcont : ContinuousOn (Function.uncurry fun s t ↦ ∑ i ∈ u, w i * f i s t)
      (Ici 0 ×ˢ Ici 0) :=
    continuousOn_finsetSum u fun i hi ↦ continuousOn_const.mul (hf i hi).continuousOn
  refine ⟨hcont, fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
  · calc
      ∑ i ∈ u, w i * f i s t ≤ ∑ i ∈ u, w i * s :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left ((hf i hi).le_left hs ht) (hw0 i hi)
      _ = (∑ i ∈ u, w i) * s := (Finset.sum_mul u w s).symm
      _ = s := by rw [hw1, one_mul]
  · obtain ⟨i₀, hi₀, hwpos⟩ : ∃ i ∈ u, 0 < w i := by
      by_contra! hle
      have h0 : ∑ i ∈ u, w i ≤ 0 := Finset.sum_nonpos hle
      linarith
    have hterm : ∀ i ∈ u, w i * f i s t ≤ w i * s := fun i hi ↦
      mul_le_mul_of_nonneg_left ((hf i hi).le_left hs ht) (hw0 i hi)
    have hsum_eq : ∑ i ∈ u, w i * f i s t = ∑ i ∈ u, w i * s := by
      dsimp only at heq
      rw [heq, ← Finset.sum_mul, hw1, one_mul]
    have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum_eq i₀ hi₀
    exact (hf i₀ hi₀).eq_left_imp hs ht (mul_left_cancel₀ hwpos.ne' hall)

/-- Binary convex combinations preserve Ansari's pointed subclass $\mathcal{C}_0$. -/
theorem IsPointedCClassFunction.convex_add {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : IsPointedCClassFunction f₁) (hf₂ : IsPointedCClassFunction f₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsPointedCClassFunction (fun s t ↦ a * f₁ s t + b * f₂ s t) :=
  ⟨hf₁.isCClassFunction.convex_add hf₂.isCClassFunction ha hb hab, by
    simp [hf₁.map_zero, hf₂.map_zero]⟩

/-- Pointwise minimum of two $C$-class functions is a $C$-class function. -/
theorem IsCClassFunction.min {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : IsCClassFunction f₁) (hf₂ : IsCClassFunction f₂) :
    IsCClassFunction (fun s t ↦ min (f₁ s t) (f₂ s t)) :=
  hf₁.of_le_of_isCClassFunction (hf₁.continuousOn.inf hf₂.continuousOn)
    (fun _ _ _ _ ↦ min_le_left _ _)

/-- Pointwise maximum of two $C$-class functions is a $C$-class function. -/
theorem IsCClassFunction.max {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : IsCClassFunction f₁) (hf₂ : IsCClassFunction f₂) :
    IsCClassFunction (fun s t ↦ max (f₁ s t) (f₂ s t)) := by
  refine ⟨hf₁.continuousOn.sup hf₂.continuousOn,
    fun s hs t ht ↦ max_le (hf₁.le_left hs ht) (hf₂.le_left hs ht),
    fun s hs t ht heq ↦ ?_⟩
  rcases max_choice (f₁ s t) (f₂ s t) with h1 | h2
  · exact hf₁.eq_left_imp hs ht (h1.symm.trans heq)
  · exact hf₂.eq_left_imp hs ht (h2.symm.trans heq)

/-- Right-argument composition with a continuous nonnegative zero-reflecting gauge: if
$f \in \mathcal{C}$ and $\varphi : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, \infty)$,
maps $[0, \infty)$ into $[0, \infty)$, and satisfies $\varphi(t) = 0 \implies t = 0$ on
$[0, \infty)$, then $(s, t) \mapsto f(s, \varphi(t))$ belongs to $\mathcal{C}$. -/
theorem IsCClassFunction.comp_right_of_zero_iff {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_zero : ∀ t ≥ 0, φ t = 0 → t = 0) :
    IsCClassFunction (fun s t ↦ f s (φ t)) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, φ p.2)) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_fst.prodMk (hφ_cont.comp continuousOn_snd fun p hp ↦ hp.2)
  refine ⟨hf.continuousOn.comp hmap fun p hp ↦ ⟨hp.1, hφ_nn p.2 hp.2⟩,
    fun s hs t ht ↦ hf.le_left hs (hφ_nn t ht), fun s hs t ht heq ↦ ?_⟩
  exact (hf.eq_left_imp hs (hφ_nn t ht) heq).imp_right (hφ_zero t ht)

/-- Right-argument composition of a $C$-class function with a Choudhury gauge yields a $C$-class
function. -/
theorem IsCClassFunction.comp_isChoudhuryGauge_right {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    IsCClassFunction (fun u t ↦ f u (F t)) :=
  hf.comp_right_of_zero_iff hF.continuousOn (fun _ ht ↦ hF.map_nonneg ht)
    fun _ ht h0 ↦ (hF.map_eq_zero_iff ht).mp h0

/-- Joint continuity of $(s, x, y) \mapsto f(s, \psi(x, y))$ on $[0, \infty)^3$ for a $C$-class
function $f$ and a two-variable zero-detecting control function $\psi$. -/
theorem IsCClassFunction.continuousOn_comp_isZeroDetecting2 {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 (ψ p.2.1 p.2.2)) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (p.1, ψ p.2.1 p.2.2))
      (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) :=
    continuousOn_fst.prodMk (hψ.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2)
  exact hf.continuousOn.comp hmap fun p hp ↦ ⟨hp.1, hψ.nonneg hp.2.1 hp.2.2⟩

/-- Zero-reflection of $(s, x, y) \mapsto f(s, \psi(x, y))$ on $[0, \infty)^3$ for a $C$-class
function $f$ and a two-variable zero-detecting control function $\psi$: equality
$f(s, \psi(x, y)) = s$ forces $s = 0$ or $x = y = 0$. -/
theorem IsCClassFunction.eq_left_imp_comp_isZeroDetecting2 {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ)
    {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (heq : f s (ψ x y) = s) :
    s = 0 ∨ x = 0 ∧ y = 0 :=
  (hf.eq_left_imp hs (hψ.nonneg hx hy) heq).imp_right (hψ.eq_zero_iff hx hy).mp

/-- Joint continuity of $(s, x, y, z) \mapsto f(s, \psi(x, y, z))$ on $[0, \infty)^4$ for a
$C$-class function $f$ and a three-variable zero-detecting control function $\psi$. -/
theorem IsCClassFunction.continuousOn_comp_isZeroDetecting3 {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 (ψ p.2.1 p.2.2.1 p.2.2.2))
      (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1, ψ p.2.1 p.2.2.1 p.2.2.2))
      (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) :=
    continuousOn_fst.prodMk (hψ.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2)
  exact hf.continuousOn.comp hmap fun p hp ↦ ⟨hp.1, hψ.nonneg hp.2.1 hp.2.2.1 hp.2.2.2⟩

/-- Zero-reflection of $(s, x, y, z) \mapsto f(s, \psi(x, y, z))$ on $[0, \infty)^4$ for a
$C$-class function $f$ and a three-variable zero-detecting control function $\psi$: equality
$f(s, \psi(x, y, z)) = s$ forces $s = 0$ or $x = y = z = 0$. -/
theorem IsCClassFunction.eq_left_imp_comp_isZeroDetecting3 {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ)
    {s x y z : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (heq : f s (ψ x y z) = s) : s = 0 ∨ x = 0 ∧ y = 0 ∧ z = 0 :=
  (hf.eq_left_imp hs (hψ.nonneg hx hy hz) heq).imp_right (hψ.eq_zero_iff hx hy hz).mp

end CClassClosure

section CanonicalFamilies

open Set

/-- Subtractive gauge family: if $\varphi : \mathbb{R} \to \mathbb{R}$ is continuous on
$[0, \infty)$, satisfies $\varphi(t) \ge 0$ for all $t \ge 0$, and satisfies
$\varphi(t) = 0 \implies t = 0$ on $[0, \infty)$, then $(s, t) \mapsto s - \varphi(t)$ is a
$C$-class function. -/
theorem isCClassFunction_sub_of_zero_iff {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_zero : ∀ t ≥ 0, φ t = 0 → t = 0) :
    IsCClassFunction (fun s t ↦ s - φ t) :=
  ⟨continuousOn_fst.sub (hφ_cont.comp continuousOn_snd fun p hp ↦ hp.2),
    fun s _ t ht ↦ sub_le_self s (hφ_nn t ht),
    fun _ _ t ht heq ↦ Or.inr (hφ_zero t ht (by linarith))⟩

/-- Subtractive gauge family in $\mathcal{C}_0$: if $\varphi : \mathbb{R} \to \mathbb{R}$ is
continuous and nonnegative on $[0, \infty)$ with $\varphi(t) = 0 \iff t = 0$ on $[0, \infty)$,
then $(s, t) \mapsto s - \varphi(t)$ is a pointed $C$-class function. -/
theorem isPointedCClassFunction_sub_of_zero_iff {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_zero : ∀ t ≥ 0, φ t = 0 ↔ t = 0) :
    IsPointedCClassFunction (fun s t ↦ s - φ t) :=
  ⟨isCClassFunction_sub_of_zero_iff hφ_cont hφ_nn fun t ht ↦ (hφ_zero t ht).mp,
    by simp [(hφ_zero 0 le_rfl).mpr rfl]⟩

/-- Subtraction $(s, t) \mapsto s - t$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_sub : IsCClassFunction (fun s t : ℝ ↦ s - t) :=
  isCClassFunction_sub_of_zero_iff continuousOn_id (fun _ ht ↦ ht) fun _ _ h0 ↦ h0

/-- Subtraction $(s, t) \mapsto s - t$ is a pointed $C$-class function in $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_sub : IsPointedCClassFunction (fun s t : ℝ ↦ s - t) :=
  ⟨isCClassFunction_sub, sub_zero 0⟩

/-- Linear scaling family $(s, t) \mapsto m s$ is a $C$-class function for every $m < 1$. -/
theorem isCClassFunction_const_mul {m : ℝ} (hm1 : m < 1) :
    IsCClassFunction (fun s _ : ℝ ↦ m * s) :=
  ⟨(continuous_const.mul continuous_fst).continuousOn,
    fun _ hs _ _ ↦ by nlinarith, fun _ hs _ _ heq ↦ Or.inl (by nlinarith)⟩

/-- Linear scaling family $(s, t) \mapsto m s$ belongs to $\mathcal{C}_0$ for every $m < 1$. -/
theorem isPointedCClassFunction_const_mul {m : ℝ} (hm1 : m < 1) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ m * s) :=
  ⟨isCClassFunction_const_mul hm1, mul_zero m⟩

/-- The identically zero map $(s, t) \mapsto 0$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_const_zero : IsCClassFunction (fun _ _ : ℝ ↦ 0) :=
  (isCClassFunction_const_mul zero_lt_one).congr fun s _ _ _ ↦ by ring

/-- The identically zero map $(s, t) \mapsto 0$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_const_zero : IsPointedCClassFunction (fun _ _ : ℝ ↦ 0) :=
  ⟨isCClassFunction_const_zero, rfl⟩

/-- For $m \ge 1$, the linear map $(s, t) \mapsto m s$ is not a $C$-class function on
$[0, \infty)^2$. -/
theorem not_isCClassFunction_const_mul_of_one_le {m : ℝ} (hm : 1 ≤ m) :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ m * s) := fun hf ↦ by
  have hlt := hf.lt_left zero_lt_one zero_lt_one
  linarith

/-- Exact parameter classification of linear $C$-class functions: $(s, t) \mapsto m s$ belongs
to $\mathcal{C}$ if and only if $m < 1$. -/
theorem isCClassFunction_const_mul_iff {m : ℝ} :
    IsCClassFunction (fun s _ : ℝ ↦ m * s) ↔ m < 1 :=
  ⟨fun hf ↦ lt_of_not_ge fun hm ↦ not_isCClassFunction_const_mul_of_one_le hm hf,
    isCClassFunction_const_mul⟩

/-- Exact parameter classification of pointed linear $C$-class functions: $(s, t) \mapsto m s$
belongs to $\mathcal{C}_0$ if and only if $m < 1$. -/
theorem isPointedCClassFunction_const_mul_iff {m : ℝ} :
    IsPointedCClassFunction (fun s _ : ℝ ↦ m * s) ↔ m < 1 :=
  ⟨fun hf ↦ isCClassFunction_const_mul_iff.mp hf.isCClassFunction,
    isPointedCClassFunction_const_mul⟩

/-- The first coordinate projection $(s, t) \mapsto s$ is not a $C$-class function. -/
theorem not_isCClassFunction_fst : ¬ IsCClassFunction (fun s _ : ℝ ↦ s) := fun hf ↦
  not_isCClassFunction_const_mul_of_one_le le_rfl
    (hf.congr (f₂ := fun s _ : ℝ ↦ 1 * s) fun s _ _ _ ↦ (one_mul s).symm)

/-- Rational-power damping family: for every $r > 0$, $(s, t) \mapsto \frac{s}{(1 + t)^r}$ is a
$C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_div_one_add_rpow {r : ℝ} (hr : 0 < r) :
    IsCClassFunction (fun s t : ℝ ↦ s / (1 + t) ^ r) := by
  have hbase : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.2) ^ r) (Ici 0 ×ˢ Ici 0) :=
    (continuousOn_const.add continuousOn_snd).rpow continuousOn_const fun _ _ ↦ Or.inr hr
  have hcont : ContinuousOn (Function.uncurry fun s t : ℝ ↦ s / (1 + t) ^ r)
      (Ici 0 ×ˢ Ici 0) :=
    continuousOn_fst.div hbase fun p hp ↦
      (Real.rpow_pos_of_pos (by linarith [show 0 ≤ p.2 from hp.2]) r).ne'
  refine ⟨hcont, fun s hs t ht ↦ div_le_self hs (Real.one_le_rpow (by linarith) hr.le),
    fun s hs t ht heq ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact Or.inl rfl
  · right
    by_contra ht_ne
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
    have hlt : s / (1 + t) ^ r < s := div_lt_self hs_pos (Real.one_lt_rpow (by linarith) hr)
    linarith

/-- For every $r > 0$, $(s, t) \mapsto \frac{s}{(1 + t)^r}$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_div_one_add_rpow {r : ℝ} (hr : 0 < r) :
    IsPointedCClassFunction (fun s t : ℝ ↦ s / (1 + t) ^ r) :=
  ⟨isCClassFunction_div_one_add_rpow hr, zero_div _⟩

/-- For $r \le 0$, $(s, t) \mapsto \frac{s}{(1 + t)^r}$ is not a $C$-class function because at
$(s, t) = (1, 1)$ we have $(1 + 1)^r \le 1$, so $\frac{1}{2^r} \ge 1$. -/
theorem not_isCClassFunction_div_one_add_rpow_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ¬ IsCClassFunction (fun s t : ℝ ↦ s / (1 + t) ^ r) := by
  intro hf
  have hlt := hf.lt_left zero_lt_one zero_lt_one
  have hpow_pos : 0 < (1 + (1 : ℝ)) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hpow_le : (1 + (1 : ℝ)) ^ r ≤ 1 := by
    have h := (Real.rpow_le_rpow_left_iff (x := (2 : ℝ)) one_lt_two).mpr hr
    norm_num at h ⊢
    exact h
  have hge : 1 ≤ (1 : ℝ) / (1 + 1) ^ r := (one_le_div hpow_pos).mpr hpow_le
  linarith

/-- Exact parameter classification of rational-power $C$-class functions:
$(s, t) \mapsto \frac{s}{(1 + t)^r}$ belongs to $\mathcal{C}$ if and only if $0 < r$. -/
theorem isCClassFunction_div_one_add_rpow_iff {r : ℝ} :
    IsCClassFunction (fun s t : ℝ ↦ s / (1 + t) ^ r) ↔ 0 < r :=
  ⟨fun hf ↦ lt_of_not_ge fun hr ↦ not_isCClassFunction_div_one_add_rpow_of_nonpos hr hf,
    isCClassFunction_div_one_add_rpow⟩

/-- Exact parameter classification of pointed rational-power $C$-class functions:
$(s, t) \mapsto \frac{s}{(1 + t)^r}$ belongs to $\mathcal{C}_0$ if and only if $0 < r$. -/
theorem isPointedCClassFunction_div_one_add_rpow_iff {r : ℝ} :
    IsPointedCClassFunction (fun s t : ℝ ↦ s / (1 + t) ^ r) ↔ 0 < r :=
  ⟨fun hf ↦ isCClassFunction_div_one_add_rpow_iff.mp hf.isCClassFunction,
    isPointedCClassFunction_div_one_add_rpow⟩

end CanonicalFamilies

section LogarithmicFamilies

open Set Filter

/-- Ansari's base-$a$ normalized logarithmic $C$-class function
$(s, t) \mapsto \log_a\bigl(\frac{t + a^s}{1 + t}\bigr) =
\frac{\log((t + a^s)/(1 + t))}{\log a}$ for $a, s, t \in \mathbb{R}$. -/
noncomputable def ansariLogBaseCClass (a s t : ℝ) : ℝ :=
  Real.logb a ((t + a ^ s) / (1 + t))

/-- Evaluation formula for `ansariLogBaseCClass a s t`. -/
@[simp, grind =]
lemma ansariLogBaseCClass_apply (a s t : ℝ) :
    ansariLogBaseCClass a s t = Real.logb a ((t + a ^ s) / (1 + t)) :=
  rfl

/-- Explicit unfolding formula for `ansariLogBaseCClass`. -/
lemma ansariLogBaseCClass_def (a : ℝ) :
    ansariLogBaseCClass a = fun s t : ℝ ↦ Real.logb a ((t + a ^ s) / (1 + t)) :=
  rfl

/-- Along $s = 0$ with $t \ge 0$, `ansariLogBaseCClass` vanishes identically. -/
theorem ansariLogBaseCClass_zero_left (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ansariLogBaseCClass a 0 t = 0 := by
  have h1t : 1 + t ≠ 0 := by linarith
  rw [ansariLogBaseCClass_apply, Real.rpow_zero, add_comm t 1, div_self h1t, Real.logb_one]

/-- At $(s, t) = (0, 0)$, `ansariLogBaseCClass` vanishes for every $a \in \mathbb{R}$. -/
theorem ansariLogBaseCClass_zero_zero (a : ℝ) : ansariLogBaseCClass a 0 0 = 0 :=
  ansariLogBaseCClass_zero_left a le_rfl

/-- Along $t = 0$ for $a > 1$, `ansariLogBaseCClass` equals $s$ identically. -/
theorem ansariLogBaseCClass_zero_right {a : ℝ} (ha : 1 < a) (s : ℝ) :
    ansariLogBaseCClass a s 0 = s := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  rw [ansariLogBaseCClass_apply, Real.logb, zero_add, add_zero, div_one, Real.log_rpow ha0,
    mul_div_cancel_right₀ s (Real.log_pos ha).ne']

private lemma continuousOn_ansariLogQuotient {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 + a ^ p.1) / (1 + p.2)) (Ici 0 ×ˢ Ici 0) := by
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ a ^ p.1) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_const.rpow continuousOn_fst fun _ _ ↦ Or.inl ha.ne'
  exact (continuousOn_snd.add hpow).div (continuousOn_const.add continuousOn_snd)
    fun p hp ↦ by linarith [show 0 ≤ p.2 from hp.2]

private lemma ansariLogQuotient_pos {a s t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    0 < (t + a ^ s) / (1 + t) :=
  div_pos (add_pos_of_nonneg_of_pos ht (Real.rpow_pos_of_pos ha s)) (by linarith)

/-- Base-$a$ normalized logarithmic family: for every $a > 1$,
$(s, t) \mapsto \log_a\bigl(\frac{t + a^s}{1 + t}\bigr)$ is a $C$-class function on
$[0, \infty)^2$. -/
theorem isCClassFunction_ansariLogBaseCClass {a : ℝ} (ha : 1 < a) :
    IsCClassFunction (ansariLogBaseCClass a) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hlog_cont :
      ContinuousOn (Function.uncurry (ansariLogBaseCClass a)) (Ici 0 ×ˢ Ici 0) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log ((p.2 + a ^ p.1) / (1 + p.2)) / Real.log a)
        (Ici 0 ×ˢ Ici 0) :=
      ((continuousOn_ansariLogQuotient ha0).log fun p hp ↦
        (ansariLogQuotient_pos ha0 hp.2).ne').div_const (Real.log a)
    exact h1.congr fun _ _ ↦ rfl
  refine ⟨hlog_cont, fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
  · have h1t : 0 < 1 + t := by linarith
    have has : 1 ≤ a ^ s := Real.one_le_rpow ha.le hs
    have hdiv : (t + a ^ s) / (1 + t) ≤ a ^ s := (div_le_iff₀ h1t).mpr (by nlinarith)
    have hlog_le : Real.log ((t + a ^ s) / (1 + t)) ≤ s * Real.log a :=
      (Real.log_le_log (ansariLogQuotient_pos ha0 ht) hdiv).trans_eq (Real.log_rpow ha0 s)
    rw [ansariLogBaseCClass_apply, Real.logb]
    exact (div_le_iff₀ hlog_pos).mpr hlog_le
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact Or.inl rfl
    · right
      by_contra ht_ne
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
      have h1t : 0 < 1 + t := by linarith
      have has : 1 < a ^ s := Real.one_lt_rpow ha hs_pos
      have hdiv_lt : (t + a ^ s) / (1 + t) < a ^ s := (div_lt_iff₀ h1t).mpr (by nlinarith)
      have hlog_lt : Real.log ((t + a ^ s) / (1 + t)) < s * Real.log a :=
        (Real.log_lt_log (ansariLogQuotient_pos ha0 ht) hdiv_lt).trans_eq (Real.log_rpow ha0 s)
      rw [ansariLogBaseCClass_apply, Real.logb] at heq
      linarith [(div_lt_iff₀ hlog_pos).mpr hlog_lt]

/-- For every $a > 1$, `ansariLogBaseCClass a` belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_ansariLogBaseCClass {a : ℝ} (ha : 1 < a) :
    IsPointedCClassFunction (ansariLogBaseCClass a) :=
  ⟨isCClassFunction_ansariLogBaseCClass ha, ansariLogBaseCClass_zero_zero a⟩

/-- Ansari's natural-logarithm $C$-class function
$(s, t) \mapsto \log\bigl(\frac{t + a^s}{1 + t}\bigr)$ for $a, s, t \in \mathbb{R}$. -/
noncomputable def ansariLogCClass (a s t : ℝ) : ℝ :=
  Real.log ((t + a ^ s) / (1 + t))

/-- Evaluation formula for `ansariLogCClass a s t`. -/
@[simp, grind =]
lemma ansariLogCClass_apply (a s t : ℝ) :
    ansariLogCClass a s t = Real.log ((t + a ^ s) / (1 + t)) :=
  rfl

/-- Explicit unfolding formula for `ansariLogCClass`. -/
lemma ansariLogCClass_def (a : ℝ) :
    ansariLogCClass a = fun s t : ℝ ↦ Real.log ((t + a ^ s) / (1 + t)) :=
  rfl

/-- Along $s = 0$ with $t \ge 0$, `ansariLogCClass` vanishes identically because
$\frac{t + a^0}{1 + t} = \frac{t + 1}{1 + t} = 1$. -/
theorem ansariLogCClass_zero_left (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ansariLogCClass a 0 t = 0 := by
  have h1t : 1 + t ≠ 0 := by linarith
  rw [ansariLogCClass_apply, Real.rpow_zero, add_comm t 1, div_self h1t, Real.log_one]

/-- At $(s, t) = (0, 0)$, `ansariLogCClass` vanishes for every $a \in \mathbb{R}$. -/
theorem ansariLogCClass_zero_zero (a : ℝ) : ansariLogCClass a 0 0 = 0 :=
  ansariLogCClass_zero_left a le_rfl

/-- Along $t = 0$ for $a > 0$, `ansariLogCClass` reduces to $s \log a$. -/
theorem ansariLogCClass_zero_right {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ansariLogCClass a s 0 = s * Real.log a := by
  rw [ansariLogCClass_apply, zero_add, add_zero, div_one, Real.log_rpow ha]

/-- At base $a = \exp(1)$, `ansariLogCClass` coincides with `ansariLogBaseCClass`. -/
theorem ansariLogCClass_exp_one_eq_base (s t : ℝ) :
    ansariLogCClass (Real.exp 1) s t = ansariLogBaseCClass (Real.exp 1) s t := by
  rw [ansariLogCClass_apply, ansariLogBaseCClass_apply, Real.logb, Real.log_exp, div_one]

/-- Natural-logarithm family: for $0 < a \le \exp(1)$,
$(s, t) \mapsto \log\bigl(\frac{t + a^s}{1 + t}\bigr)$ is a $C$-class function on
$[0, \infty)^2$. -/
theorem isCClassFunction_ansariLogCClass {a : ℝ} (ha0 : 0 < a) (hae : a ≤ Real.exp 1) :
    IsCClassFunction (ansariLogCClass a) := by
  have hcont : ContinuousOn (Function.uncurry (ansariLogCClass a)) (Ici 0 ×ˢ Ici 0) :=
    (continuousOn_ansariLogQuotient ha0).log fun p hp ↦ (ansariLogQuotient_pos ha0 hp.2).ne'
  rcases le_or_gt a 1 with ha1 | ha1
  · have hnonpos : ∀ s ≥ 0, ∀ t ≥ 0, ansariLogCClass a s t ≤ 0 := fun s hs t ht ↦ by
      have h1t : 0 < 1 + t := by linarith
      have has : a ^ s ≤ 1 := Real.rpow_le_one ha0.le ha1 hs
      rw [ansariLogCClass_apply]
      exact Real.log_nonpos (ansariLogQuotient_pos ha0 ht).le ((div_le_one h1t).mpr (by linarith))
    exact ⟨hcont, fun s hs t ht ↦ (hnonpos s hs t ht).trans hs,
      fun s hs t ht heq ↦ Or.inl (le_antisymm (heq ▸ hnonpos s hs t ht) hs)⟩
  · have hlog_le_one : Real.log a ≤ 1 :=
      (Real.log_le_log ha0 hae).trans_eq (Real.log_exp 1)
    have hlog_pos : 0 < Real.log a := Real.log_pos ha1
    refine ⟨hcont, fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
    · have hbase := (isCClassFunction_ansariLogBaseCClass ha1).le_left hs ht
      rw [ansariLogBaseCClass_apply, Real.logb, div_le_iff₀ hlog_pos] at hbase
      rw [ansariLogCClass_apply]
      nlinarith
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact Or.inl rfl
      · right
        by_contra ht_ne
        have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
        have hbase_lt := (isCClassFunction_ansariLogBaseCClass ha1).lt_left hs_pos ht_pos
        rw [ansariLogBaseCClass_apply, Real.logb, div_lt_iff₀ hlog_pos] at hbase_lt
        rw [ansariLogCClass_apply] at heq
        nlinarith

/-- For $0 < a \le \exp(1)$, `ansariLogCClass a` belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_ansariLogCClass {a : ℝ} (ha0 : 0 < a) (hae : a ≤ Real.exp 1) :
    IsPointedCClassFunction (ansariLogCClass a) :=
  ⟨isCClassFunction_ansariLogCClass ha0 hae, ansariLogCClass_zero_zero a⟩

/-- For $a > \exp(1)$, `ansariLogCClass a` fails $f(s, t) \le s$ at $(s, t) = (1, 0)$ because
$f(1, 0) = \log a > 1$. -/
theorem not_isCClassFunction_ansariLogCClass_of_exp_one_lt {a : ℝ} (ha : Real.exp 1 < a) :
    ¬ IsCClassFunction (ansariLogCClass a) := by
  intro hf
  have ha0 : 0 < a := (Real.exp_pos 1).trans ha
  have hle := hf.le_left zero_le_one le_rfl
  rw [ansariLogCClass_zero_right ha0 1, one_mul] at hle
  have hgt : 1 < Real.log a :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) ha)
  linarith

/-- Unparenthesized logarithmic quotient $(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ for
base parameter $a \in \mathbb{R}$ and arguments $s, t \in \mathbb{R}$. -/
noncomputable def logAddRpowDivOneAdd (a s t : ℝ) : ℝ :=
  Real.log (t + a ^ s) / (1 + t)

/-- Evaluation formula for `logAddRpowDivOneAdd a s t`. -/
@[simp, grind =]
lemma logAddRpowDivOneAdd_apply (a s t : ℝ) :
    logAddRpowDivOneAdd a s t = Real.log (t + a ^ s) / (1 + t) :=
  rfl

/-- Explicit unfolding formula for `logAddRpowDivOneAdd`. -/
lemma logAddRpowDivOneAdd_def (a : ℝ) :
    logAddRpowDivOneAdd a = fun s t : ℝ ↦ Real.log (t + a ^ s) / (1 + t) :=
  rfl

/-- Along $s = 0$, the unparenthesized quotient evaluates to $\frac{\log(t + 1)}{1 + t}$ for
every parameter $a \in \mathbb{R}$. -/
theorem logAddRpowDivOneAdd_zero_left (a t : ℝ) :
    logAddRpowDivOneAdd a 0 t = Real.log (t + 1) / (1 + t) := by
  rw [logAddRpowDivOneAdd_apply, Real.rpow_zero]

/-- At $(s, t) = (0, 1)$, the unparenthesized quotient equals $\frac{\log 2}{2}$ for every
$a \in \mathbb{R}$. -/
theorem logAddRpowDivOneAdd_zero_one (a : ℝ) :
    logAddRpowDivOneAdd a 0 1 = Real.log 2 / 2 := by
  rw [logAddRpowDivOneAdd_zero_left]; norm_num

/-- For every parameter $a \in \mathbb{R}$ and every $t > 0$, the unparenthesized quotient
satisfies $\frac{\log(t + a^0)}{1 + t} = \frac{\log(t + 1)}{1 + t} > 0$, strictly violating
the $C$-class bound $f(0, t) \le 0$. -/
theorem logAddRpowDivOneAdd_zero_left_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < logAddRpowDivOneAdd a 0 t := by
  rw [logAddRpowDivOneAdd_zero_left]
  exact div_pos (Real.log_pos (by linarith)) (by linarith)

/-- At $(s, t) = (0, 1)$, the unparenthesized quotient is strictly positive for every
$a \in \mathbb{R}$. -/
theorem logAddRpowDivOneAdd_pos_at_zero_one (a : ℝ) :
    0 < logAddRpowDivOneAdd a 0 1 :=
  logAddRpowDivOneAdd_zero_left_pos a zero_lt_one

/-- Complete refutation of the unparenthesized logarithmic quotient: for every real parameter
$a \in \mathbb{R}$, $(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ is not a $C$-class function on
$[0, \infty)^2$. -/
theorem not_isCClassFunction_logAddRpowDivOneAdd (a : ℝ) :
    ¬ IsCClassFunction (logAddRpowDivOneAdd a) := fun hf ↦
  not_lt_of_ge (hf.map_zero_left_le zero_le_one) (logAddRpowDivOneAdd_pos_at_zero_one a)

/-- Exact characterization of the unparenthesized logarithmic quotient: for every real parameter
$a \in \mathbb{R}$, $(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ fails `IsCClassFunction` on
$[0, \infty)^2$. -/
theorem isCClassFunction_logAddRpowDivOneAdd_iff (a : ℝ) :
    IsCClassFunction (logAddRpowDivOneAdd a) ↔ False :=
  iff_false_intro (not_isCClassFunction_logAddRpowDivOneAdd a)

/-- Restricted to the shifted domain $[1, \infty) \times (0, \infty)$, the unparenthesized
quotient $(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ with $1 < a \le \exp(1)$ satisfies
$f(s, t) < s$ for every $s \ge 1$ and $t > 0$. -/
theorem logAddRpowDivOneAdd_lt_left_of_one_le {a s t : ℝ} (ha1 : 1 < a) (hae : a ≤ Real.exp 1)
    (hs : 1 ≤ s) (ht : 0 < t) : logAddRpowDivOneAdd a s t < s := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have h1t : 0 < 1 + t := by linarith
  have hlog_le_one : Real.log a ≤ 1 := (Real.log_le_log ha0 hae).trans_eq (Real.log_exp 1)
  have has_ge : a ≤ a ^ s := by
    simpa [Real.rpow_one] using (Real.rpow_le_rpow_left_iff ha1).mpr hs
  have hprod : t + a ^ s ≤ (1 + t) * a ^ s := by nlinarith
  have hlog_le : Real.log (t + a ^ s) ≤ Real.log (1 + t) + s * Real.log a := by
    calc
      Real.log (t + a ^ s) ≤ Real.log ((1 + t) * a ^ s) :=
        Real.log_le_log (add_pos ht (Real.rpow_pos_of_pos ha0 s)) hprod
      _ = Real.log (1 + t) + Real.log (a ^ s) :=
        Real.log_mul h1t.ne' (Real.rpow_pos_of_pos ha0 s).ne'
      _ = Real.log (1 + t) + s * Real.log a := by rw [Real.log_rpow ha0]
  have hlog1t : Real.log (1 + t) < t := by
    have hexp : 1 + t < Real.exp t := by simpa [add_comm] using Real.add_one_lt_exp ht.ne'
    exact (Real.log_lt_log h1t hexp).trans_eq (Real.log_exp t)
  rw [logAddRpowDivOneAdd_apply, div_lt_iff₀ h1t]
  nlinarith

/-- Non-vacuity witness: there exists an Ansari $C$-class function on
$\mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem exists_isCClassFunction : ∃ f : ℝ → ℝ → ℝ, IsCClassFunction f :=
  ⟨fun s t ↦ s - t, isCClassFunction_sub⟩

/-- Non-tautology witness: there exists a two-variable real function that is not an Ansari
$C$-class function on $[0, \infty)^2$. -/
theorem exists_not_isCClassFunction : ∃ f : ℝ → ℝ → ℝ, ¬ IsCClassFunction f :=
  ⟨logAddRpowDivOneAdd 2, not_isCClassFunction_logAddRpowDivOneAdd 2⟩

/-- Non-vacuity witness: there exists a pointed $C$-class function in $\mathcal{C}_0$. -/
theorem exists_isPointedCClassFunction : ∃ f : ℝ → ℝ → ℝ, IsPointedCClassFunction f :=
  ⟨ansariLogCClass (Real.exp 1),
    isPointedCClassFunction_ansariLogCClass (Real.exp_pos 1) le_rfl⟩

/-- Non-tautology witness: there exists a function that does not belong to $\mathcal{C}_0$. -/
theorem exists_not_isPointedCClassFunction : ∃ f : ℝ → ℝ → ℝ, ¬ IsPointedCClassFunction f :=
  ⟨fun s t ↦ s - t - 1, not_isPointedCClassFunction_sub_add_neg_const zero_lt_one⟩

/-- Strict-inclusion witness: there exists an Ansari $C$-class function in
$\mathcal{C} \setminus \mathcal{C}_0$. -/
theorem exists_isCClassFunction_and_not_isPointedCClassFunction :
    ∃ f : ℝ → ℝ → ℝ, IsCClassFunction f ∧ ¬ IsPointedCClassFunction f :=
  ⟨fun s t ↦ s - t - 1, isCClassFunction_sub_add_neg_const zero_lt_one,
    not_isPointedCClassFunction_sub_add_neg_const zero_lt_one⟩

end LogarithmicFamilies
