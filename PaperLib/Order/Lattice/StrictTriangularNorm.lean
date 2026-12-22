module

public import PaperLib.Order.Lattice.TriangularNormPower
public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Triangular Norms, Pseudo-Inverses, and Continuous Additive Generators

This module develops the textbook theory of strict triangular norms, extended-real pseudo-inverses,
and continuous additive generators on the real unit interval $[0, 1]$, following Klement, Mesiar,
and Pap (*Triangular Norms*, Kluwer, 2000) and the representation theorem of Aczél (1949) and
Ling (1965).

## Main declarations

- `SNorm.nary`, `SNorm.nary_eq_symm_toTNorm_nary`, `TNorm.toSNorm_nary`: the $n$-ary extension
  $S^{(n)} : [0, 1]^n \to [0, 1]$ of a triangular conorm and its De Morgan duality with
  `TNorm.nary`.
- `Order.pseudoInverse`, `Order.unitPseudoInverse`, `Order.pseudoInverse_eq_unitPseudoInverse`:
  pseudo-inverses on extended-real closed intervals and on $[0, 1] \to [0, \infty]$, together with
  their coincidence for strictly decreasing maps on $[0, 1]$.
- `TNorm.IsAdditiveGenerator`, `TNorm.IsStrictlyMonotone`, `TNorm.IsStrict`,
  `TNorm.IsStrictGenerator`, `TNorm.strictGenInv`, `TNorm.dualStrictGen`, `TNorm.dualStrictGenInv`:
  additive generators, strict monotonicity, strict t-norms, continuous strict generators, their
  inverses, and dual generators for the dual t-conorm.
- `TNorm.ofStrictGenerator`, `TNorm.nary_eq_of_isAdditiveGenerator`,
  `SNorm.nary_toSNorm_eq_of_isAdditiveGenerator`: constructing a strict t-norm from a strict
  generator and closed-form $n$-ary generator formulas for $T^{(n)}$ and $S^{(n)}$.
- `TNorm.IsStrict.exists_isStrictGenerator`,
  `TNorm.isStrict_iff_exists_continuous_additiveGenerator`,
  `TNorm.isStrict_iff_exists_isStrictGenerator`, `TNorm.exists_strict_tNorm_iff`: the
  Aczél--Ling / Klement--Mesiar--Pap characterization of strict triangular norms by continuous
  additive generators with $\tau(0) = \infty$.
- `TNorm.IsStrictGenerator.unique_scaling`, `TNorm.strictGenInv_mul_eq_of_isAdditiveGenerator`,
  `TNorm.dualStrictGenInv_mul_eq_of_isAdditiveGenerator`: uniqueness of strict additive generators
  up to a positive real scalar factor and generator-invariance of scalar rescaling.
- `TNorm.productGenerator`, `TNorm.isStrictGenerator_productGenerator`,
  `TNorm.isAdditiveGenerator_product`, `TNorm.isStrict_product`, `TNorm.not_isStrict_godel`,
  `TNorm.not_isStrict_lukasiewicz`: the logarithmic generator $-\ln x$ of the product t-norm and
  non-strictness of the Gödel and Łukasiewicz t-norms.

## References

* Lantian Liu, Xinxing Wu, Guanrong Chen, *Picture Fuzzy Interactional Bonferroni Mean Operators
  via Strict Triangular Norms and Applications to Multi-Criteria Decision Making*,
  arXiv:2301.01192 (2023) (source licensed under CC BY 4.0).
-/

open Filter Topology
open scoped unitInterval ENNReal NNReal NNRat

public section

/-! ### N-ary triangular conorms and duality -/

namespace SNorm

/-- The $n$-ary extension $S^{(n)} : [0, 1]^n \to [0, 1]$ of a triangular conorm $S$, defined
recursively by $S^{(0)}() = 0$ and
$S^{(n+1)}(a_1, \dots, a_n, a_{n+1}) = S\bigl(S^{(n)}(a_1, \dots, a_n), a_{n+1}\bigr)$. -/
def nary (S : SNorm) : ∀ {n : ℕ}, (Fin n → unitInterval) → unitInterval
  | 0, _ => 0
  | _ + 1, a => S (S.nary (a ∘ Fin.castSucc)) (a (Fin.last _))

/-- Base case of the $n$-ary t-conorm extension: $S^{(0)}() = 0$. -/
@[simp, grind =]
lemma nary_zero (S : SNorm) (a : Fin 0 → unitInterval) : S.nary a = 0 := by rfl

/-- Recursive step of the $n$-ary t-conorm extension:
$S^{(n+1)}(a) = S\bigl(S^{(n)}(a \circ \mathrm{castSucc}), a(\mathrm{last}\,n)\bigr)$. -/
@[simp, grind =]
lemma nary_succ (S : SNorm) {n : ℕ} (a : Fin (n + 1) → unitInterval) :
    S.nary a = S (S.nary (a ∘ Fin.castSucc)) (a (Fin.last n)) := by rfl

/-- Unary evaluation of the $n$-ary t-conorm extension: $S^{(1)}(a) = a(0)$. -/
lemma nary_one (S : SNorm) (a : Fin 1 → unitInterval) : S.nary a = a 0 := by
  rw [nary_succ, nary_zero, S.zero_left]; rfl

/-- Binary evaluation of the $n$-ary t-conorm extension: $S^{(2)}(a) = S(a(0), a(1))$. -/
lemma nary_two (S : SNorm) (a : Fin 2 → unitInterval) : S.nary a = S (a 0) (a 1) := by
  rw [nary_succ, nary_one]; rfl

/-- Coordinatewise monotonicity of the $n$-ary t-conorm extension $S^{(n)}$. -/
lemma nary_mono (S : SNorm) {n : ℕ} {a b : Fin n → unitInterval} (h : ∀ i, a i ≤ b i) :
    S.nary a ≤ S.nary b := by
  induction n with
  | zero => rw [nary_zero, nary_zero]
  | succ n ih =>
    rw [nary_succ, nary_succ]
    exact S.mono (ih fun i ↦ h i.castSucc) (h (Fin.last n))

/-- De Morgan duality for $n$-ary t-conorms:
$S^{(n)}(a_1, \dots, a_n) = 1 - T_S^{(n)}(1 - a_1, \dots, 1 - a_n)$. -/
theorem nary_eq_symm_toTNorm_nary (S : SNorm) {n : ℕ} (a : Fin n → unitInterval) :
    S.nary a = σ (S.toTNorm.nary (fun i ↦ σ (a i))) := by
  induction n with
  | zero => rw [nary_zero, TNorm.nary_zero, unitInterval.symm_one]
  | succ n ih =>
    rw [nary_succ, TNorm.nary_succ, S.toTNorm_apply, unitInterval.symm_symm,
      unitInterval.symm_symm, ih]
    rfl

end SNorm

namespace TNorm

/-- De Morgan duality for the $n$-ary extension of the dual t-conorm $T^*$:
$(T^*)^{(n)}(a_1, \dots, a_n) = 1 - T^{(n)}(1 - a_1, \dots, 1 - a_n)$. -/
theorem toSNorm_nary (T : TNorm) {n : ℕ} (a : Fin n → unitInterval) :
    T.toSNorm.nary a = σ (T.nary (fun i ↦ σ (a i))) := by
  rw [SNorm.nary_eq_symm_toTNorm_nary, T.toTNorm_toSNorm]

end TNorm

/-! ### Pseudo-inverses on extended real closed intervals -/

namespace Order

/-- The pseudo-inverse $f^{(-1)} : [-\infty, \infty] \to [a, b]$ of a monotone extended-real
function $f$ restricted to $[a, b]$, defined by
$$f^{(-1)}(y) = \sup\bigl(\{x \in [a, b] \mid (f(a) < f(b) \land f(x) < y) \lor
(f(b) < f(a) \land y < f(x))\} \cup \{a\}\bigr).$$
On finite values this coincides with the strict sign condition $(f(x) - y)(f(b) - f(a)) < 0$,
while remaining exact at $\pm\infty$ on `EReal`. -/
noncomputable def pseudoInverse (a b : EReal) (f : EReal → EReal) (y : EReal) : EReal :=
  sSup ({x : EReal | a ≤ x ∧ x ≤ b ∧ ((f a < f b ∧ f x < y) ∨ (f b < f a ∧ y < f x))} ∪ {a})

/-- Definitional expansion of `Order.pseudoInverse`. -/
lemma pseudoInverse_def (a b : EReal) (f : EReal → EReal) (y : EReal) :
    pseudoInverse a b f y =
      sSup ({x : EReal | a ≤ x ∧ x ≤ b ∧ ((f a < f b ∧ f x < y) ∨ (f b < f a ∧ y < f x))} ∪
        {a}) := by rfl

/-- When $f(a) < f(b)$, `pseudoInverse` simplifies to
$\sup(\{x \in [a, b] \mid f(x) < y\} \cup \{a\})$. -/
lemma pseudoInverse_of_lt {a b : EReal} {f : EReal → EReal} (h : f a < f b) (y : EReal) :
    pseudoInverse a b f y = sSup ({x : EReal | a ≤ x ∧ x ≤ b ∧ f x < y} ∪ {a}) := by
  rw [pseudoInverse_def]; congr 1; ext x; simp [h, not_lt_of_gt h]

/-- When $f(b) < f(a)$, `pseudoInverse` simplifies to
$\sup(\{x \in [a, b] \mid y < f(x)\} \cup \{a\})$. -/
lemma pseudoInverse_of_gt {a b : EReal} {f : EReal → EReal} (h : f b < f a) (y : EReal) :
    pseudoInverse a b f y = sSup ({x : EReal | a ≤ x ∧ x ≤ b ∧ y < f x} ∪ {a}) := by
  rw [pseudoInverse_def]; congr 1; ext x; simp [h, not_lt_of_gt h]

/-- The lower bound $a \le f^{(-1)}(y)$ holds unconditionally for every $y$. -/
lemma le_pseudoInverse (a b : EReal) (f : EReal → EReal) (y : EReal) :
    a ≤ pseudoInverse a b f y := by
  rw [pseudoInverse_def]
  exact le_sSup (Set.mem_union_right _ (Set.mem_singleton a))

/-- Whenever $a \le b$, the pseudo-inverse satisfies $f^{(-1)}(y) \le b$. -/
lemma pseudoInverse_le {a b : EReal} (hab : a ≤ b) (f : EReal → EReal) (y : EReal) :
    pseudoInverse a b f y ≤ b := by
  rw [pseudoInverse_def]
  refine sSup_le ?_
  rintro x (⟨_, hxb, _⟩ | rfl)
  · exact hxb
  · exact hab

/-- The unit-interval pseudo-inverse $\tau^{(-1)} : [0, \infty] \to [0, 1]$ of a decreasing map
$\tau : [0, 1] \to [0, \infty]$, defined by
$\tau^{(-1)}(y) = \sup \{x \in [0, 1] \mid y < \tau(x)\}$ in the complete linear order $[0, 1]$
(with $\sup \emptyset = 0$). -/
noncomputable def unitPseudoInverse (τ : unitInterval → ℝ≥0∞) (y : ℝ≥0∞) : unitInterval :=
  sSup {x : unitInterval | y < τ x}

/-- Definitional expansion of `Order.unitPseudoInverse`. -/
lemma unitPseudoInverse_def (τ : unitInterval → ℝ≥0∞) (y : ℝ≥0∞) :
    unitPseudoInverse τ y = sSup {x : unitInterval | y < τ x} := by rfl

/-- The unit-interval pseudo-inverse is antitone in $y$. -/
lemma unitPseudoInverse_antitone (τ : unitInterval → ℝ≥0∞) : Antitone (unitPseudoInverse τ) := by
  intro y₁ y₂ hy
  rw [unitPseudoInverse_def, unitPseudoInverse_def]
  exact sSup_le_sSup fun x hx ↦ lt_of_le_of_lt hy hx

/-- If $y < \tau(x)$, then $x \le \tau^{(-1)}(y)$. -/
lemma le_unitPseudoInverse {τ : unitInterval → ℝ≥0∞} {x : unitInterval} {y : ℝ≥0∞}
    (h : y < τ x) : x ≤ unitPseudoInverse τ y := by
  rw [unitPseudoInverse_def]
  exact le_sSup h

/-- Characterization of upper bounds on `Order.unitPseudoInverse`. -/
lemma unitPseudoInverse_le_iff {τ : unitInterval → ℝ≥0∞} {y : ℝ≥0∞} {b : unitInterval} :
    unitPseudoInverse τ y ≤ b ↔ ∀ x : unitInterval, y < τ x → x ≤ b := by
  rw [unitPseudoInverse_def, sSup_le_iff]; rfl

/-- If $\tau(x) \le y$ for all $x \in [0, 1]$, then $\tau^{(-1)}(y) = 0$. -/
lemma unitPseudoInverse_eq_zero_of_ge {τ : unitInterval → ℝ≥0∞} {y : ℝ≥0∞}
    (h : ∀ x : unitInterval, τ x ≤ y) : unitPseudoInverse τ y = 0 :=
  le_antisymm (unitPseudoInverse_le_iff.mpr fun x hx ↦ (not_lt_of_ge (h x) hx).elim) zero_le

/-- The unit-interval pseudo-inverse always vanishes at $\infty$: $\tau^{(-1)}(\infty) = 0$. -/
@[simp]
lemma unitPseudoInverse_top (τ : unitInterval → ℝ≥0∞) : unitPseudoInverse τ ⊤ = 0 :=
  unitPseudoInverse_eq_zero_of_ge fun _ ↦ le_top

/-- Coincidence between the extended-real pseudo-inverse on $[0, 1]$ and `Order.unitPseudoInverse`:
for any $\tau : [0, 1] \to [0, \infty]$ with $\tau(1) < \tau(0)$ and any extended-real extension
$f : [-\infty, \infty] \to [-\infty, \infty]$ agreeing with $\tau$ on $[0, 1]$, we have
$f^{(-1)}(y) = \tau^{(-1)}(y)$ for every $y \in [0, \infty]$. -/
theorem pseudoInverse_eq_unitPseudoInverse (τ : unitInterval → ℝ≥0∞) (hτ : τ 1 < τ 0)
    (f : EReal → EReal) (hf : ∀ x : unitInterval, f ((x : ℝ) : EReal) = (τ x : EReal))
    (y : ℝ≥0∞) :
    pseudoInverse 0 1 f (y : EReal) = ((unitPseudoInverse τ y : ℝ) : EReal) := by
  have hf0 : f 0 = (τ 0 : EReal) := by simpa using hf 0
  have hf1 : f 1 = (τ 1 : EReal) := by simpa using hf 1
  have hlt : f 1 < f 0 := by rw [hf0, hf1]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hτ
  rw [pseudoInverse_of_gt hlt]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro z (⟨hz0, hz1, hyz⟩ | rfl)
    · have hz_bot : z ≠ ⊥ := fun h ↦ not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hz0)
      have hz_top : z ≠ ⊤ := fun h ↦ not_le_of_gt (EReal.coe_lt_top 1) (h ▸ hz1)
      lift z to ℝ using ⟨hz_top, hz_bot⟩
      let u : unitInterval := ⟨z, EReal.coe_le_coe_iff.mp hz0, EReal.coe_le_coe_iff.mp hz1⟩
      have hyu : y < τ u := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, ← hf u]; exact hyz
      exact EReal.coe_le_coe_iff.mpr (le_unitPseudoInverse hyu)
    · exact EReal.coe_le_coe_iff.mpr (unitPseudoInverse τ y).property.1
  · set p : EReal := sSup ({x : EReal | 0 ≤ x ∧ x ≤ 1 ∧ (y : EReal) < f x} ∪ {0})
    have hp0 : (0 : EReal) ≤ p := le_sSup (Set.mem_union_right _ (Set.mem_singleton 0))
    have hp1 : p ≤ 1 := sSup_le fun x hx ↦ hx.elim (fun h ↦ h.2.1)
      (fun h ↦ h ▸ EReal.coe_le_coe_iff.mpr zero_le_one)
    have hp_bot : p ≠ ⊥ := fun h ↦ not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hp0)
    have hp_top : p ≠ ⊤ := fun h ↦ not_le_of_gt (EReal.coe_lt_top 1) (h ▸ hp1)
    have hrp : (p.toReal : EReal) = p := EReal.coe_toReal hp_top hp_bot
    let pu : unitInterval := ⟨p.toReal, EReal.coe_le_coe_iff.mp (hrp.symm ▸ hp0),
      EReal.coe_le_coe_iff.mp (hrp.symm ▸ hp1)⟩
    have hle : unitPseudoInverse τ y ≤ pu := by
      rw [unitPseudoInverse_le_iff]
      intro u hu
      have hmem : ((u : ℝ) : EReal) ∈
          {x : EReal | 0 ≤ x ∧ x ≤ 1 ∧ (y : EReal) < f x} ∪ {0} :=
        Set.mem_union_left _ ⟨EReal.coe_le_coe_iff.mpr u.property.1, EReal.coe_le_coe_iff.mpr
            u.property.2,
          (hf u).symm ▸ EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hu⟩
      exact EReal.coe_le_coe_iff.mp (hrp.symm ▸ le_sSup hmem)
    rw [← hrp]
    exact EReal.coe_le_coe_iff.mpr hle

end Order

/-! ### Additive generators, strict t-norms, and strict generators -/

namespace TNorm

private lemma symm_lt_symm_iff {x y : unitInterval} : σ y < σ x ↔ x < y := by
  change (1 : ℝ) - y < 1 - x ↔ (x : ℝ) < y
  constructor <;> intro h <;> linarith

/-- A function $\tau : [0, 1] \to [0, \infty]$ is an *additive generator* of a triangular norm $T$
(Klement--Mesiar--Pap, Definition 3.25) if $\tau$ is strictly decreasing, right-continuous at $0$,
satisfies $\tau(1) = 0$, maps sums into $\mathrm{Ran}(\tau) \cup [\tau(0), \infty]$, and represents
$T$ via $T(x, y) = \tau^{(-1)}(\tau(x) + \tau(y))$. -/
def IsAdditiveGenerator (T : TNorm) (τ : unitInterval → ℝ≥0∞) : Prop :=
  StrictAnti τ ∧ ContinuousAt τ 0 ∧ τ 1 = 0 ∧
    (∀ x y : unitInterval, τ x + τ y ∈ Set.range τ ∪ Set.Ici (τ 0)) ∧
    (∀ x y : unitInterval, T x y = Order.unitPseudoInverse τ (τ x + τ y))

/-- Definitional expansion of `TNorm.IsAdditiveGenerator`. -/
lemma isAdditiveGenerator_iff {T : TNorm} {τ : unitInterval → ℝ≥0∞} :
    T.IsAdditiveGenerator τ ↔
      StrictAnti τ ∧ ContinuousAt τ 0 ∧ τ 1 = 0 ∧
        (∀ x y : unitInterval, τ x + τ y ∈ Set.range τ ∪ Set.Ici (τ 0)) ∧
        (∀ x y : unitInterval, T x y = Order.unitPseudoInverse τ (τ x + τ y)) := Iff.rfl

/-- A triangular norm $T$ is *strictly monotone* (Klement--Mesiar--Pap, Definition 2.9) if
$x > 0$ and $y < z$ imply $T(x, y) < T(x, z)$. -/
def IsStrictlyMonotone (T : TNorm) : Prop :=
  ∀ ⦃x y z : unitInterval⦄, 0 < x → y < z → T x y < T x z

/-- Definitional expansion of `TNorm.IsStrictlyMonotone`. -/
lemma isStrictlyMonotone_iff {T : TNorm} :
    T.IsStrictlyMonotone ↔ ∀ ⦃x y z : unitInterval⦄, 0 < x → y < z → T x y < T x z := Iff.rfl

/-- Right strict monotonicity of a strictly monotone t-norm. -/
lemma IsStrictlyMonotone.lt_of_lt_right {T : TNorm} (hT : T.IsStrictlyMonotone)
    {x y z : unitInterval} (hx : 0 < x) (hyz : y < z) : T x y < T x z := hT hx hyz

/-- Left strict monotonicity of a strictly monotone t-norm. -/
lemma IsStrictlyMonotone.lt_of_lt_left {T : TNorm} (hT : T.IsStrictlyMonotone)
    {x y z : unitInterval} (hz : 0 < z) (hxy : x < y) : T x z < T y z := by
  rw [T.comm x z, T.comm y z]; exact hT hz hxy

/-- Every strictly monotone triangular norm has no zero divisors. -/
theorem IsStrictlyMonotone.hasNoZeroDivisors {T : TNorm} (hT : T.IsStrictlyMonotone) :
    T.HasNoZeroDivisors := by
  rw [T.hasNoZeroDivisors_iff_pos]
  intro a b ha hb
  calc (0 : unitInterval) = T a 0 := (T.zero_right a).symm
    _ < T a b := hT ha hb

/-- A triangular norm $T$ is *strict* (Klement--Mesiar--Pap, Definition 2.13) if it is jointly
continuous and strictly monotone on $(0, 1] \times [0, 1]$. -/
def IsStrict (T : TNorm) : Prop :=
  PaperLib.TNorm.IsContinuous T ∧ T.IsStrictlyMonotone

/-- Definitional expansion of `TNorm.IsStrict`. -/
lemma isStrict_iff {T : TNorm} :
    T.IsStrict ↔ PaperLib.TNorm.IsContinuous T ∧ T.IsStrictlyMonotone := Iff.rfl

/-- A strict t-norm is continuous. -/
lemma IsStrict.isContinuous {T : TNorm} (hT : T.IsStrict) : PaperLib.TNorm.IsContinuous T := hT.1

/-- A strict t-norm is strictly monotone. -/
lemma IsStrict.isStrictlyMonotone {T : TNorm} (hT : T.IsStrict) : T.IsStrictlyMonotone := hT.2

/-- Every strict t-norm has no zero divisors. -/
lemma IsStrict.hasNoZeroDivisors {T : TNorm} (hT : T.IsStrict) : T.HasNoZeroDivisors :=
  hT.isStrictlyMonotone.hasNoZeroDivisors

/-- A *strict generator* is a continuous, strictly decreasing function
$\tau : [0, 1] \to [0, \infty]$ satisfying $\tau(1) = 0$ and $\tau(0) = \infty$. -/
def IsStrictGenerator (τ : unitInterval → ℝ≥0∞) : Prop :=
  StrictAnti τ ∧ Continuous τ ∧ τ 1 = 0 ∧ τ 0 = ⊤

/-- Definitional expansion of `TNorm.IsStrictGenerator`. -/
lemma isStrictGenerator_iff {τ : unitInterval → ℝ≥0∞} :
    IsStrictGenerator τ ↔ StrictAnti τ ∧ Continuous τ ∧ τ 1 = 0 ∧ τ 0 = ⊤ := Iff.rfl

/-- A strict generator is strictly antitone. -/
lemma IsStrictGenerator.strictAnti {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    StrictAnti τ := hτ.1

/-- A strict generator is continuous. -/
lemma IsStrictGenerator.continuous {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    Continuous τ := hτ.2.1

/-- A strict generator satisfies $\tau(1) = 0$. -/
lemma IsStrictGenerator.map_one {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    τ 1 = 0 := hτ.2.2.1

/-- A strict generator satisfies $\tau(0) = \infty$. -/
lemma IsStrictGenerator.map_zero {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    τ 0 = ⊤ := hτ.2.2.2

/-- A strict generator achieves $\infty$ exclusively at $0$. -/
lemma IsStrictGenerator.eq_top_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} : τ x = ⊤ ↔ x = 0 := by
  rw [← hτ.map_zero]; exact hτ.strictAnti.injective.eq_iff

/-- A strict generator achieves $0$ exclusively at $1$. -/
lemma IsStrictGenerator.eq_zero_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} : τ x = 0 ↔ x = 1 := by
  rw [← hτ.map_one]; exact hτ.strictAnti.injective.eq_iff

/-- A strict generator takes finite values on $(0, 1]$. -/
lemma IsStrictGenerator.lt_top_of_pos {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} (hx : 0 < x) : τ x < ⊤ := by
  rw [← hτ.map_zero]; exact hτ.strictAnti hx

/-- A strict generator takes strictly positive values on $[0, 1)$. -/
lemma IsStrictGenerator.pos_of_lt_one {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} (hx : x < 1) : 0 < τ x := by
  rw [← hτ.map_one]; exact hτ.strictAnti hx

/-- By the intermediate value theorem on $[0, 1]$, every strict generator is surjective onto
$[0, \infty]$. -/
theorem IsStrictGenerator.surjective {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    Function.Surjective τ := by
  have hs : IsPreconnected (Set.range τ) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image τ hτ.continuous.continuousOn
  have hsub : Set.Icc (0 : ℝ≥0∞) ⊤ ⊆ Set.range τ :=
    hs.Icc_subset ⟨1, hτ.map_one⟩ ⟨0, hτ.map_zero⟩
  intro y
  exact hsub ⟨zero_le, le_top⟩

/-- The inverse $\tau^{-1} : [0, \infty] \to [0, 1]$ of a strict generator $\tau$. -/
noncomputable def strictGenInv {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    ℝ≥0∞ → unitInterval :=
  (Equiv.ofBijective τ ⟨hτ.strictAnti.injective, hτ.surjective⟩).symm

/-- Left inverse law: $\tau^{-1}(\tau(x)) = x$. -/
@[simp]
lemma strictGenInv_apply_gen {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (x : unitInterval) : strictGenInv hτ (τ x) = x :=
  (Equiv.ofBijective τ ⟨hτ.strictAnti.injective, hτ.surjective⟩).symm_apply_apply x

/-- Right inverse law: $\tau(\tau^{-1}(y)) = y$. -/
lemma apply_strictGenInv {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (y : ℝ≥0∞) :
    τ (strictGenInv hτ y) = y :=
  (Equiv.ofBijective τ ⟨hτ.strictAnti.injective, hτ.surjective⟩).apply_symm_apply y

/-- For any strict generator $\tau$, its true inverse coincides with the unit-interval
pseudo-inverse: $\tau^{-1}(y) = \tau^{(-1)}(y)$. -/
theorem strictGenInv_eq_unitPseudoInverse {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (y : ℝ≥0∞) : strictGenInv hτ y = Order.unitPseudoInverse τ y := by
  set x₀ : unitInterval := strictGenInv hτ y
  have hx₀ : τ x₀ = y := apply_strictGenInv hτ y
  refine le_antisymm ?_ ?_
  · by_contra hnot
    obtain ⟨z, hzl, hzr⟩ := exists_between (lt_of_not_ge hnot)
    exact not_lt_of_ge (Order.le_unitPseudoInverse (hx₀ ▸ hτ.strictAnti hzr)) hzl
  · rw [Order.unitPseudoInverse_le_iff]
    intro x hx
    exact (hτ.strictAnti.lt_iff_gt.mp (hx₀.symm ▸ hx)).le

/-- Boundary value of the strict generator inverse at $0$: $\tau^{-1}(0) = 1$. -/
@[simp]
lemma strictGenInv_zero {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    strictGenInv hτ 0 = 1 := by
  rw [← hτ.map_one, strictGenInv_apply_gen]

/-- Boundary value of the strict generator inverse at $\infty$: $\tau^{-1}(\infty) = 0$. -/
@[simp]
lemma strictGenInv_top {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    strictGenInv hτ ⊤ = 0 := by
  rw [← hτ.map_zero, strictGenInv_apply_gen]

/-- The inverse of a strict generator is strictly antitone. -/
lemma strictGenInv_strictAnti {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    StrictAnti (strictGenInv hτ) := by
  intro y₁ y₂ hy
  by_contra hle
  have := hτ.strictAnti.antitone (le_of_not_gt hle)
  rw [apply_strictGenInv hτ, apply_strictGenInv hτ] at this
  exact not_lt_of_ge this hy

/-- The inverse of a strict generator is continuous. -/
lemma strictGenInv_continuous {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    Continuous (strictGenInv hτ) :=
  (hτ.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective τ ⟨hτ.strictAnti.injective, hτ.surjective⟩)).continuous_symm

/-- Characterization of vanishing of $\tau^{-1}$: $\tau^{-1}(y) = 0 \iff y = \infty$. -/
lemma strictGenInv_eq_zero_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {y : ℝ≥0∞} :
    strictGenInv hτ y = 0 ↔ y = ⊤ := by
  rw [← strictGenInv_top hτ]; exact (strictGenInv_strictAnti hτ).injective.eq_iff

/-- Characterization of unit value of $\tau^{-1}$: $\tau^{-1}(y) = 1 \iff y = 0$. -/
lemma strictGenInv_eq_one_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {y : ℝ≥0∞} :
    strictGenInv hτ y = 1 ↔ y = 0 := by
  rw [← strictGenInv_zero hτ]; exact (strictGenInv_strictAnti hτ).injective.eq_iff

/-- Positivity characterization: $0 < \tau^{-1}(y) \iff y < \infty$. -/
lemma strictGenInv_pos_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {y : ℝ≥0∞} :
    0 < strictGenInv hτ y ↔ y < ⊤ := by
  rw [← strictGenInv_top hτ]; exact (strictGenInv_strictAnti hτ).lt_iff_gt

/-- Sub-unit characterization: $\tau^{-1}(y) < 1 \iff 0 < y$. -/
lemma strictGenInv_lt_one_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {y : ℝ≥0∞} :
    strictGenInv hτ y < 1 ↔ 0 < y := by
  rw [← strictGenInv_zero hτ]; exact (strictGenInv_strictAnti hτ).lt_iff_gt

/-- The dual additive generator $\zeta(x) = \tau(1 - x)$ associated with a strict generator $\tau$,
generating the dual triangular conorm $T^*$. -/
def dualStrictGen (τ : unitInterval → ℝ≥0∞) (x : unitInterval) : ℝ≥0∞ :=
  τ (σ x)

/-- Definitional expansion of `TNorm.dualStrictGen`. -/
lemma dualStrictGen_def (τ : unitInterval → ℝ≥0∞) (x : unitInterval) :
    dualStrictGen τ x = τ (σ x) := by rfl

/-- The dual generator $\zeta(x) = \tau(1 - x)$ of a strict generator is strictly increasing. -/
lemma dualStrictGen_strictMono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    StrictMono (dualStrictGen τ) := fun _ _ hxy ↦
  hτ.strictAnti (symm_lt_symm_iff.mpr hxy)

/-- The dual generator $\zeta(x) = \tau(1 - x)$ of a strict generator is continuous. -/
lemma dualStrictGen_continuous {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    Continuous (dualStrictGen τ) :=
  hτ.continuous.comp unitInterval.continuous_symm

/-- Boundary value of the dual generator at $0$: $\zeta(0) = 0$. -/
@[simp]
lemma dualStrictGen_zero {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    dualStrictGen τ 0 = 0 := by
  rw [dualStrictGen_def, unitInterval.symm_zero, hτ.map_one]

/-- Boundary value of the dual generator at $1$: $\zeta(1) = \infty$. -/
@[simp]
lemma dualStrictGen_one {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    dualStrictGen τ 1 = ⊤ := by
  rw [dualStrictGen_def, unitInterval.symm_one, hτ.map_zero]

/-- Characterization of vanishing of the dual generator: $\zeta(x) = 0 \iff x = 0$. -/
lemma dualStrictGen_eq_zero_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} : dualStrictGen τ x = 0 ↔ x = 0 := by
  rw [← dualStrictGen_zero hτ]; exact (dualStrictGen_strictMono hτ).injective.eq_iff

/-- Characterization of infinity of the dual generator: $\zeta(x) = \infty \iff x = 1$. -/
lemma dualStrictGen_eq_top_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} : dualStrictGen τ x = ⊤ ↔ x = 1 := by
  rw [← dualStrictGen_one hτ]; exact (dualStrictGen_strictMono hτ).injective.eq_iff

/-- The inverse $\zeta^{-1}(y) = 1 - \tau^{-1}(y)$ of the dual additive generator. -/
noncomputable def dualStrictGenInv {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (y : ℝ≥0∞) : unitInterval :=
  σ (strictGenInv hτ y)

/-- Definitional expansion of `TNorm.dualStrictGenInv`. -/
lemma dualStrictGenInv_def {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (y : ℝ≥0∞) :
    dualStrictGenInv hτ y = σ (strictGenInv hτ y) := by rfl

/-- Left inverse law for the dual generator: $\zeta^{-1}(\zeta(x)) = x$. -/
@[simp]
lemma dualStrictGenInv_apply {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (x : unitInterval) : dualStrictGenInv hτ (dualStrictGen τ x) = x := by
  rw [dualStrictGenInv_def, dualStrictGen_def, strictGenInv_apply_gen, unitInterval.symm_symm]

/-- Right inverse law for the dual generator: $\zeta(\zeta^{-1}(y)) = y$. -/
@[simp]
lemma apply_dualStrictGenInv {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (y : ℝ≥0∞) :
    dualStrictGen τ (dualStrictGenInv hτ y) = y := by
  rw [dualStrictGen_def, dualStrictGenInv_def, unitInterval.symm_symm, apply_strictGenInv hτ]

/-- Boundary value of the dual generator inverse at $0$: $\zeta^{-1}(0) = 0$. -/
@[simp]
lemma dualStrictGenInv_zero {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    dualStrictGenInv hτ 0 = 0 := by
  rw [dualStrictGenInv_def, strictGenInv_zero, unitInterval.symm_one]

/-- Boundary value of the dual generator inverse at $\infty$: $\zeta^{-1}(\infty) = 1$. -/
@[simp]
lemma dualStrictGenInv_top {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    dualStrictGenInv hτ ⊤ = 1 := by
  rw [dualStrictGenInv_def, strictGenInv_top, unitInterval.symm_zero]

/-- The dual generator inverse $\zeta^{-1}$ is strictly increasing. -/
lemma dualStrictGenInv_strictMono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    StrictMono (dualStrictGenInv hτ) := fun _ _ hy ↦
  symm_lt_symm_iff.mpr (strictGenInv_strictAnti hτ hy)

/-- The dual generator inverse $\zeta^{-1}$ is continuous. -/
lemma dualStrictGenInv_continuous {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) :
    Continuous (dualStrictGenInv hτ) :=
  unitInterval.continuous_symm.comp (strictGenInv_continuous hτ)

/-- The strict triangular norm $T(x, y) = \tau^{-1}(\tau(x) + \tau(y))$ generated by a strict
generator $\tau : [0, 1] \to [0, \infty]$. -/
noncomputable def ofStrictGenerator (τ : unitInterval → ℝ≥0∞)
    (hτ : IsStrictGenerator τ) : TNorm where
  toFun x y := strictGenInv hτ (τ x + τ y)
  assoc' x y z := by rw [apply_strictGenInv hτ, apply_strictGenInv hτ, add_assoc]
  comm' x y := by rw [add_comm]
  mono' _ _ _ _ hx hy :=
    (strictGenInv_strictAnti hτ).antitone
      (add_le_add (hτ.strictAnti.antitone hx) (hτ.strictAnti.antitone hy))
  one_left' x := by rw [hτ.map_one, zero_add, strictGenInv_apply_gen]

/-- Evaluation formula for `TNorm.ofStrictGenerator`. -/
@[simp, grind =]
lemma ofStrictGenerator_apply (τ : unitInterval → ℝ≥0∞) (hτ : IsStrictGenerator τ)
    (x y : unitInterval) : ofStrictGenerator τ hτ x y = strictGenInv hτ (τ x + τ y) := by rfl

/-- Every triangular norm built from a strict generator is strict. -/
theorem isStrict_ofStrictGenerator (τ : unitInterval → ℝ≥0∞) (hτ : IsStrictGenerator τ) :
    (ofStrictGenerator τ hτ).IsStrict := by
  refine ⟨?_, ?_⟩
  · rw [PaperLib.TNorm.isContinuous_iff]
    exact (strictGenInv_continuous hτ).comp
      ((hτ.continuous.comp continuous_fst).add (hτ.continuous.comp continuous_snd))
  · intro x y z hx hyz
    rw [ofStrictGenerator_apply, ofStrictGenerator_apply]
    exact strictGenInv_strictAnti hτ
      (ENNReal.add_lt_add_left (hτ.lt_top_of_pos hx).ne (hτ.strictAnti hyz))

/-- A strict generator $\tau$ is an additive generator of `TNorm.ofStrictGenerator τ hτ`. -/
theorem isAdditiveGenerator_ofStrictGenerator (τ : unitInterval → ℝ≥0∞)
    (hτ : IsStrictGenerator τ) : (ofStrictGenerator τ hτ).IsAdditiveGenerator τ :=
  ⟨hτ.strictAnti, hτ.continuous.continuousAt, hτ.map_one,
    fun x y ↦ Set.mem_union_left _ (hτ.surjective (τ x + τ y)),
    fun x y ↦ by rw [ofStrictGenerator_apply, strictGenInv_eq_unitPseudoInverse]⟩

/-- Closed-form $n$-ary evaluation of a strict t-norm in terms of any strict additive generator:
$T^{(n)}(a_1, \dots, a_n) = \tau^{-1}\bigl(\sum_{i=1}^n \tau(a_i)\bigr)$. -/
theorem nary_eq_of_isAdditiveGenerator {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ}
    (a : Fin n → unitInterval) :
    T.nary a = strictGenInv hτ (∑ i : Fin n, τ (a i)) := by
  induction n with
  | zero => rw [nary_zero, Finset.univ_eq_empty, Finset.sum_empty, strictGenInv_zero]
  | succ n ih =>
    rw [nary_succ, ih, hg.2.2.2.2, ← strictGenInv_eq_unitPseudoInverse hτ,
      apply_strictGenInv hτ, Fin.sum_univ_castSucc]
    rfl

end TNorm

namespace SNorm

/-- Closed-form $n$-ary evaluation of the dual t-conorm $T^*$ of a strict t-norm in terms of its
dual generator $\zeta(x) = \tau(1 - x)$:
$(T^*)^{(n)}(a_1, \dots, a_n) = \zeta^{-1}\bigl(\sum_{i=1}^n \zeta(a_i)\bigr)$. -/
theorem nary_toSNorm_eq_of_isAdditiveGenerator {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : TNorm.IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ}
    (a : Fin n → unitInterval) :
    T.toSNorm.nary a = TNorm.dualStrictGenInv hτ (∑ i : Fin n, TNorm.dualStrictGen τ (a i)) := by
  rw [TNorm.toSNorm_nary, TNorm.nary_eq_of_isAdditiveGenerator hτ hg,
    TNorm.dualStrictGenInv_def]
  rfl

end SNorm

/-! ### Aczél--Ling / Klement--Mesiar--Pap characterization of strict t-norms -/

namespace TNorm

private lemma nnrat_coe_real (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = (q : ℝ) := by
  rw [NNRat.cast_def, NNRat.cast_def]
  push_cast
  rfl

private lemma coe_nnrat_ennreal (q : ℚ≥0) :
    ((q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
  rw [← nnrat_coe_real, ENNReal.ofReal_coe_nnreal]

private lemma toReal_coe_nnrat (q : ℚ≥0) :
    (((q : ℝ≥0) : ℝ≥0∞)).toReal = (q : ℝ) := by
  rw [ENNReal.coe_toReal, nnrat_coe_real]

private lemma pow_mul (T : TNorm) (a : unitInterval) (m n : ℕ) :
    PaperLib.TNorm.pow T a (m * n) = PaperLib.TNorm.pow T (PaperLib.TNorm.pow T a m) n := by
  induction n with
  | zero => simp [PaperLib.TNorm.pow_zero T]
  | succ n ih =>
    rw [Nat.mul_succ, PaperLib.TNorm.pow_add T, PaperLib.TNorm.pow_succ T, ih, T.comm]

private lemma pow_T_mul (T : TNorm) (a b : unitInterval) (n : ℕ) :
    PaperLib.TNorm.pow T (T a b) n = T (PaperLib.TNorm.pow T a n) (PaperLib.TNorm.pow T b n) := by
  induction n with
  | zero => simp [PaperLib.TNorm.pow_zero T, T.one_left]
  | succ n ih =>
    rw [PaperLib.TNorm.pow_succ T, PaperLib.TNorm.pow_succ T, PaperLib.TNorm.pow_succ T, ih]
    calc T (T a b) (T (PaperLib.TNorm.pow T a n) (PaperLib.TNorm.pow T b n))
        = T a (T b (T (PaperLib.TNorm.pow T a n) (PaperLib.TNorm.pow T b n))) := T.assoc _ _ _
      _ = T a (T (T b (PaperLib.TNorm.pow T a n)) (PaperLib.TNorm.pow T b n)) := by rw [T.assoc]
      _ = T a (T (T (PaperLib.TNorm.pow T a n) b) (PaperLib.TNorm.pow T b n)) := by
          rw [T.comm b (PaperLib.TNorm.pow T a n)]
      _ = T a (T (PaperLib.TNorm.pow T a n) (T b (PaperLib.TNorm.pow T b n))) := by rw [T.assoc]
      _ = T (T a (PaperLib.TNorm.pow T a n)) (T b (PaperLib.TNorm.pow T b n)) :=
          (T.assoc _ _ _).symm

private lemma pow_zero_base (T : TNorm) {n : ℕ} (hn : 0 < n) : PaperLib.TNorm.pow T 0 n = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  rw [PaperLib.TNorm.pow_succ T, T.zero_left]

private lemma pow_one_base (T : TNorm) (n : ℕ) : PaperLib.TNorm.pow T 1 n = 1 := by
  induction n with
  | zero => exact PaperLib.TNorm.pow_zero T 1
  | succ n ih => rw [PaperLib.TNorm.pow_succ T, T.one_left, ih]

private lemma pow_pos_of_isStrict {T : TNorm} (hT : T.IsStrict) {a : unitInterval} (ha : 0 < a)
    (n : ℕ) : 0 < PaperLib.TNorm.pow T a n := by
  induction n with
  | zero => rw [PaperLib.TNorm.pow_zero T]; exact zero_lt_one
  | succ n ih => rw [PaperLib.TNorm.pow_succ T]; exact hT.hasNoZeroDivisors.pos_iff.mpr ⟨ha, ih⟩

private lemma pow_strictMono_of_isStrict {T : TNorm} (hT : T.IsStrict) {n : ℕ} (hn : 0 < n) :
    StrictMono (fun a : unitInterval ↦ PaperLib.TNorm.pow T a n) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  induction k with
  | zero => intro a b hab; simpa [PaperLib.TNorm.pow_one T] using hab
  | succ k ih =>
    intro a b hab
    dsimp only
    have hb : 0 < b := lt_of_le_of_lt a.property.1 hab
    rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha0 | ha
    · have ha' : a = 0 := Subtype.ext ha0.symm
      rw [ha', T.pow_zero_base (Nat.succ_pos _)]
      exact pow_pos_of_isStrict hT hb _
    · rw [PaperLib.TNorm.pow_succ T, PaperLib.TNorm.pow_succ T]
      exact lt_trans (hT.isStrictlyMonotone.lt_of_lt_right ha (ih (Nat.succ_pos _) hab))
        (hT.isStrictlyMonotone.lt_of_lt_left (pow_pos_of_isStrict hT hb _) hab)

private lemma pow_strictAnti_of_isStrict {T : TNorm} (hT : T.IsStrict) {a : unitInterval}
    (ha0 : 0 < a) (ha1 : a < 1) : StrictAnti (fun n : ℕ ↦ PaperLib.TNorm.pow T a n) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [PaperLib.TNorm.pow_succ T]
    simpa [T.one_left] using hT.isStrictlyMonotone.lt_of_lt_left (pow_pos_of_isStrict hT ha0 n) ha1

private lemma pow_antitone_nat (T : TNorm) (a : unitInterval) :
    Antitone (fun n : ℕ ↦ PaperLib.TNorm.pow T a n) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [PaperLib.TNorm.pow_succ T]; exact T.le_right a (PaperLib.TNorm.pow T a n)

private lemma tendsto_pow_zero_of_isStrict {T : TNorm} (hT : T.IsStrict) {a : unitInterval}
    (ha : a < 1) : Tendsto (fun n : ℕ ↦ PaperLib.TNorm.pow T a n) atTop (𝓝 0) := by
  set L : unitInterval := ⨅ n : ℕ, PaperLib.TNorm.pow T a n
  have hlim : Tendsto (fun n : ℕ ↦ PaperLib.TNorm.pow T a n) atTop (𝓝 L) :=
    tendsto_atTop_iInf (pow_antitone_nat T a)
  have hshift : Tendsto (fun n : ℕ ↦ PaperLib.TNorm.pow T a (n + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : T a L = L := tendsto_nhds_unique
    (by simpa only [PaperLib.TNorm.pow_succ T] using
      hT.isContinuous.tendsto_mul tendsto_const_nhds hlim) hshift
  have hL0 : L = 0 := by
    by_contra hne
    have hpos : 0 < L := lt_of_le_of_ne zero_le (Ne.symm hne)
    exact (show T a L < L by simpa [T.one_left] using
      hT.isStrictlyMonotone.lt_of_lt_left hpos ha).ne hfix
  rwa [hL0] at hlim

private lemma pow_surjective_of_isStrict {T : TNorm} (hT : T.IsStrict) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun a : unitInterval ↦ PaperLib.TNorm.pow T a n) := by
  have hs : IsPreconnected (Set.range (fun a : unitInterval ↦ PaperLib.TNorm.pow T a n)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (PaperLib.TNorm.continuous_pow hT.isContinuous n).continuousOn
  have hsub : Set.Icc (0 : unitInterval) 1 ⊆
      Set.range (fun a : unitInterval ↦ PaperLib.TNorm.pow T a n) :=
    hs.Icc_subset ⟨0, T.pow_zero_base hn⟩ ⟨1, T.pow_one_base n⟩
  exact fun y ↦ hsub ⟨zero_le, unitInterval.le_one y⟩

private noncomputable def strictRoot {T : TNorm} (hT : T.IsStrict) (n : ℕ) (hn : 0 < n) :
    unitInterval → unitInterval :=
  (Equiv.ofBijective (fun a : unitInterval ↦ PaperLib.TNorm.pow T a n)
    ⟨(pow_strictMono_of_isStrict hT hn).injective, pow_surjective_of_isStrict hT hn⟩).symm

private lemma pow_strictRoot {T : TNorm} (hT : T.IsStrict) {n : ℕ} (hn : 0 < n)
    (x : unitInterval) : PaperLib.TNorm.pow T (strictRoot hT n hn x) n = x :=
  (Equiv.ofBijective (fun a : unitInterval ↦ PaperLib.TNorm.pow T a n)
    ⟨(pow_strictMono_of_isStrict hT hn).injective,
      pow_surjective_of_isStrict hT hn⟩).apply_symm_apply x

private noncomputable def strictRatPow {T : TNorm} (hT : T.IsStrict) (q : ℚ≥0) : unitInterval :=
  PaperLib.TNorm.pow T (strictRoot hT q.den q.den_pos halfUnitInterval) q.num

private lemma pow_strictRatPow_eq {T : TNorm} (hT : T.IsStrict) (q : ℚ≥0) {m n : ℕ}
    (hmn : q.num * n = m * q.den) :
    PaperLib.TNorm.pow T (strictRatPow hT q) n = PaperLib.TNorm.pow T halfUnitInterval m := by
  apply (pow_strictMono_of_isStrict hT q.den_pos).injective
  dsimp only [strictRatPow]
  rw [← T.pow_mul, ← T.pow_mul, ← T.pow_mul]
  calc PaperLib.TNorm.pow T (strictRoot hT q.den q.den_pos halfUnitInterval) (q.num * (n * q.den))
      = PaperLib.TNorm.pow T (strictRoot hT q.den q.den_pos halfUnitInterval)
          (q.den * (q.num * n)) := by
        ring_nf
    _ = PaperLib.TNorm.pow T
          (PaperLib.TNorm.pow T (strictRoot hT q.den q.den_pos halfUnitInterval) q.den)
          (q.num * n) :=
        T.pow_mul _ _ _
    _ = PaperLib.TNorm.pow T halfUnitInterval (q.num * n) := by rw [pow_strictRoot]
    _ = PaperLib.TNorm.pow T halfUnitInterval (m * q.den) := by rw [hmn]

private lemma strictRatPow_add {T : TNorm} (hT : T.IsStrict) (q₁ q₂ : ℚ≥0) :
    strictRatPow hT (q₁ + q₂) = T (strictRatPow hT q₁) (strictRatPow hT q₂) := by
  set N : ℕ := q₁.den * q₂.den
  apply (pow_strictMono_of_isStrict hT (Nat.mul_pos q₁.den_pos q₂.den_pos)).injective
  dsimp only
  have hnum : (q₁ + q₂).num * N = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
    have hq : ((q₁ + q₂ : ℚ≥0) : ℝ) = (q₁ : ℝ) + (q₂ : ℝ) := by push_cast; rfl
    rw [NNRat.cast_def, NNRat.cast_def, NNRat.cast_def] at hq
    have hd1 : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_pos.ne'
    have hd2 : (q₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_pos.ne'
    have hd12 : ((q₁ + q₂).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_pos.ne'
    have hreal : ((q₁ + q₂).num : ℝ) * ((q₁.den : ℝ) * (q₂.den : ℝ)) =
        ((q₁.num : ℝ) * (q₂.den : ℝ) + (q₂.num : ℝ) * (q₁.den : ℝ)) * ((q₁ + q₂).den : ℝ) := by
      field_simp at hq; linarith
    exact_mod_cast hreal
  rw [pow_strictRatPow_eq hT (q₁ + q₂) hnum, T.pow_T_mul,
    pow_strictRatPow_eq hT q₁ (m := q₁.num * q₂.den) (by ring),
    pow_strictRatPow_eq hT q₂ (m := q₂.num * q₁.den) (by ring), ← PaperLib.TNorm.pow_add T]

private lemma strictRatPow_strictAnti {T : TNorm} (hT : T.IsStrict) :
    StrictAnti (strictRatPow hT) := by
  intro q₁ q₂ hq
  set N : ℕ := q₁.den * q₂.den
  have hN : 0 < N := Nat.mul_pos q₁.den_pos q₂.den_pos
  have hlt_num : q₁.num * q₂.den < q₂.num * q₁.den := by
    have hqr : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq
    rw [NNRat.cast_def, NNRat.cast_def] at hqr
    exact_mod_cast (div_lt_div_iff₀ (Nat.cast_pos.mpr q₁.den_pos)
      (Nat.cast_pos.mpr q₂.den_pos)).mp hqr
  have hhalf0 : 0 < halfUnitInterval := lt_of_le_of_ne zero_le halfUnitInterval_ne_zero.symm
  have hhalf1 : halfUnitInterval < 1 :=
    lt_of_le_of_ne (unitInterval.le_one _) halfUnitInterval_ne_one
  have hpow : PaperLib.TNorm.pow T (strictRatPow hT q₂) N <
      PaperLib.TNorm.pow T (strictRatPow hT q₁) N := by
    rw [pow_strictRatPow_eq hT q₁ (m := q₁.num * q₂.den) (by dsimp only [N]; ring),
      pow_strictRatPow_eq hT q₂ (m := q₂.num * q₁.den) (by dsimp only [N]; ring)]
    exact pow_strictAnti_of_isStrict hT hhalf0 hhalf1 hlt_num
  exact (pow_strictMono_of_isStrict hT hN).lt_iff_lt.mp hpow

private lemma strictRatPow_natCast {T : TNorm} (hT : T.IsStrict) (n : ℕ) :
    strictRatPow hT (n : ℚ≥0) = PaperLib.TNorm.pow T halfUnitInterval n := by
  simpa [PaperLib.TNorm.pow_one T] using pow_strictRatPow_eq hT (n : ℚ≥0) (m := n) (n :=
    1) (by simp)

private lemma strictRatPow_inv_succ {T : TNorm} (hT : T.IsStrict) (n : ℕ) :
    PaperLib.TNorm.pow T (strictRatPow hT (1 / ((n : ℚ≥0) + 1))) (n + 1) = halfUnitInterval := by
  set q : ℚ≥0 := 1 / ((n : ℚ≥0) + 1)
  have hnum : q.num * (n + 1) = 1 * q.den := by
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := NNRat.cast_def q
    have hq' : (q : ℝ) = 1 / ((n : ℝ) + 1) := by dsimp only [q]; push_cast; rfl
    rw [hq'] at hq
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hreal : (q.num : ℝ) * ((n : ℝ) + 1) = 1 * (q.den : ℝ) := by field_simp at hq; linarith
    exact_mod_cast hreal
  simpa [PaperLib.TNorm.pow_one T] using pow_strictRatPow_eq hT q hnum

private lemma tendsto_strictRatPow_inv_succ {T : TNorm} (hT : T.IsStrict) :
    Tendsto (fun n : ℕ ↦ strictRatPow hT (1 / ((n : ℚ≥0) + 1))) atTop (𝓝 1) := by
  set u : ℕ → unitInterval := fun n ↦ strictRatPow hT (1 / ((n : ℚ≥0) + 1))
  have hmono : Monotone u := monotone_nat_of_le_succ fun n ↦ by
    have h1 : (0 : ℚ≥0) < (n : ℚ≥0) + 1 := by positivity
    have h2 : (n : ℚ≥0) + 1 < ((n + 1 : ℕ) : ℚ≥0) + 1 := by
      have hn : (n : ℚ≥0) < ((n + 1 : ℕ) : ℚ≥0) := by exact_mod_cast Nat.lt_succ_self n
      gcongr
    exact (strictRatPow_strictAnti hT (one_div_lt_one_div_of_lt h1 h2)).le
  set L : unitInterval := ⨆ n : ℕ, u n
  have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_iSup hmono
  have hL1 : L = 1 := by
    by_contra hne
    have hLlt : L < 1 := lt_of_le_of_ne (unitInterval.le_one L) hne
    have hhalf0 : 0 < halfUnitInterval := lt_of_le_of_ne zero_le halfUnitInterval_ne_zero.symm
    rcases ((tendsto_pow_zero_of_isStrict hT hLlt).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hhalf0) |>.exists with ⟨n, hn⟩
    have hle : halfUnitInterval ≤ PaperLib.TNorm.pow T L (n + 1) := by
      rw [← strictRatPow_inv_succ hT n]; exact PaperLib.TNorm.pow_mono T (le_iSup u n) (n + 1)
    exact not_lt_of_ge hle hn
  rwa [hL1] at hlim

private lemma exists_nnrat_btwn {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℚ≥0, a < ((q : ℝ≥0) : ℝ≥0∞) ∧ ((q : ℝ≥0) : ℝ≥0∞) < b := by
  have ha_top : a ≠ ⊤ := hab.ne_top
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hn
    refine ⟨n, ?_, ENNReal.coe_lt_top⟩
    rw [← ENNReal.ofReal_toReal ha_top, coe_nnrat_ennreal]
    simpa using (ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr hn
  · have hlt : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha_top hb_top).mpr hab
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hlt
    have hr0 : (0 : ℚ) ≤ r := by
      exact_mod_cast le_trans ENNReal.toReal_nonneg har.le
    let q : ℚ≥0 := r.toNNRat
    have hqr : (q : ℝ) = (r : ℝ) := by
      exact_mod_cast Rat.coe_toNNRat r hr0
    refine ⟨q, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal ha_top, coe_nnrat_ennreal]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt ENNReal.toReal_nonneg (hqr ▸ har))).mpr (hqr ▸ har)
    · rw [← ENNReal.ofReal_toReal hb_top, coe_nnrat_ennreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt)).mpr
        (hqr ▸ hrb)

private noncomputable def strictExt {T : TNorm} (hT : T.IsStrict) (t : ℝ≥0∞) : unitInterval :=
  ⨆ (q : ℚ≥0) (_ : t < ((q : ℝ≥0) : ℝ≥0∞)), strictRatPow hT q

private lemma strictExt_antitone {T : TNorm} (hT : T.IsStrict) : Antitone (strictExt hT) :=
  fun _ _ hst ↦ iSup₂_le fun q hqt ↦ le_iSup₂_of_le q (lt_of_le_of_lt hst hqt) le_rfl

private lemma strictExt_top {T : TNorm} (hT : T.IsStrict) : strictExt hT ⊤ = 0 :=
  le_antisymm (iSup₂_le fun _ hq ↦ (not_lt_of_ge le_top hq).elim) zero_le

private lemma strictExt_zero {T : TNorm} (hT : T.IsStrict) : strictExt hT 0 = 1 := by
  refine le_antisymm (unitInterval.le_one _) ?_
  have hle : ∀ n : ℕ, strictRatPow hT (1 / ((n : ℚ≥0) + 1)) ≤ strictExt hT 0 := fun n ↦
    le_iSup₂_of_le (1 / ((n : ℚ≥0) + 1))
      (ENNReal.coe_pos.mpr (by exact_mod_cast (show (0 : ℚ≥0) < 1 / ((n : ℚ≥0) + 1) by positivity)))
      le_rfl
  exact le_of_tendsto' (tendsto_strictRatPow_inv_succ hT) hle

private lemma strictExt_rat {T : TNorm} (hT : T.IsStrict) (q : ℚ≥0) :
    strictExt hT ((q : ℝ≥0) : ℝ≥0∞) = strictRatPow hT q := by
  refine le_antisymm (iSup₂_le fun r hqr ↦ (strictRatPow_strictAnti hT
    (by exact_mod_cast ENNReal.coe_lt_coe.mp hqr)).le) ?_
  have hle : ∀ n : ℕ,
      T (strictRatPow hT q) (strictRatPow hT (1 / ((n : ℚ≥0) + 1))) ≤
        strictExt hT ((q : ℝ≥0) : ℝ≥0∞) := by
    intro n
    rw [← strictRatPow_add hT]
    have hqlt : q < q + 1 / ((n : ℚ≥0) + 1) := lt_add_of_pos_right q (by positivity)
    exact le_iSup₂_of_le (q + 1 / ((n : ℚ≥0) + 1))
      (ENNReal.coe_lt_coe.mpr (by exact_mod_cast hqlt)) le_rfl
  have hlim : Tendsto
      (fun n : ℕ ↦ T (strictRatPow hT q) (strictRatPow hT (1 / ((n : ℚ≥0) + 1))))
      atTop (𝓝 (strictRatPow hT q)) := by
    simpa [T.one_right] using
      hT.isContinuous.tendsto_mul tendsto_const_nhds (tendsto_strictRatPow_inv_succ hT)
  exact le_of_tendsto' hlim hle

private lemma strictExt_strictAnti {T : TNorm} (hT : T.IsStrict) : StrictAnti (strictExt hT) := by
  intro s t hst
  obtain ⟨q₁, hsq₁, hq₁t⟩ := exists_nnrat_btwn hst
  obtain ⟨q₂, hq₁q₂, hq₂t⟩ := exists_nnrat_btwn hq₁t
  have hq12 : q₁ < q₂ := by exact_mod_cast ENNReal.coe_lt_coe.mp hq₁q₂
  calc strictExt hT t ≤ strictExt hT ((q₂ : ℝ≥0) : ℝ≥0∞) := strictExt_antitone hT hq₂t.le
    _ = strictRatPow hT q₂ := strictExt_rat hT q₂
    _ < strictRatPow hT q₁ := strictRatPow_strictAnti hT hq12
    _ = strictExt hT ((q₁ : ℝ≥0) : ℝ≥0∞) := (strictExt_rat hT q₁).symm
    _ ≤ strictExt hT s := strictExt_antitone hT hsq₁.le

private lemma strictExt_add {T : TNorm} (hT : T.IsStrict) (s t : ℝ≥0∞) :
    strictExt hT (s + t) = T (strictExt hT s) (strictExt hT t) := by
  rcases eq_or_ne s ⊤ with rfl | hs
  · rw [top_add, strictExt_top, T.zero_left]
  rcases eq_or_ne t ⊤ with rfl | ht
  · rw [add_top, strictExt_top, T.zero_right]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun q hq ↦ ?_
    have hqreal : s.toReal + t.toReal < (q : ℝ) := by
      have h1 := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hs, ht⟩)
        ENNReal.coe_ne_top).mpr hq
      rwa [ENNReal.toReal_add hs ht, toReal_coe_nnrat] at h1
    set ε : ℝ := ((q : ℝ) - (s.toReal + t.toReal)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hs_nonneg : 0 ≤ s.toReal := ENNReal.toReal_nonneg
    have ht_nonneg : 0 ≤ t.toReal := ENNReal.toReal_nonneg
    have hs_lt : s < ENNReal.ofReal (s.toReal + ε) := by
      have h : ENNReal.ofReal s.toReal < ENNReal.ofReal (s.toReal + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal hs] at h
    have ht_lt : t < ENNReal.ofReal (t.toReal + ε) := by
      have h : ENNReal.ofReal t.toReal < ENNReal.ofReal (t.toReal + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal ht] at h
    obtain ⟨q₁, hsq₁, hq₁e⟩ := exists_nnrat_btwn hs_lt
    obtain ⟨q₂, htq₂, hq₂e⟩ := exists_nnrat_btwn ht_lt
    have hq₁r : (q₁ : ℝ) < s.toReal + ε := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr hq₁e
      rwa [toReal_coe_nnrat, ENNReal.toReal_ofReal (by linarith)] at h1
    have hq₂r : (q₂ : ℝ) < t.toReal + ε := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr hq₂e
      rwa [toReal_coe_nnrat, ENNReal.toReal_ofReal (by linarith)] at h1
    have hsum_lt : q₁ + q₂ < q := by
      have : ((q₁ + q₂ : ℚ≥0) : ℝ) < (q : ℝ) := by dsimp only [ε] at hq₁r hq₂r; push_cast; linarith
      exact_mod_cast this
    calc strictRatPow hT q ≤ strictRatPow hT (q₁ + q₂) := (strictRatPow_strictAnti hT hsum_lt).le
      _ = T (strictRatPow hT q₁) (strictRatPow hT q₂) := strictRatPow_add hT q₁ q₂
      _ ≤ T (strictExt hT s) (strictExt hT t) :=
        T.mono (le_iSup₂_of_le q₁ hsq₁ le_rfl) (le_iSup₂_of_le q₂ htq₂ le_rfl)
  · dsimp only [strictExt]
    rw [hT.isContinuous.iSup_mul]
    refine iSup_le fun q₁ ↦ ?_
    rw [hT.isContinuous.iSup_mul]
    refine iSup_le fun hq₁ ↦ ?_
    rw [hT.isContinuous.mul_iSup]
    refine iSup_le fun q₂ ↦ ?_
    rw [hT.isContinuous.mul_iSup]
    refine iSup_le fun hq₂ ↦ ?_
    rw [← strictRatPow_add hT]
    have hlt : s + t < (((q₁ + q₂ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) := by
      have hcast : (((q₁ + q₂ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
          ((q₁ : ℝ≥0) : ℝ≥0∞) + ((q₂ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [hcast]
      exact ENNReal.add_lt_add hq₁ hq₂
    exact le_iSup₂_of_le (q₁ + q₂) hlt le_rfl

private lemma strictExt_continuous {T : TNorm} (hT : T.IsStrict) : Continuous (strictExt hT) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    have hex : ∃ q : ℚ≥0, t₀ < ((q : ℝ≥0) : ℝ≥0∞) ∧ a < strictRatPow hT q := by
      by_contra hnot; push Not at hnot
      exact not_lt_of_ge (iSup₂_le hnot) ha
    rcases hex with ⟨q, hq, haq⟩
    filter_upwards [Iio_mem_nhds hq] with t ht
    calc a < strictRatPow hT q := haq
      _ = strictExt hT ((q : ℝ≥0) : ℝ≥0∞) := (strictExt_rat hT q).symm
      _ ≤ strictExt hT t := strictExt_antitone hT ht.le
  · intro b hb
    have hex : ∃ s < t₀, strictExt hT s < b := by
      rcases eq_or_ne t₀ ⊤ with rfl | ht₀_top
      · rw [strictExt_top] at hb
        have hhalf1 : halfUnitInterval < 1 :=
          lt_of_le_of_ne (unitInterval.le_one _) halfUnitInterval_ne_one
        rcases ((tendsto_pow_zero_of_isStrict hT hhalf1).eventually (gt_mem_nhds hb)).exists with
          ⟨n, hn⟩
        refine ⟨((n : ℚ≥0) : ℝ≥0), ENNReal.coe_lt_top, ?_⟩
        rwa [strictExt_rat hT (n : ℚ≥0), strictRatPow_natCast]
      · by_contra hnot; push Not at hnot
        have ht₀_pos : 0 < t₀ := by
          by_contra h0
          have ht0 : t₀ = 0 := le_antisymm (not_lt.mp h0) zero_le
          rw [ht0, strictExt_zero] at hb
          exact not_lt_of_ge (unitInterval.le_one b) hb
        have ht₀_real_pos : 0 < t₀.toReal := ENNReal.toReal_pos ht₀_pos.ne' ht₀_top
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht₀_real_pos
        have hle : ∀ n : ℕ,
            T b (strictRatPow hT (1 / (((n + N : ℕ) : ℚ≥0) + 1))) ≤ strictExt hT t₀ := by
          intro n
          set q : ℚ≥0 := 1 / (((n + N : ℕ) : ℚ≥0) + 1)
          have hq_lt : ((q : ℝ≥0) : ℝ≥0∞) < t₀ := by
            rw [← ENNReal.ofReal_toReal ht₀_top, coe_nnrat_ennreal]
            have hqr : (q : ℝ) < t₀.toReal := by
              have h1 : (q : ℝ) = 1 / (((n + N : ℕ) : ℝ) + 1) := by dsimp only [q]; push_cast; rfl
              rw [h1]
              exact lt_of_le_of_lt (by gcongr; exact Nat.cast_le.mpr (Nat.le_add_left N n)) hN
            exact (ENNReal.ofReal_lt_ofReal_iff ht₀_real_pos).mpr hqr
          set s : ℝ≥0∞ := t₀ - ((q : ℝ≥0) : ℝ≥0∞)
          have hs_lt : s < t₀ := ENNReal.sub_lt_self ht₀_top ht₀_pos.ne'
            (ENNReal.coe_pos.mpr (by exact_mod_cast (show (0 : ℚ≥0) < q by
              dsimp only [q]; positivity))).ne'
          calc T b (strictRatPow hT q)
              ≤ T (strictExt hT s) (strictExt hT ((q : ℝ≥0) : ℝ≥0∞)) := by
                rw [strictExt_rat hT q]; exact T.mono (hnot s hs_lt) le_rfl
            _ = strictExt hT (s + ((q : ℝ≥0) : ℝ≥0∞)) := (strictExt_add hT s _).symm
            _ = strictExt hT t₀ := by rw [tsub_add_cancel_of_le hq_lt.le]
        have hlim : Tendsto
            (fun n : ℕ ↦ T b (strictRatPow hT (1 / (((n + N : ℕ) : ℚ≥0) + 1))))
            atTop (𝓝 b) := by
          simpa [T.one_right] using hT.isContinuous.tendsto_mul tendsto_const_nhds
            ((tendsto_strictRatPow_inv_succ hT).comp (tendsto_add_atTop_nat N))
        exact not_lt_of_ge (le_of_tendsto' hlim hle) hb
    rcases hex with ⟨s, hs, hsb⟩
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact lt_of_le_of_lt (strictExt_antitone hT ht.le) hsb

private lemma strictExt_surjective {T : TNorm} (hT : T.IsStrict) :
    Function.Surjective (strictExt hT) := by
  have hs : IsPreconnected (Set.range (strictExt hT)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image (strictExt hT) (strictExt_continuous hT).continuousOn
  have hsub : Set.Icc (0 : unitInterval) 1 ⊆ Set.range (strictExt hT) :=
    hs.Icc_subset ⟨⊤, strictExt_top hT⟩ ⟨0, strictExt_zero hT⟩
  exact fun y ↦ hsub ⟨zero_le, unitInterval.le_one y⟩

/-- Aczél--Ling / Klement--Mesiar--Pap representation theorem (Theorem 5.1): every strict
triangular norm admits a continuous strict additive generator $\tau : [0, 1] \to [0, \infty]$. -/
theorem IsStrict.exists_isStrictGenerator {T : TNorm} (hT : T.IsStrict) :
    ∃ τ : unitInterval → ℝ≥0∞, IsStrictGenerator τ ∧ T.IsAdditiveGenerator τ := by
  let e : ℝ≥0∞ ≃ unitInterval := Equiv.ofBijective (strictExt hT)
    ⟨(strictExt_strictAnti hT).injective, strictExt_surjective hT⟩
  let τ : unitInterval → ℝ≥0∞ := e.symm
  have hτG : ∀ t : ℝ≥0∞, τ (strictExt hT t) = t := fun t ↦ e.symm_apply_apply t
  have hGτ : ∀ x : unitInterval, strictExt hT (τ x) = x := fun x ↦ e.apply_symm_apply x
  have hτ_anti : StrictAnti τ := fun x y hxy ↦ by
    by_contra hle
    have := (strictExt_strictAnti hT).antitone (le_of_not_gt hle)
    rw [hGτ, hGτ] at this; exact not_lt_of_ge this hxy
  have hτ_cont : Continuous τ :=
    ((strictExt_continuous hT).homeoOfEquivCompactToT2 (f := e)).continuous_symm
  have hτ_one : τ 1 = 0 := by rw [← strictExt_zero hT, hτG]
  have hτ_zero : τ 0 = ⊤ := by rw [← strictExt_top hT, hτG]
  have hstrict : IsStrictGenerator τ := ⟨hτ_anti, hτ_cont, hτ_one, hτ_zero⟩
  have hinv : ∀ y : ℝ≥0∞, strictGenInv hstrict y = strictExt hT y := fun y ↦
    hstrict.strictAnti.injective (by rw [apply_strictGenInv hstrict, hτG])
  refine ⟨τ, hstrict, hτ_anti, hτ_cont.continuousAt, hτ_one,
    fun x y ↦ Set.mem_union_left _ (hstrict.surjective (τ x + τ y)), fun x y ↦ ?_⟩
  rw [← strictGenInv_eq_unitPseudoInverse hstrict, hinv, strictExt_add, hGτ, hGτ]

/-- Characterization of strict triangular norms by continuous additive generators with
$\tau(0) = \infty$. -/
theorem isStrict_iff_exists_continuous_additiveGenerator (T : TNorm) :
    T.IsStrict ↔ ∃ τ : unitInterval → ℝ≥0∞,
      Continuous τ ∧ τ 0 = ⊤ ∧ T.IsAdditiveGenerator τ := by
  constructor
  · intro hT
    obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
    exact ⟨τ, hτ.continuous, hτ.map_zero, hg⟩
  · rintro ⟨τ, hcont, hzero, hg⟩
    have hτ : IsStrictGenerator τ := ⟨hg.1, hcont, hg.2.2.1, hzero⟩
    have hEq : T = ofStrictGenerator τ hτ := by
      ext x y; rw [ofStrictGenerator_apply, strictGenInv_eq_unitPseudoInverse, hg.2.2.2.2]
    rw [hEq]; exact isStrict_ofStrictGenerator τ hτ

/-- Characterization of strict triangular norms by strict generators. -/
theorem isStrict_iff_exists_isStrictGenerator (T : TNorm) :
    T.IsStrict ↔ ∃ τ : unitInterval → ℝ≥0∞, IsStrictGenerator τ ∧ T.IsAdditiveGenerator τ :=
  ⟨IsStrict.exists_isStrictGenerator, fun ⟨τ, hτ, hg⟩ ↦
    (isStrict_iff_exists_continuous_additiveGenerator T).mpr
      ⟨τ, hτ.continuous, hτ.map_zero, hg⟩⟩

/-- Function-level characterization of strict triangular norms on $[0, 1]^2$: a binary operation
$f : [0, 1]^2 \to [0, 1]$ is a strict triangular norm if and only if
$f(x, y) = \tau^{(-1)}(\tau(x) + \tau(y))$ for some strict generator $\tau$. -/
theorem exists_strict_tNorm_iff (f : unitInterval → unitInterval → unitInterval) :
    (∃ hT : IsTNorm f, (TNorm.ofIsTNorm f hT).IsStrict) ↔
      ∃ τ : unitInterval → ℝ≥0∞, IsStrictGenerator τ ∧
        ∀ x y : unitInterval, f x y = Order.unitPseudoInverse τ (τ x + τ y) := by
  constructor
  · rintro ⟨hT, hstrict⟩
    obtain ⟨τ, hτ, hg⟩ := hstrict.exists_isStrictGenerator
    exact ⟨τ, hτ, fun x y ↦ by simpa [TNorm.ofIsTNorm_apply] using hg.2.2.2.2 x y⟩
  · rintro ⟨τ, hτ, hf⟩
    have hfeq : f = ⇑(ofStrictGenerator τ hτ) := by
      funext x y; rw [ofStrictGenerator_apply, strictGenInv_eq_unitPseudoInverse, hf]
    have hT : IsTNorm f := hfeq ▸ (ofStrictGenerator τ hτ).isTNorm
    refine ⟨hT, ?_⟩
    have hEq : TNorm.ofIsTNorm f hT = ofStrictGenerator τ hτ := by
      ext x y; rw [TNorm.ofIsTNorm_apply, hfeq]
    rw [hEq]; exact isStrict_ofStrictGenerator τ hτ

/-! ### Uniqueness up to positive real scaling and canonical examples -/

/-- Uniqueness of strict additive generators up to a positive real multiplicative constant
(Klement--Mesiar--Pap, Theorem 3.27 / Theorem 5.1): if $\tau_1$ and $\tau_2$ are strict additive
generators of the same t-norm $T$, then there exists $c > 0$ such that
$\tau_2(x) = c \, \tau_1(x)$ for all $x \in [0, 1]$. -/
theorem IsStrictGenerator.unique_scaling {T : TNorm} {τ₁ τ₂ : unitInterval → ℝ≥0∞}
    (h₁ : IsStrictGenerator τ₁) (h₂ : IsStrictGenerator τ₂)
    (hg₁ : T.IsAdditiveGenerator τ₁) (hg₂ : T.IsAdditiveGenerator τ₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : unitInterval, τ₂ x = ENNReal.ofReal c * τ₁ x := by
  set φ : ℝ≥0∞ → ℝ≥0∞ := fun y ↦ τ₂ (strictGenInv h₁ y)
  have hφ_zero : φ 0 = 0 := by simp only [φ, strictGenInv_zero, h₂.map_one]
  have hφ_top : φ ⊤ = ⊤ := by simp only [φ, strictGenInv_top, h₂.map_zero]
  have hφ_mono : StrictMono φ := fun _ _ hab ↦ h₂.strictAnti (strictGenInv_strictAnti h₁ hab)
  have hφ_add : ∀ u v : ℝ≥0∞, φ (u + v) = φ u + φ v := by
    intro u v
    set x := strictGenInv h₁ u
    set y := strictGenInv h₁ v
    have hT1 : T x y = strictGenInv h₁ (u + v) := by
      rw [hg₁.2.2.2.2, ← strictGenInv_eq_unitPseudoInverse h₁, apply_strictGenInv h₁,
        apply_strictGenInv h₁]
    have hT2 : T x y = strictGenInv h₂ (τ₂ x + τ₂ y) := by
      rw [hg₂.2.2.2.2, ← strictGenInv_eq_unitPseudoInverse h₂]
    dsimp only [φ]
    rw [← hT1, hT2, apply_strictGenInv h₂]
  have hφ1_pos : 0 < φ 1 := hφ_zero ▸ hφ_mono zero_lt_one
  have hφ1_lt_top : φ 1 < ⊤ := hφ_top ▸ hφ_mono ENNReal.one_lt_top
  set c : ℝ := (φ 1).toReal
  have hc : 0 < c := ENNReal.toReal_pos hφ1_pos.ne' hφ1_lt_top.ne
  have hφ1_eq : φ 1 = ENNReal.ofReal c := (ENNReal.ofReal_toReal hφ1_lt_top.ne).symm
  have hφ_nat : ∀ n : ℕ, φ (n : ℝ≥0∞) = (n : ℝ≥0∞) * φ 1 := fun n ↦ by
    induction n with
    | zero => simp [hφ_zero]
    | succ n ih => rw [Nat.cast_succ, hφ_add, ih, add_mul, one_mul]
  have hφ_nsmul : ∀ (n : ℕ) (u : ℝ≥0∞), φ ((n : ℝ≥0∞) * u) = (n : ℝ≥0∞) * φ u := fun n u ↦ by
    induction n with
    | zero => simp [hφ_zero]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hφ_add, ih, add_mul, one_mul]
  have hφ_rat : ∀ q : ℚ≥0, φ ((q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c * ((q : ℝ≥0) : ℝ≥0∞) := by
    intro q
    have hmul_eq : (q.den : ℝ≥0∞) * ((q : ℝ≥0) : ℝ≥0∞) = (q.num : ℝ≥0∞) := by
      have hreal : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [NNRat.cast_def]
        have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        field_simp
      have hnn : (q.den : ℝ≥0) * (q : ℝ≥0) = (q.num : ℝ≥0) := by exact_mod_cast hreal
      exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
    have hstep : (q.den : ℝ≥0∞) * φ ((q : ℝ≥0) : ℝ≥0∞) =
        (q.den : ℝ≥0∞) * (ENNReal.ofReal c * ((q : ℝ≥0) : ℝ≥0∞)) := by
      rw [← hφ_nsmul, hmul_eq, hφ_nat, hφ1_eq, mul_comm (ENNReal.ofReal c), ← mul_assoc,
        hmul_eq, mul_comm]
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr q.den_pos.ne')
      (ENNReal.natCast_ne_top q.den)).mp hstep
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hφ_all : ∀ y : ℝ≥0∞, φ y = ENNReal.ofReal c * y := by
    intro y
    rcases eq_or_ne y ⊤ with rfl | _
    · rw [hφ_top, ENNReal.mul_top hc0]
    · refine le_antisymm ?_ ?_
      · by_contra hnot
        have hlt : y < φ y / ENNReal.ofReal c :=
          (ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)).mpr
            (by rw [mul_comm]; exact lt_of_not_ge hnot)
        obtain ⟨q, hyq, hqlt⟩ := exists_nnrat_btwn hlt
        have h1 : ENNReal.ofReal c * ((q : ℝ≥0) : ℝ≥0∞) < φ y := by
          rw [mul_comm]
          exact (ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)).mp hqlt
        rw [← hφ_rat q] at h1
        exact not_lt_of_gt (hφ_mono hyq) h1
      · by_contra hnot
        have hlt : φ y / ENNReal.ofReal c < y :=
          (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct)).mpr
            (by rw [mul_comm]; exact lt_of_not_ge hnot)
        obtain ⟨q, hqgt, hqy⟩ := exists_nnrat_btwn hlt
        have h1 : φ y < ENNReal.ofReal c * ((q : ℝ≥0) : ℝ≥0∞) := by
          rw [mul_comm]
          exact (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct)).mp hqgt
        rw [← hφ_rat q] at h1
        exact not_lt_of_gt (hφ_mono hqy) h1
  exact ⟨c, hc, fun x ↦ by simpa [φ] using hφ_all (τ₁ x)⟩

/-- Generator-invariance of positive real scaling $\tau^{-1}(\lambda \tau(x))$ for any two strict
additive generators of the same strict triangular norm. -/
theorem strictGenInv_mul_eq_of_isAdditiveGenerator {T : TNorm} {τ₁ τ₂ : unitInterval → ℝ≥0∞}
    (h₁ : IsStrictGenerator τ₁) (h₂ : IsStrictGenerator τ₂)
    (hg₁ : T.IsAdditiveGenerator τ₁) (hg₂ : T.IsAdditiveGenerator τ₂)
    {lam : ℝ} (hlam : 0 < lam) (x : unitInterval) :
    strictGenInv h₁ (ENNReal.ofReal lam * τ₁ x) =
      strictGenInv h₂ (ENNReal.ofReal lam * τ₂ x) := by
  obtain ⟨c, hc, hscale⟩ := h₁.unique_scaling h₂ hg₁ hg₂
  apply h₂.strictAnti.injective
  rw [apply_strictGenInv h₂, hscale, apply_strictGenInv h₁, hscale, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hlam.le, mul_comm c lam]

/-- Dual generator-invariance of positive real scaling $\zeta^{-1}(\lambda \zeta(x))$ for the dual
t-conorm of any strict triangular norm. -/
theorem dualStrictGenInv_mul_eq_of_isAdditiveGenerator {T : TNorm} {τ₁ τ₂ : unitInterval → ℝ≥0∞}
    (h₁ : IsStrictGenerator τ₁) (h₂ : IsStrictGenerator τ₂)
    (hg₁ : T.IsAdditiveGenerator τ₁) (hg₂ : T.IsAdditiveGenerator τ₂)
    {lam : ℝ} (hlam : 0 < lam) (x : unitInterval) :
    dualStrictGenInv h₁ (ENNReal.ofReal lam * dualStrictGen τ₁ x) =
      dualStrictGenInv h₂ (ENNReal.ofReal lam * dualStrictGen τ₂ x) := by
  rw [dualStrictGenInv_def, dualStrictGenInv_def, dualStrictGen_def, dualStrictGen_def,
    strictGenInv_mul_eq_of_isAdditiveGenerator h₁ h₂ hg₁ hg₂ hlam (σ x)]

/-- The standard additive generator $\tau_{\mathrm{P}}(x) = -\ln x$ (with
$\tau_{\mathrm{P}}(0) = \infty$) of the product triangular norm. -/
noncomputable def productGenerator (x : unitInterval) : ℝ≥0∞ := by
  classical
  exact if x = 0 then ⊤ else ENNReal.ofReal (-Real.log (x : ℝ))

/-- Boundary value of the product generator at $0$: $\tau_{\mathrm{P}}(0) = \infty$. -/
@[simp]
lemma productGenerator_zero : productGenerator 0 = ⊤ := by
  classical simp [productGenerator]

/-- Formula for the product generator on $(0, 1]$: $\tau_{\mathrm{P}}(x) = -\ln x$. -/
lemma productGenerator_of_pos {x : unitInterval} (hx : 0 < x) :
    productGenerator x = ENNReal.ofReal (-Real.log (x : ℝ)) := by
  classical simp [productGenerator, hx.ne']

/-- Boundary value of the product generator at $1$: $\tau_{\mathrm{P}}(1) = 0$. -/
@[simp]
lemma productGenerator_one : productGenerator 1 = 0 := by
  rw [productGenerator_of_pos zero_lt_one]
  simp

/-- The logarithmic map $\tau_{\mathrm{P}}(x) = -\ln x$ is a strict generator. -/
theorem isStrictGenerator_productGenerator : IsStrictGenerator productGenerator := by
  have hanti : StrictAnti productGenerator := by
    intro x y hxy
    have hy : 0 < y := lt_of_le_of_lt zero_le hxy
    rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
    · rw [show x = 0 from Subtype.ext hx0.symm, productGenerator_zero, productGenerator_of_pos hy]
      exact ENNReal.ofReal_lt_top
    · rw [productGenerator_of_pos hx, productGenerator_of_pos hy]
      have hx_pos : (0 : ℝ) < (x : ℝ) := hx
      have hlog : Real.log (x : ℝ) < Real.log (y : ℝ) := Real.log_lt_log hx_pos hxy
      have hneg_pos : 0 < -Real.log (x : ℝ) := by
        linarith [Real.log_neg hx_pos (lt_of_lt_of_le hxy y.property.2)]
      exact (ENNReal.ofReal_lt_ofReal_iff hneg_pos).mpr (by linarith)
  have hcont : Continuous productGenerator := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
    · have hx' : x = 0 := Subtype.ext hx0.symm
      rw [hx', ContinuousAt, productGenerator_zero, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      have hev : ∀ᶠ y : unitInterval in 𝓝 (0 : unitInterval), (y : ℝ) < Real.exp (-(M : ℝ)) :=
        continuous_subtypeVal.continuousAt.eventually (gt_mem_nhds (Real.exp_pos _))
      filter_upwards [hev] with y hy
      rcases eq_or_lt_of_le (unitInterval.nonneg y) with hy0 | hy0
      · rw [show y = 0 from Subtype.ext hy0.symm, productGenerator_zero]; exact ENNReal.coe_lt_top
      · rw [productGenerator_of_pos hy0]
        have hlog : Real.log (y : ℝ) < -(M : ℝ) := by
          have := Real.log_lt_log (show (0 : ℝ) < (y : ℝ) from hy0) hy
          rwa [Real.log_exp] at this
        have hMlt : (M : ℝ) < -Real.log (y : ℝ) := by linarith
        simpa using (ENNReal.ofReal_lt_ofReal_iff
          (lt_of_le_of_lt (NNReal.coe_nonneg M) hMlt)).mpr hMlt
    · have hcont_aux : ContinuousAt (fun y : unitInterval ↦ ENNReal.ofReal (-Real.log (y : ℝ))) x :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (continuous_neg.continuousAt.comp
            ((Real.continuousAt_log (ne_of_gt (show (0 : ℝ) < (x : ℝ) from hx))).comp
              continuous_subtypeVal.continuousAt))
      refine hcont_aux.congr ?_
      filter_upwards [Ioi_mem_nhds (show (0 : unitInterval) < x from hx)] with y hy
      exact (productGenerator_of_pos hy).symm
  have hone : productGenerator 1 = 0 := by rw [productGenerator_of_pos zero_lt_one]; simp
  exact ⟨hanti, hcont, hone, productGenerator_zero⟩

/-- The logarithmic map $\tau_{\mathrm{P}}(x) = -\ln x$ is an additive generator of the product
triangular norm `TNorm.product`. -/
theorem isAdditiveGenerator_product : product.IsAdditiveGenerator productGenerator := by
  have hτ := isStrictGenerator_productGenerator
  refine ⟨hτ.strictAnti, hτ.continuous.continuousAt, hτ.map_one,
    fun _ _ ↦ Set.mem_union_left _ (hτ.surjective _), fun x y ↦ ?_⟩
  rw [← strictGenInv_eq_unitPseudoInverse hτ]
  apply hτ.strictAnti.injective
  rw [apply_strictGenInv hτ]
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
  · rw [show x = 0 from Subtype.ext hx0.symm, product.zero_left, productGenerator_zero, top_add]
  rcases eq_or_lt_of_le (unitInterval.nonneg y) with hy0 | hy
  · rw [show y = 0 from Subtype.ext hy0.symm, product.zero_right, productGenerator_zero, add_top]
  have hxy : 0 < product x y := by rw [product_apply]; exact mul_pos hx hy
  rw [productGenerator_of_pos hxy, productGenerator_of_pos hx, productGenerator_of_pos hy,
    coe_product]
  have hx_pos : (0 : ℝ) < (x : ℝ) := hx
  have hy_pos : (0 : ℝ) < (y : ℝ) := hy
  have hnx : 0 ≤ -Real.log (x : ℝ) := neg_nonneg.mpr (Real.log_nonpos hx_pos.le x.property.2)
  have hny : 0 ≤ -Real.log (y : ℝ) := neg_nonneg.mpr (Real.log_nonpos hy_pos.le y.property.2)
  rw [← ENNReal.ofReal_add hnx hny, Real.log_mul hx_pos.ne' hy_pos.ne']
  ring_nf

/-- The product triangular norm $T_{\mathrm{P}}(x, y) = xy$ is strict. -/
theorem isStrict_product : product.IsStrict :=
  (isStrict_iff_exists_isStrictGenerator product).mpr
    ⟨productGenerator, isStrictGenerator_productGenerator, isAdditiveGenerator_product⟩

/-- The Gödel triangular norm $T_{\mathrm{G}}(x, y) = \min(x, y)$ is not strict. -/
theorem not_isStrict_godel : ¬ godel.IsStrict := by
  intro h
  have hhalf0 : 0 < halfUnitInterval := lt_of_le_of_ne zero_le halfUnitInterval_ne_zero.symm
  have hhalf1 : halfUnitInterval < 1 :=
    lt_of_le_of_ne (unitInterval.le_one _) halfUnitInterval_ne_one
  have hlt : godel halfUnitInterval halfUnitInterval < godel halfUnitInterval 1 :=
    h.isStrictlyMonotone hhalf0 hhalf1
  rw [godel_apply, godel_apply, min_self, min_eq_left hhalf1.le] at hlt
  exact lt_irrefl _ hlt

/-- The Łukasiewicz triangular norm $T_{\mathrm{L}}(x, y) = \max(0, x + y - 1)$ is not strict. -/
theorem not_isStrict_lukasiewicz : ¬ lukasiewicz.IsStrict := fun h ↦
  (lukasiewicz.hasNoZeroDivisors_iff.mp h.hasNoZeroDivisors) hasZeroDivisors_lukasiewicz

end TNorm

end
