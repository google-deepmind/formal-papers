module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Discrete $\varphi$-Divergence Ambiguity Balls and Conjugate Strong Duality

Reusable foundations for discrete $\varphi$-divergence distributionally robust optimization over
finite probability distributions:

1. **Nonnegative-domain extension and Fenchel conjugate**: `Optimization.posExtend` extends
   $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ by $+\infty$ on $(-\infty, 0)$, preserving
   epigraph convexity (`Optimization.convex_epigraph_posExtend`), and
   `Optimization.posFenchelConjugate` specializes `TauCeti.fenchelConjugate` to the standard
   multiplication pairing on $\mathbb{R}$, yielding monotonicity, Fenchel–Young bounds, and
   normalization at $0$ and $1$.
2. **Extended-real perspective conjugate**: `Optimization.posPerspConjugate` defines
   $(\lambda, w) \mapsto \sup_{s \ge 0,\, \varphi(s) < \infty} (s w - \lambda \varphi(s))$,
   matching $\lambda \varphi^*(w / \lambda)$ for $\lambda > 0$, capturing the indicator recession
   behavior at $\lambda = 0$ (`Optimization.posPerspConjugate_zero_of_nonpos`,
   `Optimization.posPerspConjugate_zero_of_pos`), and preserving joint epigraph convexity under
   affine $\lambda$ and convex $g$ (`Optimization.convex_epigraph_posPerspConjugate_comp`).
3. **Discrete $\varphi$-divergence and ambiguity balls**: `Optimization.discretePhiDiv` and
   `Optimization.phiDivAmbiguityBall` over finite probability distributions
   `ProbabilityTheory.IsProbDist`, establishing nonnegativity, self-vanishing, convexity,
   closedness, and compactness via `PaperLib.Optimization.SimplexMixture.isCompact_isProbDist`.
4. **Lagrangian weak duality, Slater strong duality, and zero-radius duality**:
   `Optimization.phiDivDualObj`, unconditional weak duality
   `Optimization.sum_mul_le_phiDivDualObj`, primal and dual attainment
   `Optimization.exists_isMinOn_phiDivDualObj_of_pos` for $\delta > 0$ via convex separation on
   `EuclideanSpace ℝ (Fin 3)`, strong duality
   `Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj`, and zero-radius duality
   `Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero`, complemented by a
   concrete Pearson $\chi^2$ witness on $\mathrm{Fin}\,2$.

## Main declarations

- `Optimization.posExtend`, `Optimization.posExtend_def`, `Optimization.posExtend_of_nonneg`,
  `Optimization.posExtend_of_neg`, `Optimization.convex_epigraph_posExtend`.
- `Optimization.posFenchelConjugate`, `Optimization.posFenchelConjugate_def`,
  `Optimization.posFenchelConjugate_eq_iSup`, `Optimization.mul_sub_le_posFenchelConjugate`,
  `Optimization.posFenchelConjugate_le_iff`, `Optimization.monotone_posFenchelConjugate`,
  `Optimization.coe_le_posFenchelConjugate_of_one`,
  `Optimization.posFenchelConjugate_zero_of_nonneg`.
- `Optimization.posPerspConjugate`, `Optimization.posPerspConjugate_def`,
  `Optimization.le_posPerspConjugate`, `Optimization.posPerspConjugate_le_iff`,
  `Optimization.monotone_posPerspConjugate_right`, `Optimization.posPerspConjugate_ne_bot`,
  `Optimization.posPerspConjugate_eq_mul_of_pos`,
  `Optimization.posPerspConjugate_zero_of_nonpos`,
  `Optimization.posPerspConjugate_zero_of_nonpos_of_ne_top`,
  `Optimization.posPerspConjugate_zero_of_pos`,
  `Optimization.convex_epigraph_posPerspConjugate_comp`.
- `Optimization.discretePhiDiv`, `Optimization.discretePhiDiv_def`,
  `Optimization.discretePhiDiv_apply`, `Optimization.discretePhiDiv_self`,
  `Optimization.discretePhiDiv_nonneg`, `Optimization.convex_discretePhiDiv_le`,
  `Optimization.isClosed_discretePhiDiv_le`.
- `Optimization.phiDivAmbiguityBall`, `Optimization.phiDivAmbiguityBall_def`,
  `Optimization.mem_phiDivAmbiguityBall_iff`, `Optimization.mem_phiDivAmbiguityBall_self`,
  `Optimization.convex_phiDivAmbiguityBall`, `Optimization.isClosed_phiDivAmbiguityBall`,
  `Optimization.isCompact_phiDivAmbiguityBall`.
- `Optimization.phiDivDualObj`, `Optimization.phiDivDualObj_def`,
  `Optimization.phiDivDualObj_apply`, `Optimization.sum_mul_le_phiDivDualObj`,
  `Optimization.exists_isMinOn_phiDivDualObj_of_pos`,
  `Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj`,
  `Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero`,
  `Optimization.pearsonChiSq_strong_duality_witness`.

## References

* Giorgio Costa, Garud N. Iyengar, *Distributionally Robust End-to-End Portfolio Construction*,
  arXiv:2206.05134 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset ProbabilityTheory Set
open scoped Topology

namespace Optimization

/-! ### Private `EReal` arithmetic helpers -/

private lemma coe_mul_le_iff_le_coe_inv_mul {c : ℝ} (hc : 0 < c) (a b : EReal) :
    (c : EReal) * a ≤ b ↔ a ≤ ((c⁻¹ : ℝ) : EReal) * b := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  induction a with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | coe x =>
    induction b with
    | bot => simp [EReal.coe_mul_bot_of_pos hci, ← EReal.coe_mul]
    | coe y =>
      simp only [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm c x, ← div_eq_inv_mul,
        le_div_iff₀ hc]
    | top => simp [EReal.coe_mul_top_of_pos hci]
  | top =>
    induction b with
    | bot => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hci]
    | coe y => simp [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hci]

private lemma coe_mul_add_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : EReal) :
    (c : EReal) * (a + b) = (c : EReal) * a + (c : EReal) * b := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · induction a <;> induction b <;>
      simp [EReal.coe_mul_bot_of_pos hc', EReal.coe_mul_top_of_pos hc',
        ← EReal.coe_mul, ← EReal.coe_add, mul_add]

private lemma coe_mul_finset_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → EReal) :
    (c : EReal) * (∑ j ∈ s, f j) = ∑ j ∈ s, (c : EReal) * f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, coe_mul_add_of_nonneg hc, ih]

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) :
    (∑ j ∈ s, f j) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ereal_add_ne_bot (hf j (Finset.mem_insert_self j s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) {j₀ : ι} (hj₀ : j₀ ∈ s) (htop : f j₀ = ⊤) :
    (∑ j ∈ s, f j) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj₀, htop]
  exact EReal.top_add_of_ne_bot (finset_sum_ne_bot (s.erase j₀) fun k hk ↦
    hf k (Finset.mem_of_mem_erase hk))

private lemma finset_sum_eq_zero_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hnn : ∀ j ∈ s, 0 ≤ f j) (hsum : ∑ j ∈ s, f j = 0) {j₀ : ι} (hj₀ : j₀ ∈ s) :
    f j₀ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty j₀ hj₀)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hsum
    have hfj : 0 ≤ f j := hnn j (Finset.mem_insert_self j s)
    have hfs : 0 ≤ ∑ k ∈ s, f k :=
      Finset.sum_nonneg fun k hk ↦ hnn k (Finset.mem_insert_of_mem hk)
    have hboth : f j = 0 ∧ ∑ k ∈ s, f k = 0 := by
      generalize f j = a at hfj hsum
      generalize ∑ k ∈ s, f k = b at hfs hsum
      induction a <;> induction b <;> simp_all [← EReal.coe_add]
      constructor <;> linarith
    rcases Finset.mem_insert.mp hj₀ with rfl | hj₀s
    · exact hboth.1
    · exact ih (fun k hk ↦ hnn k (Finset.mem_insert_of_mem hk)) hboth.2 hj₀s

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) :
    a ≤ (b : EReal) := by
  induction a with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp (h 1 zero_lt_one)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hε := EReal.coe_le_coe_iff.mp (h ((r - b) / 2) (by linarith))
    linarith

private lemma coe_le_ereal_of_forall_pos_sub_le {a : ℝ} {b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ b) :
    (a : EReal) ≤ b := by
  induction b with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp (h 1 zero_lt_one)))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hε := EReal.coe_le_coe_iff.mp (h ((a - r) / 2) (by linarith))
    linarith

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ N : ℝ, (N : EReal) ≤ x) :
    x = ⊤ := by
  induction x with
  | bot =>
    have h0 := h 0
    simp at h0
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith
  | top => rfl

/-! ### 1. Nonnegative-domain extension and Fenchel conjugate -/

section PosConjugate

/-- Nonnegative-domain extension of `φ : ℝ → EReal`, taking value `φ w` for `0 ≤ w` and `⊤`
for `w < 0`. -/
noncomputable def posExtend (φ : ℝ → EReal) (w : ℝ) : EReal :=
  if 0 ≤ w then φ w else ⊤

/-- Definitional unfolding of `Optimization.posExtend`. -/
theorem posExtend_def (φ : ℝ → EReal) (w : ℝ) :
    posExtend φ w = if 0 ≤ w then φ w else ⊤ :=
  rfl

/-- Evaluation of `Optimization.posExtend` at nonnegative points `0 ≤ w`. -/
@[simp, grind =]
theorem posExtend_of_nonneg (φ : ℝ → EReal) {w : ℝ} (hw : 0 ≤ w) :
    posExtend φ w = φ w := by
  simp [posExtend_def, hw]

/-- Evaluation of `Optimization.posExtend` at negative points `w < 0`. -/
@[simp, grind =]
theorem posExtend_of_neg (φ : ℝ → EReal) {w : ℝ} (hw : w < 0) :
    posExtend φ w = ⊤ := by
  simp [posExtend_def, not_le.mpr hw]

/-- Epigraph convexity of `Optimization.posExtend` from epigraph convexity of `φ` on `[0, ∞)`. -/
theorem convex_epigraph_posExtend {φ : ℝ → EReal}
    (hφ : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : ℝ × ℝ | posExtend φ p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | posExtend φ p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    by_cases hp : 0 ≤ p.1
    · simp [hp]
    · have hlt : p.1 < 0 := not_le.mp hp
      simp [hlt, hp, EReal.coe_ne_top]
  rwa [heq]

/-- Fenchel conjugate of `Optimization.posExtend φ` under the standard multiplication pairing on
`ℝ`. -/
noncomputable def posFenchelConjugate (φ : ℝ → EReal) (s : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (posExtend φ) s

/-- Definitional unfolding of `Optimization.posFenchelConjugate`. -/
theorem posFenchelConjugate_def (φ : ℝ → EReal) (s : ℝ) :
    posFenchelConjugate φ s = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (posExtend φ) s :=
  rfl

/-- Supremum representation of `Optimization.posFenchelConjugate` over `{w : ℝ // 0 ≤ w}`. -/
theorem posFenchelConjugate_eq_iSup (φ : ℝ → EReal) (s : ℝ) :
    posFenchelConjugate φ s =
      ⨆ w : {w : ℝ // 0 ≤ w}, ((w.val * s : ℝ) : EReal) - φ w.val := by
  refine le_antisymm ?_ ?_
  · rw [posFenchelConjugate_def]
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun w ↦ ?_
    by_cases hw : 0 ≤ w
    · rw [LinearMap.mul_apply', posExtend_of_nonneg φ hw]
      exact le_iSup (fun x : {w : ℝ // 0 ≤ w} ↦ ((x.val * s : ℝ) : EReal) - φ x.val) ⟨w, hw⟩
    · have hlt : w < 0 := not_le.mp hw
      rw [posExtend_of_neg φ hlt, EReal.sub_top]
      exact bot_le
  · refine iSup_le fun w ↦ ?_
    have h := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (posExtend φ) w.val s
    simpa [posFenchelConjugate_def, w.property] using h

/-- Fenchel–Young lower bound for `Optimization.posFenchelConjugate` at `0 ≤ w`. -/
theorem mul_sub_le_posFenchelConjugate (φ : ℝ → EReal) {w : ℝ} (hw : 0 ≤ w) (s : ℝ) :
    ((w * s : ℝ) : EReal) - φ w ≤ posFenchelConjugate φ s := by
  simpa [posFenchelConjugate_def, hw] using
    TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (posExtend φ) w s

/-- Universal upper-bound characterization of `Optimization.posFenchelConjugate`. -/
theorem posFenchelConjugate_le_iff {φ : ℝ → EReal} {s : ℝ} {a : EReal} :
    posFenchelConjugate φ s ≤ a ↔
      ∀ w : ℝ, 0 ≤ w → ((w * s : ℝ) : EReal) - φ w ≤ a := by
  rw [posFenchelConjugate_eq_iSup, iSup_le_iff]
  exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h w ↦ h w.val w.property⟩

/-- Monotonicity of `Optimization.posFenchelConjugate φ` on `ℝ`. -/
theorem monotone_posFenchelConjugate (φ : ℝ → EReal) : Monotone (posFenchelConjugate φ) := by
  intro s₁ s₂ hs
  rw [posFenchelConjugate_le_iff]
  intro w hw
  exact (EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hs hw)) le_rfl).trans
    (mul_sub_le_posFenchelConjugate φ hw s₂)

/-- Linear lower bound `(s : EReal) ≤ posFenchelConjugate φ s` whenever `φ 1 = 0`. -/
theorem coe_le_posFenchelConjugate_of_one {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (s : ℝ) :
    (s : EReal) ≤ posFenchelConjugate φ s := by
  simpa [hφ1] using mul_sub_le_posFenchelConjugate φ zero_le_one s

/-- Vanishing of `Optimization.posFenchelConjugate φ 0` when `φ 1 = 0` and `φ ≥ 0` on `[0, ∞)`. -/
theorem posFenchelConjugate_zero_of_nonneg {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w) :
    posFenchelConjugate φ 0 = 0 := by
  refine le_antisymm ?_ (by simpa using coe_le_posFenchelConjugate_of_one hφ1 0)
  rw [posFenchelConjugate_le_iff]
  intro w hw
  simpa using EReal.sub_le_sub (le_refl (0 : EReal)) (hφ_nn w hw)

end PosConjugate

/-! ### 2. Extended-real perspective conjugate -/

section PosPerspConjugate

/-- Extended-real perspective conjugate of `φ` restricted to `[0, ∞)`:
`⨆ s : {s : ℝ // 0 ≤ s ∧ φ s ≠ ⊤}, ((s.1 * w - lam * (φ s.1).toReal : ℝ) : EReal)`. -/
noncomputable def posPerspConjugate (φ : ℝ → EReal) (lam w : ℝ) : EReal :=
  ⨆ s : {s : ℝ // 0 ≤ s ∧ φ s ≠ ⊤}, ((s.val * w - lam * (φ s.val).toReal : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.posPerspConjugate`. -/
theorem posPerspConjugate_def (φ : ℝ → EReal) (lam w : ℝ) :
    posPerspConjugate φ lam w =
      ⨆ s : {s : ℝ // 0 ≤ s ∧ φ s ≠ ⊤}, ((s.val * w - lam * (φ s.val).toReal : ℝ) : EReal) :=
  rfl

/-- Pointwise lower bound on `Optimization.posPerspConjugate` from any `s ≥ 0` with `φ s ≠ ⊤`. -/
theorem le_posPerspConjugate (φ : ℝ → EReal) (lam w : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs_top : φ s ≠ ⊤) :
    ((s * w - lam * (φ s).toReal : ℝ) : EReal) ≤ posPerspConjugate φ lam w :=
  le_iSup (fun x : {s : ℝ // 0 ≤ s ∧ φ s ≠ ⊤} ↦
    ((x.val * w - lam * (φ x.val).toReal : ℝ) : EReal)) ⟨s, hs0, hs_top⟩

/-- Universal upper-bound characterization of `Optimization.posPerspConjugate`. -/
theorem posPerspConjugate_le_iff {φ : ℝ → EReal} {lam w : ℝ} {a : EReal} :
    posPerspConjugate φ lam w ≤ a ↔
      ∀ s : ℝ, 0 ≤ s → φ s ≠ ⊤ → ((s * w - lam * (φ s).toReal : ℝ) : EReal) ≤ a := by
  rw [posPerspConjugate_def, iSup_le_iff]
  exact ⟨fun h s hs0 hstop ↦ h ⟨s, hs0, hstop⟩, fun h s ↦ h s.val s.property.1 s.property.2⟩

/-- Monotonicity of `Optimization.posPerspConjugate φ lam` in its second argument `w`. -/
theorem monotone_posPerspConjugate_right (φ : ℝ → EReal) (lam : ℝ) :
    Monotone (posPerspConjugate φ lam) := by
  intro w₁ w₂ hw
  rw [posPerspConjugate_le_iff]
  intro s hs0 hstop
  exact (EReal.coe_le_coe_iff.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hw hs0) _)).trans (le_posPerspConjugate φ lam w₂ hs0 hstop)

/-- Non-bottom property of `Optimization.posPerspConjugate` when `φ` is not identically `⊤` on
`[0, ∞)`. -/
theorem posPerspConjugate_ne_bot {φ : ℝ → EReal} (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤) (lam w : ℝ) :
    posPerspConjugate φ lam w ≠ ⊥ := by
  obtain ⟨s, hs0, hstop⟩ := hdom
  exact ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le (le_posPerspConjugate φ lam w hs0 hstop))

/-- Perspective scaling identity `posPerspConjugate φ lam w = lam * posFenchelConjugate φ (w / lam)`
for `0 < lam` and `φ ≥ 0` on `[0, ∞)`. -/
theorem posPerspConjugate_eq_mul_of_pos {φ : ℝ → EReal} (hφ_nn : ∀ s, 0 ≤ s → 0 ≤ φ s)
    {lam : ℝ} (hlam : 0 < lam) (w : ℝ) :
    posPerspConjugate φ lam w = (lam : EReal) * posFenchelConjugate φ (w / lam) := by
  have hrew : ∀ {s : ℝ}, 0 ≤ s → φ s ≠ ⊤ →
      (lam : EReal) * (((s * (w / lam) : ℝ) : EReal) - φ s) =
        ((s * w - lam * (φ s).toReal : ℝ) : EReal) := fun {s} hs0 hstop ↦ by
    have hsbot : φ s ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn s hs0))
    rw [← EReal.coe_toReal hstop hsbot, ← EReal.coe_sub, ← EReal.coe_mul, EReal.toReal_coe]
    congr 1; field_simp [hlam.ne']
  refine le_antisymm ?_ ?_
  · rw [posPerspConjugate_le_iff]
    intro s hs0 hstop
    have hle := mul_le_mul_of_nonneg_left (mul_sub_le_posFenchelConjugate φ hs0 (w / lam))
      (EReal.coe_nonneg.mpr hlam.le)
    rwa [hrew hs0 hstop] at hle
  · rw [coe_mul_le_iff_le_coe_inv_mul hlam, posFenchelConjugate_le_iff]
    intro s hs0
    rw [← coe_mul_le_iff_le_coe_inv_mul hlam]
    by_cases hstop : φ s = ⊤
    · simp [hstop, EReal.coe_mul_bot_of_pos hlam]
    · rw [hrew hs0 hstop]
      exact le_posPerspConjugate φ lam w hs0 hstop

/-- Recession evaluation of `Optimization.posPerspConjugate` at `lam = 0` for `w ≤ 0` when `0`
lies in the closure of the effective domain of `posExtend φ`. -/
theorem posPerspConjugate_zero_of_nonpos {φ : ℝ → EReal}
    (h0 : ∀ ε > 0, ∃ s, 0 ≤ s ∧ s ≤ ε ∧ φ s ≠ ⊤) {w : ℝ} (hw : w ≤ 0) :
    posPerspConjugate φ 0 w = 0 := by
  refine le_antisymm ?_ (coe_le_ereal_of_forall_pos_sub_le fun δ hδ ↦ ?_)
  · rw [posPerspConjugate_le_iff]
    intro s hs0 _
    simp only [zero_mul, sub_zero, EReal.coe_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos hs0 hw
  · rcases eq_or_lt_of_le hw with rfl | hw_lt
    · obtain ⟨s, hs0, _, hstop⟩ := h0 1 zero_lt_one
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (le_posPerspConjugate φ 0 0 hs0 hstop)
    · have hnw : 0 < -w := neg_pos.mpr hw_lt
      obtain ⟨s, hs0, hsε, hstop⟩ := h0 (δ / (-w)) (div_pos hδ hnw)
      have hmul : s * (-w) ≤ δ := (le_div_iff₀ hnw).mp hsε
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (le_posPerspConjugate φ 0 w hs0 hstop)

/-- Recession evaluation of `Optimization.posPerspConjugate` at `lam = 0` for `w ≤ 0` when
`φ 0 ≠ ⊤`. -/
theorem posPerspConjugate_zero_of_nonpos_of_ne_top {φ : ℝ → EReal} (h0 : φ 0 ≠ ⊤)
    {w : ℝ} (hw : w ≤ 0) :
    posPerspConjugate φ 0 w = 0 :=
  posPerspConjugate_zero_of_nonpos (fun _ hε ↦ ⟨0, le_rfl, hε.le, h0⟩) hw

/-- Recession evaluation of `Optimization.posPerspConjugate` at `lam = 0` for `0 < w` when the
effective domain of `φ` is unbounded above. -/
theorem posPerspConjugate_zero_of_pos {φ : ℝ → EReal}
    (hinf : ∀ M : ℝ, ∃ s, M ≤ s ∧ φ s ≠ ⊤) {w : ℝ} (hw : 0 < w) :
    posPerspConjugate φ 0 w = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun N ↦ ?_
  obtain ⟨s, hsM, hstop⟩ := hinf (max 0 (N / w))
  have hmul := (div_le_iff₀ hw).mp ((le_max_right 0 (N / w)).trans hsM)
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
    (le_posPerspConjugate φ 0 w ((le_max_left 0 (N / w)).trans hsM) hstop)

/-- Joint epigraph convexity of `x ↦ posPerspConjugate φ (lam x) (g x)` under an affine map
`lam : E →ᵃ[ℝ] ℝ` and a globally convex function `g : E → ℝ`. -/
theorem convex_epigraph_posPerspConjugate_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ℝ → EReal) (lam : E →ᵃ[ℝ] ℝ) {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : E × ℝ | posPerspConjugate φ (lam p.1) (g p.1) ≤ (p.2 : EReal)} := by
  have hset : {p : E × ℝ | posPerspConjugate φ (lam p.1) (g p.1) ≤ (p.2 : EReal)} =
      ⋂ s : {s : ℝ // 0 ≤ s ∧ φ s ≠ ⊤},
        {p : E × ℝ | s.val * g p.1 - lam p.1 * (φ s.val).toReal ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, posPerspConjugate_le_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h s ↦ h s.val s.property.1 s.property.2, fun h s hs0 hstop ↦ h ⟨s, hs0, hstop⟩⟩
  rw [hset]
  refine convex_iInter fun s p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_
  change s.val * g p₁.1 - lam p₁.1 * (φ s.val).toReal ≤ p₁.2 at hp₁
  change s.val * g p₂.1 - lam p₂.1 * (φ s.val).toReal ≤ p₂.2 at hp₂
  change s.val * g (a • p₁.1 + b • p₂.1) - lam (a • p₁.1 + b • p₂.1) * (φ s.val).toReal ≤
    a * p₁.2 + b * p₂.2
  have hlam : lam (a • p₁.1 + b • p₂.1) = a * lam p₁.1 + b * lam p₂.1 := by
    have hline : a • p₁.1 + b • p₂.1 = AffineMap.lineMap p₁.1 p₂.1 b := by
      rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - b = a by linarith, add_comm]
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      show (1 : ℝ) - b = a by linarith, smul_eq_mul, smul_eq_mul, add_comm]
  have hg_le : g (a • p₁.1 + b • p₂.1) ≤ a * g p₁.1 + b * g p₂.1 := by
    simpa [smul_eq_mul] using hg.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  have hmul_le : s.val * g (a • p₁.1 + b • p₂.1) ≤ a * (s.val * g p₁.1) + b * (s.val * g p₂.1) := by
    nlinarith [s.property.1]
  have hpa := mul_le_mul_of_nonneg_left hp₁ ha
  have hpb := mul_le_mul_of_nonneg_left hp₂ hb
  rw [hlam]
  linarith

end PosPerspConjugate

/-! ### 3. Discrete $\varphi$-divergence and ambiguity balls -/

section DiscretePhiDivAndBall

variable {ι : Type*} [Fintype ι]

/-- Discrete $\varphi$-divergence `∑ j, (q j : EReal) * φ (p j / q j)` between finite vectors
`p, q : ι → ℝ`. -/
noncomputable def discretePhiDiv (φ : ℝ → EReal) (p q : ι → ℝ) : EReal :=
  ∑ j, (q j : EReal) * φ (p j / q j)

/-- Definitional unfolding of `Optimization.discretePhiDiv`. -/
theorem discretePhiDiv_def (φ : ℝ → EReal) (p q : ι → ℝ) :
    discretePhiDiv φ p q = ∑ j, (q j : EReal) * φ (p j / q j) :=
  rfl

/-- Evaluation formula for `Optimization.discretePhiDiv`. -/
@[simp, grind =]
theorem discretePhiDiv_apply (φ : ℝ → EReal) (p q : ι → ℝ) :
    discretePhiDiv φ p q = ∑ j, (q j : EReal) * φ (p j / q j) :=
  rfl

/-- Self-divergence `discretePhiDiv φ q q = 0` whenever `φ 1 = 0`. -/
theorem discretePhiDiv_self {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (q : ι → ℝ) :
    discretePhiDiv φ q q = 0 := by
  rw [discretePhiDiv_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hqj : q j = 0
  · simp [hqj]
  · rw [div_self hqj, hφ1, mul_zero]

/-- Nonnegativity of `Optimization.discretePhiDiv` for coordinatewise nonnegative vectors `p, q`
when `φ ≥ 0` on `[0, ∞)`. -/
theorem discretePhiDiv_nonneg {φ : ℝ → EReal} (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    {p q : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    0 ≤ discretePhiDiv φ p q := by
  rw [discretePhiDiv_apply]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (EReal.coe_nonneg.mpr (hq j)) (hφ_nn _ (div_nonneg (hp j) (hq j)))

private lemma ereal_convex_combo {φ : ℝ → EReal}
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ w, φ w ≠ ⊥) {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * x + b * y) ≤ (a : EReal) * φ x + (b : EReal) * φ y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have hx_bot := hφ_bot x
      have hy_bot := hφ_bot y
      rcases eq_or_ne (φ x) ⊤ with hx_top | hx_top
      · rw [EReal.coe_mul_add_coe_mul_eq_top ha_pos hb_pos hx_bot hy_bot (.inl hx_top)]
        exact le_top
      · rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
        · rw [EReal.coe_mul_add_coe_mul_eq_top ha_pos hb_pos hx_bot hy_bot (.inr hy_top)]
          exact le_top
        · have hx_mem : (x, (φ x).toReal) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
            simp [EReal.coe_toReal hx_top hx_bot]
          have hy_mem : (y, (φ y).toReal) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
            simp [EReal.coe_toReal hy_top hy_bot]
          have hmem := hφ_conv hx_mem hy_mem ha hb hab
          have hfst : ((a • (x, (φ x).toReal) + b • (y, (φ y).toReal)) : ℝ × ℝ).1 =
              a * x + b * y := by simp [smul_eq_mul]
          have hsnd : ((a • (x, (φ x).toReal) + b • (y, (φ y).toReal)) : ℝ × ℝ).2 =
              a * (φ x).toReal + b * (φ y).toReal := by simp [smul_eq_mul]
          rw [Set.mem_ofPred_eq, hfst, hsnd] at hmem
          refine hmem.trans_eq ?_
          rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hx_top hx_bot,
            EReal.coe_toReal hy_top hy_bot]

/-- Sublevel sets `{p | discretePhiDiv φ p q ≤ δ}` are convex when `φ` has convex epigraph,
never takes `⊥`, and `0 ≤ q j`. -/
theorem convex_discretePhiDiv_le {φ : ℝ → EReal}
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ w, φ w ≠ ⊥) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (δ : ℝ) :
    Convex ℝ {p : ι → ℝ | discretePhiDiv φ p q ≤ (δ : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, discretePhiDiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at hp₁ hp₂ ⊢
  have hterm : ∀ j : ι, (q j : EReal) * φ ((a * p₁ j + b * p₂ j) / q j) ≤
      (a : EReal) * ((q j : EReal) * φ (p₁ j / q j)) +
        (b : EReal) * ((q j : EReal) * φ (p₂ j / q j)) := fun j ↦ by
    rw [add_div, mul_div_assoc, mul_div_assoc]
    have hconv := ereal_convex_combo hφ_conv hφ_bot (x := p₁ j / q j) (y := p₂ j / q j) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hconv (EReal.coe_nonneg.mpr (hq j))
    rw [coe_mul_add_of_nonneg (hq j)] at hmul
    refine hmul.trans_eq ?_
    simp only [← mul_assoc, mul_comm (q j : EReal)]
  calc
    (∑ j, (q j : EReal) * φ ((a * p₁ j + b * p₂ j) / q j))
        ≤ ∑ j, ((a : EReal) * ((q j : EReal) * φ (p₁ j / q j)) +
            (b : EReal) * ((q j : EReal) * φ (p₂ j / q j))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (a : EReal) * (∑ j, (q j : EReal) * φ (p₁ j / q j)) +
          (b : EReal) * (∑ j, (q j : EReal) * φ (p₂ j / q j)) := by
          rw [Finset.sum_add_distrib, ← coe_mul_finset_sum Finset.univ ha,
            ← coe_mul_finset_sum Finset.univ hb]
    _ ≤ (a : EReal) * (δ : EReal) + (b : EReal) * (δ : EReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ (EReal.coe_nonneg.mpr ha))
            (mul_le_mul_of_nonneg_left hp₂ (EReal.coe_nonneg.mpr hb))
    _ = (δ : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← add_mul, hab, one_mul]

private lemma ereal_coe_add_lt_add {x₁ x₂ : ℝ} {b₁ b₂ : EReal}
    (h₁ : (x₁ : EReal) < b₁) (h₂ : (x₂ : EReal) < b₂) :
    ((x₁ + x₂ : ℝ) : EReal) < b₁ + b₂ := by
  induction b₁ <;> induction b₂ <;> simp_all [← EReal.coe_add]
  linarith

private lemma ereal_exists_coe_lt_of_ne_bot {x : EReal} (hx : x ≠ ⊥) :
    ∃ u : ℝ, (u : EReal) < x := by
  induction x with
  | bot => exact False.elim (hx rfl)
  | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨0, EReal.coe_lt_top 0⟩

private lemma ereal_lowerSemicontinuous_add {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy
  have hfx_bot : f x ≠ ⊥ := fun h ↦ by simp [h] at hy
  have hgx_bot : g x ≠ ⊥ := fun h ↦ by simp [h] at hy
  induction y with
  | top => exact False.elim (not_top_lt hy)
  | bot =>
    exact Filter.mem_of_superset
      (((hf.isOpen_preimage ⊥).inter (hg.isOpen_preimage ⊥)).mem_nhds
        ⟨bot_lt_iff_ne_bot.mpr hfx_bot, bot_lt_iff_ne_bot.mpr hgx_bot⟩)
      fun z ⟨hz₁, hz₂⟩ ↦ bot_lt_iff_ne_bot.mpr (ereal_add_ne_bot hz₁.ne' hz₂.ne')
  | coe r =>
    obtain ⟨v₀, hv₀⟩ := ereal_exists_coe_lt_of_ne_bot hgx_bot
    have hex : ∃ u v : ℝ, (u : EReal) < f x ∧ (v : EReal) < g x ∧ r < u + v := by
      cases hfx : f x with
      | bot => exact False.elim (hfx_bot hfx)
      | top => exact ⟨r - v₀ + 1, v₀, EReal.coe_lt_top _, hv₀, by linarith⟩
      | coe u =>
        cases hgx : g x with
        | bot => exact False.elim (hgx_bot hgx)
        | top => exact ⟨u - 1, r - u + 2, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_top _, by linarith⟩
        | coe v =>
          change (r : EReal) < f x + g x at hy
          rw [hfx, hgx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
          exact ⟨u - (u + v - r) / 3, v - (u + v - r) / 3,
            EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    obtain ⟨u, v, hu, hv, huv⟩ := hex
    exact Filter.mem_of_superset
      (((hf.isOpen_preimage (u : EReal)).inter (hg.isOpen_preimage (v : EReal))).mem_nhds ⟨hu, hv⟩)
      fun z ⟨hz₁, hz₂⟩ ↦ (EReal.coe_lt_coe_iff.mpr huv).trans (ereal_coe_add_lt_add hz₁ hz₂)

private lemma lowerSemicontinuous_discretePhiDiv {φ : ℝ → EReal}
    (hφ_lsc : LowerSemicontinuous φ) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) :
    LowerSemicontinuous (fun p : ι → ℝ ↦ discretePhiDiv φ p q) := by
  have hterm : ∀ j : ι, LowerSemicontinuous (fun p : ι → ℝ ↦ (q j : EReal) * φ (p j / q j)) :=
    fun j ↦ by
      rcases eq_or_lt_of_le (hq j) with hqj0 | hqj_pos
      · simpa [← hqj0] using lowerSemicontinuous_const
      · rw [lowerSemicontinuous_iff_isClosed_preimage]
        intro a
        have hcont : Continuous (fun p : ι → ℝ ↦ p j / q j) :=
          (continuous_apply (A := fun _ : ι ↦ ℝ) j).div_const (q j)
        have heq : (fun p : ι → ℝ ↦ (q j : EReal) * φ (p j / q j)) ⁻¹' Set.Iic a =
            (fun p : ι → ℝ ↦ φ (p j / q j)) ⁻¹' Set.Iic ((((q j)⁻¹ : ℝ) : EReal) * a) := by
          ext p; simp [coe_mul_le_iff_le_coe_inv_mul hqj_pos]
        rw [heq]
        exact (hφ_lsc.comp hcont).isClosed_preimage _
  have hsum : ∀ s : Finset ι,
      LowerSemicontinuous (fun p : ι → ℝ ↦ ∑ j ∈ s, (q j : EReal) * φ (p j / q j)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ereal_lowerSemicontinuous_add (hterm j) ih
  simpa [discretePhiDiv_def] using hsum Finset.univ

/-- Sublevel sets `{p | discretePhiDiv φ p q ≤ δ}` are closed when `φ` is lower
semicontinuous and `0 ≤ q j`. -/
theorem isClosed_discretePhiDiv_le {φ : ℝ → EReal} (hφ_lsc : LowerSemicontinuous φ)
    {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (δ : ℝ) :
    IsClosed {p : ι → ℝ | discretePhiDiv φ p q ≤ (δ : EReal)} :=
  (lowerSemicontinuous_discretePhiDiv hφ_lsc hq).isClosed_preimage (δ : EReal)

/-- Discrete $\varphi$-divergence ambiguity ball of radius `δ` centered at `q`:
`{p : ι → ℝ | IsProbDist p ∧ discretePhiDiv φ p q ≤ (δ : EReal)}`. -/
def phiDivAmbiguityBall (φ : ℝ → EReal) (q : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {p | ProbabilityTheory.IsProbDist p ∧ discretePhiDiv φ p q ≤ (δ : EReal)}

/-- Definitional unfolding of `Optimization.phiDivAmbiguityBall`. -/
theorem phiDivAmbiguityBall_def (φ : ℝ → EReal) (q : ι → ℝ) (δ : ℝ) :
    phiDivAmbiguityBall φ q δ =
      {p | ProbabilityTheory.IsProbDist p ∧ discretePhiDiv φ p q ≤ (δ : EReal)} :=
  rfl

/-- Membership characterization for `Optimization.phiDivAmbiguityBall`. -/
@[simp, grind =]
theorem mem_phiDivAmbiguityBall_iff {φ : ℝ → EReal} {q : ι → ℝ} {δ : ℝ} {p : ι → ℝ} :
    p ∈ phiDivAmbiguityBall φ q δ ↔
      ProbabilityTheory.IsProbDist p ∧ discretePhiDiv φ p q ≤ (δ : EReal) :=
  Iff.rfl

/-- Center membership `q ∈ phiDivAmbiguityBall φ q δ` whenever `φ 1 = 0`, `IsProbDist q`, and
`0 ≤ δ`. -/
theorem mem_phiDivAmbiguityBall_self {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    {q : ι → ℝ} (hq : ProbabilityTheory.IsProbDist q) {δ : ℝ} (hδ : 0 ≤ δ) :
    q ∈ phiDivAmbiguityBall φ q δ :=
  ⟨hq, by rw [discretePhiDiv_self hφ1 q]; exact EReal.coe_nonneg.mpr hδ⟩

private lemma phiDivAmbiguityBall_eq_inter_posExtend {φ : ℝ → EReal} {q : ι → ℝ}
    (hq : ∀ j, 0 ≤ q j) (δ : ℝ) :
    phiDivAmbiguityBall φ q δ =
      {p | ProbabilityTheory.IsProbDist p} ∩
        {p | discretePhiDiv (posExtend φ) p q ≤ (δ : EReal)} := by
  ext p
  simp only [mem_phiDivAmbiguityBall_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ?_
  have hdiv : discretePhiDiv (posExtend φ) p q = discretePhiDiv φ p q := by
    simp only [discretePhiDiv_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [posExtend_of_nonneg φ (div_nonneg (hp.nonneg j) (hq j))]
  rw [hdiv]

/-- Convexity of `Optimization.phiDivAmbiguityBall` when `φ` has convex epigraph on `[0, ∞)`,
never takes `⊥` on `[0, ∞)`, and `0 ≤ q j`. -/
theorem convex_phiDivAmbiguityBall {φ : ℝ → EReal}
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ w, 0 ≤ w → φ w ≠ ⊥) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (δ : ℝ) :
    Convex ℝ (phiDivAmbiguityBall φ q δ) := by
  have hpos_bot : ∀ w, posExtend φ w ≠ ⊥ := fun w ↦ by
    by_cases hw : 0 ≤ w
    · simpa [hw] using hφ_bot w hw
    · simp [not_le.mp hw]
  rw [phiDivAmbiguityBall_eq_inter_posExtend hq δ]
  exact PaperLib.Optimization.SimplexMixture.convex_isProbDist.inter
    (convex_discretePhiDiv_le (convex_epigraph_posExtend hφ_conv) hpos_bot hq δ)

/-- Closedness of `Optimization.phiDivAmbiguityBall` when `posExtend φ` is lower semicontinuous
and `0 ≤ q j`. -/
theorem isClosed_phiDivAmbiguityBall {φ : ℝ → EReal}
    (hφ_lsc : LowerSemicontinuous (posExtend φ)) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (δ : ℝ) :
    IsClosed (phiDivAmbiguityBall φ q δ) := by
  rw [phiDivAmbiguityBall_eq_inter_posExtend hq δ]
  exact PaperLib.Optimization.SimplexMixture.isClosed_isProbDist.inter
    (isClosed_discretePhiDiv_le hφ_lsc hq δ)

/-- Compactness of `Optimization.phiDivAmbiguityBall` via
`PaperLib.Optimization.SimplexMixture.isCompact_isProbDist`. -/
theorem isCompact_phiDivAmbiguityBall {φ : ℝ → EReal}
    (hφ_lsc : LowerSemicontinuous (posExtend φ)) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (δ : ℝ) :
    IsCompact (phiDivAmbiguityBall φ q δ) :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.of_isClosed_subset
    (isClosed_phiDivAmbiguityBall hφ_lsc hq δ) fun _ hp ↦ hp.1

end DiscretePhiDivAndBall

/-! ### 4. Dual objective, weak duality, Slater strong duality, and zero-radius duality -/

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private lemma finset_sum_iSup_le_of_forall_choice {ι S : Type*} (s₀ : S) (T : Finset ι)
    (g : ι → S → ℝ) (c vStar : ℝ)
    (h : ∀ s : ι → S, c + ∑ j ∈ T, g j (s j) ≤ vStar) :
    (c : EReal) + ∑ j ∈ T, (⨆ s : S, ((g j s : ℝ) : EReal)) ≤ (vStar : EReal) := by
  classical
  induction T using Finset.induction_on generalizing c with
  | empty =>
    simpa using EReal.coe_le_coe_iff.mpr (h fun _ ↦ s₀)
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj]
    set R : EReal := ∑ k ∈ T, (⨆ s : S, ((g k s : ℝ) : EReal))
    have hR_ne_bot : R ≠ ⊥ := finset_sum_ne_bot T fun k _ ↦
      ne_bot_of_gt ((EReal.bot_lt_coe (g k s₀)).trans_le
        (le_iSup (fun s : S ↦ ((g k s : ℝ) : EReal)) s₀))
    have hbound : ∀ sj : S, ((c + g j sj : ℝ) : EReal) + R ≤ (vStar : EReal) := fun sj ↦ by
      refine ih (c + g j sj) fun s ↦ ?_
      have hs := h (fun k ↦ if k = j then sj else s k)
      rw [Finset.sum_insert hj] at hs
      have hrest : (∑ k ∈ T, g k (if k = j then sj else s k)) = ∑ k ∈ T, g k (s k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [ne_of_mem_of_not_mem hk hj]
      simp only [↓reduceIte, hrest] at hs
      linarith
    have hR_ne_top : R ≠ ⊤ := fun htop ↦ by
      have h0 := hbound s₀; rw [htop, EReal.coe_add_top] at h0; simp at h0
    have hR_coe : (R.toReal : EReal) = R := EReal.coe_toReal hR_ne_top hR_ne_bot
    have hsup : (⨆ sj : S, ((g j sj : ℝ) : EReal)) ≤ ((vStar - c - R.toReal : ℝ) : EReal) := by
      refine iSup_le fun sj ↦ EReal.coe_le_coe_iff.mpr ?_
      have hsj := hbound sj; rw [← hR_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsj; linarith
    have hadd := add_le_add (le_refl (c : EReal)) (add_le_add hsup hR_coe.symm.le)
    refine hadd.trans_eq ?_
    rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma phi_combo_le {φ : ℝ → EReal} (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    {x y a b : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx_top : φ x ≠ ⊤) (hy_top : φ y ≠ ⊤)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * x + b * y) ≠ ⊤ ∧
      (φ (a * x + b * y)).toReal ≤ a * (φ x).toReal + b * (φ y).toReal := by
  have hx_bot : φ x ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn x hx0))
  have hy_bot : φ y ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn y hy0))
  have hconv := hφ_conv
    (show (x, (φ x).toReal) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)} from
      ⟨hx0, by rw [EReal.coe_toReal hx_top hx_bot]⟩)
    (show (y, (φ y).toReal) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)} from
      ⟨hy0, by rw [EReal.coe_toReal hy_top hy_bot]⟩) ha hb hab
  change 0 ≤ a * x + b * y ∧ φ (a * x + b * y) ≤ ((a * (φ x).toReal + b * (φ y).toReal : ℝ) : EReal)
    at hconv
  have hne_top : φ (a * x + b * y) ≠ ⊤ := ne_top_of_lt (hconv.2.trans_lt (EReal.coe_lt_top _))
  have hne_bot : φ (a * x + b * y) ≠ ⊥ :=
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn _ hconv.1))
  rw [← EReal.coe_toReal hne_top hne_bot] at hconv
  exact ⟨hne_top, EReal.coe_le_coe_iff.mp hconv.2⟩

section Duality

variable {ι : Type*} [Fintype ι]

/-- Lagrangian dual objective for worst-case expectation over a discrete $\varphi$-divergence
ambiguity ball:
`((xi + δ * lam : ℝ) : EReal) + ∑ j, (q j : EReal) * posPerspConjugate φ lam (u j - xi)`. -/
noncomputable def phiDivDualObj (φ : ℝ → EReal) (q : ι → ℝ) (δ : ℝ) (u : ι → ℝ)
    (lam xi : ℝ) : EReal :=
  ((xi + δ * lam : ℝ) : EReal) + ∑ j, (q j : EReal) * posPerspConjugate φ lam (u j - xi)

/-- Definitional unfolding of `Optimization.phiDivDualObj`. -/
theorem phiDivDualObj_def (φ : ℝ → EReal) (q : ι → ℝ) (δ : ℝ) (u : ι → ℝ) (lam xi : ℝ) :
    phiDivDualObj φ q δ u lam xi =
      ((xi + δ * lam : ℝ) : EReal) + ∑ j, (q j : EReal) * posPerspConjugate φ lam (u j - xi) :=
  rfl

/-- Evaluation formula for `Optimization.phiDivDualObj`. -/
@[simp, grind =]
theorem phiDivDualObj_apply (φ : ℝ → EReal) (q : ι → ℝ) (δ : ℝ) (u : ι → ℝ) (lam xi : ℝ) :
    phiDivDualObj φ q δ u lam xi =
      ((xi + δ * lam : ℝ) : EReal) + ∑ j, (q j : EReal) * posPerspConjugate φ lam (u j - xi) :=
  rfl

/-- **Weak duality** for discrete $\varphi$-divergence distributionally robust optimization:
for every `p ∈ phiDivAmbiguityBall φ q δ`, `0 ≤ lam`, and `xi : ℝ`,
`((∑ j, p j * u j : ℝ) : EReal) ≤ phiDivDualObj φ q δ u lam xi`. -/
theorem sum_mul_le_phiDivDualObj {φ : ℝ → EReal} (hφ_bot : ∀ w, 0 ≤ w → φ w ≠ ⊥)
    {q : ι → ℝ} (hq_pos : ∀ j, 0 < q j) {δ : ℝ} (u : ι → ℝ)
    {p : ι → ℝ} (hp : p ∈ phiDivAmbiguityBall φ q δ) {lam : ℝ} (hlam : 0 ≤ lam) (xi : ℝ) :
    ((∑ j, p j * u j : ℝ) : EReal) ≤ phiDivDualObj φ q δ u lam xi := by
  obtain ⟨hp_prob, hp_div⟩ := hp
  have hterm_ne_bot : ∀ j ∈ Finset.univ, (q j : EReal) * φ (p j / q j) ≠ ⊥ := fun j _ ↦ by
    have hbot := hφ_bot (p j / q j) (div_nonneg (hp_prob.nonneg j) (hq_pos j).le)
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr hbot,
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.mpr (hq_pos j).le)⟩
  have hphi_ne_top : ∀ j : ι, φ (p j / q j) ≠ ⊤ := fun j htop ↦ by
    have hmul_top : (q j : EReal) * φ (p j / q j) = ⊤ := by
      rw [htop]; exact EReal.coe_mul_top_of_pos (hq_pos j)
    have hsum_top := finset_sum_eq_top_of_mem Finset.univ hterm_ne_bot (Finset.mem_univ j) hmul_top
    rw [discretePhiDiv_apply, hsum_top] at hp_div
    simp at hp_div
  have hphi_ne_bot : ∀ j : ι, φ (p j / q j) ≠ ⊥ := fun j ↦
    hφ_bot (p j / q j) (div_nonneg (hp_prob.nonneg j) (hq_pos j).le)
  have hdiv_real : ∑ j, q j * (φ (p j / q j)).toReal ≤ δ := by
    rw [← EReal.coe_le_coe_iff, coe_finset_sum]
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hp_div
    rw [EReal.coe_mul, EReal.coe_toReal (hphi_ne_top j) (hphi_ne_bot j)]
  have hpersp : ∀ j : ι,
      ((p j * (u j - xi) - lam * (q j * (φ (p j / q j)).toReal) : ℝ) : EReal) ≤
        (q j : EReal) * posPerspConjugate φ lam (u j - xi) := fun j ↦ by
    have hle := mul_le_mul_of_nonneg_left
      (le_posPerspConjugate φ lam (u j - xi) (div_nonneg (hp_prob.nonneg j) (hq_pos j).le)
        (hphi_ne_top j))
      (EReal.coe_nonneg.mpr (hq_pos j).le)
    refine le_trans (le_of_eq ?_) hle
    rw [← EReal.coe_mul]
    congr 1
    have hqj : q j ≠ 0 := (hq_pos j).ne'
    field_simp
  have hsum_persp :
      (((∑ j, p j * u j) - xi - lam * ∑ j, q j * (φ (p j / q j)).toReal : ℝ) : EReal) ≤
        ∑ j, (q j : EReal) * posPerspConjugate φ lam (u j - xi) := by
    have hsum_eq : (∑ j, p j * u j) - xi - lam * ∑ j, q j * (φ (p j / q j)).toReal =
        ∑ j, (p j * (u j - xi) - lam * (q j * (φ (p j / q j)).toReal)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_prob.sum_eq_one, one_mul,
        ← Finset.mul_sum]
    rw [hsum_eq, coe_finset_sum]
    exact Finset.sum_le_sum fun j _ ↦ hpersp j
  have hle_lhs : (∑ j, p j * u j : ℝ) ≤
      (xi + δ * lam) + ((∑ j, p j * u j) - xi - lam * ∑ j, q j * (φ (p j / q j)).toReal) := by
    nlinarith
  rw [phiDivDualObj_apply]
  refine (EReal.coe_le_coe_iff.mpr hle_lhs).trans ?_
  rw [EReal.coe_add]
  exact add_le_add le_rfl hsum_persp

private lemma nonneg_of_neg_mul_add_le {x c d : ℝ}
    (h : ∀ t : ℝ, d ≤ t → 0 ≤ x * t + c) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  have hle := h (max d ((|c| + 1) / (-x))) (le_max_left d _)
  have hcancel : x * ((|c| + 1) / (-x)) = -(|c| + 1) := by field_simp [hx.ne]
  nlinarith [le_max_right d ((|c| + 1) / (-x)), le_abs_self c]

private lemma exists_dual_separator_of_pos {φ : ℝ → EReal}
    (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    {q : ι → ℝ} (hq_prob : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ j, 0 < q j)
    {δ : ℝ} (hδ : 0 < δ) (u : ι → ℝ) (vStar : ℝ)
    (hmax : ∀ p ∈ phiDivAmbiguityBall φ q δ, ∑ j, p j * u j ≤ vStar) :
    ∃ lamStar : ℝ, 0 ≤ lamStar ∧ ∃ xiStar : ℝ,
      phiDivDualObj φ q δ u lamStar xiStar ≤ (vStar : EReal) := by
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | ∃ (p : ι → ℝ) (t₁ t₂ : ℝ),
      (∀ j, 0 ≤ p j) ∧ (∀ j, φ (p j / q j) ≠ ⊤) ∧ 0 ≤ t₁ ∧ 0 < t₂ ∧
      z = WithLp.toLp 2
        ![(∑ j, p j) - 1, (∑ j, q j * (φ (p j / q j)).toReal) - δ + t₁,
          vStar - (∑ j, p j * u j) + t₂]}
  have hW_ne : W.Nonempty :=
    ⟨_, q, 0, 1, hq_prob.nonneg, fun j ↦ by simp [div_self (hq_pos j).ne', hφ1],
      le_rfl, zero_lt_one, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨p, t₁, t₂, hp, hp_top, ht₁, ht₂, rfl⟩
      _ ⟨p', t₁', t₂', hp', hp'_top, ht₁', ht₂', rfl⟩ a b ha hb hab
    let p'' : ι → ℝ := a • p + b • p'
    have hp'' : ∀ j, 0 ≤ p'' j := fun j ↦
      add_nonneg (mul_nonneg ha (hp j)) (mul_nonneg hb (hp' j))
    have hphi_le : ∀ j, φ (p'' j / q j) ≠ ⊤ ∧
        (φ (p'' j / q j)).toReal ≤ a * (φ (p j / q j)).toReal + b * (φ (p' j / q j)).toReal :=
        fun j ↦ by
      have hdiv_eq : p'' j / q j = a * (p j / q j) + b * (p' j / q j) := by
        simp only [p'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiv_eq]
      exact phi_combo_le hφ_nn hφ_conv (div_nonneg (hp j) (hq_pos j).le)
        (div_nonneg (hp' j) (hq_pos j).le) (hp_top j) (hp'_top j) ha hb hab
    let D := fun r : ι → ℝ ↦ ∑ j, q j * (φ (r j / q j)).toReal
    have hD_le : D p'' ≤ a * D p + b * D p' := by
      have hterm : ∀ j, q j * (φ (p'' j / q j)).toReal ≤
          a * (q j * (φ (p j / q j)).toReal) + b * (q j * (φ (p' j / q j)).toReal) := fun j ↦ by
        have hm := mul_le_mul_of_nonneg_left (hphi_le j).2 (hq_pos j).le
        linarith
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    let t₁'' : ℝ := (a * D p + b * D p' - D p'') + a * t₁ + b * t₁'
    have ht₁'' : 0 ≤ t₁'' := by
      have h1 : 0 ≤ a * D p + b * D p' - D p'' := sub_nonneg.mpr hD_le
      have h2 : 0 ≤ a * t₁ := mul_nonneg ha ht₁
      have h3 : 0 ≤ b * t₁' := mul_nonneg hb ht₁'
      linarith
    have ht₂'' : 0 < a * t₂ + b * t₂' := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using ht₂'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₂) (mul_nonneg hb ht₂'.le)
    refine ⟨p'', t₁'', a * t₂ + b * t₂', hp'', fun j ↦ (hphi_le j).1, ht₁'', ht₂'', ?_⟩
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext k
    fin_cases k
    · change a * ((∑ j, p j) - 1) + b * ((∑ j, p' j) - 1) = (∑ j, (a * p j + b * p' j)) - 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linear_combination -hab
    · change a * (D p - δ + t₁) + b * (D p' - δ + t₁') = D p'' - δ + t₁''
      dsimp [t₁'']
      linear_combination -δ * hab
    · change a * (vStar - (∑ j, p j * u j) + t₂) + b * (vStar - (∑ j, p' j * u j) + t₂') =
        vStar - (∑ j, (a * p j + b * p' j) * u j) + (a * t₂ + b * t₂')
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      linear_combination vStar * hab
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∉ W := by
    rintro ⟨p, t₁, t₂, hp, hp_top, ht₁, ht₂, heq⟩
    have h0 : (∑ j, p j) - 1 = 0 := by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 0
    have h1 : (∑ j, q j * (φ (p j / q j)).toReal) - δ + t₁ = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp heq.symm) 1
    have h2 : vStar - (∑ j, p j * u j) + t₂ = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp heq.symm) 2
    have hp_ball : p ∈ phiDivAmbiguityBall φ q δ := by
      refine ⟨⟨hp, sub_eq_zero.mp h0⟩, ?_⟩
      rw [discretePhiDiv_apply]
      have hdiv_eq : (∑ j, (q j : EReal) * φ (p j / q j)) =
          ((∑ j, q j * (φ (p j / q j)).toReal : ℝ) : EReal) := by
        rw [coe_finset_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hp_bot : φ (p j / q j) ≠ ⊥ :=
          ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn _ (div_nonneg (hp j) (hq_pos j).le)))
        have hq_eq : (q j : EReal) * φ (p j / q j) =
            ((q j * (φ (p j / q j)).toReal : ℝ) : EReal) := by
          rw [EReal.coe_mul, EReal.coe_toReal (hp_top j) hp_bot]
        exact hq_eq
      rw [hdiv_eq, EReal.coe_le_coe_iff]
      linarith
    linarith [hmax p hp_ball]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let α : ℝ := v.ofLp 0
  let β : ℝ := v.ofLp 1
  let γ : ℝ := v.ofLp 2
  have hv_ne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hv0
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext k
    fin_cases k <;> simp [α, β, γ, hzero]
  have hsep : ∀ (p : ι → ℝ) (t₁ t₂ : ℝ),
      (∀ j, 0 ≤ p j) → (∀ j, φ (p j / q j) ≠ ⊤) → 0 ≤ t₁ → 0 < t₂ →
      0 ≤ α * ((∑ j, p j) - 1) + β * ((∑ j, q j * (φ (p j / q j)).toReal) - δ + t₁) +
        γ * (vStar - (∑ j, p j * u j) + t₂) := by
    intro p t₁ t₂ hp hp_top ht₁ ht₂
    have hle := hvW _ ⟨p, t₁, t₂, hp, hp_top, ht₁, ht₂, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hle
    simpa [α, β, γ, RCLike.inner_apply, mul_comm, add_assoc] using hle
  have hq_top : ∀ j, φ (q j / q j) ≠ ⊤ := fun j ↦ by simp [div_self (hq_pos j).ne', hφ1]
  have hq_div0 : (∑ j, q j * (φ (q j / q j)).toReal) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [div_self (hq_pos j).ne', hφ1]
  have hβ_nonneg : 0 ≤ β := nonneg_of_neg_mul_add_le (d := 0)
      (c := γ * (vStar - (∑ j, q j * u j) + 1) - β * δ) fun t₁ ht₁ ↦ by
    have hle := hsep q t₁ 1 hq_prob.nonneg hq_top ht₁ zero_lt_one
    rw [hq_prob.sum_eq_one, sub_self, mul_zero, zero_add, hq_div0] at hle
    linarith
  have hγ_nonneg : 0 ≤ γ := nonneg_of_neg_mul_add_le (d := 1)
      (c := β * (-δ) + γ * (vStar - (∑ j, q j * u j))) fun t₂ ht₂ ↦ by
    have hle := hsep q 0 t₂ hq_prob.nonneg hq_top le_rfl (by linarith)
    rw [hq_prob.sum_eq_one, sub_self, mul_zero, zero_add, hq_div0, zero_sub, add_zero] at hle
    linarith
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ_nonneg fun hγ0 ↦ ?_
    have hγ_eq : γ = 0 := hγ0.symm
    rcases eq_or_lt_of_le hβ_nonneg with hβ0 | hβ_pos
    · have hβ_eq : β = 0 := hβ0.symm
      have hα_ne : α ≠ 0 :=
        hv_ne.resolve_right fun h ↦ h.elim (fun h1 ↦ h1 hβ_eq) (fun h2 ↦ h2 hγ_eq)
      have hscale : ∀ w : ℝ, 0 ≤ w → φ w ≠ ⊤ → 0 ≤ α * (w - 1) := fun w hw0 hwtop ↦ by
        have hle := hsep (fun j ↦ w * q j) 0 1 (fun j ↦ mul_nonneg hw0 (hq_prob.nonneg j))
          (fun j ↦ by
            have hdiv : (w * q j) / q j = w := by have hne := (hq_pos j).ne'; field_simp
            rwa [hdiv])
          le_rfl zero_lt_one
        rwa [hβ_eq, hγ_eq, zero_mul, zero_mul, add_zero, add_zero, ← Finset.mul_sum,
          hq_prob.sum_eq_one, mul_one] at hle
      obtain ⟨w₁, hw₁0, hw₁1, hw₁top⟩ := hw₁
      have hα_nonpos : α ≤ 0 := by nlinarith [hscale w₁ hw₁0 hw₁top]
      obtain ⟨w₂, hw₂1, hw₂top⟩ := hw₂
      have hα_nonneg : 0 ≤ α := by nlinarith [hscale w₂ (by linarith) hw₂top]
      exact hα_ne (le_antisymm hα_nonpos hα_nonneg)
    · have hle := hsep q 0 1 hq_prob.nonneg hq_top le_rfl zero_lt_one
      rw [hq_prob.sum_eq_one, sub_self, mul_zero, zero_add, hq_div0, hγ_eq, zero_mul,
        add_zero] at hle
      nlinarith
  let lamStar : ℝ := β / γ
  let xiStar : ℝ := α / γ
  refine ⟨lamStar, div_nonneg hβ_nonneg hγ_pos.le, xiStar, ?_⟩
  rw [phiDivDualObj_apply]
  let S : Type := {s : ℝ // 0 ≤ s ∧ φ s ≠ ⊤}
  have hS_rew : ∀ j : ι, (q j : EReal) * posPerspConjugate φ lamStar (u j - xiStar) =
      ⨆ s : S, ((q j * (s.val * (u j - xiStar) - lamStar * (φ s.val).toReal) : ℝ) : EReal) :=
      fun j ↦ by
    refine le_antisymm ?_ ?_
    · rw [coe_mul_le_iff_le_coe_inv_mul (hq_pos j), posPerspConjugate_le_iff]
      intro s hs0 hstop
      rw [← coe_mul_le_iff_le_coe_inv_mul (hq_pos j), ← EReal.coe_mul]
      exact le_iSup (fun x : S ↦
        ((q j * (x.val * (u j - xiStar) - lamStar * (φ x.val).toReal) : ℝ) : EReal))
        ⟨s, hs0, hstop⟩
    · refine iSup_le fun s ↦ ?_
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left
        (le_posPerspConjugate φ lamStar (u j - xiStar) s.property.1 s.property.2)
        (EReal.coe_nonneg.mpr (hq_pos j).le)
  simp_rw [hS_rew]
  refine finset_sum_iSup_le_of_forall_choice ⟨1, zero_le_one, by simp [hφ1]⟩ Finset.univ
    (fun j (s : S) ↦ q j * (s.val * (u j - xiStar) - lamStar * (φ s.val).toReal))
    (xiStar + δ * lamStar) vStar fun s ↦ ?_
  let p : ι → ℝ := fun j ↦ q j * (s j).val
  have hp_div : ∀ j, p j / q j = (s j).val := fun j ↦ by
    have hne := (hq_pos j).ne'; dsimp [p]; field_simp
  have hdiv_gamma : 0 ≤ xiStar * ((∑ j, p j) - 1) +
      lamStar * ((∑ j, q j * (φ (p j / q j)).toReal) - δ) +
      (vStar - (∑ j, p j * u j)) := by
    have hlim : 0 ≤ α * ((∑ j, p j) - 1) +
        β * ((∑ j, q j * (φ (p j / q j)).toReal) - δ) +
        γ * (vStar - (∑ j, p j * u j)) :=
      nonneg_of_forall_pos_add_mul_nonneg (b := γ) fun t₂ ht₂ ↦ by
        have hle := hsep p 0 t₂ (fun j ↦ mul_nonneg (hq_pos j).le (s j).property.1)
          (fun j ↦ (hp_div j) ▸ (s j).property.2) le_rfl ht₂
        linarith
    have hmul := mul_nonneg (inv_nonneg.mpr hγ_pos.le) hlim
    have hrew : γ⁻¹ * (α * ((∑ j, p j) - 1) +
        β * ((∑ j, q j * (φ (p j / q j)).toReal) - δ) +
        γ * (vStar - (∑ j, p j * u j))) =
        xiStar * ((∑ j, p j) - 1) +
          lamStar * ((∑ j, q j * (φ (p j / q j)).toReal) - δ) +
          (vStar - (∑ j, p j * u j)) := by
      have hne : γ ≠ 0 := hγ_pos.ne'; dsimp [lamStar, xiStar]; field_simp
    rwa [hrew] at hmul
  have hterm : ∀ j, q j * ((s j).val * (u j - xiStar) - lamStar * (φ (s j).val).toReal) =
      p j * u j - xiStar * p j - lamStar * (q j * (φ (p j / q j)).toReal) := fun j ↦ by
    rw [hp_div j]; dsimp [p]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Slater strong duality and primal–dual attainment (`0 < δ`)**: under strict positivity of `δ`
and `q`, normalization `φ 1 = 0`, nonnegativity, epigraph convexity, lower semicontinuity of
`posExtend φ`, and interior domain points `w₁ < 1 < w₂`, both primal maximum and dual minimum are
attained with zero duality gap. -/
theorem exists_isMinOn_phiDivDualObj_of_pos {φ : ℝ → EReal}
    (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    {q : ι → ℝ} (hq_prob : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ j, 0 < q j)
    {δ : ℝ} (hδ : 0 < δ) (u : ι → ℝ) :
    ∃ pStar ∈ phiDivAmbiguityBall φ q δ,
      ∃ lamStar : ℝ, 0 ≤ lamStar ∧ ∃ xiStar : ℝ,
        phiDivDualObj φ q δ u lamStar xiStar = ((∑ j, pStar j * u j : ℝ) : EReal) := by
  have hcomp : IsCompact (phiDivAmbiguityBall φ q δ) :=
    isCompact_phiDivAmbiguityBall hφ_lsc hq_prob.nonneg δ
  have hne : (phiDivAmbiguityBall φ q δ).Nonempty :=
    ⟨q, mem_phiDivAmbiguityBall_self hφ1 hq_prob hδ.le⟩
  have hcont : Continuous (fun p : ι → ℝ ↦ ∑ j, p j * u j) :=
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨lamStar, hlamStar, xiStar, hdual_le⟩ := exists_dual_separator_of_pos hφ1 hφ_nn hφ_conv
    hw₁ hw₂ hq_prob hq_pos hδ u (∑ j, pStar j * u j) fun p hp ↦ hpStar_max hp
  have hbot : ∀ w, 0 ≤ w → φ w ≠ ⊥ := fun w hw ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn w hw))
  exact ⟨pStar, hpStar_mem, lamStar, hlamStar, xiStar,
    le_antisymm hdual_le (sum_mul_le_phiDivDualObj hbot hq_pos u hpStar_mem hlamStar xiStar)⟩

/-- **Strong duality (`sup = inf` in `EReal`, `0 < δ`)** for discrete $\varphi$-divergence
distributionally robust optimization. -/
theorem iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj {φ : ℝ → EReal}
    (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    {q : ι → ℝ} (hq_prob : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ j, 0 < q j)
    {δ : ℝ} (hδ : 0 < δ) (u : ι → ℝ) :
    (⨆ p ∈ phiDivAmbiguityBall φ q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
      ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj φ q δ u lam xi := by
  have hbot : ∀ w, 0 ≤ w → φ w ≠ ⊥ := fun w hw ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn w hw))
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p hp ↦ le_iInf₂ fun lam hlam ↦ le_iInf fun xi ↦ ?_
    exact sum_mul_le_phiDivDualObj hbot hq_pos u hp hlam xi
  · obtain ⟨pStar, hpStar, lamStar, hlamStar, xiStar, heq⟩ :=
      exists_isMinOn_phiDivDualObj_of_pos hφ1 hφ_nn hφ_conv hφ_lsc hw₁ hw₂ hq_prob hq_pos hδ u
    calc
      (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj φ q δ u lam xi)
          ≤ phiDivDualObj φ q δ u lamStar xiStar :=
            (iInf₂_le lamStar hlamStar).trans (iInf_le _ xiStar)
      _ = ((∑ j, pStar j * u j : ℝ) : EReal) := heq
      _ ≤ ⨆ p ∈ phiDivAmbiguityBall φ q δ, ((∑ j, p j * u j : ℝ) : EReal) :=
            le_iSup₂
              (f := fun p (_ : p ∈ phiDivAmbiguityBall φ q δ) ↦ ((∑ j, p j * u j : ℝ) : EReal))
              pStar hpStar

private lemma phi_linear_lower_bound_of_convex {φ : ℝ → EReal}
    (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    {b s : ℝ} (hb : 1 < b) (hbs : b ≤ s) (hs_top : φ s ≠ ⊤) :
    φ b ≠ ⊤ ∧ (φ b).toReal * (s - 1) ≤ (b - 1) * (φ s).toReal := by
  have hs1 : 0 < s - 1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  let t : ℝ := (b - 1) / (s - 1)
  have hcomb : (1 - t) * 1 + t * s = b := by
    have hne : s - 1 ≠ 0 := hs1.ne'; dsimp [t]; field_simp; ring
  have hcb := phi_combo_le hφ_nn hφ_conv zero_le_one hs0 (by simp [hφ1]) hs_top
    (sub_nonneg.mpr ((div_le_one hs1).mpr (by linarith)))
    (div_nonneg (by linarith) hs1.le) (sub_add_cancel 1 t)
  rw [hcomb, hφ1, EReal.toReal_zero, mul_zero, zero_add] at hcb
  refine ⟨hcb.1, ?_⟩
  have hmul' := mul_le_mul_of_nonneg_right hcb.2 hs1.le
  have hcancel : t * (φ s).toReal * (s - 1) = (b - 1) * (φ s).toReal := by
    have hne : s - 1 ≠ 0 := hs1.ne'; dsimp [t]; field_simp
  linarith

private lemma persp_le_of_one_sub_mul {s w ε lam r : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (hmul : (1 - s) * (-w) ≤ ε) :
    s * w - lam * r ≤ w + ε := by
  have h1 : 0 ≤ lam * r := mul_nonneg hlam hr
  have h2 : s * w = w + (1 - s) * (-w) := by ring
  linarith

private lemma persp_le_of_sub_one_mul {s w ε lam r : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (hmul : (s - 1) * w ≤ ε) :
    s * w - lam * r ≤ w + ε := by
  have h1 : 0 ≤ lam * r := mul_nonneg hlam hr
  have h2 : s * w = w + (s - 1) * w := by ring
  linarith

private lemma posPerspConjugate_eventually_le_add {φ : ℝ → EReal}
    (hφ1 : φ 1 = 0) (hφ_strict : ∀ w, 0 ≤ w → w ≠ 1 → 0 < φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (posExtend φ))
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ : ℝ, 0 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      posPerspConjugate φ lam w ≤ ((w + ε : ℝ) : EReal) := by
  have hφ_nn : ∀ s, 0 ≤ s → 0 ≤ φ s := fun s hs ↦ by
    rcases eq_or_ne s 1 with rfl | hs1
    · simp [hφ1]
    · exact (hφ_strict s hs hs1).le
  rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
  · have hnw : 0 < -w := neg_pos.mpr hw_neg
    rcases le_or_gt 1 (ε / (-w)) with h1_le | hδ₀_lt
    · refine ⟨0, le_rfl, fun lam hlam ↦ posPerspConjugate_le_iff.mpr fun s hs0 _ ↦
        EReal.coe_le_coe_iff.mpr (persp_le_of_one_sub_mul (EReal.toReal_nonneg (hφ_nn s hs0))
          hlam ((le_div_iff₀ hnw).mp (by linarith)))⟩
    · let K : Set ℝ := Set.Icc 0 (1 - ε / (-w))
      have hK_ne : K.Nonempty := ⟨0, left_mem_Icc.mpr (by linarith)⟩
      obtain ⟨sStar, hsStar_mem, hsStar_min⟩ :=
        LowerSemicontinuousOn.exists_isMinOn (f := posExtend φ) hK_ne isCompact_Icc
          (hφ_lsc.lowerSemicontinuousOn K)
      have hsStar0 : 0 ≤ sStar := hsStar_mem.1
      have hsStar1 : sStar ≠ 1 := by
        have hpos : 0 < ε / (-w) := div_pos hε hnw; linarith [hsStar_mem.2]
      have hsStar_pos : 0 < posExtend φ sStar := by
        rw [posExtend_of_nonneg φ hsStar0]; exact hφ_strict sStar hsStar0 hsStar1
      rcases eq_or_ne (posExtend φ sStar) ⊤ with htop | hne_top
      · refine ⟨0, le_rfl, fun lam hlam ↦ posPerspConjugate_le_iff.mpr fun s hs0 hstop ↦
          EReal.coe_le_coe_iff.mpr ?_⟩
        have hs_gt : 1 - ε / (-w) < s := by
          by_contra hsK
          push Not at hsK
          have hmin := hsStar_min ⟨hs0, hsK⟩
          change posExtend φ sStar ≤ posExtend φ s at hmin
          rw [htop, posExtend_of_nonneg φ hs0, top_le_iff] at hmin
          exact hstop hmin
        exact persp_le_of_one_sub_mul (EReal.toReal_nonneg (hφ_nn s hs0)) hlam
          ((le_div_iff₀ hnw).mp (by linarith))
      · have hsStar_bot : posExtend φ sStar ≠ ⊥ :=
          ne_bot_of_gt ((EReal.bot_lt_coe 0).trans hsStar_pos)
        let m₀ : ℝ := (posExtend φ sStar).toReal
        have hm₀_pos : 0 < m₀ := by
          rw [← EReal.coe_pos, EReal.coe_toReal hne_top hsStar_bot]; exact hsStar_pos
        refine ⟨(-w) / m₀, div_nonneg hnw.le hm₀_pos.le, fun lam hlam ↦
          posPerspConjugate_le_iff.mpr fun s hs0 hstop ↦ EReal.coe_le_coe_iff.mpr ?_⟩
        have hphi_nonneg : 0 ≤ (φ s).toReal := EReal.toReal_nonneg (hφ_nn s hs0)
        have hlam0 : 0 ≤ lam := le_trans (div_nonneg hnw.le hm₀_pos.le) hlam
        rcases le_or_gt s (1 - ε / (-w)) with hs_le | hs_gt
        · have hmin := hsStar_min ⟨hs0, hs_le⟩
          change posExtend φ sStar ≤ posExtend φ s at hmin
          rw [posExtend_of_nonneg φ hs0, ← EReal.coe_toReal hne_top hsStar_bot] at hmin
          have hs_bot : φ s ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn s hs0))
          rw [← EReal.coe_toReal hstop hs_bot, EReal.coe_le_coe_iff] at hmin
          have hlam_mul : -w ≤ lam * (φ s).toReal := by
            calc
              -w = ((-w) / m₀) * m₀ := by field_simp [hm₀_pos.ne']
              _ ≤ lam * (φ s).toReal := mul_le_mul hlam hmin hm₀_pos.le (by positivity)
          have hsw : s * w = w + (1 - s) * (-w) := by ring
          have h1s : (1 - s) * (-w) ≤ -w := by nlinarith
          linarith
        · exact persp_le_of_one_sub_mul hphi_nonneg hlam0 ((le_div_iff₀ hnw).mp (by linarith))
  · refine ⟨0, le_rfl, fun lam hlam ↦ posPerspConjugate_le_iff.mpr fun s hs0 _ ↦
      EReal.coe_le_coe_iff.mpr ?_⟩
    have hphi_nonneg : 0 ≤ lam * (φ s).toReal := mul_nonneg hlam (EReal.toReal_nonneg (hφ_nn s hs0))
    linarith
  · let b : ℝ := 1 + ε / w
    have hb_gt : 1 < b := lt_add_of_pos_right 1 (div_pos hε hw_pos)
    have hb0 : 0 ≤ b := by linarith
    rcases eq_or_ne (φ b) ⊤ with hb_top | hb_ne_top
    · refine ⟨0, le_rfl, fun lam hlam ↦ posPerspConjugate_le_iff.mpr fun s hs0 hstop ↦
        EReal.coe_le_coe_iff.mpr ?_⟩
      have hs_lt : s < b := by
        by_contra hb_le
        push Not at hb_le
        exact (phi_linear_lower_bound_of_convex hφ1 hφ_nn hφ_conv hb_gt hb_le hstop).1 hb_top
      exact persp_le_of_sub_one_mul (EReal.toReal_nonneg (hφ_nn s hs0)) hlam
        ((le_div_iff₀ hw_pos).mp (by linarith))
    · have hb_pos : 0 < φ b := hφ_strict b hb0 hb_gt.ne'
      have hb_bot : φ b ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans hb_pos)
      let m₁ : ℝ := (φ b).toReal
      have hm₁_pos : 0 < m₁ := by
        rw [← EReal.coe_pos, EReal.coe_toReal hb_ne_top hb_bot]; exact hb_pos
      refine ⟨ε / m₁, div_nonneg hε.le hm₁_pos.le, fun lam hlam ↦
        posPerspConjugate_le_iff.mpr fun s hs0 hstop ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      have hphi_nonneg : 0 ≤ (φ s).toReal := EReal.toReal_nonneg (hφ_nn s hs0)
      have hlam0 : 0 ≤ lam := le_trans (div_nonneg hε.le hm₁_pos.le) hlam
      rcases le_or_gt s b with hs_le | hb_lt
      · exact persp_le_of_sub_one_mul hphi_nonneg hlam0 ((le_div_iff₀ hw_pos).mp (by linarith))
      · have hm₁_mul := (phi_linear_lower_bound_of_convex hφ1 hφ_nn hφ_conv hb_gt hb_lt.le hstop).2
        have hb1_pos : 0 < b - 1 := by linarith
        have hlin : (m₁ / (b - 1)) * (s - 1) ≤ (φ s).toReal := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hb1_pos]; linarith
        have hwb : w = (ε / m₁) * (m₁ / (b - 1)) := by
          have hm₁_ne : m₁ ≠ 0 := hm₁_pos.ne'
          have hw_ne : w ≠ 0 := hw_pos.ne'
          dsimp [b]; rw [show 1 + ε / w - 1 = ε / w by ring]; field_simp
        have hcoeff : w ≤ lam * (m₁ / (b - 1)) :=
          hwb ▸ mul_le_mul_of_nonneg_right hlam (div_nonneg hm₁_pos.le hb1_pos.le)
        have hlam_mul : (s - 1) * w ≤ lam * (φ s).toReal := by
          nlinarith [mul_le_mul_of_nonneg_right hcoeff (by linarith : 0 ≤ s - 1),
            mul_le_mul_of_nonneg_left hlin hlam0]
        have hsw : s * w = w + (s - 1) * w := by ring
        linarith

/-- **Zero-radius strong duality (`δ = 0`)**: when `φ 1 = 0`, `φ > 0` away from `1` on `[0, ∞)`,
`φ` has convex epigraph, `posExtend φ` is lower semicontinuous, and `q` has full support, the
zero-radius primal supremum and dual infimum both equal `((∑ j, q j * u j : ℝ) : EReal)`. -/
theorem iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero {φ : ℝ → EReal}
    (hφ1 : φ 1 = 0) (hφ_strict : ∀ w, 0 ≤ w → w ≠ 1 → 0 < φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (posExtend φ))
    {q : ι → ℝ} (hq_prob : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ j, 0 < q j)
    (u : ι → ℝ) :
    (⨆ p ∈ phiDivAmbiguityBall φ q 0, ((∑ j, p j * u j : ℝ) : EReal)) =
      ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj φ q 0 u lam xi := by
  have hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w := fun w hw ↦ by
    rcases eq_or_ne w 1 with rfl | hw1
    · simp [hφ1]
    · exact (hφ_strict w hw hw1).le
  have hbot : ∀ w, 0 ≤ w → φ w ≠ ⊥ := fun w hw ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn w hw))
  have hball_eq : phiDivAmbiguityBall φ q 0 = {q} := by
    ext p
    simp only [mem_phiDivAmbiguityBall_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hp_prob, hp_div⟩ ↦ ?_, ?_⟩
    · have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (q j : EReal) * φ (p j / q j) := fun j _ ↦
        mul_nonneg (EReal.coe_nonneg.mpr (hq_pos j).le)
          (hφ_nn _ (div_nonneg (hp_prob.nonneg j) (hq_pos j).le))
      have hsum_zero : ∑ j, (q j : EReal) * φ (p j / q j) = 0 :=
        le_antisymm hp_div (Finset.sum_nonneg hnonneg)
      ext j
      have hterm0 : (q j : EReal) * φ (p j / q j) = 0 :=
        finset_sum_eq_zero_of_nonneg Finset.univ hnonneg hsum_zero (Finset.mem_univ j)
      have hphi0 : φ (p j / q j) = 0 := by
        rcases mul_eq_zero.mp hterm0 with hq0 | hphi0
        · exact False.elim ((hq_pos j).ne' (EReal.coe_eq_zero.mp hq0))
        · exact hphi0
      have hdiv1 : p j / q j = 1 := by
        by_contra hne1
        exact (hφ_strict (p j / q j) (div_nonneg (hp_prob.nonneg j) (hq_pos j).le) hne1).ne'
          hphi0
      exact (div_eq_one_iff_eq (hq_pos j).ne').mp hdiv1
    · rintro rfl
      exact mem_phiDivAmbiguityBall_self hφ1 hq_prob le_rfl
  rw [hball_eq, _root_.iSup_singleton]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun lam hlam ↦ le_iInf fun xi ↦ ?_
    exact sum_mul_le_phiDivDualObj hbot hq_pos u (mem_phiDivAmbiguityBall_self hφ1 hq_prob le_rfl)
      hlam xi
  · let xi₀ : ℝ := ∑ j, q j * u j
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    choose lam_j hlam_j_nn hlam_j_le using fun j : ι ↦
      posPerspConjugate_eventually_le_add hφ1 hφ_strict hφ_conv hφ_lsc (u j - xi₀) hε
    obtain ⟨j₀⟩ := hq_prob.nonempty
    let lam : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ lam_j
    have hlam_nn : 0 ≤ lam := (hlam_j_nn j₀).trans (Finset.le_sup' lam_j (Finset.mem_univ j₀))
    have hle_dual : (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj φ q 0 u lam xi) ≤
        phiDivDualObj φ q 0 u lam xi₀ :=
      (iInf₂_le (f := fun lam (_ : lam ≥ 0) ↦ ⨅ xi : ℝ, phiDivDualObj φ q 0 u lam xi)
        lam hlam_nn).trans (iInf_le _ xi₀)
    refine hle_dual.trans ?_
    rw [phiDivDualObj_apply, zero_mul, add_zero]
    have hterm_le : ∀ j : ι,
        (q j : EReal) * posPerspConjugate φ lam (u j - xi₀) ≤
          ((q j * (u j - xi₀ + ε) : ℝ) : EReal) := fun j ↦ by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left
        (hlam_j_le j lam (Finset.le_sup' lam_j (Finset.mem_univ j)))
        (EReal.coe_nonneg.mpr (hq_pos j).le)
    have hadd := add_le_add (le_refl (xi₀ : EReal))
      (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm_le j)
    rw [← coe_finset_sum, ← EReal.coe_add] at hadd
    refine hadd.trans_eq ?_
    congr 1
    have hsum : ∑ j, q j * (u j - xi₀ + ε) =
        (∑ j, q j * u j) - xi₀ * (∑ j, q j) + ε * (∑ j, q j) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hsum, hq_prob.sum_eq_one, mul_one, mul_one]; dsimp [xi₀]; ring

end Duality

/-! ### 5. Concrete Pearson $\chi^2$ strong-duality witness -/

section Witness

private lemma convex_epigraph_pearsonChiSq :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ (((p.1 - 1) ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change 0 ≤ p₁.1 ∧ (((p₁.1 - 1) ^ 2 : ℝ) : EReal) ≤ (p₁.2 : EReal) at hp₁
  change 0 ≤ p₂.1 ∧ (((p₂.1 - 1) ^ 2 : ℝ) : EReal) ≤ (p₂.2 : EReal) at hp₂
  change 0 ≤ (a • p₁ + b • p₂ : ℝ × ℝ).1 ∧
    ((((a • p₁ + b • p₂ : ℝ × ℝ).1 - 1) ^ 2 : ℝ) : EReal) ≤ ((a • p₁ + b • p₂ : ℝ × ℝ).2 : EReal)
  rw [EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  change 0 ≤ a * p₁.1 + b * p₂.1 ∧ (a * p₁.1 + b * p₂.1 - 1) ^ 2 ≤ a * p₁.2 + b * p₂.2
  refine ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1), ?_⟩
  have hsq : 0 ≤ a * b * (p₁.1 - p₂.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h1 : a * p₁.1 + b * p₂.1 - 1 = a * (p₁.1 - 1) + b * (p₂.1 - 1) := by
    linear_combination hab
  have hid : (a * (p₁.1 - 1) + b * (p₂.1 - 1)) ^ 2 =
      a * (p₁.1 - 1) ^ 2 + b * (p₂.1 - 1) ^ 2 - a * b * (p₁.1 - p₂.1) ^ 2 := by
    calc
      (a * (p₁.1 - 1) + b * (p₂.1 - 1)) ^ 2
          = (a + b) * (a * (p₁.1 - 1) ^ 2 + b * (p₂.1 - 1) ^ 2) -
              a * b * (p₁.1 - p₂.1) ^ 2 := by ring
      _ = a * (p₁.1 - 1) ^ 2 + b * (p₂.1 - 1) ^ 2 - a * b * (p₁.1 - p₂.1) ^ 2 := by
            rw [hab, one_mul]
  rw [h1, hid]
  nlinarith [hp₁.2, hp₂.2]

private lemma lowerSemicontinuous_posExtend_pearsonChiSq :
    LowerSemicontinuous (posExtend fun w : ℝ ↦ (((w - 1) ^ 2 : ℝ) : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | bot =>
    have heq : (fun w ↦ posExtend (fun x : ℝ ↦ (((x - 1) ^ 2 : ℝ) : EReal)) w) ⁻¹' Set.Iic ⊥ =
        ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      by_cases hw : 0 ≤ w
      · rw [posExtend_of_nonneg _ hw]; exact EReal.bot_lt_coe _
      · rw [posExtend_of_neg _ (not_le.mp hw)]; exact bot_lt_top
    rw [heq]; exact isClosed_empty
  | top => simp
  | coe r =>
    have heq : (fun w ↦ posExtend (fun x : ℝ ↦ (((x - 1) ^ 2 : ℝ) : EReal)) w) ⁻¹'
        Set.Iic (r : EReal) = Set.Ici (0 : ℝ) ∩ {w : ℝ | (w - 1) ^ 2 ≤ r} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_ofPred_eq]
      by_cases hw : 0 ≤ w
      · rw [posExtend_of_nonneg _ hw, EReal.coe_le_coe_iff]; simp [hw]
      · rw [posExtend_of_neg _ (not_le.mp hw)]; simp [hw, EReal.coe_ne_top]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_le ((continuous_id.sub continuous_const).pow 2)
      continuous_const)

/-- Concrete non-vacuity and strong-duality witness for Pearson $\chi^2$ divergence
`φ w = ((w - 1) ^ 2 : EReal)` on `Fin 2` with uniform nominal distribution `binaryPrior (1 / 2)`,
radius `δ = 1 / 4`, and loss vector `![0, 1]`, attaining primal and dual value `3 / 4`. -/
theorem pearsonChiSq_strong_duality_witness :
    let φ : ℝ → EReal := fun w ↦ (((w - 1) ^ 2 : ℝ) : EReal)
    let q : Fin 2 → ℝ := ProbabilityTheory.binaryPrior (1 / 2)
    let u : Fin 2 → ℝ := ![0, 1]
    (⨆ p ∈ phiDivAmbiguityBall φ q (1 / 4), ((∑ j, p j * u j : ℝ) : EReal)) =
        ((3 / 4 : ℝ) : EReal) ∧
      (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj φ q (1 / 4) u lam xi) =
        ((3 / 4 : ℝ) : EReal) := by
  intro φ q u
  have hq_prob : ProbabilityTheory.IsProbDist q :=
    ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hq_pos : ∀ j : Fin 2, 0 < q j := fun j ↦ by
    fin_cases j <;> simp [q]; norm_num
  have hφ1 : φ 1 = 0 := show (((1 - 1 : ℝ) ^ 2 : ℝ) : EReal) = 0 from by norm_num
  have hstrong := iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj (φ := φ)
    hφ1 (fun w _ ↦ EReal.coe_nonneg.mpr (sq_nonneg _))
    convex_epigraph_pearsonChiSq lowerSemicontinuous_posExtend_pearsonChiSq
    ⟨0, le_rfl, zero_lt_one, EReal.coe_ne_top _⟩ ⟨2, one_lt_two, EReal.coe_ne_top _⟩
    hq_prob hq_pos (by norm_num : (0 : ℝ) < 1 / 4) u
  let pStar : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hpStar_prob : ProbabilityTheory.IsProbDist pStar := by
    refine ⟨fun j ↦ ?_, by simp [pStar, Fin.sum_univ_two]; norm_num⟩
    fin_cases j <;> norm_num [pStar]
  have hpStar_mem : pStar ∈ phiDivAmbiguityBall φ q (1 / 4) := by
    refine ⟨hpStar_prob, ?_⟩
    rw [discretePhiDiv_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, pStar, q,
      ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one, φ]
    norm_num [← EReal.coe_add, ← EReal.coe_mul]
  have hprimal_ge : ((3 / 4 : ℝ) : EReal) ≤
      ⨆ p ∈ phiDivAmbiguityBall φ q (1 / 4), ((∑ j, p j * u j : ℝ) : EReal) := by
    have hval : ((∑ j, pStar j * u j : ℝ) : EReal) = ((3 / 4 : ℝ) : EReal) := by
      simp [pStar, u, Fin.sum_univ_two]
    exact hval ▸ le_iSup₂
      (f := fun p (_ : p ∈ phiDivAmbiguityBall φ q (1 / 4)) ↦ ((∑ j, p j * u j : ℝ) : EReal))
      pStar hpStar_mem
  have hdual_le : (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj φ q (1 / 4) u lam xi) ≤
      ((3 / 4 : ℝ) : EReal) := by
    refine (iInf₂_le (1 / 2 : ℝ) (by norm_num)).trans
      ((iInf_le (fun xi ↦ phiDivDualObj φ q (1 / 4) u (1 / 2) xi) (1 / 2)).trans ?_)
    rw [phiDivDualObj_apply]
    have hpersp_le : ∀ c r : ℝ, (∀ s : ℝ, s * c - (1 / 2 : ℝ) * (s - 1) ^ 2 ≤ r) →
        posPerspConjugate φ (1 / 2) c ≤ (r : EReal) := fun c r hr ↦
      posPerspConjugate_le_iff.mpr fun s _ _ ↦ by
        have hval : (φ s).toReal = (s - 1) ^ 2 := EReal.toReal_coe ((s - 1) ^ 2)
        rw [hval]; exact EReal.coe_le_coe_iff.mpr (hr s)
    have hpersp0 := hpersp_le (u 0 - 1 / 2) (-3 / 8) fun s ↦ by
      have hu0 : u 0 = 0 := rfl; rw [hu0]; nlinarith [sq_nonneg (s - 1 / 2)]
    have hpersp1 := hpersp_le (u 1 - 1 / 2) (5 / 8) fun s ↦ by
      have hu1 : u 1 = 1 := rfl; rw [hu1]; nlinarith [sq_nonneg (s - 3 / 2)]
    rw [Fin.sum_univ_two]
    have h0 : (q 0 : EReal) * posPerspConjugate φ (1 / 2) (u 0 - 1 / 2) ≤
        ((-3 / 16 : ℝ) : EReal) :=
      (mul_le_mul_of_nonneg_left hpersp0 (EReal.coe_nonneg.mpr (hq_pos 0).le)).trans_eq
        (by simp only [q, ProbabilityTheory.binaryPrior_zero]; norm_num [← EReal.coe_mul])
    have h1 : (q 1 : EReal) * posPerspConjugate φ (1 / 2) (u 1 - 1 / 2) ≤
        ((5 / 16 : ℝ) : EReal) :=
      (mul_le_mul_of_nonneg_left hpersp1 (EReal.coe_nonneg.mpr (hq_pos 1).le)).trans_eq
        (by simp only [q, ProbabilityTheory.binaryPrior_one]; norm_num [← EReal.coe_mul])
    exact (add_le_add le_rfl ((add_le_add h0 h1).trans_eq (by rw [← EReal.coe_add]))).trans_eq
      (by rw [← EReal.coe_add]; norm_num)
  have hprimal_eq : (⨆ p ∈ phiDivAmbiguityBall φ q (1 / 4), ((∑ j, p j * u j : ℝ) : EReal)) =
      ((3 / 4 : ℝ) : EReal) :=
    le_antisymm (hstrong ▸ hdual_le) hprimal_ge
  exact ⟨hprimal_eq, hstrong.symm.trans hprimal_eq⟩

end Witness

end Optimization

end
