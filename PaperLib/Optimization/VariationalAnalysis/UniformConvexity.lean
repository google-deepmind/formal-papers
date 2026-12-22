module

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Uniform Monotonicity, Uniform Firm Nonexpansiveness, Uniform Convexity, and Uniform Smoothness

Moduli, scalar Young–Fenchel conjugation, uniform monotonicity, uniform firm nonexpansiveness,
resolvent bridges, gauges of uniform convexity/smoothness, quadratic growth, and pure-proofs under
standard Lean axioms
of Zălinescu's duality and subdifferential equivalences on real inner product and Hilbert spaces.

## Main declarations

- Moduli & scalar conjugation: `IsModulus`, `IsIncreasingModulus`, `scalarConj`,
  `le_add_scalarConj`, `fenchelConjugate_even_eq_scalarConj`, `scalarConj_scalarConj_le`,
  `isIncreasingModulus_scalarConj_of_tendsto`, `tendsto_scalarConj_div_zero_of_quad_lower`.
- Operators & resolvent bridge: `IsMonotoneWithModulus`, `IsUniformlyMonotone`,
  `IsFirmlyNonexpansiveWithModulus`, `IsUniformlyFirmlyNonexpansive`,
  `isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent`,
  `isUniformlyMonotone_iff_isUniformlyFirmlyNonexpansive_resolvent`.
- Convexity, smoothness, gauges & duality: `IsUniformlyConvexWith`, `IsUniformlyConvex`,
  `uniformConvexityGauge`, `IsUniformlySmoothWith`, `IsUniformlySmooth`, `uniformSmoothnessGauge`,
  `quad_lower_bound_uniformConvexityGauge`,
  `isIncreasingModulus_scalarBiconj_uniformConvexityGauge`,
  `ne_top_of_isUniformlySmooth`, `isUniformlySmoothWith_fenchelConjugate_of_isUniformlyConvexWith`,
  `isUniformlyConvexWith_fenchelConjugate_of_isUniformlySmoothWith`,
  `isUniformlyConvex_iff_isUniformlySmooth_fenchelConjugate`,
  `isUniformlyConvex_iff_isUniformlyMonotone_subdifferential`, plus nontrivial witnesses.
-/

@[expose] public section

open Filter Set Topology
open MonotoneOperator (IsMaximalMonotone IsSetMonotone IsSetStronglyMonotone opSmul ofFun resolvent)
open TauCeti (fenchelConjugate subdifferential moreauYosida)
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private `EReal`/`ENNReal` Arithmetic Helpers -/
section Helpers
private lemma ereal_coe_add_le_coe_add {r : ℝ} {a b : EReal}
    (h : (r : EReal) + a ≤ (r : EReal) + b) : a ≤ b := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add, EReal.add_top_of_ne_bot, EReal.add_bot]
private lemma le_sub_coe_iff {a b : EReal} {r : ℝ} : a ≤ b - (r : EReal) ↔ a + (r : EReal) ≤ b :=
  EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r))
private lemma coe_ofReal_mul {c : ℝ} (hc : 0 ≤ c) (a : ℝ≥0∞) :
    ((ENNReal.ofReal c * a : ℝ≥0∞) : EReal) = (c : EReal) * (a : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]
private lemma div_ofReal_le_iff {c : ℝ} (hc : 0 < c) {a b : ℝ≥0∞} :
    a / ENNReal.ofReal c ≤ b ↔ a ≤ ENNReal.ofReal c * b := by
  rw [ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.mpr hc).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]
private lemma le_div_ofReal_iff {c : ℝ} (hc : 0 < c) {a b : ℝ≥0∞} :
    a ≤ b / ENNReal.ofReal c ↔ ENNReal.ofReal c * a ≤ b := by
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hc).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]
private lemma ereal_coe_mul_ennreal_ne_top (c : ℝ) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (c : EReal) * (a : EReal) ≠ ⊤ := by
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_mul]; exact EReal.coe_ne_top _
private lemma ennreal_mul_div_cancel_left {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    a * b / a = b := by rw [mul_comm, ENNReal.mul_div_cancel_right ha0 hat]
private lemma ereal_coe_mul_ennreal_toENNReal {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ((c : EReal) * (a : EReal)).toENNReal = ENNReal.ofReal c * a := by
  conv_lhs => rw [← coe_ofReal_mul hc.le, EReal.toENNReal_coe]
private lemma real_coe_weighted_eq {H : Type*} {f : H → EReal} (hbot : ∀ z, f z ≠ ⊥)
    {x y : H} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) (lam : ℝ) :
    ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y =
      (((1 - lam) * (f x).toReal + lam * (f y).toReal : ℝ) : EReal) := by
  conv_lhs => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hy (hbot y)]
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
private lemma ereal_coe_mul_le_div {c : ℝ} (hc : 0 < c) {a b : EReal} (h : (c : EReal) * a ≤ b) :
    a ≤ ((c⁻¹ : ℝ) : EReal) * b := by
  have h1 := (EReal.coe_mul_le_coe_mul_iff (inv_pos.mpr hc) _ _).mpr h
  rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul] at h1
private lemma ereal_le_of_le_inv_mul {c : ℝ} (hc : 0 < c) {a b : EReal}
    (h : a ≤ ((c⁻¹ : ℝ) : EReal) * b) : (c : EReal) * a ≤ b := by
  have h1 := (EReal.coe_mul_le_coe_mul_iff hc _ _).mpr h
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h1
private lemma le_weighted_of_top {H : Type*} {f : H → EReal} {x y : H} {lam : ℝ} {lhs : EReal}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hbot : ∀ z, f z ≠ ⊥) (htop : f x = ⊤ ∨ f y = ⊤) :
    lhs ≤ ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y :=
  (EReal.coe_mul_add_coe_mul_eq_top (sub_pos.mpr hlam.2) hlam.1 (hbot x) (hbot y) htop) ▸ le_top
private lemma ne_top_left_of_add_mul_le_coe {a : EReal} {c : ℝ} {b : ℝ≥0∞} {r : ℝ} (hc : 0 ≤ c)
    (h : a + (c : EReal) * (b : EReal) ≤ (r : EReal)) : a ≠ ⊤ := fun ht ↦ by
  have hnb : (c : EReal) * (b : EReal) ≠ ⊥ := ((EReal.mul_nonneg (EReal.coe_nonneg.mpr hc)
    (EReal.coe_ennreal_nonneg b)).trans_lt' EReal.bot_lt_zero).ne'
  rw [ht, EReal.top_add_of_ne_bot hnb] at h; exact EReal.coe_ne_top r (top_le_iff.mp h)
private lemma ne_top_right_of_add_mul_le_coe {a : EReal} {c : ℝ} {b : ℝ≥0∞} {r : ℝ} (ha : a ≠ ⊥)
    (hc : 0 < c) (h : a + (c : EReal) * (b : EReal) ≤ (r : EReal)) : b ≠ ⊤ := fun ht ↦ by
  rw [ht, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hc, EReal.add_top_of_ne_bot ha] at h
  exact EReal.coe_ne_top r (top_le_iff.mp h)
private lemma toReal_add_mul_le {a : EReal} {c r : ℝ} {b : ℝ≥0∞} (ha : a ≠ ⊤) (hab : a ≠ ⊥)
    (hb : b ≠ ⊤) : a + (c : EReal) * (b : EReal) ≤ (r : EReal) ↔ a.toReal + c * b.toReal ≤ r := by
  conv_lhs => rw [← EReal.coe_toReal ha hab, ← EReal.coe_ennreal_toReal hb]
  rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
private lemma ereal_coe_add_ne_bot {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) (r : ℝ) :
    a + (r : EReal) ≠ ⊥ := by
  rw [← EReal.coe_toReal ht hb, ← EReal.coe_add]; exact EReal.coe_ne_bot _
private lemma seg_ne_top_of_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) {x y : H}
    (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : f ((1 - s) • x + s • y) ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (TauCeti.le_coe_of_convex_epigraph hconv hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
end Helpers

/-! ### Moduli and Scalar Young–Fenchel Conjugation -/
section Moduli
/-- $\phi : \mathbb{R} \to [0, \infty]$ is a *modulus* if $\phi(0) = 0$ and $\phi(t) > 0$
for $t > 0$. -/
def IsModulus (φ : ℝ → ℝ≥0∞) : Prop := φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t
theorem isModulus_def (φ : ℝ → ℝ≥0∞) : IsModulus φ = (φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t) := rfl
@[simp, grind =] theorem isModulus_iff {φ : ℝ → ℝ≥0∞} :
    IsModulus φ ↔ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t := Iff.rfl
theorem IsModulus.eq_zero_iff {φ : ℝ → ℝ≥0∞} (hφ : IsModulus φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t = 0 ↔ t = 0 :=
  ⟨fun h ↦ le_antisymm (not_lt.mp fun hp ↦ (hφ.2 t hp).ne' h) ht, fun h ↦ h ▸ hφ.1⟩
/-- Scaling a modulus by a nonzero constant preserves `IsModulus`. -/
theorem IsModulus.const_mul {φ : ℝ → ℝ≥0∞} (hφ : IsModulus φ) {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    IsModulus (fun t ↦ c * φ t) := ⟨by simp [hφ.1], fun t ht ↦ ENNReal.mul_pos hc0 (hφ.2 t ht).ne'⟩
/-- Composing a modulus with positive scaling $t \mapsto t / c$ preserves `IsModulus`. -/
theorem IsModulus.comp_div {φ : ℝ → ℝ≥0∞} (hφ : IsModulus φ) {c : ℝ} (hc : 0 < c) :
    IsModulus (fun t ↦ φ (t / c)) := ⟨by simp [hφ.1], fun t ht ↦ hφ.2 (t / c) (div_pos ht hc)⟩
/-- $\phi : \mathbb{R} \to [0, \infty]$ is an *increasing modulus* if it is a modulus and
nondecreasing on $[0, \infty)$. -/
def IsIncreasingModulus (φ : ℝ → ℝ≥0∞) : Prop := IsModulus φ ∧ MonotoneOn φ (Ici 0)
theorem isIncreasingModulus_def (φ : ℝ → ℝ≥0∞) :
    IsIncreasingModulus φ = (IsModulus φ ∧ MonotoneOn φ (Ici 0)) := rfl
@[simp, grind =] theorem isIncreasingModulus_iff {φ : ℝ → ℝ≥0∞} :
    IsIncreasingModulus φ ↔ IsModulus φ ∧ MonotoneOn φ (Ici 0) := Iff.rfl
theorem IsIncreasingModulus.const_mul {φ : ℝ → ℝ≥0∞} (hφ : IsIncreasingModulus φ) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) : IsIncreasingModulus (fun t ↦ c * φ t) :=
  ⟨hφ.1.const_mul hc0, fun _ ha _ hb hab ↦ mul_le_mul_right (hφ.2 ha hb hab) c⟩
/-- The scalar Young–Fenchel conjugate $\phi^*(s) = \sup_{t \ge 0} \max(0, s t - \phi(t))$. -/
noncomputable def scalarConj (φ : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t), EReal.toENNReal (((s * t : ℝ) : EReal) - (φ t : EReal))
theorem scalarConj_def (φ : ℝ → ℝ≥0∞) (s : ℝ) : scalarConj φ s =
    ⨆ (t : ℝ) (_ : 0 ≤ t), EReal.toENNReal (((s * t : ℝ) : EReal) - (φ t : EReal)) := rfl
@[simp, grind =] theorem scalarConj_zero (φ : ℝ → ℝ≥0∞) : scalarConj φ 0 = 0 :=
  le_antisymm (iSup₂_le fun _ _ ↦ by simp) bot_le
theorem le_scalarConj (φ : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    EReal.toENNReal (((s * t : ℝ) : EReal) - (φ t : EReal)) ≤ scalarConj φ s :=
  le_iSup₂ (f := fun t (_ : 0 ≤ t) ↦ EReal.toENNReal (((s * t : ℝ) : EReal) - (φ t : EReal))) t ht
theorem scalarConj_le_iff {φ : ℝ → ℝ≥0∞} {s : ℝ} {a : ℝ≥0∞} :
    scalarConj φ s ≤ a ↔
      ∀ t : ℝ, 0 ≤ t → EReal.toENNReal (((s * t : ℝ) : EReal) - (φ t : EReal)) ≤ a := iSup₂_le_iff
/-- The scalar conjugate is antitone in $\phi$ on $[0, \infty)$. -/
theorem scalarConj_anti {φ₁ φ₂ : ℝ → ℝ≥0∞} (h : ∀ t : ℝ, 0 ≤ t → φ₁ t ≤ φ₂ t) (s : ℝ) :
    scalarConj φ₂ s ≤ scalarConj φ₁ s :=
  scalarConj_le_iff.mpr fun t ht ↦ (EReal.toENNReal_le_toENNReal <| EReal.sub_le_sub le_rfl
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h t ht))).trans (le_scalarConj φ₁ ht s)
/-- The scalar conjugate `scalarConj φ` is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_scalarConj (φ : ℝ → ℝ≥0∞) : MonotoneOn (scalarConj φ) (Ici 0) :=
  fun _ _ _ _ hs ↦ scalarConj_le_iff.mpr fun _ ht ↦ (EReal.toENNReal_le_toENNReal <|
    EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hs ht)) le_rfl).trans
    (le_scalarConj φ ht _)
/-- Scalar Young inequality: $(s t : \overline{\mathbb{R}}) \le \phi(t) + \phi^*(s)$. -/
theorem le_add_scalarConj (φ : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ((s * t : ℝ) : EReal) ≤ (φ t : EReal) + (scalarConj φ s : EReal) := by
  rcases eq_or_ne (φ t) ⊤ with htop | hfin
  · rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top
  · rw [add_comm]; refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ennreal_ne_bot _))
      (.inl (EReal.coe_ennreal_eq_top_iff.not.mpr hfin))).mp ?_
    rcases le_or_gt (((s * t : ℝ) : EReal) - (φ t : EReal)) 0 with hn | hp
    · exact hn.trans (EReal.coe_ennreal_nonneg _)
    · rw [← EReal.coe_toENNReal hp.le]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_scalarConj φ ht s)
/-- Scalar biconjugate inequality: `scalarConj (scalarConj φ) t ≤ φ t` for $t \ge 0$. -/
theorem scalarConj_scalarConj_le (φ : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    scalarConj (scalarConj φ) t ≤ φ t := scalarConj_le_iff.mpr fun s _ ↦ by
  rcases eq_or_ne (scalarConj φ s) ⊤ with htop | hfin
  · rw [htop, EReal.coe_ennreal_top, EReal.sub_top]; simp
  · refine (EReal.toENNReal_le_toENNReal ?_).trans_eq EReal.toENNReal_coe; rw [mul_comm]
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ennreal_ne_bot _))
      (.inl (EReal.coe_ennreal_eq_top_iff.not.mpr hfin))).mpr (le_add_scalarConj φ ht s)
/-- The 1D Fenchel conjugate of $t \mapsto \phi(|t|)$ equals $s \mapsto \phi^*(|s|)$ when
$\phi(0) = 0$. -/
theorem fenchelConjugate_even_eq_scalarConj {φ : ℝ → ℝ≥0∞} (h0 : φ 0 = 0) (s : ℝ) :
    fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ (φ |t| : EReal)) s = (scalarConj φ |s| : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun t ↦ ?_) ?_
  · rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hts : t * s ≤ |s| * |t| := by rw [mul_comm |s| |t|, ← abs_mul]; exact le_abs_self _
    refine (EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr hts) le_rfl).trans ?_
    rcases le_or_gt (((|s| * |t| : ℝ) : EReal) - (φ |t| : EReal)) 0 with hn | hp
    · exact hn.trans (EReal.coe_ennreal_nonneg _)
    · rw [← EReal.coe_toENNReal hp.le]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_scalarConj φ (abs_nonneg t) |s|)
  · have hnn : (0 : EReal) ≤ fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ (φ |t| : EReal)) s := by
      simpa [h0] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ (φ |t| : EReal)) 0 s
    rw [← EReal.coe_toENNReal hnn, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine scalarConj_le_iff.mpr fun t ht ↦ ?_
    let t' : ℝ := if 0 ≤ s then t else -t
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun u : ℝ ↦ (φ |u| : EReal)) t' s
    have habs : |t'| = t := by dsimp only [t']; split_ifs <;> simp [abs_of_nonneg ht]
    have hmul : s * t' = |s| * t := by
      dsimp only [t']; split_ifs with hs; · rw [abs_of_nonneg hs]
      · rw [abs_of_neg (lt_of_not_ge hs)]; ring
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, habs, hmul] at hsub
    exact EReal.toENNReal_le_toENNReal hsub
/-- When $\phi(0) = 0$, $s \mapsto \phi^*(|s|)$ has convex real epigraph. -/
theorem convex_epigraph_scalarConj_abs {φ : ℝ → ℝ≥0∞} (h0 : φ 0 = 0) :
    Convex ℝ {p : ℝ × ℝ | (scalarConj φ |p.1| : EReal) ≤ p.2} := by
  convert TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ (φ |t| : EReal))
    using 1; ext p; simp [fenchelConjugate_even_eq_scalarConj h0]
/-- When $\phi(0) = 0$, $s \mapsto \phi^*(|s|)$ is lower semicontinuous. -/
theorem lowerSemicontinuous_scalarConj_abs {φ : ℝ → ℝ≥0∞} (h0 : φ 0 = 0) :
    LowerSemicontinuous (fun s : ℝ ↦ (scalarConj φ |s| : EReal)) := by
  simpa only [funext (fenchelConjugate_even_eq_scalarConj h0)] using
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun t : ℝ ↦ (φ |t| : EReal))
/-- If $\psi(t) / t \to 0$ as $t \to 0^+$, then $\psi^*$ is an increasing modulus. -/
theorem isIncreasingModulus_scalarConj_of_tendsto {ψ : ℝ → ℝ≥0∞}
    (hlim : Tendsto (fun t : ℝ ↦ ψ t / ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0)) :
    IsIncreasingModulus (scalarConj ψ) := by
  refine ⟨⟨scalarConj_zero ψ, fun s hs ↦ ?_⟩, monotoneOn_scalarConj ψ⟩
  have hself : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_lt⟩ :=
    (hself.and (hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hs))))).exists
  have hψ_lt : ψ t < ENNReal.ofReal (s / 2 * t) := by
    rwa [ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr ht_pos).ne')
      (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (half_pos hs).le] at ht_lt
  have hψ_real : (ψ t).toReal < s / 2 * t :=
    (ENNReal.toReal_ofReal (mul_nonneg (half_pos hs).le ht_pos.le)) ▸
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hψ_lt
  refine (ENNReal.ofReal_pos.mpr (by linarith [mul_pos hs ht_pos] :
    0 < s * t - (ψ t).toReal)).trans_le <| (show (((s * t : ℝ) : EReal) - (ψ t : EReal)).toENNReal =
      ENNReal.ofReal (s * t - (ψ t).toReal) by rw [← EReal.coe_ennreal_toReal hψ_lt.ne_top,
        ← EReal.coe_sub, EReal.real_coe_toENNReal]) ▸ le_scalarConj ψ ht_pos.le s
/-- If $\phi$ has a quadratic lower bound on every ray $[\varepsilon, \infty)$ ($\varepsilon > 0$),
then $\phi^*(s) / s \to 0$ as $s \to 0^+$. -/
theorem tendsto_scalarConj_div_zero_of_quad_lower {φ : ℝ → ℝ≥0∞}
    (hquad : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, ε ≤ t → ENNReal.ofReal (c * t ^ 2) ≤ φ t) :
    Tendsto (fun s : ℝ ↦ scalarConj φ s / ENNReal.ofReal s) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  by_cases hδ_top : δ = ⊤; · exact Eventually.of_forall fun _ ↦ hδ_top ▸ le_top
  set ε : ℝ := min 1 (δ.toReal / 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hδ.ne' hδ_top))
  obtain ⟨c, hc_pos, hc⟩ := hquad ε hε_pos
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 4 * c * ε)] with s ⟨hs_pos, hs_lt⟩
  have hsc_le : scalarConj φ s ≤ ENNReal.ofReal (s * ε) := scalarConj_le_iff.mpr fun t ht ↦ by
    by_cases hte : t ≤ ε
    · refine (EReal.toENNReal_le_toENNReal <|
        (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans <| by
          simpa using EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hte hs_pos.le)).trans_eq
        (EReal.real_coe_toENNReal _)
    · push Not at hte
      refine (EReal.toENNReal_le_toENNReal <| (EReal.sub_le_sub le_rfl
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hc t hte.le))).trans ?_).trans_eq
        (EReal.real_coe_toENNReal _)
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity : 0 ≤ c * t ^ 2),
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have : s ^ 2 / (4 * c) - (s * t - c * t ^ 2) = c * (t - s / (2 * c)) ^ 2 := by
        field_simp [hc_pos.ne']; ring
      have : s ^ 2 / (4 * c) ≤ s * ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      linarith [show 0 ≤ c * (t - s / (2 * c)) ^ 2 by positivity]
  refine (ENNReal.div_le_div_right hsc_le _).trans <| ?_
  rw [ENNReal.ofReal_mul hs_pos.le,
    ennreal_mul_div_cancel_left (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by
    linarith [ENNReal.toReal_pos hδ.ne' hδ_top]))).trans_eq (ENNReal.ofReal_toReal hδ_top)
end Moduli

/-! ### Uniform Monotonicity, Uniform Firm Nonexpansiveness, and the Resolvent Bridge -/
section UniformMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- $A : H \to \mathcal{P}(H)$ is *monotone with modulus $\phi$* if
$\phi(\|x - y\|) \le \langle x - y, u - v \rangle$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsMonotoneWithModulus (φ : ℝ → ℝ≥0∞) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → (φ ‖x - y‖ : EReal) ≤ (⟪x - y, u - v⟫_ℝ : EReal)
theorem isMonotoneWithModulus_def (φ : ℝ → ℝ≥0∞) (A : H → Set H) : IsMonotoneWithModulus φ A =
    (∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → (φ ‖x - y‖ : EReal) ≤ (⟪x - y, u - v⟫_ℝ : EReal)) := rfl
@[simp, grind =] theorem isMonotoneWithModulus_iff {φ : ℝ → ℝ≥0∞} {A : H → Set H} :
    IsMonotoneWithModulus φ A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y →
      (φ ‖x - y‖ : EReal) ≤ (⟪x - y, u - v⟫_ℝ : EReal) := Iff.rfl
/-- Every operator monotone with a modulus is set-monotone. -/
theorem IsMonotoneWithModulus.isSetMonotone {φ : ℝ → ℝ≥0∞} {A : H → Set H}
    (hA : IsMonotoneWithModulus φ A) : IsSetMonotone A :=
  fun _ _ _ _ hu hv ↦ EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans (hA hu hv))
theorem isMonotoneWithModulus_zero_iff {A : H → Set H} :
    IsMonotoneWithModulus 0 A ↔ IsSetMonotone A := by
  simp only [isMonotoneWithModulus_iff, Pi.zero_apply, EReal.coe_ennreal_zero, EReal.coe_nonneg,
    MonotoneOperator.isSetMonotone_iff]
theorem IsMonotoneWithModulus.mono {φ₁ φ₂ : ℝ → ℝ≥0∞} {A : H → Set H}
    (hle : ∀ t : ℝ, 0 ≤ t → φ₁ t ≤ φ₂ t) (hA : IsMonotoneWithModulus φ₂ A) :
    IsMonotoneWithModulus φ₁ A := fun _ _ _ _ hu hv ↦
  (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hle _ (norm_nonneg _))).trans (hA hu hv)
/-- If $A$ has nonempty graph and is monotone with modulus $\phi$, then $\phi(0) = 0$. -/
theorem IsMonotoneWithModulus.map_zero_of_nonempty {φ : ℝ → ℝ≥0∞} {A : H → Set H}
    (hA : IsMonotoneWithModulus φ A) (hne : (MonotoneOperator.graph A).Nonempty) : φ 0 = 0 := by
  obtain ⟨⟨_, _⟩, hu⟩ := hne; have h := hA hu hu
  simp only [sub_self, norm_zero, inner_zero_left, EReal.coe_zero] at h
  exact le_antisymm (EReal.coe_ennreal_le_coe_ennreal_iff.mp (by simpa using h)) bot_le
/-- Monotonicity with quadratic modulus $t \mapsto \varepsilon t^2$ coincides with strong
monotonicity `MonotoneOperator.IsSetStronglyMonotone`. -/
theorem isMonotoneWithModulus_quad_iff {ε : ℝ} (hε : 0 ≤ ε) {A : H → Set H} :
    IsMonotoneWithModulus (fun t ↦ ENNReal.ofReal (ε * t ^ 2)) A ↔ IsSetStronglyMonotone ε A := by
  simp only [isMonotoneWithModulus_iff, MonotoneOperator.isSetStronglyMonotone_iff]
  refine forall₄_congr fun _ _ _ _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hε (sq_nonneg _)), EReal.coe_le_coe_iff]
/-- $\gamma A$ ($\gamma > 0$) has modulus $\gamma \phi$ iff $A$ has modulus $\phi$. -/
theorem isMonotoneWithModulus_opSmul_iff {γ : ℝ} (hγ : 0 < γ) {φ : ℝ → ℝ≥0∞} {A : H → Set H} :
    IsMonotoneWithModulus (fun t ↦ ENNReal.ofReal γ * φ t) (opSmul γ A) ↔
      IsMonotoneWithModulus φ A :=
  ⟨fun h x y u v hu hv ↦ by
     have hsm := h (show γ • u ∈ opSmul γ A x from ⟨u, hu, rfl⟩) ⟨v, hv, rfl⟩
     rw [← smul_sub, real_inner_smul_right, EReal.coe_mul, coe_ofReal_mul hγ.le] at hsm
     exact (EReal.coe_mul_le_coe_mul_iff hγ _ _).mp hsm,
   fun h _ _ _ _ hu hv ↦ by
     obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv
     rw [← smul_sub, real_inner_smul_right, EReal.coe_mul, coe_ofReal_mul hγ.le]
     exact (EReal.coe_mul_le_coe_mul_iff hγ _ _).mpr (h hu hv)⟩
/-- $A : H \to \mathcal{P}(H)$ is *uniformly monotone* if monotone with some modulus $\phi$. -/
def IsUniformlyMonotone (A : H → Set H) : Prop :=
  ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsMonotoneWithModulus φ A
theorem isUniformlyMonotone_def (A : H → Set H) :
    IsUniformlyMonotone A = (∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsMonotoneWithModulus φ A) := rfl
@[simp, grind =] theorem isUniformlyMonotone_iff {A : H → Set H} :
    IsUniformlyMonotone A ↔ ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsMonotoneWithModulus φ A := Iff.rfl
theorem IsUniformlyMonotone.isSetMonotone {A : H → Set H} (hA : IsUniformlyMonotone A) :
    IsSetMonotone A := let ⟨_, _, h⟩ := hA; h.isSetMonotone
/-- Every uniformly monotone operator is strictly monotone. -/
theorem IsUniformlyMonotone.pos_inner {A : H → Set H} (hA : IsUniformlyMonotone A)
    {x y u v : H} (hu : u ∈ A x) (hv : v ∈ A y) (hxy : x ≠ y) : 0 < ⟪x - y, u - v⟫_ℝ :=
  let ⟨_, hφ, hmono⟩ := hA; EReal.coe_pos.mp <| (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr
    (hφ.2 _ (norm_sub_pos_iff.mpr hxy))).trans_le (hmono hu hv)
/-- Positive scaling preserves and reflects uniform monotonicity. -/
theorem isUniformlyMonotone_opSmul_iff {γ : ℝ} (hγ : 0 < γ) {A : H → Set H} :
    IsUniformlyMonotone (opSmul γ A) ↔ IsUniformlyMonotone A := by
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  refine ⟨fun ⟨φ, hφ, hmono⟩ ↦ ⟨fun t ↦ (ENNReal.ofReal γ)⁻¹ * φ t,
      hφ.const_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top), ?_⟩,
    fun ⟨φ, hφ, hmono⟩ ↦ ⟨fun t ↦ ENNReal.ofReal γ * φ t, hφ.const_mul hγ0,
      (isMonotoneWithModulus_opSmul_iff hγ).mpr hmono⟩⟩
  rw [← isMonotoneWithModulus_opSmul_iff hγ]; exact hmono.mono fun _ _ ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hγ0 ENNReal.ofReal_ne_top, one_mul]
/-- $T : H \to H$ is *firmly nonexpansive with modulus $\phi$* if
$\|Tx - Ty\|^2 + \phi(\|Tx - Ty\|) \le \langle Tx - Ty, x - y \rangle$ for all $x, y \in H$. -/
def IsFirmlyNonexpansiveWithModulus (φ : ℝ → ℝ≥0∞) (T : H → H) : Prop :=
  ∀ x y : H, ((‖T x - T y‖ ^ 2 : ℝ) : EReal) + (φ ‖T x - T y‖ : EReal) ≤
    (⟪T x - T y, x - y⟫_ℝ : EReal)
theorem isFirmlyNonexpansiveWithModulus_def (φ : ℝ → ℝ≥0∞) (T : H → H) :
    IsFirmlyNonexpansiveWithModulus φ T = (∀ x y : H, ((‖T x - T y‖ ^ 2 : ℝ) : EReal) +
      (φ ‖T x - T y‖ : EReal) ≤ (⟪T x - T y, x - y⟫_ℝ : EReal)) := rfl
@[simp, grind =] theorem isFirmlyNonexpansiveWithModulus_iff {φ : ℝ → ℝ≥0∞} {T : H → H} :
    IsFirmlyNonexpansiveWithModulus φ T ↔ ∀ x y : H, ((‖T x - T y‖ ^ 2 : ℝ) : EReal) +
      (φ ‖T x - T y‖ : EReal) ≤ (⟪T x - T y, x - y⟫_ℝ : EReal) := Iff.rfl
/-- Every map firmly nonexpansive with a modulus is firmly nonexpansive. -/
theorem IsFirmlyNonexpansiveWithModulus.isFirmlyNonexpansive {φ : ℝ → ℝ≥0∞} {T : H → H}
    (hT : IsFirmlyNonexpansiveWithModulus φ T) : IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  exact fun x y ↦ by simpa only [one_mul, EReal.coe_le_coe_iff] using
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg (φ ‖T x - T y‖))).trans (hT x y)
theorem isFirmlyNonexpansiveWithModulus_zero_iff {T : H → H} :
    IsFirmlyNonexpansiveWithModulus 0 T ↔ IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff,
    isFirmlyNonexpansiveWithModulus_iff]
  simp only [Pi.zero_apply, EReal.coe_ennreal_zero, add_zero, one_mul, EReal.coe_le_coe_iff]
theorem IsFirmlyNonexpansiveWithModulus.mono {φ₁ φ₂ : ℝ → ℝ≥0∞} {T : H → H}
    (hle : ∀ t : ℝ, 0 ≤ t → φ₁ t ≤ φ₂ t) (hT : IsFirmlyNonexpansiveWithModulus φ₂ T) :
    IsFirmlyNonexpansiveWithModulus φ₁ T := fun x y ↦
  (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hle _ (norm_nonneg _))) _).trans
    (hT x y)
/-- On a nonempty space, `IsFirmlyNonexpansiveWithModulus φ T` forces $\phi(0) = 0$. -/
theorem IsFirmlyNonexpansiveWithModulus.map_zero [Nonempty H] {φ : ℝ → ℝ≥0∞} {T : H → H}
    (hT : IsFirmlyNonexpansiveWithModulus φ T) : φ 0 = 0 := by
  obtain ⟨x⟩ := ‹Nonempty H›; have h := hT x x
  simp only [sub_self, norm_zero, sq, mul_zero, EReal.coe_zero, zero_add, inner_zero_left] at h
  exact le_antisymm (EReal.coe_ennreal_le_coe_ennreal_iff.mp (by simpa using h)) bot_le
/-- $T : H \to H$ is *uniformly firmly nonexpansive* if firmly nonexpansive with some modulus. -/
def IsUniformlyFirmlyNonexpansive (T : H → H) : Prop :=
  ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsFirmlyNonexpansiveWithModulus φ T
theorem isUniformlyFirmlyNonexpansive_def (T : H → H) : IsUniformlyFirmlyNonexpansive T =
    (∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsFirmlyNonexpansiveWithModulus φ T) := rfl
@[simp, grind =] theorem isUniformlyFirmlyNonexpansive_iff {T : H → H} :
    IsUniformlyFirmlyNonexpansive T ↔
      ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsFirmlyNonexpansiveWithModulus φ T := Iff.rfl
theorem IsUniformlyFirmlyNonexpansive.isFirmlyNonexpansive {T : H → H}
    (hT : IsUniformlyFirmlyNonexpansive T) : IsFirmlyNonexpansive T :=
  let ⟨_, _, hf⟩ := hT; hf.isFirmlyNonexpansive
/-- **Resolvent modulus bridge**: for maximally monotone $A$ and $\gamma > 0$, $A$ is monotone with
modulus $\phi$ iff $J_{\gamma A}$ is firmly nonexpansive with modulus $\gamma \phi$. -/
theorem isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (φ : ℝ → ℝ≥0∞) :
    IsMonotoneWithModulus φ A ↔
      IsFirmlyNonexpansiveWithModulus (fun t ↦ ENNReal.ofReal γ * φ t) (resolvent A γ) := by
  refine ⟨fun h x y ↦ ?_, fun h x y u v hu hv ↦ ?_⟩
  · set jx := resolvent A γ x; set jy := resolvent A γ y
    have hsm : ((ENNReal.ofReal γ * φ ‖jx - jy‖ : ℝ≥0∞) : EReal) ≤
        ((γ * ⟪jx - jy, γ⁻¹ • (x - jx) - γ⁻¹ • (y - jy)⟫_ℝ : ℝ) : EReal) := by
      rw [coe_ofReal_mul hγ.le, EReal.coe_mul]; exact (EReal.coe_mul_le_coe_mul_iff hγ _ _).mpr
        (h (hA.sub_resolvent_mem hγ x) (hA.sub_resolvent_mem hγ y))
    rw [show γ * ⟪jx - jy, γ⁻¹ • (x - jx) - γ⁻¹ • (y - jy)⟫_ℝ = ⟪jx - jy, x - y⟫_ℝ - ‖jx - jy‖ ^ 2
        by rw [← smul_sub, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul,
          show (x - jx) - (y - jy) = (x - y) - (jx - jy) by abel,
          inner_sub_right, real_inner_self_eq_norm_sq], EReal.coe_sub] at hsm
    rw [add_comm]; exact le_sub_coe_iff.mp hsm
  · let x' := x + γ • u; let y' := y + γ • v; have hres := h x' y'
    rw [← (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩, ← (hA.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩,
      show ⟪x - y, x' - y'⟫_ℝ = ‖x - y‖ ^ 2 + γ * ⟪x - y, u - v⟫_ℝ by
        rw [show x' - y' = (x - y) + γ • (u - v) by dsimp only [x', y']; rw [smul_sub]; abel,
          inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right],
      EReal.coe_add, EReal.coe_mul, coe_ofReal_mul hγ.le] at hres
    exact (EReal.coe_mul_le_coe_mul_iff hγ _ _).mp (ereal_coe_add_le_coe_add hres)
/-- Unit-step resolvent bridge: $A$ has modulus $\phi$ iff $J_A$ has modulus $\phi$. -/
theorem isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent_one [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (φ : ℝ → ℝ≥0∞) :
    IsMonotoneWithModulus φ A ↔ IsFirmlyNonexpansiveWithModulus φ (resolvent A 1) := by
  simpa using isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent hA zero_lt_one φ
/-- Maximally monotone $A$ is uniformly monotone iff $J_{\gamma A}$ ($\gamma > 0$) is uniformly
firmly nonexpansive. -/
theorem isUniformlyMonotone_iff_isUniformlyFirmlyNonexpansive_resolvent [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsUniformlyMonotone A ↔ IsUniformlyFirmlyNonexpansive (resolvent A γ) := by
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  refine ⟨fun ⟨φ, hφ, hmono⟩ ↦ ⟨fun t ↦ ENNReal.ofReal γ * φ t, hφ.const_mul hγ0,
      (isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent hA hγ φ).mp hmono⟩,
    fun ⟨ψ, hψ, hfirm⟩ ↦ ⟨fun t ↦ (ENNReal.ofReal γ)⁻¹ * ψ t,
      hψ.const_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top), ?_⟩⟩
  rw [isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent hA hγ]
  exact hfirm.mono fun _ _ ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hγ0 ENNReal.ofReal_ne_top, one_mul]
end UniformMonotonicity

/-! ### Uniform Convexity, Uniform Smoothness, and Gauges -/
section UniformConvexityAndSmoothness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- $f : H \to \overline{\mathbb{R}}$ is *uniformly convex with modulus $\phi$* if
$f((1 - \lambda)x + \lambda y) + \lambda(1 - \lambda)\phi(\|x - y\|) \le
(1 - \lambda)f(x) + \lambda f(y)$ for all $x, y \in H$ and $\lambda \in (0, 1)$. -/
def IsUniformlyConvexWith (φ : ℝ → ℝ≥0∞) (f : H → EReal) : Prop :=
  ∀ ⦃x y : H⦄ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 →
    f ((1 - lam) • x + lam • y) + ((lam * (1 - lam) : ℝ) : EReal) * (φ ‖x - y‖ : EReal) ≤
      ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y
theorem isUniformlyConvexWith_def (φ : ℝ → ℝ≥0∞) (f : H → EReal) : IsUniformlyConvexWith φ f =
    (∀ ⦃x y : H⦄ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 → f ((1 - lam) • x + lam • y) +
      ((lam * (1 - lam) : ℝ) : EReal) * (φ ‖x - y‖ : EReal) ≤
        ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y) := rfl
@[simp, grind =] theorem isUniformlyConvexWith_iff {φ : ℝ → ℝ≥0∞} {f : H → EReal} :
    IsUniformlyConvexWith φ f ↔ ∀ ⦃x y : H⦄ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 →
      f ((1 - lam) • x + lam • y) + ((lam * (1 - lam) : ℝ) : EReal) * (φ ‖x - y‖ : EReal) ≤
        ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y := Iff.rfl
theorem IsUniformlyConvexWith.mono {φ₁ φ₂ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hle : ∀ t : ℝ, 0 ≤ t → φ₁ t ≤ φ₂ t) (hf : IsUniformlyConvexWith φ₂ f) :
    IsUniformlyConvexWith φ₁ f := fun _ _ _ hlam ↦ (add_le_add_right (mul_le_mul_of_nonneg_left
  (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hle _ (norm_nonneg _)))
  (EReal.coe_nonneg.mpr (mul_nonneg hlam.1.le (sub_nonneg.mpr hlam.2.le)))) _).trans (hf hlam)
/-- Every function satisfying `IsUniformlyConvexWith φ f` has convex real epigraph. -/
theorem IsUniformlyConvexWith.convex_epigraph {φ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsUniformlyConvexWith φ f) : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
  rintro ⟨x, rx⟩ hrx ⟨y, ry⟩ hry a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hrx hry ⊢
  rcases eq_or_lt_of_le ha with rfl | _; · rw [show b = 1 by linarith]; simpa using hry
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [show a = 1 by linarith]; simpa using hrx
  have h1 := (le_add_of_nonneg_right (EReal.mul_nonneg (EReal.coe_nonneg.mpr (by nlinarith))
    (EReal.coe_ennreal_nonneg (φ ‖x - y‖)))).trans (hf (x := x) (y := y) ⟨hb_pos, by linarith⟩)
  rw [← show a = 1 - b by linarith] at h1
  refine h1.trans <| (add_le_add (mul_le_mul_of_nonneg_left hrx (EReal.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left hry (EReal.coe_nonneg.mpr hb))).trans_eq ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
/-- Proper $f : H \to \overline{\mathbb{R}}$ is *uniformly convex* if uniformly convex with some
modulus $\phi$. -/
def IsUniformlyConvex (f : H → EReal) : Prop :=
  IsProperPotential f ∧ ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsUniformlyConvexWith φ f
theorem isUniformlyConvex_def (f : H → EReal) : IsUniformlyConvex f =
    (IsProperPotential f ∧ ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsUniformlyConvexWith φ f) := rfl
@[simp, grind =] theorem isUniformlyConvex_iff {f : H → EReal} : IsUniformlyConvex f ↔
    IsProperPotential f ∧ ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ IsUniformlyConvexWith φ f := Iff.rfl
theorem IsUniformlyConvex.convex_epigraph {f : H → EReal} (hf : IsUniformlyConvex f) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := let ⟨_, _, h⟩ := hf.2; h.convex_epigraph
/-- The *gauge of uniform convexity* $\phi_f : \mathbb{R} \to [0, \infty]$ of $f$. -/
noncomputable def uniformConvexityGauge (f : H → EReal) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (x : H) (y : H) (lam : ℝ) (_ : f x ≠ ⊤) (_ : f y ≠ ⊤) (_ : lam ∈ Ioo (0 : ℝ) 1)
    (_ : ‖x - y‖ = t), EReal.toENNReal ((((1 - lam) * (f x).toReal + lam * (f y).toReal : ℝ) :
      EReal) - f ((1 - lam) • x + lam • y)) / ENNReal.ofReal (lam * (1 - lam))
theorem uniformConvexityGauge_def (f : H → EReal) (t : ℝ) : uniformConvexityGauge f t =
    ⨅ (x : H) (y : H) (lam : ℝ) (_ : f x ≠ ⊤) (_ : f y ≠ ⊤) (_ : lam ∈ Ioo (0 : ℝ) 1)
      (_ : ‖x - y‖ = t), EReal.toENNReal ((((1 - lam) * (f x).toReal + lam * (f y).toReal : ℝ) :
        EReal) - f ((1 - lam) • x + lam • y)) / ENNReal.ofReal (lam * (1 - lam)) := rfl
private lemma uniformConvexityGauge_le_term {f : H → EReal} {x y : H} {lam t : ℝ}
    (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) (hlam : lam ∈ Ioo (0 : ℝ) 1) (hnorm : ‖x - y‖ = t) :
    uniformConvexityGauge f t ≤
      EReal.toENNReal ((((1 - lam) * (f x).toReal + lam * (f y).toReal : ℝ) : EReal) -
        f ((1 - lam) • x + lam • y)) / ENNReal.ofReal (lam * (1 - lam)) :=
  iInf_le_of_le x <| iInf_le_of_le y <| iInf_le_of_le lam <|
    iInf_le_of_le hx <| iInf_le_of_le hy <| iInf_le_of_le hlam <| iInf_le_of_le hnorm le_rfl
/-- For any proper potential $f$, $\phi_f(0) = 0$. -/
theorem uniformConvexityGauge_zero {f : H → EReal} (hf : IsProperPotential f) :
    uniformConvexityGauge f 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  refine le_antisymm ((uniformConvexityGauge_le_term hx₀ hx₀ (lam := 1 / 2)
    (by constructor <;> norm_num) (by simp)).trans_eq ?_) bot_le
  rw [show (1 - (1 / 2 : ℝ)) • x₀ + (1 / 2 : ℝ) • x₀ = x₀ by module,
    show (1 - (1 / 2 : ℝ)) * (f x₀).toReal + (1 / 2 : ℝ) * (f x₀).toReal = (f x₀).toReal by ring,
    EReal.coe_toReal hx₀ (hf.ne_bot x₀), EReal.sub_self hx₀ (hf.ne_bot x₀)]; simp
/-- Every proper convex potential satisfies `IsUniformlyConvexWith (uniformConvexityGauge f) f`. -/
theorem isUniformlyConvexWith_uniformConvexityGauge {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    IsUniformlyConvexWith (uniformConvexityGauge f) f := by
  intro x y lam hlam
  rcases eq_or_ne (f x) ⊤ with hx | hx; · exact le_weighted_of_top hlam hf.ne_bot (.inl hx)
  rcases eq_or_ne (f y) ⊤ with hy | hy; · exact le_weighted_of_top hlam hf.ne_bot (.inr hy)
  set z := (1 - lam) • x + lam • y
  have hz_le := TauCeti.le_coe_of_convex_epigraph hconv hx hy
    (sub_nonneg.mpr hlam.2.le) hlam.1.le (sub_add_cancel 1 lam)
  have hz_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hz_le
  have hz_real : (f z).toReal ≤ (1 - lam) * (f x).toReal + lam * (f y).toReal := by
    rwa [← EReal.coe_toReal hz_top (hf.ne_bot z), EReal.coe_le_coe_iff] at hz_le
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr <|
    (mul_le_mul_right (uniformConvexityGauge_le_term hx hy hlam rfl) _).trans_eq <| by
      rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hprod).ne' ENNReal.ofReal_ne_top,
        ← EReal.coe_toReal hz_top (hf.ne_bot z), ← EReal.coe_sub, EReal.real_coe_toENNReal]
  rw [coe_ofReal_mul hprod.le, EReal.coe_ennreal_ofReal,
    max_eq_left (sub_nonneg.mpr hz_real)] at hcoe
  rw [real_coe_weighted_eq hf.ne_bot hx hy lam, ← EReal.coe_toReal hz_top (hf.ne_bot z)]
  refine (add_le_add_right hcoe _).trans_eq ?_; rw [← EReal.coe_add]; congr 1; ring
/-- Maximality of `uniformConvexityGauge`: every modulus $\phi$ for $f$ has $\phi \le \phi_f$. -/
theorem le_uniformConvexityGauge_of_isUniformlyConvexWith {φ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsProperPotential f) (huc : IsUniformlyConvexWith φ f) {t : ℝ} :
    φ t ≤ uniformConvexityGauge f t := by
  refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun lam ↦ le_iInf fun hx ↦ le_iInf fun hy ↦
    le_iInf fun hlam ↦ le_iInf fun hnorm ↦ ?_
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hineq := huc (x := x) (y := y) hlam
  rw [hnorm, real_coe_weighted_eq hf.ne_bot hx hy lam] at hineq; rw [le_div_ofReal_iff hprod]
  have hz_top := ne_top_left_of_add_mul_le_coe hprod.le hineq; conv_lhs at hineq => rw [add_comm]
  simpa only [ereal_coe_mul_ennreal_toENNReal hprod] using EReal.toENNReal_le_toENNReal
    ((EReal.le_sub_iff_add_le (.inl (hf.ne_bot _)) (.inl hz_top)).mpr hineq)
/-- For proper convex $f$, `IsUniformlyConvexWith φ f` iff $\phi \le \phi_f$ on $[0, \infty)$. -/
theorem isUniformlyConvexWith_iff_le_uniformConvexityGauge {φ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    IsUniformlyConvexWith φ f ↔ ∀ t : ℝ, 0 ≤ t → φ t ≤ uniformConvexityGauge f t :=
  ⟨fun h _ _ ↦ le_uniformConvexityGauge_of_isUniformlyConvexWith hf h,
   fun h ↦ (isUniformlyConvexWith_uniformConvexityGauge hf hconv).mono h⟩
/-- For proper convex $f$, $f$ is uniformly convex iff its gauge $\phi_f$ is a modulus. -/
theorem isUniformlyConvex_iff_isModulus_uniformConvexityGauge {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    IsUniformlyConvex f ↔ IsModulus (uniformConvexityGauge f) :=
  ⟨fun ⟨_, _, hφ, huc⟩ ↦ ⟨uniformConvexityGauge_zero hf, fun _ ht ↦
      (hφ.2 _ ht).trans_le (le_uniformConvexityGauge_of_isUniformlyConvexWith hf huc)⟩,
   fun hm ↦ ⟨hf, uniformConvexityGauge f, hm, isUniformlyConvexWith_uniformConvexityGauge hf hconv⟩⟩
/-- $f : H \to \overline{\mathbb{R}}$ is *uniformly smooth with modulus $\psi$* if
$(1 - \lambda)f(x) + \lambda f(y) \le f((1 - \lambda)x + \lambda y) +
\lambda(1 - \lambda)\psi(\|x - y\|)$ for $\lambda \in (0, 1)$ and midpoint in $\mathrm{dom}(f)$. -/
def IsUniformlySmoothWith (ψ : ℝ → ℝ≥0∞) (f : H → EReal) : Prop :=
  ∀ ⦃x y : H⦄ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 → f ((1 - lam) • x + lam • y) ≠ ⊤ →
    ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y ≤
      f ((1 - lam) • x + lam • y) + ((lam * (1 - lam) : ℝ) : EReal) * (ψ ‖x - y‖ : EReal)
theorem isUniformlySmoothWith_def (ψ : ℝ → ℝ≥0∞) (f : H → EReal) : IsUniformlySmoothWith ψ f =
    (∀ ⦃x y : H⦄ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 → f ((1 - lam) • x + lam • y) ≠ ⊤ →
      ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y ≤ f ((1 - lam) • x + lam • y) +
        ((lam * (1 - lam) : ℝ) : EReal) * (ψ ‖x - y‖ : EReal)) := rfl
@[simp, grind =] theorem isUniformlySmoothWith_iff {ψ : ℝ → ℝ≥0∞} {f : H → EReal} :
    IsUniformlySmoothWith ψ f ↔ ∀ ⦃x y : H⦄ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 →
      f ((1 - lam) • x + lam • y) ≠ ⊤ → ((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y ≤
        f ((1 - lam) • x + lam • y) + ((lam * (1 - lam) : ℝ) : EReal) * (ψ ‖x - y‖ : EReal) :=
  Iff.rfl
theorem IsUniformlySmoothWith.mono {ψ₁ ψ₂ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hle : ∀ t : ℝ, 0 ≤ t → ψ₁ t ≤ ψ₂ t) (hf : IsUniformlySmoothWith ψ₁ f) :
    IsUniformlySmoothWith ψ₂ f := fun _ _ _ hlam hz ↦ (hf hlam hz).trans <| add_le_add_right
  (mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hle _ (norm_nonneg _)))
    (EReal.coe_nonneg.mpr (mul_nonneg hlam.1.le (sub_nonneg.mpr hlam.2.le)))) _
/-- Proper convex $f : H \to \overline{\mathbb{R}}$ is *uniformly smooth* if there exists $\psi$
with $\lim_{t \to 0^+} \psi(t)/t = 0$ such that `IsUniformlySmoothWith ψ f`. -/
def IsUniformlySmooth (f : H → EReal) : Prop :=
  IsProperPotential f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧
    ∃ ψ : ℝ → ℝ≥0∞, Tendsto (fun t : ℝ ↦ ψ t / ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) ∧
      IsUniformlySmoothWith ψ f
theorem isUniformlySmooth_def (f : H → EReal) : IsUniformlySmooth f =
    (IsProperPotential f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ ∃ ψ : ℝ → ℝ≥0∞,
      Tendsto (fun t : ℝ ↦ ψ t / ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) ∧ IsUniformlySmoothWith ψ f) :=
  rfl
@[simp, grind =] theorem isUniformlySmooth_iff {f : H → EReal} : IsUniformlySmooth f ↔
    IsProperPotential f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ ∃ ψ : ℝ → ℝ≥0∞,
      Tendsto (fun t : ℝ ↦ ψ t / ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) ∧ IsUniformlySmoothWith ψ f :=
  Iff.rfl
/-- The *gauge of uniform smoothness* $\psi_f : \mathbb{R} \to [0, \infty]$ of $f$. -/
noncomputable def uniformSmoothnessGauge (f : H → EReal) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (x : H) (y : H) (lam : ℝ) (_ : lam ∈ Ioo (0 : ℝ) 1) (_ : f ((1 - lam) • x + lam • y) ≠ ⊤)
    (_ : ‖x - y‖ = t), EReal.toENNReal ((((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y) -
      f ((1 - lam) • x + lam • y)) / ENNReal.ofReal (lam * (1 - lam))
theorem uniformSmoothnessGauge_def (f : H → EReal) (t : ℝ) : uniformSmoothnessGauge f t =
    ⨆ (x : H) (y : H) (lam : ℝ) (_ : lam ∈ Ioo (0 : ℝ) 1) (_ : f ((1 - lam) • x + lam • y) ≠ ⊤)
      (_ : ‖x - y‖ = t), EReal.toENNReal ((((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y) -
        f ((1 - lam) • x + lam • y)) / ENNReal.ofReal (lam * (1 - lam)) := rfl
/-- For any proper potential $f$, $\psi_f(0) = 0$. -/
theorem uniformSmoothnessGauge_zero {f : H → EReal} (hf : IsProperPotential f) :
    uniformSmoothnessGauge f 0 = 0 := by
  refine le_antisymm (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun lam ↦ iSup_le fun _ ↦
    iSup_le fun hz ↦ iSup_le fun hnorm ↦ ?_) bot_le
  have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hnorm); subst hxy
  rw [show (1 - lam) • x + lam • x = x by module] at hz ⊢
  rw [real_coe_weighted_eq hf.ne_bot hz hz lam,
    show (1 - lam) * (f x).toReal + lam * (f x).toReal = (f x).toReal by ring,
    EReal.coe_toReal hz (hf.ne_bot x), EReal.sub_self hz (hf.ne_bot x)]; simp
/-- Every proper potential satisfies `IsUniformlySmoothWith (uniformSmoothnessGauge f) f`. -/
theorem isUniformlySmoothWith_uniformSmoothnessGauge {f : H → EReal} (hf : IsProperPotential f) :
    IsUniformlySmoothWith (uniformSmoothnessGauge f) f := by
  intro x y lam hlam hz; set z := (1 - lam) • x + lam • y
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr <| (div_ofReal_le_iff hprod).mp <|
    (le_iSup_of_le (rfl : ‖x - y‖ = ‖x - y‖) le_rfl |> le_iSup_of_le hz |>
      le_iSup_of_le hlam |> le_iSup_of_le lam |> le_iSup_of_le y |> le_iSup_of_le x :
      _ ≤ uniformSmoothnessGauge f ‖x - y‖)
  rw [coe_ofReal_mul hprod.le] at hcoe; conv_rhs => rw [add_comm]
  refine (EReal.sub_le_iff_le_add (.inl (hf.ne_bot z)) (.inl hz)).mp ?_
  rcases le_or_gt ((((1 - lam : ℝ) : EReal) * f x + (lam : EReal) * f y) - f z) 0 with hn | hp
  · exact hn.trans (EReal.mul_nonneg (EReal.coe_nonneg.mpr hprod.le) (EReal.coe_ennreal_nonneg _))
  · rwa [EReal.coe_toENNReal hp.le] at hcoe
/-- Minimality of `uniformSmoothnessGauge`: every modulus $\psi$ for $f$ has $\psi_f \le \psi$. -/
theorem uniformSmoothnessGauge_le_of_isUniformlySmoothWith {ψ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsProperPotential f) (hus : IsUniformlySmoothWith ψ f) {t : ℝ} :
    uniformSmoothnessGauge f t ≤ ψ t := by
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun lam ↦ iSup_le fun hlam ↦
    iSup_le fun hz ↦ iSup_le fun hnorm ↦ ?_
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hineq := hus (x := x) (y := y) hlam hz; rw [hnorm] at hineq
  rw [div_ofReal_le_iff hprod]; conv_rhs at hineq => rw [add_comm]
  simpa only [ereal_coe_mul_ennreal_toENNReal hprod] using EReal.toENNReal_le_toENNReal
    ((EReal.sub_le_iff_le_add (.inl (hf.ne_bot _)) (.inl hz)).mpr hineq)
/-- For proper $f$, `IsUniformlySmoothWith ψ f` iff $\psi_f \le \psi$ on $[0, \infty)$. -/
theorem isUniformlySmoothWith_iff_uniformSmoothnessGauge_le {ψ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsProperPotential f) :
    IsUniformlySmoothWith ψ f ↔ ∀ t : ℝ, 0 ≤ t → uniformSmoothnessGauge f t ≤ ψ t :=
  ⟨fun h _ _ ↦ uniformSmoothnessGauge_le_of_isUniformlySmoothWith hf h,
   fun h ↦ (isUniformlySmoothWith_uniformSmoothnessGauge hf).mono h⟩
/-- For proper convex $f$, $f$ is uniformly smooth iff $\psi_f(t)/t \to 0$ as $t \to 0^+$. -/
theorem isUniformlySmooth_iff_tendsto_uniformSmoothnessGauge {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    IsUniformlySmooth f ↔
      Tendsto (fun t : ℝ ↦ uniformSmoothnessGauge f t / ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun ⟨_, _, _, hlim, hus⟩ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) (fun _ ↦ ENNReal.div_le_div_right
        (uniformSmoothnessGauge_le_of_isUniformlySmoothWith hf hus) _),
   fun hlim ↦ ⟨hf, hconv, uniformSmoothnessGauge f, hlim,
      isUniformlySmoothWith_uniformSmoothnessGauge hf⟩⟩
/-- Every uniformly smooth function is finite everywhere ($\mathrm{dom}(f) = H$). -/
theorem ne_top_of_isUniformlySmooth {f : H → EReal} (hf : IsUniformlySmooth f) (x : H) :
    f x ≠ ⊤ := by
  obtain ⟨hprop, _, ψ, hlim, hus⟩ := hf; obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  have hstep (w u : H) (hw : f w ≠ ⊤) (hnorm : ‖u - w‖ < δ / 2) : f u ≠ ⊤ := by
    rcases eq_or_ne u w with rfl | huw; · exact hw
    have h2pos : 0 < 2 * ‖u - w‖ := by have := norm_sub_pos_iff.mpr huw; positivity
    have hψ_fin : ψ (2 * ‖u - w‖) ≠ ⊤ := fun htop ↦ by
      have hdiv : ψ (2 * ‖u - w‖) / ENNReal.ofReal (2 * ‖u - w‖) < 1 :=
        hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h2pos]; linarith, h2pos⟩
      rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hdiv; exact not_top_lt hdiv
    let v : H := (2 : ℝ) • w - u
    have hmid : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v = w := by dsimp only [v]; module
    have hdist : ‖u - v‖ = 2 * ‖u - w‖ := by
      rw [show u - v = (2 : ℝ) • (u - w) by dsimp only [v]; module, norm_smul, Real.norm_ofNat]
    have hineq := hus (x := u) (y := v) (lam := 1 / 2) (by constructor <;> norm_num) (by rwa [hmid])
    rw [hmid, hdist] at hineq; intro hu_top
    rw [EReal.coe_mul_add_coe_mul_eq_top (by norm_num) (by norm_num)
      (hprop.ne_bot u) (hprop.ne_bot v) (.inl hu_top)] at hineq
    exact EReal.add_ne_top hw (ereal_coe_mul_ennreal_ne_top _ hψ_fin) (top_le_iff.mp hineq)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x - z₀‖ / δ); have hN_pos : (0 : ℝ) < N + 1 := by positivity
  have hind (k : ℕ) : f (z₀ + ((k : ℝ) / ((N : ℝ) + 1)) • (x - z₀)) ≠ ⊤ := by
    induction k with
    | zero => simpa using hz₀
    | succ k ih =>
      refine hstep _ _ ih ?_
      rw [show z₀ + (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) • (x - z₀) -
          (z₀ + ((k : ℝ) / ((N : ℝ) + 1)) • (x - z₀)) = ((N : ℝ) + 1)⁻¹ • (x - z₀) by
        push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; field_simp [hN_pos.ne']; ring,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ hδ_pos).mp (hN.trans (by linarith : (N : ℝ) < (N : ℝ) + 1)); linarith
  simpa only [show z₀ + (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) • (x - z₀) = x by
    push_cast; rw [div_self hN_pos.ne', one_smul, add_sub_cancel]] using hind (N + 1)

/-! ### Quadratic Growth of the Uniform Convexity Gauge -/
private lemma gauge_quad_step {f : H → EReal} (hf : IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) {x y : H} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤)
    {lam r T : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hlam_le : lam ≤ 1 / 2) (hr : 0 < r)
    (hT_eq : ‖x - y‖ = T) (h4r : 4 * r ≤ T) (hgr_fin : uniformConvexityGauge f r ≠ ⊤) :
    T ^ 2 / (4 * r ^ 2) * (uniformConvexityGauge f r).toReal ≤
      ((1 - lam) * (f x).toReal + lam * (f y).toReal -
        (f ((1 - lam) • x + lam • y)).toReal) / (lam * (1 - lam)) := by
  have hT_pos : 0 < T := by linarith
  have hdom (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := seg_ne_top_of_convex hconv hx hy hs
  let g : ℝ → ℝ := fun s ↦ (f ((1 - s) • x + s • y)).toReal
  have hg_conv : ConvexOn ℝ (Icc 0 1) g := ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    simp only [g, smul_eq_mul]
    rw [show (1 - (a * s₁ + b * s₂)) • x + (a * s₁ + b * s₂) • y =
        a • ((1 - s₁) • x + s₁ • y) + b • ((1 - s₂) • x + s₂ • y) by
      rw [show 1 - (a * s₁ + b * s₂) = a * (1 - s₁) + b * (1 - s₂) by linarith]; module]
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal
      (TauCeti.le_coe_of_convex_epigraph hconv (hdom s₁ hs₁) (hdom s₂ hs₂) ha hb hab)
      (hf.ne_bot _) (EReal.coe_ne_top _)⟩
  set d : ℝ := r / (2 * T); have hd_pos : 0 < d := by positivity
  set m : ℕ := Nat.floor ((1 - lam) / d)
  have hm_ge : 4 ≤ m := Nat.le_floor <| by
    dsimp only [d]; push_cast; rw [div_div_eq_mul_div, le_div_iff₀ hr]; nlinarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcm_le : lam + (m : ℝ) * d ≤ 1 := by
    have := (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlam.2.le) hd_pos.le))
    linarith
  let h : ℕ → ℝ := fun j ↦ (g (lam + (j + 1 : ℝ) * d) - g (lam + (j : ℝ) * d)) / d
  set g_r : ℝ := (uniformConvexityGauge f r).toReal; set C : ℝ := g_r / (2 * d)
  have hmem (k : ℝ) (hk0 : 0 ≤ k) (hkm : k ≤ m) : lam + k * d ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hlam.1], by nlinarith⟩
  have hjump (j : ℕ) (hj : j + 2 ≤ m) : C ≤ h (j + 1) - h j := by
    let s₀ := lam + (j : ℝ) * d; let s₁ := lam + (j + 1 : ℝ) * d; let s₂ := lam + (j + 2 : ℝ) * d
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j; have hj2 : (j : ℝ) + 2 ≤ m := by exact_mod_cast hj
    have huc := isUniformlyConvexWith_uniformConvexityGauge hf hconv
      (x := (1 - s₀) • x + s₀ • y) (y := (1 - s₂) • x + s₂ • y) (lam := 1 / 2)
      (by constructor <;> norm_num)
    rw [show (1 - (1 / 2 : ℝ)) • ((1 - s₀) • x + s₀ • y) + (1 / 2 : ℝ) • ((1 - s₂) • x + s₂ • y) =
          (1 - s₁) • x + s₁ • y by dsimp only [s₀, s₁, s₂]; module,
      show ‖((1 - s₀) • x + s₀ • y) - ((1 - s₂) • x + s₂ • y)‖ = r by
        rw [show ((1 - s₀) • x + s₀ • y) - ((1 - s₂) • x + s₂ • y) = (2 * d) • (x - y) by
          dsimp only [s₀, s₂]; module, norm_smul, Real.norm_of_nonneg (by positivity), hT_eq]
        dsimp only [d]; field_simp [hT_pos.ne'],
      real_coe_weighted_eq hf.ne_bot (hdom s₀ (hmem j hj0 (by linarith)))
        (hdom s₂ (hmem (j + 2) (by linarith) hj2)),
      toReal_add_mul_le (hdom s₁ (hmem (j + 1) (by linarith) (by linarith)))
        (hf.ne_bot _) hgr_fin] at huc
    change g s₁ + (1 / 2) * (1 - 1 / 2) * g_r ≤ (1 - 1 / 2) * g s₀ + (1 / 2) * g s₂ at huc
    rw [show h (j + 1) - h j = (g s₂ - 2 * g s₁ + g s₀) / d by
      dsimp only [h, s₀, s₁, s₂]; push_cast
      rw [show lam + ((j : ℝ) + 1 + 1) * d = lam + ((j : ℝ) + 2) * d by ring]; ring]
    dsimp only [C]; rw [div_le_div_iff₀ (by positivity : 0 < 2 * d) hd_pos]; nlinarith
  have hstep_j : ∀ j < m, h 0 + (j : ℝ) * C ≤ h j := fun j ↦ by
    induction j with
    | zero => intro _; simp
    | succ k ih => intro hk; have := ih (by omega); have := hjump k (by omega); push_cast; linarith
  have htel : (∑ j ∈ Finset.range m, h j) = (g (lam + (m : ℝ) * d) - g lam) / d := by
    rw [← Finset.sum_div, show (∑ j ∈ Finset.range m, (g (lam + (j + 1 : ℝ) * d) -
      g (lam + (j : ℝ) * d))) = g (lam + (m : ℝ) * d) - g lam from by
        simpa using Finset.sum_range_sub (fun j : ℕ ↦ g (lam + (j : ℝ) * d)) m]
  have hsum_nat : (∑ j ∈ Finset.range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum_ge := Finset.sum_le_sum fun j hj ↦ hstep_j j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, hsum_nat, htel] at hsum_ge
  have hsec_cm : h 0 + ((m : ℝ) - 1) / 2 * C ≤ (g (lam + (m : ℝ) * d) - g lam) / ((m : ℝ) * d) := by
    rw [show (g (lam + (m : ℝ) * d) - g lam) / ((m : ℝ) * d) =
      (g (lam + (m : ℝ) * d) - g lam) / d / (m : ℝ) by ring, le_div_iff₀ hm_pos]; linarith
  have h0_ge : (g lam - g 0) / lam ≤ h 0 := by
    simpa [h] using hg_conv.slope_mono_adjacent ⟨le_rfl, zero_le_one⟩
      (hmem 1 zero_le_one (by exact_mod_cast (by omega : 1 ≤ m))) hlam.1 (by linarith)
  have hcm_le_one : (g (lam + (m : ℝ) * d) - g lam) / ((m : ℝ) * d) ≤ (g 1 - g lam) / (1 - lam) :=
    by simpa only [add_sub_cancel_left] using hg_conv.secant_mono ⟨hlam.1.le, hlam.2.le⟩
         (hmem m (Nat.cast_nonneg m) le_rfl) ⟨zero_le_one, le_rfl⟩
         (by linarith [mul_pos hm_pos hd_pos]) (ne_of_gt hlam.2) hcm_le
  rw [← show g 0 = (f x).toReal by simp [g], ← show g 1 = (f y).toReal by simp [g],
    show (f ((1 - lam) • x + lam • y)).toReal = g lam from rfl,
    show ((1 - lam) * g 0 + lam * g 1 - g lam) / (lam * (1 - lam)) =
      (g 1 - g lam) / (1 - lam) - (g lam - g 0) / lam by
        field_simp [hlam.1.ne', (sub_pos.mpr hlam.2).ne']; ring]
  have hC_eq : C = T / r * g_r := by dsimp only [C, d]; field_simp
  have hm_gt : (1 - lam) / d - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one ((1 - lam) / d)]
  have h1 : T / r ≤ (1 - lam) / d := by
    dsimp only [d]; rw [div_div_eq_mul_div, div_le_div_iff₀ hr hr]
    nlinarith [mul_pos hT_pos hr]
  have hle_m : T ^ 2 / (4 * r ^ 2) * g_r ≤ ((m : ℝ) - 1) / 2 * C := by
    rw [show T ^ 2 / (4 * r ^ 2) * g_r = (T / (2 * r)) / 2 * (T / r * g_r) by ring, hC_eq]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (div_nonneg hT_pos.le hr.le)
      ENNReal.toReal_nonneg)
    have : 4 ≤ T / r := (le_div_iff₀ hr).mpr (by linarith)
    linarith [show T / (2 * r) = (T / r) / 2 by ring]
  linarith
/-- **Quadratic lower bound for `uniformConvexityGauge`**: for proper convex $f$, $r > 0$,
$T \ge 4 r$, $(T^2 / (4 r^2)) \cdot \phi_f(r) \le \phi_f(T)$ in $[0, \infty]$. -/
theorem quad_lower_bound_uniformConvexityGauge {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    {r T : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ T) :
    ENNReal.ofReal (T ^ 2 / (4 * r ^ 2)) * uniformConvexityGauge f r ≤
      uniformConvexityGauge f T := by
  have hT_pos : 0 < T := by linarith
  rcases eq_or_ne (uniformConvexityGauge f r) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_le_iff,
      uniformConvexityGauge_def]
    simp only [iInf_eq_top]; intro x y _ hx hy _ hnorm; exfalso
    set c : H := (1 - r / T) • x + (r / T) • y; have hrt_pos : 0 < r / T := div_pos hr hT_pos
    have hc_top :=
      seg_ne_top_of_convex hconv hx hy ⟨hrt_pos.le, (div_le_one hT_pos).mpr (by linarith)⟩
    have hm_top := seg_ne_top_of_convex hconv hx hc_top (s := 1 / 2) (by constructor <;> norm_num)
    have hle := uniformConvexityGauge_le_term hx hc_top (lam := 1 / 2) (by constructor <;> norm_num)
      (show ‖x - c‖ = r by rw [show x - c = (r / T) • (x - y) by dsimp only [c]; module,
        norm_smul, Real.norm_of_nonneg hrt_pos.le, hnorm, div_mul_cancel₀ r hT_pos.ne'])
    rw [htop, top_le_iff, ← EReal.coe_toReal hm_top (hf.ne_bot _), ← EReal.coe_sub,
      EReal.real_coe_toENNReal] at hle
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hle
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun lam ↦ le_iInf fun hx ↦ le_iInf fun hy ↦
      le_iInf fun hlam ↦ le_iInf fun hnorm ↦ ?_
    have hz_top := seg_ne_top_of_convex hconv hx hy ⟨hlam.1.le, hlam.2.le⟩
    rw [← EReal.coe_toReal hz_top (hf.ne_bot _), ← EReal.coe_sub, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_div_of_pos (mul_pos hlam.1 (sub_pos.mpr hlam.2)),
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ 2 / (4 * r ^ 2))]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt lam (1 / 2) with hle | _
    · exact gauge_quad_step hf hconv hx hy hlam hle hr hnorm h4r hfin
    · have hswap := gauge_quad_step hf hconv hy hx (lam := 1 - lam)
        ⟨sub_pos.mpr hlam.2, sub_lt_self 1 hlam.1⟩ (by linarith) hr
        (by rw [norm_sub_rev]; exact hnorm) h4r hfin
      rw [show (1 - (1 - lam)) • y + (1 - lam) • x = (1 - lam) • x + lam • y by module,
        show 1 - (1 - lam) = lam by ring] at hswap; convert hswap using 1; ring
/-- For any uniformly convex $f$, $\phi_f^*(s) / s \to 0$ as $s \to 0^+$. -/
theorem tendsto_scalarConj_uniformConvexityGauge_div {f : H → EReal} (hf : IsUniformlyConvex f) :
    Tendsto (fun s : ℝ ↦ scalarConj (uniformConvexityGauge f) s / ENNReal.ofReal s)
      (𝓝[>] 0) (𝓝 0) := by
  have hmod := (isUniformlyConvex_iff_isModulus_uniformConvexityGauge hf.1 hf.convex_epigraph).mp hf
  refine tendsto_scalarConj_div_zero_of_quad_lower fun ε hε ↦ ?_
  have hr : 0 < ε / 4 := by positivity
  rcases eq_or_ne (uniformConvexityGauge f (ε / 4)) ⊤ with htop | hfin
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hq := quad_lower_bound_uniformConvexityGauge hf.1 hf.convex_epigraph (T := t) hr
      (by linarith)
    have : 0 < t := by linarith
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_le_iff] at hq
    rw [hq]; exact le_top
  · set c : ℝ := (uniformConvexityGauge f (ε / 4)).toReal / (4 * (ε / 4) ^ 2)
    refine ⟨c, div_pos (ENNReal.toReal_pos (hmod.2 _ hr).ne' hfin) (by positivity), fun t ht ↦ ?_⟩
    refine le_trans ?_
      (quad_lower_bound_uniformConvexityGauge hf.1 hf.convex_epigraph hr (by linarith))
    rw [← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ 2 / (4 * (ε / 4) ^ 2))]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [c]; ring))
/-- For uniformly convex $f$, $\phi_f^{**}$ is an increasing modulus below $\phi_f$ whose even
extension is convex and lower semicontinuous, and `IsUniformlyConvexWith (φ_f^{**}) f`. -/
theorem isIncreasingModulus_scalarBiconj_uniformConvexityGauge {f : H → EReal}
    (hf : IsUniformlyConvex f) :
    IsIncreasingModulus (scalarConj (scalarConj (uniformConvexityGauge f))) ∧
      Convex ℝ {p : ℝ × ℝ |
        (scalarConj (scalarConj (uniformConvexityGauge f)) |p.1| : EReal) ≤ p.2} ∧
      LowerSemicontinuous
        (fun t : ℝ ↦ (scalarConj (scalarConj (uniformConvexityGauge f)) |t| : EReal)) ∧
      IsUniformlyConvexWith (scalarConj (scalarConj (uniformConvexityGauge f))) f :=
  ⟨isIncreasingModulus_scalarConj_of_tendsto (tendsto_scalarConj_uniformConvexityGauge_div hf),
   convex_epigraph_scalarConj_abs (scalarConj_zero _),
   lowerSemicontinuous_scalarConj_abs (scalarConj_zero _),
   (isUniformlyConvexWith_uniformConvexityGauge hf.1 hf.convex_epigraph).mono
     fun _ ht ↦ scalarConj_scalarConj_le _ ht⟩
end UniformConvexityAndSmoothness

/-! ### Uniform Convexity / Uniform Smoothness Duality -/
section Duality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma inner_weighted_identity (x y u v : H) (lam : ℝ) :
    (1 - lam) * ⟪x, u⟫_ℝ + lam * ⟪y, v⟫_ℝ - ⟪(1 - lam) • x + lam • y, (1 - lam) • u + lam • v⟫_ℝ =
      lam * (1 - lam) * ⟪x - y, u - v⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right]; ring
private lemma fenchel_smooth_pair {φ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsProperPotential f) (huc : IsUniformlyConvexWith φ f)
    {u v : H} {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hfin : scalarConj φ ‖u - v‖ ≠ ⊤) (x y : H) :
    ((1 - lam : ℝ) : EReal) * ((⟪x, u⟫_ℝ : EReal) - f x) +
        (lam : EReal) * ((⟪y, v⟫_ℝ : EReal) - f y) ≤
      fenchelConjugate (innerₗ H) f ((1 - lam) • u + lam • v) +
        ((lam * (1 - lam) : ℝ) : EReal) * (scalarConj φ ‖u - v‖ : EReal) := by
  have h1m := sub_pos.mpr hlam.2; have hprod := mul_pos hlam.1 h1m
  rcases eq_or_ne (f x) ⊤ with hx | hx; · rw [hx, EReal.sub_top, EReal.coe_mul_bot_of_pos h1m]; simp
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy, EReal.sub_top, EReal.coe_mul_bot_of_pos hlam.1]; simp
  set z := (1 - lam) • x + lam • y; set w := (1 - lam) • u + lam • v
  have huc_xy := huc hlam (x := x) (y := y); rw [real_coe_weighted_eq hf.ne_bot hx hy lam] at huc_xy
  have hφ_fin := ne_top_right_of_add_mul_le_coe (hf.ne_bot z) hprod huc_xy
  have hz_fin := ne_top_left_of_add_mul_le_coe hprod.le huc_xy
  rw [toReal_add_mul_le hz_fin (hf.ne_bot z) hφ_fin] at huc_xy
  have hyoung := le_add_scalarConj φ (norm_nonneg (x - y)) ‖u - v‖
  rw [← EReal.coe_ennreal_toReal hφ_fin, ← EReal.coe_ennreal_toReal hfin,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hyoung
  have hfstar_w : ((⟪z, w⟫_ℝ - (f z).toReal : ℝ) : EReal) ≤ fenchelConjugate (innerₗ H) f w := by
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H) f z w
    rwa [innerₗ_apply_apply, ← EReal.coe_toReal hz_fin (hf.ne_bot z), ← EReal.coe_sub] at hsub
  have hid := inner_weighted_identity x y u v lam
  have h1 : ⟪x - y, u - v⟫_ℝ ≤ (φ ‖x - y‖).toReal + (scalarConj φ ‖u - v‖).toReal := by
    linarith [real_inner_le_norm (x - y) (u - v), mul_comm ‖u - v‖ ‖x - y‖]
  conv_lhs => rw [← EReal.coe_toReal hx (hf.ne_bot x), ← EReal.coe_toReal hy (hf.ne_bot y)]
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  refine (EReal.coe_le_coe_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 hprod.le] :
    _ ≤ (⟪z, w⟫_ℝ - (f z).toReal) + lam * (1 - lam) * (scalarConj φ ‖u - v‖).toReal)).trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_ennreal_toReal hfin]; exact add_le_add_left hfstar_w _
/-- **Quantitative convexity-to-smoothness conjugation**: if $f$ is proper and uniformly convex
with modulus $\phi$, then $f^*$ is uniformly smooth with modulus $\phi^*$. -/
theorem isUniformlySmoothWith_fenchelConjugate_of_isUniformlyConvexWith
    {φ : ℝ → ℝ≥0∞} {f : H → EReal} (hf : IsProperPotential f) (huc : IsUniformlyConvexWith φ f) :
    IsUniformlySmoothWith (scalarConj φ) (fenchelConjugate (innerₗ H) f) := by
  intro u v lam hlam hfw
  set w := (1 - lam) • u + lam • v; set fstar := fenchelConjugate (innerₗ H) f
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hfstar_ne_bot (q : H) : fstar q ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀ q
  have h1m := sub_pos.mpr hlam.2; have hprod := mul_pos hlam.1 h1m
  rcases eq_or_ne (scalarConj φ ‖u - v‖) ⊤ with htop | hfin
  · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hprod,
      EReal.add_top_of_ne_bot (hfstar_ne_bot w)]; exact le_top
  set R : EReal := fstar w + ((lam * (1 - lam) : ℝ) : EReal) * (scalarConj φ ‖u - v‖ : EReal)
  have hlhs_le (x : H) :
      ((1 - lam : ℝ) : EReal) * ((⟪x, u⟫_ℝ : EReal) - f x) + (lam : EReal) * fstar v ≤ R := by
    rcases eq_or_ne (f x) ⊤ with hx | hx
    · rw [hx, EReal.sub_top, EReal.coe_mul_bot_of_pos h1m]; simp
    have hcx : ((1 - lam : ℝ) : EReal) * ((⟪x, u⟫_ℝ : EReal) - f x) =
        (((1 - lam) * (⟪x, u⟫_ℝ - (f x).toReal) : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hx (hf.ne_bot x)]
      rw [← EReal.coe_sub, ← EReal.coe_mul]
    rw [hcx, add_comm]; refine le_sub_coe_iff.mp <| ereal_le_of_le_inv_mul hlam.1 <|
      TauCeti.fenchelConjugate_le (innerₗ H) fun y ↦ ?_
    rw [innerₗ_apply_apply]; have hxy := fenchel_smooth_pair hf huc hlam hfin x y
    rw [hcx, add_comm] at hxy; exact ereal_coe_mul_le_div hlam.1 (le_sub_coe_iff.mpr hxy)
  have hnb : ((1 - lam : ℝ) : EReal) * ((⟪z₀, u⟫_ℝ : EReal) - f z₀) ≠ ⊥ := by
    rw [← EReal.coe_toReal hz₀ (hf.ne_bot z₀), ← EReal.coe_sub, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  have hfv_ne_top : fstar v ≠ ⊤ := fun hvt ↦ by
    have hx := hlhs_le z₀
    rw [hvt, EReal.coe_mul_top_of_pos hlam.1, EReal.add_top_of_ne_bot hnb] at hx
    exact EReal.add_ne_top hfw (ereal_coe_mul_ennreal_ne_top _ hfin) (top_le_iff.mp hx)
  have hbv : (lam : EReal) * fstar v = ((lam * (fstar v).toReal : ℝ) : EReal) := by
    rw [EReal.coe_mul, EReal.coe_toReal hfv_ne_top (hfstar_ne_bot v)]
  rw [hbv]; refine le_sub_coe_iff.mp <| ereal_le_of_le_inv_mul h1m <|
    TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
  rw [innerₗ_apply_apply]; have hx := hlhs_le x; rw [hbv] at hx
  exact ereal_coe_mul_le_div h1m (le_sub_coe_iff.mpr hx)
private lemma fenchel_convex_pair {ψ : ℝ → ℝ≥0∞} {f : H → EReal}
    (hf : IsProperPotential f) (hus : IsUniformlySmoothWith ψ f)
    {u v : H} (huv : u ≠ v) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hu_fin : fenchelConjugate (innerₗ H) f u ≠ ⊤)
    (hv_fin : fenchelConjugate (innerₗ H) f v ≠ ⊤) {z : H} (hz : f z ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    ((⟪z, (1 - lam) • u + lam • v⟫_ℝ - (f z).toReal : ℝ) : EReal) +
      ((lam * (1 - lam) : ℝ) : EReal) *
        (EReal.toENNReal (((‖u - v‖ * t : ℝ) : EReal) - (ψ t : EReal)) : EReal) ≤
      (((1 - lam) * (fenchelConjugate (innerₗ H) f u).toReal +
        lam * (fenchelConjugate (innerₗ H) f v).toReal : ℝ) : EReal) := by
  have h1m := sub_pos.mpr hlam.2; set w := (1 - lam) • u + lam • v
  set L : ℝ := (1 - lam) * (fenchelConjugate (innerₗ H) f u).toReal +
    lam * (fenchelConjugate (innerₗ H) f v).toReal
  have hbase : ⟪z, w⟫_ℝ - (f z).toReal ≤ L := by
    have hfu := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hz hu_fin
    have hfv := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hz hv_fin
    rw [innerₗ_apply_apply] at hfu hfv
    rw [show ⟪z, w⟫_ℝ = (1 - lam) * ⟪z, u⟫_ℝ + lam * ⟪z, v⟫_ℝ by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]]
    dsimp only [L]
    linarith [mul_le_mul_of_nonneg_left hfu h1m.le, mul_le_mul_of_nonneg_left hfv hlam.1.le]
  rcases eq_or_ne (ψ t) ⊤ with hψ_top | hψ_fin
  · rw [hψ_top, EReal.coe_ennreal_top, EReal.sub_top, EReal.toENNReal_bot,
      EReal.coe_ennreal_zero, mul_zero, add_zero, EReal.coe_le_coe_iff]; exact hbase
  have huv_pos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv; let e : H := ‖u - v‖⁻¹ • (u - v)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr huv_pos.le),
      inv_mul_cancel₀ huv_pos.ne']
  have he_inner : ⟪e, u - v⟫_ℝ = ‖u - v‖ := by
    dsimp only [e]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ huv_pos.ne']
  set x : H := z + (lam * t) • e; set y : H := z - ((1 - lam) * t) • e
  have hcomb : (1 - lam) • x + lam • y = z := by dsimp only [x, y]; module
  have hdiff : x - y = t • e := by dsimp only [x, y]; module
  have hus_xy := hus hlam (x := x) (y := y) (by rwa [hcomb])
  rw [hcomb, hdiff, norm_smul, Real.norm_of_nonneg ht, he_norm, mul_one] at hus_xy
  have hfin_of (htop : f x = ⊤ ∨ f y = ⊤) : False :=
    EReal.add_ne_top hz (ereal_coe_mul_ennreal_ne_top (lam * (1 - lam)) hψ_fin) (top_le_iff.mp <| by
      rwa [EReal.coe_mul_add_coe_mul_eq_top h1m hlam.1 (hf.ne_bot x) (hf.ne_bot y) htop] at hus_xy)
  have hx_fin : f x ≠ ⊤ := hfin_of ∘ .inl; have hy_fin : f y ≠ ⊤ := hfin_of ∘ .inr
  rw [real_coe_weighted_eq hf.ne_bot hx_fin hy_fin lam, ← EReal.coe_toReal hz (hf.ne_bot z),
    ← EReal.coe_ennreal_toReal hψ_fin, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hus_xy
  have hfy_u := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_fin hu_fin
  have hfy_v := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hy_fin hv_fin
  rw [innerₗ_apply_apply] at hfy_u hfy_v
  have hid := inner_weighted_identity x y u v lam
  rw [hcomb, hdiff, real_inner_smul_left, he_inner] at hid
  rw [← EReal.coe_ennreal_toReal hψ_fin, ← EReal.coe_sub, EReal.real_coe_toENNReal,
    EReal.coe_ennreal_ofReal, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rcases le_or_gt (‖u - v‖ * t - (ψ t).toReal) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero, add_zero]; exact hbase
  · rw [max_eq_left hpos.le]; dsimp only [L]
    nlinarith [mul_le_mul_of_nonneg_left hfy_u h1m.le, mul_le_mul_of_nonneg_left hfy_v hlam.1.le]
/-- **Quantitative smoothness-to-convexity conjugation**: if $f$ is proper and uniformly smooth
with modulus $\psi$, then $f^*$ is uniformly convex with modulus $\psi^*$. -/
theorem isUniformlyConvexWith_fenchelConjugate_of_isUniformlySmoothWith
    {ψ : ℝ → ℝ≥0∞} {f : H → EReal} (hf : IsProperPotential f) (hus : IsUniformlySmoothWith ψ f) :
    IsUniformlyConvexWith (scalarConj ψ) (fenchelConjugate (innerₗ H) f) := by
  intro u v lam hlam; set w := (1 - lam) • u + lam • v; set fstar := fenchelConjugate (innerₗ H) f
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hnb (q : H) : fstar q ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀ q
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  rcases eq_or_ne (fstar u) ⊤ with hu | hu_fin; · exact le_weighted_of_top hlam hnb (.inl hu)
  rcases eq_or_ne (fstar v) ⊤ with hv | hv_fin; · exact le_weighted_of_top hlam hnb (.inr hv)
  rcases eq_or_ne u v with rfl | huv
  · rw [show w = u by dsimp only [w]; module, sub_self, norm_zero, scalarConj_zero,
      EReal.coe_ennreal_zero, mul_zero, add_zero, real_coe_weighted_eq hnb hu_fin hv_fin,
      show (1 - lam) * (fstar u).toReal + lam * (fstar u).toReal = (fstar u).toReal by ring,
      EReal.coe_toReal hu_fin (hnb u)]
  set L : ℝ := (1 - lam) * (fstar u).toReal + lam * (fstar v).toReal
  rw [real_coe_weighted_eq hnb hu_fin hv_fin lam]
  have hsc_le (z : H) (hz : f z ≠ ⊤) : scalarConj ψ ‖u - v‖ ≤
      ENNReal.ofReal ((L - (⟪z, w⟫_ℝ - (f z).toReal)) / (lam * (1 - lam))) :=
    scalarConj_le_iff.mpr fun t ht ↦ by
      have hp := fenchel_convex_pair hf hus huv hlam hu_fin hv_fin hz ht; rw [add_comm] at hp
      have hto := EReal.toENNReal_le_toENNReal (le_sub_coe_iff.mpr hp)
      rw [ereal_coe_mul_ennreal_toENNReal hprod, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hto
      rwa [ENNReal.ofReal_div_of_pos hprod, le_div_ofReal_iff hprod]
  have hsc_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsc_le z₀ hz₀)
  set c : ℝ := lam * (1 - lam) * (scalarConj ψ ‖u - v‖).toReal
  rw [show ((lam * (1 - lam) : ℝ) : EReal) * (scalarConj ψ ‖u - v‖ : EReal) = (c : EReal) by
    rw [← EReal.coe_ennreal_toReal hsc_ne_top, ← EReal.coe_mul]]
  refine le_sub_coe_iff.mp <| TauCeti.fenchelConjugate_le (innerₗ H) fun z ↦ ?_
  rw [innerₗ_apply_apply]
  rcases eq_or_ne (f z) ⊤ with hz_top | hz_fin; · rw [hz_top, EReal.sub_top]; exact bot_le
  have hreal_z : ⟪z, w⟫_ℝ - (f z).toReal ≤ L := by
    have h0 := fenchel_convex_pair hf hus huv hlam hu_fin hv_fin hz_fin le_rfl
    have hzero : EReal.toENNReal (((‖u - v‖ * 0 : ℝ) : EReal) - (ψ 0 : EReal)) = 0 := by simp
    rwa [hzero, EReal.coe_ennreal_zero, mul_zero, add_zero, EReal.coe_le_coe_iff] at h0
  have htr : (lam * (1 - lam)) * (scalarConj ψ ‖u - v‖).toReal ≤ L - (⟪z, w⟫_ℝ - (f z).toReal) := by
    have h := hsc_le z hz_fin; rw [ENNReal.ofReal_div_of_pos hprod, le_div_ofReal_iff hprod] at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hreal_z)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  conv_lhs => rw [← EReal.coe_toReal hz_fin (hf.ne_bot z)]
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp only [c]; linarith
/-- **Duality between uniform convexity and uniform smoothness**: proper, lsc, convex $f$ on a real
Hilbert space $H$ is uniformly convex iff $f^*$ is uniformly smooth. -/
theorem isUniformlyConvex_iff_isUniformlySmooth_fenchelConjugate [CompleteSpace H]
    {f : H → EReal} (hf : IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    IsUniformlyConvex f ↔ IsUniformlySmooth (fenchelConjugate (innerₗ H) f) := by
  have hreg := fenchelConjugate_innerₗ_regularity hf hconv hlsc
  refine ⟨fun huc ↦ ⟨hreg.1, hreg.2.1, scalarConj (uniformConvexityGauge f),
      tendsto_scalarConj_uniformConvexityGauge_div huc,
      isUniformlySmoothWith_fenchelConjugate_of_isUniformlyConvexWith hf
        (isUniformlyConvexWith_uniformConvexityGauge hf hconv)⟩,
    fun ⟨_, _, ψ, hlim, hus⟩ ↦ ⟨hf, scalarConj ψ,
      (isIncreasingModulus_scalarConj_of_tendsto hlim).1, ?_⟩⟩
  rw [← TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hf.ne_bot]
  exact isUniformlyConvexWith_fenchelConjugate_of_isUniformlySmoothWith hreg.1 hus
/-- **Symmetric duality**: proper, lsc, convex $f$ on a real Hilbert space $H$ is uniformly smooth
iff $f^*$ is uniformly convex. -/
theorem isUniformlySmooth_iff_isUniformlyConvex_fenchelConjugate [CompleteSpace H]
    {f : H → EReal} (hf : IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    IsUniformlySmooth f ↔ IsUniformlyConvex (fenchelConjugate (innerₗ H) f) := by
  have hreg := fenchelConjugate_innerₗ_regularity hf hconv hlsc
  rw [isUniformlyConvex_iff_isUniformlySmooth_fenchelConjugate hreg.1 hreg.2.1 hreg.2.2,
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hf.ne_bot]
end Duality

/-! ### Uniform Convexity vs Uniform Monotonicity of the Subdifferential -/
section SubdifferentialEquivalence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- **One-sided Bregman lower bound**: $f(x) + \langle y - x, u \rangle + \phi(\|x - y\|) \le f(y)$
when $f$ is uniformly convex with modulus $\phi$ and $u \in \partial f(x)$. -/
theorem add_le_of_mem_subdifferential_of_isUniformlyConvexWith {φ : ℝ → ℝ≥0∞} {f : H → EReal}
    (huc : IsUniformlyConvexWith φ f) {x y u : H} (hu : u ∈ subdifferential (innerₗ H) f x) :
    f x + (⟪y - x, u⟫_ℝ : EReal) + (φ ‖x - y‖ : EReal) ≤ f y := by
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu
  have hx := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  rcases eq_or_ne (f y) ⊤ with hy | hy; · rw [hy]; exact le_top
  have hstep (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ((1 - t : ℝ) : EReal) * (φ ‖x - y‖ : EReal) ≤
      (((f y).toReal - (f x).toReal - ⟪y - x, u⟫_ℝ : ℝ) : EReal) := by
    have hcomb := huc ht (x := x) (y := y); rw [real_coe_weighted_eq hbot hx hy t] at hcomb
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hu ((1 - t) • x + t • y)
    rw [innerₗ_apply_apply, show (1 - t) • x + t • y - x = t • (y - x) by module,
      real_inner_smul_left] at hsub
    have h1 := (add_le_add_left hsub _).trans hcomb
    have hpf := ne_top_right_of_add_mul_le_coe (ereal_coe_add_ne_bot hx (hbot x) _)
      (mul_pos ht.1 (sub_pos.mpr ht.2)) h1
    conv_lhs at h1 => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_ennreal_toReal hpf]
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_ennreal_toReal hpf, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact le_of_mul_le_mul_left (by linarith) ht.1
  have hpf : φ ‖x - y‖ ≠ ⊤ := fun hpt ↦ by
    have h1 := hstep (1 / 2) (by constructor <;> norm_num)
    rw [hpt, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (by norm_num)] at h1
    exact EReal.coe_ne_top _ (top_le_iff.mp h1)
  conv_lhs => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_ennreal_toReal hpf]
  conv_rhs => rw [← EReal.coe_toReal hy (hbot y)]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; by_contra! hlt
  set P : ℝ := (φ ‖x - y‖).toReal; set D : ℝ := (f x).toReal + ⟪y - x, u⟫_ℝ + P - (f y).toReal
  have hs_real (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (1 - t) * P ≤ (f y).toReal - (f x).toReal - ⟪y - x, u⟫_ℝ := by
    have hs := hstep t ht
    rwa [← EReal.coe_ennreal_toReal hpf, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hs
  have hP_pos : 0 < P := lt_of_le_of_ne ENNReal.toReal_nonneg fun hp0 ↦ by
    have := hs_real (1 / 2) (by constructor <;> norm_num); rw [← hp0] at this; linarith
  set t₀ : ℝ := min (1 / 2) (D / (2 * P))
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (div_pos (by dsimp only [D]; linarith)
    (by positivity)), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (D / (2 * P))) hP_pos.le
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hP_pos.ne'] at hle
  have := hs_real t₀ ht₀; dsimp only [D] at hle; linarith
/-- If $f$ is uniformly convex with modulus $\phi$, then $\partial f$ is monotone with $2\phi$. -/
theorem isMonotoneWithModulus_subdifferential_of_isUniformlyConvexWith
    {φ : ℝ → ℝ≥0∞} {f : H → EReal} (huc : IsUniformlyConvexWith φ f) :
    IsMonotoneWithModulus (fun t ↦ 2 * φ t) (subdifferential (innerₗ H) f) := by
  intro x y u v hu hv
  have h1 := add_le_of_mem_subdifferential_of_isUniformlyConvexWith huc hu (y := y)
  have h2 := add_le_of_mem_subdifferential_of_isUniformlyConvexWith huc hv (y := x)
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu
  have hx := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  have hy := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv
  have hpf : φ ‖x - y‖ ≠ ⊤ := fun hpt ↦ by
    rw [hpt, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (ereal_coe_add_ne_bot hx (hbot x) _)]
      at h1; exact hy (top_le_iff.mp h1)
  rw [norm_sub_rev] at h2
  rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hy (hbot y),
    ← EReal.coe_ennreal_toReal hpf, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [EReal.coe_ennreal_mul, show ((2 : ℝ≥0∞) : EReal) = ((2 : ℝ) : EReal) by norm_cast,
    ← EReal.coe_ennreal_toReal hpf, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have : ⟪x - y, u - v⟫_ℝ = -(⟪y - x, u⟫_ℝ + ⟪x - y, v⟫_ℝ) := by
    rw [show y - x = -(x - y) by abel, inner_neg_left, inner_sub_right]; ring
  linarith
/-- If $f$ is uniformly convex, then $\partial f$ is uniformly monotone with the convex, lower
semicontinuous, increasing modulus $2 \phi_f^{**}$. -/
theorem isMonotoneWithModulus_two_mul_biconj_subdifferential {f : H → EReal}
    (hf : IsUniformlyConvex f) :
    IsIncreasingModulus (fun t ↦ 2 * scalarConj (scalarConj (uniformConvexityGauge f)) t) ∧
      Convex ℝ {p : ℝ × ℝ |
        ((2 * scalarConj (scalarConj (uniformConvexityGauge f)) |p.1| : ℝ≥0∞) : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun t : ℝ ↦
        ((2 * scalarConj (scalarConj (uniformConvexityGauge f)) |t| : ℝ≥0∞) : EReal)) ∧
      IsMonotoneWithModulus (fun t ↦ 2 * scalarConj (scalarConj (uniformConvexityGauge f)) t)
        (subdifferential (innerₗ H) f) := by
  obtain ⟨hinc, hconv, hlsc, huc⟩ := isIncreasingModulus_scalarBiconj_uniformConvexityGauge hf
  let g : ℝ → ℝ≥0∞ := fun t ↦ scalarConj (scalarConj (uniformConvexityGauge f)) |t|
  have heq (t : ℝ) : ((2 * g t : ℝ≥0∞) : EReal) = ((2 : ℝ) : EReal) * (g t : EReal) := by
    rw [EReal.coe_ennreal_mul]; rfl
  refine ⟨hinc.const_mul two_ne_zero, ?_, fun x a ha ↦ ?_,
    isMonotoneWithModulus_subdifferential_of_isUniformlyConvexWith huc⟩
  · have hset : {p : ℝ × ℝ | ((2 * g p.1 : ℝ≥0∞) : EReal) ≤ p.2} =
        {p : ℝ × ℝ | ((2 : ℝ) : EReal) * (g p.1 : EReal) ≤ p.2} := by ext p; simp [heq]
    simpa only [g] using hset ▸ (TauCeti.convex_epigraph_coe_mul_iff (c := (2 : ℝ)) zero_lt_two
      (fun t : ℝ ↦ (g t : EReal))).mpr hconv
  · induction a with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe_ennreal _
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      have hlt : ((r / 2 : ℝ) : EReal) < (g x : EReal) := by
        by_contra! hle; have h2 := (EReal.coe_mul_le_coe_mul_iff zero_lt_two _ _).mpr hle
        rw [← EReal.coe_mul, mul_div_cancel₀ _ two_ne_zero, ← heq] at h2; exact not_lt_of_ge h2 ha
      filter_upwards [hlsc x _ hlt] with t ht
      change (r : EReal) < ((2 * g t : ℝ≥0∞) : EReal); rw [heq]; by_contra! hle
      have h2 := ereal_coe_mul_le_div zero_lt_two hle
      rw [← EReal.coe_mul, inv_mul_eq_div] at h2; exact not_lt_of_ge h2 ht
private lemma toReal_moreauYosida_tangent_le [CompleteSpace H] {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {τ : ℝ≥0} (hτ : 0 < τ) (u v : H) :
    (moreauYosida f τ u).toReal + ⟪(τ : ℝ)⁻¹ • (u - proximalOp f τ u), v - u⟫_ℝ ≤
      (moreauYosida f τ v).toReal := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let p := proximalOp f τ u; let q := proximalOp f τ v
  have hfq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalOp_mem_subdifferential hf hconv hlsc hτ u)
    (apply_proximalOp_ne_top hf hconv hlsc hτ v)
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hfq
  rw [toReal_moreauYosida_eq hf hconv hlsc hτ u, toReal_moreauYosida_eq hf hconv hlsc hτ v,
    real_inner_smul_left]
  have heq : (‖v - q‖ ^ 2 - ‖u - p‖ ^ 2) / (2 * τ) = (τ : ℝ)⁻¹ * ⟪u - p, v - u⟫_ℝ -
      (τ : ℝ)⁻¹ * ⟪u - p, q - p⟫_ℝ + ‖(v - u) - (q - p)‖ ^ 2 / (2 * τ) := by
    rw [show ‖v - q‖ ^ 2 - ‖u - p‖ ^ 2 = 2 * ⟪u - p, (v - u) - (q - p)⟫_ℝ +
      ‖(v - u) - (q - p)‖ ^ 2 by
      rw [show v - q = (u - p) + ((v - u) - (q - p)) by abel, norm_add_sq_real]; ring,
      inner_sub_right]; field_simp [hτ_pos.ne']
  dsimp only [p, q] at hfq heq ⊢
  linarith [sub_div (‖v - q‖ ^ 2) (‖u - p‖ ^ 2) (2 * (τ : ℝ)),
    show (0 : ℝ) ≤ ‖(v - u) - (q - p)‖ ^ 2 / (2 * τ) by positivity]
private lemma tendsto_proximalOp_nhdsGT_zero [CompleteSpace H] {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {w : H} (hw : f w ≠ ⊤) :
    Tendsto (fun τ : ℝ≥0 ↦ proximalOp f τ w) (𝓝[>] (0 : ℝ≥0)) (𝓝 w) := by
  have hlt : (((f w).toReal - 1 : ℝ) : EReal) < f w := by
    conv_rhs => rw [← EReal.coe_toReal hw (hf.ne_bot w)]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨ℓ, c, hminor, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hf.ne_bot hlt
  set B : ℝ := (f w).toReal - (ℓ w + c)
  have hbound (τ : ℝ≥0) (hτ : 0 < τ) :
      ‖w - proximalOp f τ w‖ ^ 2 ≤ 4 * (τ : ℝ) * max 0 B + 4 * (τ : ℝ) ^ 2 * ‖ℓ‖ ^ 2 := by
    have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; set p := proximalOp f τ w
    have hle1 : (f p).toReal + ‖w - p‖ ^ 2 / (2 * τ) ≤ (f w).toReal := by
      rw [← toReal_moreauYosida_eq hf hconv hlsc hτ w]
      exact EReal.toReal_le_toReal (TauCeti.moreauYosida_le_self f τ w)
        (moreauYosida_ne_bot hf hconv hlsc hτ w) hw
    have hmin_p : ℓ p + c ≤ (f p).toReal := by
      have h := hminor p
      rwa [← EReal.coe_toReal (apply_proximalOp_ne_top hf hconv hlsc hτ w) (hf.ne_bot p),
        EReal.coe_le_coe_iff] at h
    have hℓ_diff : ℓ w - ℓ p ≤ ‖ℓ‖ * ‖w - p‖ := by
      rw [← map_sub]; exact (le_abs_self _).trans (by simpa using ℓ.le_opNorm (w - p))
    have hmul : ‖w - p‖ ^ 2 / (4 * τ) ≤ B + (τ : ℝ) * ‖ℓ‖ ^ 2 := by
      have : (‖w - p‖ - 2 * (τ : ℝ) * ‖ℓ‖) ^ 2 / (4 * τ) =
          ‖w - p‖ ^ 2 / (4 * τ) - ‖ℓ‖ * ‖w - p‖ + (τ : ℝ) * ‖ℓ‖ ^ 2 := by field_simp; ring
      have : ‖w - p‖ ^ 2 / (2 * τ) - ‖w - p‖ ^ 2 / (4 * τ) = ‖w - p‖ ^ 2 / (4 * τ) := by
        field_simp; ring
      dsimp only [B]; linarith [show 0 ≤ (‖w - p‖ - 2 * (τ : ℝ) * ‖ℓ‖) ^ 2 / (4 * τ) by positivity]
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 * τ)
    have : 4 * (τ : ℝ) * (‖w - p‖ ^ 2 / (4 * τ)) = ‖w - p‖ ^ 2 := by field_simp
    nlinarith [le_max_right (0 : ℝ) B]
  rw [Metric.tendsto_nhds]; intro ε hε
  have h0 := (by fun_prop : Continuous fun τ : ℝ≥0 ↦
    4 * (τ : ℝ) * max 0 B + 4 * (τ : ℝ) ^ 2 * ‖ℓ‖ ^ 2).tendsto 0
  simp only [NNReal.coe_zero, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] at h0
  filter_upwards [self_mem_nhdsWithin,
    (h0.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with τ hτ hlt_ε
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [(hbound τ hτ).trans_lt hlt_ε, norm_nonneg (w - proximalOp f τ w)]
private lemma moreau_uniform_step [CompleteSpace H] {f : H → EReal}
    (hf : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {ρ : ℝ → ℝ≥0∞}
    (hmono : IsMonotoneWithModulus ρ (subdifferential (innerₗ H) f))
    {x y : H} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hxy : x ≠ y) {τ : ℝ≥0} (hτ : 0 < τ)
    (hda : ‖proximalOp f τ ((1 - lam / 2) • x + (lam / 2) • y) -
      ((1 - lam / 2) • x + (lam / 2) • y)‖ < ‖x - y‖ / 8)
    (hdb : ‖proximalOp f τ ((1 - (lam + 1) / 2) • x + ((lam + 1) / 2) • y) -
      ((1 - (lam + 1) / 2) • x + ((lam + 1) / 2) • y)‖ < ‖x - y‖ / 8) :
    ((moreauYosida f τ ((1 - lam) • x + lam • y)).toReal : EReal) +
      ((lam * (1 - lam) : ℝ) : EReal) * (ρ (‖x - y‖ / 4) : EReal) ≤
      (((1 - lam) * (f x).toReal + lam * (f y).toReal : ℝ) : EReal) := by
  have h1m := sub_pos.mpr hlam.2; have hprod := mul_pos hlam.1 h1m
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set T : ℝ := ‖x - y‖; have hT_pos : 0 < T := norm_sub_pos_iff.mpr hxy
  let c₁ : ℝ := lam / 2; let c₂ : ℝ := (lam + 1) / 2
  set a := (1 - c₁) • x + c₁ • y; set b := (1 - c₂) • x + c₂ • y; set z := (1 - lam) • x + lam • y
  let M : H → ℝ := fun w ↦ (moreauYosida f τ w).toReal
  let g : H → H := fun w ↦ (τ : ℝ)⁻¹ • (w - proximalOp f τ w)
  have htan (u v : H) : M u + ⟪g u, v - u⟫_ℝ ≤ M v :=
    toReal_moreauYosida_tangent_le hf hconv hlsc hτ u v
  have hdist_pab : T / 4 < ‖proximalOp f τ b - proximalOp f τ a‖ := by
    have hdiff : ‖b - a‖ = T / 2 := by
      rw [show b - a = (1 / 2 : ℝ) • (y - x) by dsimp only [a, b, c₁, c₂]; module, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_sub_rev]; dsimp only [T]; ring
    have htri := (norm_add_le (b - proximalOp f τ b)
      ((proximalOp f τ b - proximalOp f τ a) + (proximalOp f τ a - a))).trans
      (add_le_add_right (norm_add_le _ _) _)
    rw [show b - proximalOp f τ b + (proximalOp f τ b - proximalOp f τ a + (proximalOp f τ a - a))
      = b - a by abel, norm_sub_rev b (proximalOp f τ b)] at htri; linarith
  have hδ_cont : Continuous fun s : ℝ ↦
      ‖proximalOp f τ ((1 - s) • x + s • y) - proximalOp f τ a‖ :=
    (((lipschitzWith_one_proximalOp hf hconv hlsc hτ).continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).sub continuous_const).norm
  obtain ⟨s', hs'_mem, hs'_eq⟩ := intermediate_value_Icc
    (show c₁ ≤ c₂ by dsimp only [c₁, c₂]; linarith) hδ_cont.continuousOn
    ⟨by dsimp only [a]; rw [sub_self, norm_zero]; positivity, hdist_pab.le⟩
  set b' : H := (1 - s') • x + s' • y
  have hθ_pos : 0 < s' - c₁ := sub_pos.mpr <| lt_of_le_of_ne hs'_mem.1 fun heq ↦ by
    rw [← heq] at hs'_eq; dsimp only [a] at hs'_eq; rw [sub_self, norm_zero] at hs'_eq; linarith
  have hθ_le : s' - c₁ ≤ 1 / 2 := by have := hs'_mem.2; dsimp only [c₁, c₂] at *; linarith
  have hcomb_M : lam * (1 - lam) / 2 * ⟪g b - g a, y - x⟫_ℝ ≤
      (1 - lam) * M x + lam * M y - M z := by
    have h1 := htan a x; have h2 := htan z a; have h3 := htan z b; have h4 := htan b y
    rw [show x - a = (-c₁) • (y - x) by dsimp only [a]; module, real_inner_smul_right] at h1
    rw [show a - z = (-c₁) • (y - x) by dsimp only [a, z, c₁]; module, real_inner_smul_right] at h2
    rw [show b - z = ((1 - lam) / 2) • (y - x) by dsimp only [b, z, c₂]; module,
      real_inner_smul_right] at h3
    rw [show y - b = ((1 - lam) / 2) • (y - x) by dsimp only [b, c₂]; module,
      real_inner_smul_right] at h4
    rw [inner_sub_left]; dsimp only [c₁] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_left
        (by linarith : M z - M x ≤ (lam / 2) * (⟪g a, y - x⟫_ℝ + ⟪g z, y - x⟫_ℝ)) h1m.le,
      mul_le_mul_of_nonneg_left
        (by linarith : ((1 - lam) / 2) * (⟪g z, y - x⟫_ℝ + ⟪g b, y - x⟫_ℝ) ≤ M y - M z) hlam.1.le]
  have hmono_b : ⟪g b' - g a, y - x⟫_ℝ ≤ ⟪g b - g a, y - x⟫_ℝ := by
    rcases eq_or_lt_of_le hs'_mem.2 with rfl | hlt; · exact le_rfl
    have hgb : 0 ≤ ⟪g b - g b', b - b'⟫_ℝ := by
      have ht1 := htan b' b; have ht2 := htan b b'
      rw [show b' - b = -(b - b') by abel, inner_neg_right] at ht2; rw [inner_sub_left]; linarith
    rw [show b - b' = (c₂ - s') • (y - x) by dsimp only [b, b']; module,
      real_inner_smul_right] at hgb
    have hnn := nonneg_of_mul_nonneg_right hgb (sub_pos.mpr hlt)
    rw [inner_sub_left] at hnn; rw [inner_sub_left, inner_sub_left]; linarith
  have hinner_θ : (s' - c₁) * ⟪g b' - g a, y - x⟫_ℝ =
      ⟪proximalOp f τ b' - proximalOp f τ a, g b' - g a⟫_ℝ + (τ : ℝ) * ‖g b' - g a‖ ^ 2 := by
    rw [← real_inner_smul_right,
      show (s' - c₁) • (y - x) = (proximalOp f τ b' - proximalOp f τ a) + (τ : ℝ) • (g b' - g a) by
        dsimp only [g]; rw [← smul_sub, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul]
        dsimp only [b', a]; module,
      inner_add_right, real_inner_comm (g b' - g a), real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hsub_mono := hmono (smul_sub_proximalOp_mem_subdifferential hf hconv hlsc hτ b')
    (smul_sub_proximalOp_mem_subdifferential hf hconv hlsc hτ a)
  change (ρ ‖proximalOp f τ b' - proximalOp f τ a‖ : EReal) ≤
    (⟪proximalOp f τ b' - proximalOp f τ a, g b' - g a⟫_ℝ : EReal) at hsub_mono
  rw [show ‖proximalOp f τ b' - proximalOp f τ a‖ = T / 4 from hs'_eq] at hsub_mono
  have hfin : ρ (T / 4) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top] at hsub_mono; exact EReal.coe_ne_top _ (top_le_iff.mp ‹_›)
  rw [← EReal.coe_ennreal_toReal hfin, EReal.coe_le_coe_iff] at hsub_mono
  have hba'_ge : (ρ (T / 4)).toReal ≤ (s' - c₁) * ⟪g b' - g a, y - x⟫_ℝ := by
    nlinarith [mul_nonneg hτ_pos.le (sq_nonneg ‖g b' - g a‖)]
  have hMx := EReal.toReal_le_toReal (TauCeti.moreauYosida_le_self f τ x)
    (moreauYosida_ne_bot hf hconv hlsc hτ x) hx
  have hMy := EReal.toReal_le_toReal (TauCeti.moreauYosida_le_self f τ y)
    (moreauYosida_ne_bot hf hconv hlsc hτ y) hy
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hnn_yx : 0 ≤ ⟪g b' - g a, y - x⟫_ℝ := by nlinarith [le_trans ENNReal.toReal_nonneg hba'_ge]
  dsimp only [M] at hcomb_M ⊢
  nlinarith [mul_le_mul_of_nonneg_left
      (by nlinarith : (ρ (T / 4)).toReal ≤ 1 / 2 * ⟪g b - g a, y - x⟫_ℝ) hprod.le,
    mul_le_mul_of_nonneg_left hMx h1m.le, mul_le_mul_of_nonneg_left hMy hlam.1.le]
/-- **Quantitative converse**: if proper, lsc, convex $f$ has $\partial f$ monotone with modulus
$\rho$ ($\rho(0) = 0$), then $f$ is uniformly convex with modulus $t \mapsto \rho(t / 4)$. -/
theorem isUniformlyConvexWith_of_isMonotoneWithModulus_subdifferential [CompleteSpace H]
    {f : H → EReal} (hf : IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {ρ : ℝ → ℝ≥0∞} (hρ0 : ρ 0 = 0)
    (hmono : IsMonotoneWithModulus ρ (subdifferential (innerₗ H) f)) :
    IsUniformlyConvexWith (fun t ↦ ρ (t / 4)) f := by
  intro x y lam hlam; have hprod := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  rcases eq_or_ne (f x) ⊤ with hxt | hx; · exact le_weighted_of_top hlam hf.ne_bot (.inl hxt)
  rcases eq_or_ne (f y) ⊤ with hyt | hy; · exact le_weighted_of_top hlam hf.ne_bot (.inr hyt)
  rcases eq_or_ne x y with rfl | hxy
  · dsimp only; rw [show (1 - lam) • x + lam • x = x by module, sub_self, norm_zero, zero_div, hρ0,
      EReal.coe_ennreal_zero, mul_zero, add_zero, real_coe_weighted_eq hf.ne_bot hx hx lam,
      show (1 - lam) * (f x).toReal + lam * (f x).toReal = (f x).toReal by ring,
      EReal.coe_toReal hx (hf.ne_bot x)]
  have hT_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hsmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0,
      ‖proximalOp f τ ((1 - s) • x + s • y) - ((1 - s) • x + s • y)‖ < ‖x - y‖ / 8 :=
    (Metric.tendsto_nhds.mp (tendsto_proximalOp_nhdsGT_zero hf hconv hlsc
      (seg_ne_top_of_convex hconv hx hy hs)) (‖x - y‖ / 8) (by positivity)).mono fun _ h ↦ by
        rwa [dist_eq_norm] at h
  have hsmall_a := hsmall (lam / 2) ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hsmall_b := hsmall ((lam + 1) / 2) ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hz_dom := seg_ne_top_of_convex hconv hx hy ⟨hlam.1.le, hlam.2.le⟩ (s := lam)
  have hself : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0, (0 : ℝ≥0) < τ := self_mem_nhdsWithin
  rw [real_coe_weighted_eq hf.ne_bot hx hy lam]
  have hfin : ρ (‖x - y‖ / 4) ≠ ⊤ := by
    obtain ⟨τ, hτ_pos, hda, hdb⟩ := (hself.and (hsmall_a.and hsmall_b)).exists
    exact ne_top_right_of_add_mul_le_coe (EReal.coe_ne_bot _) hprod
      (moreau_uniform_step hf hconv hlsc hmono hx hy hlam hxy hτ_pos hda hdb)
  set z := (1 - lam) • x + lam • y; rw [toReal_add_mul_le hz_dom (hf.ne_bot z) hfin]
  refine le_of_forall_lt fun r hr ↦ ?_
  set r' : ℝ := r - lam * (1 - lam) * (ρ (‖x - y‖ / 4)).toReal
  have hr' : (r' : EReal) < f z := by
    rw [← EReal.coe_toReal hz_dom (hf.ne_bot z), EReal.coe_lt_coe_iff]; dsimp only [r']; linarith
  have hev_z := (tendsto_proximalOp_nhdsGT_zero hf hconv hlsc hz_dom).eventually (hlsc z _ hr')
  obtain ⟨τ, hτ_pos, hda, hdb, hfz⟩ := (hself.and (hsmall_a.and (hsmall_b.and hev_z))).exists
  have hτ_b := moreau_uniform_step hf hconv hlsc hmono hx hy hlam hxy hτ_pos hda hdb
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff, toReal_moreauYosida_eq hf hconv hlsc hτ_pos z] at hτ_b
  change (r' : EReal) < f (proximalOp f τ z) at hfz
  rw [← EReal.coe_toReal (apply_proximalOp_ne_top hf hconv hlsc hτ_pos z) (hf.ne_bot _),
    EReal.coe_lt_coe_iff] at hfz
  have : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ_pos; dsimp only [r'] at hfz
  linarith [show (0 : ℝ) ≤ ‖z - proximalOp f τ z‖ ^ 2 / (2 * τ) by positivity]
/-- **Subdifferential characterization of uniform convexity**: proper, lsc, convex $f$ on a real
Hilbert space $H$ is uniformly convex iff $\partial f$ is uniformly monotone. -/
theorem isUniformlyConvex_iff_isUniformlyMonotone_subdifferential [CompleteSpace H]
    {f : H → EReal} (hf : IsProperPotential f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    IsUniformlyConvex f ↔ IsUniformlyMonotone (subdifferential (innerₗ H) f) :=
  ⟨fun huc ↦ let ⟨hinc, _, _, hmono⟩ := isMonotoneWithModulus_two_mul_biconj_subdifferential huc
      ⟨_, hinc.1, hmono⟩,
   fun ⟨ρ, hρ, hmono⟩ ↦ ⟨hf, fun t ↦ ρ (t / 4), hρ.comp_div (by norm_num : (0 : ℝ) < 4),
    isUniformlyConvexWith_of_isMonotoneWithModulus_subdifferential hf hconv hlsc hρ.1 hmono⟩⟩
end SubdifferentialEquivalence

/-! ### Non-Vacuity and Sharpness Witnesses -/
section ModulusWitnesses
/-- The quadratic modulus $t \mapsto t^2 / 2$ is an increasing modulus. -/
theorem isIncreasingModulus_half_sq : IsIncreasingModulus (fun t ↦ ENNReal.ofReal (t ^ 2 / 2)) :=
  ⟨⟨by simp, fun _ ht ↦ ENNReal.ofReal_pos.mpr (by positivity)⟩,
    fun a ha _ _ hab ↦ ENNReal.ofReal_le_ofReal (by have : 0 ≤ a := ha; nlinarith)⟩
/-- The quadratic modulus $t \mapsto t^2$ is an increasing modulus. -/
theorem isIncreasingModulus_sq : IsIncreasingModulus (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)) :=
  ⟨⟨by simp, fun _ ht ↦ ENNReal.ofReal_pos.mpr (by positivity)⟩,
    fun a ha _ _ hab ↦ ENNReal.ofReal_le_ofReal (by have : 0 ≤ a := ha; nlinarith)⟩
/-- The zero function fails `IsModulus`. -/
theorem not_isModulus_zero : ¬ IsModulus (0 : ℝ → ℝ≥0∞) :=
  fun ⟨_, h⟩ ↦ lt_irrefl 0 (h 1 zero_lt_one)
/-- Separation witness: there exists a modulus that is not increasing on $[0, \infty)$. -/
theorem exists_isModulus_not_isIncreasingModulus :
    ∃ φ : ℝ → ℝ≥0∞, IsModulus φ ∧ ¬ IsIncreasingModulus φ := by
  classical
  refine ⟨fun t ↦ if t = 0 then 0 else if t = 1 then 2 else 1, ⟨by simp, fun t ht ↦ ?_⟩,
    fun ⟨_, hm⟩ ↦ ?_⟩
  · change 0 < (if t = 0 then (0 : ℝ≥0∞) else if t = 1 then 2 else 1); split_ifs <;> simp_all
  · have h := hm (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    norm_num at h
end ModulusWitnesses

section OperatorAndFunctionWitnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- The identity operator `MonotoneOperator.ofFun id` is uniformly monotone. -/
theorem isUniformlyMonotone_ofFun_id : IsUniformlyMonotone (ofFun (id : H → H)) :=
  ⟨fun t ↦ ENNReal.ofReal (t ^ 2), isIncreasingModulus_sq.1, fun _ _ _ _ hu hv ↦ by
    rw [MonotoneOperator.mem_ofFun_iff] at hu hv; subst hu; subst hv
    rw [EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _), real_inner_self_eq_norm_sq]⟩
/-- On any nontrivial real inner product space, the zero operator is not uniformly monotone. -/
theorem not_isUniformlyMonotone_ofFun_zero [Nontrivial H] :
    ¬ IsUniformlyMonotone (ofFun (0 : H → H)) := fun h ↦
  let ⟨x, hx⟩ := exists_ne (0 : H); by simpa using h.pos_inner (x := x) (y := 0) rfl rfl hx
/-- The contraction $x \mapsto \frac{1}{2} x$ is uniformly firmly nonexpansive. -/
theorem isUniformlyFirmlyNonexpansive_half_smul :
    IsUniformlyFirmlyNonexpansive (fun x : H ↦ (1 / 2 : ℝ) • x) :=
  ⟨fun t ↦ ENNReal.ofReal (t ^ 2), isIncreasingModulus_sq.1, fun x y ↦ by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _), ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      real_inner_smul_left, real_inner_self_eq_norm_sq]; ring_nf; rfl⟩
/-- On any nontrivial real inner product space, `id` is not uniformly firmly nonexpansive. -/
theorem not_isUniformlyFirmlyNonexpansive_id [Nontrivial H] :
    ¬ IsUniformlyFirmlyNonexpansive (id : H → H) := by
  rintro ⟨φ, hφ, hfirm⟩; obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h := hfirm x 0; simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq] at h
  exact not_lt_of_ge (ereal_coe_add_le_coe_add (by rwa [add_zero]) : (φ ‖x‖ : EReal) ≤ 0)
    (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (hφ.2 _ (norm_pos_iff.mpr hx)))
private lemma quad_combo_identity (x y : H) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - lam) • x + lam • y‖ ^ 2 + lam * (1 - lam) * ‖x - y‖ ^ 2 =
      (1 - lam) * ‖x‖ ^ 2 + lam * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hlam.2.le), Real.norm_of_nonneg hlam.1.le,
    real_inner_smul_left, real_inner_smul_right]; ring
/-- The quadratic energy $q(x) = \frac{1}{2} \|x\|^2$ is uniformly convex with modulus $t^2 / 2$. -/
theorem isUniformlyConvexWith_half_norm_sq : IsUniformlyConvexWith
    (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2)) (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  intro x y _ hlam; dsimp only
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity : 0 ≤ ‖x - y‖ ^ 2 / 2), ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [quad_combo_identity x y hlam]
/-- The quadratic energy $q(x) = \frac{1}{2} \|x\|^2$ is uniformly smooth with modulus $t^2 / 2$. -/
theorem isUniformlySmoothWith_half_norm_sq : IsUniformlySmoothWith
    (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2)) (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  intro x y _ hlam _; dsimp only
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity : 0 ≤ ‖x - y‖ ^ 2 / 2), ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [quad_combo_identity x y hlam]
/-- The quadratic energy $q(x) = \frac{1}{2} \|x\|^2$ is uniformly convex. -/
theorem isUniformlyConvex_half_norm_sq :
    IsUniformlyConvex (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, _, isIncreasingModulus_half_sq.1,
    isUniformlyConvexWith_half_norm_sq⟩
/-- The quadratic energy $q(x) = \frac{1}{2} \|x\|^2$ is uniformly smooth. -/
theorem isUniformlySmooth_half_norm_sq :
    IsUniformlySmooth (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    isUniformlyConvexWith_half_norm_sq.convex_epigraph, _, ?_, isUniformlySmoothWith_half_norm_sq⟩
  have h0 := (ENNReal.continuous_ofReal.comp (continuous_id.div_const 2)).tendsto 0
  simp only [Function.comp_apply, id_eq, zero_div, ENNReal.ofReal_zero] at h0
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Function.comp_apply, sq, mul_div_assoc, ENNReal.ofReal_mul ht.le,
    ennreal_mul_div_cancel_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
/-- On any nontrivial real inner product space, the zero potential is NOT uniformly convex. -/
theorem not_isUniformlyConvex_zero [Nontrivial H] : ¬ IsUniformlyConvex (fun _ : H ↦ (0 : EReal)) :=
  fun ⟨_, φ, hφ, huc⟩ ↦ let ⟨x, hx⟩ := exists_ne (0 : H)
  have h := huc (x := x) (y := 0) (lam := 1 / 2) (by constructor <;> norm_num)
  by simp only [sub_zero, zero_add, mul_zero] at h; exact not_lt_of_ge h
      (EReal.mul_pos (EReal.coe_pos.mpr (by norm_num))
        (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (hφ.2 _ (norm_pos_iff.mpr hx))))
/-- The zero potential is uniformly smooth. -/
theorem isUniformlySmooth_zero : IsUniformlySmooth (fun _ : H ↦ (0 : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, by
    have hset : {p : H × ℝ | (0 : EReal) ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by ext ⟨_, r⟩; simp
    rw [hset]; exact convex_univ.prod (convex_Ici 0), 0, by simp, fun _ _ _ _ _ ↦ by simp⟩
/-- The indicator $\iota_{\{0\}}$ is uniformly convex (with $0$ at $0$ and $\infty$ elsewhere). -/
theorem isUniformlyConvex_charIndicator_zero : IsUniformlyConvex (charIndicator ({0} : Set H)) := by
  have hnb := charIndicator_ne_bot ({0} : Set H)
  refine ⟨⟨hnb, 0, by simp⟩, fun t ↦ if t = 0 then 0 else ⊤,
    ⟨by simp, fun t ht ↦ by simp [ht.ne']⟩, fun x y _ hlam ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy; · simp
    exact le_weighted_of_top hlam hnb (.inr (charIndicator_of_notMem (by simp [hy])))
  · exact le_weighted_of_top hlam hnb (.inl (charIndicator_of_notMem (by simp [hx])))
/-- On any nontrivial real inner product space, $\iota_{\{0\}}$ is NOT uniformly smooth. -/
theorem not_isUniformlySmooth_charIndicator_zero [Nontrivial H] :
    ¬ IsUniformlySmooth (charIndicator ({0} : Set H)) := fun hus ↦ let ⟨x, hx⟩ := exists_ne (0 : H)
  ne_top_of_isUniformlySmooth hus x (charIndicator_of_notMem (by simp [hx]))
end OperatorAndFunctionWitnesses
end VariationalAnalysis
