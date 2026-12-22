module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Moduli of Continuity and Second-Order Smoothness on $[0, 1]^2$

Bivariate first- and second-order moduli of continuity for continuous real-valued functions on
`unitInterval × unitInterval` ($I^2 = [0, 1]^2$):

- `ContinuousMap.bivariateCompleteModulus`, `ContinuousMap.bivariateEuclideanModulus`:
  complete box and Euclidean moduli of continuity $\omega(f; \delta_1, \delta_2)$ and
  $\omega(f; \delta)$ on $I^2$, with monotonicity and dilation bounds.
- `ContinuousMap.partialModulusFst`, `ContinuousMap.partialModulusSnd`:
  partial moduli of continuity $\omega^1(f; \delta_1)$ and $\omega^2(f; \delta_2)$ on $I^2$,
  with linear-distance bounds.
- `ContinuousMap.bivariateSecondModulus`:
  second-order modulus of smoothness $\omega_2(f; \delta)$ on $I^2$, with affine invariance,
  coordinate reflections, and quadratic scale dilation
  $\omega_2(f; \lambda \delta) \le (1 + \lambda)^2 \omega_2(f; \delta)$.

## Main declarations

- `ContinuousMap.bivariateCompleteModulus`,
  `ContinuousMap.bivariateCompleteModulus_mul_le`,
  `ContinuousMap.abs_sub_le_mul_bivariateCompleteModulus`.
- `ContinuousMap.bivariateEuclideanModulus`,
  `ContinuousMap.abs_sub_le_bivariateEuclideanModulus`.
- `ContinuousMap.partialModulusFst`, `ContinuousMap.partialModulusSnd`,
  `ContinuousMap.abs_sub_fst_le_mul_partialModulusFst`,
  `ContinuousMap.abs_sub_snd_le_mul_partialModulusSnd`.
- `ContinuousMap.bivariateSecondModulus`,
  `ContinuousMap.bivariateSecondModulus_sub_affine`,
  `ContinuousMap.bivariateSecondModulus_nat_mul_le`,
  `ContinuousMap.bivariateSecondModulus_mul_le`.

## References

* Jaspreet Kaur, Meenu Goyal, Khursheed J. Ansari, *Fractional $\alpha$-Bernstein-Kantorovich
  operators of order $\beta$: A new construction and approximation results*, arXiv:2409.17594
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ContinuousMap

open Filter Topology

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private lemma exists_intermediate_unitInterval {x y : unitInterval} {d₁ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hxy : |(x : ℝ) - (y : ℝ)| ≤ d₁ + d₂) :
    ∃ z : unitInterval, |(x : ℝ) - (z : ℝ)| ≤ d₁ ∧ |(z : ℝ) - (y : ℝ)| ≤ d₂ := by
  by_cases hsum : d₁ + d₂ = 0
  · have hxy0 : (x : ℝ) = (y : ℝ) := sub_eq_zero.mp (abs_nonpos_iff.mp (hsum ▸ hxy))
    refine ⟨x, ?_, ?_⟩ <;> simp [hxy0, hd₁, hd₂]
  · have hpos : 0 < d₁ + d₂ := lt_of_le_of_ne (add_nonneg hd₁ hd₂) (Ne.symm hsum)
    let t : ℝ := d₁ / (d₁ + d₂)
    have ht0 : 0 ≤ t := div_nonneg hd₁ hpos.le
    have h1t : 1 - t = d₂ / (d₁ + d₂) := by
      dsimp [t]
      rw [one_sub_div hpos.ne', add_sub_cancel_left]
    have ht1 : 0 ≤ 1 - t := h1t ▸ div_nonneg hd₂ hpos.le
    have hz_mem : (1 - t) * (x : ℝ) + t * (y : ℝ) ∈ unitInterval :=
      convex_Icc (0 : ℝ) 1 x.property y.property ht1 ht0 (by ring)
    refine ⟨⟨(1 - t) * (x : ℝ) + t * (y : ℝ), hz_mem⟩, ?_, ?_⟩
    · have heq : (x : ℝ) - ((1 - t) * (x : ℝ) + t * (y : ℝ)) = t * ((x : ℝ) - (y : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_left hxy ht0).trans_eq (div_mul_cancel₀ d₁ hpos.ne')
    · have heq : ((1 - t) * (x : ℝ) + t * (y : ℝ)) - (y : ℝ) =
          (1 - t) * ((x : ℝ) - (y : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg ht1, h1t]
      exact (mul_le_mul_of_nonneg_left hxy (div_nonneg hd₂ hpos.le)).trans_eq
        (div_mul_cancel₀ d₂ hpos.ne')

private lemma nat_mul_dilation_of_subadd {ω : ℝ → ℝ}
    (hadd : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ω (a + b) ≤ ω a + ω b)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) : ω (m * δ) ≤ m * ω δ := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Nat.cast_add, Nat.cast_one, add_one_mul, add_one_mul]
    exact (hadd (mul_nonneg (Nat.cast_nonneg m) hδ) hδ).trans (add_le_add ih le_rfl)

private lemma real_mul_dilation_of_subadd {ω : ℝ → ℝ} (hnn : ∀ d, 0 ≤ ω d)
    (hmono : Monotone ω) (hadd : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ω (a + b) ≤ ω a + ω b)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) : ω (lam * δ) ≤ (1 + lam) * ω δ := by
  have h1 : lam * δ ≤ ((1 + ⌊lam⌋₊ : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.lt_floor_add_one lam]) hδ.le
  have h2 := (hmono h1).trans (nat_mul_dilation_of_subadd hadd (by omega : 1 ≤ 1 + ⌊lam⌋₊) hδ.le)
  rw [Nat.cast_add, Nat.cast_one] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.floor_le hlam)) (hnn δ))

section FirstOrderModuli

/-- Complete box modulus of continuity $\omega(f; \delta_1, \delta_2)$ of
$f \in C([0, 1]^2, \mathbb{R})$. -/
noncomputable def bivariateCompleteModulus
    (f : C(unitInterval × unitInterval, ℝ)) (δ₁ δ₂ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ p q : unitInterval × unitInterval,
    |(p.1 : ℝ) - (q.1 : ℝ)| ≤ δ₁ ∧ |(p.2 : ℝ) - (q.2 : ℝ)| ≤ δ₂ ∧ r = |f p - f q|})

/-- Definitional unfolding of `ContinuousMap.bivariateCompleteModulus`. -/
lemma bivariateCompleteModulus_def (f : C(unitInterval × unitInterval, ℝ)) (δ₁ δ₂ : ℝ) :
    f.bivariateCompleteModulus δ₁ δ₂ =
      sSup ({0} ∪ {r : ℝ | ∃ p q : unitInterval × unitInterval,
        |(p.1 : ℝ) - (q.1 : ℝ)| ≤ δ₁ ∧ |(p.2 : ℝ) - (q.2 : ℝ)| ≤ δ₂ ∧
        r = |f p - f q|}) := rfl

private lemma bddAbove_bivariateCompleteModulusSet
    (f : C(unitInterval × unitInterval, ℝ)) (δ₁ δ₂ : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ p q : unitInterval × unitInterval,
      |(p.1 : ℝ) - (q.1 : ℝ)| ≤ δ₁ ∧ |(p.2 : ℝ) - (q.2 : ℝ)| ≤ δ₂ ∧ r = |f p - f q|}) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro r (rfl | ⟨p, q, _, _, rfl⟩)
  · positivity
  · have hp : |f p| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm p
    have hq : |f q| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm q
    linarith [abs_sub_le_add_abs (f p) (f q)]

/-- Vanishing $\omega(f; \delta_1, \delta_2) = 0$ when $\delta_1 < 0$. -/
@[simp, grind =]
theorem bivariateCompleteModulus_of_neg_left (f : C(unitInterval × unitInterval, ℝ))
    {δ₁ : ℝ} (hδ₁ : δ₁ < 0) (δ₂ : ℝ) :
    f.bivariateCompleteModulus δ₁ δ₂ = 0 := by
  rw [bivariateCompleteModulus_def]
  have hemp : {r : ℝ | ∃ p q : unitInterval × unitInterval,
      |(p.1 : ℝ) - (q.1 : ℝ)| ≤ δ₁ ∧ |(p.2 : ℝ) - (q.2 : ℝ)| ≤ δ₂ ∧ r = |f p - f q|} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨p, q, h1, _, _⟩
    linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
  rw [hemp, Set.union_empty, csSup_singleton]

/-- Vanishing $\omega(f; \delta_1, \delta_2) = 0$ when $\delta_2 < 0$. -/
@[simp, grind =]
theorem bivariateCompleteModulus_of_neg_right (f : C(unitInterval × unitInterval, ℝ))
    (δ₁ : ℝ) {δ₂ : ℝ} (hδ₂ : δ₂ < 0) :
    f.bivariateCompleteModulus δ₁ δ₂ = 0 := by
  rw [bivariateCompleteModulus_def]
  have hemp : {r : ℝ | ∃ p q : unitInterval × unitInterval,
      |(p.1 : ℝ) - (q.1 : ℝ)| ≤ δ₁ ∧ |(p.2 : ℝ) - (q.2 : ℝ)| ≤ δ₂ ∧ r = |f p - f q|} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨p, q, _, h2, _⟩
    linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
  rw [hemp, Set.union_empty, csSup_singleton]

/-- Vanishing $\omega(f; 0, 0) = 0$. -/
@[simp, grind =]
theorem bivariateCompleteModulus_zero_zero (f : C(unitInterval × unitInterval, ℝ)) :
    f.bivariateCompleteModulus 0 0 = 0 := by
  rw [bivariateCompleteModulus_def]
  refine le_antisymm (csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_)
    (le_csSup (bddAbove_bivariateCompleteModulusSet f 0 0) (Set.mem_union_left _ rfl))
  rintro r (rfl | ⟨p, q, h1, h2, rfl⟩)
  · exact le_rfl
  · have hpq : p = q := Prod.ext
      (Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h1)))
      (Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h2)))
    simp [hpq]

/-- Nonnegativity $0 \le \omega(f; \delta_1, \delta_2)$. -/
theorem bivariateCompleteModulus_nonneg (f : C(unitInterval × unitInterval, ℝ)) (δ₁ δ₂ : ℝ) :
    0 ≤ f.bivariateCompleteModulus δ₁ δ₂ :=
  le_csSup (bddAbove_bivariateCompleteModulusSet f δ₁ δ₂) (Set.mem_union_left _ rfl)

/-- Monotonicity of $\omega(f; \delta_1, \delta_2)$ in both arguments. -/
theorem bivariateCompleteModulus_mono (f : C(unitInterval × unitInterval, ℝ))
    {δ₁ δ₁' δ₂ δ₂' : ℝ} (h₁ : δ₁ ≤ δ₁') (h₂ : δ₂ ≤ δ₂') :
    f.bivariateCompleteModulus δ₁ δ₂ ≤ f.bivariateCompleteModulus δ₁' δ₂' := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨p, q, hp1, hp2, rfl⟩)
  · exact f.bivariateCompleteModulus_nonneg δ₁' δ₂'
  · exact le_csSup (bddAbove_bivariateCompleteModulusSet f δ₁' δ₂')
      (Set.mem_union_right _ ⟨p, q, hp1.trans h₁, hp2.trans h₂, rfl⟩)

/-- Pointwise oscillation bound $|f(p) - f(q)| \le \omega(f; \delta_1, \delta_2)$. -/
theorem abs_sub_le_bivariateCompleteModulus (f : C(unitInterval × unitInterval, ℝ))
    {p q : unitInterval × unitInterval} {δ₁ δ₂ : ℝ}
    (h₁ : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ δ₁) (h₂ : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ δ₂) :
    |f p - f q| ≤ f.bivariateCompleteModulus δ₁ δ₂ :=
  le_csSup (bddAbove_bivariateCompleteModulusSet f δ₁ δ₂)
    (Set.mem_union_right _ ⟨p, q, h₁, h₂, rfl⟩)

private lemma bivariateCompleteModulus_add_left (f : C(unitInterval × unitInterval, ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (δ₂ : ℝ) :
    f.bivariateCompleteModulus (a + b) δ₂ ≤
      f.bivariateCompleteModulus a δ₂ + f.bivariateCompleteModulus b δ₂ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨p, q, h1, h2, rfl⟩)
  · exact add_nonneg (f.bivariateCompleteModulus_nonneg a δ₂)
      (f.bivariateCompleteModulus_nonneg b δ₂)
  · obtain ⟨z, hxz, hzy⟩ := exists_intermediate_unitInterval ha hb h1
    have htri := abs_add_le (f p - f (z, p.2)) (f (z, p.2) - f q)
    rw [show (f p - f (z, p.2)) + (f (z, p.2) - f q) = f p - f q by ring] at htri
    have b1 := f.abs_sub_le_bivariateCompleteModulus (p := p) (q := (z, p.2)) hxz
      (by simp only [sub_self, abs_zero]; exact (abs_nonneg _).trans h2)
    have b2 := f.abs_sub_le_bivariateCompleteModulus (p := (z, p.2)) (q := q) hzy h2
    linarith

private lemma bivariateCompleteModulus_add_right (f : C(unitInterval × unitInterval, ℝ))
    (δ₁ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f.bivariateCompleteModulus δ₁ (a + b) ≤
      f.bivariateCompleteModulus δ₁ a + f.bivariateCompleteModulus δ₁ b := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨p, q, h1, h2, rfl⟩)
  · exact add_nonneg (f.bivariateCompleteModulus_nonneg δ₁ a)
      (f.bivariateCompleteModulus_nonneg δ₁ b)
  · obtain ⟨z, hyz, hzw⟩ := exists_intermediate_unitInterval ha hb h2
    have htri := abs_add_le (f p - f (p.1, z)) (f (p.1, z) - f q)
    rw [show (f p - f (p.1, z)) + (f (p.1, z) - f q) = f p - f q by ring] at htri
    have b1 := f.abs_sub_le_bivariateCompleteModulus (p := p) (q := (p.1, z))
      (by simp only [sub_self, abs_zero]; exact (abs_nonneg _).trans h1) hyz
    have b2 := f.abs_sub_le_bivariateCompleteModulus (p := (p.1, z)) (q := q) h1 hzw
    linarith

/-- Product scaling bound $\omega(f; \lambda_1 \delta_1, \lambda_2 \delta_2) \le
(1 + \lambda_1)(1 + \lambda_2)\,\omega(f; \delta_1, \delta_2)$ for $\lambda_1, \lambda_2 \ge 0$
and $\delta_1, \delta_2 > 0$. -/
theorem bivariateCompleteModulus_mul_le (f : C(unitInterval × unitInterval, ℝ))
    {lam₁ lam₂ δ₁ δ₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    f.bivariateCompleteModulus (lam₁ * δ₁) (lam₂ * δ₂) ≤
      (1 + lam₁) * (1 + lam₂) * f.bivariateCompleteModulus δ₁ δ₂ := by
  have hstep1 : f.bivariateCompleteModulus (lam₁ * δ₁) (lam₂ * δ₂) ≤
      (1 + lam₁) * f.bivariateCompleteModulus δ₁ (lam₂ * δ₂) :=
    real_mul_dilation_of_subadd
      (fun _ ↦ f.bivariateCompleteModulus_nonneg _ _)
      (fun _ _ h ↦ f.bivariateCompleteModulus_mono h le_rfl)
      (fun ha hb ↦ f.bivariateCompleteModulus_add_left ha hb (lam₂ * δ₂)) hlam₁ hδ₁
  have hstep2 : f.bivariateCompleteModulus δ₁ (lam₂ * δ₂) ≤
      (1 + lam₂) * f.bivariateCompleteModulus δ₁ δ₂ :=
    real_mul_dilation_of_subadd
      (fun _ ↦ f.bivariateCompleteModulus_nonneg _ _)
      (fun _ _ h ↦ f.bivariateCompleteModulus_mono le_rfl h)
      (fun ha hb ↦ f.bivariateCompleteModulus_add_right δ₁ ha hb) hlam₂ hδ₂
  calc f.bivariateCompleteModulus (lam₁ * δ₁) (lam₂ * δ₂)
      ≤ (1 + lam₁) * f.bivariateCompleteModulus δ₁ (lam₂ * δ₂) := hstep1
    _ ≤ (1 + lam₁) * ((1 + lam₂) * f.bivariateCompleteModulus δ₁ δ₂) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (1 + lam₁) * (1 + lam₂) * f.bivariateCompleteModulus δ₁ δ₂ := by ring

/-- Pointwise oscillation bound $|f(p) - f(q)| \le
(1 + |p_1 - q_1|/\delta_1)(1 + |p_2 - q_2|/\delta_2)\,\omega(f; \delta_1, \delta_2)$. -/
theorem abs_sub_le_mul_bivariateCompleteModulus (f : C(unitInterval × unitInterval, ℝ))
    (p q : unitInterval × unitInterval) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    |f p - f q| ≤
      (1 + |(p.1 : ℝ) - (q.1 : ℝ)| / δ₁) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)| / δ₂) *
        f.bivariateCompleteModulus δ₁ δ₂ := by
  have h1 : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ (|(p.1 : ℝ) - (q.1 : ℝ)| / δ₁) * δ₁ :=
    (div_mul_cancel₀ _ hδ₁.ne').symm.le
  have h2 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ (|(p.2 : ℝ) - (q.2 : ℝ)| / δ₂) * δ₂ :=
    (div_mul_cancel₀ _ hδ₂.ne').symm.le
  exact (f.abs_sub_le_bivariateCompleteModulus h1 h2).trans
    (f.bivariateCompleteModulus_mul_le (div_nonneg (abs_nonneg _) hδ₁.le)
      (div_nonneg (abs_nonneg _) hδ₂.le) hδ₁ hδ₂)

/-- Euclidean complete modulus of continuity $\omega(f; \delta)$ of
$f \in C([0, 1]^2, \mathbb{R})$. -/
noncomputable def bivariateEuclideanModulus
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ p q : unitInterval × unitInterval,
    Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) ≤ δ ∧
    r = |f p - f q|})

/-- Definitional unfolding of `ContinuousMap.bivariateEuclideanModulus`. -/
lemma bivariateEuclideanModulus_def (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.bivariateEuclideanModulus δ =
      sSup ({0} ∪ {r : ℝ | ∃ p q : unitInterval × unitInterval,
        Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) ≤ δ ∧
        r = |f p - f q|}) := rfl

private lemma bddAbove_bivariateEuclideanModulusSet
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ p q : unitInterval × unitInterval,
      Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) ≤ δ ∧
      r = |f p - f q|}) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro r (rfl | ⟨p, q, _, rfl⟩)
  · positivity
  · have hp : |f p| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm p
    have hq : |f q| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm q
    linarith [abs_sub_le_add_abs (f p) (f q)]

/-- Vanishing $\omega(f; \delta) = 0$ for $\delta \le 0$. -/
@[simp, grind =]
theorem bivariateEuclideanModulus_of_nonpos (f : C(unitInterval × unitInterval, ℝ))
    {δ : ℝ} (hδ : δ ≤ 0) :
    f.bivariateEuclideanModulus δ = 0 := by
  rw [bivariateEuclideanModulus_def]
  refine le_antisymm (csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_)
    (le_csSup (bddAbove_bivariateEuclideanModulusSet f δ) (Set.mem_union_left _ rfl))
  rintro r (rfl | ⟨p, q, hle, rfl⟩)
  · exact le_rfl
  · have hsqrt0 : Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) = 0 :=
      le_antisymm (hle.trans hδ) (Real.sqrt_nonneg _)
    have hsum0 : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp hsqrt0
    have h1 : (p.1 : ℝ) = (q.1 : ℝ) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((p.2 : ℝ) - q.2)])
        (sq_nonneg _)))
    have h2 : (p.2 : ℝ) = (q.2 : ℝ) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((p.1 : ℝ) - q.1)])
        (sq_nonneg _)))
    have hpq : p = q := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    simp [hpq]

/-- Nonnegativity $0 \le \omega(f; \delta)$. -/
theorem bivariateEuclideanModulus_nonneg (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    0 ≤ f.bivariateEuclideanModulus δ :=
  le_csSup (bddAbove_bivariateEuclideanModulusSet f δ) (Set.mem_union_left _ rfl)

/-- Monotonicity of $\omega(f; \delta)$. -/
theorem bivariateEuclideanModulus_mono (f : C(unitInterval × unitInterval, ℝ))
    {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    f.bivariateEuclideanModulus δ₁ ≤ f.bivariateEuclideanModulus δ₂ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨p, q, hp, rfl⟩)
  · exact f.bivariateEuclideanModulus_nonneg δ₂
  · exact le_csSup (bddAbove_bivariateEuclideanModulusSet f δ₂)
      (Set.mem_union_right _ ⟨p, q, hp.trans h, rfl⟩)

/-- Pointwise Euclidean oscillation bound $|f(p) - f(q)| \le \omega(f; \delta)$. -/
theorem abs_sub_le_bivariateEuclideanModulus (f : C(unitInterval × unitInterval, ℝ))
    {p q : unitInterval × unitInterval} {δ : ℝ}
    (h : Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) ≤ δ) :
    |f p - f q| ≤ f.bivariateEuclideanModulus δ :=
  le_csSup (bddAbove_bivariateEuclideanModulusSet f δ) (Set.mem_union_right _ ⟨p, q, h, rfl⟩)

/-- Partial modulus of continuity $\omega^1(f; \delta_1)$ in the first variable on $I^2$. -/
noncomputable def partialModulusFst
    (f : C(unitInterval × unitInterval, ℝ)) (δ₁ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ x₁ x₂ y : unitInterval,
    |(x₁ : ℝ) - (x₂ : ℝ)| ≤ δ₁ ∧ r = |f (x₁, y) - f (x₂, y)|})

/-- Definitional unfolding of `ContinuousMap.partialModulusFst`. -/
lemma partialModulusFst_def (f : C(unitInterval × unitInterval, ℝ)) (δ₁ : ℝ) :
    f.partialModulusFst δ₁ =
      sSup ({0} ∪ {r : ℝ | ∃ x₁ x₂ y : unitInterval,
        |(x₁ : ℝ) - (x₂ : ℝ)| ≤ δ₁ ∧ r = |f (x₁, y) - f (x₂, y)|}) := rfl

private lemma bddAbove_partialModulusFstSet
    (f : C(unitInterval × unitInterval, ℝ)) (δ₁ : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ x₁ x₂ y : unitInterval,
      |(x₁ : ℝ) - (x₂ : ℝ)| ≤ δ₁ ∧ r = |f (x₁, y) - f (x₂, y)|}) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro r (rfl | ⟨x₁, x₂, y, _, rfl⟩)
  · positivity
  · have h1 : |f (x₁, y)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x₁, y)
    have h2 : |f (x₂, y)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x₂, y)
    linarith [abs_sub_le_add_abs (f (x₁, y)) (f (x₂, y))]

/-- Vanishing $\omega^1(f; \delta_1) = 0$ for $\delta_1 \le 0$. -/
@[simp, grind =]
theorem partialModulusFst_of_nonpos (f : C(unitInterval × unitInterval, ℝ))
    {δ₁ : ℝ} (hδ₁ : δ₁ ≤ 0) :
    f.partialModulusFst δ₁ = 0 := by
  rw [partialModulusFst_def]
  refine le_antisymm (csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_)
    (le_csSup (bddAbove_partialModulusFstSet f δ₁) (Set.mem_union_left _ rfl))
  rintro r (rfl | ⟨x₁, x₂, y, hle, rfl⟩)
  · exact le_rfl
  · have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp (hle.trans hδ₁)))
    simp [hx]

/-- Nonnegativity $0 \le \omega^1(f; \delta_1)$. -/
theorem partialModulusFst_nonneg (f : C(unitInterval × unitInterval, ℝ)) (δ₁ : ℝ) :
    0 ≤ f.partialModulusFst δ₁ :=
  le_csSup (bddAbove_partialModulusFstSet f δ₁) (Set.mem_union_left _ rfl)

/-- Monotonicity of $\omega^1(f; \delta_1)$. -/
theorem partialModulusFst_mono (f : C(unitInterval × unitInterval, ℝ)) {δ₁ δ₁' : ℝ}
    (h : δ₁ ≤ δ₁') :
    f.partialModulusFst δ₁ ≤ f.partialModulusFst δ₁' := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x₁, x₂, y, hx, rfl⟩)
  · exact f.partialModulusFst_nonneg δ₁'
  · exact le_csSup (bddAbove_partialModulusFstSet f δ₁')
      (Set.mem_union_right _ ⟨x₁, x₂, y, hx.trans h, rfl⟩)

/-- Pointwise first-coordinate oscillation bound
$|f(x_1, y) - f(x_2, y)| \le \omega^1(f; \delta_1)$. -/
theorem abs_sub_fst_le_partialModulusFst (f : C(unitInterval × unitInterval, ℝ))
    {x₁ x₂ y : unitInterval} {δ₁ : ℝ} (h : |(x₁ : ℝ) - (x₂ : ℝ)| ≤ δ₁) :
    |f (x₁, y) - f (x₂, y)| ≤ f.partialModulusFst δ₁ :=
  le_csSup (bddAbove_partialModulusFstSet f δ₁) (Set.mem_union_right _ ⟨x₁, x₂, y, h, rfl⟩)

private lemma partialModulusFst_add_le (f : C(unitInterval × unitInterval, ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f.partialModulusFst (a + b) ≤ f.partialModulusFst a + f.partialModulusFst b := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x₁, x₂, y, hx, rfl⟩)
  · exact add_nonneg (f.partialModulusFst_nonneg a) (f.partialModulusFst_nonneg b)
  · obtain ⟨z, hxz, hzy⟩ := exists_intermediate_unitInterval ha hb hx
    have htri := abs_add_le (f (x₁, y) - f (z, y)) (f (z, y) - f (x₂, y))
    rw [show (f (x₁, y) - f (z, y)) + (f (z, y) - f (x₂, y)) = f (x₁, y) - f (x₂, y) by ring]
      at htri
    exact htri.trans (add_le_add (f.abs_sub_fst_le_partialModulusFst hxz)
      (f.abs_sub_fst_le_partialModulusFst hzy))

/-- Linear-distance bound
$|f(t, s) - f(x, s)| \le (1 + |t - x|/\delta_1)\,\omega^1(f; \delta_1)$. -/
theorem abs_sub_fst_le_mul_partialModulusFst (f : C(unitInterval × unitInterval, ℝ))
    (t x s : unitInterval) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    |f (t, s) - f (x, s)| ≤ (1 + |(t : ℝ) - (x : ℝ)| / δ₁) * f.partialModulusFst δ₁ := by
  have h1 : |(t : ℝ) - (x : ℝ)| ≤ (|(t : ℝ) - (x : ℝ)| / δ₁) * δ₁ :=
    (div_mul_cancel₀ _ hδ₁.ne').symm.le
  exact (f.abs_sub_fst_le_partialModulusFst h1).trans
    (real_mul_dilation_of_subadd
      f.partialModulusFst_nonneg (fun _ _ h ↦ f.partialModulusFst_mono h)
      (fun ha hb ↦ f.partialModulusFst_add_le ha hb) (div_nonneg (abs_nonneg _) hδ₁.le) hδ₁)

/-- Partial modulus of continuity $\omega^2(f; \delta_2)$ in the second variable on $I^2$. -/
noncomputable def partialModulusSnd
    (f : C(unitInterval × unitInterval, ℝ)) (δ₂ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ x y₁ y₂ : unitInterval,
    |(y₁ : ℝ) - (y₂ : ℝ)| ≤ δ₂ ∧ r = |f (x, y₁) - f (x, y₂)|})

/-- Definitional unfolding of `ContinuousMap.partialModulusSnd`. -/
lemma partialModulusSnd_def (f : C(unitInterval × unitInterval, ℝ)) (δ₂ : ℝ) :
    f.partialModulusSnd δ₂ =
      sSup ({0} ∪ {r : ℝ | ∃ x y₁ y₂ : unitInterval,
        |(y₁ : ℝ) - (y₂ : ℝ)| ≤ δ₂ ∧ r = |f (x, y₁) - f (x, y₂)|}) := rfl

private lemma bddAbove_partialModulusSndSet
    (f : C(unitInterval × unitInterval, ℝ)) (δ₂ : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ x y₁ y₂ : unitInterval,
      |(y₁ : ℝ) - (y₂ : ℝ)| ≤ δ₂ ∧ r = |f (x, y₁) - f (x, y₂)|}) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro r (rfl | ⟨x, y₁, y₂, _, rfl⟩)
  · positivity
  · have h1 : |f (x, y₁)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x, y₁)
    have h2 : |f (x, y₂)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x, y₂)
    linarith [abs_sub_le_add_abs (f (x, y₁)) (f (x, y₂))]

/-- Vanishing $\omega^2(f; \delta_2) = 0$ for $\delta_2 \le 0$. -/
@[simp, grind =]
theorem partialModulusSnd_of_nonpos (f : C(unitInterval × unitInterval, ℝ))
    {δ₂ : ℝ} (hδ₂ : δ₂ ≤ 0) :
    f.partialModulusSnd δ₂ = 0 := by
  rw [partialModulusSnd_def]
  refine le_antisymm (csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_)
    (le_csSup (bddAbove_partialModulusSndSet f δ₂) (Set.mem_union_left _ rfl))
  rintro r (rfl | ⟨x, y₁, y₂, hle, rfl⟩)
  · exact le_rfl
  · have hy : y₁ = y₂ := Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp (hle.trans hδ₂)))
    simp [hy]

/-- Nonnegativity $0 \le \omega^2(f; \delta_2)$. -/
theorem partialModulusSnd_nonneg (f : C(unitInterval × unitInterval, ℝ)) (δ₂ : ℝ) :
    0 ≤ f.partialModulusSnd δ₂ :=
  le_csSup (bddAbove_partialModulusSndSet f δ₂) (Set.mem_union_left _ rfl)

/-- Monotonicity of $\omega^2(f; \delta_2)$. -/
theorem partialModulusSnd_mono (f : C(unitInterval × unitInterval, ℝ)) {δ₂ δ₂' : ℝ}
    (h : δ₂ ≤ δ₂') :
    f.partialModulusSnd δ₂ ≤ f.partialModulusSnd δ₂' := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y₁, y₂, hy, rfl⟩)
  · exact f.partialModulusSnd_nonneg δ₂'
  · exact le_csSup (bddAbove_partialModulusSndSet f δ₂')
      (Set.mem_union_right _ ⟨x, y₁, y₂, hy.trans h, rfl⟩)

/-- Pointwise second-coordinate oscillation bound
$|f(x, y_1) - f(x, y_2)| \le \omega^2(f; \delta_2)$. -/
theorem abs_sub_snd_le_partialModulusSnd (f : C(unitInterval × unitInterval, ℝ))
    {x y₁ y₂ : unitInterval} {δ₂ : ℝ} (h : |(y₁ : ℝ) - (y₂ : ℝ)| ≤ δ₂) :
    |f (x, y₁) - f (x, y₂)| ≤ f.partialModulusSnd δ₂ :=
  le_csSup (bddAbove_partialModulusSndSet f δ₂) (Set.mem_union_right _ ⟨x, y₁, y₂, h, rfl⟩)

private lemma partialModulusSnd_add_le (f : C(unitInterval × unitInterval, ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f.partialModulusSnd (a + b) ≤ f.partialModulusSnd a + f.partialModulusSnd b := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y₁, y₂, hy, rfl⟩)
  · exact add_nonneg (f.partialModulusSnd_nonneg a) (f.partialModulusSnd_nonneg b)
  · obtain ⟨z, hyz, hzw⟩ := exists_intermediate_unitInterval ha hb hy
    have htri := abs_add_le (f (x, y₁) - f (x, z)) (f (x, z) - f (x, y₂))
    rw [show (f (x, y₁) - f (x, z)) + (f (x, z) - f (x, y₂)) = f (x, y₁) - f (x, y₂) by ring]
      at htri
    exact htri.trans (add_le_add (f.abs_sub_snd_le_partialModulusSnd hyz)
      (f.abs_sub_snd_le_partialModulusSnd hzw))

/-- Linear-distance bound
$|f(x, s) - f(x, y)| \le (1 + |s - y|/\delta_2)\,\omega^2(f; \delta_2)$. -/
theorem abs_sub_snd_le_mul_partialModulusSnd (f : C(unitInterval × unitInterval, ℝ))
    (x s y : unitInterval) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    |f (x, s) - f (x, y)| ≤ (1 + |(s : ℝ) - (y : ℝ)| / δ₂) * f.partialModulusSnd δ₂ := by
  have h1 : |(s : ℝ) - (y : ℝ)| ≤ (|(s : ℝ) - (y : ℝ)| / δ₂) * δ₂ :=
    (div_mul_cancel₀ _ hδ₂.ne').symm.le
  exact (f.abs_sub_snd_le_partialModulusSnd h1).trans
    (real_mul_dilation_of_subadd
      f.partialModulusSnd_nonneg (fun _ _ h ↦ f.partialModulusSnd_mono h)
      (fun ha hb ↦ f.partialModulusSnd_add_le ha hb) (div_nonneg (abs_nonneg _) hδ₂.le) hδ₂)

end FirstOrderModuli

section SecondOrderModulus

/-- Second-order modulus of smoothness $\omega_2(f; \delta)$ of
$f \in C([0, 1]^2, \mathbb{R})$. -/
noncomputable def bivariateSecondModulus
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (x y u v : ℝ)
    (h0 : x ∈ unitInterval ∧ y ∈ unitInterval)
    (h1 : x + u ∈ unitInterval ∧ y + v ∈ unitInterval)
    (h2 : x + 2 * u ∈ unitInterval ∧ y + 2 * v ∈ unitInterval),
    Real.sqrt (u ^ 2 + v ^ 2) ≤ δ ∧
    r = |f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
      2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) + f (⟨x, h0.1⟩, ⟨y, h0.2⟩)|})

/-- Definitional unfolding of `ContinuousMap.bivariateSecondModulus`. -/
lemma bivariateSecondModulus_def (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.bivariateSecondModulus δ =
      sSup ({0} ∪ {r : ℝ | ∃ (x y u v : ℝ)
        (h0 : x ∈ unitInterval ∧ y ∈ unitInterval)
        (h1 : x + u ∈ unitInterval ∧ y + v ∈ unitInterval)
        (h2 : x + 2 * u ∈ unitInterval ∧ y + 2 * v ∈ unitInterval),
        Real.sqrt (u ^ 2 + v ^ 2) ≤ δ ∧
        r = |f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
          2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) + f (⟨x, h0.1⟩, ⟨y, h0.2⟩)|}) := rfl

private lemma abs_bivariateSecondDiff_le_four_mul_norm
    (f : C(unitInterval × unitInterval, ℝ)) {x y u v : ℝ}
    (h0 : x ∈ unitInterval ∧ y ∈ unitInterval)
    (h1 : x + u ∈ unitInterval ∧ y + v ∈ unitInterval)
    (h2 : x + 2 * u ∈ unitInterval ∧ y + 2 * v ∈ unitInterval) :
    |f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
      2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) + f (⟨x, h0.1⟩, ⟨y, h0.2⟩)| ≤ 4 * ‖f‖ := by
  have b0 : |f (⟨x, h0.1⟩, ⟨y, h0.2⟩)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
  have b1 : |f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
  have b2 : |f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
  have t1 := abs_add_le
    (f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) - 2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩))
    (f (⟨x, h0.1⟩, ⟨y, h0.2⟩))
  have t2 := abs_sub_le_add_abs
    (f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩)) (2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2
  linarith

private lemma bddAbove_bivariateSecondModulusSet
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ (x y u v : ℝ)
      (h0 : x ∈ unitInterval ∧ y ∈ unitInterval)
      (h1 : x + u ∈ unitInterval ∧ y + v ∈ unitInterval)
      (h2 : x + 2 * u ∈ unitInterval ∧ y + 2 * v ∈ unitInterval),
      Real.sqrt (u ^ 2 + v ^ 2) ≤ δ ∧
      r = |f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
        2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) + f (⟨x, h0.1⟩, ⟨y, h0.2⟩)|}) := by
  refine ⟨4 * ‖f‖, ?_⟩
  rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, _, rfl⟩)
  · exact mul_nonneg (by norm_num) (norm_nonneg f)
  · exact abs_bivariateSecondDiff_le_four_mul_norm f h0 h1 h2

/-- Vanishing $\omega_2(f; \delta) = 0$ for $\delta \le 0$. -/
@[simp, grind =]
theorem bivariateSecondModulus_of_nonpos (f : C(unitInterval × unitInterval, ℝ))
    {δ : ℝ} (hδ : δ ≤ 0) :
    f.bivariateSecondModulus δ = 0 := by
  rw [bivariateSecondModulus_def]
  refine le_antisymm (csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_)
    (le_csSup (bddAbove_bivariateSecondModulusSet f δ) (Set.mem_union_left _ rfl))
  rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, hle, rfl⟩)
  · exact le_rfl
  · have hsqrt0 : Real.sqrt (u ^ 2 + v ^ 2) = 0 := le_antisymm (hle.trans hδ) (Real.sqrt_nonneg _)
    have hsum0 : u ^ 2 + v ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hsqrt0
    have hu0 : u = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg v]) (sq_nonneg u))
    have hv0 : v = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg u]) (sq_nonneg v))
    subst hu0 hv0
    have e1 : (⟨x + 2 * (0 : ℝ), h2.1⟩ : unitInterval) = ⟨x, h0.1⟩ := Subtype.ext (by ring)
    have e2 : (⟨y + 2 * (0 : ℝ), h2.2⟩ : unitInterval) = ⟨y, h0.2⟩ := Subtype.ext (by ring)
    have e3 : (⟨x + (0 : ℝ), h1.1⟩ : unitInterval) = ⟨x, h0.1⟩ := Subtype.ext (by ring)
    have e4 : (⟨y + (0 : ℝ), h1.2⟩ : unitInterval) = ⟨y, h0.2⟩ := Subtype.ext (by ring)
    rw [e1, e2, e3, e4]
    have hzero : f (⟨x, h0.1⟩, ⟨y, h0.2⟩) - 2 * f (⟨x, h0.1⟩, ⟨y, h0.2⟩) +
        f (⟨x, h0.1⟩, ⟨y, h0.2⟩) = 0 := by ring
    simp [hzero]

/-- Nonnegativity $0 \le \omega_2(f; \delta)$. -/
theorem bivariateSecondModulus_nonneg (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    0 ≤ f.bivariateSecondModulus δ :=
  le_csSup (bddAbove_bivariateSecondModulusSet f δ) (Set.mem_union_left _ rfl)

/-- Global upper bound $\omega_2(f; \delta) \le 4 \|f\|_{C(I^2)}$. -/
theorem bivariateSecondModulus_le_four_mul_norm (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.bivariateSecondModulus δ ≤ 4 * ‖f‖ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, _, rfl⟩)
  · exact mul_nonneg (by norm_num) (norm_nonneg f)
  · exact abs_bivariateSecondDiff_le_four_mul_norm f h0 h1 h2

/-- Monotonicity of $\omega_2(f; \delta)$. -/
theorem bivariateSecondModulus_mono (f : C(unitInterval × unitInterval, ℝ))
    {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    f.bivariateSecondModulus δ₁ ≤ f.bivariateSecondModulus δ₂ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, hle, rfl⟩)
  · exact f.bivariateSecondModulus_nonneg δ₂
  · exact le_csSup (bddAbove_bivariateSecondModulusSet f δ₂)
      (Set.mem_union_right _ ⟨x, y, u, v, h0, h1, h2, hle.trans h, rfl⟩)

/-- Pointwise bivariate second-difference bound. -/
theorem abs_bivariateSecondDiff_le (f : C(unitInterval × unitInterval, ℝ))
    {x y u v δ : ℝ} (h0 : x ∈ unitInterval ∧ y ∈ unitInterval)
    (h1 : x + u ∈ unitInterval ∧ y + v ∈ unitInterval)
    (h2 : x + 2 * u ∈ unitInterval ∧ y + 2 * v ∈ unitInterval)
    (hstep : Real.sqrt (u ^ 2 + v ^ 2) ≤ δ) :
    |f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
      2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) + f (⟨x, h0.1⟩, ⟨y, h0.2⟩)| ≤
      f.bivariateSecondModulus δ :=
  le_csSup (bddAbove_bivariateSecondModulusSet f δ)
    (Set.mem_union_right _ ⟨x, y, u, v, h0, h1, h2, hstep, rfl⟩)

/-- Affine invariance $\omega_2(f - L, \delta) = \omega_2(f, \delta)$ for
$L(x, y) = a x + b y + c$. -/
theorem bivariateSecondModulus_sub_affine (f : C(unitInterval × unitInterval, ℝ))
    (a b c δ : ℝ) :
    (f - ⟨fun p : unitInterval × unitInterval ↦
        a * (p.1 : ℝ) + b * (p.2 : ℝ) + c, by fun_prop⟩).bivariateSecondModulus δ =
      f.bivariateSecondModulus δ := by
  let L : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p ↦ a * (p.1 : ℝ) + b * (p.2 : ℝ) + c, by fun_prop⟩
  have hL : ∀ (x y u v : ℝ) (h0 : x ∈ unitInterval ∧ y ∈ unitInterval)
      (h1 : x + u ∈ unitInterval ∧ y + v ∈ unitInterval)
      (h2 : x + 2 * u ∈ unitInterval ∧ y + 2 * v ∈ unitInterval),
      (f - L) (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
        2 * (f - L) (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) +
        (f - L) (⟨x, h0.1⟩, ⟨y, h0.2⟩) =
      f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) -
        2 * f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) + f (⟨x, h0.1⟩, ⟨y, h0.2⟩) := by
    intro x y u v h0 h1 h2
    simp only [L, sub_apply, ContinuousMap.coe_mk]
    ring
  simp only [bivariateSecondModulus_def]
  congr 2; ext r
  constructor <;> rintro ⟨x, y, u, v, h0, h1, h2, hle, rfl⟩
  · exact ⟨x, y, u, v, h0, h1, h2, hle, by rw [hL x y u v h0 h1 h2]⟩
  · exact ⟨x, y, u, v, h0, h1, h2, hle, by rw [hL x y u v h0 h1 h2]⟩

/-- First-coordinate reflection `(x, y) ↦ f (1 - x, y)` on `C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def reflectFst (f : C(unitInterval × unitInterval, ℝ)) :
    C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ f (⟨1 - (p.1 : ℝ), ⟨sub_nonneg.mpr p.1.property.2, by linarith [p.1.property.1]⟩⟩, p.2),
    f.continuous.comp (by fun_prop)⟩

/-- Pointwise evaluation of `ContinuousMap.reflectFst`. -/
@[simp, grind =]
lemma reflectFst_apply (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    f.reflectFst p =
      f (⟨1 - (p.1 : ℝ), ⟨sub_nonneg.mpr p.1.property.2, by linarith [p.1.property.1]⟩⟩, p.2) := rfl

/-- Second-coordinate reflection `(x, y) ↦ f (x, 1 - y)` on `C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def reflectSnd (f : C(unitInterval × unitInterval, ℝ)) :
    C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ f (p.1, ⟨1 - (p.2 : ℝ), ⟨sub_nonneg.mpr p.2.property.2, by linarith [p.2.property.1]⟩⟩),
    f.continuous.comp (by fun_prop)⟩

/-- Pointwise evaluation of `ContinuousMap.reflectSnd`. -/
@[simp, grind =]
lemma reflectSnd_apply (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    f.reflectSnd p =
      f (p.1, ⟨1 - (p.2 : ℝ), ⟨sub_nonneg.mpr p.2.property.2, by linarith [p.2.property.1]⟩⟩) := rfl

/-- Coordinate transpose `(x, y) ↦ f (y, x)` on `C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def swapCoords (f : C(unitInterval × unitInterval, ℝ)) :
    C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ f (p.2, p.1), f.continuous.comp (by fun_prop)⟩

/-- Pointwise evaluation of `ContinuousMap.swapCoords`. -/
@[simp, grind =]
lemma swapCoords_apply (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    f.swapCoords p = f (p.2, p.1) := rfl

private lemma bivariateSecondModulus_reflectFst_le
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.reflectFst.bivariateSecondModulus δ ≤ f.bivariateSecondModulus δ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, hle, rfl⟩)
  · exact f.bivariateSecondModulus_nonneg δ
  · have q0 : 1 - (x + 2 * u) ∈ unitInterval ∧ y + 2 * v ∈ unitInterval :=
      ⟨⟨sub_nonneg.mpr h2.1.2, by linarith [h2.1.1]⟩, h2.2⟩
    have q1 : (1 - (x + 2 * u)) + u ∈ unitInterval ∧ (y + 2 * v) + (-v) ∈ unitInterval :=
      ⟨⟨by linarith [h1.1.1, h1.1.2], by linarith [h1.1.1, h1.1.2]⟩,
       ⟨by linarith [h1.2.1, h1.2.2], by linarith [h1.2.1, h1.2.2]⟩⟩
    have q2 : (1 - (x + 2 * u)) + 2 * u ∈ unitInterval ∧
        (y + 2 * v) + 2 * (-v) ∈ unitInterval :=
      ⟨⟨by linarith [h0.1.1, h0.1.2], by linarith [h0.1.1, h0.1.2]⟩,
       ⟨by linarith [h0.2.1, h0.2.2], by linarith [h0.2.1, h0.2.2]⟩⟩
    have hstep : Real.sqrt (u ^ 2 + (-v) ^ 2) ≤ δ := by simpa [neg_sq] using hle
    have hb := f.abs_bivariateSecondDiff_le q0 q1 q2 hstep
    simp only [reflectFst_apply]
    let p0 : unitInterval × unitInterval := (⟨1 - (x + 2 * u), q0.1⟩, ⟨y + 2 * v, q0.2⟩)
    let p1 : unitInterval × unitInterval :=
      (⟨1 - (x + 2 * u) + u, q1.1⟩, ⟨y + 2 * v + (-v), q1.2⟩)
    let p2 : unitInterval × unitInterval :=
      (⟨1 - (x + 2 * u) + 2 * u, q2.1⟩, ⟨y + 2 * v + 2 * (-v), q2.2⟩)
    have e2 : ((⟨1 - (x + 2 * u), ⟨sub_nonneg.mpr h2.1.2, by linarith [h2.1.1]⟩⟩,
        ⟨y + 2 * v, h2.2⟩) : unitInterval × unitInterval) = p0 :=
      Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    have e1 : ((⟨1 - (x + u), ⟨sub_nonneg.mpr h1.1.2, by linarith [h1.1.1]⟩⟩,
        ⟨y + v, h1.2⟩) : unitInterval × unitInterval) = p1 :=
      Prod.ext (Subtype.ext (by ring)) (Subtype.ext (by ring))
    have e0 : ((⟨1 - x, ⟨sub_nonneg.mpr h0.1.2, by linarith [h0.1.1]⟩⟩,
        ⟨y, h0.2⟩) : unitInterval × unitInterval) = p2 :=
      Prod.ext (Subtype.ext (by ring)) (Subtype.ext (by ring))
    rw [e0, e1, e2]
    have heq : f p0 - 2 * f p1 + f p2 = f p2 - 2 * f p1 + f p0 := by ring
    rw [heq]
    exact hb

/-- First-coordinate reflection invariance
$\omega_2(f(1 - \cdot, \cdot); \delta) = \omega_2(f; \delta)$. -/
@[simp, grind =]
theorem bivariateSecondModulus_reflectFst (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.reflectFst.bivariateSecondModulus δ = f.bivariateSecondModulus δ := by
  refine le_antisymm (bivariateSecondModulus_reflectFst_le f δ) ?_
  have hinv : f.reflectFst.reflectFst = f := by
    ext p; simp
  simpa [hinv] using bivariateSecondModulus_reflectFst_le f.reflectFst δ

private lemma bivariateSecondModulus_swapCoords_le
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.swapCoords.bivariateSecondModulus δ ≤ f.bivariateSecondModulus δ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, hle, rfl⟩)
  · exact f.bivariateSecondModulus_nonneg δ
  · have hstep : Real.sqrt (v ^ 2 + u ^ 2) ≤ δ := by rw [add_comm]; exact hle
    exact f.abs_bivariateSecondDiff_le ⟨h0.2, h0.1⟩ ⟨h1.2, h1.1⟩ ⟨h2.2, h2.1⟩ hstep

/-- Coordinate-transpose invariance
$\omega_2(f \circ \mathrm{swap}; \delta) = \omega_2(f; \delta)$. -/
@[simp, grind =]
theorem bivariateSecondModulus_swapCoords (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.swapCoords.bivariateSecondModulus δ = f.bivariateSecondModulus δ := by
  refine le_antisymm (bivariateSecondModulus_swapCoords_le f δ) ?_
  have hinv : f.swapCoords.swapCoords = f := by ext p; rfl
  simpa [hinv] using bivariateSecondModulus_swapCoords_le f.swapCoords δ

/-- Second-coordinate reflection invariance
$\omega_2(f(\cdot, 1 - \cdot); \delta) = \omega_2(f; \delta)$. -/
@[simp, grind =]
theorem bivariateSecondModulus_reflectSnd (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.reflectSnd.bivariateSecondModulus δ = f.bivariateSecondModulus δ := by
  have heq : f.reflectSnd = f.swapCoords.reflectFst.swapCoords := by
    ext p; rfl
  rw [heq, bivariateSecondModulus_swapCoords, bivariateSecondModulus_reflectFst,
    bivariateSecondModulus_swapCoords]

private lemma firstDiff_eq_add_sum_secondDiff (z : ℕ → ℝ) (n : ℕ) :
    z (n + 1) - z n = (z 1 - z 0) + ∑ j ∈ Finset.range n, (z (j + 2) - 2 * z (j + 1) + z j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith

private lemma abs_secondDiff_nat_mul_le (z : ℕ → ℝ) (m : ℕ) (M : ℝ)
    (hstep : ∀ j < 2 * m - 1, |z (j + 2) - 2 * z (j + 1) + z j| ≤ M) :
    |z (2 * m) - 2 * z m + z 0| ≤ (m : ℝ) ^ 2 * M := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : z 0 - 2 * z 0 + z 0 = 0 := by ring
    simp [hzero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hsplit : z (2 * m) - 2 * z m + z 0 =
        ∑ k ∈ Finset.range m, ((z (m + k + 1) - z (m + k)) - (z (k + 1) - z k)) := by
      have h1 : ∑ k ∈ Finset.range m, (z (m + k + 1) - z (m + k)) = z (2 * m) - z m := by
        have hs := Finset.sum_range_sub (fun k ↦ z (m + k)) m
        simpa [two_mul, add_assoc] using hs
      have h2 : ∑ k ∈ Finset.range m, (z (k + 1) - z k) = z m - z 0 :=
        Finset.sum_range_sub z m
      rw [Finset.sum_sub_distrib, h1, h2]
      ring
    rw [hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range m,
        |(z (m + k + 1) - z (m + k)) - (z (k + 1) - z k)| ≤ (m : ℝ) * M := by
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      have hdiff : (z (m + k + 1) - z (m + k)) - (z (k + 1) - z k) =
          ∑ j ∈ Finset.Ico k (m + k), (z (j + 2) - 2 * z (j + 1) + z j) := by
        rw [firstDiff_eq_add_sum_secondDiff z (m + k), firstDiff_eq_add_sum_secondDiff z k,
          add_sub_add_left_eq_sub, ← Finset.sum_Ico_eq_sub _ (by omega)]
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ j ∈ Finset.Ico k (m + k), |z (j + 2) - 2 * z (j + 1) + z j| ≤
          ∑ _j ∈ Finset.Ico k (m + k), M :=
        Finset.sum_le_sum fun j hj ↦ hstep j (by rw [Finset.mem_Ico] at hj; omega)
      refine hle.trans ?_
      simp
    refine (Finset.sum_le_sum hterm).trans ?_
    simp [sq, mul_assoc]

/-- Natural-number quadratic dilation $\omega_2(f; m \delta) \le m^2 \omega_2(f; \delta)$
for $m \in \mathbb{N}$ and $\delta \ge 0$. -/
theorem bivariateSecondModulus_nat_mul_le (f : C(unitInterval × unitInterval, ℝ))
    (m : ℕ) (δ : ℝ) :
    f.bivariateSecondModulus (m * δ) ≤ (m : ℝ) ^ 2 * f.bivariateSecondModulus δ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
    rintro r (rfl | ⟨x, y, u, v, h0, h1, h2, hle, rfl⟩)
    · exact mul_nonneg (sq_nonneg _) (f.bivariateSecondModulus_nonneg δ)
    · have hpt : ∀ j ≤ 2 * m,
          x + (j : ℝ) / m * u ∈ unitInterval ∧ y + (j : ℝ) / m * v ∈ unitInterval := by
        intro j hj
        have ht0 : 0 ≤ (j : ℝ) / (2 * m) := by positivity
        have ht1 : (j : ℝ) / (2 * m) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hj
        have hx := convex_Icc (0 : ℝ) 1 h0.1 h2.1 (sub_nonneg.mpr ht1) ht0 (by ring)
        have hy := convex_Icc (0 : ℝ) 1 h0.2 h2.2 (sub_nonneg.mpr ht1) ht0 (by ring)
        have ex : x + (j : ℝ) / m * u =
            (1 - (j : ℝ) / (2 * m)) • x + ((j : ℝ) / (2 * m)) • (x + 2 * u) := by
          rw [smul_eq_mul, smul_eq_mul]; field_simp [hm_pos.ne']; ring
        have ey : y + (j : ℝ) / m * v =
            (1 - (j : ℝ) / (2 * m)) • y + ((j : ℝ) / (2 * m)) • (y + 2 * v) := by
          rw [smul_eq_mul, smul_eq_mul]; field_simp [hm_pos.ne']; ring
        exact ⟨ex ▸ hx, ey ▸ hy⟩
      let z : ℕ → ℝ := fun j ↦
        if hj : j ≤ 2 * m then
          f (⟨x + (j : ℝ) / m * u, (hpt j hj).1⟩, ⟨y + (j : ℝ) / m * v, (hpt j hj).2⟩)
        else 0
      have hz0 : z 0 = f (⟨x, h0.1⟩, ⟨y, h0.2⟩) := by
        simp only [z, Nat.zero_le, ↓reduceDIte, CharP.cast_eq_zero, zero_div, zero_mul, add_zero]
      have hzm : z m = f (⟨x + u, h1.1⟩, ⟨y + v, h1.2⟩) := by
        have hm2m : m ≤ 2 * m := by omega
        simp only [z, hm2m, ↓reduceDIte, div_self hm_pos.ne', one_mul]
      have hz2m : z (2 * m) = f (⟨x + 2 * u, h2.1⟩, ⟨y + 2 * v, h2.2⟩) := by
        simp only [z, le_rfl, ↓reduceDIte]
        congr 1
        exact Prod.ext (Subtype.ext (by push_cast; field_simp [hm_pos.ne']))
          (Subtype.ext (by push_cast; field_simp [hm_pos.ne']))
      rw [← hz0, ← hzm, ← hz2m]
      refine abs_secondDiff_nat_mul_le z m (f.bivariateSecondModulus δ) fun j hj ↦ ?_
      have hj0 : j ≤ 2 * m := by omega
      have hj1 : j + 1 ≤ 2 * m := by omega
      have hj2 : j + 2 ≤ 2 * m := by omega
      simp only [z, hj0, hj1, hj2, ↓reduceDIte]
      have hstep : Real.sqrt ((u / m) ^ 2 + (v / m) ^ 2) ≤ δ := by
        have hsq : (u / m) ^ 2 + (v / m) ^ 2 = (u ^ 2 + v ^ 2) / (m : ℝ) ^ 2 := by ring
        rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le,
          div_le_iff₀ hm_pos, mul_comm]
        exact hle
      have h1' : x + (j : ℝ) / m * u + u / m ∈ unitInterval ∧
          y + (j : ℝ) / m * v + v / m ∈ unitInterval := by
        convert hpt (j + 1) hj1 using 2 <;> · push_cast; ring
      have h2' : x + (j : ℝ) / m * u + 2 * (u / m) ∈ unitInterval ∧
          y + (j : ℝ) / m * v + 2 * (v / m) ∈ unitInterval := by
        convert hpt (j + 2) hj2 using 2 <;> · push_cast; ring
      have pt1 : ((⟨x + ((j + 1 : ℕ) : ℝ) / m * u, (hpt (j + 1) hj1).1⟩,
          ⟨y + ((j + 1 : ℕ) : ℝ) / m * v, (hpt (j + 1) hj1).2⟩) :
          unitInterval × unitInterval) =
          (⟨x + (j : ℝ) / m * u + u / m, h1'.1⟩,
           ⟨y + (j : ℝ) / m * v + v / m, h1'.2⟩) :=
        Prod.ext (Subtype.ext (by push_cast; ring)) (Subtype.ext (by push_cast; ring))
      have pt2 : ((⟨x + ((j + 2 : ℕ) : ℝ) / m * u, (hpt (j + 2) hj2).1⟩,
          ⟨y + ((j + 2 : ℕ) : ℝ) / m * v, (hpt (j + 2) hj2).2⟩) :
          unitInterval × unitInterval) =
          (⟨x + (j : ℝ) / m * u + 2 * (u / m), h2'.1⟩,
           ⟨y + (j : ℝ) / m * v + 2 * (v / m), h2'.2⟩) :=
        Prod.ext (Subtype.ext (by push_cast; ring)) (Subtype.ext (by push_cast; ring))
      rw [pt1, pt2]
      exact f.abs_bivariateSecondDiff_le (hpt j hj0) h1' h2' hstep

/-- Real-scale quadratic dilation
$\omega_2(f; \lambda \delta) \le (1 + \lambda)^2 \omega_2(f; \delta)$
for $\lambda \ge 0$ and $\delta > 0$. -/
theorem bivariateSecondModulus_mul_le (f : C(unitInterval × unitInterval, ℝ))
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    f.bivariateSecondModulus (lam * δ) ≤ (1 + lam) ^ 2 * f.bivariateSecondModulus δ := by
  have h1 : lam * δ ≤ ((1 + ⌊lam⌋₊ : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.lt_floor_add_one lam]) hδ.le
  have h2 := (f.bivariateSecondModulus_mono h1).trans
    (f.bivariateSecondModulus_nat_mul_le (1 + ⌊lam⌋₊) δ)
  rw [Nat.cast_add, Nat.cast_one] at h2
  have hfl : 1 + (⌊lam⌋₊ : ℝ) ≤ 1 + lam := add_le_add le_rfl (Nat.floor_le hlam)
  exact h2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hfl 2) (f.bivariateSecondModulus_nonneg δ))

end SecondOrderModulus

end ContinuousMap
