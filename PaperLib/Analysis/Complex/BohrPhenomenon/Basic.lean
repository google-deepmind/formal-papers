module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Dynamics.Complex.BlaschkeProduct

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.AutomorphismIsometry
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Disk Schur Functions, Real-Parameter Möbius Maps, and Higher-Order Schwarz–Pick Bounds

Foundational complex-analytic theory of the disk Schur class $\mathcal{B}$ of holomorphic functions
$f : \mathbb{C} \to \mathbb{C}$ bounded in modulus by $1$ on $\mathbb{D} = B(0, 1)$, its bridge to
$H^\infty(\mathbb{D})$ with $\|f\|_\infty \le 1$, the strict maximum modulus dichotomy, the
real-parameter Möbius maps $m_a(z) = (a + z)/(1 + az)$ and $\widetilde{m}_a(z) = (a - z)/(1 - az)$
with their Taylor series and higher derivatives, Pick's invariant Schwarz lemma, the higher-order
Schwarz lemma, Wiener's coefficient bound $|a_n| \le 1 - |a_0|^2$, and the sharp Dai–Pan
higher-order Schwarz–Pick inequality for $|f^{(n)}(z)|/n!$.

## Main declarations

- `Complex.IsDiskSchur`, `Complex.isDiskSchur_iff_isBoundedHolomorphicOn_and_supNorm_le_one`,
  `Complex.IsDiskSchur.eqOn_const_of_norm_eq_one`, `Complex.IsDiskSchur.lt_one_or_eqOn_const`.
- `Complex.diskMoebiusAdd`, `Complex.diskMoebiusSub`,
  `Complex.iteratedDeriv_diskMoebiusSub_div_factorial`,
  `Complex.norm_iteratedDeriv_diskMoebiusSub_div_factorial`.
- `Complex.IsDiskSchur.norm_le_add_div_one_add_mul`,
  `Complex.IsDiskSchur.norm_le_pow_of_iteratedDeriv_zero_eq_zero`,
  `Complex.IsDiskSchur.mapsTo_ball_of_iteratedDeriv_zero_eq_zero`.
- `Complex.IsDiskSchur.norm_taylorCoeffZero_le`,
  `Complex.IsDiskSchur.norm_iteratedDeriv_div_factorial_le`, `Complex.IsDiskSchur.norm_deriv_le`,
  `Complex.norm_iteratedDeriv_div_factorial_eq_at_zero`, `Complex.norm_deriv_eq_of_moebius`.

## References

* H. Bohr, *A Theorem Concerning Power Series*, Proc. London Math. Soc. (2) 13 (1914), 1–5.
* V. I. Paulsen, G. Popescu, D. Singh, *On Bohr's Inequality*, Proc. London Math. Soc. 85 (2002),
  493–512.
* S. R. Garcia, J. Mashreghi, W. T. Ross, *Finite Blaschke Products and Their Connections*,
  Springer (2018).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Disk Schur class $\mathcal{B}$ and strict maximum modulus dichotomy -/

section DiskSchur

/-- The disk Schur class $\mathcal{B}$ on `Metric.ball (0 : ℂ) 1`: functions complex
differentiable on $B(0, 1)$ with $\|f(z)\| \le 1$ for all $z \in B(0, 1)$. -/
def IsDiskSchur (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1

/-- Explicit formula for `Complex.IsDiskSchur`. -/
theorem isDiskSchur_def (f : ℂ → ℂ) :
    IsDiskSchur f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by rfl

/-- Definitional characterization of `Complex.IsDiskSchur`. -/
@[simp, grind =] theorem isDiskSchur_iff {f : ℂ → ℂ} :
    IsDiskSchur f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by rfl

/-- Every function in `Complex.IsDiskSchur` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.differentiableOn {f : ℂ → ℂ} (hf : IsDiskSchur f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every function in `Complex.IsDiskSchur` is bounded in norm by `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.norm_le_one {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ 1 := hf.2 z hz

/-- Membership in `Complex.IsDiskSchur` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.congr {f g : ℂ → ℂ} (hf : IsDiskSchur f)
    (h : Set.EqOn f g (Metric.ball 0 1)) : IsDiskSchur g :=
  ⟨hf.differentiableOn.congr h.symm, fun _ hz ↦ (h hz).symm ▸ hf.norm_le_one hz⟩

/-- Every function in `Complex.IsDiskSchur` belongs to $H^\infty(B(0, 1))$. -/
theorem IsDiskSchur.isBoundedHolomorphicOn {f : ℂ → ℂ} (hf : IsDiskSchur f) :
    IsBoundedHolomorphicOn (Metric.ball 0 1) f :=
  isBoundedHolomorphicOn_iff.mpr ⟨hf.differentiableOn, 1, zero_le_one, fun _ hz ↦ hf.norm_le_one hz⟩

/-- Every function in `Complex.IsDiskSchur` has $H^\infty(B(0, 1))$ supremum norm at most `1`. -/
theorem IsDiskSchur.supNorm_le_one {f : ℂ → ℂ} (hf : IsDiskSchur f) :
    BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f ≤ 1 :=
  BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le zero_le_one fun _ hz ↦ hf.norm_le_one hz

/-- A function belongs to `Complex.IsDiskSchur` if and only if it is bounded holomorphic on
`Metric.ball (0 : ℂ) 1` with supremum norm at most `1`. -/
theorem isDiskSchur_iff_isBoundedHolomorphicOn_and_supNorm_le_one {f : ℂ → ℂ} :
    IsDiskSchur f ↔ IsBoundedHolomorphicOn (Metric.ball 0 1) f ∧
      BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f ≤ 1 :=
  ⟨fun hf ↦ ⟨hf.isBoundedHolomorphicOn, hf.supNorm_le_one⟩, fun ⟨hb, hsup⟩ ↦ ⟨hb.differentiableOn,
    fun _ hz ↦ (BoundedHolomorphicAlg.norm_apply_le_supNorm hb hz).trans hsup⟩⟩

/-- Every Schwarz map in `Complex.IsSchwarzMap` belongs to `Complex.IsDiskSchur`. -/
theorem IsSchwarzMap.isDiskSchur {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) : IsDiskSchur ω :=
  ⟨hω.differentiableOn, fun _ hz ↦ (mem_ball_zero_iff.mp (hω.mapsTo hz)).le⟩

/-- Pointwise product closure of `Complex.IsDiskSchur`. -/
theorem IsDiskSchur.mul {f g : ℂ → ℂ} (hf : IsDiskSchur f) (hg : IsDiskSchur g) :
    IsDiskSchur (f * g) :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, fun _ hz ↦ by
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.norm_le_one hz)).trans (hg.norm_le_one hz)⟩

/-- Pointwise natural-power closure of `Complex.IsDiskSchur`. -/
theorem IsDiskSchur.pow {f : ℂ → ℂ} (hf : IsDiskSchur f) (m : ℕ) : IsDiskSchur (f ^ m) :=
  ⟨hf.differentiableOn.pow m, fun _ hz ↦ by
    rw [Pi.pow_apply, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hf.norm_le_one hz)⟩

/-- Precomposition of a disk Schur function with a holomorphic self-map of `Metric.ball (0 : ℂ) 1`
remains in `Complex.IsDiskSchur`. -/
theorem IsDiskSchur.comp_mapsTo {f g : ℂ → ℂ} (hf : IsDiskSchur f)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.ball 0 1)) : IsDiskSchur (f ∘ g) :=
  ⟨hf.differentiableOn.comp hg hmaps, fun _ hz ↦ hf.norm_le_one (hmaps hz)⟩

/-- Multiplying a disk Schur function by `c : ℂ` with `‖c‖ ≤ 1` preserves `Complex.IsDiskSchur`. -/
theorem IsDiskSchur.const_mul_of_norm_le_one {f : ℂ → ℂ} (hf : IsDiskSchur f) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : IsDiskSchur (fun z ↦ c * f z) :=
  ⟨hf.differentiableOn.const_mul c, fun _ hz ↦ by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hf.norm_le_one hz)⟩

/-- A constant function `fun _ ↦ c` belongs to `Complex.IsDiskSchur` if and only if `‖c‖ ≤ 1`. -/
theorem isDiskSchur_const_iff {c : ℂ} : IsDiskSchur (fun _ : ℂ ↦ c) ↔ ‖c‖ ≤ 1 :=
  ⟨fun hf ↦ hf.norm_le_one (mem_ball_self one_pos),
    fun hc ↦ ⟨differentiableOn_const c, fun _ _ ↦ hc⟩⟩

/-- The zero function belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_zero : IsDiskSchur 0 := (isDiskSchur_const_iff (c := 0)).mpr (by simp)

/-- The constant function `1` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_one : IsDiskSchur 1 := (isDiskSchur_const_iff (c := 1)).mpr (by simp)

/-- The identity map belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_id : IsDiskSchur id := isSchwarzMap_id.isDiskSchur

/-- Every monomial `fun z ↦ z ^ m` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_monomial (m : ℕ) : IsDiskSchur (fun z : ℂ ↦ z ^ m) :=
  ⟨differentiableOn_id.pow m, fun _ hz ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le⟩

/-- Negative non-tautology witness: `fun _ ↦ 2` does not belong to `Complex.IsDiskSchur`. -/
theorem not_isDiskSchur_const_two : ¬ IsDiskSchur (fun _ : ℂ ↦ (2 : ℂ)) := by
  rw [isDiskSchur_const_iff]; norm_num

/-- Positive non-vacuity witness for `Complex.IsDiskSchur`. -/
theorem exists_isDiskSchur : ∃ f : ℂ → ℂ, IsDiskSchur f := ⟨id, isDiskSchur_id⟩

/-- Negative non-tautology witness for `Complex.IsDiskSchur`. -/
theorem exists_not_isDiskSchur : ∃ f : ℂ → ℂ, ¬ IsDiskSchur f :=
  ⟨fun _ ↦ 2, not_isDiskSchur_const_two⟩

/-- Strict maximum modulus principle for `Complex.IsDiskSchur`: if `‖f z₀‖ = 1` at an interior
point `z₀ ∈ Metric.ball (0 : ℂ) 1`, then `f` is constant on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.eqOn_const_of_norm_eq_one {f : ℂ → ℂ} (hf : IsDiskSchur f) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hmax : ‖f z₀‖ = 1) :
    Set.EqOn f (Function.const ℂ (f z₀)) (Metric.ball 0 1) :=
  eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    hf.differentiableOn hz₀ fun _ hz ↦ by
      simp only [Set.mem_ofPred_eq]; exact (hf.norm_le_one hz).trans_eq hmax.symm

/-- Strict maximum modulus dichotomy for `Complex.IsDiskSchur`: either `‖f z‖ < 1` throughout
`Metric.ball (0 : ℂ) 1`, or `f` coincides on `Metric.ball (0 : ℂ) 1` with a unimodular constant. -/
theorem IsDiskSchur.lt_one_or_eqOn_const {f : ℂ → ℂ} (hf : IsDiskSchur f) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1) ∨
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (Metric.ball 0 1) := by
  by_cases h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1
  · exact Or.inl h
  · push Not at h; rcases h with ⟨z₀, hz₀, hge⟩
    have heq : ‖f z₀‖ = 1 := le_antisymm (hf.norm_le_one hz₀) hge
    exact Or.inr ⟨f z₀, heq, hf.eqOn_const_of_norm_eq_one hz₀ heq⟩

end DiskSchur

/-! ### Real-parameter disk Möbius maps `diskMoebiusAdd` and `diskMoebiusSub` -/

section RealDiskMoebius

/-- The additive real-parameter disk Möbius map
$m_a(z) = (a + z)/(1 + az) = \mathrm{blaschkeFactor}(-a, z)$ for $a \in \mathbb{R}$. -/
@[expose] noncomputable def diskMoebiusAdd (a : ℝ) (z : ℂ) : ℂ :=
  blaschkeFactor (-(a : ℂ)) z

/-- Explicit function-level formula for `Complex.diskMoebiusAdd`. -/
theorem diskMoebiusAdd_def (a : ℝ) :
    diskMoebiusAdd a = fun z : ℂ ↦ ((a : ℂ) + z) / (1 + (a : ℂ) * z) := by
  funext z
  rw [diskMoebiusAdd, blaschkeFactor_def, map_neg, Complex.conj_ofReal, neg_mul,
    sub_neg_eq_add, sub_neg_eq_add, add_comm z (a : ℂ)]

/-- Pointwise evaluation of `Complex.diskMoebiusAdd`. -/
@[simp, grind =] theorem diskMoebiusAdd_apply (a : ℝ) (z : ℂ) :
    diskMoebiusAdd a z = ((a : ℂ) + z) / (1 + (a : ℂ) * z) :=
  congrFun (diskMoebiusAdd_def a) z

/-- Value of `Complex.diskMoebiusAdd a` at the origin. -/
theorem diskMoebiusAdd_zero (a : ℝ) : diskMoebiusAdd a 0 = (a : ℂ) := by
  simp [diskMoebiusAdd_apply]

/-- The subtractive real-parameter disk Möbius map
$\widetilde{m}_a(z) = (a - z)/(1 - az) = -\mathrm{blaschkeFactor}(a, z)$ for $a \in \mathbb{R}$. -/
@[expose] noncomputable def diskMoebiusSub (a : ℝ) (z : ℂ) : ℂ :=
  -blaschkeFactor (a : ℂ) z

/-- Explicit function-level formula for `Complex.diskMoebiusSub`. -/
theorem diskMoebiusSub_def (a : ℝ) :
    diskMoebiusSub a = fun z : ℂ ↦ ((a : ℂ) - z) / (1 - (a : ℂ) * z) := by
  funext z
  rw [diskMoebiusSub, blaschkeFactor_def, Complex.conj_ofReal, ← neg_div, neg_sub]

/-- Pointwise evaluation of `Complex.diskMoebiusSub`. -/
@[simp, grind =] theorem diskMoebiusSub_apply (a : ℝ) (z : ℂ) :
    diskMoebiusSub a z = ((a : ℂ) - z) / (1 - (a : ℂ) * z) :=
  congrFun (diskMoebiusSub_def a) z

/-- Value of `Complex.diskMoebiusSub a` at the origin. -/
theorem diskMoebiusSub_zero (a : ℝ) : diskMoebiusSub a 0 = (a : ℂ) := by
  simp [diskMoebiusSub_apply]

/-- Reflection identity $\widetilde{m}_a(z) = m_a(-z)$ relating the two real-parameter Möbius
maps. -/
theorem diskMoebiusSub_eq_diskMoebiusAdd_neg (a : ℝ) (z : ℂ) :
    diskMoebiusSub a z = diskMoebiusAdd a (-z) := by
  simp [diskMoebiusSub_apply, diskMoebiusAdd_apply, sub_eq_add_neg]

private lemma one_add_ofReal_mul_ne_zero {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + (a : ℂ) * z ≠ 0 := by
  have hlt : ‖-((a : ℂ) * z)‖ < 1 := by
    rw [norm_neg, norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg z) (abs_le.mpr ⟨ha.1, ha.2⟩)).trans_lt
      (mem_ball_zero_iff.mp hz)
  simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

/-- For `a ∈ (-1, 1)`, `Complex.diskMoebiusAdd a` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_ball_diskMoebiusAdd {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    Set.MapsTo (diskMoebiusAdd a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  have ha' : ‖-(a : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr ha
  exact mapsTo_ball_blaschkeFactor ha'

/-- For `a ∈ (-1, 1)`, `Complex.diskMoebiusSub a` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_ball_diskMoebiusSub {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    Set.MapsTo (diskMoebiusSub a) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [diskMoebiusSub_eq_diskMoebiusAdd_neg]; exact mapsTo_ball_diskMoebiusAdd ha (by simpa using hz)

/-- For `a ∈ [-1, 1]`, `Complex.diskMoebiusAdd a` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_diskMoebiusAdd {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    IsDiskSchur (diskMoebiusAdd a) := by
  refine ⟨fun z hz ↦ (hasDerivAt_blaschkeFactor_of_ne_zero (a := -(a : ℂ)) (z := z) (by
      simpa [Complex.conj_ofReal] using one_add_ofReal_mul_ne_zero ha hz)).differentiableAt
      |>.differentiableWithinAt, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < ‖1 + (a : ℂ) * z‖ := norm_pos_iff.mpr (one_add_ofReal_mul_ne_zero ha hz)
  have hsq := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (-(a : ℂ)) z
  simp only [map_neg, Complex.conj_ofReal, neg_mul, sub_neg_eq_add, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
  rw [add_comm z (a : ℂ)] at hsq
  rw [diskMoebiusAdd_apply, norm_div, div_le_one hden, ← sq_le_sq₀ (norm_nonneg _) hden.le]
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  linarith [hsq, mul_nonneg ha2 hz2]

/-- For `a ∈ [-1, 1]`, `Complex.diskMoebiusSub a` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_diskMoebiusSub {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    IsDiskSchur (diskMoebiusSub a) :=
  ((isDiskSchur_diskMoebiusAdd ha).comp_mapsTo differentiableOn_id.neg
    (fun _ hz ↦ by simpa using hz)).congr fun z _ ↦ (diskMoebiusSub_eq_diskMoebiusAdd_neg a z).symm

/-- Power series expansion of `Complex.diskMoebiusAdd a` on `Metric.ball (0 : ℂ) 1` for
`a ∈ (-1, 1)`. -/
theorem hasSum_diskMoebiusAdd {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then (a : ℂ) else ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ (n - 1)) * z ^ n)
      (diskMoebiusAdd a z) := by
  have hnorm : ‖-(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg a) (mem_ball_zero_iff.mp hz).le).trans_lt
      (abs_lt.mpr ⟨ha.1, ha.2⟩)
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (((1 - a ^ 2 : ℝ) : ℂ) * z)
  have hden : 1 + (a : ℂ) * z ≠ 0 := one_add_ofReal_mul_ne_zero ⟨ha.1.le, ha.2.le⟩ hz
  have halg : diskMoebiusAdd a z - (a : ℂ) =
      ((1 - a ^ 2 : ℝ) : ℂ) * z * (1 - -(a : ℂ) * z)⁻¹ := by
    rw [diskMoebiusAdd_apply, neg_mul, sub_neg_eq_add]; field_simp [hden]; push_cast; ring
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, halg]
  refine hgeom.congr_fun fun k ↦ ?_
  rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel, mul_pow]; ring

/-- Power series expansion of `Complex.diskMoebiusSub a` on `Metric.ball (0 : ℂ) 1` for
`a ∈ (-1, 1)`. -/
theorem hasSum_diskMoebiusSub {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1)) * z ^ n)
      (diskMoebiusSub a z) := by
  rw [diskMoebiusSub_eq_diskMoebiusAdd_neg]
  refine (hasSum_diskMoebiusAdd ha (by simpa using hz)).congr_fun fun n ↦ ?_
  rcases n with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have halg : (-(a : ℂ)) ^ k * (-1 : ℂ) ^ (k + 1) = -((a : ℂ) ^ k) := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, mul_neg_one]
    rw [show (-z) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * z ^ (k + 1) by
      rw [neg_eq_neg_one_mul, mul_pow]]
    calc -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k * z ^ (k + 1)
        = ((1 - a ^ 2 : ℝ) : ℂ) * ((-(a : ℂ)) ^ k * (-1 : ℂ) ^ (k + 1)) * z ^ (k + 1) := by
          rw [halg]; ring
      _ = ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * ((-1 : ℂ) ^ (k + 1) * z ^ (k + 1)) := by ring

/-- Zeroth Taylor coefficient of `Complex.diskMoebiusAdd a` at the origin. -/
theorem taylorCoeffZero_diskMoebiusAdd_zero (a : ℝ) :
    taylorCoeffZero (diskMoebiusAdd a) 0 = (a : ℂ) := by
  rw [taylorCoeffZero_zero, diskMoebiusAdd_zero]

/-- Higher Taylor coefficients `a_n(m_a) = (1 - a^2)(-a)^{n-1}` (`1 ≤ n`) of
`Complex.diskMoebiusAdd a` for `a ∈ (-1, 1)`. -/
theorem taylorCoeffZero_diskMoebiusAdd_succ {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    taylorCoeffZero (diskMoebiusAdd a) n = ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ (n - 1) := by
  have h := taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_diskMoebiusAdd ha hz) n
  rwa [ite_eq_right (fun h0 ↦ absurd h0 (by omega))] at h

/-- Modulus of the `n`-th Taylor coefficient (`1 ≤ n`) of `Complex.diskMoebiusAdd a` for
`a ∈ (-1, 1)`. -/
theorem norm_taylorCoeffZero_diskMoebiusAdd_succ {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖taylorCoeffZero (diskMoebiusAdd a) n‖ = (1 - a ^ 2) * |a| ^ (n - 1) := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  rw [taylorCoeffZero_diskMoebiusAdd_succ ha hn, norm_mul, norm_pow, norm_neg, norm_real,
    norm_real, Real.norm_of_nonneg ha2, Real.norm_eq_abs]

/-- Zeroth Taylor coefficient of `Complex.diskMoebiusSub a` at the origin. -/
theorem taylorCoeffZero_diskMoebiusSub_zero (a : ℝ) :
    taylorCoeffZero (diskMoebiusSub a) 0 = (a : ℂ) := by
  rw [taylorCoeffZero_zero, diskMoebiusSub_zero]

/-- Higher Taylor coefficients `a_n(\widetilde{m}_a) = -(1 - a^2) a^{n-1}` (`1 ≤ n`) of
`Complex.diskMoebiusSub a` for `a ∈ (-1, 1)`. -/
theorem taylorCoeffZero_diskMoebiusSub_succ {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    taylorCoeffZero (diskMoebiusSub a) n = -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1) := by
  have h := taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_diskMoebiusSub ha hz) n
  rwa [ite_eq_right (fun h0 ↦ absurd h0 (by omega))] at h

/-- Modulus of the `n`-th Taylor coefficient (`1 ≤ n`) of `Complex.diskMoebiusSub a` for
`a ∈ (-1, 1)`. -/
theorem norm_taylorCoeffZero_diskMoebiusSub_succ {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖taylorCoeffZero (diskMoebiusSub a) n‖ = (1 - a ^ 2) * |a| ^ (n - 1) := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  rw [taylorCoeffZero_diskMoebiusSub_succ ha hn, norm_mul, norm_neg, norm_pow, norm_real,
    norm_real, Real.norm_of_nonneg ha2, Real.norm_eq_abs]

/-- Complex derivative of `Complex.diskMoebiusAdd a` away from its pole `1 + az = 0`. -/
theorem deriv_diskMoebiusAdd {a : ℝ} {z : ℂ} (hz : 1 + (a : ℂ) * z ≠ 0) :
    deriv (diskMoebiusAdd a) z = ((1 - a ^ 2 : ℝ) : ℂ) / (1 + (a : ℂ) * z) ^ 2 := by
  have hd := hasDerivAt_blaschkeFactor_of_ne_zero (a := -(a : ℂ)) (z := z)
    (by simpa [Complex.conj_ofReal] using hz)
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, map_neg,
    Complex.conj_ofReal, neg_mul, sub_neg_eq_add] at hd
  exact hd.deriv

/-- Complex derivative of `Complex.diskMoebiusSub a` away from its pole `1 - az = 0`. -/
theorem deriv_diskMoebiusSub {a : ℝ} {z : ℂ} (hz : 1 - (a : ℂ) * z ≠ 0) :
    deriv (diskMoebiusSub a) z = -((1 - a ^ 2 : ℝ) : ℂ) / (1 - (a : ℂ) * z) ^ 2 := by
  have hd := (hasDerivAt_blaschkeFactor_of_ne_zero (a := (a : ℂ)) (z := z)
    (by simpa [Complex.conj_ofReal] using hz)).neg
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.conj_ofReal] at hd
  exact (hd.congr_deriv (neg_div _ _).symm).deriv

private lemma iteratedDeriv_succ_diskMoebiusSub (a : ℝ) (k : ℕ) {z : ℂ}
    (hz : 1 - (a : ℂ) * z ≠ 0) :
    iteratedDeriv (k + 1) (diskMoebiusSub a) z =
      -(((k + 1).factorial : ℂ) * ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k) /
        (1 - (a : ℂ) * z) ^ (k + 2) := by
  induction k generalizing z with
  | zero => simpa [iteratedDeriv_one] using deriv_diskMoebiusSub hz
  | succ k ih =>
    let C : ℂ := -(((k + 1).factorial : ℂ) * ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k)
    have hopen : IsOpen {w : ℂ | 1 - (a : ℂ) * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv (k + 1) (diskMoebiusSub a) =ᶠ[𝓝 z]
        fun w : ℂ ↦ C * ((1 - (a : ℂ) * w) ^ (k + 2))⁻¹ := by
      filter_upwards [hopen.mem_nhds hz] with w hw; rw [ih hw, div_eq_mul_inv]
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (a : ℂ) * w) (-(a : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).const_sub 1
    have hpow := ((hlin.fun_pow (k + 2)).fun_inv (pow_ne_zero (k + 2) hz)).const_mul C
    rw [iteratedDeriv_succ, hev.deriv_eq, hpow.deriv]
    have hne2 : (1 - (a : ℂ) * z) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hz
    have hne3 : (1 - (a : ℂ) * z) ^ (k + 3) ≠ 0 := pow_ne_zero (k + 3) hz
    have hpow_sub : (1 - (a : ℂ) * z) ^ (k + 2 - 1) = (1 - (a : ℂ) * z) ^ (k + 1) := rfl
    have hpow_sq : (1 - (a : ℂ) * z) ^ (k + 1 + 2) =
        (1 - (a : ℂ) * z) ^ (k + 1) * (1 - (a : ℂ) * z) ^ 2 := by
      rw [show k + 1 + 2 = (k + 1) + 2 from rfl, pow_add]
    have hpow_2 : ((1 - (a : ℂ) * z) ^ (k + 2)) ^ 2 =
        (1 - (a : ℂ) * z) ^ (k + 2) * (1 - (a : ℂ) * z) ^ (k + 2) := sq _
    have hpow_k2 : (1 - (a : ℂ) * z) ^ (k + 2) =
        (1 - (a : ℂ) * z) ^ (k + 1) * (1 - (a : ℂ) * z) := pow_succ _ (k + 1)
    simp only [C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hpow_sub, hpow_sq, hpow_2, hpow_k2]; field_simp [hz, hne2, hne3]; ring

/-- Normalized `n`-th derivative formula
`iteratedDeriv n (diskMoebiusSub a) z / n! = -(1 - a^2) a^{n-1} / (1 - az)^{n+1}` for `1 ≤ n`
away from `1 - az = 0`. -/
theorem iteratedDeriv_diskMoebiusSub_div_factorial {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : 1 - (a : ℂ) * z ≠ 0) :
    iteratedDeriv n (diskMoebiusSub a) z / (n.factorial : ℂ) =
      -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1) / (1 - (a : ℂ) * z) ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  rw [iteratedDeriv_succ_diskMoebiusSub a k hz, Nat.add_sub_cancel]
  field_simp [hfac, pow_ne_zero (k + 2) hz]

/-- Real-point modulus specialization of `iteratedDeriv_diskMoebiusSub_div_factorial` for
`a ∈ [0, 1)`, `r ∈ [0, 1)`, and `1 ≤ n`. -/
theorem norm_iteratedDeriv_diskMoebiusSub_div_factorial {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n (diskMoebiusSub a) (r : ℂ)‖ / (n.factorial : ℝ) =
      (1 - a ^ 2) * a ^ (n - 1) / (1 - a * r) ^ (n + 1) := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have har : 0 < 1 - a * r := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  have hz : 1 - (a : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast har.ne'
  have h := congrArg norm (iteratedDeriv_diskMoebiusSub_div_factorial hn hz)
  have hcast : 1 - (a : ℂ) * (r : ℂ) = ((1 - a * r : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, Complex.norm_natCast] at h
  rw [h, hcast, norm_div, norm_mul, norm_neg, norm_pow, norm_pow, norm_real, norm_real, norm_real,
    Real.norm_of_nonneg ha2, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg har.le]

end RealDiskMoebius

/-! ### Pick's invariant Schwarz lemma and the higher-order Schwarz lemma -/

section PickAndHigherOrderSchwarz

/-- **Pick's invariant Schwarz lemma**: every `f` in `Complex.IsDiskSchur` satisfies
`‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.norm_le_add_div_one_add_mul {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases hf.lt_one_or_eqOn_const with hlt | ⟨c, hc1, heq⟩
  · have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun _ hw ↦ mem_ball_zero_iff.mpr (hlt _ hw)
    have hw0 : ‖f 0‖ < 1 := hlt 0 h0
    let ζ : ℂ := (f z - f 0) / (1 - starRingEnd ℂ (f 0) * f z)
    have hζ_le : ‖ζ‖ ≤ ‖z‖ := by
      have hp := TauCeti.pseudoHyperbolicExpr_map_le hf.differentiableOn hmaps hz h0
      rwa [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right] at hp
    have hζ1 : ‖ζ‖ < 1 := hζ_le.trans_lt hz1
    have hinv : f z = (ζ + f 0) / (1 + starRingEnd ℂ (f 0) * ζ) := by
      have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw0 (hmaps hz)
      simpa [ζ, sub_neg_eq_add, neg_mul] using h.symm
    have hden_pos : 0 < ‖1 + starRingEnd ℂ (f 0) * ζ‖ := by
      have hlt' : ‖-(starRingEnd ℂ (f 0) * ζ)‖ < 1 := by
        rw [norm_neg, norm_mul, norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg ζ) hw0.le).trans_lt hζ1
      exact norm_pos_iff.mpr
        (by simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt').ne_zero)
    have hstep1 : ‖f z‖ ≤ (‖f 0‖ + ‖ζ‖) / (1 + ‖f 0‖ * ‖ζ‖) := by
      rw [hinv, norm_div, div_le_div_iff₀ hden_pos (by positivity),
        ← sq_le_sq₀ (by positivity) (by positivity)]
      have hre : (starRingEnd ℂ (f 0) * ζ).re ≤ ‖f 0‖ * ‖ζ‖ :=
        (re_le_norm _).trans_eq (by rw [norm_mul, norm_conj])
      have hnum_sq : ‖ζ + f 0‖ ^ 2 = ‖ζ‖ ^ 2 + ‖f 0‖ ^ 2 + 2 * (starRingEnd ℂ (f 0) * ζ).re := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
        ring
      have hden_sq : ‖1 + starRingEnd ℂ (f 0) * ζ‖ ^ 2 =
          1 + ‖f 0‖ ^ 2 * ‖ζ‖ ^ 2 + 2 * (starRingEnd ℂ (f 0) * ζ).re := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
          conj_im, one_re, one_im]; ring
      have hid : (‖f 0‖ + ‖ζ‖) ^ 2 * ‖1 + starRingEnd ℂ (f 0) * ζ‖ ^ 2 -
          ‖ζ + f 0‖ ^ 2 * (1 + ‖f 0‖ * ‖ζ‖) ^ 2 =
          2 * (1 - ‖f 0‖ ^ 2) * (1 - ‖ζ‖ ^ 2) *
            (‖f 0‖ * ‖ζ‖ - (starRingEnd ℂ (f 0) * ζ).re) := by rw [hnum_sq, hden_sq]; ring
      nlinarith [hid, hre, mul_nonneg (show 0 ≤ 1 - ‖f 0‖ ^ 2 by nlinarith [norm_nonneg (f 0)])
        (show 0 ≤ 1 - ‖ζ‖ ^ 2 by nlinarith [norm_nonneg ζ])]
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hζ_le, show 0 ≤ 1 - ‖f 0‖ ^ 2 by nlinarith [norm_nonneg (f 0)]]
  · rw [heq hz, heq h0]; simp only [Function.const_apply, hc1, one_mul]
    rw [div_self (by positivity)]

private lemma isDiskSchur_dslope_zero {f : ℂ → ℂ} (hf : IsDiskSchur f) (hf0 : f 0 = 0) :
    IsDiskSchur (dslope f 0) := by
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf.differentiableOn
  have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rw [hf0]; exact fun _ hz ↦ mem_closedBall_zero_iff.mpr (hf.norm_le_one hz)
  exact ⟨hd, fun _ hz ↦ by
    simpa using norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hmaps hz⟩

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (j : ℕ) :
    taylorCoeffZero (dslope f 0) j = taylorCoeffZero f (j + 1) := by
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else taylorCoeffZero (dslope f 0) (n - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := fun z hz ↦ by
    have hmul : z * dslope f 0 z = f z := by simpa [hf0] using sub_smul_dslope f 0 z
    rw [← hmul]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, sub_zero]
    refine ((hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun k ↦ ?_
    rw [ite_eq_right (fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)), Nat.add_sub_cancel, pow_succ]
    ring
  exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum (j + 1)).symm

/-- **Higher-order Schwarz lemma**: if `f ∈ IsDiskSchur` has vanishing derivatives at the origin of
all orders `j < m`, then `‖f z‖ ≤ ‖z‖ ^ m` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.norm_le_pow_of_iteratedDeriv_zero_eq_zero {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {m : ℕ} (h0 : ∀ j < m, iteratedDeriv j f 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ ‖z‖ ^ m := by
  induction m generalizing f with
  | zero => simpa using hf.norm_le_one hz
  | succ m ih =>
    have hf0 : f 0 = 0 := by simpa [iteratedDeriv_zero] using h0 0 (Nat.zero_lt_succ m)
    have hg : IsDiskSchur (dslope f 0) := isDiskSchur_dslope_zero hf hf0
    have hg0 : ∀ j < m, iteratedDeriv j (dslope f 0) 0 = 0 := fun j hj ↦ by
      have htc := taylorCoeffZero_dslope_zero hf.differentiableOn hf0 j
      rw [taylorCoeffZero_def, taylorCoeffZero_def, h0 (j + 1) (Nat.add_lt_add_right hj 1),
        zero_div, div_eq_zero_iff] at htc
      exact htc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    have hmul : f z = z * dslope f 0 z := by simpa [hf0] using (sub_smul_dslope f 0 z).symm
    rw [hmul, norm_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih hg hg0) (norm_nonneg z)

/-- If `f ∈ IsDiskSchur` has vanishing derivatives at `0` up to order `m - 1` with `1 ≤ m`, then
`f` maps `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.mapsTo_ball_of_iteratedDeriv_zero_eq_zero {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {m : ℕ} (hm : 1 ≤ m) (h0 : ∀ j < m, iteratedDeriv j f 0 = 0) :
    Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
  mem_ball_zero_iff.mpr ((hf.norm_le_pow_of_iteratedDeriv_zero_eq_zero h0 hz).trans_lt
    (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)))

end PickAndHigherOrderSchwarz

/-! ### Wiener's coefficient bound and Dai–Pan higher-order Schwarz–Pick inequality -/

section WienerAndDaiPan

private noncomputable def iterDslope : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, φ => φ
  | k + 1, φ => dslope (iterDslope k φ) 0

private lemma iterDslope_spec {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (m : ℕ)
    (h0 : ∀ j < m, iteratedDeriv j φ 0 = 0) :
    DifferentiableOn ℂ (iterDslope m φ) (Metric.ball 0 1) ∧
      (∀ z : ℂ, φ z = z ^ m * iterDslope m φ z) ∧
      ∀ k : ℕ, taylorCoeffZero (iterDslope m φ) k = taylorCoeffZero φ (k + m) := by
  induction m with
  | zero => exact ⟨hφ, fun _ ↦ by simp [iterDslope], fun _ ↦ by simp [iterDslope]⟩
  | succ m ih =>
    obtain ⟨hd, hmul, htc⟩ := ih fun j hj ↦ h0 j (Nat.lt_succ_of_lt hj)
    have hzero : iterDslope m φ 0 = 0 := by
      have hm := htc 0
      rwa [taylorCoeffZero_zero, zero_add, taylorCoeffZero_def, h0 m (Nat.lt_succ_self m),
        zero_div] at hm
    have hd' : DifferentiableOn ℂ (iterDslope (m + 1) φ) (Metric.ball 0 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hd
    refine ⟨hd', fun z ↦ ?_, fun k ↦ ?_⟩
    · have hstep : z * iterDslope (m + 1) φ z = iterDslope m φ z := by
        simpa [iterDslope, hzero] using sub_smul_dslope (iterDslope m φ) 0 z
      rw [hmul z, ← hstep, pow_succ]; ring
    · rw [iterDslope, taylorCoeffZero_dslope_zero hd hzero k, htc (k + 1), add_assoc, add_comm 1 m]

private lemma contDiffAt_pow_id (m : ℕ) {n : WithTop ℕ∞} {x : ℂ} :
    ContDiffAt ℂ n (fun u : ℂ ↦ u ^ m) x :=
  ContDiffAt.pow contDiffAt_id m

private lemma iteratedDeriv_pow_mul_zero_of_lt {n m : ℕ} (hnm : n < m) {G : ℂ → ℂ}
    (hG : ContDiffAt ℂ n G 0) :
    iteratedDeriv n (fun u : ℂ ↦ u ^ m * G u) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (contDiffAt_pow_id m) hG]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h him), Nat.cast_zero, mul_zero,
    zero_mul]

private lemma iteratedDeriv_pow_mul_zero_self (n : ℕ) {G : ℂ → ℂ} (hG : ContDiffAt ℂ n G 0) :
    iteratedDeriv n (fun u : ℂ ↦ u ^ n * G u) 0 = (n.factorial : ℂ) * G 0 := by
  rw [iteratedDeriv_fun_mul (contDiffAt_pow_id n) hG, Finset.sum_eq_single n]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  · intro i _ hin
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h hin), Nat.cast_zero, mul_zero,
      zero_mul]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma exists_symmetrized_isDiskSchur {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ g : ℂ → ℂ, IsDiskSchur g ∧ g 0 = f 0 ∧ taylorCoeffZero g n = taylorCoeffZero f n ∧
      ∀ j < n, iteratedDeriv j (fun z ↦ g z - f 0) 0 = 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := exp (2 * Real.pi * I / (n : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    have harg : 2 * Real.pi * I / (n : ℂ) = ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * I := by
      push_cast; ring
    dsimp [ω]; rw [harg]; exact norm_exp_ofReal_mul_I _
  have hω_pow : ω ^ n = 1 := by rw [← exp_natCast_mul, mul_div_cancel₀ _ hn_ne, exp_two_pi_mul_I]
  let g : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, f (ω ^ k * z)
  have hrot_mem : ∀ (k : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → ω ^ k * z ∈ Metric.ball 0 1 := by
    intro k z hz; rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hg_schur : IsDiskSchur g := by
    refine ⟨DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun k _ ↦
        hf.differentiableOn.comp (differentiableOn_id.const_mul (ω ^ k))
          fun _ hw ↦ hrot_mem k hw) _, fun z hz ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn_pos, mul_one]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hf.norm_le_one (hrot_mem k hz)).trans_eq (by simp))
  let c : ℕ → ℂ := fun m ↦
    taylorCoeffZero f m * ((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (ω ^ m) ^ k)
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ c m * z ^ m) (g z) := fun z hz ↦ by
    have hterm : ∀ k ∈ Finset.range n,
        HasSum (fun m : ℕ ↦ taylorCoeffZero f m * (ω ^ m) ^ k * z ^ m) (f (ω ^ k * z)) :=
      fun k _ ↦ (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn (hrot_mem k hz)).congr_fun
        fun m ↦ by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]; ring
    refine ((hasSum_sum hterm).mul_left (n : ℂ)⁻¹).congr_fun fun m ↦ ?_
    simp only [c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]; ring
  have hg0 : g 0 = f 0 := by
    simpa [c, taylorCoeffZero_zero, hn_ne] using taylorCoeffZero_eq_of_hasSum_on_ball hg_sum 0
  have hgn : taylorCoeffZero g n = taylorCoeffZero f n := by
    simpa [c, hω_pow, hn_ne] using taylorCoeffZero_eq_of_hasSum_on_ball hg_sum n
  refine ⟨g, hg_schur, hg0, hgn, fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
  · simp [hg0]
  · have hωj_ne : ω ^ j ≠ 1 := by
      rw [← exp_natCast_mul, ne_eq, exp_eq_one_iff]
      rintro ⟨k, hk⟩
      have hcast : ((j : ℂ) * (2 * ↑Real.pi * I / (n : ℂ))).im =
          (j : ℝ) * (2 * Real.pi / (n : ℝ)) := by
        rw [show (j : ℂ) * (2 * ↑Real.pi * I / (n : ℂ)) =
          (((j : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * I by push_cast; ring, mul_I_im, ofReal_re]
      have hkcast : ((k : ℂ) * (2 * ↑Real.pi * I)).im = (k : ℝ) * (2 * Real.pi) := by
        rw [show (k : ℂ) * (2 * ↑Real.pi * I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by
          push_cast; ring, mul_I_im, ofReal_re]
      have him := congrArg im hk; rw [hcast, hkcast] at him
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hj_eq : (j : ℝ) = (k : ℝ) * (n : ℝ) := by
        have h1 : (j : ℝ) * (2 * Real.pi) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
          calc (j : ℝ) * (2 * Real.pi) / (n : ℝ) = (j : ℝ) * (2 * Real.pi / (n : ℝ)) := by ring
            _ = (k : ℝ) * (2 * Real.pi) := him
        exact mul_right_cancel₀ (mul_pos two_pos Real.pi_pos).ne'
          (by linarith [(div_eq_iff hn_pos.ne').mp h1])
      have hk_int : (j : ℤ) = k * (n : ℤ) := by exact_mod_cast hj_eq
      rcases le_or_gt k 0 with hk0 | hkpos
      · have : (j : ℤ) ≤ 0 := by nlinarith [show (0 : ℤ) ≤ (n : ℤ) by omega]
        omega
      · have : (n : ℤ) ≤ (j : ℤ) := by nlinarith [show (1 : ℤ) ≤ k by omega]
        omega
    have hgeom : ∑ k ∈ Finset.range n, (ω ^ j) ^ k = 0 := by
      rw [geom_sum_eq hωj_ne, ← pow_mul, mul_comm j n, pow_mul, hω_pow, one_pow, sub_self, zero_div]
    have htc := taylorCoeffZero_eq_of_hasSum_on_ball hg_sum j
    rw [taylorCoeffZero_def] at htc; simp only [c, hgeom, mul_zero, div_eq_zero_iff] at htc
    have hgj := htc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    simpa [sub_eq_neg_add, iteratedDeriv_const_add hjpos] using hgj

/-- **Wiener's coefficient inequality**: for every `f ∈ IsDiskSchur` and every `n ≥ 1`,
`‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2`. -/
theorem IsDiskSchur.norm_taylorCoeffZero_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [taylorCoeffZero_zero]
  by_cases ha0 : ‖f 0‖ = 1
  · have hev : f =ᶠ[𝓝 (0 : ℂ)] Function.const ℂ (f 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun _ hw ↦
        hf.eqOn_const_of_norm_eq_one h0_mem ha0 hw
    have hnpos : 0 < n := by omega
    rw [taylorCoeffZero_def, hev.iteratedDeriv_eq n, norm_div, Complex.norm_natCast]
    change ‖iteratedDeriv n (fun _ : ℂ ↦ f 0) 0‖ / (n.factorial : ℝ) ≤ 1 - ‖f 0‖ ^ 2
    rw [iteratedDeriv_const, ite_eq_right (fun h ↦ absurd h hnpos.ne')]; simp [ha0]
  · have ha0_lt : ‖f 0‖ < 1 := lt_of_le_of_ne (hf.norm_le_one h0_mem) ha0
    obtain ⟨g, hg_schur, hg0, hgn, hg₀_zero⟩ := exists_symmetrized_isDiskSchur hf hn
    let g₀ : ℂ → ℂ := fun z ↦ g z - f 0
    obtain ⟨hG_diff, hG_eq, hG_tc⟩ :=
      iterDslope_spec (hg_schur.differentiableOn.sub_const (f 0)) n hg₀_zero
    have hG0 : iterDslope n g₀ 0 = taylorCoeffZero f n := by
      have h := hG_tc 0
      have hsub : iteratedDeriv n g₀ 0 = iteratedDeriv n g 0 := by
        simpa [g₀, sub_eq_neg_add] using iteratedDeriv_const_add (by omega : 0 < n) (-f 0)
          (f := g) (x := 0)
      rwa [taylorCoeffZero_zero, zero_add, taylorCoeffZero_def, hsub, ← taylorCoeffZero_def,
        hgn] at h
    have hg_maps : Set.MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) := by
      rcases hg_schur.lt_one_or_eqOn_const with hlt | ⟨c', hc'1, heq⟩
      · exact fun _ hw ↦ mem_ball_zero_iff.mpr (hlt _ hw)
      · exfalso; have h1 := heq h0_mem; rw [Function.const_apply, hg0] at h1; linarith [h1 ▸ ha0_lt]
    let h : ℂ → ℂ := fun z ↦ (g z - f 0) / (1 - starRingEnd ℂ (f 0) * g z)
    have hh_schur : IsDiskSchur h :=
      ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha0_lt).comp
          hg_schur.differentiableOn hg_maps,
        fun _ hz ↦ (mem_ball_zero_iff.mp
          (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0_lt (hg_maps hz))).le⟩
    let K : ℂ → ℂ := fun z ↦ iterDslope n g₀ z / (1 - starRingEnd ℂ (f 0) * g z)
    have hK_diff : DifferentiableOn ℂ K (Metric.ball 0 1) :=
      hG_diff.div ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const _).mul hg_schur.differentiableOn)) fun _ hw ↦
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hg_maps hw) (mem_ball_zero_iff.mpr ha0_lt)
    have hh_eq : ∀ z : ℂ, h z = z ^ n * K z := fun z ↦ by
      simp only [h, K, mul_div_assoc', ← hG_eq z, g₀]
    have hh_zero : ∀ j < n, iteratedDeriv j h 0 = 0 := fun j hj ↦ by
      rw [show h = fun z ↦ z ^ n * K z from funext hh_eq]
      exact iteratedDeriv_pow_mul_zero_of_lt hj
        ((hK_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)).contDiffAt)
    have hK_le : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖K r‖ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      have hbound := hh_schur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hh_zero
        (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)
      rw [hh_eq, norm_mul, norm_pow] at hbound
      exact le_of_mul_le_mul_left (hbound.trans_eq (mul_one _).symm)
        (pow_pos (by rw [norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.1) n)
    have hlim : Tendsto (fun r : ℝ ↦ ‖K r‖) (𝓝[>] 0) (𝓝 ‖K 0‖) :=
      (hK_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)).continuousAt.norm.tendsto.comp
        ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)
    have hden0 : ‖(1 : ℂ) - starRingEnd ℂ (f 0) * f 0‖ = 1 - ‖f 0‖ ^ 2 :=
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha0_lt.le
    simpa only [K, hG0, hg0, norm_div, hden0,
      div_le_one (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha0_lt)] using
      le_of_tendsto hlim hK_le

private lemma analyticAt_inv_one_sub_mul_pow (β : ℂ) (k : ℕ) :
    AnalyticAt ℂ (fun u : ℂ ↦ ((1 - β * u) ^ k)⁻¹) 0 := by
  have hopen : IsOpen {u : ℂ | 1 - β * u ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  exact ((((differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_const β).mul differentiableOn_id)).pow k).inv
      fun _ hw ↦ pow_ne_zero k hw).analyticAt (hopen.mem_nhds (by simp))

private lemma iteratedDeriv_inv_one_sub_mul_pow (β : ℂ) (k m : ℕ) {u : ℂ}
    (hu : 1 - β * u ≠ 0) :
    iteratedDeriv m (fun w : ℂ ↦ ((1 - β * w) ^ k)⁻¹) u =
      (k.ascFactorial m : ℂ) * β ^ m * ((1 - β * u) ^ (k + m))⁻¹ := by
  induction m generalizing k u with
  | zero => simp
  | succ m ih =>
    have hopen : IsOpen {w : ℂ | 1 - β * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv m (fun w : ℂ ↦ ((1 - β * w) ^ k)⁻¹) =ᶠ[𝓝 u]
        fun w : ℂ ↦ ((k.ascFactorial m : ℂ) * β ^ m) * ((1 - β * w) ^ (k + m))⁻¹ := by
      filter_upwards [hopen.mem_nhds hu] with w hw; exact ih k hw
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - β * w) (-β) u := by
      simpa using ((hasDerivAt_id u).const_mul β).const_sub 1
    have hpow := ((hlin.fun_pow (k + m)).fun_inv (pow_ne_zero (k + m) hu)).const_mul
      ((k.ascFactorial m : ℂ) * β ^ m)
    rw [iteratedDeriv_succ, hev.deriv_eq, hpow.deriv, Nat.ascFactorial_succ, Nat.cast_mul,
      Nat.cast_add, pow_succ]
    have hne1 : (1 - β * u) ^ (k + m) ≠ 0 := pow_ne_zero (k + m) hu
    have hne2 : (1 - β * u) ^ (k + (m + 1)) ≠ 0 := pow_ne_zero (k + (m + 1)) hu
    rcases eq_or_ne (k + m) 0 with hkm0 | hkm_ne
    · have hk0 : k = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hk0 hm0; simp
    · have hkm1 : k + m = (k + m - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hkm_ne)).symm
      have hpow_succ : (1 - β * u) ^ (k + m) = (1 - β * u) ^ (k + m - 1) * (1 - β * u) := by
        conv_lhs => rw [hkm1, pow_succ]
      have hpow_add : (1 - β * u) ^ (k + (m + 1)) = (1 - β * u) ^ (k + m) * (1 - β * u) := by
        rw [← add_assoc, pow_succ]
      have hpow_1 : ((1 - β * u) ^ (k + m)) ^ 1 = (1 - β * u) ^ (k + m) := pow_one _
      rw [hpow_add]; conv_lhs => rw [hpow_1, hpow_succ]
      field_simp [hu, hne1, hne2]; rw [hpow_succ]; ring

private lemma choose_mul_factorial_mul_ascFactorial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k * k.factorial * k.ascFactorial (n - k) =
      n.factorial * (n - 1).choose (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hk1 hkn)
  have hk'n' : k' ≤ n' := by omega
  have h1 : (k' + 1).factorial * (k' + 1).ascFactorial (n' + 1 - (k' + 1)) =
      (k' + 1) * n'.factorial := by
    rw [Nat.add_sub_add_right, Nat.factorial_succ, mul_assoc,
      Nat.factorial_mul_ascFactorial k' (n' - k'), Nat.add_sub_of_le hk'n']
  have h2 : (n' + 1).choose (k' + 1) * (k' + 1) = (n' + 1) * n'.choose k' := by
    linarith [Nat.add_one_mul_choose_eq n' k']
  calc (n' + 1).choose (k' + 1) * (k' + 1).factorial * (k' + 1).ascFactorial (n' + 1 - (k' + 1))
      = ((n' + 1).choose (k' + 1) * (k' + 1)) * n'.factorial := by rw [mul_assoc, h1]; ring
    _ = ((n' + 1) * n'.factorial) * n'.choose k' := by rw [h2]; ring
    _ = (n' + 1).factorial * (n' + 1 - 1).choose (k' + 1 - 1) := by simp [Nat.factorial_succ]

private lemma moebiusTerm_iteratedDeriv (F : ℂ → ℂ) (α β : ℂ) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    iteratedDeriv n (fun u : ℂ ↦ taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k) 0 =
      taylorCoeffZero F k *
        ((n.factorial : ℂ) * ((n - 1).choose (k - 1) : ℂ) * α ^ k * β ^ (n - k)) := by
  have hrew : (fun u : ℂ ↦ taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k) =
      fun u : ℂ ↦ (taylorCoeffZero F k * α ^ k) * (u ^ k * ((1 - β * u) ^ k)⁻¹) := by
    ext u; simp only [mul_pow, inv_pow]; ring
  rw [hrew, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (contDiffAt_pow_id k)
      (analyticAt_inv_one_sub_mul_pow β k).contDiffAt, Finset.sum_eq_single k]
  · rw [iteratedDeriv_fun_pow_zero]; simp only [↓reduceIte]
    rw [iteratedDeriv_inv_one_sub_mul_pow β k (n - k) (by simp)]
    simp only [mul_zero, sub_zero, one_pow, inv_one, mul_one]
    have hcomb := congrArg (Nat.cast (R := ℂ)) (choose_mul_factorial_mul_ascFactorial hk1 hkn)
    push_cast at hcomb
    have hassoc : (n.choose k : ℂ) * (k.factorial : ℂ) *
        ((k.ascFactorial (n - k) : ℂ) * β ^ (n - k)) =
        ((n.choose k : ℂ) * (k.factorial : ℂ) * (k.ascFactorial (n - k) : ℂ)) *
          β ^ (n - k) := by ring
    rw [hassoc, hcomb]; ring
  · intro i _ hik
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h hik), Nat.cast_zero,
      mul_zero, zero_mul]
  · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk_not

private lemma iteratedDeriv_div_factorial_eq_moebius_sum {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let ψ : ℂ → ℂ := fun ξ ↦ (ξ - -z) / (1 - starRingEnd ℂ (-z) * ξ)
    let α : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹
    let β : ℂ := starRingEnd ℂ z * α
    iteratedDeriv n f z / (n.factorial : ℂ) =
      ∑ j ∈ Finset.range n, taylorCoeffZero (f ∘ ψ) (j + 1) *
        (((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1))) := by
  intro ψ α β
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_neg : ‖-z‖ < 1 := by simpa using hz1
  let F : ℂ → ℂ := f ∘ ψ
  have hF_schur : IsDiskSchur F :=
    hf.comp_mapsTo (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz_neg)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_neg)
  let P : ℂ → ℂ := fun ξ ↦ ∑ k ∈ Finset.range (n + 1), taylorCoeffZero F k * ξ ^ k
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_id.pow k).const_mul _
  have hFP_zero : ∀ j < n + 1, iteratedDeriv j (F - P) 0 = 0 := fun j hj ↦ by
    have hF_c : ContDiffAt ℂ j F 0 :=
      (hF_schur.differentiableOn.analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hterm_P : ∀ k ∈ Finset.range (n + 1),
        ContDiffAt ℂ j (fun ξ : ℂ ↦ taylorCoeffZero F k * ξ ^ k) 0 :=
      fun k _ ↦ contDiffAt_const.mul (contDiffAt_pow_id k)
    rw [iteratedDeriv_sub hF_c (ContDiffAt.sum hterm_P), sub_eq_zero]; symm
    change iteratedDeriv j (fun ξ ↦ ∑ k ∈ Finset.range (n + 1), taylorCoeffZero F k * ξ ^ k) 0 =
      iteratedDeriv j F 0
    rw [iteratedDeriv_fun_sum hterm_P, Finset.sum_eq_single j]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; simp only [↓reduceIte]
      rw [taylorCoeffZero_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
    · intro k _ hkj
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
        ite_eq_right (fun h ↦ absurd h hkj.symm), Nat.cast_zero, mul_zero]
    · intro hj_not; exact absurd (Finset.mem_range.mpr hj) hj_not
  obtain ⟨hR_diff, hR_eq, -⟩ :=
    iterDslope_spec (hF_schur.differentiableOn.sub hP_diff) (n + 1) hFP_zero
  let ζ : ℂ → ℂ := fun w ↦ (w - z) / (1 - starRingEnd ℂ z * w)
  let U : Set ℂ := {u : ℂ | u + z ∈ Metric.ball (0 : ℂ) 1}
  have hU_open : IsOpen U := isOpen_ball.preimage (continuous_id.add continuous_const)
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using hz
  let G : ℂ → ℂ := fun u ↦
    ((1 - starRingEnd ℂ z * (u + z)) ^ (n + 1))⁻¹ * iterDslope (n + 1) (F - P) (ζ (u + z))
  have hG_diff : DifferentiableOn ℂ G U := by
    have hadd : DifferentiableOn ℂ (fun u : ℂ ↦ u + z) U := differentiableOn_id.add_const z
    have hdenU : DifferentiableOn ℂ (fun u : ℂ ↦ ((1 - starRingEnd ℂ z * (u + z)) ^ (n + 1))⁻¹) U :=
      (((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const _).mul hadd)).pow (n + 1)).inv fun _ hu ↦
          pow_ne_zero (n + 1) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu hz)
    exact hdenU.mul (hR_diff.comp
      ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz1).comp hadd fun _ hu ↦ hu)
      ((TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz1).comp fun _ hu ↦ hu))
  have hα_ne : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).ne'
  have hζ_shift : ∀ u ∈ U, ζ (u + z) = α * u * (1 - β * u)⁻¹ := fun u hu ↦ by
    have hden1 : 1 - starRingEnd ℂ z * (u + z) ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu hz
    have hconj : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
    have hden_eq : 1 - starRingEnd ℂ z * (u + z) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - β * u) := by
      simp only [β, α]
      calc 1 - starRingEnd ℂ z * (u + z)
          = (1 - starRingEnd ℂ z * z) - starRingEnd ℂ z * u := by ring
        _ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ z * u := by rw [hconj]; push_cast; ring
        _ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - starRingEnd ℂ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * u) := by
              field_simp [hα_ne]
    have hden2 : 1 - β * u ≠ 0 := fun h0 ↦ hden1 (by rw [hden_eq, h0, mul_zero])
    simp only [ζ, add_sub_cancel_right, hden_eq, α]; field_simp [hα_ne, hden2]
  have hf_shift : (fun u : ℂ ↦ f (u + z)) =ᶠ[𝓝 (0 : ℂ)] fun u : ℂ ↦
      (∑ k ∈ Finset.range (n + 1), taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k) +
        u ^ (n + 1) * G u := by
    filter_upwards [hU_open.mem_nhds h0U] with u hu
    have hlinv : ψ (ζ (u + z)) = u + z :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz1 hu
    calc f (u + z) = F (ζ (u + z)) := by simp [F, hlinv]
      _ = P (ζ (u + z)) + (ζ (u + z)) ^ (n + 1) * iterDslope (n + 1) (F - P) (ζ (u + z)) :=
            eq_add_of_sub_eq' (hR_eq (ζ (u + z)))
      _ = (∑ k ∈ Finset.range (n + 1), taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k) +
            u ^ (n + 1) * G u := by
            simp only [P, G]; congr 1
            · exact Finset.sum_congr rfl fun k _ ↦ by rw [hζ_shift u hu]
            · simp only [ζ, add_sub_cancel_right, div_eq_mul_inv, mul_pow, inv_pow]; ring
  have hterm_cont : ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℂ n (fun u : ℂ ↦ taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k) 0 := by
    intro k _
    have h1 : ContDiffAt ℂ n (fun u : ℂ ↦ (1 - β * u)⁻¹) 0 := by
      simpa only [pow_one] using (analyticAt_inv_one_sub_mul_pow β 1).contDiffAt (n := n)
    exact contDiffAt_const.mul (ContDiffAt.pow ((contDiffAt_const.mul contDiffAt_id).mul h1) k)
  have hG_c : ContDiffAt ℂ n G 0 := (hG_diff.analyticAt (hU_open.mem_nhds h0U)).contDiffAt
  have hrem_cont : ContDiffAt ℂ n (fun u : ℂ ↦ u ^ (n + 1) * G u) 0 :=
    (contDiffAt_pow_id (n + 1)).mul hG_c
  have hderiv_eq : iteratedDeriv n f z =
      ∑ j ∈ Finset.range n, taylorCoeffZero F (j + 1) *
        ((n.factorial : ℂ) * ((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1))) := by
    have hshift : iteratedDeriv n f z = iteratedDeriv n (fun u : ℂ ↦ f (u + z)) 0 := by
      simpa using (congr_fun (iteratedDeriv_comp_add_const n f z) 0).symm
    have hsplit : (fun u : ℂ ↦
        ∑ k ∈ Finset.range (n + 1), taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k +
          u ^ (n + 1) * G u) =
        (fun u : ℂ ↦
          ∑ k ∈ Finset.range (n + 1), taylorCoeffZero F k * (α * u * (1 - β * u)⁻¹) ^ k) +
          fun u : ℂ ↦ u ^ (n + 1) * G u := rfl
    rw [hshift, hf_shift.iteratedDeriv_eq n, hsplit,
      iteratedDeriv_add (ContDiffAt.sum hterm_cont) hrem_cont,
      iteratedDeriv_pow_mul_zero_of_lt (Nat.lt_succ_self n) hG_c, add_zero,
      iteratedDeriv_fun_sum hterm_cont, Finset.sum_range_succ']
    have h0_const : (fun u : ℂ ↦ taylorCoeffZero F 0 * (α * u * (1 - β * u)⁻¹) ^ 0) =
        fun _ ↦ taylorCoeffZero F 0 := by ext; simp
    have hnpos : 0 < n := by omega
    have h0_zero : iteratedDeriv n (fun u : ℂ ↦ taylorCoeffZero F 0 * (α * u * (1 - β * u)⁻¹) ^ 0)
        0 = 0 := by
      rw [h0_const]
      simpa [hnpos.ne'] using
        (iteratedDeriv_const (n := n) (c := taylorCoeffZero F 0) (x := (0 : ℂ)))
    rw [h0_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa [Nat.add_sub_cancel] using
      moebiusTerm_iteratedDeriv F α β (Nat.le_add_left 1 j) (Finset.mem_range.mp hj)
  rw [hderiv_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp [F]; field_simp [hfac_ne]

/-- **Dai–Pan higher-order Schwarz–Pick inequality**: for every `f ∈ IsDiskSchur`, every `n ≥ 1`,
and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv n f z‖ / n! ≤ (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2))`. -/
theorem IsDiskSchur.norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ}
    (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_neg : ‖-z‖ < 1 := by simpa using hz1
  have hz2_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  let ψ : ℂ → ℂ := fun ξ ↦ (ξ - -z) / (1 - starRingEnd ℂ (-z) * ξ)
  let F : ℂ → ℂ := f ∘ ψ
  have hF_schur : IsDiskSchur F :=
    hf.comp_mapsTo (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz_neg)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_neg)
  have hF0 : F 0 = f z := by simp [F, ψ]
  let α : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹
  let β : ℂ := starRingEnd ℂ z * α
  have hnorm_α : ‖α‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
    simp only [α, norm_inv, norm_real, Real.norm_of_nonneg hz2_pos.le]
  have hnorm_β : ‖β‖ = ‖z‖ * (1 - ‖z‖ ^ 2)⁻¹ := by simp only [β, norm_mul, norm_conj, hnorm_α]
  have hwiener : ∀ j : ℕ, ‖taylorCoeffZero F (j + 1)‖ ≤ 1 - ‖f z‖ ^ 2 := fun j ↦ by
    simpa [taylorCoeffZero_zero, hF0] using hF_schur.norm_taylorCoeffZero_le (Nat.le_add_left 1 j)
  rw [show ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) =
      ‖iteratedDeriv n f z / (n.factorial : ℂ)‖ by rw [norm_div, Complex.norm_natCast],
    iteratedDeriv_div_factorial_eq_moebius_sum hf hn hz]
  have hsum_bound :
      ‖∑ j ∈ Finset.range n, taylorCoeffZero F (j + 1) *
          (((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1)))‖ ≤
        (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ ^ n *
          ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * ‖z‖ ^ (n - 1 - j) := by
    have hterm : ∀ j ∈ Finset.range n,
        ‖taylorCoeffZero F (j + 1) *
            (((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1)))‖ ≤
          (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ ^ n *
            (((n - 1).choose j : ℝ) * ‖z‖ ^ (n - 1 - j)) := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hsub_eq : n - (j + 1) = n - 1 - j := by omega
      have hadd_eq : (j + 1) + (n - (j + 1)) = n := Nat.add_sub_of_le hj_lt
      simp only [norm_mul, Complex.norm_natCast, norm_pow, hnorm_α, hnorm_β, mul_pow]
      have hpow_merge : (1 - ‖z‖ ^ 2)⁻¹ ^ (j + 1) *
          (‖z‖ ^ (n - (j + 1)) * (1 - ‖z‖ ^ 2)⁻¹ ^ (n - (j + 1))) =
          ‖z‖ ^ (n - 1 - j) * (1 - ‖z‖ ^ 2)⁻¹ ^ n := by
        calc (1 - ‖z‖ ^ 2)⁻¹ ^ (j + 1) * (‖z‖ ^ (n - (j + 1)) * (1 - ‖z‖ ^ 2)⁻¹ ^ (n - (j + 1)))
            = ‖z‖ ^ (n - (j + 1)) *
                ((1 - ‖z‖ ^ 2)⁻¹ ^ (j + 1) * (1 - ‖z‖ ^ 2)⁻¹ ^ (n - (j + 1))) := by ring
          _ = ‖z‖ ^ (n - 1 - j) * (1 - ‖z‖ ^ 2)⁻¹ ^ n := by rw [← pow_add, hadd_eq, hsub_eq]
      rw [mul_assoc ((n - 1).choose j : ℝ), hpow_merge]
      have hnn : 0 ≤ ((n - 1).choose j : ℝ) * (‖z‖ ^ (n - 1 - j) * (1 - ‖z‖ ^ 2)⁻¹ ^ n) :=
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg (norm_nonneg z) _) (pow_nonneg (inv_nonneg.mpr hz2_pos.le) n))
      exact (mul_le_mul_of_nonneg_right (hwiener j) hnn).trans_eq (by ring)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm)
  let m : ℕ := n - 1
  have hm : m + 1 = n := Nat.sub_add_cancel hn
  have hbinom : ∑ j ∈ Finset.range n, (m.choose j : ℝ) * ‖z‖ ^ (m - j) = (1 + ‖z‖) ^ m := by
    rw [← hm, add_pow 1 ‖z‖ m]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hrhs_eq : (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ ^ n * (1 + ‖z‖) ^ m =
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ m * (1 - ‖z‖ ^ 2)) := by
    have hpow_split : (1 - ‖z‖ ^ 2) ^ n = (1 - ‖z‖) ^ m * (1 + ‖z‖) ^ m * (1 - ‖z‖ ^ 2) := by
      rw [← hm, pow_succ]; have hsq : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      rw [hsq, mul_pow, ← hsq]
    rw [inv_pow, hpow_split]
    field_simp [(sub_pos.mpr hz1).ne', (show 0 < 1 + ‖z‖ by linarith [norm_nonneg z]).ne',
      hz2_pos.ne']
  exact hsum_bound.trans_eq (by rw [hbinom, hrhs_eq])

/-- First-order Schwarz–Pick inequality for `Complex.IsDiskSchur`:
`‖deriv f z‖ ≤ (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskSchur.norm_deriv_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  simpa [iteratedDeriv_one] using hf.norm_iteratedDeriv_div_factorial_le le_rfl hz

/-- For `a ∈ [-1, 1]` and `1 ≤ n`, `fun w ↦ diskMoebiusAdd a (w ^ n)` belongs to
`Complex.IsDiskSchur`. -/
theorem isDiskSchur_diskMoebiusAdd_pow {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) : IsDiskSchur (fun w : ℂ ↦ diskMoebiusAdd a (w ^ n)) :=
  (isDiskSchur_diskMoebiusAdd ha).comp_mapsTo (differentiableOn_id.pow n) fun _ hw ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by omega)

/-- Sharpness of the Dai–Pan higher-order Schwarz–Pick inequality at `z = 0` for every order
`1 ≤ n` and every `a ∈ [-1, 1]`, realized by `fun w ↦ diskMoebiusAdd a (w ^ n)`. -/
theorem norm_iteratedDeriv_div_factorial_eq_at_zero {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n (fun w : ℂ ↦ diskMoebiusAdd a (w ^ n)) 0‖ / (n.factorial : ℝ) =
      (1 - ‖diskMoebiusAdd a ((0 : ℂ) ^ n)‖ ^ 2) /
        ((1 - ‖(0 : ℂ)‖) ^ (n - 1) * (1 - ‖(0 : ℂ)‖ ^ 2)) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnpos : 0 < n := by omega
  let H : ℂ → ℂ := fun w ↦ ((1 - a ^ 2 : ℝ) : ℂ) / (1 + (a : ℂ) * w ^ n)
  have hpow_ball : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → w ^ n ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw; rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) hnpos.ne'
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    (differentiableOn_const _).div ((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_const (a : ℂ)).mul (differentiableOn_id.pow n)))
      fun _ hw ↦ one_add_ofReal_mul_ne_zero ha (hpow_ball hw)
  have hev : (fun w : ℂ ↦ -(a : ℂ) + diskMoebiusAdd a (w ^ n)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ w ^ n * H w := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
    have hden : 1 + (a : ℂ) * w ^ n ≠ 0 := one_add_ofReal_mul_ne_zero ha (hpow_ball hw)
    simp only [diskMoebiusAdd_apply, H]; field_simp [hden]; push_cast; ring
  have hderiv : iteratedDeriv n (fun w : ℂ ↦ diskMoebiusAdd a (w ^ n)) 0 =
      (n.factorial : ℂ) * ((1 - a ^ 2 : ℝ) : ℂ) := by
    rw [← iteratedDeriv_const_add (f := fun w : ℂ ↦ diskMoebiusAdd a (w ^ n)) hnpos (-(a : ℂ))
      (x := 0), hev.iteratedDeriv_eq n, iteratedDeriv_pow_mul_zero_self n
      (hH_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)).contDiffAt]
    simp [H, zero_pow hnpos.ne']
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  rw [hderiv, norm_mul, Complex.norm_natCast, norm_real, Real.norm_of_nonneg ha2,
    mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]
  simp [zero_pow hnpos.ne', norm_real]

/-- Every standard disk automorphism `fun w ↦ u * ((w - c) / (1 - conj c * w))` with `‖u‖ = 1` and
`c ∈ Metric.ball (0 : ℂ) 1` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_unitDiscAutomorphism {u c : ℂ} (hu : ‖u‖ = 1)
    (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    IsDiskSchur (fun w : ℂ ↦ u * ((w - c) / (1 - starRingEnd ℂ c * w))) :=
  IsDiskSchur.const_mul_of_norm_le_one
    ⟨TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hc),
      fun _ hw ↦ (mem_ball_zero_iff.mp
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
          (mem_ball_zero_iff.mp hc) hw)).le⟩ hu.le

/-- Sharpness of the Dai–Pan inequality at `n = 1` and arbitrary `z ∈ Metric.ball (0 : ℂ) 1`,
realized by every standard disk automorphism `fun w ↦ u * ((w - c) / (1 - conj c * w))`. -/
theorem norm_deriv_eq_of_moebius {u c z : ℂ} (hu : ‖u‖ = 1) (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (fun w : ℂ ↦ u * ((w - c) / (1 - starRingEnd ℂ c * w))) z‖ =
      (1 - ‖u * ((z - c) / (1 - starRingEnd ℂ c * z))‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
  have hfz1 : ‖u * ((z - c) / (1 - starRingEnd ℂ c * z))‖ < 1 := by
    rw [norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hc1 hz)
  have hiso :=
    TauCeti.norm_deriv_div_one_sub_norm_sq_unitDiscStandardAutomorphismFormula_of_norm_lt_one
      hu hc1 (mem_ball_zero_iff.mp hz)
  rw [div_eq_iff (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz1).ne',
    one_div_mul_eq_div] at hiso
  exact hiso

end WienerAndDaiPan

end Complex

