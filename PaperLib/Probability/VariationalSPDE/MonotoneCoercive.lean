module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Gelfand Triples, Hemicontinuity, and Krylov–Rozovskii–Liu–Röckner Operators

Deterministic operator-theoretic foundations of variational stochastic partial differential
equations on an evolution (Gelfand) triple $V \hookrightarrow H \equiv H^* \hookrightarrow V^*$,
covering hemicontinuity and $c$-shifted Gelfand-triple dissipativity, the shifted Minty–Browder
characterization, joint Krylov–Rozovskii and Liu–Röckner monotonicity, local monotonicity,
$p$-coercivity, and $(p - 1)$-growth hypotheses, quantitative Young pairing bounds, linear Gårding
operators under sub-coercive Hilbert–Schmidt noise, and the nonlinear cubic Allen–Cahn drift with
focusing and non-nuclear counterexamples.

## Main declarations

* `ProbabilityTheory.IsHemicontinuous`, `ProbabilityTheory.isHemicontinuous_of_continuous`,
  `ProbabilityTheory.isHemicontinuous_continuousLinearMap`,
  `ProbabilityTheory.exists_not_isHemicontinuous`
* `ProbabilityTheory.IsShiftedDissipative`,
  `ProbabilityTheory.isShiftedDissipative_iff_sub_smul_gelfandDual_comp`,
  `ProbabilityTheory.eq_apply_iff_forall_sub_le`,
  `ProbabilityTheory.eq_apply_iff_forall_sub_nonpos`
* `ProbabilityTheory.IsVariationalMonotone`, `ProbabilityTheory.IsLocallyVariationalMonotone`,
  `ProbabilityTheory.IsVariationalCoercive`, `ProbabilityTheory.HasVariationalGrowth`,
  `ProbabilityTheory.isLocallyVariationalMonotone_zero_iff`,
  `ProbabilityTheory.isVariationalMonotone_of_isShiftedDissipative_of_lipschitz`,
  `ProbabilityTheory.abs_apply_le_of_hasVariationalGrowth`,
  `ProbabilityTheory.isVariationalCoercive_neg_of_garding`
* `ProbabilityTheory.cubicAllenCahnDrift`, `ProbabilityTheory.inner_norm_sq_smul_sub`,
  `ProbabilityTheory.isVariationalMonotone_cubicAllenCahnDrift_const`,
  `ProbabilityTheory.isVariationalCoercive_cubicAllenCahnDrift_const`,
  `ProbabilityTheory.not_isVariationalMonotone_cubicAllenCahnDrift_of_neg`,
  `ProbabilityTheory.not_isVariationalCoercive_cubicAllenCahnDrift_of_neg`,
  `ProbabilityTheory.not_isHilbertSchmidt_id_lp_real`

## References

* Jian Wang, Hao Yang, Jianliang Zhai, Tusheng Zhang, *Accessibility of SPDEs driven by pure
  jump noise and its applications*, arXiv:2209.04875 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped InnerProductSpace ENNReal lp Topology

namespace ProbabilityTheory

/-! ### Hemicontinuity of nonlinear dual-valued operators -/

section Hemicontinuous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A (possibly nonlinear) dual-valued operator $A : V \to V^*$ on a real normed space $V$ is
**hemicontinuous** if for every triple $u, v, w \in V$, the scalar pairing map
$t \mapsto \langle A(u + t v), w \rangle$ is continuous on $\mathbb{R}$. -/
def IsHemicontinuous (A : V → StrongDual ℝ V) : Prop :=
  ∀ u v w : V, Continuous fun t : ℝ ↦ A (u + t • v) w

/-- Definitional expansion of `ProbabilityTheory.IsHemicontinuous`. -/
theorem isHemicontinuous_def (A : V → StrongDual ℝ V) :
    IsHemicontinuous A = ∀ u v w : V, Continuous fun t : ℝ ↦ A (u + t • v) w := rfl

/-- Characterization of `ProbabilityTheory.IsHemicontinuous` via continuity along real lines. -/
@[simp, grind =]
theorem isHemicontinuous_iff (A : V → StrongDual ℝ V) :
    IsHemicontinuous A ↔ ∀ u v w : V, Continuous fun t : ℝ ↦ A (u + t • v) w := Iff.rfl

/-- If $A : V \to V^*$ is hemicontinuous, then $t \mapsto \langle A(u + t v), w \rangle$ is
continuous on $\mathbb{R}$ for all $u, v, w \in V$. -/
theorem IsHemicontinuous.continuous_eval_line {A : V → StrongDual ℝ V}
    (hA : IsHemicontinuous A) (u v w : V) : Continuous fun t : ℝ ↦ A (u + t • v) w := hA u v w

/-- The zero operator $0 : V \to V^*$ is hemicontinuous. -/
@[simp high]
theorem isHemicontinuous_zero : IsHemicontinuous (0 : V → StrongDual ℝ V) :=
  fun _ _ _ ↦ by simpa using continuous_const

/-- Every constant functional $v \mapsto \eta_0$ is hemicontinuous. -/
theorem isHemicontinuous_const (η₀ : StrongDual ℝ V) : IsHemicontinuous fun _ : V ↦ η₀ :=
  fun _ _ _ ↦ continuous_const

/-- Every norm-to-norm continuous operator $A : V \to V^*$ is hemicontinuous. -/
theorem isHemicontinuous_of_continuous {A : V → StrongDual ℝ V} (hA : Continuous A) :
    IsHemicontinuous A := fun u v w ↦ by
  have hline : Continuous fun t : ℝ ↦ u + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hA.comp hline)

/-- Every bounded linear operator $L : V \to_L V^*$ is hemicontinuous. -/
theorem isHemicontinuous_continuousLinearMap (L : V →L[ℝ] StrongDual ℝ V) :
    IsHemicontinuous L := isHemicontinuous_of_continuous L.continuous

/-- The negation $-L$ of any bounded linear operator $L : V \to_L V^*$ is hemicontinuous. -/
theorem isHemicontinuous_neg_continuousLinearMap (L : V →L[ℝ] StrongDual ℝ V) :
    IsHemicontinuous ⇑(-L) := isHemicontinuous_continuousLinearMap (-L)

/-- Pointwise negation preserves hemicontinuity. -/
theorem IsHemicontinuous.neg {A : V → StrongDual ℝ V} (hA : IsHemicontinuous A) :
    IsHemicontinuous (-A) := fun u v w ↦ by
  simp only [Pi.neg_apply, neg_apply]
  exact (hA u v w).neg

/-- Pointwise addition preserves hemicontinuity. -/
theorem IsHemicontinuous.add {A₁ A₂ : V → StrongDual ℝ V}
    (h₁ : IsHemicontinuous A₁) (h₂ : IsHemicontinuous A₂) : IsHemicontinuous (A₁ + A₂) :=
  fun u v w ↦ by
    simp only [Pi.add_apply, add_apply]
    exact (h₁ u v w).add (h₂ u v w)

/-- Pointwise subtraction preserves hemicontinuity. -/
theorem IsHemicontinuous.sub {A₁ A₂ : V → StrongDual ℝ V}
    (h₁ : IsHemicontinuous A₁) (h₂ : IsHemicontinuous A₂) : IsHemicontinuous (A₁ - A₂) :=
  fun u v w ↦ by
    simp only [Pi.sub_apply, sub_apply]
    exact (h₁ u v w).sub (h₂ u v w)

/-- Pointwise real scalar multiplication preserves hemicontinuity. -/
theorem IsHemicontinuous.smul {A : V → StrongDual ℝ V} (hA : IsHemicontinuous A) (r : ℝ) :
    IsHemicontinuous (r • A) := fun u v w ↦ by
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  exact continuous_const.mul (hA u v w)

/-- Nontrivial negative witness: on every nontrivial real normed space $V$, a Hahn–Banach jump at
the origin violates `ProbabilityTheory.IsHemicontinuous`. -/
theorem exists_not_isHemicontinuous [Nontrivial V] :
    ∃ A : V → StrongDual ℝ V, ¬ IsHemicontinuous A := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨φ, -, hφ_apply⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)
  refine ⟨fun u ↦ if u = 0 then φ else 0, fun h ↦ ?_⟩
  have hlim := ((h 0 v₀ v₀).continuousWithinAt (s := {(0 : ℝ)}ᶜ) (x := 0)).tendsto
  have h0 : (if (0 : V) + (0 : ℝ) • v₀ = 0 then φ else 0) v₀ = φ v₀ := by simp
  rw [h0] at hlim
  have hzero :
      (fun t : ℝ ↦ (if (0 : V) + t • v₀ = 0 then φ else 0) v₀) =ᶠ[𝓝[≠] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [smul_ne_zero ht hv₀]
  have heq : (0 : ℝ) = φ v₀ := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hzero)
  linarith [show (0 : ℝ) < φ v₀ from hφ_apply ▸ norm_pos_iff.mpr hv₀]

end Hemicontinuous

/-! ### Shifted Gelfand-triple dissipativity and the shifted Minty–Browder theorem -/

section ShiftedDissipative

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Given $\iota : V \to_L H$ into a real seminormed space $H$ and $c \in \mathbb{R}$,
$A : V \to V^*$ is **$c$-shifted dissipative** relative to $\iota$ if
$\langle A(u) - A(v), u - v \rangle \le c \|\iota(u - v)\|^2$ for all $u, v \in V$. -/
def IsShiftedDissipative (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (c : ℝ) : Prop :=
  ∀ u v : V, (A u - A v) (u - v) ≤ c * ‖ι (u - v)‖ ^ 2

/-- Definitional expansion of `ProbabilityTheory.IsShiftedDissipative`. -/
theorem isShiftedDissipative_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (c : ℝ) :
    IsShiftedDissipative ι A c = ∀ u v : V, (A u - A v) (u - v) ≤ c * ‖ι (u - v)‖ ^ 2 := rfl

/-- Characterization of `ProbabilityTheory.IsShiftedDissipative` via the shifted pairing bound. -/
@[simp, grind =]
theorem isShiftedDissipative_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (c : ℝ) :
    IsShiftedDissipative ι A c ↔ ∀ u v : V, (A u - A v) (u - v) ≤ c * ‖ι (u - v)‖ ^ 2 := Iff.rfl

/-- If $A$ is $c$-shifted dissipative relative to $\iota$, then
$\langle A(u) - A(v), u - v \rangle \le c \|\iota(u - v)\|^2$ for all $u, v \in V$. -/
theorem IsShiftedDissipative.sub_apply_sub_le {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {c : ℝ}
    (hA : IsShiftedDissipative ι A c) (u v : V) : (A u - A v) (u - v) ≤ c * ‖ι (u - v)‖ ^ 2 :=
  hA u v

/-- At $c = 0$, `ProbabilityTheory.IsShiftedDissipative` reduces to pure dissipativity. -/
theorem isShiftedDissipative_zero_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) :
    IsShiftedDissipative ι A 0 ↔ ∀ u v : V, (A u - A v) (u - v) ≤ 0 := by simp

/-- The zero operator $0 : V \to V^*$ is $0$-shifted dissipative relative to $\iota$. -/
@[simp high]
theorem isShiftedDissipative_zero_map (ι : V →L[ℝ] H) :
    IsShiftedDissipative ι (0 : V → StrongDual ℝ V) 0 := by simp

/-- Every constant functional $v \mapsto \eta_0$ is $0$-shifted dissipative relative to $\iota$. -/
theorem isShiftedDissipative_const (ι : V →L[ℝ] H) (η₀ : StrongDual ℝ V) :
    IsShiftedDissipative ι (fun _ : V ↦ η₀) 0 := by simp

/-- Sums of $c_1$-shifted and $c_2$-shifted dissipative operators are $(c_1 + c_2)$-shifted
dissipative relative to $\iota$. -/
theorem IsShiftedDissipative.add {ι : V →L[ℝ] H} {A₁ A₂ : V → StrongDual ℝ V} {c₁ c₂ : ℝ}
    (h₁ : IsShiftedDissipative ι A₁ c₁) (h₂ : IsShiftedDissipative ι A₂ c₂) :
    IsShiftedDissipative ι (A₁ + A₂) (c₁ + c₂) := fun u v ↦ by
  have hexp :
      ((A₁ + A₂) u - (A₁ + A₂) v) (u - v) = (A₁ u - A₁ v) (u - v) + (A₂ u - A₂ v) (u - v) := by
    simp only [Pi.add_apply, sub_apply, add_apply]
    ring
  rw [hexp, add_mul]
  exact add_le_add (h₁ u v) (h₂ u v)

/-- Nonnegative scalar multiples $\lambda A$ of a $c$-shifted dissipative operator are
$(\lambda c)$-shifted dissipative. -/
theorem IsShiftedDissipative.smul_of_nonneg {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {c lam : ℝ} (hA : IsShiftedDissipative ι A c) (hlam : 0 ≤ lam) :
    IsShiftedDissipative ι (lam • A) (lam * c) := fun u v ↦ by
  have hexp : ((lam • A) u - (lam • A) v) (u - v) = lam * ((A u - A v) (u - v)) := by
    simp only [Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hexp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA u v) hlam

/-- Monotonicity of `ProbabilityTheory.IsShiftedDissipative` in the shift constant $c$. -/
theorem IsShiftedDissipative.mono {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {c₁ c₂ : ℝ}
    (hA : IsShiftedDissipative ι A c₁) (hc : c₁ ≤ c₂) : IsShiftedDissipative ι A c₂ :=
  fun u v ↦ (hA u v).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- **Shifted Gelfand-Triple Minty–Browder Theorem.** If $A : V \to V^*$ is hemicontinuous and
$c$-shifted dissipative relative to $\iota : V \to_L H$, then $\eta = A(u)$ if and only if
$\langle A(v) - \eta, v - u \rangle \le c \|\iota(v - u)\|^2$ for all $v \in V$. -/
theorem eq_apply_iff_forall_sub_le {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {c : ℝ}
    (hhemi : IsHemicontinuous A) (hdiss : IsShiftedDissipative ι A c)
    (u : V) (η : StrongDual ℝ V) :
    η = A u ↔ ∀ v : V, (A v - η) (v - u) ≤ c * ‖ι (v - u)‖ ^ 2 := by
  refine ⟨fun hη v ↦ hη ▸ hdiss v u, fun h ↦ ?_⟩
  have hdir (w : V) : A u w - η w ≤ 0 := by
    have hstep : ∀ t : ℝ, 0 < t → A (u + t • w) w - η w ≤ t * (c * ‖ι w‖ ^ 2) := by
      intro t ht
      have hv := h (u + t • w)
      rw [add_sub_cancel_left, ContinuousLinearMap.map_smul, sub_apply, ι.map_smul, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul] at hv
      exact le_of_mul_le_mul_left
        (by linarith : t * (A (u + t • w) w - η w) ≤ t * (t * (c * ‖ι w‖ ^ 2))) ht
    have hc1 : Continuous fun t : ℝ ↦ A (u + t • w) w - η w := (hhemi u w w).sub continuous_const
    have hleft := (hc1.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    have h0 : A (u + (0 : ℝ) • w) w - η w = A u w - η w := by simp
    rw [h0] at hleft
    have hc2 : Continuous fun t : ℝ ↦ t * (c * ‖ι w‖ ^ 2) := continuous_id.mul continuous_const
    have hright := (hc2.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    rw [zero_mul] at hright
    refine le_of_tendsto_of_tendsto hleft hright ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using hstep t ht
  ext w
  have hpos := hdir w
  have hneg := hdir (-w)
  simp only [map_neg] at hneg
  linarith

/-- **Minty–Browder Characterization for Purely Dissipative Operators ($c = 0$).** If
$A : V \to V^*$ is hemicontinuous and purely dissipative, then $\eta = A(u)$ if and only if
$\langle A(v) - \eta, v - u \rangle \le 0$ for all $v \in V$. -/
theorem eq_apply_iff_forall_sub_nonpos {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    (hhemi : IsHemicontinuous A) (hdiss : IsShiftedDissipative ι A 0)
    (u : V) (η : StrongDual ℝ V) :
    η = A u ↔ ∀ v : V, (A v - η) (v - u) ≤ 0 := by
  simpa using eq_apply_iff_forall_sub_le hhemi hdiss u η

end ShiftedDissipative

section GelfandPivotShift

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifting $A : V \to V^*$ by $-c (\iota^* \circ \iota)$ via `ContinuousLinearMap.gelfandDual`
reduces $c$-shifted dissipativity relative to $\iota$ to pure ($0$-shifted) dissipativity. -/
theorem isShiftedDissipative_iff_sub_smul_gelfandDual_comp (ι : V →L[ℝ] H)
    (A : V → StrongDual ℝ V) (c : ℝ) :
    IsShiftedDissipative ι A c ↔
      IsShiftedDissipative ι (A - c • ⇑(ι.gelfandDual.comp ι)) 0 := by
  rw [isShiftedDissipative_iff, isShiftedDissipative_zero_iff]
  refine forall₂_congr fun u v ↦ ?_
  have hpair :
      ((A - c • ⇑(ι.gelfandDual.comp ι)) u - (A - c • ⇑(ι.gelfandDual.comp ι)) v) (u - v) =
        (A u - A v) (u - v) - c * ‖ι (u - v)‖ ^ 2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul]
    have hinner : ⟪ι u, ι (u - v)⟫_ℝ - ⟪ι v, ι (u - v)⟫_ℝ = ‖ι (u - v)‖ ^ 2 := by
      rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
    linear_combination -c * hinner
  rw [hpair, sub_nonpos]

end GelfandPivotShift

/-! ### Krylov–Rozovskii and Liu–Röckner variational hypotheses -/

section VariationalHypotheses

variable {V H U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Joint variational monotonicity (Krylov–Rozovskii).** Given $\iota : V \to_L H$, $(A, B)$
satisfies joint variational monotonicity with constant $c \in \mathbb{R}$ if every $B(v)$ is
Hilbert–Schmidt and
$2 \langle A(u) - A(v), u - v \rangle + \|B(u) - B(v)\|_{\mathrm{HS}}^2 \le c \|\iota(u - v)\|^2$
for all $u, v \in V$. -/
def IsVariationalMonotone (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (B : V → (U →L[ℝ] H))
    (c : ℝ) : Prop :=
  (∀ v : V, (B v).IsHilbertSchmidt) ∧
    ∀ u v : V, 2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤ c * ‖ι (u - v)‖ ^ 2

/-- Definitional expansion of `ProbabilityTheory.IsVariationalMonotone`. -/
theorem isVariationalMonotone_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (c : ℝ) :
    IsVariationalMonotone ι A B c =
      ((∀ v : V, (B v).IsHilbertSchmidt) ∧
        ∀ u v : V,
          2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤ c * ‖ι (u - v)‖ ^ 2) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsVariationalMonotone` via Hilbert–Schmidt regularity
and the joint monotonicity inequality. -/
@[simp, grind =]
theorem isVariationalMonotone_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (c : ℝ) :
    IsVariationalMonotone ι A B c ↔
      (∀ v : V, (B v).IsHilbertSchmidt) ∧
        ∀ u v : V,
          2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤ c * ‖ι (u - v)‖ ^ 2 :=
  Iff.rfl

/-- The zero pair $(0, 0)$ satisfies joint variational monotonicity with constant $0$. -/
@[simp high]
theorem isVariationalMonotone_zero (ι : V →L[ℝ] H) :
    IsVariationalMonotone ι (0 : V → StrongDual ℝ V) (0 : V → (U →L[ℝ] H)) 0 := by simp

/-- **Local variational monotonicity (Liu–Röckner).** Given $\iota : V \to_L H$, $c \in \mathbb{R}$,
and localizing functionals $\rho, \eta : V \to \mathbb{R}$, $(A, B)$ satisfies local variational
monotonicity if every $B(v)$ is Hilbert–Schmidt, $\rho(v) \ge 0$ and $\eta(v) \ge 0$ for all
$v \in V$, and $2 \langle A(u) - A(v), u - v \rangle + \|B(u) - B(v)\|_{\mathrm{HS}}^2 \le
(c + \rho(u) + \eta(v)) \|\iota(u - v)\|^2$ for all $u, v \in V$. -/
def IsLocallyVariationalMonotone (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (c : ℝ) (ρ η : V → ℝ) : Prop :=
  (∀ v : V, (B v).IsHilbertSchmidt) ∧ (∀ v : V, 0 ≤ ρ v) ∧ (∀ v : V, 0 ≤ η v) ∧
    ∀ u v : V,
      2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤
        (c + ρ u + η v) * ‖ι (u - v)‖ ^ 2

/-- Definitional expansion of `ProbabilityTheory.IsLocallyVariationalMonotone`. -/
theorem isLocallyVariationalMonotone_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (c : ℝ) (ρ η : V → ℝ) :
    IsLocallyVariationalMonotone ι A B c ρ η =
      ((∀ v : V, (B v).IsHilbertSchmidt) ∧ (∀ v : V, 0 ≤ ρ v) ∧ (∀ v : V, 0 ≤ η v) ∧
        ∀ u v : V,
          2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤
            (c + ρ u + η v) * ‖ι (u - v)‖ ^ 2) := rfl

/-- Characterization of `ProbabilityTheory.IsLocallyVariationalMonotone` via Hilbert–Schmidt
regularity, nonnegativity of the localizers, and the localized monotonicity inequality. -/
@[simp, grind =]
theorem isLocallyVariationalMonotone_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (c : ℝ) (ρ η : V → ℝ) :
    IsLocallyVariationalMonotone ι A B c ρ η ↔
      (∀ v : V, (B v).IsHilbertSchmidt) ∧ (∀ v : V, 0 ≤ ρ v) ∧ (∀ v : V, 0 ≤ η v) ∧
        ∀ u v : V,
          2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤
            (c + ρ u + η v) * ‖ι (u - v)‖ ^ 2 := Iff.rfl

/-- **Joint variational $p$-coercivity.** Given $\iota : V \to_L H$ and parameters
$p, \alpha, c, K \in \mathbb{R}$, $(A, B)$ satisfies joint variational $p$-coercivity if $p > 1$,
$\alpha > 0$, every $B(v)$ is Hilbert–Schmidt, and
$2 \langle A(v), v \rangle + \|B(v)\|_{\mathrm{HS}}^2 + \alpha \|v\|^p \le c \|\iota(v)\|^2 + K$
for all $v \in V$. -/
def IsVariationalCoercive (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (B : V → (U →L[ℝ] H))
    (p α c K : ℝ) : Prop :=
  1 < p ∧ 0 < α ∧ (∀ v : V, (B v).IsHilbertSchmidt) ∧
    ∀ v : V, 2 * A v v + (B v).hilbertSchmidtNorm ^ 2 + α * ‖v‖ ^ p ≤ c * ‖ι v‖ ^ 2 + K

/-- Definitional expansion of `ProbabilityTheory.IsVariationalCoercive`. -/
theorem isVariationalCoercive_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (p α c K : ℝ) :
    IsVariationalCoercive ι A B p α c K =
      (1 < p ∧ 0 < α ∧ (∀ v : V, (B v).IsHilbertSchmidt) ∧
        ∀ v : V, 2 * A v v + (B v).hilbertSchmidtNorm ^ 2 + α * ‖v‖ ^ p ≤ c * ‖ι v‖ ^ 2 + K) := rfl

/-- Characterization of `ProbabilityTheory.IsVariationalCoercive` via parameter positivity,
Hilbert–Schmidt regularity, and the $p$-coercivity bound. -/
@[simp, grind =]
theorem isVariationalCoercive_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (p α c K : ℝ) :
    IsVariationalCoercive ι A B p α c K ↔
      1 < p ∧ 0 < α ∧ (∀ v : V, (B v).IsHilbertSchmidt) ∧
        ∀ v : V, 2 * A v v + (B v).hilbertSchmidtNorm ^ 2 + α * ‖v‖ ^ p ≤ c * ‖ι v‖ ^ 2 + K :=
  Iff.rfl

section VariationalProjectionsAndCalculus

variable {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)}

/-- If $(A, B)$ satisfies joint variational monotonicity, then $B(v)$ is Hilbert–Schmidt for
every $v \in V$. -/
theorem IsVariationalMonotone.isHilbertSchmidt {c : ℝ} (h : IsVariationalMonotone ι A B c)
    (v : V) : (B v).IsHilbertSchmidt := h.1 v

/-- Joint variational monotonicity bound
$2 \langle A(u) - A(v), u - v \rangle + \|B(u) - B(v)\|_{\mathrm{HS}}^2 \le c \|\iota(u - v)\|^2$
for all $u, v \in V$. -/
theorem IsVariationalMonotone.two_mul_sub_add_hilbertSchmidtNorm_sq_le {c : ℝ}
    (h : IsVariationalMonotone ι A B c) (u v : V) :
    2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤ c * ‖ι (u - v)‖ ^ 2 := h.2 u v

/-- If $(A, B)$ satisfies local variational monotonicity, then $B(v)$ is Hilbert–Schmidt for
every $v \in V$. -/
theorem IsLocallyVariationalMonotone.isHilbertSchmidt {c : ℝ} {ρ η : V → ℝ}
    (h : IsLocallyVariationalMonotone ι A B c ρ η) (v : V) : (B v).IsHilbertSchmidt := h.1 v

/-- Nonnegativity $\rho(v) \ge 0$ of the first localizer in
`ProbabilityTheory.IsLocallyVariationalMonotone`. -/
theorem IsLocallyVariationalMonotone.rho_nonneg {c : ℝ} {ρ η : V → ℝ}
    (h : IsLocallyVariationalMonotone ι A B c ρ η) (v : V) : 0 ≤ ρ v := h.2.1 v

/-- Nonnegativity $\eta(v) \ge 0$ of the second localizer in
`ProbabilityTheory.IsLocallyVariationalMonotone`. -/
theorem IsLocallyVariationalMonotone.eta_nonneg {c : ℝ} {ρ η : V → ℝ}
    (h : IsLocallyVariationalMonotone ι A B c ρ η) (v : V) : 0 ≤ η v := h.2.2.1 v

/-- Local variational monotonicity bound
$2 \langle A(u) - A(v), u - v \rangle + \|B(u) - B(v)\|_{\mathrm{HS}}^2 \le
(c + \rho(u) + \eta(v)) \|\iota(u - v)\|^2$ for all $u, v \in V$. -/
theorem IsLocallyVariationalMonotone.two_mul_sub_add_hilbertSchmidtNorm_sq_le {c : ℝ}
    {ρ η : V → ℝ} (h : IsLocallyVariationalMonotone ι A B c ρ η) (u v : V) :
    2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤
      (c + ρ u + η v) * ‖ι (u - v)‖ ^ 2 := h.2.2.2 u v

/-- The coercivity exponent in `ProbabilityTheory.IsVariationalCoercive` satisfies $p > 1$. -/
theorem IsVariationalCoercive.one_lt_exp {p α c K : ℝ}
    (h : IsVariationalCoercive ι A B p α c K) : 1 < p := h.1

/-- The coercivity constant in `ProbabilityTheory.IsVariationalCoercive` satisfies
$\alpha > 0$. -/
theorem IsVariationalCoercive.alpha_pos {p α c K : ℝ}
    (h : IsVariationalCoercive ι A B p α c K) : 0 < α := h.2.1

/-- If $(A, B)$ satisfies joint variational $p$-coercivity, then $B(v)$ is Hilbert–Schmidt for
every $v \in V$. -/
theorem IsVariationalCoercive.isHilbertSchmidt {p α c K : ℝ}
    (h : IsVariationalCoercive ι A B p α c K) (v : V) : (B v).IsHilbertSchmidt := h.2.2.1 v

/-- Coercivity inequality
$2 \langle A(v), v \rangle + \|B(v)\|_{\mathrm{HS}}^2 + \alpha \|v\|^p \le c \|\iota(v)\|^2 + K$
for all $v \in V$. -/
theorem IsVariationalCoercive.coercive_bound {p α c K : ℝ}
    (h : IsVariationalCoercive ι A B p α c K) (v : V) :
    2 * A v v + (B v).hilbertSchmidtNorm ^ 2 + α * ‖v‖ ^ p ≤ c * ‖ι v‖ ^ 2 + K := h.2.2.2 v

/-- If $(A, B)$ satisfies joint variational monotonicity with constant $c$, then $A$ is
$(c / 2)$-shifted dissipative relative to $\iota$. -/
theorem IsVariationalMonotone.isShiftedDissipative {c : ℝ}
    (h : IsVariationalMonotone ι A B c) : IsShiftedDissipative ι A (c / 2) :=
  fun u v ↦ by linarith [h.2 u v, sq_nonneg (B u - B v).hilbertSchmidtNorm]

/-- Joint variational monotonicity with constant $c$ implies local variational monotonicity with
zero localizers $(c, 0, 0)$. -/
theorem IsVariationalMonotone.isLocallyVariationalMonotone_zero {c : ℝ}
    (h : IsVariationalMonotone ι A B c) : IsLocallyVariationalMonotone ι A B c 0 0 :=
  ⟨h.1, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun u v ↦ by simpa using h.2 u v⟩

/-- Joint variational monotonicity is preserved when increasing $c$ to $c' \ge c$. -/
theorem IsVariationalMonotone.mono {c c' : ℝ} (h : IsVariationalMonotone ι A B c) (hc : c ≤ c') :
    IsVariationalMonotone ι A B c' :=
  ⟨h.1, fun u v ↦ (h.2 u v).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

/-- Local variational monotonicity is preserved when increasing $(c, \rho, \eta)$ pointwise to
$(c', \rho', \eta')$. -/
theorem IsLocallyVariationalMonotone.mono {c c' : ℝ} {ρ ρ' η η' : V → ℝ}
    (h : IsLocallyVariationalMonotone ι A B c ρ η) (hc : c ≤ c')
    (hρ : ∀ v : V, ρ v ≤ ρ' v) (hη : ∀ v : V, η v ≤ η' v) :
    IsLocallyVariationalMonotone ι A B c' ρ' η' :=
  ⟨h.1, fun v ↦ (h.2.1 v).trans (hρ v), fun v ↦ (h.2.2.1 v).trans (hη v), fun u v ↦
    (h.2.2.2 u v).trans (mul_le_mul_of_nonneg_right (by linarith [hρ u, hη v]) (sq_nonneg _))⟩

/-- Joint variational $p$-coercivity is preserved when decreasing $\alpha$ to
$0 < \alpha' \le \alpha$ and increasing $(c, K)$ to $c' \ge c$ and $K' \ge K$. -/
theorem IsVariationalCoercive.mono {p α α' c c' K K' : ℝ}
    (h : IsVariationalCoercive ι A B p α c K)
    (hαPos : 0 < α') (hα : α' ≤ α) (hc : c ≤ c') (hK : K ≤ K') :
    IsVariationalCoercive ι A B p α' c' K' := by
  refine ⟨h.1, hαPos, h.2.2.1, fun v ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg (norm_nonneg v) p)
  linarith [h.coercive_bound v, mul_le_mul_of_nonneg_right hc (sq_nonneg ‖ι v‖)]

/-- Combining $(c_A / 2)$-shifted dissipativity of $A$ with a Hilbert–Schmidt Lipschitz bound
$\|B(u) - B(v)\|_{\mathrm{HS}}^2 \le L_B \|\iota(u - v)\|^2$ yields joint variational monotonicity
with constant $c_A + L_B$. -/
theorem isVariationalMonotone_of_isShiftedDissipative_of_lipschitz {cA LB : ℝ}
    (hA : IsShiftedDissipative ι A (cA / 2)) (hB_hs : ∀ v : V, (B v).IsHilbertSchmidt)
    (hB_lip : ∀ u v : V, (B u - B v).hilbertSchmidtNorm ^ 2 ≤ LB * ‖ι (u - v)‖ ^ 2) :
    IsVariationalMonotone ι A B (cA + LB) :=
  ⟨hB_hs, fun u v ↦ by linarith [hA u v, hB_lip u v]⟩

/-- Pairing a $c$-shifted dissipative drift $A$ with a constant Hilbert–Schmidt diffusion $B_0$
yields joint variational monotonicity with constant $2 c$. -/
theorem isVariationalMonotone_const_of_isShiftedDissipative {B₀ : U →L[ℝ] H} {c : ℝ}
    (hA : IsShiftedDissipative ι A c) (hB₀ : B₀.IsHilbertSchmidt) :
    IsVariationalMonotone ι A (fun _ ↦ B₀) (2 * c) := by
  refine ⟨fun _ ↦ hB₀, fun u v ↦ ?_⟩
  rw [sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero]
  linarith [hA u v]

end VariationalProjectionsAndCalculus

/-- Local variational monotonicity with zero localizers $(c, 0, 0)$ is equivalent to joint
variational monotonicity with constant $c$. -/
theorem isLocallyVariationalMonotone_zero_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (c : ℝ) :
    IsLocallyVariationalMonotone ι A B c 0 0 ↔ IsVariationalMonotone ι A B c := by simp

end VariationalHypotheses

/-! ### Polynomial dual growth, Young pairing inequality, and linear Gårding operators -/

section VariationalGrowthAndGarding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Polynomial dual $(p - 1)$-growth.** Given $p, C, M \in \mathbb{R}$, $A : V \to V^*$ has
variational $(p - 1)$-growth with $(p, C, M)$ if $p > 1$, $C \ge 0$, $M \ge 0$, and
$\|A(v)\|_{V^*} \le C \|v\|^{p - 1} + M$ for every $v \in V$. -/
def HasVariationalGrowth (A : V → StrongDual ℝ V) (p C M : ℝ) : Prop :=
  1 < p ∧ 0 ≤ C ∧ 0 ≤ M ∧ ∀ v : V, ‖A v‖ ≤ C * ‖v‖ ^ (p - 1) + M

/-- Definitional expansion of `ProbabilityTheory.HasVariationalGrowth`. -/
theorem hasVariationalGrowth_def (A : V → StrongDual ℝ V) (p C M : ℝ) :
    HasVariationalGrowth A p C M =
      (1 < p ∧ 0 ≤ C ∧ 0 ≤ M ∧ ∀ v : V, ‖A v‖ ≤ C * ‖v‖ ^ (p - 1) + M) := rfl

/-- Characterization of `ProbabilityTheory.HasVariationalGrowth` via parameter conditions and
the $(p - 1)$-growth dual norm bound. -/
@[simp, grind =]
theorem hasVariationalGrowth_iff (A : V → StrongDual ℝ V) (p C M : ℝ) :
    HasVariationalGrowth A p C M ↔
      1 < p ∧ 0 ≤ C ∧ 0 ≤ M ∧ ∀ v : V, ‖A v‖ ≤ C * ‖v‖ ^ (p - 1) + M := Iff.rfl

/-- The growth exponent in `ProbabilityTheory.HasVariationalGrowth` satisfies $p > 1$. -/
theorem HasVariationalGrowth.one_lt_exp {A : V → StrongDual ℝ V} {p C M : ℝ}
    (hA : HasVariationalGrowth A p C M) : 1 < p := hA.1

/-- The leading growth coefficient in `ProbabilityTheory.HasVariationalGrowth` satisfies
$C \ge 0$. -/
theorem HasVariationalGrowth.nonneg_coeff {A : V → StrongDual ℝ V} {p C M : ℝ}
    (hA : HasVariationalGrowth A p C M) : 0 ≤ C := hA.2.1

/-- The additive constant in `ProbabilityTheory.HasVariationalGrowth` satisfies $M \ge 0$. -/
theorem HasVariationalGrowth.nonneg_const {A : V → StrongDual ℝ V} {p C M : ℝ}
    (hA : HasVariationalGrowth A p C M) : 0 ≤ M := hA.2.2.1

/-- Dual norm growth bound $\|A(v)\|_{V^*} \le C \|v\|^{p - 1} + M$ for all $v \in V$. -/
theorem HasVariationalGrowth.norm_le {A : V → StrongDual ℝ V} {p C M : ℝ}
    (hA : HasVariationalGrowth A p C M) (v : V) : ‖A v‖ ≤ C * ‖v‖ ^ (p - 1) + M := hA.2.2.2 v

/-- Monotonicity of `ProbabilityTheory.HasVariationalGrowth` in $(C, M)$. -/
theorem HasVariationalGrowth.mono {A : V → StrongDual ℝ V} {p C C' M M' : ℝ}
    (hA : HasVariationalGrowth A p C M) (hC : C ≤ C') (hM : M ≤ M') :
    HasVariationalGrowth A p C' M' :=
  ⟨hA.1, hA.2.1.trans hC, hA.2.2.1.trans hM, fun v ↦ by
    linarith [hA.norm_le v,
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg v) (p - 1))]⟩

/-- Every bounded linear operator $L : V \to_L V^*$ satisfies variational $1$-growth ($p = 2$)
with constants $(2, \|L\|, 0)$. -/
theorem hasVariationalGrowth_continuousLinearMap (L : V →L[ℝ] StrongDual ℝ V) :
    HasVariationalGrowth ⇑L 2 ‖L‖ 0 := by
  refine ⟨by norm_num, norm_nonneg L, le_rfl, fun v ↦ ?_⟩
  rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, add_zero]
  exact L.le_opNorm v

/-- The negated drift $-L$ of a bounded linear operator $L : V \to_L V^*$ satisfies variational
$1$-growth ($p = 2$) with constants $(2, \|L\|, 0)$. -/
theorem hasVariationalGrowth_neg_continuousLinearMap (L : V →L[ℝ] StrongDual ℝ V) :
    HasVariationalGrowth ⇑(-L) 2 ‖L‖ 0 :=
  norm_neg L ▸ hasVariationalGrowth_continuousLinearMap (-L)

private lemma mul_le_young_scaled {p ε x y : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * x ≤ ε * x ^ p + (p - 1) / p * (ε * p) ^ (-(1 / (p - 1))) * y ^ (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hεp : 0 < ε * p := mul_pos hε hp0
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  set a := (ε * p) ^ (1 / p) * x
  set b := (ε * p) ^ (-(1 / p)) * y
  have hyoung := Real.young_inequality_of_nonneg (by positivity : 0 ≤ a)
    (by positivity : 0 ≤ b) hpq
  have hab : a * b = y * x := by
    calc a * b = ((ε * p) ^ (1 / p) * (ε * p) ^ (-(1 / p))) * (y * x) := by ring
      _ = (ε * p) ^ ((1 / p : ℝ) + -(1 / p)) * (y * x) := by rw [← Real.rpow_add hεp]
      _ = y * x := by simp
  have hap : a ^ p / p = ε * x ^ p := by
    rw [Real.mul_rpow (by positivity) hx, ← Real.rpow_mul hεp.le,
      div_mul_cancel₀ 1 hp0.ne', Real.rpow_one]
    field_simp [hp0.ne']
  have hbq : b ^ q / q = (p - 1) / p * (ε * p) ^ (-(1 / (p - 1))) * y ^ q := by
    rw [Real.mul_rpow (by positivity) hy, ← Real.rpow_mul hεp.le]
    have hexp : -(1 / p) * q = -(1 / (p - 1)) := by
      dsimp [q]
      field_simp [hp0.ne', hp1.ne']
    rw [hexp]
    dsimp [q]
    field_simp [hp0.ne', hp1.ne']
  linarith

/-- **Quantitative Young pairing inequality for $(p - 1)$-growth drifts.** If $A : V \to V^*$
satisfies `ProbabilityTheory.HasVariationalGrowth` with $(p, C, M)$, then for all $v, w \in V$
and $\varepsilon > 0$, with $q = p / (p - 1)$,
$|\langle A(v), w \rangle| \le 2 \varepsilon \|w\|^p +
\frac{p - 1}{p} (\varepsilon p)^{-1/(p - 1)} (C^q \|v\|^p + M^q)$. -/
theorem abs_apply_le_of_hasVariationalGrowth {A : V → StrongDual ℝ V} {p C M ε : ℝ}
    (hA : HasVariationalGrowth A p C M) (hε : 0 < ε) (v w : V) :
    |A v w| ≤
      2 * ε * ‖w‖ ^ p +
        (p - 1) / p * (ε * p) ^ (-(1 / (p - 1))) *
          (C ^ (p / (p - 1)) * ‖v‖ ^ p + M ^ (p / (p - 1))) := by
  have hp1 : 0 < p - 1 := by linarith [hA.1]
  have hpair : |A v w| ≤ C * ‖v‖ ^ (p - 1) * ‖w‖ + M * ‖w‖ := by
    calc |A v w| = ‖A v w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A v‖ * ‖w‖ := (A v).le_opNorm w
      _ ≤ (C * ‖v‖ ^ (p - 1) + M) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hA.norm_le v) (norm_nonneg w)
      _ = C * ‖v‖ ^ (p - 1) * ‖w‖ + M * ‖w‖ := add_mul _ _ _
  have hy1 := mul_le_young_scaled hA.1 hε (norm_nonneg w)
    (mul_nonneg hA.2.1 (Real.rpow_nonneg (norm_nonneg v) (p - 1)))
  rw [Real.mul_rpow hA.2.1 (Real.rpow_nonneg (norm_nonneg v) _),
    ← Real.rpow_mul (norm_nonneg v), mul_div_cancel₀ p hp1.ne'] at hy1
  linarith [mul_le_young_scaled hA.1 hε (norm_nonneg w) hA.2.2.1]

/-- Self-testing dual norm bound $\|A(v)\|_{V^*} \|v\| \le C \|v\|^p + M \|v\|$ for operators
with variational $(p - 1)$-growth. -/
theorem HasVariationalGrowth.norm_mul_norm_le {A : V → StrongDual ℝ V} {p C M : ℝ}
    (hA : HasVariationalGrowth A p C M) (v : V) :
    ‖A v‖ * ‖v‖ ≤ C * ‖v‖ ^ p + M * ‖v‖ := by
  have hp0 : p - 1 + 1 ≠ 0 := by linarith [hA.1]
  calc ‖A v‖ * ‖v‖ ≤ (C * ‖v‖ ^ (p - 1) + M) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hA.norm_le v) (norm_nonneg v)
    _ = C * (‖v‖ ^ (p - 1) * ‖v‖) + M * ‖v‖ := by ring
    _ = C * ‖v‖ ^ p + M * ‖v‖ := by
        rw [← Real.rpow_add_one' (norm_nonneg v) hp0, sub_add_cancel]

section Garding

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- If $L : V \to_L V^*$ satisfies Gårding's inequality
$\langle L v, v \rangle \ge \mu \|v\|^2 - \omega \|\iota(v)\|^2$ with $\mu \ge 0$, then $-L$ is
$\omega$-shifted dissipative relative to $\iota$. -/
theorem isShiftedDissipative_neg_of_garding {ι : V →L[ℝ] H} {L : V →L[ℝ] StrongDual ℝ V}
    {μ ω : ℝ} (hμ : 0 ≤ μ) (hL : ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 ≤ L v v) :
    IsShiftedDissipative ι ⇑(-L) ω := fun u v ↦ by
  have hlin : ((-L) u - (-L) v) (u - v) = -L (u - v) (u - v) := by
    simp only [sub_apply, neg_apply, map_sub]
    ring
  linarith [hL (u - v), mul_nonneg hμ (sq_nonneg ‖u - v‖)]

/-- **Gårding $2$-coercivity under sub-coercive Hilbert–Schmidt noise.** If $L : V \to_L V^*$
satisfies $\langle L v, v \rangle \ge \mu \|v\|^2 - \omega \|\iota(v)\|^2$ and
$B : V \to \mathcal{L}_2(U, H)$ satisfies
$\|B(v)\|_{\mathrm{HS}}^2 \le \theta \|v\|^2 + \beta \|\iota(v)\|^2 + \sigma_0$ with
$\theta < 2 \mu$, then $(-L, B)$ satisfies joint variational $2$-coercivity with parameters
$(2, 2 \mu - \theta, 2 \omega + \beta, \sigma_0)$. -/
theorem isVariationalCoercive_neg_of_garding {ι : V →L[ℝ] H} {L : V →L[ℝ] StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {μ ω θ β σ₀ : ℝ} (hθ : θ < 2 * μ)
    (hL : ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 ≤ L v v)
    (hB_hs : ∀ v : V, (B v).IsHilbertSchmidt)
    (hB_bound : ∀ v : V, (B v).hilbertSchmidtNorm ^ 2 ≤ θ * ‖v‖ ^ 2 + β * ‖ι v‖ ^ 2 + σ₀) :
    IsVariationalCoercive ι ⇑(-L) B 2 (2 * μ - θ) (2 * ω + β) σ₀ := by
  refine ⟨by norm_num, by linarith, hB_hs, fun v ↦ ?_⟩
  rw [Real.rpow_two, neg_apply, neg_apply]
  linarith [hL v, hB_bound v]

end Garding

end VariationalGrowthAndGarding

/-! ### Nonlinear cubic Allen–Cahn drift and sharp separating witnesses -/

section CubicAllenCahn

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- For parameters $\lambda, \kappa \in \mathbb{R}$ on a real inner product space $H$, the
**cubic Allen–Cahn drift** $A_{\lambda, \kappa} : H \to H^*$ pairs $v \in H$ with $w \in H$ via
$\langle \lambda v - \kappa \|v\|^2 v, w \rangle$. -/
noncomputable def cubicAllenCahnDrift (lam kap : ℝ) (v : H) : StrongDual ℝ H :=
  innerSL ℝ (lam • v - kap • (‖v‖ ^ 2 • v))

/-- Definitional formula for `ProbabilityTheory.cubicAllenCahnDrift`. -/
theorem cubicAllenCahnDrift_def (lam kap : ℝ) (v : H) :
    cubicAllenCahnDrift lam kap v = innerSL ℝ (lam • v - kap • (‖v‖ ^ 2 • v)) := rfl

/-- Evaluation formula
$\langle A_{\lambda, \kappa}(v), w \rangle = \langle \lambda v - \kappa \|v\|^2 v, w \rangle$
for `ProbabilityTheory.cubicAllenCahnDrift`. -/
@[simp, grind =]
theorem cubicAllenCahnDrift_apply (lam kap : ℝ) (v w : H) :
    cubicAllenCahnDrift lam kap v w = ⟪lam • v - kap • (‖v‖ ^ 2 • v), w⟫_ℝ := rfl

/-- Expanded scalar formula for the cubic Allen–Cahn pairing. -/
theorem cubicAllenCahnDrift_apply_eq (lam kap : ℝ) (v w : H) :
    cubicAllenCahnDrift lam kap v w = lam * ⟪v, w⟫_ℝ - kap * ‖v‖ ^ 2 * ⟪v, w⟫_ℝ := by
  rw [cubicAllenCahnDrift_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

/-- Self-pairing formula
$\langle A_{\lambda, \kappa}(v), v \rangle = \lambda \|v\|^2 - \kappa \|v\|^4$. -/
theorem cubicAllenCahnDrift_apply_self (lam kap : ℝ) (v : H) :
    cubicAllenCahnDrift lam kap v v = lam * ‖v‖ ^ 2 - kap * ‖v‖ ^ 4 := by
  rw [cubicAllenCahnDrift_apply_eq, real_inner_self_eq_norm_sq]
  ring

/-- The cubic Allen–Cahn drift vanishes at $v = 0$. -/
@[simp]
theorem cubicAllenCahnDrift_zero_right (lam kap : ℝ) :
    cubicAllenCahnDrift lam kap (0 : H) = 0 := by simp [cubicAllenCahnDrift_def]

/-- Dual-norm identity $\|A_{\lambda, \kappa}(v)\|_{H^*} = \|\lambda v - \kappa \|v\|^2 v\|$. -/
theorem norm_cubicAllenCahnDrift (lam kap : ℝ) (v : H) :
    ‖cubicAllenCahnDrift lam kap v‖ = ‖lam • v - kap • (‖v‖ ^ 2 • v)‖ := by
  rw [cubicAllenCahnDrift_def, innerSL_apply_norm]

private lemma cubicAllenCahnDrift_sub_apply_sub (lam kap : ℝ) (u v : H) :
    (cubicAllenCahnDrift lam kap u - cubicAllenCahnDrift lam kap v) (u - v) =
      lam * ‖u - v‖ ^ 2 - kap * ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ := by
  simp only [sub_apply, cubicAllenCahnDrift_apply, ← inner_sub_left]
  have hvec :
      (lam • u - kap • (‖u‖ ^ 2 • u)) - (lam • v - kap • (‖v‖ ^ 2 • v)) =
        lam • (u - v) - kap • (‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v) := by
    simp only [smul_sub]
    abel
  rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **Exact radial cubic monotonicity identity.** On any real inner product space $H$,
$\langle \|u\|^2 u - \|v\|^2 v, u - v \rangle =
\frac{1}{2} (\|u\|^2 + \|v\|^2) \|u - v\|^2 + \frac{1}{2} (\|u\|^2 - \|v\|^2)^2$. -/
theorem inner_norm_sq_smul_sub (u v : H) :
    ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ =
      1 / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 + 1 / 2 * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
  have hpol : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by linarith [norm_sub_sq_real u v]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp_rw [real_inner_comm u v]
  linear_combination -(1 / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) * hpol

/-- Monotonicity $\langle \|u\|^2 u - \|v\|^2 v, u - v \rangle \ge 0$ of the radial cubic map. -/
theorem inner_norm_sq_smul_sub_nonneg (u v : H) :
    0 ≤ ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ := by
  rw [inner_norm_sq_smul_sub]
  positivity

/-- The cubic Allen–Cahn drift $A_{\lambda, \kappa} : H \to H^*$ is norm-to-norm continuous. -/
theorem continuous_cubicAllenCahnDrift (lam kap : ℝ) :
    Continuous (cubicAllenCahnDrift (H := H) lam kap) :=
  (innerSL ℝ).continuous.comp
    ((continuous_const.smul continuous_id).sub
      (continuous_const.smul ((continuous_norm.pow 2).smul continuous_id)))

/-- The cubic Allen–Cahn drift $A_{\lambda, \kappa} : H \to H^*$ is hemicontinuous. -/
theorem isHemicontinuous_cubicAllenCahnDrift (lam kap : ℝ) :
    IsHemicontinuous (cubicAllenCahnDrift (H := H) lam kap) :=
  isHemicontinuous_of_continuous (continuous_cubicAllenCahnDrift lam kap)

/-- Dual-norm cubic bound
$\|A_{\lambda, \kappa}(v)\|_{H^*} \le (|\kappa| + |\lambda|)\|v\|^3 + |\lambda|$. -/
theorem norm_cubicAllenCahnDrift_le (lam kap : ℝ) (v : H) :
    ‖cubicAllenCahnDrift lam kap v‖ ≤ (|kap| + |lam|) * ‖v‖ ^ 3 + |lam| := by
  rw [norm_cubicAllenCahnDrift]
  have htri : ‖lam • v - kap • (‖v‖ ^ 2 • v)‖ ≤ |lam| * ‖v‖ + |kap| * ‖v‖ ^ 3 := by
    calc ‖lam • v - kap • (‖v‖ ^ 2 • v)‖
        ≤ ‖lam • v‖ + ‖kap • (‖v‖ ^ 2 • v)‖ := norm_sub_le _ _
      _ = |lam| * ‖v‖ + |kap| * ‖v‖ ^ 3 := by
          simp only [norm_smul, Real.norm_eq_abs, norm_pow, abs_norm]
          ring
  have hlin : ‖v‖ ≤ ‖v‖ ^ 3 + 1 := by
    rcases le_or_gt ‖v‖ 1 with hv | hv
    · linarith [pow_nonneg (norm_nonneg v) 3]
    · nlinarith [sq_nonneg (‖v‖ - 1)]
  nlinarith [abs_nonneg lam]

/-- For all $\lambda, \kappa \in \mathbb{R}$, $A_{\lambda, \kappa}$ satisfies variational
$3$-growth ($p = 4$) with constants $(4, |\kappa| + |\lambda|, |\lambda|)$. -/
theorem hasVariationalGrowth_cubicAllenCahnDrift (lam kap : ℝ) :
    HasVariationalGrowth (cubicAllenCahnDrift (H := H) lam kap) 4 (|kap| + |lam|) |lam| := by
  refine ⟨by norm_num, by positivity, abs_nonneg lam, fun v ↦ ?_⟩
  rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  exact norm_cubicAllenCahnDrift_le lam kap v

/-- For $\kappa \ge 0$, $A_{\lambda, \kappa}$ is $\lambda$-shifted dissipative relative to
$\mathrm{Id}_H$. -/
theorem isShiftedDissipative_cubicAllenCahnDrift {lam kap : ℝ} (hkap : 0 ≤ kap) :
    IsShiftedDissipative (ContinuousLinearMap.id ℝ H) (cubicAllenCahnDrift lam kap) lam :=
  fun u v ↦ by
    rw [cubicAllenCahnDrift_sub_apply_sub, ContinuousLinearMap.id_apply]
    nlinarith [inner_norm_sq_smul_sub_nonneg u v]

/-- For $\kappa \ge 0$ and constant $B_0 \in \mathcal{L}_2(U, H)$,
$(A_{\lambda, \kappa}, v \mapsto B_0)$ satisfies joint variational monotonicity with $2 \lambda$. -/
theorem isVariationalMonotone_cubicAllenCahnDrift_const {lam kap : ℝ} {B₀ : U →L[ℝ] H}
    (hkap : 0 ≤ kap) (hB₀ : B₀.IsHilbertSchmidt) :
    IsVariationalMonotone (ContinuousLinearMap.id ℝ H) (cubicAllenCahnDrift lam kap)
      (fun _ ↦ B₀) (2 * lam) :=
  isVariationalMonotone_const_of_isShiftedDissipative
    (isShiftedDissipative_cubicAllenCahnDrift hkap) hB₀

/-- For $\kappa > 0$ and constant $B_0 \in \mathcal{L}_2(U, H)$,
$(A_{\lambda, \kappa}, v \mapsto B_0)$ satisfies joint variational $4$-coercivity with parameters
$(4, \kappa, 2 \lambda, \|B_0\|_{\mathrm{HS}}^2 + \kappa)$. -/
theorem isVariationalCoercive_cubicAllenCahnDrift_const {lam kap : ℝ} {B₀ : U →L[ℝ] H}
    (hkap : 0 < kap) (hB₀ : B₀.IsHilbertSchmidt) :
    IsVariationalCoercive (ContinuousLinearMap.id ℝ H) (cubicAllenCahnDrift lam kap)
      (fun _ ↦ B₀) 4 kap (2 * lam) (B₀.hilbertSchmidtNorm ^ 2 + kap) := by
  refine ⟨by norm_num, hkap, fun _ ↦ hB₀, fun v ↦ ?_⟩
  rw [cubicAllenCahnDrift_apply_self, ContinuousLinearMap.id_apply,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  linarith [show 0 ≤ kap * ‖v‖ ^ 4 by positivity]

/-! ### Focusing, superlinear-growth, and non-Hilbert–Schmidt failure witnesses -/

section FailureWitnesses

/-- Nontrivial negative witness for `ProbabilityTheory.HasVariationalGrowth`: on any nontrivial
real inner product space $H$, the pure cubic drift $A_{0, 1}$ violates linear $1$-growth ($p = 2$)
for all $C, M \in \mathbb{R}$. -/
theorem not_hasVariationalGrowth_two_cubicAllenCahnDrift_zero_one [Nontrivial H] (C M : ℝ) :
    ¬ HasVariationalGrowth (cubicAllenCahnDrift (H := H) 0 1) 2 C M := by
  intro h
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have hC := h.nonneg_coeff
  have hM := h.nonneg_const
  let t : ℝ := 1 + C + M
  have ht_pos : 0 < t := by
    dsimp [t]
    linarith
  have hbound := h.norm_le (t • e)
  have hnorm_te : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos ht_pos]
  have hnorm_drift : ‖cubicAllenCahnDrift 0 1 (t • e)‖ = t ^ 3 := by
    rw [norm_cubicAllenCahnDrift, zero_smul, one_smul, zero_sub, norm_neg, hnorm_te,
      smul_smul, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos (by positivity)]
    ring
  rw [hnorm_drift, hnorm_te, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one] at hbound
  have ht3 : 1 + C * t + M < t ^ 3 := by
    dsimp [t]
    nlinarith [sq_nonneg C, sq_nonneg M]
  linarith

/-- **Focusing dissipativity failure ($\kappa < 0$).** On any nontrivial real inner product space
$H$, when $\kappa < 0$, $A_{\lambda, \kappa}$ is not $c$-shifted dissipative relative to
$\mathrm{Id}_H$ for any $c \in \mathbb{R}$. -/
theorem not_isShiftedDissipative_cubicAllenCahnDrift_of_neg [Nontrivial H] {lam kap : ℝ}
    (hkap : kap < 0) (c : ℝ) :
    ¬ IsShiftedDissipative (ContinuousLinearMap.id ℝ H) (cubicAllenCahnDrift lam kap) c := by
  intro hdiss
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  let δ : ℝ := -kap
  have hδ : 0 < δ := neg_pos.mpr hkap
  let t : ℝ := 1 + |c - lam| / δ
  have ht1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht_pos : 0 < t := by linarith
  have hstep := hdiss (t • e) 0
  simp only [cubicAllenCahnDrift_zero_right, sub_zero, ContinuousLinearMap.id_apply,
    cubicAllenCahnDrift_apply_self, norm_smul, Real.norm_eq_abs, he, mul_one,
    abs_of_pos ht_pos] at hstep
  have h1 : δ * t = δ + |c - lam| := by
    dsimp [t]
    field_simp [hδ.ne']
  have hlarge : c - lam < δ * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : t ≤ t ^ 2) hδ.le, le_abs_self (c - lam)]
  have hlt := mul_lt_mul_of_pos_right hlarge (sq_pos_of_pos ht_pos)
  dsimp [δ] at hlt
  nlinarith

/-- **Focusing joint variational monotonicity failure ($\kappa < 0$).** On any nontrivial real
inner product space $H$, when $\kappa < 0$, $(A_{\lambda, \kappa}, B)$ violates
`ProbabilityTheory.IsVariationalMonotone` for every $B$ and $c \in \mathbb{R}$. -/
theorem not_isVariationalMonotone_cubicAllenCahnDrift_of_neg [Nontrivial H] {lam kap : ℝ}
    (hkap : kap < 0) (B : H → (U →L[ℝ] H)) (c : ℝ) :
    ¬ IsVariationalMonotone (ContinuousLinearMap.id ℝ H) (cubicAllenCahnDrift lam kap) B c :=
  fun h ↦ not_isShiftedDissipative_cubicAllenCahnDrift_of_neg hkap (c / 2) h.isShiftedDissipative

/-- **Focusing joint variational coercivity failure ($\kappa < 0$).** On any nontrivial real inner
product space $H$, when $\kappa < 0$, $(A_{\lambda, \kappa}, B)$ violates
`ProbabilityTheory.IsVariationalCoercive` for every $B$ and all $p, \alpha, c, K \in \mathbb{R}$
(in particular for $B = 0$ and every $p \in (1, 4]$). -/
theorem not_isVariationalCoercive_cubicAllenCahnDrift_of_neg [Nontrivial H] {lam kap : ℝ}
    (hkap : kap < 0) (B : H → (U →L[ℝ] H)) (p α c K : ℝ) :
    ¬ IsVariationalCoercive (ContinuousLinearMap.id ℝ H)
        (cubicAllenCahnDrift lam kap) B p α c K := by
  intro hcoerc
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  let δ : ℝ := -kap
  have hδ : 0 < δ := neg_pos.mpr hkap
  let t : ℝ := 1 + (|c - 2 * lam| + |K| + 1) / (2 * δ)
  have ht1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht_pos : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hstep := hcoerc.coercive_bound (t • e)
  have hnorm_te : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos ht_pos]
  rw [cubicAllenCahnDrift_apply_self, ContinuousLinearMap.id_apply, hnorm_te] at hstep
  have hquad : 2 * δ * t ^ 4 ≤ (c - 2 * lam) * t ^ 2 + K := by
    dsimp [δ]
    linarith [sq_nonneg (B (t • e)).hilbertSchmidtNorm,
      mul_nonneg hcoerc.alpha_pos.le (Real.rpow_nonneg ht_pos.le p)]
  have hupper : (c - 2 * lam) * t ^ 2 + K ≤ (|c - 2 * lam| + |K|) * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (c - 2 * lam)) (sq_nonneg t),
      (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) ht2)]
  have h1 : 2 * δ * t = 2 * δ + (|c - 2 * lam| + |K| + 1) := by
    dsimp [t]
    field_simp [hδ.ne']
  have h2 : 2 * δ * t ≤ 2 * δ * t ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  linarith [mul_lt_mul_of_pos_right
    (by linarith : |c - 2 * lam| + |K| < 2 * δ * t ^ 2) (sq_pos_of_pos ht_pos)]

/-- **Non-Hilbert–Schmidt failure on $\ell^2(\mathbb{N}, \mathbb{R})$.** The identity operator on
`lp (fun _ : ℕ ↦ ℝ) 2` is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_id_lp_real :
    ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsHilbertSchmidt := by
  intro h
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hs := h.summable_norm_sq_apply b
  have hterm :
      (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (b n)‖ ^ 2) =
        fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    simp [b.orthonormal.1 n]
  rw [hterm] at hs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero)

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, the constant identity diffusion violates
`ProbabilityTheory.IsVariationalMonotone`. -/
theorem not_isVariationalMonotone_const_id_lp_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nonempty V] (ι : V →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (A : V → StrongDual ℝ V) (c : ℝ) :
    ¬ IsVariationalMonotone ι A
        (fun _ : V ↦ ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) c :=
  let ⟨v₀⟩ := ‹Nonempty V›
  fun h ↦ not_isHilbertSchmidt_id_lp_real (h.isHilbertSchmidt v₀)

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, the constant identity diffusion violates
`ProbabilityTheory.IsLocallyVariationalMonotone`. -/
theorem not_isLocallyVariationalMonotone_const_id_lp_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nonempty V] (ι : V →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (A : V → StrongDual ℝ V) (c : ℝ) (ρ η : V → ℝ) :
    ¬ IsLocallyVariationalMonotone ι A
        (fun _ : V ↦ ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) c ρ η :=
  let ⟨v₀⟩ := ‹Nonempty V›
  fun h ↦ not_isHilbertSchmidt_id_lp_real (h.isHilbertSchmidt v₀)

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, the constant identity diffusion violates
`ProbabilityTheory.IsVariationalCoercive`. -/
theorem not_isVariationalCoercive_const_id_lp_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nonempty V] (ι : V →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (A : V → StrongDual ℝ V) (p α c K : ℝ) :
    ¬ IsVariationalCoercive ι A
        (fun _ : V ↦ ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) p α c K :=
  let ⟨v₀⟩ := ‹Nonempty V›
  fun h ↦ not_isHilbertSchmidt_id_lp_real (h.isHilbertSchmidt v₀)

end FailureWitnesses

/-! ### Concrete separating witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 2)`: the defocusing cubic Allen–Cahn drift
($\kappa = 1$) with constant identity diffusion satisfies joint variational monotonicity. -/
theorem isVariationalMonotone_cubicAllenCahnDrift_euclideanFinTwo (lam : ℝ) :
    IsVariationalMonotone (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (cubicAllenCahnDrift lam 1)
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (2 * lam) :=
  isVariationalMonotone_cubicAllenCahnDrift_const zero_le_one
    (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _)

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 2)`: the defocusing cubic Allen–Cahn drift
($\kappa = 1$) with constant identity diffusion satisfies joint variational $4$-coercivity. -/
theorem isVariationalCoercive_cubicAllenCahnDrift_euclideanFinTwo (lam : ℝ) :
    IsVariationalCoercive (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (cubicAllenCahnDrift lam 1)
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 4 1 (2 * lam)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm ^ 2 + 1) :=
  isVariationalCoercive_cubicAllenCahnDrift_const zero_lt_one
    (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _)

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: the focusing cubic Allen–Cahn drift
($\kappa = -1$) violates joint variational monotonicity for every $c \in \mathbb{R}$. -/
theorem not_isVariationalMonotone_focusing_euclideanFinTwo (lam c : ℝ) :
    ¬ IsVariationalMonotone (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (cubicAllenCahnDrift lam (-1))
        (0 : EuclideanSpace ℝ (Fin 2) →
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) c :=
  not_isVariationalMonotone_cubicAllenCahnDrift_of_neg (by norm_num) _ c

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: the focusing cubic Allen–Cahn drift
($\kappa = -1$) violates joint variational $p$-coercivity for all parameters
$p, \alpha, c, K \in \mathbb{R}$. -/
theorem not_isVariationalCoercive_focusing_euclideanFinTwo (lam p α c K : ℝ) :
    ¬ IsVariationalCoercive (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (cubicAllenCahnDrift lam (-1))
        (0 : EuclideanSpace ℝ (Fin 2) →
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) p α c K :=
  not_isVariationalCoercive_cubicAllenCahnDrift_of_neg (by norm_num) _ p α c K

end EuclideanFinTwoWitnesses

end CubicAllenCahn

end ProbabilityTheory
