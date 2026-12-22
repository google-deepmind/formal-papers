module

public import PaperLib.Dynamics.Complex.FatouJulia
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order

/-!
# Parabolic Germs, Julia Dichotomy, and Half-Plane Abel–Fatou Coordinates

At a parabolic fixed point $z_0 \in \mathbb{C}$ whose multiplier $f'(z_0)$ is a $q$-th root of
unity ($q \ge 1$), $f^{[q]}$ is tangent to the identity. When $f^{[q]} \ne \mathrm{id}$ near $z_0$,
the contact multiplicity $\nu + 1 \ge 2$ of $z \mapsto f^{[q]}(z) - z$ defines the parabolic petal
number $\nu \ge 1$. This module develops tangent-to-identity germs, parabolic petal numbers,
univalent Abel–Fatou coordinates, iterate scaling and conjugacy/inverse invariance, the Fatou–Julia
dichotomy for parabolic periodic points of entire maps, and Abel–Fatou coordinates on open right
half-planes.

## Main declarations

- `Dynamics.IsTangentToIdentityAt`, `Dynamics.HasParabolicPetalNumber`,
  `Dynamics.IsAbelFatouCoordOn`, `Dynamics.HasParabolicPetalNumber.cofactor_ne_zero`: germs tangent
  to the identity, parabolic petal numbers, cofactor nonvanishing, and univalent Abel–Fatou
  coordinates on forward-invariant open domains.
- `Dynamics.isParabolicFixedPt_iff_exists_isTangentToIdentityAt_iterate`,
  `Dynamics.HasParabolicPetalNumber.iterate_cofactor`, `Dynamics.HasParabolicPetalNumber.iterate`,
  `Dynamics.HasParabolicPetalNumber.of_eventuallyEq_comp`,
  `Dynamics.HasParabolicPetalNumber.of_left_inv_eventuallyEq`: iterate characterization, linear
  cofactor scaling, biholomorphic conjugacy invariance, and local inverse cofactor negation.
- `Dynamics.IsParabolicPeriodicPt.mem_juliaSet_iff`,
  `Polynomial.mem_juliaSet_of_isParabolicPeriodicPt`,
  `Dynamics.isParabolicFixedPt_mul_I_zero_and_mem_fatouSet`: Julia-set dichotomy for parabolic
  periodic points of entire maps, polynomial specialization ($\deg P \ge 2$), and rotation witness.
- `Dynamics.exists_isAbelFatouCoordOn_halfPlane`: Abel–Fatou coordinate on open right half-planes.
- `Dynamics.isTangentToIdentityAt_id`, `Dynamics.not_isTangentToIdentityAt_two_mul_zero`,
  `Dynamics.hasParabolicPetalNumber_add_pow_zero`, `Dynamics.not_hasParabolicPetalNumber_id`,
  `Dynamics.not_hasParabolicPetalNumber_zero`, `Dynamics.isAbelFatouCoordOn_add_one_id`,
  `Dynamics.not_isAbelFatouCoordOn_id`: domain-authentic positive and negative witnesses.
-/

@[expose] public section

open Complex Filter Function Metric Set
open scoped Polynomial Real Topology

namespace Dynamics

section Definitions

/-- A map $f \colon \mathbb{C} \to \mathbb{C}$ is tangent to the identity at $z_0 \in \mathbb{C}$
if $f$ is analytic at $z_0$, fixes $z_0$, and has unit derivative $f'(z_0) = 1$. -/
def IsTangentToIdentityAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ IsFixedPt f z₀ ∧ deriv f z₀ = 1

/-- Definitional equality expanding `Dynamics.IsTangentToIdentityAt f z₀`. -/
theorem isTangentToIdentityAt_def (f : ℂ → ℂ) (z₀ : ℂ) :
    IsTangentToIdentityAt f z₀ = (AnalyticAt ℂ f z₀ ∧ IsFixedPt f z₀ ∧ deriv f z₀ = 1) := rfl

/-- Simp characterization of `Dynamics.IsTangentToIdentityAt f z₀`. -/
@[simp, grind =] theorem isTangentToIdentityAt_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    IsTangentToIdentityAt f z₀ ↔ AnalyticAt ℂ f z₀ ∧ IsFixedPt f z₀ ∧ deriv f z₀ = 1 := Iff.rfl

/-- A map tangent to the identity at $z_0$ is analytic at $z_0$. -/
theorem IsTangentToIdentityAt.analyticAt {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : AnalyticAt ℂ f z₀ := h.1

/-- A map tangent to the identity at $z_0$ is complex-differentiable at $z_0$. -/
theorem IsTangentToIdentityAt.differentiableAt {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : DifferentiableAt ℂ f z₀ := h.1.differentiableAt

/-- A map tangent to the identity at $z_0$ is continuous at $z_0$. -/
theorem IsTangentToIdentityAt.continuousAt {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : ContinuousAt f z₀ := h.1.continuousAt

/-- A map tangent to the identity at $z_0$ fixes $z_0$. -/
theorem IsTangentToIdentityAt.isFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : IsFixedPt f z₀ := h.2.1

/-- A map tangent to the identity at $z_0$ has derivative $1$ at $z_0$. -/
theorem IsTangentToIdentityAt.deriv_eq_one {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : deriv f z₀ = 1 := h.2.2

/-- A map tangent to the identity at $z_0$ has `HasDerivAt f 1 z₀`. -/
theorem IsTangentToIdentityAt.hasDerivAt {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : HasDerivAt f 1 z₀ :=
  h.deriv_eq_one ▸ h.differentiableAt.hasDerivAt

/-- A map tangent to the identity at $z_0$ has $z_0$ as a parabolic fixed point. -/
theorem IsTangentToIdentityAt.isParabolicFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) : IsParabolicFixedPt f z₀ :=
  ⟨h.isFixedPt, h.differentiableAt, 1, zero_lt_one, by simp [h.deriv_eq_one]⟩

/-- Germ congruence for `Dynamics.IsTangentToIdentityAt` under eventual equality near $z_0$. -/
theorem IsTangentToIdentityAt.congr {f g : ℂ → ℂ} {z₀ : ℂ}
    (h : IsTangentToIdentityAt f z₀) (hfg : f =ᶠ[𝓝 z₀] g) : IsTangentToIdentityAt g z₀ :=
  ⟨h.analyticAt.congr hfg, hfg.self_of_nhds.symm.trans h.isFixedPt.eq,
    hfg.symm.deriv_eq.trans h.deriv_eq_one⟩

/-- The identity map is tangent to the identity at every point $z_0 \in \mathbb{C}$. -/
theorem isTangentToIdentityAt_id (z₀ : ℂ) : IsTangentToIdentityAt id z₀ :=
  ⟨analyticAt_id, isFixedPt_id z₀, deriv_id z₀⟩

/-- Non-tautology witness for `Dynamics.IsTangentToIdentityAt`: the doubling map $z \mapsto 2 z$
is not tangent to the identity at $0 \in \mathbb{C}$. -/
theorem not_isTangentToIdentityAt_two_mul_zero :
    ¬ IsTangentToIdentityAt (fun z : ℂ ↦ 2 * z) 0 := fun h ↦ by
  have hd : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  exact absurd (hd.deriv.symm.trans h.deriv_eq_one) (by norm_num)

/-- A map $f \colon \mathbb{C} \to \mathbb{C}$ has parabolic petal number $\nu \in \mathbb{N}$ at
$z_0 \in \mathbb{C}$ if $f$ is tangent to the identity at $z_0$, $\nu \ge 1$, and the analytic
order of vanishing of $z \mapsto f(z) - z$ at $z_0$ equals $\nu + 1$. -/
def HasParabolicPetalNumber (f : ℂ → ℂ) (z₀ : ℂ) (ν : ℕ) : Prop :=
  IsTangentToIdentityAt f z₀ ∧ 1 ≤ ν ∧ analyticOrderAt (fun z ↦ f z - z) z₀ = (ν + 1 : ℕ)

/-- Definitional equality expanding `Dynamics.HasParabolicPetalNumber f z₀ ν`. -/
theorem hasParabolicPetalNumber_def (f : ℂ → ℂ) (z₀ : ℂ) (ν : ℕ) :
    HasParabolicPetalNumber f z₀ ν =
      (IsTangentToIdentityAt f z₀ ∧ 1 ≤ ν ∧
        analyticOrderAt (fun z ↦ f z - z) z₀ = (ν + 1 : ℕ)) := rfl

/-- Simp characterization of `Dynamics.HasParabolicPetalNumber f z₀ ν`. -/
@[simp, grind =] theorem hasParabolicPetalNumber_iff {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ} :
    HasParabolicPetalNumber f z₀ ν ↔
      IsTangentToIdentityAt f z₀ ∧ 1 ≤ ν ∧
        analyticOrderAt (fun z ↦ f z - z) z₀ = (ν + 1 : ℕ) := Iff.rfl

/-- A map with a parabolic petal number at $z_0$ is tangent to the identity at $z_0$. -/
theorem HasParabolicPetalNumber.isTangentToIdentityAt {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (h : HasParabolicPetalNumber f z₀ ν) : IsTangentToIdentityAt f z₀ := h.1

/-- A parabolic petal number satisfies $1 \le \nu$. -/
theorem HasParabolicPetalNumber.one_le {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (h : HasParabolicPetalNumber f z₀ ν) : 1 ≤ ν := h.2.1

/-- A parabolic petal number is positive ($0 < \nu$). -/
theorem HasParabolicPetalNumber.pos {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (h : HasParabolicPetalNumber f z₀ ν) : 0 < ν := h.one_le

/-- At a fixed point of parabolic petal number $\nu$, $z \mapsto f(z) - z$ has analytic order
$\nu + 1$ at $z_0$. -/
theorem HasParabolicPetalNumber.analyticOrderAt_sub_eq {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (h : HasParabolicPetalNumber f z₀ ν) :
    analyticOrderAt (fun z ↦ f z - z) z₀ = (ν + 1 : ℕ) := h.2.2

/-- Germ congruence for `Dynamics.HasParabolicPetalNumber` under eventual equality near $z_0$. -/
theorem HasParabolicPetalNumber.congr {f g : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (h : HasParabolicPetalNumber f z₀ ν) (hfg : f =ᶠ[𝓝 z₀] g) :
    HasParabolicPetalNumber g z₀ ν :=
  ⟨h.1.congr hfg, h.2.1,
    (analyticOrderAt_congr (hfg.symm.mono fun z (hz : g z = f z) ↦ by rw [hz])).trans h.2.2⟩

/-- The parabolic petal number of $f$ at $z_0$ is unique whenever it exists. -/
theorem HasParabolicPetalNumber.unique {f : ℂ → ℂ} {z₀ : ℂ} {ν₁ ν₂ : ℕ}
    (h₁ : HasParabolicPetalNumber f z₀ ν₁) (h₂ : HasParabolicPetalNumber f z₀ ν₂) : ν₁ = ν₂ :=
  Nat.succ_injective (Nat.cast_injective (h₁.2.2.symm.trans h₂.2.2))

/-- Petal number $0$ is excluded from `Dynamics.HasParabolicPetalNumber`. -/
theorem not_hasParabolicPetalNumber_zero (f : ℂ → ℂ) (z₀ : ℂ) :
    ¬ HasParabolicPetalNumber f z₀ 0 := fun h ↦ by linarith [h.one_le]

/-- Analytic cofactor characterization of `Dynamics.HasParabolicPetalNumber`: $f$ has parabolic
petal number $\nu$ at $z_0$ if and only if $\nu \ge 1$ and $f(z) - z = (z - z_0)^{\nu + 1} g(z)$
near $z_0$ for an analytic germ $g$ at $z_0$ with $g(z_0) \ne 0$. -/
theorem hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ} :
    HasParabolicPetalNumber f z₀ ν ↔
      1 ≤ ν ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z := by
  refine ⟨fun ⟨⟨hf, _, _⟩, hν, hord⟩ ↦ ?_, fun ⟨hν, g, hg, hg0, hfg⟩ ↦ ?_⟩
  · obtain ⟨g, hg, hg0, hfg⟩ := (hf.fun_sub analyticAt_id).analyticOrderAt_eq_natCast.mp hord
    exact ⟨hν, g, hg, hg0, hfg.mono fun _ hz ↦ by simpa only [id_eq, smul_eq_mul] using hz⟩
  · have hsub : AnalyticAt ℂ (fun z ↦ f z - z) z₀ :=
      (((analyticAt_id.fun_sub analyticAt_const).fun_pow (ν + 1)).fun_mul hg).congr hfg.symm
    have hf : AnalyticAt ℂ f z₀ :=
      (hsub.fun_add analyticAt_id).congr (Eventually.of_forall fun z ↦ sub_add_cancel (f z) z)
    have hord : analyticOrderAt (fun z ↦ f z - z) z₀ = (ν + 1 : ℕ) :=
      hsub.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hg0, hfg.mono fun _ hz ↦ by simpa using hz⟩
    have hfix : IsFixedPt f z₀ := sub_eq_zero.mp
      (by simpa [sub_self, zero_pow (Nat.succ_ne_zero ν)] using hfg.self_of_nhds)
    have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - z) z₀ := by
      rw [hord]; exact_mod_cast Nat.succ_le_succ hν
    have hd0 : deriv (fun z ↦ f z - z) z₀ = 0 := by
      simpa only [iteratedDeriv_one] using
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub).mp hle 1 one_lt_two
    have hdeq := (hf.differentiableAt.hasDerivAt.sub (hasDerivAt_id z₀)).deriv
    exact ⟨⟨hf, hfix, sub_eq_zero.mp (hdeq.symm.trans hd0)⟩, hν, hord⟩

/-- Any analytic cofactor $g$ at $z_0$ satisfying $f(z) - z = (z - z_0)^{\nu + 1} g(z)$ near a
point $z_0$ where $f$ has parabolic petal number $\nu$ takes a nonzero value $g(z_0) \ne 0$. -/
theorem HasParabolicPetalNumber.cofactor_ne_zero {f g : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) :
    g z₀ ≠ 0 := fun hg0 ↦ by
  have hsub_an : AnalyticAt ℂ (fun z ↦ f z - z) z₀ := hf.1.analyticAt.fun_sub analyticAt_id
  have hle : ((ν + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - z) z₀ :=
    (natCast_le_analyticOrderAt hsub_an).mpr ⟨dslope g z₀, hg.dslope z₀, hfg.mono fun z
        (hz : f z - z = (z - z₀) ^ (ν + 1) * g z) ↦ by
      have hd := sub_smul_dslope g z₀ z
      rw [hg0, sub_zero, smul_eq_mul] at hd
      rw [hz, ← hd, pow_succ, smul_eq_mul]; ring⟩
  rw [hf.analyticOrderAt_sub_eq] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-- For every integer $\nu \ge 1$, the polynomial map $z \mapsto z + z^{\nu + 1}$ has parabolic
petal number $\nu$ at $0 \in \mathbb{C}$. -/
theorem hasParabolicPetalNumber_add_pow_zero {ν : ℕ} (hν : 1 ≤ ν) :
    HasParabolicPetalNumber (fun z : ℂ ↦ z + z ^ (ν + 1)) 0 ν :=
  hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mpr
    ⟨hν, fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩

/-- The identity map $z \mapsto z$ does not have parabolic petal number $\nu$ at $z_0 \in
\mathbb{C}$ for any $\nu \in \mathbb{N}$. -/
theorem not_hasParabolicPetalNumber_id (z₀ : ℂ) (ν : ℕ) : ¬ HasParabolicPetalNumber id z₀ ν :=
  fun h ↦ ENat.top_ne_natCast (ν + 1)
    ((show analyticOrderAt (fun z : ℂ ↦ id z - z) z₀ = ⊤ from
      analyticOrderAt_eq_top.mpr (Eventually.of_forall fun z ↦ sub_self z)).symm.trans
      h.analyticOrderAt_sub_eq)

/-- A map $\varphi \colon \mathbb{C} \to \mathbb{C}$ is an Abel–Fatou coordinate for $f$ on
$P \subseteq \mathbb{C}$ if $P$ is open, $\varphi$ is analytic and injective on $P$,
$f(P) \subseteq P$, and $\varphi(f(z)) = \varphi(z) + 1$ for all $z \in P$. -/
def IsAbelFatouCoordOn (f φ : ℂ → ℂ) (P : Set ℂ) : Prop :=
  IsOpen P ∧ AnalyticOnNhd ℂ φ P ∧ InjOn φ P ∧ MapsTo f P P ∧ ∀ z ∈ P, φ (f z) = φ z + 1

/-- Definitional equality expanding `Dynamics.IsAbelFatouCoordOn f φ P`. -/
theorem isAbelFatouCoordOn_def (f φ : ℂ → ℂ) (P : Set ℂ) :
    IsAbelFatouCoordOn f φ P =
      (IsOpen P ∧ AnalyticOnNhd ℂ φ P ∧ InjOn φ P ∧ MapsTo f P P ∧
        ∀ z ∈ P, φ (f z) = φ z + 1) := rfl

/-- Simp characterization of `Dynamics.IsAbelFatouCoordOn f φ P`. -/
@[simp, grind =] theorem isAbelFatouCoordOn_iff {f φ : ℂ → ℂ} {P : Set ℂ} :
    IsAbelFatouCoordOn f φ P ↔
      IsOpen P ∧ AnalyticOnNhd ℂ φ P ∧ InjOn φ P ∧ MapsTo f P P ∧
        ∀ z ∈ P, φ (f z) = φ z + 1 := Iff.rfl

/-- The domain $P$ of an Abel–Fatou coordinate is open in $\mathbb{C}$. -/
theorem IsAbelFatouCoordOn.isOpen {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) : IsOpen P := h.1

/-- An Abel–Fatou coordinate $\varphi$ on $P$ is analytic on $P$. -/
theorem IsAbelFatouCoordOn.analyticOnNhd {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) : AnalyticOnNhd ℂ φ P := h.2.1

/-- An Abel–Fatou coordinate $\varphi$ on $P$ is injective on $P$. -/
theorem IsAbelFatouCoordOn.injOn {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) : InjOn φ P := h.2.2.1

/-- The domain $P$ of an Abel–Fatou coordinate for $f$ is forward-invariant under $f$. -/
theorem IsAbelFatouCoordOn.mapsTo {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) : MapsTo f P P := h.2.2.2.1

/-- An Abel–Fatou coordinate satisfies Abel's equation $\varphi(f(z)) = \varphi(z) + 1$ for
every $z \in P$. -/
theorem IsAbelFatouCoordOn.map_apply {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) {z : ℂ} (hz : z ∈ P) : φ (f z) = φ z + 1 := h.2.2.2.2 z hz

/-- Congruence for `Dynamics.IsAbelFatouCoordOn` under agreement of $f$ and $\varphi$ on $P$. -/
theorem IsAbelFatouCoordOn.congr {f₁ f₂ φ₁ φ₂ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f₁ φ₁ P) (hf : EqOn f₁ f₂ P) (hφ : EqOn φ₁ φ₂ P) :
    IsAbelFatouCoordOn f₂ φ₂ P :=
  ⟨h.isOpen, fun z hz ↦ (h.analyticOnNhd z hz).congr
    (by filter_upwards [h.isOpen.mem_nhds hz] with _ hw using hφ hw),
    fun _ hz₁ _ hz₂ heq ↦ h.injOn hz₁ hz₂ ((hφ hz₁).trans (heq.trans (hφ hz₂).symm)),
    h.mapsTo.congr hf, fun z hz ↦ by rw [← hf hz, ← hφ (h.mapsTo hz), ← hφ hz, h.map_apply hz]⟩

/-- Iterating $f$ inside an Abel–Fatou petal translates $\varphi$ by $n$:
$\varphi(f^{[n]}(z)) = \varphi(z) + n$. -/
theorem IsAbelFatouCoordOn.iterate_apply {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) {z : ℂ} (hz : z ∈ P) (n : ℕ) :
    φ (f^[n] z) = φ z + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', h.map_apply (h.mapsTo.iterate n hz), ih, Nat.cast_add, Nat.cast_one,
      add_assoc]

/-- No point of an Abel–Fatou domain $P$ can be periodic: $f^{[n]}(z) \ne z$ for all $z \in P$ and
$n \ge 1$. -/
theorem IsAbelFatouCoordOn.iterate_ne_self {f φ : ℂ → ℂ} {P : Set ℂ}
    (h : IsAbelFatouCoordOn f φ P) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ P) :
    f^[n] z ≠ z := fun heq ↦
  Nat.cast_ne_zero.mpr (by omega)
    (show (n : ℂ) = 0 by linear_combination (h.iterate_apply hz n).symm.trans (congrArg φ heq))

/-- Positive witness for `Dynamics.IsAbelFatouCoordOn`: the identity map is an Abel–Fatou
coordinate for unit translation $z \mapsto z + 1$ on $\mathbb{C}$. -/
theorem isAbelFatouCoordOn_add_one_id : IsAbelFatouCoordOn (fun z : ℂ ↦ z + 1) id univ :=
  ⟨isOpen_univ, analyticOnNhd_id, injective_id.injOn, mapsTo_univ _ _, fun _ _ ↦ rfl⟩

/-- Negative witness for `Dynamics.IsAbelFatouCoordOn`: no map can be an Abel–Fatou coordinate
for the identity map on a nonempty set $P \subseteq \mathbb{C}$. -/
theorem not_isAbelFatouCoordOn_id {φ : ℂ → ℂ} {P : Set ℂ} (hP : P.Nonempty) :
    ¬ IsAbelFatouCoordOn id φ P :=
  let ⟨_, hz⟩ := hP; fun h ↦ h.iterate_ne_self le_rfl hz rfl

end Definitions

section PetalNumberProperties

private lemma analyticAt_iterate_of_isFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) : ∀ n : ℕ, AnalyticAt ℂ (f^[n]) z₀
  | 0 => analyticAt_id
  | n + 1 => iterate_succ' f n ▸
      hf.comp_of_eq (analyticAt_iterate_of_isFixedPt hf hfix n) (hfix.iterate n).eq

private lemma deriv_iterate_of_isFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f z₀) (hfix : IsFixedPt f z₀) (n : ℕ) :
    deriv (f^[n]) z₀ = deriv f z₀ ^ n := by
  rw [deriv_iterate_eq_prod fun k _ ↦ by rw [(hfix.iterate k).eq]; exact hf]
  simp_rw [(hfix.iterate _).eq]; simp

/-- For an analytic germ $f$ at $z_0$, $z_0$ is a parabolic fixed point of $f$ if and only if
$f(z_0) = z_0$ and some positive iterate $f^{[q]}$ ($q \ge 1$) is tangent to the identity at
$z_0$. -/
theorem isParabolicFixedPt_iff_exists_isTangentToIdentityAt_iterate {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) :
    IsParabolicFixedPt f z₀ ↔
      IsFixedPt f z₀ ∧ ∃ q : ℕ, 1 ≤ q ∧ IsTangentToIdentityAt (f^[q]) z₀ :=
  ⟨fun ⟨hfix, _, q, hq, hpow⟩ ↦ ⟨hfix, q, hq,
    analyticAt_iterate_of_isFixedPt hf hfix q, hfix.iterate q,
    (deriv_iterate_of_isFixedPt hf.differentiableAt hfix q).trans hpow⟩,
    fun ⟨hfix, q, hq, htan⟩ ↦ ⟨hfix, hf.differentiableAt, q, hq,
    (deriv_iterate_of_isFixedPt hf.differentiableAt hfix q).symm.trans htan.deriv_eq_one⟩⟩

/-- **Iterate cofactor scaling**: if $f$ has parabolic petal number $\nu \ge 1$ at $z_0$ with
local cofactor $g$ satisfying $g(z_0) = a$, then for every integer $m \ge 1$ there exists an
analytic germ $g_m$ at $z_0$ with $g_m(z_0) = m a$ and
$f^{[m]}(z) - z = (z - z_0)^{\nu + 1} g_m(z)$ near $z_0$. -/
theorem HasParabolicPetalNumber.iterate_cofactor {f g : ℂ → ℂ} {z₀ a : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) {m : ℕ} (hm : 1 ≤ m) :
    ∃ gm : ℂ → ℂ, AnalyticAt ℂ gm z₀ ∧ gm z₀ = (m : ℂ) * a ∧
      (fun z ↦ f^[m] z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * gm z := by
  have hν : 1 ≤ ν := hf.one_le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => exact ⟨g, hg, by simpa using hga, by simpa using hfg⟩
  | succ k ih =>
    obtain ⟨gk, hgk, hgk_val, hfgk⟩ := ih (Nat.succ_le_succ (Nat.zero_le k))
    have hfix_k := hf.1.isFixedPt.iterate (k + 1)
    have han_k := analyticAt_iterate_of_isFixedPt hf.1.analyticAt hf.1.isFixedPt (k + 1)
    have htend_k : Tendsto (f^[k + 1]) (𝓝 z₀) (𝓝 z₀) := by
      simpa only [hfix_k.eq] using han_k.continuousAt.tendsto
    let gm : ℂ → ℂ := fun z ↦ gk z + (1 + (z - z₀) ^ ν * gk z) ^ (ν + 1) * g (f^[k + 1] z)
    refine ⟨gm, hgk.fun_add (((analyticAt_const.fun_add
      (((analyticAt_id.fun_sub analyticAt_const).fun_pow ν).fun_mul hgk)).fun_pow
        (ν + 1)).fun_mul (hg.comp_of_eq han_k hfix_k.eq)), ?_, ?_⟩
    · simp only [gm, sub_self, zero_pow (show ν ≠ 0 by omega), zero_mul, add_zero, one_pow,
        one_mul, hfix_k.eq, hgk_val, hga, Nat.cast_add, Nat.cast_one]; ring
    · filter_upwards [hfgk, htend_k.eventually hfg] with z
        (hz1 : f^[k + 1] z - z = (z - z₀) ^ (ν + 1) * gk z)
        (hz2 : f (f^[k + 1] z) - f^[k + 1] z = (f^[k + 1] z - z₀) ^ (ν + 1) * g (f^[k + 1] z))
      have hfk_sub : f^[k + 1] z - z₀ = (z - z₀) * (1 + (z - z₀) ^ ν * gk z) := by
        calc f^[k + 1] z - z₀ = (z - z₀) + (f^[k + 1] z - z) := by ring
          _ = (z - z₀) * (1 + (z - z₀) ^ ν * gk z) := by rw [hz1, pow_succ']; ring
      calc f^[k + 1 + 1] z - z = (f^[k + 1] z - z) + (f (f^[k + 1] z) - f^[k + 1] z) := by
            rw [iterate_succ_apply']; ring
        _ = (z - z₀) ^ (ν + 1) * gm z := by
            rw [hz1, hz2, hfk_sub]; dsimp only [gm]; rw [mul_pow]; ring

/-- Every positive iterate $f^{[m]}$ ($m \ge 1$) of a germ with parabolic petal number $\nu$ at
$z_0$ also has parabolic petal number $\nu$ at $z_0$. -/
theorem HasParabolicPetalNumber.iterate {f : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) {m : ℕ} (hm : 1 ≤ m) :
    HasParabolicPetalNumber (f^[m]) z₀ ν := by
  obtain ⟨_, g, hg, hg0, hfg⟩ := hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp hf
  obtain ⟨gm, hgm, hgm_val, hfgm⟩ := hf.iterate_cofactor hg rfl hfg hm
  exact hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mpr
    ⟨hf.one_le, gm, hgm, hgm_val ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hg0, hfgm⟩

/-- **Biholomorphic conjugacy invariance of parabolic petal numbers**: if $f$ has parabolic petal
number $\nu$ at $z_0$, $\eta$ is analytic at $z_0$ with $\eta'(z_0) \ne 0$, $h$ is analytic at
$\eta(z_0)$, and $\eta \circ f = h \circ \eta$ near $z_0$, then $h$ has parabolic petal number
$\nu$ at $\eta(z_0)$. -/
theorem HasParabolicPetalNumber.of_eventuallyEq_comp {f h η : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) (hη : AnalyticAt ℂ η z₀) (hη' : deriv η z₀ ≠ 0)
    (hh : AnalyticAt ℂ h (η z₀)) (hconj : η ∘ f =ᶠ[𝓝 z₀] h ∘ η) :
    HasParabolicPetalNumber h (η z₀) ν := by
  have hfix_h : IsFixedPt h (η z₀) := by
    have hev : η (f z₀) = h (η z₀) := hconj.self_of_nhds
    rw [hf.1.isFixedPt.eq] at hev; exact hev.symm
  have hmul := fixedPtMultiplier_eq_of_eventuallyEq_comp hf.1.isFixedPt hf.1.differentiableAt
    hη.differentiableAt hη' hh.differentiableAt hconj
  refine ⟨⟨hh, hfix_h, by simpa [fixedPtMultiplier_apply, hf.1.deriv_eq_one] using hmul⟩,
    hf.one_le, ?_⟩
  have heq_comp : ((fun w ↦ h w - w) ∘ η) =ᶠ[𝓝 z₀] fun z ↦ η (f z) - η z :=
    hconj.mono fun z hz ↦ by simp only [Function.comp_apply] at hz ⊢; rw [hz]
  rw [← analyticOrderAt_comp_of_deriv_ne_zero hη hη', analyticOrderAt_congr heq_comp]
  have hf_tend : Tendsto f (𝓝 z₀) (𝓝 z₀) := by
    simpa only [hf.1.isFixedPt.eq] using hf.1.continuousAt.tendsto
  have hft : Tendsto (fun z ↦ (f z, z)) (𝓝 z₀) (𝓝 (z₀, z₀)) := hf_tend.prodMk_nhds tendsto_id
  have hd_pos : 0 < ‖deriv η z₀‖ := norm_pos_iff.mpr hη'
  have hbound : ∀ᶠ z in 𝓝 z₀,
      ‖η (f z) - η z - (f z - z) * deriv η z₀‖ ≤ (‖deriv η z₀‖ / 2) * ‖f z - z‖ := by
    filter_upwards [(hη.hasStrictDerivAt.isLittleO.comp_tendsto hft).bound (half_pos hd_pos)]
      with z hz
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hz
  have htheta : (fun z ↦ η (f z) - η z) =Θ[𝓝 z₀] fun z ↦ f z - z := by
    refine ⟨Asymptotics.IsBigO.of_bound (3 * ‖deriv η z₀‖ / 2) ?_,
      Asymptotics.IsBigO.of_bound (2 / ‖deriv η z₀‖) ?_⟩
    · filter_upwards [hbound] with z hz
      have htri := norm_add_le (η (f z) - η z - (f z - z) * deriv η z₀) ((f z - z) * deriv η z₀)
      rw [sub_add_cancel, norm_mul] at htri; linarith
    · filter_upwards [hbound] with z hz
      have hrev := norm_add_le (η (f z) - η z) ((f z - z) * deriv η z₀ - (η (f z) - η z))
      rw [add_sub_cancel, norm_sub_rev ((f z - z) * deriv η z₀), norm_mul] at hrev
      calc ‖f z - z‖ = (2 / ‖deriv η z₀‖) * ((‖deriv η z₀‖ / 2) * ‖f z - z‖) := by
              field_simp [hd_pos.ne']
        _ ≤ (2 / ‖deriv η z₀‖) * ‖η (f z) - η z‖ :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have han1 : AnalyticAt ℂ (fun z ↦ η (f z) - η z) z₀ :=
    (hη.comp_of_eq hf.1.analyticAt hf.1.isFixedPt.eq).fun_sub hη
  exact (han1.analyticOrderAt_eq_of_isTheta (hf.1.analyticAt.fun_sub analyticAt_id)
    htheta).trans hf.analyticOrderAt_sub_eq

/-- **Local inverse petal number and cofactor negation**: if $f$ has parabolic petal number $\nu$
at $z_0$ with cofactor $g$ ($g(z_0) = a$) and $f_{\mathrm{inv}}$ is an analytic local left inverse
of $f$ fixing $z_0$, then $f_{\mathrm{inv}}$ has parabolic petal number $\nu$ at $z_0$ with
leading cofactor value $-a$. -/
theorem HasParabolicPetalNumber.of_left_inv_eventuallyEq {f f_inv g : ℂ → ℂ} {z₀ a : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    (hinv_an : AnalyticAt ℂ f_inv z₀) (hinv_z₀ : f_inv z₀ = z₀)
    (hleft : (fun z ↦ f_inv (f z)) =ᶠ[𝓝 z₀] id) :
    HasParabolicPetalNumber f_inv z₀ ν ∧
      ∃ g_inv : ℂ → ℂ, AnalyticAt ℂ g_inv z₀ ∧ g_inv z₀ = -a ∧
        (fun w ↦ f_inv w - w) =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) ^ (ν + 1) * g_inv w := by
  have ha_ne : a ≠ 0 := hga ▸ hf.cofactor_ne_zero hg hfg
  have hfderiv : fderiv ℂ f z₀ = (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) := by
    ext; simp [hf.1.deriv_eq_one, hf.1.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  obtain ⟨Θ, hΘ_coe, hz₀_src, _, _, hΘsymm_an⟩ :=
    hf.1.analyticAt.exists_openPartialHomeomorph hfderiv univ_mem
  have hz₀_tgt : z₀ ∈ Θ.target := by
    have hm := Θ.map_source hz₀_src; rwa [hΘ_coe, hf.1.isFixedPt.eq] at hm
  have hΘsymm_z₀ : Θ.symm z₀ = z₀ := by
    have hl := Θ.left_inv hz₀_src; rwa [hΘ_coe, hf.1.isFixedPt.eq] at hl
  have hΘsymm_tend : Tendsto Θ.symm (𝓝 z₀) (𝓝 z₀) := by
    simpa only [hΘsymm_z₀] using (hΘsymm_an z₀ hz₀_tgt).continuousAt.tendsto
  have hleft_mem : {z : ℂ | f_inv (f z) = z} ∈ 𝓝 z₀ := hleft
  have hright : ∀ᶠ w in 𝓝 z₀, f (f_inv w) = w := by
    filter_upwards [Θ.open_target.mem_nhds hz₀_tgt, hΘsymm_tend.eventually hleft_mem] with w hw hlw
    have hfw : f (Θ.symm w) = w := by rw [← hΘ_coe]; exact Θ.right_inv hw
    have heq_w : f_inv w = Θ.symm w := by simpa only [hfw] using hlw
    rwa [heq_w]
  have hd_inv : deriv f_inv z₀ = 1 := by
    have hfz₀ : HasDerivAt f_inv (deriv f_inv z₀) (f z₀) :=
      hf.1.isFixedPt.eq.symm ▸ hinv_an.differentiableAt.hasDerivAt
    have heq_d := (hfz₀.comp z₀ hf.1.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id z₀).congr_of_eventuallyEq hleft)
    rwa [hf.1.deriv_eq_one, mul_one] at heq_d
  let q : ℂ → ℂ := dslope f_inv z₀
  have hq_z₀ : q z₀ = 1 := by change dslope f_inv z₀ z₀ = 1; rw [dslope_same, hd_inv]
  have hq_sub : ∀ w : ℂ, f_inv w - z₀ = (w - z₀) * q w := fun w ↦ by
    have h := sub_smul_dslope f_inv z₀ w; rw [hinv_z₀, smul_eq_mul] at h; exact h.symm
  let g_inv : ℂ → ℂ := fun w ↦ -(q w ^ (ν + 1) * g (f_inv w))
  have hginv_an : AnalyticAt ℂ g_inv z₀ :=
    (((hinv_an.dslope z₀).fun_pow (ν + 1)).fun_mul (hg.comp_of_eq hinv_an hinv_z₀)).fun_neg
  have hginv_z₀ : g_inv z₀ = -a := by simp [g_inv, hq_z₀, hinv_z₀, hga]
  have hfinv_tend : Tendsto f_inv (𝓝 z₀) (𝓝 z₀) := by
    simpa only [hinv_z₀] using hinv_an.continuousAt.tendsto
  have hev_eq : (fun w ↦ f_inv w - w) =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) ^ (ν + 1) * g_inv w := by
    filter_upwards [hright, hfinv_tend.eventually hfg] with w hrw
      (hfgw : f (f_inv w) - f_inv w = (f_inv w - z₀) ^ (ν + 1) * g (f_inv w))
    calc f_inv w - w = -(f (f_inv w) - f_inv w) := by rw [hrw]; ring
      _ = (w - z₀) ^ (ν + 1) * g_inv w := by rw [hfgw, hq_sub w]; simp only [g_inv, mul_pow]; ring
  exact ⟨hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mpr
    ⟨hf.one_le, g_inv, hginv_an, by simp [hginv_z₀, ha_ne], hev_eq⟩,
    g_inv, hginv_an, hginv_z₀, hev_eq⟩

end PetalNumberProperties

section JuliaDichotomy

private lemma differentiableOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {V : Set ℂ}
    (hVo : IsOpen V) (hf : DifferentiableOn ℂ f V) :
    ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) V
  | 0 => by simpa only [iteratedDeriv_zero] using hf
  | n + 1 => by
    simpa only [iteratedDeriv_succ] using
      (differentiableOn_iteratedDeriv_of_isOpen hVo hf n).deriv hVo

private lemma tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn {G : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    {V : Set ℂ} (hVo : IsOpen V) (hG : ∀ k, DifferentiableOn ℂ (G k) V)
    (hconv : TendstoLocallyUniformlyOn G h atTop V) :
    ∀ n : ℕ,
      TendstoLocallyUniformlyOn (fun k ↦ iteratedDeriv n (G k)) (iteratedDeriv n h) atTop V
  | 0 => by simpa only [iteratedDeriv_zero] using hconv
  | n + 1 => by
    have ih := tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hVo hG hconv n
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv
      (Eventually.of_forall fun k ↦ differentiableOn_iteratedDeriv_of_isOpen hVo (hG k) n) hVo

private lemma iteratedDeriv_pow_sub_const_self (n : ℕ) (z₀ : ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ (z - z₀) ^ n) z₀ = (Nat.factorial n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun z : ℂ ↦ (z - z₀) ^ (n + 1)) =ᶠ[𝓝 z₀]
        (((n + 1 : ℕ) : ℂ) • fun w : ℂ ↦ (w - z₀) ^ n) :=
      Eventually.of_forall fun w ↦ by
        have h1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ (n + 1))
            (((n + 1 : ℕ) : ℂ) * (w - z₀) ^ n * 1) w :=
          HasDerivAt.fun_pow ((hasDerivAt_id w).sub_const z₀) (n + 1)
        simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using h1.deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_const_smul_field, ih,
      smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]

private lemma iteratedDeriv_of_cofactor {f g : ℂ → ℂ} {z₀ : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hg : AnalyticAt ℂ g z₀)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) :
    iteratedDeriv (ν + 1) f z₀ = (Nat.factorial (ν + 1) : ℂ) * g z₀ := by
  let rem : ℂ → ℂ := fun z ↦ (z - z₀) ^ (ν + 2) * dslope g z₀ z
  have hfg' : f =ᶠ[𝓝 z₀] fun z ↦ z + g z₀ * (z - z₀) ^ (ν + 1) + rem z := by
    filter_upwards [hfg] with z (hz : f z - z = (z - z₀) ^ (ν + 1) * g z)
    have hg_sub : g z = g z₀ + (z - z₀) * dslope g z₀ z := by
      have h := sub_smul_dslope g z₀ z; rw [smul_eq_mul] at h; linear_combination -h
    dsimp only [rem]; rw [eq_add_of_sub_eq' hz, hg_sub]; ring
  rw [hfg'.iteratedDeriv_eq]
  have hrem_an : AnalyticAt ℂ rem z₀ := by dsimp only [rem]; fun_prop
  have hrem_ord : ((ν + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt rem z₀ :=
    (natCast_le_analyticOrderAt hrem_an).mpr
      ⟨dslope g z₀, hg.dslope z₀, Eventually.of_forall fun _ ↦ by simp [rem]⟩
  have hrem_zero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hrem_an).mp
    hrem_ord (ν + 1) (by omega)
  have hpoly_an : AnalyticAt ℂ (fun z ↦ z + g z₀ * (z - z₀) ^ (ν + 1)) z₀ := by fun_prop
  have hterm_an : AnalyticAt ℂ (fun z ↦ g z₀ * (z - z₀) ^ (ν + 1)) z₀ := by fun_prop
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) z₀ := analyticAt_id
  rw [iteratedDeriv_fun_add hpoly_an.contDiffAt hrem_an.contDiffAt, hrem_zero, add_zero,
    iteratedDeriv_fun_add hid_an.contDiffAt hterm_an.contDiffAt]
  have hid_zero : iteratedDeriv (ν + 1) (fun z : ℂ ↦ z) z₀ = 0 := by
    change iteratedDeriv (ν + 1) id z₀ = 0; rw [iteratedDeriv_id]; simp [show ν ≠ 0 by omega]
  have hpow_eq : (fun z : ℂ ↦ g z₀ * (z - z₀) ^ (ν + 1)) =
      g z₀ • fun z : ℂ ↦ (z - z₀) ^ (ν + 1) := rfl
  rw [hid_zero, zero_add, hpow_eq, iteratedDeriv_const_smul_field,
    iteratedDeriv_pow_sub_const_self, smul_eq_mul, mul_comm]

/-- **Parabolic periodic points and the Julia set**: for an entire map $f \colon \mathbb{C} \to
\mathbb{C}$ and a parabolic $p$-periodic point $z_0$ of $f$, $z_0 \in \mathcal{J}(f)$ if and only
if $f^{[m]} \ne \mathrm{id}$ for every integer $m \ge 1$. -/
theorem IsParabolicPeriodicPt.mem_juliaSet_iff {f : ℂ → ℂ} {p : ℕ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hz : IsParabolicPeriodicPt f p z₀) :
    z₀ ∈ juliaSet f ↔ ∀ m : ℕ, 1 ≤ m → f^[m] ≠ id := by
  constructor
  · intro hzJ m hm heq
    have hm_pos : 0 < m := hm
    have hiter_mod : ∀ n : ℕ, f^[n] = f^[n % m] := fun n ↦ by
      conv_lhs => rw [(Nat.div_add_mod n m).symm]
      rw [iterate_add, iterate_mul, heq, iterate_id, Function.id_comp]
    have hfatou : (univ : Set ℂ) ⊆ fatouSet f := by
      refine subset_fatouSet_of_isLocallyBoundedOn hf isOpen_univ ?_
      rw [TauCeti.isLocallyBoundedOn_def]; intro K _ hK
      choose C hC using fun r : Fin m ↦
        (hK.image (continuous_norm.comp (hf.iterate r.val).continuous)).bddAbove
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      refine ⟨Finset.sup' Finset.univ Finset.univ_nonempty C, fun n z hzK ↦ ?_⟩
      rw [hiter_mod n]; let r : Fin m := ⟨n % m, Nat.mod_lt n hm_pos⟩
      exact (hC r (mem_image_of_mem _ hzK)).trans (Finset.le_sup' C (Finset.mem_univ r))
    exact (Dynamics.mem_juliaSet_iff.mp hzJ) (hfatou (mem_univ z₀))
  · intro hne_id
    rw [Dynamics.mem_juliaSet_iff, mem_fatouSet_iff, isExtendedNormalAt_iff]
    rintro ⟨V, hVo, _, hz₀V, hVext⟩
    obtain ⟨hp, hfix_p, _, q, hq, hpow⟩ := hz
    let m₀ : ℕ := p * q
    let g : ℂ → ℂ := f^[m₀]
    have hg_diff : Differentiable ℂ g := hf.iterate m₀
    have hg_eq : g = (f^[p])^[q] := iterate_mul f p q
    have hg_fix : IsFixedPt g z₀ := hg_eq ▸ hfix_p.iterate q
    have hg_deriv : deriv g z₀ = 1 := by
      rw [hg_eq, deriv_iterate_of_isFixedPt (hf.iterate p z₀) hfix_p q, hpow]
    have hsub_all_an : ∀ z : ℂ, AnalyticAt ℂ (fun w ↦ g w - w) z := fun z ↦
      (hg_diff.analyticAt z).fun_sub analyticAt_id
    have hord_ne_top : analyticOrderAt (fun w ↦ g w - w) z₀ ≠ ⊤ := fun htop ↦
      hne_id m₀ (Nat.mul_pos hp hq) (funext fun w ↦ sub_eq_zero.mp (congrFun
        ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z₀ hsub_all_an).mp htop) w))
    have hord_ge2 : (2 : ℕ∞) ≤ analyticOrderAt (fun w ↦ g w - w) z₀ := by
      change ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ g w - w) z₀
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hsub_all_an z₀)]
      intro i hi; interval_cases i
      · simp [hg_fix.eq]
      · rw [iteratedDeriv_one]
        exact (((hg_diff z₀).hasDerivAt.sub (hasDerivAt_id z₀)).deriv).trans
          (by rw [hg_deriv, sub_self])
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
    rw [← hr] at hord_ge2
    have hr2 : 2 ≤ r := by exact_mod_cast hord_ge2
    let ν : ℕ := r - 1
    have hν : 1 ≤ ν := by omega
    have hg_petal : HasParabolicPetalNumber g z₀ ν :=
      ⟨⟨hg_diff.analyticAt z₀, hg_fix, hg_deriv⟩, hν, by rw [← hr, show r = ν + 1 by omega]⟩
    obtain ⟨_, c, hc_an, hc0, hgc⟩ :=
      hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp hg_petal
    obtain ⟨φ, hφ, ⟨h, _, hh_conv⟩ | hesc⟩ :=
      isExtendedNormalOn_iff.mp hVext (fun k : ℕ ↦ g^[k + 1]) fun k ↦
        ⟨m₀ * (k + 1), iterate_mul f m₀ (k + 1)⟩
    · have hg_subseq : ∀ k : ℕ, DifferentiableOn ℂ (g^[φ k + 1]) V :=
        fun k ↦ (hg_diff.iterate (φ k + 1)).differentiableOn
      have hd_conv := (tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hVo
        hg_subseq hh_conv (ν + 1)).tendsto_at hz₀V
      have hd_val : ∀ k : ℕ, iteratedDeriv (ν + 1) (g^[φ k + 1]) z₀ =
          (Nat.factorial (ν + 1) : ℂ) * ((φ k + 1 : ℕ) : ℂ) * c z₀ := fun k ↦ by
        obtain ⟨gk, hgk_an, hgk_val, hfgk⟩ :=
          hg_petal.iterate_cofactor hc_an rfl hgc (Nat.succ_pos (φ k))
        rw [iteratedDeriv_of_cofactor hν hgk_an hfgk, hgk_val, mul_assoc]
      have hconst_pos : 0 < (Nat.factorial (ν + 1) : ℝ) * ‖c z₀‖ :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (norm_pos_iff.mpr hc0)
      have heq_norm : (fun k : ℕ ↦ ‖iteratedDeriv (ν + 1) (g^[φ k + 1]) z₀‖) =
          fun k : ℕ ↦ ((Nat.factorial (ν + 1) : ℝ) * ‖c z₀‖) * ((φ k + 1 : ℕ) : ℝ) := by
        funext k
        rw [hd_val k, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]; ring
      have hnorm_top :
          Tendsto (fun k : ℕ ↦ ‖iteratedDeriv (ν + 1) (g^[φ k + 1]) z₀‖) atTop atTop := by
        rw [heq_norm]
        exact Tendsto.const_mul_atTop hconst_pos
          (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
      exact not_tendsto_nhds_of_tendsto_atTop hnorm_top _ hd_conv.norm
    · obtain ⟨k, hk⟩ := (tendstoLocallyUniformlyCoboundedOn_iff.mp hesc {z₀}
        (singleton_subset_iff.mpr hz₀V) isCompact_singleton (‖z₀‖ + 1)).exists
      have hle : ‖z₀‖ + 1 ≤ ‖g^[φ k + 1] z₀‖ := hk z₀ (mem_singleton z₀)
      rw [(hg_fix.iterate (φ k + 1)).eq] at hle; linarith

/-- Origin $0 \in \mathbb{C}$ is a parabolic fixed point of the quarter-turn rotation
$z \mapsto \mathrm{i} z$ that belongs to the Fatou set $\mathcal{F}(z \mapsto \mathrm{i} z)$. -/
theorem isParabolicFixedPt_mul_I_zero_and_mem_fatouSet :
    IsParabolicFixedPt (fun z : ℂ ↦ I * z) 0 ∧ (0 : ℂ) ∈ fatouSet (fun z : ℂ ↦ I * z) := by
  refine ⟨isParabolicFixedPt_mul_I_zero, ?_⟩
  by_contra hnot
  have hpara : IsParabolicPeriodicPt (fun z : ℂ ↦ I * z) 1 0 :=
    isParabolicPeriodicPt_one_iff.mpr isParabolicFixedPt_mul_I_zero
  refine (hpara.mem_juliaSet_iff (differentiable_id.const_mul I)).mp
    (mem_juliaSet_iff.mpr hnot) 4 (by omega) ?_
  funext z; simp only [iterate_succ_apply', iterate_zero_apply, id_eq]
  calc I * (I * (I * (I * z))) = I ^ 4 * z := by ring
    _ = z := by rw [Complex.I_pow_four, one_mul]

end JuliaDichotomy

end Dynamics

namespace Polynomial

/-- For every complex polynomial $P \in \mathbb{C}[X]$ of degree $\deg P \ge 2$, every parabolic
periodic point of $P$ belongs to the Julia set $\mathcal{J}(P)$. -/
theorem mem_juliaSet_of_isParabolicPeriodicPt {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    {p : ℕ} {z₀ : ℂ} (hz : Dynamics.IsParabolicPeriodicPt P.eval p z₀) :
    z₀ ∈ Dynamics.juliaSet P.eval := by
  refine (hz.mem_juliaSet_iff P.differentiable).mpr fun m hm heq ↦ ?_
  have hcomp_eval : ∀ (k : ℕ) (z : ℂ), (P.comp^[k] X).eval z = (P.eval^[k]) z := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', eval_comp, Function.iterate_succ_apply', ← ih z]
  have hdeg_iter : ∀ k : ℕ, (P.comp^[k] X).natDegree = P.natDegree ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', natDegree_comp, ih, pow_succ']
  have hpoly_eq : P.comp^[m] X = X := Polynomial.funext fun z ↦ by
    rw [hcomp_eval m z, heq, id_eq, eval_X]
  have hdeg_eq : P.natDegree ^ m = 1 := by
    have h := congrArg natDegree hpoly_eq; rwa [hdeg_iter m, natDegree_X] at h
  have hge2 := (Nat.pow_le_pow_right (by omega) hm).trans (Nat.pow_le_pow_left hd m)
  omega

end Polynomial

namespace Dynamics

section HalfPlaneFatouCoordinate

private lemma summable_halfPlane_series {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ) / 2) ^ (-(1 + ε / 2)) := by
  have hp : 1 < 1 + ε / 2 := by linarith
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 + ε / 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)).congr fun n ↦ by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hsum.mul_left ((2 : ℝ) ^ (1 + ε / 2)))
  have hp2 : 0 < ((n : ℝ) + 1) / 2 := by positivity
  calc ((1 : ℝ) + (n : ℝ) / 2) ^ (-(1 + ε / 2))
      ≤ ((((n : ℝ) + 1) / 2) ^ (1 + ε / 2))⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hp2 _)
          (Real.rpow_le_rpow hp2.le (by linarith) (by positivity))
    _ = (2 : ℝ) ^ (1 + ε / 2) * ((n : ℝ) + 1) ^ (-(1 + ε / 2)) := by
        rw [Real.div_rpow (by positivity) zero_le_two, inv_div, div_eq_mul_inv,
          Real.rpow_neg (by positivity)]

private lemma norm_deriv_error_le {R₀ M ε : ℝ} (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hε : 0 < ε)
    {E : ℂ → ℂ} (hE_diff : DifferentiableOn ℂ E {W : ℂ | R₀ < W.re})
    (hE_bound : ∀ W : ℂ, R₀ < W.re → ‖E W‖ ≤ M * W.re ^ (-ε)) {W : ℂ} (hW : 2 * R₀ < W.re) :
    ‖deriv E W‖ ≤ (4 * (2 : ℝ) ^ ε * M) * W.re ^ (-(1 + ε)) := by
  have hW_pos : 0 < W.re := by linarith
  let r : ℝ := W.re / 4
  have hr : 0 < r := by positivity
  have hre_sub : ∀ ζ ∈ closedBall W r, W.re - r ≤ ζ.re := fun ζ hζ ↦ by
    have habs : |ζ.re - W.re| ≤ r := by
      simpa only [Complex.sub_re] using
        (Complex.abs_re_le_norm (ζ - W)).trans (mem_closedBall_iff_norm.mp hζ)
    linarith [(abs_le.mp habs).1]
  have hsub : closedBall W r ⊆ {ζ : ℂ | R₀ < ζ.re} := fun ζ hζ ↦ by
    have h1 := hre_sub ζ hζ; simp only [mem_ofPred_eq, r] at h1 ⊢; linarith
  have hsphere : ∀ ζ ∈ sphere W r, ‖E ζ‖ ≤ (2 : ℝ) ^ ε * M * W.re ^ (-ε) := fun ζ hζ ↦ by
    have hζ_cb : ζ ∈ closedBall W r := sphere_subset_closedBall hζ
    have hζ_ge : W.re / 2 ≤ ζ.re := by have h1 := hre_sub ζ hζ_cb; dsimp only [r] at h1; linarith
    have hhalf_pos : 0 < W.re / 2 := by positivity
    calc ‖E ζ‖ ≤ M * (W.re / 2) ^ (-ε) := (hE_bound ζ (hsub hζ_cb)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hhalf_pos hζ_ge (neg_nonpos.mpr hε.le)) hM)
      _ = (2 : ℝ) ^ ε * M * W.re ^ (-ε) := by
          rw [Real.rpow_neg hhalf_pos.le, Real.div_rpow hW_pos.le zero_le_two,
            inv_div, Real.rpow_neg hW_pos.le]; ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hE_diff.mono hsub).mono closure_ball_subset_closedBall).diffContOnCl hsphere
  calc ‖deriv E W‖ ≤ ((2 : ℝ) ^ ε * M * W.re ^ (-ε)) / r := hcauchy
    _ = (4 * (2 : ℝ) ^ ε * M) * (W.re ^ (-ε) * W.re ^ (-1 : ℝ)) := by
        simp only [r, Real.rpow_neg_one]; field_simp [hW_pos.ne']
    _ = (4 * (2 : ℝ) ^ ε * M) * W.re ^ (-(1 + ε)) := by
        rw [← Real.rpow_add hW_pos]; congr 2; ring

private lemma isOpen_rightHalfPlane (R : ℝ) : IsOpen {W : ℂ | R < W.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma exists_halfPlane_abel_coord_of_lip {R₀ R M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hR_gt_R₀ : R₀ < R) (hR_pos : 0 < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {W : ℂ | R₀ < W.re})
    (hbound : ∀ W : ℂ, R₀ < W.re → ‖F W - W - 1‖ ≤ M * W.re ^ (-ε))
    (hF_maps : MapsTo F {W : ℂ | R < W.re} {W : ℂ | R < W.re})
    (hiter_re : ∀ (n : ℕ), ∀ W ∈ {W : ℂ | R < W.re}, W.re + (n : ℝ) / 2 ≤ (F^[n] W).re)
    {c : ℕ → ℝ} (hc_nonneg : ∀ n : ℕ, 0 ≤ c n) (hc_sum : Summable c)
    (hc_tsum : ∑' n : ℕ, c n ≤ 1 / 2)
    (hterm_lip : ∀ (n : ℕ), ∀ W₁ ∈ {W : ℂ | R < W.re}, ∀ W₂ ∈ {W : ℂ | R < W.re},
      ‖(F (F^[n] W₁) - F^[n] W₁ - 1) - (F (F^[n] W₂) - F^[n] W₂ - 1)‖ ≤ c n * ‖W₁ - W₂‖) :
    ∃ Φ : ℂ → ℂ, IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re} ∧
      (∀ W₁ ∈ {W : ℂ | R < W.re}, ∀ W₂ ∈ {W : ℂ | R < W.re},
        ‖(Φ W₁ - Φ W₂) - (W₁ - W₂)‖ ≤ (1 / 2 : ℝ) * ‖W₁ - W₂‖) ∧
      ∀ W ∈ {W : ℂ | R < W.re}, ‖deriv Φ W - 1‖ ≤ 1 / 2 := by
  let E : ℂ → ℂ := fun W ↦ F W - W - 1
  have hE_diff : DifferentiableOn ℂ E {W : ℂ | R₀ < W.re} :=
    (hF.sub differentiableOn_id).sub_const 1
  have hF_eq : ∀ W : ℂ, F W = W + 1 + E W := fun W ↦ by simp [E]
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hHR_open : IsOpen HR := isOpen_rightHalfPlane R
  let W₀ : ℂ := (R + 1 : ℝ)
  have hW₀_mem : W₀ ∈ HR := by simp [HR, W₀]
  let u : ℕ → ℂ → ℂ := fun n W ↦ E (F^[n] W) - E (F^[n] W₀)
  let Φ : ℂ → ℂ := fun W ↦ (W - W₀) + ∑' n : ℕ, u n W
  have hiter_diff : ∀ n : ℕ, DifferentiableOn ℂ (F^[n]) HR := fun n ↦ by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [iterate_succ']
      exact (hF.mono fun ζ hζ ↦ hR_gt_R₀.trans hζ).comp ih (hF_maps.iterate n)
  have hu_diff : ∀ n : ℕ, DifferentiableOn ℂ (u n) HR := fun n ↦
    ((hE_diff.mono fun ζ hζ ↦ hR_gt_R₀.trans hζ).comp
      (hiter_diff n) (hF_maps.iterate n)).sub_const _
  have hΦ_diff : DifferentiableOn ℂ Φ HR :=
    (differentiableOn_id.sub_const W₀).add fun z hz ↦ by
      obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.mp hHR_open z hz
      refine (Complex.differentiableOn_tsum_of_summable_norm (hc_sum.mul_right (‖z - W₀‖ + ρ))
        (fun n ↦ (hu_diff n).mono hball_sub) isOpen_ball fun n W hW ↦ ?_)
        |>.differentiableAt (ball_mem_nhds z hρ) |>.differentiableWithinAt
      have htri := norm_add_le (W - z) (z - W₀); rw [sub_add_sub_cancel] at htri
      exact (hterm_lip n W (hball_sub hW) W₀ hW₀_mem).trans
        (mul_le_mul_of_nonneg_left (by linarith [mem_ball_iff_norm.mp hW]) (hc_nonneg n))
  have hu_summable : ∀ W ∈ HR, Summable fun n : ℕ ↦ u n W := fun W hW ↦
    Summable.of_norm_bounded (hc_sum.mul_right ‖W - W₀‖) fun n ↦ hterm_lip n W hW W₀ hW₀_mem
  have hΦ_bilip : ∀ W₁ ∈ HR, ∀ W₂ ∈ HR,
      ‖(Φ W₁ - Φ W₂) - (W₁ - W₂)‖ ≤ (1 / 2 : ℝ) * ‖W₁ - W₂‖ := fun W₁ hW₁ W₂ hW₂ ↦ by
    have hdiff_eq : (Φ W₁ - Φ W₂) - (W₁ - W₂) = ∑' n : ℕ, (u n W₁ - u n W₂) := by
      dsimp only [Φ]; rw [(hu_summable W₁ hW₁).tsum_sub (hu_summable W₂ hW₂)]; ring
    have hun_sub : ∀ n : ℕ, u n W₁ - u n W₂ = E (F^[n] W₁) - E (F^[n] W₂) :=
      fun n ↦ by dsimp only [u]; ring
    have hsum_sub : Summable fun n : ℕ ↦ ‖u n W₁ - u n W₂‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [hun_sub]; exact hterm_lip n W₁ hW₁ W₂ hW₂) (hc_sum.mul_right ‖W₁ - W₂‖)
    rw [hdiff_eq]
    calc ‖∑' n : ℕ, (u n W₁ - u n W₂)‖ ≤ ∑' n : ℕ, ‖u n W₁ - u n W₂‖ :=
          norm_tsum_le_tsum_norm hsum_sub
      _ ≤ ∑' n : ℕ, c n * ‖W₁ - W₂‖ :=
          Summable.tsum_le_tsum (fun n ↦ by rw [hun_sub]; exact hterm_lip n W₁ hW₁ W₂ hW₂)
            hsum_sub (hc_sum.mul_right ‖W₁ - W₂‖)
      _ ≤ (1 / 2 : ℝ) * ‖W₁ - W₂‖ := by
          rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hc_tsum (norm_nonneg _)
  have hΦ_inj : InjOn Φ HR := fun W₁ hW₁ W₂ hW₂ heq ↦ by
    have hle := hΦ_bilip W₁ hW₁ W₂ hW₂; rw [heq, sub_self, zero_sub, norm_neg] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (W₁ - W₂)]))
  have hΦ_deriv_le : ∀ W ∈ HR, ‖deriv Φ W - 1‖ ≤ 1 / 2 := fun W hW ↦ by
    have hds : deriv (fun ζ ↦ Φ ζ - ζ) W = deriv Φ W - 1 :=
      (((hΦ_diff.differentiableAt (hHR_open.mem_nhds hW)).hasDerivAt).sub (hasDerivAt_id W)).deriv
    rw [← hds]
    refine norm_deriv_le_of_lip' (by norm_num) ?_
    filter_upwards [hHR_open.mem_nhds hW] with ζ hζ
    simpa only [show (Φ ζ - ζ) - (Φ W - W) = (Φ ζ - Φ W) - (ζ - W) by ring]
      using hΦ_bilip ζ hζ W hW
  have hΦ_abel : ∀ W ∈ HR, Φ (F W) = Φ W + 1 := fun W hW ↦ by
    let Φ_seq : ℕ → ℂ → ℂ := fun n ζ ↦ F^[n] ζ - F^[n] W₀
    have htel : ∀ (N : ℕ) (ζ : ℂ), (ζ - W₀) + ∑ n ∈ Finset.range N, u n ζ = Φ_seq N ζ :=
      fun N ζ ↦ by
        induction N with
        | zero => simp [Φ_seq]
        | succ N ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp only [Φ_seq, u]
          rw [iterate_succ_apply', iterate_succ_apply', hF_eq (F^[N] ζ), hF_eq (F^[N] W₀)]; ring
    have htend_Φ : ∀ ζ ∈ HR, Tendsto (fun N : ℕ ↦ Φ_seq N ζ) atTop (𝓝 (Φ ζ)) :=
      fun ζ hζ ↦ ((hu_summable ζ hζ).hasSum.tendsto_sum_nat.const_add (ζ - W₀)).congr
        fun N ↦ htel N ζ
    have htend_EW₀ : Tendsto (fun N : ℕ ↦ E (F^[N] W₀)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle_N : ∀ N : ℕ, ‖E (F^[N] W₀)‖ ≤ M * (R + (N : ℝ) / 2) ^ (-ε) := fun N ↦ by
        have hre_N : R + (N : ℝ) / 2 ≤ (F^[N] W₀).re := by
          have h := hiter_re N W₀ hW₀_mem; have hW₀_re : W₀.re = R + 1 := by simp [W₀]
          linarith
        exact (hbound (F^[N] W₀) (by linarith [Nat.cast_nonneg (α := ℝ) N])).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hre_N (neg_nonpos.mpr hε.le)) hM)
      have htend_rpow : Tendsto (fun N : ℕ ↦ (R + (N : ℝ) / 2) ^ (-ε)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hε).comp (tendsto_atTop_add_const_left atTop R
          (Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle_N
        (by simpa only [mul_zero] using htend_rpow.const_mul M)
    have hrhs_lim : Tendsto (fun N : ℕ ↦ Φ_seq (N + 1) W + 1 + E (F^[N] W₀)) atTop
        (𝓝 (Φ W + 1)) := by
      simpa only [add_zero] using
        (((tendsto_add_atTop_iff_nat 1).mpr (htend_Φ W hW)).add_const 1).add htend_EW₀
    exact tendsto_nhds_unique (htend_Φ (F W) (hF_maps hW)) (hrhs_lim.congr fun N ↦ by
      dsimp only [Φ_seq]
      rw [← iterate_succ_apply, iterate_succ_apply' F N W₀, hF_eq (F^[N] W₀)]; ring)
  exact ⟨Φ, ⟨hHR_open, hΦ_diff.analyticOnNhd hHR_open, hΦ_inj, hF_maps, hΦ_abel⟩,
    hΦ_bilip, hΦ_deriv_le⟩

/-- **Abel–Fatou coordinate on open right half-planes**: if $F \colon \mathbb{C} \to \mathbb{C}$
is complex differentiable on $H_{R_0} = \{W \mid \mathrm{Re}(W) > R_0\}$ ($R_0 > 0$) and
$\lVert F(W) - W - 1 \rVert \le M (\mathrm{Re}(W))^{-\varepsilon}$ on $H_{R_0}$ ($M \ge 0$,
$\varepsilon > 0$), then there exist $R > R_0$ and an Abel–Fatou coordinate $\Phi$ for $F$ on
$H_R$ satisfying $\lVert (\Phi(W_1) - \Phi(W_2)) - (W_1 - W_2) \rVert \le \frac{1}{2} \lVert W_1 -
W_2 \rVert$ and $\lVert \Phi'(W) - 1 \rVert \le \frac{1}{2}$ on $H_R$. -/
theorem exists_isAbelFatouCoordOn_halfPlane {R₀ M ε : ℝ} (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hε : 0 < ε) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {W : ℂ | R₀ < W.re})
    (hbound : ∀ W : ℂ, R₀ < W.re → ‖F W - W - 1‖ ≤ M * W.re ^ (-ε)) :
    ∃ (R : ℝ) (Φ : ℂ → ℂ), R₀ < R ∧ IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re} ∧
      (∀ W₁ ∈ {W : ℂ | R < W.re}, ∀ W₂ ∈ {W : ℂ | R < W.re},
        ‖(Φ W₁ - Φ W₂) - (W₁ - W₂)‖ ≤ (1 / 2 : ℝ) * ‖W₁ - W₂‖) ∧
      ∀ W ∈ {W : ℂ | R < W.re}, ‖deriv Φ W - 1‖ ≤ 1 / 2 := by
  let E : ℂ → ℂ := fun W ↦ F W - W - 1
  have hE_diff : DifferentiableOn ℂ E {W : ℂ | R₀ < W.re} :=
    (hF.sub differentiableOn_id).sub_const 1
  have hF_eq : ∀ W : ℂ, F W = W + 1 + E W := fun W ↦ by simp [E]
  let C₁ : ℝ := 4 * (2 : ℝ) ^ ε * M
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hsum_base := summable_halfPlane_series hε
  let S₀ : ℝ := ∑' n : ℕ, ((1 : ℝ) + (n : ℝ) / 2) ^ (-(1 + ε / 2))
  have htend1 : Tendsto (fun R : ℝ ↦ M * R ^ (-ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hε).const_mul M
  have h0_S : Tendsto (fun R : ℝ ↦ C₁ * R ^ (-(ε / 2)) * S₀) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_rpow_neg_atTop (half_pos hε)).const_mul C₁).mul_const S₀
  have htend2 : Tendsto (fun R : ℝ ↦ (C₁ * R ^ (-(ε / 2)) * S₀) *
      Real.exp (C₁ * R ^ (-(ε / 2)) * S₀)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.exp_zero, mul_one, zero_mul] using
      h0_S.mul ((Real.continuous_exp.tendsto 0).comp h0_S)
  obtain ⟨R, hR_max, hMR, hSR⟩ := ((eventually_gt_atTop (max (2 * R₀) 1)).and
    (((tendsto_order.mp htend1).2 (1 / 2) (by norm_num)).and
      ((tendsto_order.mp htend2).2 (1 / 2) (by norm_num)))).exists
  have hR_gt_2R₀ : 2 * R₀ < R := (le_max_left _ _).trans_lt hR_max
  have hR_gt_1 : 1 < R := (le_max_right _ _).trans_lt hR_max
  have hR_gt_R₀ : R₀ < R := by linarith
  have hR_pos : 0 < R := by linarith
  let S : ℝ := C₁ * R ^ (-(ε / 2)) * S₀
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hF_re : ∀ W ∈ HR, W.re + 1 / 2 ≤ (F W).re := fun W hW ↦ by
    have hE_le : ‖E W‖ ≤ 1 / 2 := (hbound W (hR_gt_R₀.trans hW)).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR_pos (le_of_lt hW) (neg_nonpos.mpr hε.le)) hM).trans hMR.le)
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (E W)).trans hE_le)).1
    have hre : (F W).re = W.re + 1 + (E W).re := by rw [hF_eq W]; simp
    linarith
  have hF_maps : MapsTo F HR HR := fun W hW ↦ by
    change R < (F W).re; linarith [show R < W.re from hW, hF_re W hW]
  have hiter_re : ∀ (n : ℕ), ∀ W ∈ HR, W.re + (n : ℝ) / 2 ≤ (F^[n] W).re := fun n ↦ by
    induction n with
    | zero => intro W _; simp
    | succ n ih =>
      intro W hW; rw [iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      linarith [ih W hW, hF_re (F^[n] W) (hF_maps.iterate n hW)]
  let δ : ℕ → ℝ := fun n ↦ C₁ * (R + (n : ℝ) / 2) ^ (-(1 + ε))
  have hδ_nonneg : ∀ n : ℕ, 0 ≤ δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ C₁ * R ^ (-(ε / 2)) * ((1 : ℝ) + (n : ℝ) / 2) ^ (-(1 + ε / 2)) :=
    fun n ↦ by
      have hRn_pos : 0 < R + (n : ℝ) / 2 := by positivity
      have h1n_pos : 0 < (1 : ℝ) + (n : ℝ) / 2 := by positivity
      have hpow_ge : R ^ (ε / 2) * ((1 : ℝ) + (n : ℝ) / 2) ^ (1 + ε / 2) ≤
          (R + (n : ℝ) / 2) ^ (1 + ε) := by
        calc R ^ (ε / 2) * ((1 : ℝ) + (n : ℝ) / 2) ^ (1 + ε / 2)
            ≤ (R + (n : ℝ) / 2) ^ (ε / 2) * (R + (n : ℝ) / 2) ^ (1 + ε / 2) :=
              mul_le_mul (Real.rpow_le_rpow hR_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                (by positivity)) (Real.rpow_le_rpow h1n_pos.le (by linarith) (by positivity))
                (by positivity) (by positivity)
          _ = (R + (n : ℝ) / 2) ^ (1 + ε) := by rw [← Real.rpow_add hRn_pos]; congr 1; ring
      have hinv_le : (R + (n : ℝ) / 2) ^ (-(1 + ε)) ≤
          R ^ (-(ε / 2)) * ((1 : ℝ) + (n : ℝ) / 2) ^ (-(1 + ε / 2)) := by
        rw [Real.rpow_neg hRn_pos.le, Real.rpow_neg hR_pos.le, Real.rpow_neg h1n_pos.le, ← mul_inv]
        exact inv_anti₀ (by positivity) hpow_ge
      simpa only [δ, mul_assoc] using mul_le_mul_of_nonneg_left hinv_le hC₁_nonneg
  have hδ_summable : Summable δ :=
    Summable.of_nonneg_of_le hδ_nonneg hδ_le (hsum_base.mul_left _)
  have hδ_tsum_le : ∑' n : ℕ, δ n ≤ S :=
    (Summable.tsum_le_tsum hδ_le hδ_summable (hsum_base.mul_left _)).trans_eq tsum_mul_left
  have hE_lip : ∀ (n : ℕ), ∀ W₁ ∈ HR, ∀ W₂ ∈ HR,
      ‖E (F^[n] W₁) - E (F^[n] W₂)‖ ≤ δ n * ‖F^[n] W₁ - F^[n] W₂‖ := fun n W₁ hW₁ W₂ hW₂ ↦ by
    let Hn : Set ℂ := {ζ : ℂ | R + (n : ℝ) / 2 < ζ.re}
    have hEd_Hn : ∀ ζ ∈ Hn, DifferentiableAt ℂ E ζ := fun ζ hζ ↦
      (hE_diff.mono fun w hw ↦ by
        simp only [mem_ofPred_eq] at hw ⊢; linarith [Nat.cast_nonneg (α := ℝ) n])
        |>.differentiableAt ((isOpen_rightHalfPlane _).mem_nhds hζ)
    have hEd_bound : ∀ ζ ∈ Hn, ‖deriv E ζ‖ ≤ δ n := fun ζ (hζ : R + (n : ℝ) / 2 < ζ.re) ↦
      (norm_deriv_error_le hR₀ hM hε hE_diff hbound
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hζ.le (neg_nonpos.mpr (by positivity)))
          hC₁_nonneg)
    exact (convex_halfSpace_re_gt (R + (n : ℝ) / 2)).norm_image_sub_le_of_norm_deriv_le
      hEd_Hn hEd_bound
      (show R + (n : ℝ) / 2 < _ by linarith [show R < W₂.re from hW₂, hiter_re n W₂ hW₂])
      (show R + (n : ℝ) / 2 < _ by linarith [show R < W₁.re from hW₁, hiter_re n W₁ hW₁])
  have hterm_lip : ∀ (n : ℕ), ∀ W₁ ∈ HR, ∀ W₂ ∈ HR,
      ‖E (F^[n] W₁) - E (F^[n] W₂)‖ ≤ (δ n * Real.exp S) * ‖W₁ - W₂‖ := fun n W₁ hW₁ W₂ hW₂ ↦ by
    have hprod_le : ‖F^[n] W₁ - F^[n] W₂‖ ≤ (∏ k ∈ Finset.range n, (1 + δ k)) * ‖W₁ - W₂‖ := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', iterate_succ_apply', Finset.prod_range_succ,
          mul_comm _ (1 + δ k), mul_assoc]
        have hdecomp : F (F^[k] W₁) - F (F^[k] W₂) =
            (F^[k] W₁ - F^[k] W₂) + (E (F^[k] W₁) - E (F^[k] W₂)) := by
          rw [hF_eq (F^[k] W₁), hF_eq (F^[k] W₂)]; ring
        have hstep : ‖F (F^[k] W₁) - F (F^[k] W₂)‖ ≤ (1 + δ k) * ‖F^[k] W₁ - F^[k] W₂‖ := by
          rw [hdecomp]
          linarith [norm_add_le (F^[k] W₁ - F^[k] W₂) (E (F^[k] W₁) - E (F^[k] W₂)),
            hE_lip k W₁ hW₁ W₂ hW₂]
        exact hstep.trans (mul_le_mul_of_nonneg_left ih (by linarith [hδ_nonneg k]))
    have hp : ∏ k ∈ Finset.range n, (1 + δ k) ≤ ∏ k ∈ Finset.range n, Real.exp (δ k) := by
      clear hprod_le; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (by linarith [Real.add_one_le_exp (δ k)]) (by linarith [hδ_nonneg k])
          (Finset.prod_nonneg fun i _ ↦ Real.exp_nonneg (δ i))
    have hexp_le : ∏ k ∈ Finset.range n, (1 + δ k) ≤ Real.exp S :=
      hp.trans ((Real.exp_sum _ _).symm.le.trans (Real.exp_le_exp.mpr
        ((hδ_summable.sum_le_tsum (Finset.range n) fun k _ ↦ hδ_nonneg k).trans hδ_tsum_le)))
    exact (hE_lip n W₁ hW₁ W₂ hW₂).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (hprod_le.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))) (hδ_nonneg n))
  obtain ⟨Φ, hΦ_coord, hΦ_bilip, hΦ_deriv⟩ := exists_halfPlane_abel_coord_of_lip hM hε hR_gt_R₀
    hR_pos hF hbound hF_maps hiter_re (fun n ↦ mul_nonneg (hδ_nonneg n) (Real.exp_nonneg S))
    (hδ_summable.mul_right (Real.exp S)) (by
      rw [tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right hδ_tsum_le (Real.exp_nonneg S)).trans hSR.le) hterm_lip
  exact ⟨R, Φ, hR_gt_R₀, hΦ_coord, hΦ_bilip, hΦ_deriv⟩

end HalfPlaneFatouCoordinate

end Dynamics

end
