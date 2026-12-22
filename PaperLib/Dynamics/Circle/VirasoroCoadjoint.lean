/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Smooth Circle Diffeomorphism Lifts, Witt Lie Algebra, and Virasoro Coadjoint Action

This module develops the group of smooth lifts of orientation-preserving circle diffeomorphisms on
$\mathbb{R} / T\mathbb{Z}$, the Witt Lie algebra of smooth $T$-periodic vector fields, and the
Virasoro coadjoint action and its infinitesimal representation, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.CircleDiffLift`: smooth orientation-preserving circle diffeomorphism lifts
  $f : \mathbb{R} \to \mathbb{R}$ satisfying $f(x + T) = f(x) + T$ and $f'(x) > 0$, with rigid
  translation lifts `Dynamics.CircleDiffLift.translation`, real/circle homeomorphisms
  (`Dynamics.CircleDiffLift.toHomeomorph`, `Dynamics.CircleDiffLift.toAddCircleHomeomorph`),
  and the translation character `Dynamics.CircleDiffLift.translationAddChar`.
- `Dynamics.CircleSmoothVecField`: smooth $T$-periodic vector fields on $\mathbb{R} / T\mathbb{Z}$
  with constant fields `Dynamics.CircleSmoothVecField.const`.
- `Dynamics.wittBracket`: the Witt Lie bracket `[v, w](x) = v(x) w'(x) - v'(x) w(x)`.
- `Dynamics.virasoroCoadjointAction`: the Virasoro coadjoint transformation
  `(f ⋆_c L)(x) = deriv f x ^ 2 * L (f x) + c * schwarzian f x` at Schwarzian coefficient `c`
  (`c = t / 12` for Virasoro central charge `t`).
- `Dynamics.VirasoroPotential`: smooth $T$-periodic Hill potentials at Schwarzian coefficient `c`.
- `Dynamics.virasoroInfCoadjoint`: the infinitesimal Virasoro coadjoint operator
  `2 * deriv v x * L x + v x * deriv L x + c * iteratedDeriv 3 v x`.
- `Dynamics.sinHalfDiffLift`: non-translation witness $x \mapsto x + \frac{1}{2} \sin x$ in
  `Dynamics.CircleDiffLift (2 * Real.pi)`.

## Main results

- `Dynamics.CircleDiffLift.instGroup`, `Dynamics.CircleDiffLift.toAddCircleHomeomorphHom`,
  `Dynamics.CircleDiffLift.deriv_inv_apply`, `Dynamics.CircleDiffLift.iteratedDeriv_periodic`:
  periodicity of all derivatives, composition group structure for $T > 0$, inverse derivative
  formula, and group homomorphism into `AddCircle T ≃ₜ AddCircle T`.
- `Dynamics.deriv_wittBracket`, `Dynamics.iteratedDeriv_three_wittBracket`,
  `Dynamics.wittBracket_leibniz`, `Dynamics.CircleSmoothVecField.instLieRing`,
  `Dynamics.CircleSmoothVecField.instLieAlgebra`: higher derivative formulas, Leibniz identity,
  and real Witt Lie algebra structure on `Dynamics.CircleSmoothVecField T`.
- `Dynamics.contDiff_schwarzian_circleDiffLift`, `Dynamics.periodic_schwarzian_circleDiffLift`,
  `Dynamics.virasoroCoadjointAction_one`, `Dynamics.virasoroCoadjointAction_mul`,
  `Dynamics.VirasoroPotential.instMulAction`: smoothness, periodicity, and right group action of
  `Dynamics.CircleDiffLift T` on `Dynamics.VirasoroPotential T c`.
- `Dynamics.hasDerivAt_virasoroCoadjointAction`, `Dynamics.virasoroInfCoadjoint_comm`,
  `Dynamics.virasoroInfCoadjoint_zero_comm`, `Dynamics.virasoroInfCoadjoint_affine_comm`:
  first-order infinitesimal variation and Virasoro coadjoint Lie commutator identities.
- `Dynamics.schwarzian_sinHalfDiffLift_zero`, `Dynamics.sinHalfDiffLift_ne_translation`,
  `Dynamics.smul_zero_potential_sinHalfDiffLift_ne`: non-translation witness with
  `schwarzian sinHalfDiffLift 0 = -1 / 3` moving the zero potential whenever `c ≠ 0`.

## References

- A. A. Kirillov, *Orbits of the group of diffeomorphisms of a circle and local Lie superalgebras*,
  Funktsional. Anal. i Prilozhen. **15** (1981), no. 2, 75–76 (English transl.: Funct. Anal. Appl.
  **15** (1981), 135–137).
- V. Ovsienko and S. Tabachnikov, *Projective Differential Geometry Old and New: From the
  Schwarzian Derivative to the Cohomology of Diffeomorphism Groups*, Cambridge Tracts in
  Mathematics **165**, Cambridge University Press, 2005.
- B. Khesin and R. Wendt, *The Geometry of Infinite-Dimensional Groups*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) **51**, Springer-Verlag, Berlin, 2009.
- L. Guieu and C. Roger, *L'algèbre et le groupe de Virasoro : aspects géométriques et
  algébriques, généralisations*, Les Publications CRM, Montreal, 2007.
* Matthias Blau, Donald Ray Youmans, *$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic
  Geometry and Virasoro Coadjoint Orbits*, arXiv:2410.01302 (2024) (source licensed under CC BY
  4.0).

## Tags

circle diffeomorphism, Witt Lie algebra, Virasoro coadjoint action, Schwarzian derivative,
Hill potential
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace Dynamics

private lemma contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n g) :=
  iteratedDeriv_eq_iterate (f := g) ▸ hg.iterate_deriv n

private lemma hasDerivAt_of_contDiff_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    HasDerivAt g (deriv g x) x :=
  (hg.differentiable (by decide) x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g x) x := by
  rw [iteratedDeriv_succ]
  exact hasDerivAt_of_contDiff_infty (contDiff_iteratedDeriv_infty hg n) x

private lemma hasDerivAt_deriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_infty hg 1 x

private lemma periodic_iteratedDeriv_of_periodic {T : ℝ} {g : ℝ → ℝ} (hg : Periodic g T) (n : ℕ) :
    Periodic (iteratedDeriv n g) T := by
  intro x
  have hshift := congr_fun (iteratedDeriv_comp_add_const n g T) x
  have hfun : (fun z : ℝ ↦ g (z + T)) = g := funext hg
  rw [hfun] at hshift
  exact hshift.symm

private lemma periodic_deriv_of_periodic {T : ℝ} {g : ℝ → ℝ} (hg : Periodic g T) :
    Periodic (deriv g) T := by
  simpa only [iteratedDeriv_one] using periodic_iteratedDeriv_of_periodic hg 1

section CircleDiffLift

/-- Smooth lift to $\mathbb{R}$ of an orientation-preserving diffeomorphism of the circle
$\mathbb{R} / T\mathbb{Z}$: a $C^\infty$ map $f : \mathbb{R} \to \mathbb{R}$ satisfying
$f(x + T) = f(x) + T$ and $f'(x) > 0$ everywhere on $\mathbb{R}$. -/
structure CircleDiffLift (T : ℝ) where
  /-- Underlying smooth lift $\mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Smoothness of class $C^\infty$ on $\mathbb{R}$. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- Degree-$1$ periodicity $f(x + T) = f(x) + T$. -/
  add_period' : ∀ x : ℝ, toFun (x + T) = toFun x + T
  /-- Strict positivity of the first derivative everywhere on $\mathbb{R}$. -/
  deriv_pos' : ∀ x : ℝ, 0 < deriv toFun x

namespace CircleDiffLift

variable {T : ℝ}

/-- Function-like coercion from `Dynamics.CircleDiffLift T` to $\mathbb{R} \to \mathbb{R}$. -/
instance instFunLike : FunLike (CircleDiffLift T) ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : CircleDiffLift T} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem toFun_eq_coe (f : CircleDiffLift T) : f.toFun = ⇑f := rfl

@[simp, grind =]
theorem coe_mk (f : ℝ → ℝ) (hcd : ContDiff ℝ ∞ f) (hp : ∀ x : ℝ, f (x + T) = f x + T)
    (hd : ∀ x : ℝ, 0 < deriv f x) : ⇑(mk f hcd hp hd) = f := rfl

/-- Every `CircleDiffLift` is smooth of class $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff (f : CircleDiffLift T) : ContDiff ℝ ∞ f := f.contDiff_toFun

/-- Every `CircleDiffLift` is $C^n$ at every point for any $n \le \infty$. -/
@[fun_prop]
theorem contDiffAt (f : CircleDiffLift T) {n : WithTop ℕ∞} (hn : n ≤ ∞) (x : ℝ) :
    ContDiffAt ℝ n f x :=
  (f.contDiff.of_le hn).contDiffAt

/-- Every `CircleDiffLift` is $C^3$ at every point $x \in \mathbb{R}$. -/
@[fun_prop]
theorem contDiffAt_three (f : CircleDiffLift T) (x : ℝ) : ContDiffAt ℝ 3 f x :=
  f.contDiffAt (by decide) x

/-- Every `CircleDiffLift` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous (f : CircleDiffLift T) : Continuous f := f.contDiff.continuous

/-- Every `CircleDiffLift` is differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable (f : CircleDiffLift T) : Differentiable ℝ f :=
  f.contDiff.differentiable (by decide)

/-- Pointwise differentiability of a `CircleDiffLift`. -/
@[fun_prop]
theorem differentiableAt (f : CircleDiffLift T) (x : ℝ) : DifferentiableAt ℝ f x :=
  f.differentiable x

/-- Pointwise `HasDerivAt` witness for a `CircleDiffLift`. -/
theorem hasDerivAt (f : CircleDiffLift T) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (f.differentiableAt x).hasDerivAt

@[simp, grind =]
theorem add_period (f : CircleDiffLift T) (x : ℝ) : f (x + T) = f x + T :=
  f.add_period' x

@[simp, grind =]
theorem sub_period (f : CircleDiffLift T) (x : ℝ) : f (x - T) = f x - T := by
  have h := f.add_period (x - T)
  rw [sub_add_cancel] at h
  linarith

@[simp, grind =]
theorem add_int_mul_period (f : CircleDiffLift T) (x : ℝ) (k : ℤ) :
    f (x + k * T) = f x + k * T :=
  AddCircle.lift_add_int_mul f.add_period x k

/-- Strict positivity of the derivative of a `CircleDiffLift` at every point. -/
theorem deriv_pos (f : CircleDiffLift T) (x : ℝ) : 0 < deriv f x := f.deriv_pos' x

/-- Nonvanishing of the derivative of a `CircleDiffLift` at every point. -/
theorem deriv_ne_zero (f : CircleDiffLift T) (x : ℝ) : deriv f x ≠ 0 := (f.deriv_pos x).ne'

/-- The displacement function $x \mapsto f(x) - x$ of a `CircleDiffLift` is $T$-periodic. -/
theorem periodic_sub_id (f : CircleDiffLift T) : Periodic (fun x : ℝ ↦ f x - x) T :=
  AddCircle.periodic_sub_of_lift f.add_period

/-- The first derivative of a `CircleDiffLift` is $T$-periodic. -/
theorem deriv_periodic (f : CircleDiffLift T) : Periodic (deriv f) T := by
  intro x
  have hfun : (fun y : ℝ ↦ f (y + T)) = fun y : ℝ ↦ f y + T := funext f.add_period
  rw [← deriv_comp_add_const f T x, hfun, deriv_add_const]

@[simp]
theorem deriv_add_period (f : CircleDiffLift T) (x : ℝ) : deriv f (x + T) = deriv f x :=
  f.deriv_periodic x

/-- Every iterated derivative $f^{(n)}$ of order $n \ge 1$ of a `CircleDiffLift` is $T$-periodic. -/
theorem iteratedDeriv_periodic (f : CircleDiffLift T) {n : ℕ} (hn : 1 ≤ n) :
    Periodic (iteratedDeriv n f) T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_succ']
  exact periodic_iteratedDeriv_of_periodic f.deriv_periodic m

/-- Every `CircleDiffLift` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono (f : CircleDiffLift T) : StrictMono f :=
  strictMono_of_deriv_pos f.deriv_pos

/-- Every `CircleDiffLift` is injective on $\mathbb{R}$. -/
theorem injective (f : CircleDiffLift T) : Injective f := f.strictMono.injective

/-- For $T > 0$, every `CircleDiffLift T` is surjective onto $\mathbb{R}$. -/
theorem surjective [Fact (0 < T)] (f : CircleDiffLift T) : Surjective f := by
  intro y
  have hT : 0 < T := Fact.out
  let m : ℤ := ⌊(y - f 0) / T⌋
  let k : ℤ := ⌈(y - f 0) / T⌉
  have hm : (m : ℝ) * T ≤ y - f 0 := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hk : y - f 0 ≤ (k : ℝ) * T := (div_le_iff₀ hT).mp (Int.le_ceil _)
  have hmk : (m : ℝ) * T ≤ (k : ℝ) * T := hm.trans hk
  have hfa : f ((m : ℝ) * T) ≤ y := by
    have h0 := f.add_int_mul_period 0 m
    rw [zero_add] at h0; linarith
  have hfb : y ≤ f ((k : ℝ) * T) := by
    have h0 := f.add_int_mul_period 0 k
    rw [zero_add] at h0; linarith
  exact intermediate_value_Icc hmk f.continuous.continuousOn ⟨hfa, hfb⟩ |>.imp fun _ hx ↦ hx.2

/-- For $T > 0$, every `CircleDiffLift T` is bijective on $\mathbb{R}$. -/
theorem bijective [Fact (0 < T)] (f : CircleDiffLift T) : Bijective f :=
  ⟨f.injective, f.surjective⟩

/-- Order-preserving homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$ induced by `f`. -/
noncomputable def toHomeomorph [Fact (0 < T)] (f : CircleDiffLift T) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective f f.strictMono f.surjective).toHomeomorph

/-- Underlying function of `f.toHomeomorph` equals `f`. -/
theorem coe_toHomeomorph [Fact (0 < T)] (f : CircleDiffLift T) : ⇑f.toHomeomorph = ⇑f :=
  StrictMono.coe_orderIsoOfSurjective f f.strictMono f.surjective

@[simp, grind =]
theorem toHomeomorph_apply [Fact (0 < T)] (f : CircleDiffLift T) (x : ℝ) :
    f.toHomeomorph x = f x :=
  congr_fun f.coe_toHomeomorph x

@[simp]
theorem toHomeomorph_symm_apply_apply [Fact (0 < T)] (f : CircleDiffLift T) (x : ℝ) :
    f.toHomeomorph.symm (f x) = x := by
  rw [← f.toHomeomorph_apply x]
  exact f.toHomeomorph.symm_apply_apply x

@[simp]
theorem apply_toHomeomorph_symm_apply [Fact (0 < T)] (f : CircleDiffLift T) (y : ℝ) :
    f (f.toHomeomorph.symm y) = y := by
  rw [← f.toHomeomorph_apply]
  exact f.toHomeomorph.apply_symm_apply y

/-- Identity `CircleDiffLift` given by `id : ℝ → ℝ`. -/
instance instOne : One (CircleDiffLift T) where
  one := ⟨id, contDiff_id, fun _ ↦ rfl, fun _ ↦ by simp⟩

/-- Composition multiplication `(f * g) x = f (g x)` on `CircleDiffLift T`. -/
instance instMul : Mul (CircleDiffLift T) where
  mul f g :=
    { toFun := f ∘ g
      contDiff_toFun := f.contDiff.comp g.contDiff
      add_period' := fun x ↦ by simp [Function.comp_apply, g.add_period, f.add_period]
      deriv_pos' := fun x ↦ by
        rw [deriv_comp x (f.differentiableAt (g x)) (g.differentiableAt x)]
        exact mul_pos (f.deriv_pos (g x)) (g.deriv_pos x) }

@[simp, grind =]
theorem one_apply (x : ℝ) : (1 : CircleDiffLift T) x = x := by rfl

/-- Underlying function of the identity `CircleDiffLift` is `id`. -/
theorem coe_one : ⇑(1 : CircleDiffLift T) = id := by rfl

@[simp, grind =]
theorem mul_apply (f g : CircleDiffLift T) (x : ℝ) : (f * g) x = f (g x) := by rfl

/-- Underlying function of the product `f * g` in `CircleDiffLift T` is `f ∘ g`. -/
theorem coe_mul (f g : CircleDiffLift T) : ⇑(f * g) = ⇑f ∘ ⇑g := by rfl

/-- Monoid structure on `CircleDiffLift T` under composition. -/
instance instMonoid : Monoid (CircleDiffLift T) where
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

private lemma contDiff_toHomeomorph_symm [Fact (0 < T)] (f : CircleDiffLift T) :
    ContDiff ℝ ∞ f.toHomeomorph.symm :=
  f.toHomeomorph.contDiff_symm_deriv f.deriv_ne_zero
    (fun x ↦ f.coe_toHomeomorph ▸ f.hasDerivAt x) (f.coe_toHomeomorph ▸ f.contDiff)

private lemma deriv_toHomeomorph_symm_eq [Fact (0 < T)] (f : CircleDiffLift T) (y : ℝ) :
    deriv f.toHomeomorph.symm y = (deriv f (f.toHomeomorph.symm y))⁻¹ := by
  have hsymm_diff : DifferentiableAt ℝ f.toHomeomorph.symm y :=
    ((contDiff_toHomeomorph_symm f).differentiable (by decide)) y
  have hcomp : (f ∘ f.toHomeomorph.symm) = id := funext f.apply_toHomeomorph_symm_apply
  have hd : deriv (f ∘ f.toHomeomorph.symm) y = 1 := by rw [hcomp, deriv_id]
  rw [deriv_comp y (f.differentiableAt _) hsymm_diff] at hd
  exact eq_inv_of_mul_eq_one_right hd

/-- Smooth inverse in `CircleDiffLift T` for $T > 0$, constructed via the global inverse function
theorem. -/
noncomputable instance instInv [Fact (0 < T)] : Inv (CircleDiffLift T) where
  inv f :=
    { toFun := f.toHomeomorph.symm
      contDiff_toFun := by exact contDiff_toHomeomorph_symm f
      add_period' := fun y ↦ by
        apply f.injective
        rw [f.add_period, f.apply_toHomeomorph_symm_apply, f.apply_toHomeomorph_symm_apply]
      deriv_pos' := fun y ↦ by
        rw [deriv_toHomeomorph_symm_eq f y]
        exact inv_pos.mpr (f.deriv_pos _) }

/-- Pointwise evaluation of the inverse lift `f⁻¹` equals `f.toHomeomorph.symm`. -/
theorem inv_apply_eq_toHomeomorph_symm [Fact (0 < T)] (f : CircleDiffLift T) (y : ℝ) :
    f⁻¹ y = f.toHomeomorph.symm y := by rfl

/-- Group structure on `CircleDiffLift T` ($T > 0$) under composition. -/
noncomputable instance instGroup [Fact (0 < T)] : Group (CircleDiffLift T) :=
  { instMonoid with
    inv := Inv.inv
    inv_mul_cancel := fun f ↦ by ext x; exact f.toHomeomorph_symm_apply_apply x }

@[simp, grind =]
theorem inv_apply_self [Fact (0 < T)] (f : CircleDiffLift T) (x : ℝ) : f⁻¹ (f x) = x :=
  congr_fun (congr_arg DFunLike.coe (inv_mul_cancel f)) x

@[simp, grind =]
theorem apply_inv_self [Fact (0 < T)] (f : CircleDiffLift T) (y : ℝ) : f (f⁻¹ y) = y :=
  congr_fun (congr_arg DFunLike.coe (mul_inv_cancel f)) y

/-- Formula for the derivative of `f⁻¹` at any $y \in \mathbb{R}$. -/
@[simp]
theorem deriv_inv_apply [Fact (0 < T)] (f : CircleDiffLift T) (y : ℝ) :
    deriv (f⁻¹ : CircleDiffLift T) y = (deriv f (f⁻¹ y))⁻¹ := by
  exact deriv_toHomeomorph_symm_eq f y

/-- Formula for the derivative of `f⁻¹` at $f(x)$. -/
theorem deriv_inv_self [Fact (0 < T)] (f : CircleDiffLift T) (x : ℝ) :
    deriv (f⁻¹ : CircleDiffLift T) (f x) = (deriv f x)⁻¹ := by
  rw [deriv_inv_apply, inv_apply_self]

private lemma periodic_coe_addCircle (f : CircleDiffLift T) :
    Periodic (fun x : ℝ ↦ (f x : AddCircle T)) T := fun x ↦ by simp [f.add_period]

/-- Quotient map `AddCircle T → AddCircle T` descended from `f : CircleDiffLift T`. -/
noncomputable def toAddCircle (f : CircleDiffLift T) : AddCircle T → AddCircle T :=
  (periodic_coe_addCircle f).lift

@[simp, grind =]
theorem toAddCircle_coe (f : CircleDiffLift T) (x : ℝ) :
    f.toAddCircle (x : AddCircle T) = (f x : AddCircle T) := by
  exact (periodic_coe_addCircle f).lift_coe x

/-- Continuity of the descended circle map `f.toAddCircle`. -/
@[fun_prop]
theorem continuous_toAddCircle (f : CircleDiffLift T) : Continuous f.toAddCircle :=
  AddCircle.continuous_of_lift f.continuous f.toAddCircle_coe

/-- Induced orientation-preserving homeomorphism of `AddCircle T` for $T > 0$. -/
noncomputable def toAddCircleHomeomorph [Fact (0 < T)] (f : CircleDiffLift T) :
    AddCircle T ≃ₜ AddCircle T where
  toFun := f.toAddCircle
  invFun := f⁻¹.toAddCircle
  left_inv z := by
    induction z using QuotientAddGroup.induction_on with
    | H x => simp [toAddCircle_coe]
  right_inv z := by
    induction z using QuotientAddGroup.induction_on with
    | H y => simp [toAddCircle_coe]
  continuous_toFun := f.continuous_toAddCircle
  continuous_invFun := f⁻¹.continuous_toAddCircle

@[simp, grind =]
theorem toAddCircleHomeomorph_coe [Fact (0 < T)] (f : CircleDiffLift T) (x : ℝ) :
    f.toAddCircleHomeomorph (x : AddCircle T) = (f x : AddCircle T) :=
  f.toAddCircle_coe x

@[simp]
theorem toAddCircleHomeomorph_one [Fact (0 < T)] :
    (1 : CircleDiffLift T).toAddCircleHomeomorph = 1 := by
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H x => simp

@[simp]
theorem toAddCircleHomeomorph_mul [Fact (0 < T)] (f g : CircleDiffLift T) :
    (f * g).toAddCircleHomeomorph = f.toAddCircleHomeomorph * g.toAddCircleHomeomorph := by
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H x => simp

/-- Group homomorphism $\widetilde{\mathrm{Diff}}_+(\mathbb{R}/T\mathbb{Z}) \to
\mathrm{Homeo}(\mathbb{R}/T\mathbb{Z})$ descending lifts to the circle. -/
noncomputable def toAddCircleHomeomorphHom [Fact (0 < T)] :
    CircleDiffLift T →* (AddCircle T ≃ₜ AddCircle T) where
  toFun := toAddCircleHomeomorph
  map_one' := toAddCircleHomeomorph_one
  map_mul' := toAddCircleHomeomorph_mul

@[simp]
theorem toAddCircleHomeomorphHom_apply [Fact (0 < T)] (f : CircleDiffLift T) :
    toAddCircleHomeomorphHom f = f.toAddCircleHomeomorph := by rfl

@[simp]
theorem toAddCircleHomeomorph_inv [Fact (0 < T)] (f : CircleDiffLift T) :
    f⁻¹.toAddCircleHomeomorph = f.toAddCircleHomeomorph⁻¹ :=
  map_inv toAddCircleHomeomorphHom f

/-- Rigid translation lift $x \mapsto x + c$ in `CircleDiffLift T`. -/
def translation (T : ℝ) (c : ℝ) : CircleDiffLift T where
  toFun x := x + c
  contDiff_toFun := by exact contDiff_id.add contDiff_const
  add_period' x := by ring
  deriv_pos' x := by rw [deriv_add_const]; simp

@[simp, grind =]
theorem translation_apply (T c x : ℝ) : translation T c x = x + c := by rfl

@[simp]
theorem translation_zero (T : ℝ) : translation T 0 = 1 := by
  ext x; simp

@[simp]
theorem translation_add (T c d : ℝ) :
    translation T (c + d) = translation T c * translation T d := by
  ext x; simp only [translation_apply, mul_apply]; ring

@[simp]
theorem deriv_translation (T c x : ℝ) : deriv (translation T c) x = 1 := by
  have h : (⇑(translation T c) : ℝ → ℝ) = fun y : ℝ ↦ y + c := funext (translation_apply T c)
  rw [h, deriv_add_const]
  exact (hasDerivAt_id' x).deriv

@[simp]
theorem schwarzian_translation (T c x : ℝ) : schwarzian (translation T c) x = 0 := by
  have h1 : (⇑(translation T c) : ℝ → ℝ) = fun y : ℝ ↦ (1 * y + c) / (0 * y + 1) := by
    ext y; rw [translation_apply]; ring
  rw [h1]
  exact schwarzian_moebius (by norm_num)

/-- Additive character $\mathbb{R} \to \widetilde{\mathrm{Diff}}_+(\mathbb{R}/T\mathbb{Z})$
embedding rigid translations. -/
def translationAddChar (T : ℝ) : AddChar ℝ (CircleDiffLift T) where
  toFun := translation T
  map_zero_eq_one' := translation_zero T
  map_add_eq_mul' := translation_add T

@[simp]
theorem translationAddChar_apply (T c : ℝ) : translationAddChar T c = translation T c := by rfl

/-- Multiplicative monoid homomorphism `Multiplicative ℝ →* CircleDiffLift T` of rigid
translations. -/
def translationMonoidHom (T : ℝ) : Multiplicative ℝ →* CircleDiffLift T :=
  (translationAddChar T).toMonoidHom

@[simp]
theorem translationMonoidHom_apply (T : ℝ) (c : Multiplicative ℝ) :
    translationMonoidHom T c = translation T c.toAdd := by rfl

end CircleDiffLift

end CircleDiffLift

section WittAlgebra

/-- Smooth $T$-periodic vector field on the circle $\mathbb{R} / T\mathbb{Z}$, represented as a
$C^\infty$ map $v : \mathbb{R} \to \mathbb{R}$ with $v(x + T) = v(x)$. -/
structure CircleSmoothVecField (T : ℝ) where
  /-- Underlying smooth $T$-periodic function $\mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Smoothness of class $C^\infty$ on $\mathbb{R}$. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- Periodicity $v(x + T) = v(x)$ for all $x \in \mathbb{R}$. -/
  periodic' : Periodic toFun T

/-- The Witt Lie bracket $[v, w](x) = v(x) w'(x) - v'(x) w(x)$ of two vector fields on
$\mathbb{R}$. -/
noncomputable def wittBracket (v w : ℝ → ℝ) (x : ℝ) : ℝ :=
  v x * deriv w x - deriv v x * w x

/-- Unapplied defining equation for `Dynamics.wittBracket`. -/
theorem wittBracket_def (v w : ℝ → ℝ) :
    wittBracket v w = fun x : ℝ ↦ v x * deriv w x - deriv v x * w x := by rfl

@[simp, grind =]
theorem wittBracket_apply (v w : ℝ → ℝ) (x : ℝ) :
    wittBracket v w x = v x * deriv w x - deriv v x * w x := by rfl

/-- The Witt bracket of any vector field with itself vanishes. -/
theorem wittBracket_self (v : ℝ → ℝ) (x : ℝ) : wittBracket v v x = 0 := by
  simp only [wittBracket_apply]; ring

/-- Skew-symmetry of the Witt bracket: `[v, w](x) = -[w, v](x)`. -/
theorem wittBracket_anticomm (v w : ℝ → ℝ) (x : ℝ) :
    wittBracket v w x = -wittBracket w v x := by
  simp only [wittBracket_apply]; ring

private lemma contDiff_wittBracket {v w : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (wittBracket v w) := by
  rw [wittBracket_def]
  have hdv : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hdw : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  exact (hv.mul hdw).sub (hdv.mul hw)

private lemma periodic_wittBracket {T : ℝ} {v w : ℝ → ℝ} (hv : Periodic v T) (hw : Periodic w T) :
    Periodic (wittBracket v w) T := by
  intro x
  simp only [wittBracket_apply, hv x, hw x, periodic_deriv_of_periodic hv x,
    periodic_deriv_of_periodic hw x]

/-- First derivative of the Witt bracket of two smooth functions:
$[v, w]'(x) = v(x) w''(x) - v''(x) w(x)$. -/
theorem deriv_wittBracket {v w : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    deriv (wittBracket v w) x = v x * iteratedDeriv 2 w x - iteratedDeriv 2 v x * w x := by
  have hv0 := hasDerivAt_of_contDiff_infty hv x
  have hw0 := hasDerivAt_of_contDiff_infty hw x
  have hv1 := hasDerivAt_deriv_infty hv x
  have hw1 := hasDerivAt_deriv_infty hw x
  have hd : HasDerivAt (wittBracket v w)
      ((deriv v x * deriv w x + v x * iteratedDeriv 2 w x) -
        (iteratedDeriv 2 v x * w x + deriv v x * deriv w x)) x :=
    (hv0.mul hw1).sub (hv1.mul hw0)
  rw [hd.deriv]; ring

private lemma iteratedDeriv_two_wittBracket {v w : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    iteratedDeriv 2 (wittBracket v w) x =
      v x * iteratedDeriv 3 w x + deriv v x * iteratedDeriv 2 w x -
        iteratedDeriv 2 v x * deriv w x - iteratedDeriv 3 v x * w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (wittBracket v w) =
      fun y : ℝ ↦ v y * iteratedDeriv 2 w y - iteratedDeriv 2 v y * w y :=
    funext (deriv_wittBracket hv hw)
  rw [hfun]
  have hv0 := hasDerivAt_of_contDiff_infty hv x
  have hw0 := hasDerivAt_of_contDiff_infty hw x
  have hv2 := hasDerivAt_iteratedDeriv_infty hv 2 x
  have hw2 := hasDerivAt_iteratedDeriv_infty hw 2 x
  have hd : HasDerivAt (fun y : ℝ ↦ v y * iteratedDeriv 2 w y - iteratedDeriv 2 v y * w y)
      ((deriv v x * iteratedDeriv 2 w x + v x * iteratedDeriv 3 w x) -
        (iteratedDeriv 3 v x * w x + iteratedDeriv 2 v x * deriv w x)) x :=
    (hv0.mul hw2).sub (hv2.mul hw0)
  rw [hd.deriv]; ring

/-- Third derivative of the Witt bracket of two smooth functions:
$[v, w]''' = v w^{(4)} + 2 v' w''' - 2 v''' w' - v^{(4)} w$. -/
theorem iteratedDeriv_three_wittBracket {v w : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    iteratedDeriv 3 (wittBracket v w) x =
      v x * iteratedDeriv 4 w x + 2 * deriv v x * iteratedDeriv 3 w x -
        2 * iteratedDeriv 3 v x * deriv w x - iteratedDeriv 4 v x * w x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 (wittBracket v w) = fun y : ℝ ↦
      v y * iteratedDeriv 3 w y + deriv v y * iteratedDeriv 2 w y -
        iteratedDeriv 2 v y * deriv w y - iteratedDeriv 3 v y * w y :=
    funext (iteratedDeriv_two_wittBracket hv hw)
  rw [hfun]
  have hv0 := hasDerivAt_of_contDiff_infty hv x
  have hw0 := hasDerivAt_of_contDiff_infty hw x
  have hv1 := hasDerivAt_deriv_infty hv x
  have hw1 := hasDerivAt_deriv_infty hw x
  have hv2 := hasDerivAt_iteratedDeriv_infty hv 2 x
  have hw2 := hasDerivAt_iteratedDeriv_infty hw 2 x
  have hv3 := hasDerivAt_iteratedDeriv_infty hv 3 x
  have hw3 := hasDerivAt_iteratedDeriv_infty hw 3 x
  have hd : HasDerivAt
      (fun y : ℝ ↦ v y * iteratedDeriv 3 w y + deriv v y * iteratedDeriv 2 w y -
        iteratedDeriv 2 v y * deriv w y - iteratedDeriv 3 v y * w y)
      ((((deriv v x * iteratedDeriv 3 w x + v x * iteratedDeriv 4 w x) +
        (iteratedDeriv 2 v x * iteratedDeriv 2 w x + deriv v x * iteratedDeriv 3 w x)) -
        (iteratedDeriv 3 v x * deriv w x + iteratedDeriv 2 v x * iteratedDeriv 2 w x)) -
        (iteratedDeriv 4 v x * w x + iteratedDeriv 3 v x * deriv w x)) x :=
    (((hv0.mul hw3).add (hv1.mul hw2)).sub (hv2.mul hw1)).sub (hv3.mul hw0)
  rw [hd.deriv]; ring

/-- Leibniz (Jacobi) identity for `Dynamics.wittBracket` on $C^\infty$ vector fields. -/
theorem wittBracket_leibniz {u v w : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    wittBracket u (wittBracket v w) x =
      wittBracket (wittBracket u v) w x + wittBracket v (wittBracket u w) x := by
  simp only [wittBracket_apply, deriv_wittBracket hv hw, deriv_wittBracket hu hv,
    deriv_wittBracket hu hw]
  ring

namespace CircleSmoothVecField

variable {T : ℝ}

/-- Function-like coercion from `Dynamics.CircleSmoothVecField T` to $\mathbb{R} \to \mathbb{R}$. -/
instance instFunLike : FunLike (CircleSmoothVecField T) ℝ ℝ where
  coe v := v.toFun
  coe_injective v w h := by cases v; cases w; congr

@[ext]
theorem ext {v w : CircleSmoothVecField T} (h : ∀ x : ℝ, v x = w x) : v = w :=
  DFunLike.ext v w h

@[simp, grind =]
theorem toFun_eq_coe (v : CircleSmoothVecField T) : v.toFun = ⇑v := by rfl

@[simp, grind =]
theorem coe_mk (v : ℝ → ℝ) (hcd : ContDiff ℝ ∞ v) (hp : Periodic v T) :
    ⇑(mk v hcd hp) = v := by rfl

/-- Smoothness of `v : CircleSmoothVecField T`. -/
@[fun_prop]
theorem contDiff (v : CircleSmoothVecField T) : ContDiff ℝ ∞ v := v.contDiff_toFun

/-- Periodicity of `v : CircleSmoothVecField T`. -/
theorem periodic (v : CircleSmoothVecField T) : Periodic v T := v.periodic'

@[simp, grind =]
theorem add_period (v : CircleSmoothVecField T) (x : ℝ) : v (x + T) = v x := v.periodic x

/-- Periodicity of the derivative of `v : CircleSmoothVecField T`. -/
theorem deriv_periodic (v : CircleSmoothVecField T) : Periodic (deriv v) T :=
  periodic_deriv_of_periodic v.periodic

/-- Periodicity of every iterated derivative of `v : CircleSmoothVecField T`. -/
theorem iteratedDeriv_periodic (v : CircleSmoothVecField T) (n : ℕ) :
    Periodic (iteratedDeriv n v) T :=
  periodic_iteratedDeriv_of_periodic v.periodic n

/-- Constant smooth periodic vector field on $\mathbb{R} / T\mathbb{Z}$. -/
def const (T : ℝ) (a : ℝ) : CircleSmoothVecField T where
  toFun _ := a
  contDiff_toFun := contDiff_const
  periodic' _ := rfl

@[simp, grind =]
theorem const_apply (T a x : ℝ) : const T a x = a := by rfl

/-- Zero vector field on $\mathbb{R} / T\mathbb{Z}$. -/
instance instZero : Zero (CircleSmoothVecField T) := ⟨const T 0⟩

/-- Pointwise addition on `CircleSmoothVecField T`. -/
instance instAdd : Add (CircleSmoothVecField T) where
  add v w := ⟨fun x ↦ v x + w x, by exact v.contDiff.add w.contDiff,
    by exact v.periodic.add w.periodic⟩

/-- Pointwise negation on `CircleSmoothVecField T`. -/
instance instNeg : Neg (CircleSmoothVecField T) where
  neg v := ⟨fun x ↦ -v x, by exact v.contDiff.neg, fun x ↦ by simp [v.add_period]⟩

/-- Pointwise subtraction on `CircleSmoothVecField T`. -/
instance instSub : Sub (CircleSmoothVecField T) where
  sub v w := ⟨fun x ↦ v x - w x, by exact v.contDiff.sub w.contDiff,
    by exact v.periodic.sub w.periodic⟩

/-- Pointwise scalar multiplication by $M$ on `CircleSmoothVecField T`. -/
instance instSMul {M : Type*} [SMul M ℝ] [IsScalarTower M ℝ ℝ] :
    SMul M (CircleSmoothVecField T) where
  smul c v :=
    { toFun := fun x ↦ c • v x
      contDiff_toFun := by
        have h : (fun x : ℝ ↦ c • v x) = fun x : ℝ ↦ (c • (1 : ℝ)) * v x := by
          ext x
          rw [← smul_one_smul ℝ c (v x), smul_eq_mul]
        rw [h]
        exact contDiff_const.mul v.contDiff
      periodic' := fun x ↦ by simp [v.add_period] }

@[simp, grind =] theorem zero_apply (x : ℝ) : (0 : CircleSmoothVecField T) x = 0 := by rfl

@[simp, grind =] theorem add_apply (v w : CircleSmoothVecField T) (x : ℝ) :
    (v + w) x = v x + w x := by rfl

@[simp, grind =] theorem neg_apply (v : CircleSmoothVecField T) (x : ℝ) : (-v) x = -v x := by rfl

@[simp, grind =] theorem sub_apply (v w : CircleSmoothVecField T) (x : ℝ) :
    (v - w) x = v x - w x := by rfl

@[simp, grind =] theorem smul_apply {M : Type*} [SMul M ℝ] [IsScalarTower M ℝ ℝ]
    (c : M) (v : CircleSmoothVecField T) (x : ℝ) : (c • v) x = c • v x := by rfl

/-- Additive commutative group structure on `CircleSmoothVecField T`. -/
instance instAddCommGroup : AddCommGroup (CircleSmoothVecField T) where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  nsmul n v := n • v
  nsmul_zero _ := by ext x; simp
  nsmul_succ n v := by ext x; simp only [smul_apply, add_apply, nsmul_eq_mul]; push_cast; ring
  zsmul n v := n • v
  zsmul_zero' _ := by ext x; simp
  zsmul_succ' n v := by ext x; simp only [smul_apply, add_apply, zsmul_eq_mul]; push_cast; ring
  zsmul_neg' n v := by ext x; simp only [smul_apply, neg_apply, zsmul_eq_mul]; push_cast; ring
  neg_add_cancel _ := by ext x; simp
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]
  add_comm _ _ := by ext x; simp [add_comm]

/-- Real vector space structure on `CircleSmoothVecField T`. -/
instance instModule : Module ℝ (CircleSmoothVecField T) where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp only [smul_apply, smul_eq_mul]; ring
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  add_smul _ _ _ := by ext x; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  zero_smul _ := by ext x; simp

/-- Witt Lie bracket on `CircleSmoothVecField T`. -/
noncomputable instance instBracket : Bracket (CircleSmoothVecField T) (CircleSmoothVecField T) where
  bracket v w := ⟨wittBracket v w, by exact contDiff_wittBracket v.contDiff w.contDiff,
    by exact periodic_wittBracket v.periodic w.periodic⟩

@[simp, grind =]
theorem bracket_apply (v w : CircleSmoothVecField T) (x : ℝ) :
    ⁅v, w⁆ x = v x * deriv w x - deriv v x * w x := by rfl

/-- Underlying function of the Lie bracket `⁅v, w⁆` is `wittBracket v w`. -/
theorem coe_bracket (v w : CircleSmoothVecField T) : ⇑⁅v, w⁆ = wittBracket v w := by rfl

/-- Witt Lie ring structure on `CircleSmoothVecField T`. -/
noncomputable instance instLieRing : LieRing (CircleSmoothVecField T) where
  add_lie u v w := by
    ext x
    have hdu : DifferentiableAt ℝ u x := u.contDiff.differentiable (by decide) x
    have hdv : DifferentiableAt ℝ v x := v.contDiff.differentiable (by decide) x
    have hfun : ⇑(u + v) = ⇑u + ⇑v := funext (add_apply u v)
    simp only [bracket_apply, add_apply]
    rw [hfun, deriv_add hdu hdv]
    ring
  lie_add u v w := by
    ext x
    have hdv : DifferentiableAt ℝ v x := v.contDiff.differentiable (by decide) x
    have hdw : DifferentiableAt ℝ w x := w.contDiff.differentiable (by decide) x
    have hfun : ⇑(v + w) = ⇑v + ⇑w := funext (add_apply v w)
    simp only [bracket_apply, add_apply]
    rw [hfun, deriv_add hdv hdw]
    ring
  lie_self v := by
    ext x
    simp only [bracket_apply, zero_apply]
    ring
  leibniz_lie u v w := by
    ext x
    simp only [add_apply, bracket_apply, ← wittBracket_apply]
    exact wittBracket_leibniz u.contDiff v.contDiff w.contDiff x

/-- Real Witt Lie algebra structure on `CircleSmoothVecField T`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℝ (CircleSmoothVecField T) where
  lie_smul t v w := by
    ext x
    have hdw : DifferentiableAt ℝ w x := w.contDiff.differentiable (by decide) x
    have hfun : ⇑(t • w) = fun y : ℝ ↦ t * w y := funext fun y ↦ by simp [smul_apply]
    simp only [bracket_apply, smul_apply, smul_eq_mul]
    rw [hfun, deriv_const_mul t hdw]
    ring

end CircleSmoothVecField

end WittAlgebra

section VirasoroCoadjoint

/-- The Virasoro coadjoint action of a diffeomorphism lift $f : \mathbb{R} \to \mathbb{R}$ on a
potential $L : \mathbb{R} \to \mathbb{R}$ with Schwarzian coefficient $c \in \mathbb{R}$ (equal to
$c = t / 12$ at Virasoro central charge $t$, so $c = 1 / 2$ corresponds to $t = 6$):
$(f \star_c L)(x) = f'(x)^2 L(f(x)) + c \, S(f)(x)$. -/
noncomputable def virasoroCoadjointAction (c : ℝ) (f L : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x ^ 2 * L (f x) + c * schwarzian f x

/-- Unapplied defining equation for `Dynamics.virasoroCoadjointAction`. -/
theorem virasoroCoadjointAction_def (c : ℝ) (f L : ℝ → ℝ) :
    virasoroCoadjointAction c f L =
      fun x : ℝ ↦ deriv f x ^ 2 * L (f x) + c * schwarzian f x := by rfl

@[simp, grind =]
theorem virasoroCoadjointAction_apply (c : ℝ) (f L : ℝ → ℝ) (x : ℝ) :
    virasoroCoadjointAction c f L x = deriv f x ^ 2 * L (f x) + c * schwarzian f x := by rfl

/-- The Schwarzian derivative of a smooth circle diffeomorphism lift is $C^\infty$ on
$\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_schwarzian_circleDiffLift {T : ℝ} (f : CircleDiffLift T) :
    ContDiff ℝ ∞ (schwarzian f) := by
  have hdef : schwarzian f = fun x : ℝ ↦
      iteratedDeriv 3 f x / deriv f x - (3 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) ^ 2 :=
    funext (schwarzian_def f)
  rw [hdef]
  have hd1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp f.contDiff).2
  have hd2 : ContDiff ℝ ∞ (iteratedDeriv 2 f) := contDiff_iteratedDeriv_infty f.contDiff 2
  have hd3 : ContDiff ℝ ∞ (iteratedDeriv 3 f) := contDiff_iteratedDeriv_infty f.contDiff 3
  exact (hd3.div hd1 f.deriv_ne_zero).sub
    (contDiff_const.mul ((hd2.div hd1 f.deriv_ne_zero).pow 2))

/-- The Schwarzian derivative of a `CircleDiffLift T` is $T$-periodic. -/
theorem periodic_schwarzian_circleDiffLift {T : ℝ} (f : CircleDiffLift T) :
    Periodic (schwarzian f) T := by
  intro x
  rw [schwarzian_def, schwarzian_def, f.deriv_periodic x,
    f.iteratedDeriv_periodic (by decide : 1 ≤ 2) x,
    f.iteratedDeriv_periodic (by decide : 1 ≤ 3) x]

/-- `virasoroCoadjointAction c f L` preserves $C^\infty$ smoothness when $f$ is a
`CircleDiffLift T`. -/
@[fun_prop]
theorem contDiff_virasoroCoadjointAction {T : ℝ} (c : ℝ) (f : CircleDiffLift T) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (virasoroCoadjointAction c f L) := by
  rw [virasoroCoadjointAction_def]
  have hd1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp f.contDiff).2
  exact ((hd1.pow 2).mul (hL.comp f.contDiff)).add
    (contDiff_const.mul (contDiff_schwarzian_circleDiffLift f))

/-- `virasoroCoadjointAction c f L` preserves $T$-periodicity when $f$ is a `CircleDiffLift T`. -/
theorem periodic_virasoroCoadjointAction {T : ℝ} (c : ℝ) (f : CircleDiffLift T) {L : ℝ → ℝ}
    (hL : Periodic L T) : Periodic (virasoroCoadjointAction c f L) T := by
  intro x
  simp only [virasoroCoadjointAction_apply, f.deriv_periodic x, f.add_period x, hL (f x),
    periodic_schwarzian_circleDiffLift f x]

/-- Identity law for the Virasoro coadjoint action: $\mathrm{id} \star_c L = L$. -/
@[simp]
theorem virasoroCoadjointAction_one {T : ℝ} (c : ℝ) (L : ℝ → ℝ) :
    virasoroCoadjointAction c (1 : CircleDiffLift T) L = L := by
  ext x
  rw [virasoroCoadjointAction_apply, CircleDiffLift.coe_one, deriv_id, schwarzian_id]
  simp

/-- Right group action cocycle law for the Virasoro coadjoint action:
$(f \cdot g) \star_c L = g \star_c (f \star_c L)$ for all $f, g \in \mathrm{CircleDiffLift}\ T$. -/
theorem virasoroCoadjointAction_mul {T : ℝ} (c : ℝ) (f g : CircleDiffLift T) (L : ℝ → ℝ) :
    virasoroCoadjointAction c ((f * g : CircleDiffLift T)) L =
      virasoroCoadjointAction c g (virasoroCoadjointAction c f L) := by
  ext x
  simp only [virasoroCoadjointAction_apply, CircleDiffLift.coe_mul]
  rw [deriv_comp x (f.differentiableAt (g x)) (g.differentiableAt x),
    schwarzian_comp (g.contDiffAt_three x) (f.contDiffAt_three (g x)) (f.deriv_ne_zero (g x))]
  simp only [Function.comp_apply]
  ring

/-- Action of `CircleDiffLift T` on `CircleSmoothVecField T` via the Virasoro coadjoint formula at
Schwarzian coefficient `c`. -/
noncomputable def CircleSmoothVecField.coadjointAct {T : ℝ} (c : ℝ) (f : CircleDiffLift T)
    (L : CircleSmoothVecField T) : CircleSmoothVecField T where
  toFun := virasoroCoadjointAction c f L
  contDiff_toFun := by exact contDiff_virasoroCoadjointAction c f L.contDiff
  periodic' := by exact periodic_virasoroCoadjointAction c f L.periodic

@[simp, grind =]
theorem CircleSmoothVecField.coadjointAct_apply {T : ℝ} (c : ℝ) (f : CircleDiffLift T)
    (L : CircleSmoothVecField T) (x : ℝ) :
    L.coadjointAct c f x = virasoroCoadjointAction c f L x := by rfl

/-- Smooth $T$-periodic Hill potential transforming under the Virasoro coadjoint representation at
Schwarzian coefficient $c \in \mathbb{R}$. -/
structure VirasoroPotential (T c : ℝ) where
  /-- Underlying smooth $T$-periodic function. -/
  val : CircleSmoothVecField T

namespace VirasoroPotential

variable {T c : ℝ}

/-- Function-like coercion from `Dynamics.VirasoroPotential T c` to $\mathbb{R} \to \mathbb{R}$. -/
instance instFunLike : FunLike (VirasoroPotential T c) ℝ ℝ where
  coe P := P.val
  coe_injective P Q h := by cases P; cases Q; congr; exact CircleSmoothVecField.ext (congr_fun h)

@[ext]
theorem ext {P Q : VirasoroPotential T c} (h : ∀ x : ℝ, P x = Q x) : P = Q :=
  DFunLike.ext P Q h

@[simp]
theorem coe_mk (L : CircleSmoothVecField T) : ⇑(mk (c := c) L) = ⇑L := by rfl

/-- Constant potential $x \mapsto a$ in `VirasoroPotential T c`. -/
def const (T c a : ℝ) : VirasoroPotential T c := ⟨CircleSmoothVecField.const T a⟩

@[simp, grind =]
theorem const_apply (T c a x : ℝ) : const T c a x = a := by rfl

/-- Right Virasoro coadjoint action of `CircleDiffLift T` (bundled as a left `MulAction` of
`(CircleDiffLift T)ᵐᵒᵖ`) on `VirasoroPotential T c`. -/
noncomputable instance instMulAction : MulAction (CircleDiffLift T)ᵐᵒᵖ (VirasoroPotential T c) where
  smul f P := ⟨P.val.coadjointAct c f.unop⟩
  one_smul P := by ext x; exact congr_fun (virasoroCoadjointAction_one c P) x
  mul_smul f g P := by ext x; exact congr_fun (virasoroCoadjointAction_mul c g.unop f.unop P) x

@[simp, grind =]
theorem smul_apply (f : CircleDiffLift T) (P : VirasoroPotential T c) (x : ℝ) :
    (MulOpposite.op f • P) x = virasoroCoadjointAction c f P x := by rfl

end VirasoroPotential

/-- Infinitesimal Virasoro coadjoint operator (stabilizer / Sturm-Liouville third-order operator)
$\delta_c(v)(L)(x) = 2 v'(x) L(x) + v(x) L'(x) + c \, v'''(x)$ at Schwarzian coefficient $c$. -/
noncomputable def virasoroInfCoadjoint (c : ℝ) (v L : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * deriv v x * L x + v x * deriv L x + c * iteratedDeriv 3 v x

/-- Unapplied defining equation for `Dynamics.virasoroInfCoadjoint`. -/
theorem virasoroInfCoadjoint_def (c : ℝ) (v L : ℝ → ℝ) :
    virasoroInfCoadjoint c v L =
      fun x : ℝ ↦ 2 * deriv v x * L x + v x * deriv L x + c * iteratedDeriv 3 v x := by rfl

@[simp, grind =]
theorem virasoroInfCoadjoint_apply (c : ℝ) (v L : ℝ → ℝ) (x : ℝ) :
    virasoroInfCoadjoint c v L x =
      2 * deriv v x * L x + v x * deriv L x + c * iteratedDeriv 3 v x := by rfl

private lemma schwarzian_perturb_eq {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ε x : ℝ) :
    schwarzian (fun y : ℝ ↦ y + ε * v y) x =
      (ε * iteratedDeriv 3 v x) / (1 + ε * deriv v x) -
        (3 / 2 : ℝ) * ((ε * iteratedDeriv 2 v x) / (1 + ε * deriv v x)) ^ 2 := by
  let φ : ℝ → ℝ := fun y ↦ y + ε * v y
  have hd1 : deriv φ = fun y ↦ 1 + ε * deriv v y := funext fun y ↦
    ((hasDerivAt_id y).add ((hasDerivAt_of_contDiff_infty hv y).const_mul ε)).deriv
  have hd2 : deriv (deriv φ) = fun y ↦ ε * iteratedDeriv 2 v y := funext fun y ↦ by
    rw [hd1]
    have h : HasDerivAt (fun z : ℝ ↦ 1 + ε * deriv v z) (0 + ε * iteratedDeriv 2 v y) y :=
      (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_deriv_infty hv y).const_mul ε)
    rw [h.deriv, zero_add]
  have hd3 : iteratedDeriv 3 φ x = ε * iteratedDeriv 3 v x := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, hd2]
    exact ((hasDerivAt_iteratedDeriv_infty hv 2 x).const_mul ε).deriv
  have hd2x : iteratedDeriv 2 φ x = ε * iteratedDeriv 2 v x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
  change schwarzian φ x = _
  rw [schwarzian_def, hd3, hd2x, hd1]

/-- **First-order infinitesimal Virasoro coadjoint theorem**: for smooth functions
$v, L : \mathbb{R} \to \mathbb{R}$, differentiating the coadjoint action of the family
$y \mapsto y + \varepsilon v(y)$ at $\varepsilon = 0$ yields `virasoroInfCoadjoint c v L x`. -/
theorem hasDerivAt_virasoroCoadjointAction (c : ℝ) {v L : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ virasoroCoadjointAction c (fun y : ℝ ↦ y + ε * v y) L x)
      (virasoroInfCoadjoint c v L x) 0 := by
  -- Step 1: expand `(φ_ε ⋆_c L)(x)` as an explicit rational function of `ε`.
  have hfun : (fun ε : ℝ ↦ virasoroCoadjointAction c (fun y : ℝ ↦ y + ε * v y) L x) =
      fun ε : ℝ ↦ (1 + ε * deriv v x) ^ 2 * L (x + ε * v x) +
        c * ((ε * iteratedDeriv 3 v x) / (1 + ε * deriv v x) -
          (3 / 2 : ℝ) * ((ε * iteratedDeriv 2 v x) / (1 + ε * deriv v x)) ^ 2) := by
    ext ε
    have hd : deriv (fun y : ℝ ↦ y + ε * v y) x = 1 + ε * deriv v x :=
      ((hasDerivAt_id x).add ((hasDerivAt_of_contDiff_infty hv x).const_mul ε)).deriv
    rw [virasoroCoadjointAction_apply, hd, schwarzian_perturb_eq hv ε x]
  rw [hfun]
  -- Step 2: differentiate the quadratic-differential factor `(1 + ε v'(x))^2 L(x + ε v(x))`.
  have hden : HasDerivAt (fun ε : ℝ ↦ 1 + ε * deriv v x) (deriv v x) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).mul_const (deriv v x)).const_add (1 : ℝ) using 1; ring
  have hden0 : (1 : ℝ) + 0 * deriv v x ≠ 0 := by norm_num
  have hsq : HasDerivAt (fun ε : ℝ ↦ (1 + ε * deriv v x) ^ 2) (2 * deriv v x) 0 := by
    convert hden.pow 2 using 1; norm_num
  have harg : HasDerivAt (fun ε : ℝ ↦ x + ε * v x) (v x) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).mul_const (v x)).const_add x using 1; ring
  have hLcomp : HasDerivAt (fun ε : ℝ ↦ L (x + ε * v x)) (deriv L x * v x) 0 := by
    have hLx : HasDerivAt L (deriv L x) (x + 0 * v x) := by
      rw [zero_mul, add_zero]; exact hasDerivAt_of_contDiff_infty hL x
    exact HasDerivAt.comp (0 : ℝ) hLx harg
  have hterm1 : HasDerivAt (fun ε : ℝ ↦ (1 + ε * deriv v x) ^ 2 * L (x + ε * v x))
      (2 * deriv v x * L x + v x * deriv L x) 0 := by
    convert hsq.mul hLcomp using 1
    simp only [zero_mul, add_zero, one_pow]
    ring
  -- Step 3: differentiate the Schwarzian cocycle terms (`O(ε)` linear and `O(ε^2)` quadratic).
  have hq3 : HasDerivAt (fun ε : ℝ ↦ (ε * iteratedDeriv 3 v x) / (1 + ε * deriv v x))
      (iteratedDeriv 3 v x) 0 := by
    have hn3 : HasDerivAt (fun ε : ℝ ↦ ε * iteratedDeriv 3 v x) (iteratedDeriv 3 v x) 0 := by
      convert (hasDerivAt_id' (0 : ℝ)).mul_const (iteratedDeriv 3 v x) using 1; ring
    convert hn3.div hden hden0 using 1; norm_num
  have hq2 : HasDerivAt (fun ε : ℝ ↦ ((ε * iteratedDeriv 2 v x) / (1 + ε * deriv v x)) ^ 2)
      0 0 := by
    have hn2 : HasDerivAt (fun ε : ℝ ↦ ε * iteratedDeriv 2 v x) (iteratedDeriv 2 v x) 0 := by
      convert (hasDerivAt_id' (0 : ℝ)).mul_const (iteratedDeriv 2 v x) using 1; ring
    convert (hn2.div hden hden0).pow 2 using 1; norm_num
  have hterm2 : HasDerivAt
      (fun ε : ℝ ↦ c * ((ε * iteratedDeriv 3 v x) / (1 + ε * deriv v x) -
        (3 / 2 : ℝ) * ((ε * iteratedDeriv 2 v x) / (1 + ε * deriv v x)) ^ 2))
      (c * iteratedDeriv 3 v x) 0 := by
    convert (hq3.sub (hq2.const_mul (3 / 2 : ℝ))).const_mul c using 1; ring
  rw [virasoroInfCoadjoint_apply]
  convert hterm1.add hterm2 using 1

private lemma deriv_virasoroInfCoadjoint (c : ℝ) {w L : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    deriv (virasoroInfCoadjoint c w L) x =
      2 * iteratedDeriv 2 w x * L x + 3 * deriv w x * deriv L x +
        w x * iteratedDeriv 2 L x + c * iteratedDeriv 4 w x := by
  rw [virasoroInfCoadjoint_def]
  have hw0 := hasDerivAt_of_contDiff_infty hw x
  have hL0 := hasDerivAt_of_contDiff_infty hL x
  have hw1 := hasDerivAt_deriv_infty hw x
  have hL1 := hasDerivAt_deriv_infty hL x
  have hw3 := hasDerivAt_iteratedDeriv_infty hw 3 x
  have hd : HasDerivAt
      (fun y : ℝ ↦ 2 * deriv w y * L y + w y * deriv L y + c * iteratedDeriv 3 w y)
      (((2 * iteratedDeriv 2 w x * L x + 2 * deriv w x * deriv L x) +
        (deriv w x * deriv L x + w x * iteratedDeriv 2 L x)) + c * iteratedDeriv 4 w x) x :=
    (((hw1.const_mul 2).mul hL0).add (hw0.mul hL1)).add (hw3.const_mul c)
  rw [hd.deriv]; ring

/-- **Virasoro coadjoint Lie algebra commutator identity**: applying the linear coadjoint action
$\delta_0(v)$ to $\delta_c(w)(L)$ minus its $(v \leftrightarrow w)$ transpose equals
$\delta_c([v, w])(L)$ (showing that $(L, c) \mapsto (\delta_c(v)(L), 0)$ is a Lie algebra
representation of the Witt algebra). -/
theorem virasoroInfCoadjoint_comm (c : ℝ) {v w L : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    virasoroInfCoadjoint 0 v (virasoroInfCoadjoint c w L) x -
      virasoroInfCoadjoint 0 w (virasoroInfCoadjoint c v L) x =
      virasoroInfCoadjoint c (wittBracket v w) L x := by
  simp only [virasoroInfCoadjoint_apply, zero_mul, add_zero, deriv_virasoroInfCoadjoint c hw hL,
    deriv_virasoroInfCoadjoint c hv hL, deriv_wittBracket hv hw,
    iteratedDeriv_three_wittBracket hv hw, wittBracket_apply]
  ring

/-- At central charge $c = 0$, `virasoroInfCoadjoint 0` is a Lie algebra representation of
`wittBracket` directly on smooth quadratic differentials. -/
theorem virasoroInfCoadjoint_zero_comm {v w L : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    virasoroInfCoadjoint 0 v (virasoroInfCoadjoint 0 w L) x -
      virasoroInfCoadjoint 0 w (virasoroInfCoadjoint 0 v L) x =
      virasoroInfCoadjoint 0 (wittBracket v w) L x :=
  virasoroInfCoadjoint_comm 0 hv hw hL x

/-- Affine-composition form of the Virasoro infinitesimal coadjoint commutator. -/
theorem virasoroInfCoadjoint_affine_comm (c : ℝ) {v w L : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    (virasoroInfCoadjoint c v (virasoroInfCoadjoint c w L) x - c * iteratedDeriv 3 v x) -
      (virasoroInfCoadjoint c w (virasoroInfCoadjoint c v L) x - c * iteratedDeriv 3 w x) =
      virasoroInfCoadjoint c (wittBracket v w) L x := by
  have h1 : ∀ u M : ℝ → ℝ,
      virasoroInfCoadjoint c u M x - c * iteratedDeriv 3 u x = virasoroInfCoadjoint 0 u M x :=
    fun u M ↦ by simp [virasoroInfCoadjoint_apply]
  rw [h1, h1]
  exact virasoroInfCoadjoint_comm c hv hw hL x

end VirasoroCoadjoint

section Witnesses

private lemma deriv_sinHalf (x : ℝ) :
    deriv (fun y : ℝ ↦ y + (1 / 2 : ℝ) * Real.sin y) x = 1 + (1 / 2 : ℝ) * Real.cos x := by
  have h := (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))
  exact h.deriv

/-- Concrete non-translation smooth circle diffeomorphism lift $f(x) = x + \frac{1}{2} \sin x$ in
`CircleDiffLift (2 * Real.pi)`. -/
noncomputable def sinHalfDiffLift : CircleDiffLift (2 * Real.pi) where
  toFun x := x + (1 / 2 : ℝ) * Real.sin x
  contDiff_toFun := by exact contDiff_id.add (contDiff_const.mul Real.contDiff_sin)
  add_period' x := by rw [Real.sin_add_two_pi]; ring
  deriv_pos' x := by
    rw [deriv_sinHalf]
    linarith [Real.neg_one_le_cos x]

@[simp, grind =]
theorem sinHalfDiffLift_apply (x : ℝ) :
    sinHalfDiffLift x = x + (1 / 2 : ℝ) * Real.sin x := by rfl

/-- The non-translation diffeomorphism lift $f(x) = x + \frac{1}{2} \sin x$ has nonzero Schwarzian
$S(f)(0) = -1 / 3$. -/
theorem schwarzian_sinHalfDiffLift_zero : schwarzian sinHalfDiffLift 0 = -1 / 3 := by
  let g : ℝ → ℝ := fun y ↦ y + (1 / 2 : ℝ) * Real.sin y
  have hd1 : deriv g = fun y : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos y := funext deriv_sinHalf
  have hd2 : deriv (deriv g) = fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.sin y := funext fun y ↦ by
    rw [hd1]
    have h : HasDerivAt (fun z : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos z)
        (0 + (1 / 2 : ℝ) * (-Real.sin y)) y :=
      (hasDerivAt_const y (1 : ℝ)).add ((Real.hasDerivAt_cos y).const_mul (1 / 2 : ℝ))
    rw [h.deriv]; ring
  have hd3 : iteratedDeriv 3 g 0 = -(1 / 2 : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, hd2]
    have h := (Real.hasDerivAt_sin 0).const_mul (-(1 / 2 : ℝ))
    rw [h.deriv, Real.cos_zero, mul_one]
  have hd20 : iteratedDeriv 2 g 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
    simp
  change schwarzian g 0 = -1 / 3
  rw [schwarzian_def, hd3, hd20, hd1]
  simp only [Real.cos_zero]
  norm_num

/-- `sinHalfDiffLift` is not equal to any rigid translation `CircleDiffLift.translation`. -/
theorem sinHalfDiffLift_ne_translation (a : ℝ) :
    sinHalfDiffLift ≠ CircleDiffLift.translation (2 * Real.pi) a := by
  intro h
  have h1 := congr_arg (fun f : CircleDiffLift (2 * Real.pi) ↦ schwarzian f 0) h
  rw [schwarzian_sinHalfDiffLift_zero, CircleDiffLift.schwarzian_translation] at h1
  norm_num at h1

/-- For any nonzero Schwarzian coefficient $c \ne 0$, the Virasoro coadjoint action of
`sinHalfDiffLift` moves the zero potential in `VirasoroPotential (2 * Real.pi) c`. -/
theorem smul_zero_potential_sinHalfDiffLift_ne {c : ℝ} (hc : c ≠ 0) :
    MulOpposite.op sinHalfDiffLift • VirasoroPotential.const (2 * Real.pi) c 0 ≠
      VirasoroPotential.const (2 * Real.pi) c 0 := by
  intro h
  have h0 := congr_arg (fun P : VirasoroPotential (2 * Real.pi) c ↦ P 0) h
  simp only [VirasoroPotential.smul_apply, VirasoroPotential.const_apply,
    virasoroCoadjointAction_apply, mul_zero, zero_add, schwarzian_sinHalfDiffLift_zero] at h0
  exact hc (by linarith)

end Witnesses

end Dynamics
