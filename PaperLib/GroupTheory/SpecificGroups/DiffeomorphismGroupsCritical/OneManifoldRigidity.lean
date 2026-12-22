/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Orientation, Fixed-Point Multipliers, and Kopell's Lemma in Dimension One

This module develops algebraic and dynamical rigidity results for homeomorphism and diffeomorphism
groups of one-dimensional manifolds and ordered spaces at critical regularity. All results are
proved under standard Lean axioms:

1. **Orientation sign and torsion rigidity**: strictly monotone self-homeomorphisms of a linearly
   ordered topological space $X$ form a torsion-free subgroup
   `PaperLib.Homeomorph.orientationPreservingSubgroup`. On a nontrivial densely ordered
   conditionally complete linear order with the order topology, every self-homeomorphism is
   strictly monotone or strictly antitone (`PaperLib.Homeomorph.orientationSignHom` into
   $\mathbb{Z}^\times$), forcing torsion elements to square to $1$ and finite subgroups to have
   size $\le 2$.
2. **Fixed-point multiplier and Thurston derived parabolicity**: differentiation at
   $p \in \mathbb{R}$ defines `PaperLib.Diffeomorph.derivAtFixHom` into $\mathbb{R}^\times$,
   forcing commutators in the stabilizer of $p$ in $\mathrm{Diff}^1(\mathbb{R})$ to satisfy
   $h'(p) = 1$.
3. **Kopell's lemma**: for commuting $C^1$ self-maps $f, g : [a, c] \to [a, c]$ ($a < b \le c$)
   with positive derivatives, $f(a) = a$, $f(x) < x$ on $(a, c]$, and $g(b) = b$, either Lipschitz
   regularity of $f'$ (`PaperLib.kopell_lemma_Icc`) or $\alpha$-Hölder regularity ($\alpha > 0$)
   with $f'(a) < 1$ (`PaperLib.kopell_lemma_Icc_of_derivWithin_lt_one`) forces $g = \mathrm{id}$
   on $[a, c]$.

## Main definitions

- `PaperLib.Homeomorph.orientationPreservingSubgroup`: the subgroup of strictly monotone
  self-homeomorphisms of a linearly ordered topological space.
- `PaperLib.Homeomorph.orientationSignHom`: the orientation sign homomorphism
  `(X ≃ₜ X) →* ℤˣ` on a nontrivial densely ordered conditionally complete linear order with the
  order topology.
- `PaperLib.Homeomorph.unitsIntSmoothHomReal`: the injective smooth action homomorphism
  `ℤˣ →* (ℝ ≃ₘ[ℝ] ℝ)` sending `-1` to `x ↦ -x`.
- `PaperLib.Diffeomorph.derivAtFixHom`: the fixed-point multiplier homomorphism sending each $C^1$
  self-diffeomorphism of $\mathbb{R}$ fixing $p$ to $f'(p) \in \mathbb{R}^\times$.
- `PaperLib.Diffeomorph.halfScaleDiffeomorph`, `PaperLib.Diffeomorph.sinPerturbDiffeomorph`:
  explicit smooth ($C^\infty$) non-commuting witnesses $x \mapsto x / 2$ and
  $x \mapsto x + \frac{1}{4}\sin(\pi x)$ on $\mathbb{R}$.

## Main results

- `PaperLib.Homeomorph.orientationPreservingSubgroup_def`,
  `PaperLib.Homeomorph.mem_orientationPreservingSubgroup_iff`,
  `PaperLib.Homeomorph.pow_eq_one_iff_of_mem_orientationPreservingSubgroup`,
  `PaperLib.Homeomorph.not_strictMono_and_strictAnti`,
  `PaperLib.Homeomorph.strictMono_or_strictAnti`,
  `PaperLib.Homeomorph.orientationSignHom_def`,
  `PaperLib.Homeomorph.orientationSignHom_eq_one_iff`,
  `PaperLib.Homeomorph.orientationSignHom_eq_neg_one_iff`,
  `PaperLib.Homeomorph.ker_orientationSignHom`,
  `PaperLib.Homeomorph.orientationPreservingSubgroup_normal`,
  `PaperLib.Homeomorph.sq_eq_one_of_isOfFinOrder`,
  `PaperLib.Homeomorph.injective_orientationSignHom_comp_of_isMulTorsion`,
  `PaperLib.Homeomorph.natCard_le_two_of_injective_homeomorph`,
  `PaperLib.Homeomorph.not_exists_injective_homeomorph_zmod_of_three_le`,
  `PaperLib.Homeomorph.not_exists_injective_homeomorph_kleinFour_real`,
  `PaperLib.Homeomorph.unitsIntSmoothHomReal_def`,
  `PaperLib.Homeomorph.unitsIntSmoothHomReal_apply`,
  `PaperLib.Homeomorph.unitsIntSmoothHomReal_injective`: orientation sign, torsion-freeness,
  and finite-subgroup rigidity on ordered continua and $\mathbb{R}$.
- `PaperLib.Diffeomorph.deriv_mul_deriv_symm_real`,
  `PaperLib.Diffeomorph.deriv_ne_zero_real`,
  `PaperLib.Diffeomorph.derivAtFixHom_def`,
  `PaperLib.Diffeomorph.val_derivAtFixHom`,
  `PaperLib.Diffeomorph.deriv_eq_one_of_mem_commutator_fixingSubgroup`: fixed-point multiplier
  calculus and Thurston derived parabolicity in dimension one.
- `PaperLib.kopell_lemma_Icc`, `PaperLib.kopell_lemma_Icc_of_derivWithin_lt_one`,
  `PaperLib.Diffeomorph.kopell_lemma`, `PaperLib.Diffeomorph.kopell_lemma_of_deriv_lt_one`,
  `PaperLib.Diffeomorph.halfScaleDiffeomorph_def`,
  `PaperLib.Diffeomorph.halfScaleDiffeomorph_apply`,
  `PaperLib.Diffeomorph.halfScaleDiffeomorph_symm_apply`,
  `PaperLib.Diffeomorph.strictMono_halfScaleDiffeomorph`,
  `PaperLib.Diffeomorph.sinPerturbDiffeomorph_def`,
  `PaperLib.Diffeomorph.sinPerturbDiffeomorph_apply`,
  `PaperLib.Diffeomorph.strictMono_sinPerturbDiffeomorph`,
  `PaperLib.Diffeomorph.sinPerturbDiffeomorph_zero`,
  `PaperLib.Diffeomorph.sinPerturbDiffeomorph_one`,
  `PaperLib.Diffeomorph.sinPerturbDiffeomorph_one_half_ne`,
  `PaperLib.Diffeomorph.not_commute_halfScaleDiffeomorph_sinPerturbDiffeomorph`: Kopell's lemma
  for $C^{1,\mathrm{Lip}}$ and hyperbolic $C^{1,\alpha}$ contractions and smooth non-commuting
  witnesses.

## References

- N. Kopell, *Commuting diffeomorphisms*, in *Global Analysis* (Proc. Sympos. Pure Math.,
  Vol. XIV, Berkeley, Calif., 1968), Amer. Math. Soc., Providence, RI, 1970, pp. 165–184,
  doi:10.1090/pspum/014/0270396.
- A. Navas, *Groups of Circle Diffeomorphisms*, Chicago Lectures in Mathematics, University of
  Chicago Press, Chicago, 2011, ISBN 9780226569512,
  doi:10.7208/chicago/9780226569505.001.0001.
- S.-h. Kim and T. Koberda, *Structure and Regularity of Group Actions on One-Manifolds*,
  Springer International Publishing, 2021, ISBN 9783030890056,
  doi:10.1007/978-3-030-89006-3.

## Tags

one-manifold rigidity, homeomorphism group, Kopell lemma, fixed-point multiplier, orientation
-/

public section

open scoped Manifold ContDiff NNReal Topology

namespace PaperLib

namespace Homeomorph

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

private lemma pow_apply_eq_iterate (f : X ≃ₜ X) (n : ℕ) (x : X) : (f ^ n) x = (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', _root_.Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

end TopologicalSpace

private lemma strictMono_iterate_lt {Y : Type*} [Preorder Y] {g : Y → Y} (hg : StrictMono g)
    {y : Y} (hy : g y < y) {k : ℕ} (hk : 0 < k) : g^[k] y < y := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hy
    · exact Function.iterate_succ_apply' g k y ▸ (hg (ih (Nat.pos_of_ne_zero hk0))).trans hy

section LinearOrder

variable {X : Type*} [LinearOrder X] [TopologicalSpace X]

variable (X) in
/-- The subgroup of strictly monotone (orientation-preserving) self-homeomorphisms of a linearly
ordered topological space $X$. -/
def orientationPreservingSubgroup : Subgroup (X ≃ₜ X) where
  carrier := {f : X ≃ₜ X | StrictMono f}
  mul_mem' hf hg := hf.comp hg
  one_mem' := strictMono_id
  inv_mem' {f} hf x y hxy := by
    by_contra h
    exact not_lt_of_ge (by simpa using hf.monotone (le_of_not_gt h)) hxy

variable (X) in
/-- Explicit carrier description of `orientationPreservingSubgroup`. -/
theorem orientationPreservingSubgroup_def :
    (orientationPreservingSubgroup X : Set (X ≃ₜ X)) = {f : X ≃ₜ X | StrictMono f} := (rfl)

/-- A self-homeomorphism belongs to `orientationPreservingSubgroup X` iff it is strictly
monotone. -/
@[simp, grind =]
theorem mem_orientationPreservingSubgroup_iff {f : X ≃ₜ X} :
    f ∈ orientationPreservingSubgroup X ↔ StrictMono f := Iff.rfl

/-- An orientation-preserving self-homeomorphism of a linearly ordered topological space has no
nontrivial finite-order powers: for $n \ne 0$, $f^n = 1$ if and only if $f = 1$. -/
theorem pow_eq_one_iff_of_mem_orientationPreservingSubgroup {f : X ≃ₜ X}
    (hf : f ∈ orientationPreservingSubgroup X) {n : ℕ} (hn : n ≠ 0) :
    f ^ n = 1 ↔ f = 1 := by
  rw [mem_orientationPreservingSubgroup_iff] at hf
  refine ⟨fun hfn ↦ ?_, fun hf1 ↦ by rw [hf1, one_pow]⟩
  ext x
  simp only [_root_.Homeomorph.one_apply]
  have hiter : (⇑f)^[n] x = x := by
    rw [← pow_apply_eq_iterate, hfn, _root_.Homeomorph.one_apply]
  rcases lt_trichotomy (f x) x with hlt | heq | hgt
  · exact False.elim ((strictMono_iterate_lt hf hlt (Nat.pos_of_ne_zero hn)).ne hiter)
  · exact heq
  · have hfx' : f⁻¹ x < x := hf.lt_iff_lt.mp (by simpa using hgt)
    have hiter' : (⇑(f⁻¹))^[n] x = x := by
      rw [← pow_apply_eq_iterate, inv_pow, hfn, inv_one, _root_.Homeomorph.one_apply]
    exact False.elim ((strictMono_iterate_lt ((orientationPreservingSubgroup X).inv_mem hf)
      hfx' (Nat.pos_of_ne_zero hn)).ne hiter')

/-- On a nontrivial linearly ordered topological space, no self-homeomorphism is simultaneously
strictly monotone and strictly antitone. -/
theorem not_strictMono_and_strictAnti [Nontrivial X] (f : X ≃ₜ X) :
    ¬ (StrictMono f ∧ StrictAnti f) := by
  rintro ⟨hm, ha⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_lt X
  exact lt_asymm (hm hxy) (ha hxy)

end LinearOrder

section OrderTopology

variable {X : Type*} [ConditionallyCompleteLinearOrder X] [DenselyOrdered X]
  [TopologicalSpace X] [OrderTopology X]

/-- Every self-homeomorphism of a densely ordered conditionally complete linear order with the
order topology is either strictly monotone or strictly antitone. -/
theorem strictMono_or_strictAnti (f : X ≃ₜ X) : StrictMono f ∨ StrictAnti f :=
  f.continuous.strictMono_of_inj f.injective

variable (X) in
/-- The orientation sign homomorphism from the self-homeomorphism group of a nontrivial densely
ordered conditionally complete linear order with the order topology to $\mathbb{Z}^\times$,
sending strictly monotone homeomorphisms to $1$ and strictly antitone homeomorphisms to $-1$. -/
noncomputable def orientationSignHom [Nontrivial X] : (X ≃ₜ X) →* ℤˣ where
  toFun f := @ite _ (StrictMono f) (Classical.propDecidable _) 1 (-1)
  map_one' := by
    change @ite _ (StrictMono (1 : X ≃ₜ X)) (Classical.propDecidable _) 1 (-1) = 1
    have h1 : StrictMono (1 : X ≃ₜ X) := strictMono_id
    split_ifs; rfl
  map_mul' f g := by
    have hnot (h : X ≃ₜ X) (ha : StrictAnti h) : ¬ StrictMono h := fun hm ↦
      not_strictMono_and_strictAnti h ⟨hm, ha⟩
    change @ite _ (StrictMono (f * g)) (Classical.propDecidable _) 1 (-1) =
      @ite _ (StrictMono f) (Classical.propDecidable _) 1 (-1) *
        @ite _ (StrictMono g) (Classical.propDecidable _) 1 (-1)
    rcases strictMono_or_strictAnti f with hf | hf <;>
      rcases strictMono_or_strictAnti g with hg | hg
    · have : StrictMono (f * g) := hf.comp hg; split_ifs; rfl
    · have := hnot g hg; have := hnot (f * g) (hf.comp_strictAnti hg); split_ifs; rfl
    · have := hnot f hf; have := hnot (f * g) (hf.comp_strictMono hg); split_ifs; rfl
    · have := hnot f hf; have := hnot g hg; have : StrictMono (f * g) := hf.comp hg
      split_ifs; rfl

/-- Explicit conditional formula for `orientationSignHom`. -/
theorem orientationSignHom_def [Nontrivial X] (f : X ≃ₜ X) :
    orientationSignHom X f = @ite _ (StrictMono f) (Classical.propDecidable _) 1 (-1) := (rfl)

/-- `orientationSignHom X f` equals $1$ if and only if $f$ is strictly monotone. -/
@[simp]
theorem orientationSignHom_eq_one_iff [Nontrivial X] {f : X ≃ₜ X} :
    orientationSignHom X f = 1 ↔ StrictMono f := by
  rw [orientationSignHom_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp [Units.ext_iff]) h

/-- `orientationSignHom X f` equals $-1$ if and only if $f$ is strictly antitone. -/
@[simp]
theorem orientationSignHom_eq_neg_one_iff [Nontrivial X] {f : X ≃ₜ X} :
    orientationSignHom X f = -1 ↔ StrictAnti f := by
  rcases strictMono_or_strictAnti f with hf | hf
  · have hna : ¬ StrictAnti f := fun ha ↦ not_strictMono_and_strictAnti f ⟨hf, ha⟩
    rw [orientationSignHom_eq_one_iff.mpr hf]
    exact iff_of_false (by simp [Units.ext_iff]) hna
  · have hnm : ¬ StrictMono f := fun hm ↦ not_strictMono_and_strictAnti f ⟨hm, hf⟩
    rw [orientationSignHom_def]; split_ifs
    exact iff_of_true rfl hf

/-- The kernel of `orientationSignHom X` is `orientationPreservingSubgroup X`. -/
@[simp]
theorem ker_orientationSignHom [Nontrivial X] :
    (orientationSignHom X).ker = orientationPreservingSubgroup X := by
  ext f; simp [MonoidHom.mem_ker]

/-- The orientation-preserving subgroup of self-homeomorphisms is normal. -/
instance orientationPreservingSubgroup_normal [Nontrivial X] :
    (orientationPreservingSubgroup X).Normal :=
  ker_orientationSignHom (X := X) ▸ (orientationSignHom X).normal_ker

/-- Every finite-order self-homeomorphism of a nontrivial densely ordered conditionally complete
linear order with the order topology has order dividing $2$. -/
theorem sq_eq_one_of_isOfFinOrder [Nontrivial X] {f : X ≃ₜ X} (hf : IsOfFinOrder f) :
    f ^ 2 = 1 := by
  have hmem : f ^ 2 ∈ orientationPreservingSubgroup X := by
    rw [← ker_orientationSignHom, MonoidHom.mem_ker, map_pow, Int.units_sq]
  obtain ⟨n, hn_pos, hfn⟩ := isOfFinOrder_iff_pow_eq_one.mp (hf.pow (n := 2))
  exact (pow_eq_one_iff_of_mem_orientationPreservingSubgroup hmem hn_pos.ne').mp hfn

/-- Composing an injective homomorphism from a torsion group into the self-homeomorphism group with
`orientationSignHom` remains injective. -/
theorem injective_orientationSignHom_comp_of_isMulTorsion [Nontrivial X] {G : Type*} [Group G]
    (hG : IsMulTorsion G) {φ : G →* (X ≃ₜ X)} (hφ : Function.Injective φ) :
    Function.Injective ((orientationSignHom X).comp φ) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, ker_orientationSignHom] at hg
  obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp (φ.isOfFinOrder (hG g))
  have hφg := (pow_eq_one_iff_of_mem_orientationPreservingSubgroup hg hn_pos.ne').mp hgn
  exact hφ (hφg.trans (map_one φ).symm)

/-- Every finite group admitting an injective homomorphism into the self-homeomorphism group of a
nontrivial densely ordered conditionally complete linear order with the order topology has
cardinality at most $2$. -/
theorem natCard_le_two_of_injective_homeomorph [Nontrivial X] {G : Type*} [Group G] [Finite G]
    {φ : G →* (X ≃ₜ X)} (hφ : Function.Injective φ) : Nat.card G ≤ 2 := by
  have hinj := injective_orientationSignHom_comp_of_isMulTorsion isMulTorsion_of_finite hφ
  have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective _ hinj
  simpa using hle

end OrderTopology

/-- For $n \ge 3$, the cyclic group $\mathbb{Z}/n\mathbb{Z}$ admits no injective group homomorphism
into $\mathrm{Homeo}(\mathbb{R})$. -/
theorem not_exists_injective_homeomorph_zmod_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ φ : Multiplicative (ZMod n) →* (ℝ ≃ₜ ℝ), Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have : NeZero n := ⟨by omega⟩
  have hle := natCard_le_two_of_injective_homeomorph hφ
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  omega

/-- The Klein four-group $\mathbb{Z}^\times \times \mathbb{Z}^\times$ admits no injective group
homomorphism into $\mathrm{Homeo}(\mathbb{R})$. -/
theorem not_exists_injective_homeomorph_kleinFour_real :
    ¬ ∃ φ : (ℤˣ × ℤˣ) →* (ℝ ≃ₜ ℝ), Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have hle := natCard_le_two_of_injective_homeomorph hφ
  simp at hle

/-- Smooth group homomorphism $\mathbb{Z}^\times \to \mathrm{Diff}^\infty(\mathbb{R})$ sending $1$
to the identity and $-1$ to $x \mapsto -x$, witnessing sharpness of the bound $\le 2$ on finite
subgroups of $\mathrm{Homeo}(\mathbb{R})$. -/
noncomputable def unitsIntSmoothHomReal : ℤˣ →* (ℝ ≃ₘ[ℝ] ℝ) where
  toFun u := if u = 1 then Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞
    else (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  map_one' := rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> ext x <;> simp

/-- Explicit definition of `unitsIntSmoothHomReal`. -/
theorem unitsIntSmoothHomReal_def (u : ℤˣ) :
    unitsIntSmoothHomReal u = if u = 1 then Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞
      else (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph := (rfl)

/-- `unitsIntSmoothHomReal u` acts on $x \in \mathbb{R}$ as multiplication by $(u : \mathbb{Z})$. -/
@[simp]
theorem unitsIntSmoothHomReal_apply (u : ℤˣ) (x : ℝ) :
    unitsIntSmoothHomReal u x = (u : ℤ) * x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitsIntSmoothHomReal_def]

/-- The smooth action homomorphism `unitsIntSmoothHomReal` is injective. -/
theorem unitsIntSmoothHomReal_injective : Function.Injective unitsIntSmoothHomReal := by
  intro u v huv
  have h1 := congr_arg (fun f : ℝ ≃ₘ[ℝ] ℝ ↦ f 1) huv
  simp only [unitsIntSmoothHomReal_apply, mul_one] at h1
  exact Units.ext (Int.cast_injective h1)

end Homeomorph

namespace Diffeomorph

section Multiplier

/-- For any $C^1$ self-diffeomorphism $f$ of $\mathbb{R}$ and $x \in \mathbb{R}$, the derivatives
of $f$ at $x$ and of $f^{-1}$ at $f(x)$ multiply to $1$. -/
theorem deriv_mul_deriv_symm_real (f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (x : ℝ) :
    deriv f x * deriv f.symm (f x) = 1 := by
  have hf : Differentiable ℝ f := f.contDiff.differentiable one_ne_zero
  have hfs : Differentiable ℝ f.symm := f.symm.contDiff.differentiable one_ne_zero
  have hcomp : HasDerivAt (f.symm ∘ f) (deriv f.symm (f x) * deriv f x) x :=
    (hfs (f x)).hasDerivAt.comp x (hf x).hasDerivAt
  have hid : HasDerivAt (f.symm ∘ f) 1 x :=
    (funext f.symm_apply_apply : f.symm ∘ f = id) ▸ hasDerivAt_id x
  exact mul_comm (deriv f x) (deriv f.symm (f x)) ▸ hcomp.unique hid

/-- The derivative of a $C^1$ self-diffeomorphism of $\mathbb{R}$ vanishes nowhere. -/
theorem deriv_ne_zero_real (f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (x : ℝ) : deriv f x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (deriv_mul_deriv_symm_real f x)

/-- Fixed-point multiplier group homomorphism sending each $C^1$ self-diffeomorphism of $\mathbb{R}$
fixing $p$ to its nonzero derivative $f'(p) \in \mathbb{R}^\times$. -/
noncomputable def derivAtFixHom (p : ℝ) :
    _root_.fixingSubgroup (ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {p} →* ℝˣ where
  toFun f := Units.mk0 (deriv (f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) p) (deriv_ne_zero_real _ p)
  map_one' := by ext; simp [_root_.Diffeomorph.coe_one]
  map_mul' f g := by
    ext
    have hf := (f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).contDiff.differentiable one_ne_zero
    have hg := (g : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).contDiff.differentiable one_ne_zero
    have hgp := _root_.Diffeomorph.apply_eq_of_mem_fixingSubgroup g.property (Set.mem_singleton p)
    simp only [Subgroup.coe_mul, Units.val_mk0, Units.val_mul]
    rw [_root_.Diffeomorph.coe_mul, deriv_comp p (hf _) (hg p), hgp, mul_comm]

/-- Explicit definition of `derivAtFixHom`. -/
theorem derivAtFixHom_def (p : ℝ) (f : _root_.fixingSubgroup (ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {p}) :
    derivAtFixHom p f = Units.mk0 (deriv (f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) p) (deriv_ne_zero_real _ p) :=
  (rfl)

/-- Coercing `derivAtFixHom p f` to $\mathbb{R}$ yields `deriv f p`. -/
@[simp]
theorem val_derivAtFixHom (p : ℝ) (f : _root_.fixingSubgroup (ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {p}) :
    ((derivAtFixHom p f : ℝˣ) : ℝ) = deriv (f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) p := (rfl)

/-- Every element of the commutator subgroup of the stabilizer of $p$ in
$\mathrm{Diff}^1(\mathbb{R})$ fixes $p$ with derivative $1$ (Thurston derived parabolicity in
dimension one). -/
theorem deriv_eq_one_of_mem_commutator_fixingSubgroup {p : ℝ} {h : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ}
    (hh : h ∈ ⁅_root_.fixingSubgroup (ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {p},
      _root_.fixingSubgroup (ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {p}⁆) :
    h p = p ∧ deriv h p = 1 := by
  let H := _root_.fixingSubgroup (ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {p}
  have hsub : ⁅H, H⁆ ≤ (derivAtFixHom p).ker.map H.subtype := by
    rw [Subgroup.commutator_le]
    intro f hf g hg
    let u : H := ⟨f, hf⟩; let v : H := ⟨g, hg⟩
    refine ⟨u * v * u⁻¹ * v⁻¹, ?_, by simp [u, v, commutatorElement_def]⟩
    change derivAtFixHom p (u * v * u⁻¹ * v⁻¹) = 1
    ext
    simp only [map_mul, map_inv, Units.val_mul, Units.val_one, Units.val_inv_eq_inv_val]
    have hu := Units.ne_zero (derivAtFixHom p u); have hv := Units.ne_zero (derivAtFixHom p v)
    field_simp
  obtain ⟨⟨h', hh'H⟩, hh'ker, rfl⟩ := hsub hh
  refine ⟨_root_.Diffeomorph.apply_eq_of_mem_fixingSubgroup hh'H (Set.mem_singleton p), ?_⟩
  change derivAtFixHom p ⟨h', hh'H⟩ = 1 at hh'ker
  simpa using congr_arg (Units.val : ℝˣ → ℝ) hh'ker

end Multiplier
end Diffeomorph

section KopellIcc

private lemma strictMonoOn_Icc_of_derivWithin_pos {a c : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin f (Set.Icc a c) x) :
    StrictMonoOn f (Set.Icc a c) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a c) hf_cont fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hf_pos x (Set.Ioo_subset_Icc_self hx)

private lemma strictMonoOn_iterate {s : Set ℝ} {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f s s) (hf_mono : StrictMonoOn f s) (n : ℕ) :
    StrictMonoOn f^[n] s := by
  induction n with
  | zero => exact fun _ _ _ _ h ↦ h
  | succ n ih =>
    intro x hx y hy hxy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf_mono (hf_maps.iterate n hx) (hf_maps.iterate n hy) (ih hx hy hxy)

private lemma contDiffOn_iterate {s : Set ℝ} {f : ℝ → ℝ} {k : ℕ∞ω}
    (hf_maps : Set.MapsTo f s s) (hf_diff : ContDiffOn ℝ k f s) (n : ℕ) :
    ContDiffOn ℝ k f^[n] s := by
  induction n with
  | zero => exact contDiffOn_id
  | succ n ih => rw [Function.iterate_succ']; exact hf_diff.comp ih (hf_maps.iterate n)

private lemma iterate_comp_eq_of_eqOn {s : Set ℝ} {u v : ℝ → ℝ}
    (hu : Set.MapsTo u s s) (hcomm : Set.EqOn (u ∘ v) (v ∘ u) s) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    u^[n] (v x) = v (u^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hcomm (hu.iterate n hx)

private lemma mapsTo_Icc_of_contracting {a c : ℝ} (hac : a < c) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Icc a c)) (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) :
    Set.MapsTo f (Set.Icc a c) (Set.Icc a c) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [hfa]; exact ⟨le_rfl, hac.le⟩
  · exact ⟨hfa ▸ (hf_mono ⟨le_rfl, hac.le⟩ hx hax).le, (hfc x ⟨hax, hx.2⟩).le.trans hx.2⟩

private lemma antitone_iterate_of_contracting {a c : ℝ} {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f (Set.Icc a c) (Set.Icc a c)) (hfa : f a = a)
    (hfc : ∀ x ∈ Set.Ioc a c, f x < x) {x : ℝ} (hx : x ∈ Set.Icc a c) :
    Antitone (fun j : ℕ ↦ f^[j] x) :=
  antitone_nat_of_succ_le fun j ↦ by
    have hj := hf_maps.iterate j hx; rw [Function.iterate_succ_apply']
    exact (eq_or_lt_of_le hj.1).elim (fun h ↦ by rw [← h, hfa]) fun h ↦ (hfc _ ⟨h, hj.2⟩).le

private lemma tendsto_iterate_atTop_of_contracting {a c : ℝ} {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f (Set.Icc a c) (Set.Icc a c)) (hf_cont : ContinuousOn f (Set.Icc a c))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) {x : ℝ} (hx : x ∈ Set.Icc a c) :
    Filter.Tendsto (fun j : ℕ ↦ f^[j] x) Filter.atTop (𝓝 a) := by
  have hmem (j : ℕ) := hf_maps.iterate j hx
  have hbdd : BddBelow (Set.range fun j : ℕ ↦ f^[j] x) :=
    ⟨a, by rintro _ ⟨j, rfl⟩; exact (hmem j).1⟩
  let L := ⨅ j : ℕ, f^[j] x
  have htend := tendsto_atTop_ciInf (antitone_iterate_of_contracting hf_maps hfa hfc hx) hbdd
  have hL_mem : L ∈ Set.Icc a c := ⟨le_ciInf fun j ↦ (hmem j).1, (ciInf_le hbdd 0).trans hx.2⟩
  have htend_in : Filter.Tendsto (fun j : ℕ ↦ f^[j] x) Filter.atTop (𝓝[Set.Icc a c] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Filter.Eventually.of_forall hmem⟩
  have hfL_tend : Filter.Tendsto (fun j : ℕ ↦ f^[j + 1] x) Filter.atTop (𝓝 (f L)) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      (hf_cont L hL_mem).tendsto.comp htend_in
  have hfL_eq : f L = L :=
    tendsto_nhds_unique hfL_tend (htend.comp (Filter.tendsto_add_atTop_nat 1))
  exact ((eq_or_lt_of_le hL_mem.1).elim Eq.symm
    fun hgt ↦ False.elim ((hfc L ⟨hgt, hL_mem.2⟩).ne hfL_eq)) ▸ htend

private lemma kopell_Icc_one_le_mul_deriv {a b c K : ℝ} (hab : a < b) (hbc : b ≤ c)
    {f h : ℝ → ℝ} (hf_maps : Set.MapsTo f (Set.Icc a c) (Set.Icc a c))
    (hf_diff : ContDiffOn ℝ 1 f (Set.Icc a c)) (hh_diff : ContDiffOn ℝ 1 h (Set.Icc a c))
    (hf_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin f (Set.Icc a c) x)
    (hh_mono : StrictMonoOn h (Set.Icc a c)) (hh_comm : Set.EqOn (f ∘ h) (h ∘ f) (Set.Icc a c))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) (hha : h a = a) (hhb : h b = b)
    (hprod : ∀ (n : ℕ) (x y : ℝ), x ∈ Set.Icc (f b) b → y ∈ Set.Icc (f b) b →
      (∏ j ∈ Finset.range n, derivWithin f (Set.Icc a c) (f^[j] x)) ≤
        K * (∏ j ∈ Finset.range n, derivWithin f (Set.Icc a c) (f^[j] y)))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (f b) b) : 1 ≤ K * deriv h ξ := by
  have hac : a < c := hab.trans_le hbc
  let df := derivWithin f (Set.Icc a c); let dh := derivWithin h (Set.Icc a c)
  have hf_mono := strictMonoOn_Icc_of_derivWithin_pos hf_diff.continuousOn hf_pos
  have hf_Ioo : Set.MapsTo f (Set.Ioo a c) (Set.Ioo a c) := fun x hx ↦
    ⟨hfa ▸ hf_mono ⟨le_rfl, hac.le⟩ (Set.Ioo_subset_Icc_self hx) hx.1,
      (hfc x ⟨hx.1, hx.2.le⟩).trans hx.2⟩
  have hfb_gt_a : a < f b := hfa ▸ hf_mono ⟨le_rfl, hac.le⟩ ⟨hab.le, hbc⟩ hab
  have hh_fb : h (f b) = f b := (hh_comm ⟨hab.le, hbc⟩).symm.trans (congr_arg f hhb)
  have hu_mem (n : ℕ) : f^[n] b ∈ Set.Ioc a c := by
    rcases n with _ | m
    · exact ⟨hab, hbc⟩
    · have hm := hf_Ioo.iterate m ⟨hfb_gt_a, (hfc b ⟨hab, hbc⟩).trans_le hbc⟩
      exact Function.iterate_succ_apply f m b ▸ ⟨hm.1, hm.2.le⟩
  have hdha : derivWithin h (Set.Icc a c) a = 1 := by
    have hu_nhds : Filter.Tendsto (fun n : ℕ ↦ f^[n] b) Filter.atTop (𝓝[Set.Icc a c \ {a}] a) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_iterate_atTop_of_contracting hf_maps hf_diff.continuousOn hfa hfc ⟨hab.le, hbc⟩,
          Filter.Eventually.of_forall fun n ↦
            ⟨⟨(hu_mem n).1.le, (hu_mem n).2⟩, Set.mem_singleton_iff.not.mpr (hu_mem n).1.ne'⟩⟩
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hh_diff.differentiableOn_one a ⟨le_rfl, hac.le⟩).hasDerivWithinAt).comp hu_nhds
    have hone : (slope h a ∘ fun n : ℕ ↦ f^[n] b) = fun _ : ℕ ↦ (1 : ℝ) := funext fun n ↦ by
      have hfix : h (f^[n] b) = f^[n] b :=
        (iterate_comp_eq_of_eqOn hf_maps hh_comm n ⟨hab.le, hbc⟩).symm.trans (congr_arg f^[n] hhb)
      simp [slope_def_field, hfix, hha, div_self (sub_ne_zero.mpr (hu_mem n).1.ne')]
    exact tendsto_nhds_unique (hone ▸ hslope) tendsto_const_nhds
  have hstep_deriv : ∀ {v : ℝ}, v ∈ Set.Ioo a c → h v ∈ Set.Ioo a c →
      df (h v) * dh v = dh (f v) * df v := fun {v} hv hhv ↦ by
    have hfv : f v ∈ Set.Ioo a c := hf_Ioo hv
    have hnhds {z : ℝ} (hz : z ∈ Set.Ioo a c) := Icc_mem_nhds hz.1 hz.2
    have hev : (f ∘ h) =ᶠ[𝓝 v] (h ∘ f) := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv)
      fun z hz ↦ hh_comm (Set.Ioo_subset_Icc_self hz)
    simp only [df, dh, derivWithin_of_mem_nhds (hnhds hv), derivWithin_of_mem_nhds (hnhds hhv),
      derivWithin_of_mem_nhds (hnhds hfv)]
    simpa only [deriv_comp v (hf_diff.differentiableOn_one.differentiableAt (hnhds hhv))
        (hh_diff.differentiableOn_one.differentiableAt (hnhds hv)),
      deriv_comp v (hh_diff.differentiableOn_one.differentiableAt (hnhds hfv))
        (hf_diff.differentiableOn_one.differentiableAt (hnhds hv))] using hev.deriv_eq
  have hξ_Ioo : ξ ∈ Set.Ioo a c := ⟨hfb_gt_a.trans hξ.1, hξ.2.trans_le hbc⟩
  have hξ_ac : ξ ∈ Set.Icc a c := Set.Ioo_subset_Icc_self hξ_Ioo
  have hhξ_fb : h ξ ∈ Set.Ioo (f b) b :=
    ⟨hh_fb ▸ hh_mono (hf_maps ⟨hab.le, hbc⟩) hξ_ac hξ.1, hhb ▸ hh_mono hξ_ac ⟨hab.le, hbc⟩ hξ.2⟩
  have hhξ_Ioo : h ξ ∈ Set.Ioo a c := ⟨hfb_gt_a.trans hhξ_fb.1, hhξ_fb.2.trans_le hbc⟩
  have hchain (n : ℕ) : (∏ j ∈ Finset.range n, df (f^[j] (h ξ))) * deriv h ξ =
      dh (f^[n] ξ) * (∏ j ∈ Finset.range n, df (f^[j] ξ)) := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)]
    induction n with
    | zero => simp [dh]
    | succ n ih =>
      have hhv_n : h (f^[n] ξ) ∈ Set.Ioo a c :=
        iterate_comp_eq_of_eqOn hf_maps hh_comm n hξ_ac ▸ hf_Ioo.iterate n hhξ_Ioo
      have hstep := hstep_deriv (hf_Ioo.iterate n hξ_Ioo) hhv_n
      rw [← iterate_comp_eq_of_eqOn hf_maps hh_comm n hξ_ac] at hstep
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Function.iterate_succ_apply']
      linear_combination (∏ j ∈ Finset.range n, df (f^[j] ξ)) * hstep + df (f^[n] (h ξ)) * ih
  have hdh_nn : 0 ≤ deriv h ξ := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)]
    exact hh_mono.monotoneOn.derivWithin_nonneg
  have hlower_n (n : ℕ) : dh (f^[n] ξ) ≤ K * deriv h ξ := by
    have hpu_pos : 0 < ∏ j ∈ Finset.range n, df (f^[j] ξ) :=
      Finset.prod_pos fun j _ ↦ hf_pos _ (hf_maps.iterate j hξ_ac)
    have h2 := mul_le_mul_of_nonneg_right
      (hprod n (h ξ) ξ (Set.Ioo_subset_Icc_self hhξ_fb) (Set.Ioo_subset_Icc_self hξ)) hdh_nn
    exact le_of_mul_le_mul_left (by linarith [hchain n]) hpu_pos
  have htend_in : Filter.Tendsto (fun n : ℕ ↦ f^[n] ξ) Filter.atTop (𝓝[Set.Icc a c] a) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_iterate_atTop_of_contracting hf_maps hf_diff.continuousOn hfa hfc hξ_ac,
        Filter.Eventually.of_forall fun n ↦ hf_maps.iterate n hξ_ac⟩
  have htend_dh := (hh_diff.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl a
    ⟨le_rfl, hac.le⟩).tendsto.comp htend_in
  rw [hdha] at htend_dh; exact le_of_tendsto htend_dh (Filter.Eventually.of_forall hlower_n)

private lemma kopell_Icc_core {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) {f g : ℝ → ℝ}
    (hf_maps : Set.MapsTo f (Set.Icc a c) (Set.Icc a c))
    (hg_maps : Set.MapsTo g (Set.Icc a c) (Set.Icc a c))
    (hf_diff : ContDiffOn ℝ 1 f (Set.Icc a c)) (hg_diff : ContDiffOn ℝ 1 g (Set.Icc a c))
    (hf_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin f (Set.Icc a c) x)
    (hg_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin g (Set.Icc a c) x)
    (hcomm : Set.EqOn (f ∘ g) (g ∘ f) (Set.Icc a c))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) (hgb : g b = b)
    (hsum_ex : ∃ B : ℝ, ∀ (n : ℕ) (x y : ℝ), x ∈ Set.Icc (f b) b → y ∈ Set.Icc (f b) b →
      ∑ j ∈ Finset.range n,
        |derivWithin f (Set.Icc a c) (f^[j] x) - derivWithin f (Set.Icc a c) (f^[j] y)| ≤ B) :
    ∀ x ∈ Set.Icc a c, g x = x := by
  classical
  have hac : a < c := hab.trans_le hbc
  let df := derivWithin f (Set.Icc a c)
  have hf_mono := strictMonoOn_Icc_of_derivWithin_pos hf_diff.continuousOn hf_pos
  have hg_mono := strictMonoOn_Icc_of_derivWithin_pos hg_diff.continuousOn hg_pos
  have hga : g a = a := (eq_or_lt_of_le (hg_maps ⟨le_rfl, hac.le⟩).1).elim Eq.symm fun hgt ↦
    False.elim ((hfc _ ⟨hgt, (hg_maps ⟨le_rfl, hac.le⟩).2⟩).ne
      ((hcomm ⟨le_rfl, hac.le⟩).trans (congr_arg g hfa)))
  have hg_fb : g (f b) = f b := (hcomm ⟨hab.le, hbc⟩).symm.trans (congr_arg f hgb)
  have hsub_fb : Set.Icc (f b) b ⊆ Set.Icc a c :=
    Set.Icc_subset_Icc (hf_maps ⟨hab.le, hbc⟩).1 hbc
  obtain ⟨B, hsum⟩ := hsum_ex
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hac.le)
    (hf_diff.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl)
  let m₀ := df z₀; have hm₀_pos : 0 < m₀ := hf_pos z₀ hz₀_mem
  let K := Real.exp (B / m₀); have hK_pos : 0 < K := Real.exp_pos _
  have hprod (n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc (f b) b) (hy : y ∈ Set.Icc (f b) b) :
      (∏ j ∈ Finset.range n, df (f^[j] x)) ≤ K * (∏ j ∈ Finset.range n, df (f^[j] y)) := by
    have hx_m (j : ℕ) := hf_maps.iterate j (hsub_fb hx)
    have hy_m (j : ℕ) := hf_maps.iterate j (hsub_fb hy)
    have hpx : 0 < ∏ j ∈ Finset.range n, df (f^[j] x) :=
      Finset.prod_pos fun j _ ↦ hf_pos _ (hx_m j)
    have hpy : 0 < ∏ j ∈ Finset.range n, df (f^[j] y) :=
      Finset.prod_pos fun j _ ↦ hf_pos _ (hy_m j)
    have hstep_l (j : ℕ) : Real.log (df (f^[j] x)) - Real.log (df (f^[j] y)) ≤
        |df (f^[j] x) - df (f^[j] y)| * m₀⁻¹ := by
      have hq_ge : m₀ ≤ df (f^[j] y) := hz₀_min (hy_m j)
      have hp_pos : 0 < df (f^[j] x) := hf_pos _ (hx_m j)
      have hq_pos : 0 < df (f^[j] y) := hm₀_pos.trans_le hq_ge
      rw [← div_eq_mul_inv, ← Real.log_div hp_pos.ne' hq_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)).trans
        ((div_sub_one hq_pos.ne').le.trans ((div_le_div_of_nonneg_right (le_abs_self _)
          hq_pos.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm₀_pos hq_ge)))
    have hlog : Real.log (∏ j ∈ Finset.range n, df (f^[j] x)) -
        Real.log (∏ j ∈ Finset.range n, df (f^[j] y)) ≤ B / m₀ := by
      rw [Real.log_prod fun j _ ↦ (hf_pos _ (hx_m j)).ne',
        Real.log_prod fun j _ ↦ (hf_pos _ (hy_m j)).ne', ← Finset.sum_sub_distrib]
      exact ((Finset.sum_le_sum fun j _ ↦ hstep_l j).trans_eq
        (by rw [← Finset.sum_mul, div_eq_mul_inv])).trans
        (div_le_div_of_nonneg_right (hsum n x y hx hy) hm₀_pos.le)
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_sub, Real.exp_log hpx, Real.exp_log hpy, div_le_iff₀ hpy] at hexp
  have hg_id_on_J (w₀ : ℝ) (hw₀ : w₀ ∈ Set.Icc (f b) b) : g w₀ = w₀ := by
    by_contra hw_ne
    have hw₀_Ioo : w₀ ∈ Set.Ioo (f b) b :=
      ⟨lt_of_le_of_ne hw₀.1 (by rintro rfl; exact hw_ne hg_fb),
       lt_of_le_of_ne hw₀.2 (by rintro rfl; exact hw_ne hgb)⟩
    have hgw₀_Ioo : g w₀ ∈ Set.Ioo (f b) b :=
      ⟨hg_fb ▸ hg_mono (hf_maps ⟨hab.le, hbc⟩) (hsub_fb hw₀) hw₀_Ioo.1,
       hgb ▸ hg_mono (hsub_fb hw₀) ⟨hab.le, hbc⟩ hw₀_Ioo.2⟩
    let p := min w₀ (g w₀); let q := max w₀ (g w₀)
    have hpq : p < q := (lt_or_gt_of_ne (Ne.symm hw_ne)).elim
      (fun h ↦ by simp [p, q, h, h.le]) (fun h ↦ by simp [p, q, h, h.le])
    have hpq_in : f b < p ∧ q < b := ⟨lt_min hw₀_Ioo.1 hgw₀_Ioo.1, max_lt hw₀_Ioo.2 hgw₀_Ioo.2⟩
    have hsub_pq : Set.Icc p q ⊆ Set.Icc a c :=
      (Set.Icc_subset_Icc hpq_in.1.le hpq_in.2.le).trans hsub_fb
    have hstep (r : ℕ) : q - p ≤ K * (g^[r] q - g^[r] p) := by
      have hr_diff := contDiffOn_iterate hg_maps hg_diff r
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope g^[r] hpq
        (hr_diff.continuousOn.mono hsub_pq)
        (hr_diff.differentiableOn_one.mono (Set.Ioo_subset_Icc_self.trans hsub_pq))
      have hdist := kopell_Icc_one_le_mul_deriv hab hbc hf_maps hf_diff hr_diff hf_pos
        (strictMonoOn_iterate hg_maps hg_mono r)
        (fun x hx ↦ (iterate_comp_eq_of_eqOn hg_maps hcomm.symm r hx).symm)
        hfa hfc (Function.iterate_fixed hga r) (Function.iterate_fixed hgb r) hprod
        ⟨hpq_in.1.trans hξ_mem.1, hξ_mem.2.trans hpq_in.2⟩
      rwa [hξ_eq, mul_div_assoc', le_div_iff₀ (sub_pos.mpr hpq), one_mul] at hdist
    have hzr_mem (r : ℕ) : g^[r] w₀ ∈ Set.Icc (f b) b :=
      ⟨Function.iterate_fixed hg_fb r ▸ (strictMonoOn_iterate hg_maps hg_mono r).monotoneOn
          (hf_maps ⟨hab.le, hbc⟩) (hsub_fb hw₀) hw₀.1,
       Function.iterate_fixed hgb r ▸ (strictMonoOn_iterate hg_maps hg_mono r).monotoneOn
          (hsub_fb hw₀) ⟨hab.le, hbc⟩ hw₀.2⟩
    have hsum_le (R : ℕ) : ∑ r ∈ Finset.range R, (g^[r] q - g^[r] p) ≤ b - f b := by
      rcases lt_or_gt_of_ne (Ne.symm hw_ne) with hlt | hgt
      · have heq : (fun r : ℕ ↦ g^[r] q - g^[r] p) = fun r : ℕ ↦ g^[r + 1] w₀ - g^[r] w₀ := by
          ext r; simp [p, q, min_eq_left hlt.le, max_eq_right hlt.le, Function.iterate_succ_apply]
        rw [heq, Finset.sum_range_sub (fun r : ℕ ↦ g^[r] w₀) R, Function.iterate_zero_apply]
        linarith [(hzr_mem R).2, hw₀.1]
      · have heq : (fun r : ℕ ↦ g^[r] q - g^[r] p) = fun r : ℕ ↦ g^[r] w₀ - g^[r + 1] w₀ := by
          ext r; simp [p, q, min_eq_right hgt.le, max_eq_left hgt.le, Function.iterate_succ_apply]
        rw [heq, Finset.sum_range_sub' (fun r : ℕ ↦ g^[r] w₀) R, Function.iterate_zero_apply]
        linarith [hw₀.2, (hzr_mem R).1]
    obtain ⟨R, hR⟩ := exists_nat_gt (K * (b - f b) / (q - p))
    have hR_mul : K * (b - f b) < (R : ℝ) * (q - p) := (div_lt_iff₀ (sub_pos.mpr hpq)).mp hR
    have hR_const : (R : ℝ) * (q - p) = ∑ _r ∈ Finset.range R, (q - p) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hR_le : (R : ℝ) * (q - p) ≤ K * (b - f b) := (hR_const.le.trans
        (Finset.sum_le_sum fun r _ ↦ hstep r)).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hsum_le R) hK_pos.le))
    linarith
  have hg_ab (y : ℝ) (hy : y ∈ Set.Icc a b) : g y = y := by
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · exact hga
    · have htend := (tendsto_iterate_atTop_of_contracting hf_maps hf_diff.continuousOn hfa hfc
        ⟨hab.le, hbc⟩).comp (Filter.tendsto_add_atTop_nat 1)
      have hex : ∃ k : ℕ, f^[k + 1] b ≤ y :=
        ((htend.eventually (Iio_mem_nhds hay)).mono fun _ hk ↦ hk.le).exists
      have hy_le : y ≤ f^[Nat.find hex] b := by
        rcases hk_eq : Nat.find hex with _ | m
        · exact hy.2
        · exact (lt_of_not_ge (Nat.find_min hex (hk_eq.symm ▸ Nat.lt_succ_self m))).le
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc (hfc b ⟨hab, hbc⟩).le
        ((contDiffOn_iterate hf_maps hf_diff (Nat.find hex)).continuousOn.mono hsub_fb)
        ⟨(Function.iterate_succ_apply f (Nat.find hex) b).symm ▸ Nat.find_spec hex, hy_le⟩
      rw [← hfw, ← iterate_comp_eq_of_eqOn hf_maps hcomm (Nat.find hex) (hsub_fb hw),
        hg_id_on_J w hw]
  obtain ⟨N, hN⟩ := ((tendsto_iterate_atTop_of_contracting hf_maps hf_diff.continuousOn hfa hfc
    ⟨hac.le, le_rfl⟩).eventually (Iio_mem_nhds hab)).exists
  intro x hx
  have hxN : f^[N] x ∈ Set.Icc a b := ⟨(hf_maps.iterate N hx).1,
    ((strictMonoOn_iterate hf_maps hf_mono N).monotoneOn hx ⟨hac.le, le_rfl⟩ hx.2).trans hN.le⟩
  refine (strictMonoOn_iterate hf_maps hf_mono N).injOn (hg_maps hx) hx ?_
  rw [iterate_comp_eq_of_eqOn hf_maps hcomm N hx, hg_ab _ hxN]

/-- **Kopell's lemma ($C^{1,\mathrm{Lip}}$ interval case)**: if $C^1$ self-maps $f, g$ of $[a, c]$
($a < b \le c$) with strictly positive derivatives on $[a, c]$ commute on $[a, c]$, $f(a) = a$,
$f(x) < x$ for all $x \in (a, c]$, $g(b) = b$, and the derivative of $f$ within $[a, c]$ is
$L$-Lipschitz on $[a, c]$, then $g(x) = x$ for every $x \in [a, c]$. -/
theorem kopell_lemma_Icc {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) {L : ℝ≥0} {f g : ℝ → ℝ}
    (hf_maps : Set.MapsTo f (Set.Icc a c) (Set.Icc a c))
    (hg_maps : Set.MapsTo g (Set.Icc a c) (Set.Icc a c))
    (hf_diff : ContDiffOn ℝ 1 f (Set.Icc a c)) (hg_diff : ContDiffOn ℝ 1 g (Set.Icc a c))
    (hf_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin f (Set.Icc a c) x)
    (hg_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin g (Set.Icc a c) x)
    (hcomm : Set.EqOn (f ∘ g) (g ∘ f) (Set.Icc a c))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) (hgb : g b = b)
    (hlip : LipschitzOnWith L (derivWithin f (Set.Icc a c)) (Set.Icc a c)) :
    ∀ x ∈ Set.Icc a c, g x = x := by
  let df := derivWithin f (Set.Icc a c)
  have hf_mono := strictMonoOn_Icc_of_derivWithin_pos hf_diff.continuousOn hf_pos
  have hsub : Set.Icc (f b) b ⊆ Set.Icc a c := Set.Icc_subset_Icc (hf_maps ⟨hab.le, hbc⟩).1 hbc
  refine kopell_Icc_core hab hbc hf_maps hg_maps hf_diff hg_diff hf_pos hg_pos hcomm hfa hfc hgb
    ⟨(L : ℝ) * (b - a), fun n x y hx hy ↦ ?_⟩
  have hterm (j : ℕ) : |df (f^[j] x) - df (f^[j] y)| ≤ (L : ℝ) * (f^[j] b - f^[j + 1] b) := by
    have hlip_j := hlip.dist_le_mul (f^[j] x) (hf_maps.iterate j (hsub hx))
      (f^[j] y) (hf_maps.iterate j (hsub hy))
    rw [Real.dist_eq, Real.dist_eq] at hlip_j
    have hmono_j := (strictMonoOn_iterate hf_maps hf_mono j).monotoneOn
    have hxl : f^[j + 1] b ≤ f^[j] x :=
      Function.iterate_succ_apply f j b ▸ hmono_j (hf_maps ⟨hab.le, hbc⟩) (hsub hx) hx.1
    have hyl : f^[j + 1] b ≤ f^[j] y :=
      Function.iterate_succ_apply f j b ▸ hmono_j (hf_maps ⟨hab.le, hbc⟩) (hsub hy) hy.1
    have habs_le : |f^[j] x - f^[j] y| ≤ f^[j] b - f^[j + 1] b :=
      abs_sub_le_iff.mpr ⟨by linarith [hmono_j (hsub hx) ⟨hab.le, hbc⟩ hx.2],
        by linarith [hmono_j (hsub hy) ⟨hab.le, hbc⟩ hy.2]⟩
    exact hlip_j.trans (mul_le_mul_of_nonneg_left habs_le L.coe_nonneg)
  have hfn_ge_a := (hf_maps.iterate n ⟨hab.le, hbc⟩).1
  calc ∑ j ∈ Finset.range n, |df (f^[j] x) - df (f^[j] y)|
      ≤ ∑ j ∈ Finset.range n, (L : ℝ) * (f^[j] b - f^[j + 1] b) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (L : ℝ) * (b - f^[n] b) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j : ℕ ↦ f^[j] b) n,
          Function.iterate_zero_apply]
    _ ≤ (L : ℝ) * (b - a) := mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg

/-- **Hyperbolic $C^{1,\alpha}$ Kopell lemma (interval case)**: if $C^1$ self-maps $f, g$ of
$[a, c]$ ($a < b \le c$) with strictly positive derivatives on $[a, c]$ commute on $[a, c]$,
$f(a) = a$, $f(x) < x$ for all $x \in (a, c]$, $g(b) = b$, and the derivative of $f$ within
$[a, c]$ is $\alpha$-Hölder on $[a, c]$ ($\alpha > 0$) with value $< 1$ at $a$, then $g(x) = x$
for every $x \in [a, c]$. -/
theorem kopell_lemma_Icc_of_derivWithin_lt_one {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    {L α : ℝ≥0} (hα : 0 < α) {f g : ℝ → ℝ}
    (hf_maps : Set.MapsTo f (Set.Icc a c) (Set.Icc a c))
    (hg_maps : Set.MapsTo g (Set.Icc a c) (Set.Icc a c))
    (hf_diff : ContDiffOn ℝ 1 f (Set.Icc a c)) (hg_diff : ContDiffOn ℝ 1 g (Set.Icc a c))
    (hf_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin f (Set.Icc a c) x)
    (hg_pos : ∀ x ∈ Set.Icc a c, 0 < derivWithin g (Set.Icc a c) x)
    (hcomm : Set.EqOn (f ∘ g) (g ∘ f) (Set.Icc a c))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) (hgb : g b = b)
    (hhol : HolderOnWith L α (derivWithin f (Set.Icc a c)) (Set.Icc a c))
    (hha : derivWithin f (Set.Icc a c) a < 1) :
    ∀ x ∈ Set.Icc a c, g x = x := by
  have hac : a < c := hab.trans_le hbc
  let df := derivWithin f (Set.Icc a c)
  have hf_mono := strictMonoOn_Icc_of_derivWithin_pos hf_diff.continuousOn hf_pos
  have hb_mem : b ∈ Set.Icc a c := ⟨hab.le, hbc⟩
  have hant := antitone_iterate_of_contracting hf_maps hfa hfc hb_mem
  let lam := (df a + 1) / 2; have hdfa_pos : 0 < df a := hf_pos a ⟨le_rfl, hac.le⟩
  have ⟨hlam_gt, hlam_lt_one, hlam_pos⟩ : df a < lam ∧ lam < 1 ∧ 0 < lam :=
    ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hf_diff.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl a ⟨le_rfl, hac.le⟩)
    (lam - df a) (sub_pos.mpr hlam_gt)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_iterate_atTop_of_contracting hf_maps hf_diff.continuousOn hfa hfc hb_mem) δ hδ_pos
  have hstep_contr (z : ℝ) (haz : a ≤ z) (hzN : z ≤ f^[N] b) : f z - a ≤ lam * (z - a) := by
    rcases eq_or_lt_of_le haz with rfl | hgt
    · simp [hfa]
    · have hfN_lt : f^[N] b - a < δ := by
        have hd := hN N le_rfl
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_maps.iterate N hb_mem).1)] at hd
      have hzc : z ≤ c := hzN.trans (hf_maps.iterate N hb_mem).2
      have hsub_az : Set.Icc a z ⊆ Set.Icc a c := Set.Icc_subset_Icc_right hzc
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hgt (hf_diff.continuousOn.mono hsub_az)
        (hf_diff.differentiableOn_one.mono (Set.Ioo_subset_Icc_self.trans hsub_az))
      have hξ_Ioo : ξ ∈ Set.Ioo a c := ⟨hξ_mem.1, hξ_mem.2.trans_le hzc⟩
      have hξ_hd := hδ_ball (Set.Ioo_subset_Icc_self hξ_Ioo) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hξ_mem.1])]; linarith [hξ_mem.2])
      rw [Real.dist_eq] at hξ_hd
      have hξ_lt : deriv f ξ < lam := by
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)]
        linarith [le_abs_self (df ξ - df a)]
      rw [hfa, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hξ_eq; nlinarith
  let C₀ : ℝ := (b - a) / lam ^ N
  have hC₀_pos : 0 < C₀ := div_pos (sub_pos.mpr hab) (pow_pos hlam_pos N)
  have hgeom (j : ℕ) : f^[j] b - a ≤ C₀ * lam ^ j := by
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, mul_one, C₀,
        le_div_iff₀ (pow_pos hlam_pos N)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hab.le) (pow_le_one₀ hlam_pos.le hlam_lt_one.le)
    | succ j ih =>
      rcases lt_or_ge j N with hjN | hjN
      · have hj_le_b : f^[j + 1] b ≤ b := hant (Nat.zero_le _)
        have hba : b - a = C₀ * lam ^ N := (div_mul_cancel₀ _ (pow_pos hlam_pos N).ne').symm
        have hpow : C₀ * lam ^ N ≤ C₀ * lam ^ (j + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hlam_pos.le hlam_lt_one.le (Nat.succ_le_of_lt hjN)) hC₀_pos.le
        linarith
      · rw [Function.iterate_succ_apply']
        exact (hstep_contr _ (hf_maps.iterate j hb_mem).1 (hant hjN)).trans
          ((mul_le_mul_of_nonneg_left ih hlam_pos.le).trans_eq (by rw [pow_succ']; ring))
  let r := lam ^ (α : ℝ); have hr_pos : 0 < r := Real.rpow_pos_of_pos hlam_pos _
  have hr_lt_one : r < 1 := Real.rpow_lt_one hlam_pos.le hlam_lt_one (by exact_mod_cast hα)
  let M : ℝ := (L : ℝ) * C₀ ^ (α : ℝ); have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hsub : Set.Icc (f b) b ⊆ Set.Icc a c := Set.Icc_subset_Icc (hf_maps hb_mem).1 hbc
  refine kopell_Icc_core hab hbc hf_maps hg_maps hf_diff hg_diff hf_pos hg_pos hcomm hfa hfc hgb
    ⟨M / (1 - r), fun n x y hx hy ↦ ?_⟩
  have hterm (j : ℕ) : |df (f^[j] x) - df (f^[j] y)| ≤ M * r ^ j := by
    have hxj := hf_maps.iterate j (hsub hx); have hyj := hf_maps.iterate j (hsub hy)
    have hhol_j := hhol.dist_le hxj hyj; rw [Real.dist_eq, Real.dist_eq] at hhol_j
    have hmono_j := (strictMonoOn_iterate hf_maps hf_mono j).monotoneOn
    have habs_le : |f^[j] x - f^[j] y| ≤ C₀ * lam ^ j :=
      (abs_sub_le_iff.mpr ⟨by linarith [hmono_j (hsub hx) hb_mem hx.2, hyj.1],
        by linarith [hmono_j (hsub hy) hb_mem hy.2, hxj.1]⟩).trans (hgeom j)
    refine (hhol_j.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs_le α.coe_nonneg) L.coe_nonneg)).trans_eq ?_
    rw [Real.mul_rpow hC₀_pos.le (pow_nonneg hlam_pos.le j), ← Real.rpow_natCast lam j,
      ← Real.rpow_mul hlam_pos.le, mul_comm (j : ℝ) (α : ℝ), Real.rpow_mul hlam_pos.le,
      Real.rpow_natCast]
    dsimp [M, r]; ring
  have hgeom_sum : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) :=
    (Summable.sum_le_tsum (Finset.range n) (fun j _ ↦ pow_nonneg hr_pos.le j)
      (summable_geometric_of_lt_one hr_pos.le hr_lt_one)).trans_eq
      ((tsum_geometric_of_lt_one hr_pos.le hr_lt_one).trans (one_div _).symm)
  exact ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hgeom_sum hM_nn).trans_eq (mul_one_div M (1 - r)))

end KopellIcc

namespace Diffeomorph

section Kopell

private lemma deriv_pos_of_strictMono {f : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hf_mono : StrictMono f)
    (x : ℝ) : 0 < deriv f x :=
  hf_mono.monotone.deriv_nonneg.lt_of_ne' (deriv_ne_zero_real f x)

private lemma kopell_diffeomorph_reduce {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    {f g : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hf_mono : StrictMono f) (hg_mono : StrictMono g)
    (hcomm : ∀ x ∈ Set.Icc a c, f (g x) = g (f x))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x) (hgb : g b = b)
    (h_ab : Set.MapsTo f (Set.Icc a b) (Set.Icc a b) →
      Set.MapsTo g (Set.Icc a b) (Set.Icc a b) →
      Set.EqOn (derivWithin f (Set.Icc a b)) (deriv f) (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 < derivWithin f (Set.Icc a b) x) →
      (∀ x ∈ Set.Icc a b, 0 < derivWithin g (Set.Icc a b) x) →
      (∀ x ∈ Set.Icc a b, g x = x)) :
    ∀ x ∈ Set.Icc a c, g x = x := by
  have hac : a < c := hab.trans_le hbc
  have hf_ac := mapsTo_Icc_of_contracting hac (hf_mono.strictMonoOn _) hfa hfc
  have hf_ab := mapsTo_Icc_of_contracting hab (hf_mono.strictMonoOn _) hfa
    fun x hx ↦ hfc x ⟨hx.1, hx.2.trans hbc⟩
  have hcomm_eqOn : Set.EqOn (⇑f ∘ ⇑g) (⇑g ∘ ⇑f) (Set.Icc a c) := hcomm
  have htend_b :=
    tendsto_iterate_atTop_of_contracting hf_ac f.continuous.continuousOn hfa hfc ⟨hab.le, hbc⟩
  have hga : g a = a := by
    have hfix : (fun n : ℕ ↦ g ((⇑f)^[n] b)) = fun n : ℕ ↦ (⇑f)^[n] b := funext fun n ↦
      (iterate_comp_eq_of_eqOn hf_ac hcomm_eqOn n ⟨hab.le, hbc⟩).symm.trans (congr_arg _ hgb)
    exact tendsto_nhds_unique (hfix ▸ (g.continuous.tendsto a).comp htend_b) htend_b
  have hd (ψ : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) :
      Set.EqOn (derivWithin ψ (Set.Icc a b)) (deriv ψ) (Set.Icc a b) := fun x hx ↦
    ((ψ.contDiff.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab x hx)
  have hg_ab := h_ab hf_ab (fun x hx ↦ ⟨hga ▸ hg_mono.monotone hx.1, hgb ▸ hg_mono.monotone hx.2⟩)
    (hd f) (fun x hx ↦ hd f hx ▸ deriv_pos_of_strictMono hf_mono x)
    (fun x hx ↦ hd g hx ▸ deriv_pos_of_strictMono hg_mono x)
  obtain ⟨N, hN⟩ := ((tendsto_iterate_atTop_of_contracting hf_ac f.continuous.continuousOn hfa hfc
    ⟨hac.le, le_rfl⟩).eventually (Iio_mem_nhds hab)).exists
  intro x hx; refine (hf_mono.iterate N).injective ?_
  rw [iterate_comp_eq_of_eqOn hf_ac hcomm_eqOn N hx,
    hg_ab _ ⟨(hf_ac.iterate N hx).1, ((hf_mono.iterate N).monotone hx.2).trans hN.le⟩]

/-- **Kopell's lemma ($C^{1,\mathrm{Lip}}$ diffeomorphism case)**: if strictly monotone $C^1$
self-diffeomorphisms $f, g$ of $\mathbb{R}$ commute on $[a, c]$ ($a < b \le c$), $f(a) = a$,
$f(x) < x$ for all $x \in (a, c]$, $f'$ is $L$-Lipschitz on $[a, c]$, and $g(b) = b$, then
$g(x) = x$ for every $x \in [a, c]$. -/
theorem kopell_lemma {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) {L : ℝ≥0}
    {f g : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hf_mono : StrictMono f) (hg_mono : StrictMono g)
    (hcomm : ∀ x ∈ Set.Icc a c, f (g x) = g (f x))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x)
    (hlip : LipschitzOnWith L (deriv f) (Set.Icc a c)) (hgb : g b = b) :
    ∀ x ∈ Set.Icc a c, g x = x :=
  kopell_diffeomorph_reduce hab hbc hf_mono hg_mono hcomm hfa hfc hgb
    fun hf_ab hg_ab hdf hf_pos hg_pos ↦ kopell_lemma_Icc hab le_rfl hf_ab hg_ab
      f.contDiff.contDiffOn g.contDiff.contDiffOn hf_pos hg_pos
      (fun x hx ↦ hcomm x (Set.Icc_subset_Icc_right hbc hx)) hfa
      (fun x hx ↦ hfc x ⟨hx.1, hx.2.trans hbc⟩) hgb
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ hdf hx ▸ hdf hy ▸
        hlip.dist_le_mul x (Set.Icc_subset_Icc_right hbc hx) y (Set.Icc_subset_Icc_right hbc hy))

/-- **Hyperbolic $C^{1,\alpha}$ Kopell lemma (diffeomorphism case)**: if strictly monotone $C^1$
self-diffeomorphisms $f, g$ of $\mathbb{R}$ commute on $[a, c]$ ($a < b \le c$), $f(a) = a$,
$f(x) < x$ for all $x \in (a, c]$, $f'$ is $\alpha$-Hölder on $[a, c]$ ($\alpha > 0$) with
$f'(a) < 1$, and $g(b) = b$, then $g(x) = x$ for every $x \in [a, c]$. -/
theorem kopell_lemma_of_deriv_lt_one {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) {L α : ℝ≥0}
    (hα : 0 < α) {f g : ℝ ≃ₘ^1⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hf_mono : StrictMono f) (hg_mono : StrictMono g)
    (hcomm : ∀ x ∈ Set.Icc a c, f (g x) = g (f x))
    (hfa : f a = a) (hfc : ∀ x ∈ Set.Ioc a c, f x < x)
    (hhol : HolderOnWith L α (deriv f) (Set.Icc a c)) (hha : deriv f a < 1)
    (hgb : g b = b) : ∀ x ∈ Set.Icc a c, g x = x :=
  kopell_diffeomorph_reduce hab hbc hf_mono hg_mono hcomm hfa hfc hgb
    fun hf_ab hg_ab hdf hf_pos hg_pos ↦ kopell_lemma_Icc_of_derivWithin_lt_one hab le_rfl hα
      hf_ab hg_ab f.contDiff.contDiffOn g.contDiff.contDiffOn hf_pos hg_pos
      (fun x hx ↦ hcomm x (Set.Icc_subset_Icc_right hbc hx)) hfa
      (fun x hx ↦ hfc x ⟨hx.1, hx.2.trans hbc⟩) hgb
      (fun x hx y hy ↦ hdf hx ▸ hdf hy ▸
        hhol x (Set.Icc_subset_Icc_right hbc hx) y (Set.Icc_subset_Icc_right hbc hy))
      (hdf ⟨le_rfl, hab.le⟩ ▸ hha)

end Kopell

section Witnesses

private lemma contMDiff_symm_of_bijective {ψ : ℝ → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_bij : Function.Bijective ψ) (hψ_deriv : ∀ x : ℝ, deriv ψ x ≠ 0) :
    CMDiff ∞ (Equiv.ofBijective ψ hψ_bij).symm := by
  let e : ℝ ≃ ℝ := Equiv.ofBijective ψ hψ_bij
  change CMDiff ∞ e.symm; have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ContDiff.contMDiff (contDiff_iff_contDiffAt.mpr fun y ↦ ?_)
  let a := e.symm y; have hf : ContDiffAt ℝ ∞ ψ a := hψ_smooth.contDiffAt
  have hf' : HasFDerivAt ψ
      (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv ψ a) (hψ_deriv a)) : ℝ →L[ℝ] ℝ) a :=
    ((hψ_smooth.differentiable hn a).hasDerivAt).hasFDerivAt_equiv (hψ_deriv a)
  have hev : e.symm =ᶠ[𝓝 (ψ a)] hf.localInverse hf' hn :=
    (hf.hasStrictFDerivAt hf' hn).localInverse_unique (Filter.Eventually.of_forall e.left_inv)
  rw [← e.apply_symm_apply y]
  exact (hf.to_localInverse hf' hn).congr_of_eventuallyEq hev

/-- The smooth ($C^\infty$) self-diffeomorphism $x \mapsto x / 2$ of $\mathbb{R}$, with inverse
$x \mapsto 2x$. -/
noncomputable def halfScaleDiffeomorph : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := ⟨fun x ↦ x / 2, fun x ↦ 2 * x, fun x ↦ by ring, fun x ↦ by ring⟩
  contMDiff_toFun := (contDiff_id.div_const (2 : ℝ)).contMDiff
  contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff

/-- Explicit function-coercion unfolding of `halfScaleDiffeomorph`. -/
theorem halfScaleDiffeomorph_def : ⇑halfScaleDiffeomorph = fun x : ℝ ↦ x / 2 := (rfl)

/-- `halfScaleDiffeomorph` acts as $x \mapsto x / 2$. -/
@[simp]
theorem halfScaleDiffeomorph_apply (x : ℝ) : halfScaleDiffeomorph x = x / 2 := (rfl)

/-- The inverse of `halfScaleDiffeomorph` acts as $x \mapsto 2x$. -/
@[simp]
theorem halfScaleDiffeomorph_symm_apply (x : ℝ) : halfScaleDiffeomorph.symm x = 2 * x := (rfl)

/-- `halfScaleDiffeomorph` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_halfScaleDiffeomorph : StrictMono halfScaleDiffeomorph :=
  fun _ _ hxy ↦ by simp only [halfScaleDiffeomorph_apply]; linarith

private lemma sinPerturbFun_deriv_pos (x : ℝ) :
    0 < deriv (fun t : ℝ ↦ t + (1 / 4) * Real.sin (Real.pi * t)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  have hd : HasDerivAt (fun t : ℝ ↦ t + (1 / 4) * Real.sin (Real.pi * t))
      (1 + (1 / 4) * (Real.cos (Real.pi * x) * Real.pi)) x :=
    (hasDerivAt_id' x).add (((Real.hasDerivAt_sin (Real.pi * x)).comp x h1).const_mul (1 / 4 : ℝ))
  rw [hd.deriv]; nlinarith [Real.neg_one_le_cos (Real.pi * x), Real.pi_pos, Real.pi_lt_four]

private lemma sinPerturbFun_bijective :
    Function.Bijective (fun t : ℝ ↦ t + (1 / 4) * Real.sin (Real.pi * t)) := by
  have hcont : Continuous (fun t : ℝ ↦ t + (1 / 4) * Real.sin (Real.pi * t)) := by fun_prop
  refine ⟨(strictMono_of_deriv_pos sinPerturbFun_deriv_pos).injective, hcont.surjective ?_ ?_⟩
  · refine Filter.tendsto_atTop_mono (fun x ↦ ?_)
      (Filter.tendsto_atTop_add_const_right _ (-1 / 4) Filter.tendsto_id)
    dsimp only [id]; linarith [Real.neg_one_le_sin (Real.pi * x)]
  · refine Filter.tendsto_atBot_mono (fun x ↦ ?_)
      (Filter.tendsto_atBot_add_const_right _ (1 / 4) Filter.tendsto_id)
    dsimp only [id]; linarith [Real.sin_le_one (Real.pi * x)]

/-- The smooth ($C^\infty$) self-diffeomorphism $x \mapsto x + \frac{1}{4}\sin(\pi x)$ of
$\mathbb{R}$, which fixes $0$ and $1$ while moving $1 / 2$. -/
noncomputable def sinPerturbDiffeomorph : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := Equiv.ofBijective
    (fun x : ℝ ↦ x + (1 / 4) * Real.sin (Real.pi * x)) sinPerturbFun_bijective
  contMDiff_toFun := ContDiff.contMDiff (f := fun x : ℝ ↦ x + (1 / 4) * Real.sin (Real.pi * x))
    (by fun_prop)
  contMDiff_invFun := contMDiff_symm_of_bijective (by fun_prop) sinPerturbFun_bijective
    (fun x ↦ (sinPerturbFun_deriv_pos x).ne')

/-- Explicit function-coercion unfolding of `sinPerturbDiffeomorph`. -/
theorem sinPerturbDiffeomorph_def :
    ⇑sinPerturbDiffeomorph = fun x : ℝ ↦ x + (1 / 4) * Real.sin (Real.pi * x) := (rfl)

/-- `sinPerturbDiffeomorph` acts as $x \mapsto x + \frac{1}{4}\sin(\pi x)$. -/
@[simp]
theorem sinPerturbDiffeomorph_apply (x : ℝ) :
    sinPerturbDiffeomorph x = x + (1 / 4) * Real.sin (Real.pi * x) := (rfl)

/-- `sinPerturbDiffeomorph` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_sinPerturbDiffeomorph : StrictMono sinPerturbDiffeomorph :=
  strictMono_of_deriv_pos sinPerturbFun_deriv_pos

/-- `sinPerturbDiffeomorph` fixes $0$. -/
theorem sinPerturbDiffeomorph_zero : sinPerturbDiffeomorph 0 = 0 := by simp

/-- `sinPerturbDiffeomorph` fixes $1$. -/
theorem sinPerturbDiffeomorph_one : sinPerturbDiffeomorph 1 = 1 := by simp

/-- `sinPerturbDiffeomorph` moves $1 / 2$ to $3 / 4 \ne 1 / 2$. -/
theorem sinPerturbDiffeomorph_one_half_ne : sinPerturbDiffeomorph (1 / 2) ≠ 1 / 2 := by
  rw [sinPerturbDiffeomorph_apply,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- The smooth contraction $x \mapsto x / 2$ and perturbation $x \mapsto x + \frac{1}{4}\sin(\pi x)$
do not commute in $\mathrm{Diff}^\infty(\mathbb{R})$: evaluating at $1$ yields
$f(g(1)) = 1 / 2 \ne 3 / 4 = g(f(1))$, witnessing the necessity of commutativity in Kopell's
lemma on $[0, 1]$. -/
theorem not_commute_halfScaleDiffeomorph_sinPerturbDiffeomorph :
    ¬ Commute halfScaleDiffeomorph sinPerturbDiffeomorph := by
  intro hcomm
  have h1 := congr_arg (fun h : ℝ ≃ₘ[ℝ] ℝ ↦ h 1) hcomm.eq
  simp only [_root_.Diffeomorph.mul_apply, sinPerturbDiffeomorph_one,
    halfScaleDiffeomorph_apply, one_div] at h1
  exact sinPerturbDiffeomorph_one_half_ne (by simpa only [one_div] using h1.symm)

end Witnesses

end Diffeomorph

end PaperLib
