/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.Cohomology.CrossedCohomology
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Geometry.Lie.Exponential.Circle
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# The Van Est Cochain Map and Cohomology Witnesses

This module develops iterated partial derivatives at zero, the Van Est cochain map from smooth
group cochains to the Chevalley–Eilenberg complex of the Lie algebra, its specialization to smooth
crossed homomorphisms, and base-case and sharpness counterexample theorems under standard Lean
axioms.

## Main declarations

- `LieCohomology.iteratedPartialAtZero`, `LieCohomology.contDiff_iteratedPartialAtZero`,
  `LieCohomology.map_iteratedPartialAtZero`, `LieCohomology.iteratedPartialAtZero_perm`: iterated
  mixed partial derivative at zero on `(Fin k → ℝ) → V` and its smoothness, linearity, coordinate
  independence, and Schwarz permutation symmetry.
- `LieCohomology.iteratedPartialAtZero_lieExp_mul_comm`: antisymmetrized second mixed partial
  derivative along `lieExp (t₀ • A) * lieExp (t₁ • B)` equals the derivative along `⁅A, B⁆`.
- `LieCohomology.SmoothRep.vanEstMap`, `LieCohomology.SmoothRep.vanEstMap_coboundary`,
  `LieCohomology.SmoothRep.vanEstCochainMap`, `LieCohomology.SmoothRep.vanEstCohomologyMap`: the
  Van Est cochain map and induced cohomology map for a smooth linear representation `ρ`.
- `LieCohomology.SmoothCrossedHom.vanEstMap`, `LieCohomology.SmoothCrossedHom.vanEstCochainMap`,
  `LieCohomology.SmoothCrossedHom.vanEstCohomologyMap`: specialization to a smooth crossed
  homomorphism `D`.
- `LieCohomology.vanEstCohomologyMap_one_bijective_multiplicative_real`,
  `LieCohomology.not_vanEstCohomologyMap_one_bijective_circle`: additive `Multiplicative ℝ` base
  case and compact `Circle` sharpness counterexample in degree `1`.

## References

* Jun Jiang, *Deformations of crossed homomorphisms on Lie groups*, arXiv:2512.12973 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Function Manifold TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace LieCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Iterated partial derivatives at zero -/

section IteratedPartial

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Iterated partial derivative
$\left.\frac{\partial^k}{\partial t_0 \cdots \partial t_{k-1}}\right|_{t = 0} f(t)$
of a map `f : (Fin k → ℝ) → V` at `0 : Fin k → ℝ`. -/
@[expose] def iteratedPartialAtZero : (k : ℕ) → ((Fin k → ℝ) → V) → V
  | 0, f => f ![]
  | k + 1, f => deriv (fun t : ℝ ↦ iteratedPartialAtZero k (fun w ↦ f (Fin.cons t w))) 0

@[simp, grind =]
theorem iteratedPartialAtZero_zero (f : (Fin 0 → ℝ) → V) :
    iteratedPartialAtZero 0 f = f ![] := rfl

@[simp, grind =]
theorem iteratedPartialAtZero_succ (k : ℕ) (f : (Fin (k + 1) → ℝ) → V) :
    iteratedPartialAtZero (k + 1) f =
      deriv (fun t : ℝ ↦ iteratedPartialAtZero k (fun w ↦ f (Fin.cons t w))) 0 := rfl

theorem iteratedPartialAtZero_one (f : (Fin 1 → ℝ) → V) :
    iteratedPartialAtZero 1 f = deriv (fun t : ℝ ↦ f ![t]) 0 := by
  rw [iteratedPartialAtZero_succ]; refine congrArg (fun h ↦ deriv h 0) (funext fun t ↦ ?_)
  rw [iteratedPartialAtZero_zero]; exact congrArg f (funext fun i ↦ by fin_cases i; rfl)

private lemma contDiff_cons {k : ℕ} :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin k → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  contDiff_pi.2 fun i ↦ Fin.cases contDiff_fst
    (fun j ↦ (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).comp contDiff_snd) i

private lemma contDiff_precomp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ t ∘ σ) :=
  contDiff_pi.2 fun i ↦ contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) (σ i)

/-- Smoothness of parametric iterated partial derivatives: if `F : P × (Fin k → ℝ) → V` is `C^∞`
for a normed parameter space `P`, then `p ↦ iteratedPartialAtZero k (fun t ↦ F (p, t))` is `C^∞`. -/
theorem contDiff_iteratedPartialAtZero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ∀ (k : ℕ) {F : P × (Fin k → ℝ) → V}, ContDiff ℝ ∞ F →
      ContDiff ℝ ∞ (fun p : P ↦ iteratedPartialAtZero k (fun t ↦ F (p, t)))
  | 0, F, hF => hF.comp (contDiff_id.prodMk contDiff_const)
  | k + 1, F, hF => by
    let G : (P × ℝ) × (Fin k → ℝ) → V := fun q ↦ F (q.1.1, Fin.cons q.1.2 q.2)
    have hG : ContDiff ℝ ∞ G := hF.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_cons.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
    have hd : ContDiff ℝ ∞ (fun p : P ↦
        fderiv ℝ (fun t : ℝ ↦ iteratedPartialAtZero k (fun w ↦ F (p, Fin.cons t w))) 0 1) :=
      ContDiff.fderiv_apply (f := fun (p : P) (t : ℝ) ↦
          iteratedPartialAtZero k (fun w ↦ F (p, Fin.cons t w)))
        (g := fun _ ↦ (0 : ℝ)) (k := fun _ ↦ (1 : ℝ))
        (contDiff_iteratedPartialAtZero k hG) contDiff_const contDiff_const (by simp)
    simpa only [iteratedPartialAtZero_succ, fderiv_apply_one_eq_deriv] using hd

/-- `iteratedPartialAtZero` vanishes on the zero function. -/
@[simp]
theorem iteratedPartialAtZero_zero_fun (k : ℕ) :
    iteratedPartialAtZero k (fun _ : Fin k → ℝ ↦ (0 : V)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iteratedPartialAtZero_succ, ih, deriv_const]

/-- Continuous linear maps commute with `iteratedPartialAtZero` on smooth functions. -/
theorem map_iteratedPartialAtZero (L : V →L[ℝ] W) :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → V}, ContDiff ℝ ∞ f →
      L (iteratedPartialAtZero k f) = iteratedPartialAtZero k (fun t ↦ L (f t))
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    let g : ℝ → V := fun t ↦ iteratedPartialAtZero k (fun w ↦ f (Fin.cons t w))
    have hg_smooth : ContDiff ℝ ∞ g :=
      contDiff_iteratedPartialAtZero k (hf.comp contDiff_cons)
    have hg_diff : DifferentiableAt ℝ g 0 := hg_smooth.contDiffAt.differentiableAt (by simp)
    have hstep (t : ℝ) : L (g t) = iteratedPartialAtZero k (fun w ↦ L (f (Fin.cons t w))) :=
      map_iteratedPartialAtZero L k
        (hf.comp (contDiff_cons.comp (contDiff_const.prodMk contDiff_id)))
    rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_succ,
      ((L.hasFDerivAt.comp_hasDerivAt 0 hg_diff.hasDerivAt).deriv).symm]
    exact congrArg (fun h ↦ deriv h 0) (funext hstep)

/-- Linearity of `iteratedPartialAtZero` under scalar multiplication. -/
theorem iteratedPartialAtZero_smul (c : ℝ) :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → V}, ContDiff ℝ ∞ f →
      iteratedPartialAtZero k (fun t ↦ c • f t) = c • iteratedPartialAtZero k f :=
  fun k _ hf ↦ (map_iteratedPartialAtZero (c • ContinuousLinearMap.id ℝ V) k hf).symm

/-- Linearity of `iteratedPartialAtZero` under addition of smooth functions. -/
theorem iteratedPartialAtZero_add :
    ∀ (k : ℕ) {f g : (Fin k → ℝ) → V}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      iteratedPartialAtZero k (fun t ↦ f t + g t) =
        iteratedPartialAtZero k f + iteratedPartialAtZero k g
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg => by
    let F : ℝ → V := fun t ↦ iteratedPartialAtZero k (fun w ↦ f (Fin.cons t w))
    let G : ℝ → V := fun t ↦ iteratedPartialAtZero k (fun w ↦ g (Fin.cons t w))
    have hF : DifferentiableAt ℝ F 0 :=
      (contDiff_iteratedPartialAtZero k (hf.comp contDiff_cons)).contDiffAt.differentiableAt
        (by simp)
    have hG : DifferentiableAt ℝ G 0 :=
      (contDiff_iteratedPartialAtZero k (hg.comp contDiff_cons)).contDiffAt.differentiableAt
        (by simp)
    have hFG (t : ℝ) :
        iteratedPartialAtZero k (fun w ↦ f (Fin.cons t w) + g (Fin.cons t w)) = F t + G t :=
      iteratedPartialAtZero_add k
        (hf.comp (contDiff_cons.comp (contDiff_const.prodMk contDiff_id)))
        (hg.comp (contDiff_cons.comp (contDiff_const.prodMk contDiff_id)))
    rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_succ, iteratedPartialAtZero_succ,
      show (fun t ↦ iteratedPartialAtZero k (fun w ↦ f (Fin.cons t w) + g (Fin.cons t w))) =
        fun t ↦ F t + G t from funext hFG]; exact deriv_add hF hG

/-- Linearity of `iteratedPartialAtZero` under subtraction of smooth functions. -/
theorem iteratedPartialAtZero_sub {k : ℕ} {f g : (Fin k → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iteratedPartialAtZero k (fun t ↦ f t - g t) =
      iteratedPartialAtZero k f - iteratedPartialAtZero k g := by
  have hneg : iteratedPartialAtZero k (fun t ↦ -g t) = -iteratedPartialAtZero k g := by
    simpa only [neg_one_smul] using iteratedPartialAtZero_smul (-1 : ℝ) k hg
  simpa only [sub_eq_add_neg, hneg] using iteratedPartialAtZero_add k hf hg.neg

/-- Linearity of `iteratedPartialAtZero` over finite sums of smooth functions. -/
theorem iteratedPartialAtZero_sum {ι : Type*} (s : Finset ι) {k : ℕ}
    {f : ι → (Fin k → ℝ) → V} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    iteratedPartialAtZero k (fun t ↦ ∑ i ∈ s, f i t) =
      ∑ i ∈ s, iteratedPartialAtZero k (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using iteratedPartialAtZero_zero_fun (V := V) k
  | insert a s ha ih =>
    have ha_sm : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hs_sm : ContDiff ℝ ∞ (fun t ↦ ∑ i ∈ s, f i t) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]; rw [iteratedPartialAtZero_add k ha_sm hs_sm,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- If `f : (Fin (k + 1) → ℝ) → V` is independent of coordinate `i`, then its iterated partial
derivative at zero vanishes. -/
theorem iteratedPartialAtZero_eq_zero_of_indep :
    ∀ {k : ℕ} (i : Fin (k + 1)) (g : (Fin k → ℝ) → V),
      iteratedPartialAtZero (k + 1) (fun t ↦ g (i.removeNth t)) = 0
  | k, i, g => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [iteratedPartialAtZero_succ]
      have hconst : (fun t : ℝ ↦ iteratedPartialAtZero k
          (fun w ↦ g ((0 : Fin (k + 1)).removeNth (α := fun _ ↦ ℝ) (Fin.cons t w)))) =
          fun _ ↦ iteratedPartialAtZero k g := funext fun _ ↦ congrArg _ rfl
      rw [hconst, deriv_const]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos
        (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 j)).symm⟩
      rw [iteratedPartialAtZero_succ]
      have h0 (t : ℝ) : iteratedPartialAtZero (m + 1)
          (fun w ↦ g (j.succ.removeNth (α := fun _ ↦ ℝ) (Fin.cons t w))) = 0 := by
        simpa only [Fin.removeNth_succ_cons] using
          iteratedPartialAtZero_eq_zero_of_indep j (fun u ↦ g (Fin.cons t u))
      simp only [h0, deriv_const]

/-- Schwarz symmetry in the first two coordinates for `iteratedPartialAtZero 2`. -/
theorem iteratedPartialAtZero_two_swap {f : (Fin 2 → ℝ) → V} (hf : ContDiff ℝ ∞ f) :
    iteratedPartialAtZero 2 (fun t ↦ f ![t 1, t 0]) = iteratedPartialAtZero 2 f := by
  let F : ℝ × ℝ → V := fun p ↦ f ![p.1, p.2]
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_pi.2 fun i ↦
    Fin.cases contDiff_fst (fun j ↦ Fin.cases contDiff_snd (fun k ↦ Fin.elim0 k) j) i)
  have hsymm : IsSymmSndFDerivAt ℝ F (0, 0) := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have hslice1 (u : ℝ) : deriv (fun v : ℝ ↦ F (u, v)) 0 = fderiv ℝ F (u, 0) (0, 1) :=
    ((hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) u) (hasDerivAt_id (0 : ℝ)))).deriv
  have hslice2 (v : ℝ) : deriv (fun u : ℝ ↦ F (u, v)) 0 = fderiv ℝ F (0, v) (1, 0) :=
    ((hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) v))).deriv
  have hdF' : DifferentiableAt ℝ (fderiv ℝ F) (0, 0) :=
    (hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : deriv (fun u : ℝ ↦ fderiv ℝ F (u, 0) (0, 1)) 0 =
      fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) :=
    ((ContinuousLinearMap.apply ℝ V ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
      (hdF'.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))) rfl)).deriv
  have h2 : deriv (fun v : ℝ ↦ fderiv ℝ F (0, v) (1, 0)) 0 =
      fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0) :=
    ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
      (hdF'.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id (0 : ℝ))) rfl)).deriv
  have hlhs : iteratedPartialAtZero 2 (fun t ↦ f ![t 1, t 0]) =
      fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0) := by
    rw [iteratedPartialAtZero_succ]
    have hinner (v : ℝ) : iteratedPartialAtZero 1
        (fun w ↦ f ![(Fin.cons v w : Fin 2 → ℝ) 1, (Fin.cons v w : Fin 2 → ℝ) 0]) =
        fderiv ℝ F (0, v) (1, 0) := by rw [iteratedPartialAtZero_one, ← hslice2 v]; rfl
    simpa only [hinner] using h2
  have hrhs : iteratedPartialAtZero 2 f = fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) := by
    rw [iteratedPartialAtZero_succ]
    have hinner (u : ℝ) : iteratedPartialAtZero 1 (fun w ↦ f (Fin.cons u w)) =
        fderiv ℝ F (u, 0) (0, 1) := by
      rw [iteratedPartialAtZero_one, ← hslice1 u]
      exact congrArg (fun h ↦ deriv h 0) (funext fun _ ↦ congrArg f (funext fun i ↦ by
        fin_cases i <;> rfl))
    simpa only [hinner] using h1
  rw [hlhs, hrhs]; exact hsymm.eq (0, 1) (1, 0)

/-- Swapping the first two coordinates in `iteratedPartialAtZero (k + 2)` leaves the value
unchanged for smooth functions. -/
private lemma iteratedPartialAtZero_swap_zero_one {k : ℕ} {f : (Fin (k + 2) → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) :
    iteratedPartialAtZero (k + 2) (fun t ↦ f (t ∘ Equiv.swap 0 1)) =
      iteratedPartialAtZero (k + 2) f := by
  let g : (Fin 2 → ℝ) → V := fun u ↦
    iteratedPartialAtZero k (fun w ↦ f (Fin.cons (u 0) (Fin.cons (u 1) w)))
  have hg : ContDiff ℝ ∞ g := by
    have hu0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin k → ℝ) ↦ p.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst
    have hu1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin k → ℝ) ↦ p.1 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst
    exact contDiff_iteratedPartialAtZero k (hf.comp (contDiff_cons.comp
      (hu0.prodMk ((contDiff_cons (k := k)).comp (hu1.prodMk contDiff_snd)))))
  have hR : iteratedPartialAtZero (k + 2) f = iteratedPartialAtZero 2 g := by
    rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_succ]
    refine congrArg (fun h ↦ deriv h 0) (funext fun _ ↦ ?_)
    rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_one]; rfl
  have hL : iteratedPartialAtZero (k + 2) (fun t ↦ f (t ∘ Equiv.swap 0 1)) =
      iteratedPartialAtZero 2 (fun u ↦ g ![u 1, u 0]) := by
    rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_succ]
    refine congrArg (fun h ↦ deriv h 0) (funext fun u ↦ ?_)
    rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_one]
    refine congrArg (fun h ↦ deriv h 0) (funext fun v ↦ ?_)
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; funext w; congr 1; exact Matrix.cons_cons_comp_swap_zero_one u v w
  rw [hL, hR]; exact iteratedPartialAtZero_two_swap hg

private lemma swap_eq_conj {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap b c = Equiv.swap a b * Equiv.swap a c * Equiv.swap a b := by
  apply Equiv.ext; intro x; simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne x b with rfl | hxb
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  rcases eq_or_ne x c with rfl | hxc
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_left]
  rcases eq_or_ne x a with rfl | hxa
  · rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
      Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma swap_zero_succ_eq_conj {n : ℕ} (j : Fin (n + 1)) (hj : j ≠ 0) :
    Equiv.swap (0 : Fin (n + 2)) j.succ =
      Equiv.swap j.castSucc j.succ * Equiv.swap 0 j.castSucc * Equiv.swap j.castSucc j.succ := by
  rw [Equiv.swap_comm 0 j.succ, Equiv.swap_comm 0 j.castSucc]
  exact swap_eq_conj Fin.castSucc_lt_succ.ne
    (fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))) (Fin.succ_ne_zero j)

private lemma swap_eq_conj_zero {n : ℕ} {i j : Fin (n + 2)} (hne : i ≠ j)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    Equiv.swap i j = Equiv.swap 0 i * Equiv.swap 0 j * Equiv.swap 0 i :=
  swap_eq_conj hi0.symm hj0.symm hne

/-- Symmetry of `iteratedPartialAtZero` under any coordinate permutation `σ : Equiv.Perm (Fin k)`
for smooth functions `f : (Fin k → ℝ) → V`. -/
theorem iteratedPartialAtZero_perm :
    ∀ {k : ℕ} (σ : Equiv.Perm (Fin k)) {f : (Fin k → ℝ) → V}, ContDiff ℝ ∞ f →
      iteratedPartialAtZero k (fun t ↦ f (t ∘ σ)) = iteratedPartialAtZero k f
  | 0, _, f, _ => congrArg f (Subsingleton.elim _ _)
  | 1, σ, _, _ => by obtain rfl : σ = 1 := Subsingleton.elim _ _; rfl
  | k + 2, σ, f, hf => by
    have hadj (j : Fin (k + 1)) : ∀ (g : (Fin (k + 2) → ℝ) → V), ContDiff ℝ ∞ g →
        iteratedPartialAtZero (k + 2) (fun t ↦ g (t ∘ Equiv.swap j.castSucc j.succ)) =
          iteratedPartialAtZero (k + 2) g := by
      refine Fin.cases (fun _ hg ↦ iteratedPartialAtZero_swap_zero_one hg) (fun m g hg ↦ ?_) j
      rw [iteratedPartialAtZero_succ, iteratedPartialAtZero_succ]
      refine congrArg (fun h ↦ deriv h 0) (funext fun t ↦ ?_)
      have hcomp : (fun w : Fin (k + 1) → ℝ ↦
          g (Fin.cons t w ∘ Equiv.swap m.succ.castSucc m.succ.succ)) =
          fun w ↦ g (Fin.cons t (w ∘ Equiv.swap m.castSucc m.succ)) := by
        funext w; simp only [← Fin.succ_castSucc]; congr 1; funext i
        refine Fin.cases ?_ (fun l ↦ ?_) i
        · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
        · rw [Function.comp_apply, ← (Fin.succ_injective _).map_swap, Fin.cons_succ,
            Fin.cons_succ, Function.comp_apply]
      rw [hcomp]
      exact iteratedPartialAtZero_perm (Equiv.swap m.castSucc m.succ)
        (hg.comp (contDiff_cons.comp (contDiff_const.prodMk contDiff_id)))
    have hswap0 (p : Fin (k + 2)) : ∀ (g : (Fin (k + 2) → ℝ) → V), ContDiff ℝ ∞ g →
        iteratedPartialAtZero (k + 2) (fun t ↦ g (t ∘ Equiv.swap 0 p)) =
          iteratedPartialAtZero (k + 2) g := by
      induction p using Fin.induction with
      | zero => intro g _; simp
      | succ j ih =>
        intro g hg; rcases eq_or_ne j 0 with rfl | hj
        · exact hadj 0 g hg
        · rw [swap_zero_succ_eq_conj j hj]
          let g1 : (Fin (k + 2) → ℝ) → V := fun t ↦ g (t ∘ Equiv.swap j.castSucc j.succ)
          let g2 : (Fin (k + 2) → ℝ) → V := fun t ↦ g1 (t ∘ Equiv.swap 0 j.castSucc)
          have hs1 : ContDiff ℝ ∞ g1 := hg.comp (contDiff_precomp_perm _)
          have heq : (fun t : Fin (k + 2) → ℝ ↦ g (t ∘ ⇑(Equiv.swap j.castSucc j.succ *
              Equiv.swap 0 j.castSucc * Equiv.swap j.castSucc j.succ))) =
              fun t ↦ g2 (t ∘ Equiv.swap j.castSucc j.succ) := rfl
          rw [heq, hadj j g2 (hs1.comp (contDiff_precomp_perm _)), ih g1 hs1, hadj j g hg]
    have hsw (i j : Fin (k + 2)) (g : (Fin (k + 2) → ℝ) → V) (hg : ContDiff ℝ ∞ g) :
        iteratedPartialAtZero (k + 2) (fun t ↦ g (t ∘ Equiv.swap i j)) =
          iteratedPartialAtZero (k + 2) g := by
      rcases eq_or_ne i j with rfl | hne; · simp
      by_cases hi0 : i = 0; · subst hi0; exact hswap0 j g hg
      by_cases hj0 : j = 0; · subst hj0; rw [Equiv.swap_comm]; exact hswap0 i g hg
      rw [swap_eq_conj_zero hne hi0 hj0]
      let g1 : (Fin (k + 2) → ℝ) → V := fun t ↦ g (t ∘ Equiv.swap 0 i)
      let g2 : (Fin (k + 2) → ℝ) → V := fun t ↦ g1 (t ∘ Equiv.swap 0 j)
      have hs1 : ContDiff ℝ ∞ g1 := hg.comp (contDiff_precomp_perm _)
      have heq : (fun t : Fin (k + 2) → ℝ ↦
          g (t ∘ ⇑(Equiv.swap 0 i * Equiv.swap 0 j * Equiv.swap 0 i))) =
          fun t ↦ g2 (t ∘ Equiv.swap 0 i) := rfl
      rw [heq, hswap0 i g2 (hs1.comp (contDiff_precomp_perm _)), hswap0 j g1 hs1, hswap0 i g hg]
    have hall (τ : Equiv.Perm (Fin (k + 2))) : ∀ (g : (Fin (k + 2) → ℝ) → V), ContDiff ℝ ∞ g →
        iteratedPartialAtZero (k + 2) (fun t ↦ g (t ∘ τ)) = iteratedPartialAtZero (k + 2) g :=
      τ.swap_induction_on (fun _ _ ↦ rfl) fun π i j _ ih g hg ↦ by
        let g1 : (Fin (k + 2) → ℝ) → V := fun t ↦ g (t ∘ π)
        have heq : (fun t : Fin (k + 2) → ℝ ↦ g (t ∘ ⇑(Equiv.swap i j * π))) =
            fun t ↦ g1 (t ∘ Equiv.swap i j) := rfl
        rw [heq, hsw i j g1 (hg.comp (contDiff_precomp_perm _)), ih g hg]
    exact hall σ f hf

end IteratedPartial

/-! ### 2. The Van Est cochain map -/

section Commutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

private lemma contMDiff_lieExp_smul_apply [T2Space G] (X : LeftInvariantDerivation I G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ lieExp (I := I) (t • X)) := by
  simpa only [oneParameterSubgroup_apply] using contMDiff_oneParameterSubgroup (I := I) (G := G) X

private lemma contDiff_comp_lieExp_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [T2Space G] {φ : G → V} (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ)
    (X Y : LeftInvariantDerivation I G) :
    ContDiff ℝ ∞
      (fun t : Fin 2 → ℝ ↦ φ (lieExp (I := I) (t 0 • X) * lieExp (I := I) (t 1 • Y))) := by
  have ht0 : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : Fin 2 → ℝ ↦ t 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contMDiff
  have ht1 : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : Fin 2 → ℝ ↦ t 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contMDiff
  have hmul : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞
      (fun t : Fin 2 → ℝ ↦ lieExp (I := I) (t 0 • X) * lieExp (I := I) (t 1 • Y)) :=
    ((contMDiff_lieExp_smul_apply X).comp ht0).mul ((contMDiff_lieExp_smul_apply Y).comp ht1)
  exact contMDiff_iff_contDiff.mp (hφ.comp hmul)

private lemma iteratedPartialAtZero_lieExp_mul_real [T2Space G] (f : C^∞⟮I, G; ℝ⟯)
    (X Y : LeftInvariantDerivation I G) :
    iteratedPartialAtZero 2
        (fun t : Fin 2 → ℝ ↦ f (lieExp (I := I) (t 0 • X) * lieExp (I := I) (t 1 • Y))) =
      X (Y f) 1 := by
  rw [iteratedPartialAtZero_succ]
  have hinner (u : ℝ) :
      iteratedPartialAtZero 1
        (fun w : Fin 1 → ℝ ↦
          f (lieExp (I := I) ((Fin.cons u w : Fin 2 → ℝ) 0 • X) *
            lieExp (I := I) ((Fin.cons u w : Fin 2 → ℝ) 1 • Y))) =
        (Y f) (1 * lieExp (I := I) (u • X)) := by
    rw [iteratedPartialAtZero_one]
    simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero]
    have hd := (Y.hasDerivAt_apply_mul_lieExp_smul f (lieExp (I := I) (u • X)) 0).deriv
    simpa only [zero_smul, lieExp_zero, mul_one, one_mul] using hd
  simp only [hinner]
  have hd := (X.hasDerivAt_apply_mul_lieExp_smul (Y f) 1 0).deriv
  simpa only [zero_smul, lieExp_zero, mul_one] using hd

private lemma iteratedPartialAtZero_lieExp_mul_comm_real [T2Space G] (f : C^∞⟮I, G; ℝ⟯)
    (A B : LeftInvariantDerivation I G) :
    iteratedPartialAtZero 2
        (fun t : Fin 2 → ℝ ↦ f (lieExp (I := I) (t 0 • A) * lieExp (I := I) (t 1 • B))) -
      iteratedPartialAtZero 2
        (fun t : Fin 2 → ℝ ↦ f (lieExp (I := I) (t 0 • B) * lieExp (I := I) (t 1 • A))) =
      deriv (fun w : ℝ ↦ f (lieExp (I := I) (w • ⁅A, B⁆))) 0 := by
  rw [iteratedPartialAtZero_lieExp_mul_real f A B, iteratedPartialAtZero_lieExp_mul_real f B A]
  have hbr : (⁅A, B⁆ f) 1 = A (B f) 1 - B (A f) 1 := rfl
  rw [← hbr]
  have hd := ((⁅A, B⁆ : LeftInvariantDerivation I G).hasDerivAt_apply_mul_lieExp_smul f 1 0).deriv
  simpa only [one_mul, zero_smul, lieExp_zero] using hd.symm

section FiniteDimTarget

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Exponential commutator partial-derivative identity.** For any `C^∞` map `φ : G → V` into a
finite-dimensional real normed space `V` and left-invariant derivations `A, B`, the antisymmetrized
second mixed partial derivative of `(t₀, t₁) ↦ φ (lieExp (t₀ • A) * lieExp (t₁ • B))` at `(0, 0)`
equals the directional derivative of `w ↦ φ (lieExp (w • ⁅A, B⁆))` at `0`. -/
theorem iteratedPartialAtZero_lieExp_mul_comm {φ : G → V}
    (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (A B : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    iteratedPartialAtZero 2
        (fun t : Fin 2 → ℝ ↦ φ (lieExp (I := I) (t 0 • A) * lieExp (I := I) (t 1 • B))) -
      iteratedPartialAtZero 2
        (fun t : Fin 2 → ℝ ↦ φ (lieExp (I := I) (t 0 • B) * lieExp (I := I) (t 1 • A))) =
      deriv (fun w : ℝ ↦ φ (lieExp (I := I) (w • ⁅A, B⁆))) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; dsimp only
  let b := Module.finBasis ℝ V
  refine b.ext_elem fun i ↦ ?_
  let ℓ : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  have hℓ_apply (x : V) : b.repr x i = ℓ x := rfl
  rw [hℓ_apply, hℓ_apply, map_sub ℓ]
  let f : C^∞⟮I, G; ℝ⟯ := ⟨fun g ↦ ℓ (φ g), ℓ.contDiff.contMDiff.comp hφ⟩
  have hAB := map_iteratedPartialAtZero ℓ 2 (contDiff_comp_lieExp_mul hφ A B)
  have hBA := map_iteratedPartialAtZero ℓ 2 (contDiff_comp_lieExp_mul hφ B A)
  have hcurve : ContDiff ℝ ∞ (fun w : ℝ ↦ φ (lieExp (I := I) (w • ⁅A, B⁆))) :=
    contMDiff_iff_contDiff.mp (hφ.comp (contMDiff_lieExp_smul_apply ⁅A, B⁆))
  have hd : DifferentiableAt ℝ (fun w : ℝ ↦ φ (lieExp (I := I) (w • ⁅A, B⁆))) 0 :=
    hcurve.contDiffAt.differentiableAt (by simp)
  have hRHS : ℓ (deriv (fun w : ℝ ↦ φ (lieExp (I := I) (w • ⁅A, B⁆))) 0) =
      deriv (fun w : ℝ ↦ f (lieExp (I := I) (w • ⁅A, B⁆))) 0 :=
    ((ℓ.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv).symm
  rw [hAB, hBA, hRHS]
  exact iteratedPartialAtZero_lieExp_mul_comm_real f A B

private lemma iteratedPartialAtZero_lieExp_mul_comm_param [T2Space G] :
    ∀ (n : ℕ) {Ψ : G × (Fin n → ℝ) → V},
      ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, V) ∞ Ψ →
      ∀ (A B : LeftInvariantDerivation I G),
        iteratedPartialAtZero (n + 2)
            (fun t : Fin (n + 2) → ℝ ↦
              Ψ (lieExp (I := I) (Fin.init t (Fin.last n) • A) *
                  lieExp (I := I) (t (Fin.last (n + 1)) • B),
                Fin.init (Fin.init t))) -
          iteratedPartialAtZero (n + 2)
            (fun t : Fin (n + 2) → ℝ ↦
              Ψ (lieExp (I := I) (Fin.init t (Fin.last n) • B) *
                  lieExp (I := I) (t (Fin.last (n + 1)) • A),
                Fin.init (Fin.init t))) =
          iteratedPartialAtZero (n + 1)
            (fun t : Fin (n + 1) → ℝ ↦
              Ψ (lieExp (I := I) (t (Fin.last n) • ⁅A, B⁆), Fin.init t))
  | 0, Ψ, hΨ, A, B => by
    let φ : G → V := fun g ↦ Ψ (g, ![])
    have hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ := hΨ.comp (contMDiff_id.prodMk contMDiff_const)
    have h0 (X Y : LeftInvariantDerivation I G) : (fun t : Fin 2 → ℝ ↦
        Ψ (lieExp (I := I) (Fin.init t (Fin.last 0) • X) *
            lieExp (I := I) (t (Fin.last 1) • Y), Fin.init (Fin.init t))) =
        fun t ↦ φ (lieExp (I := I) (t 0 • X) * lieExp (I := I) (t 1 • Y)) :=
      funext fun _ ↦ congrArg Ψ (Prod.ext rfl (Subsingleton.elim _ ![]))
    have h3 : iteratedPartialAtZero 1
        (fun t : Fin 1 → ℝ ↦ Ψ (lieExp (I := I) (t (Fin.last 0) • ⁅A, B⁆), Fin.init t)) =
        deriv (fun w : ℝ ↦ φ (lieExp (I := I) (w • ⁅A, B⁆))) 0 := by
      rw [iteratedPartialAtZero_one]
      exact congrArg (fun h ↦ deriv h 0)
        (funext fun _ ↦ congrArg Ψ (Prod.ext rfl (Subsingleton.elim _ ![])))
    rw [h0 A B, h0 B A, h3]
    exact iteratedPartialAtZero_lieExp_mul_comm hφ A B
  | m + 1, Ψ, hΨ, A, B => by
    have hinit_diff {k : ℕ} : ContDiff ℝ ∞ (Fin.init : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
      contDiff_pi.2 fun j ↦ contDiff_apply ℝ (fun _ : Fin (k + 1) ↦ ℝ) j.castSucc
    have hslice_smooth (X Y : LeftInvariantDerivation I G) :
        ContDiff ℝ ∞ (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
          Ψ (lieExp (I := I) (Fin.init p.2 (Fin.last m) • X) *
              lieExp (I := I) (p.2 (Fin.last (m + 1)) • Y),
            Fin.cons (α := fun _ ↦ ℝ) p.1 (Fin.init (Fin.init p.2)))) := by
      have h0 : ContMDiff 𝓘(ℝ, ℝ × (Fin (m + 2) → ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × (Fin (m + 2) → ℝ) ↦ Fin.init p.2 (Fin.last m)) :=
        ((contDiff_apply ℝ (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last m).castSucc).comp
          contDiff_snd : ContDiff ℝ ∞ _).contMDiff
      have h1 : ContMDiff 𝓘(ℝ, ℝ × (Fin (m + 2) → ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × (Fin (m + 2) → ℝ) ↦ p.2 (Fin.last (m + 1))) :=
        ((contDiff_apply ℝ (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).comp
          contDiff_snd : ContDiff ℝ ∞ _).contMDiff
      have hg := ((contMDiff_lieExp_smul_apply X).comp h0).mul
        ((contMDiff_lieExp_smul_apply Y).comp h1)
      have hw : ContDiff ℝ ∞ (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
          Fin.cons (α := fun _ ↦ ℝ) p.1 (Fin.init (Fin.init p.2))) :=
        (contDiff_cons (k := m)).comp
          (contDiff_fst.prodMk (hinit_diff.comp (hinit_diff.comp contDiff_snd)))
      exact contMDiff_iff_contDiff.mp (hΨ.comp (hg.prodMk hw.contMDiff))
    let fSlice (X Y : LeftInvariantDerivation I G) : ℝ → V := fun u ↦
      iteratedPartialAtZero (m + 2) (fun t : Fin (m + 2) → ℝ ↦
        Ψ (lieExp (I := I) (Fin.init t (Fin.last m) • X) *
            lieExp (I := I) (t (Fin.last (m + 1)) • Y),
          Fin.cons (α := fun _ ↦ ℝ) u (Fin.init (Fin.init t))))
    have hdSlice (X Y : LeftInvariantDerivation I G) : DifferentiableAt ℝ (fSlice X Y) 0 :=
      (contDiff_iteratedPartialAtZero (m + 2) (hslice_smooth X Y)).contDiffAt.differentiableAt
        (by simp)
    have hstep (u : ℝ) :
        fSlice A B u - fSlice B A u =
          iteratedPartialAtZero (m + 1) (fun s : Fin (m + 1) → ℝ ↦
            Ψ (lieExp (I := I) (s (Fin.last m) • ⁅A, B⁆),
              Fin.cons (α := fun _ ↦ ℝ) u (Fin.init s))) := by
      let Ψu : G × (Fin m → ℝ) → V := fun q ↦ Ψ (q.1, Fin.cons (α := fun _ ↦ ℝ) u q.2)
      have hΨu : ContMDiff (I.prod 𝓘(ℝ, Fin m → ℝ)) 𝓘(ℝ, V) ∞ Ψu :=
        hΨ.comp (contMDiff_fst.prodMk
          (((contDiff_cons (k := m)).comp
            (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ _).contMDiff.comp contMDiff_snd))
      exact iteratedPartialAtZero_lieExp_mul_comm_param m hΨu A B
    have hinit_cons {k : ℕ} (u : ℝ) (s : Fin (k + 1) → ℝ) :
        Fin.init (Fin.cons (α := fun _ ↦ ℝ) u s) = Fin.cons (α := fun _ ↦ ℝ) u (Fin.init s) := by
      funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have hlast_cons {k : ℕ} (u : ℝ) (s : Fin (k + 1) → ℝ) :
        (Fin.cons (α := fun _ ↦ ℝ) u s) (Fin.last (k + 1)) = s (Fin.last k) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have hlhs (X Y : LeftInvariantDerivation I G) :
        iteratedPartialAtZero (m + 3)
          (fun t : Fin (m + 3) → ℝ ↦
            Ψ (lieExp (I := I) (Fin.init t (Fin.last (m + 1)) • X) *
                lieExp (I := I) (t (Fin.last (m + 2)) • Y),
              Fin.init (Fin.init t))) =
          deriv (fSlice X Y) 0 := by
      rw [iteratedPartialAtZero_succ]
      refine congrArg (fun h ↦ deriv h 0) (funext fun u ↦ ?_)
      congr 1; funext t
      rw [hinit_cons, hinit_cons, hlast_cons, hlast_cons]
    have hrhs :
        iteratedPartialAtZero (m + 2)
          (fun t : Fin (m + 2) → ℝ ↦
            Ψ (lieExp (I := I) (t (Fin.last (m + 1)) • ⁅A, B⁆), Fin.init t)) =
          deriv (fun u : ℝ ↦
            iteratedPartialAtZero (m + 1) (fun s : Fin (m + 1) → ℝ ↦
              Ψ (lieExp (I := I) (s (Fin.last m) • ⁅A, B⁆),
                Fin.cons (α := fun _ ↦ ℝ) u (Fin.init s)))) 0 := by
      rw [iteratedPartialAtZero_succ]
      refine congrArg (fun h ↦ deriv h 0) (funext fun u ↦ ?_)
      congr 1; funext s
      rw [hlast_cons, hinit_cons]
    rw [hlhs A B, hlhs B A, hrhs, ← deriv_sub (hdSlice A B) (hdSlice B A)]
    exact congrArg (fun h ↦ deriv h 0) (funext hstep)

end FiniteDimTarget

end Commutator

section PermHelpers

private def insertPerm {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, σ)

private lemma insertPerm_zero {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    insertPerm i σ 0 = i := by simp [insertPerm]

private lemma insertPerm_succ {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    insertPerm i σ j.succ = i.succAbove (σ j) := by simp [insertPerm]

private lemma sign_insertPerm {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (insertPerm i σ) = (-1) ^ (i : ℕ) * Equiv.Perm.sign σ := by
  rw [insertPerm, map_mul, ← Equiv.Perm.inv_def, Equiv.Perm.sign_inv, Fin.sign_cycleRange,
    Equiv.Perm.decomposeFin.symm_sign]
  simp

private def insertPermEquiv (k : ℕ) :
    (Fin (k + 1) × Equiv.Perm (Fin k)) ≃ Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (fun p ↦ insertPerm p.1 p.2) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ h
      have hi : i₁ = i₂ := by
        simpa only [insertPerm_zero] using congrArg (fun π : Equiv.Perm (Fin (k + 1)) ↦ π 0) h
      subst hi
      refine Prod.ext rfl (Equiv.ext fun j ↦ @Fin.succAbove_right_injective _ i₁ _ _ ?_)
      simpa only [insertPerm_succ] using congrArg (fun π : Equiv.Perm (Fin (k + 1)) ↦ π j.succ) h
    · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_succ]

@[simp]
private lemma insertPermEquiv_apply {k : ℕ} (p : Fin (k + 1) × Equiv.Perm (Fin k)) :
    insertPermEquiv k p = insertPerm p.1 p.2 := rfl

private def pairPerm {n : ℕ} (i j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 2)) :=
  insertPerm i.castSucc (insertPerm j τ)

private lemma pairPerm_zero {n : ℕ} (i j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    pairPerm i j τ 0 = i.castSucc := insertPerm_zero _ _

private lemma pairPerm_one {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (τ : Equiv.Perm (Fin n)) :
    pairPerm i j τ 1 = j.succ := by
  change insertPerm i.castSucc (insertPerm j τ) (0 : Fin (n + 1)).succ = j.succ
  rw [insertPerm_succ, insertPerm_zero]
  exact Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)

private lemma pairPerm_succ_succ {n : ℕ} (i j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (l : Fin n) :
    pairPerm i j τ l.succ.succ = i.castSucc.succAbove (j.succAbove (τ l)) := by
  rw [pairPerm, insertPerm_succ, insertPerm_succ]

private lemma sign_pairPerm {n : ℕ} (i j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (pairPerm i j τ) = (-1) ^ (i.val + j.val) * Equiv.Perm.sign τ := by
  rw [pairPerm, sign_insertPerm, sign_insertPerm, Fin.val_castSucc, pow_add, mul_assoc]

private def shiftTwoPerm (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  pairPerm (Fin.last n) (Fin.last n) 1

private lemma shiftTwoPerm_zero (n : ℕ) : shiftTwoPerm n 0 = (Fin.last n).castSucc :=
  pairPerm_zero _ _ _

private lemma shiftTwoPerm_one (n : ℕ) : shiftTwoPerm n 1 = Fin.last (n + 1) :=
  (pairPerm_one le_rfl _).trans (Fin.succ_last n)

private lemma shiftTwoPerm_succ_succ (n : ℕ) (l : Fin n) :
    shiftTwoPerm n l.succ.succ = l.castSucc.castSucc := by
  rw [shiftTwoPerm, pairPerm_succ_succ, Equiv.Perm.one_apply,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last l),
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last l))]

private def moveToLastPerm {n : ℕ} (m : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  insertPerm (Fin.last n) 1 * (insertPerm m 1).symm

private lemma moveToLastPerm_self {n : ℕ} (m : Fin (n + 1)) :
    moveToLastPerm m m = Fin.last n := by
  have hm : (insertPerm m (1 : Equiv.Perm (Fin n))).symm m = 0 :=
    (insertPerm m 1).symm_apply_eq.mpr (insertPerm_zero m 1).symm
  simp [moveToLastPerm, hm, insertPerm_zero]

private lemma moveToLastPerm_succAbove {n : ℕ} (m : Fin (n + 1)) (l : Fin n) :
    moveToLastPerm m (m.succAbove l) = l.castSucc := by
  have hl : (insertPerm m (1 : Equiv.Perm (Fin n))).symm (m.succAbove l) = l.succ :=
    (insertPerm m 1).symm_apply_eq.mpr (insertPerm_succ m 1 l).symm
  simp [moveToLastPerm, hl, insertPerm_succ,
    Fin.succAbove_of_castSucc_lt (Fin.last n) l (Fin.castSucc_lt_last l)]

end PermHelpers

namespace SmoothRep

section VanEstMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma contDiff_eval_lieExp [T2Space G] {k : ℕ} (F : SmoothCochain I G V k)
    (v : Fin k → LeftInvariantDerivation I G) :
    ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ F (fun i ↦ lieExp (I := I) (t i • v i))) := by
  have htuple : ContMDiff 𝓘(ℝ, Fin k → ℝ) (ModelWithCorners.pi fun _ : Fin k ↦ I) ∞
      (fun t : Fin k → ℝ ↦ fun i : Fin k ↦ lieExp (I := I) (t i • v i)) :=
    contMDiff_pi_iff.2 fun i ↦ (contMDiff_lieExp_smul_apply (v i)).comp
      (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i : ContDiff ℝ ∞ _).contMDiff
  exact contMDiff_iff_contDiff.mp (F.contMDiff.comp htuple)

private lemma rawVanEst_eq_fderiv [T2Space G] {m : ℕ} (F : SmoothCochain I G V (m + 1))
    (v : Fin (m + 1) → LeftInvariantDerivation I G) (i₀ : Fin (m + 1)) :
    ∃ L : LeftInvariantDerivation I G →ₗ[ℝ] V,
      ∀ X : LeftInvariantDerivation I G,
        iteratedPartialAtZero (m + 1)
          (fun t : Fin (m + 1) → ℝ ↦
            F (fun i ↦ lieExp (I := I) (t i • Function.update v i₀ X i))) = L X := by
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  have hτ_ne : ∀ {i : Fin (m + 1)}, i ≠ i₀ → τ i ≠ 0 := fun {i} hi h0 ↦
    hi (τ.injective (h0.trans (Equiv.swap_apply_right 0 i₀).symm))
  let eL : LeftInvariantDerivation I G ≃ₗᵢ[ℝ] E :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let Ψ : E → V := fun w ↦
    iteratedPartialAtZero m (fun s : Fin m → ℝ ↦
      F (fun i ↦ if h : i = i₀ then lieExp (I := I) (eL.symm w)
        else lieExp (I := I) (s ((τ i).pred (hτ_ne h)) • v i)))
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    have hgt : ContMDiff 𝓘(ℝ, E × (Fin m → ℝ)) (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ I) ∞
        (fun p : E × (Fin m → ℝ) ↦ fun i : Fin (m + 1) ↦
          if h : i = i₀ then lieExp (I := I) (eL.symm p.1)
          else lieExp (I := I) (p.2 ((τ i).pred (hτ_ne h)) • v i)) := by
      refine contMDiff_pi_iff.2 fun i ↦ ?_
      by_cases h : i = i₀
      · simp only [h, ↓reduceDIte]
        exact (contMDiff_lieExp (I := I) (G := G)).comp
          ((eL.symm.contDiff.comp contDiff_fst : ContDiff ℝ ∞ _).contMDiff)
      · simp only [h, ↓reduceDIte]
        exact (contMDiff_lieExp_smul_apply (v i)).comp
          (((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) ((τ i).pred (hτ_ne h))).comp
            contDiff_snd : ContDiff ℝ ∞ _).contMDiff)
    exact contDiff_iteratedPartialAtZero m (contMDiff_iff_contDiff.mp (F.contMDiff.comp hgt))
  have hΨ_diff : DifferentiableAt ℝ Ψ 0 := hΨ_smooth.contDiffAt.differentiableAt (by simp)
  refine ⟨(fderiv ℝ Ψ 0).toLinearMap.comp eL.toLinearEquiv.toLinearMap, fun X ↦ ?_⟩
  rw [(iteratedPartialAtZero_perm τ (contDiff_eval_lieExp F (Function.update v i₀ X))).symm,
    iteratedPartialAtZero_succ]
  have hlin : HasDerivAt (fun u : ℝ ↦ u • eL X) ((1 : ℝ) • eL X) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (eL X)
  rw [one_smul] at hlin
  refine (congrArg (fun h ↦ deriv h 0) (funext fun u ↦ ?_)).trans
    (hΨ_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin (zero_smul ℝ (eL X)).symm).deriv
  congr 1; funext s; congr 1; funext i
  dsimp only [Function.comp_apply]
  by_cases h : i = i₀
  · subst h
    simp only [↓reduceDIte, τ, Equiv.swap_apply_right, Fin.cons_zero, Function.update_self]
    rw [map_smul, eL.symm_apply_apply]
  · simp only [h, ↓reduceDIte, Function.update_of_ne h]
    conv_lhs => rw [← Fin.succ_pred (τ i) (hτ_ne h), Fin.cons_succ]

private def rawVanEstMultilinear [T2Space G] (k : ℕ) (F : SmoothCochain I G V k) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ LeftInvariantDerivation I G) V where
  toFun v := iteratedPartialAtZero k (fun t : Fin k → ℝ ↦ F (fun i ↦ lieExp (I := I) (t i • v i)))
  map_update_add' := by
    intro inst v i₀ X Y
    cases k with
    | zero => exact Fin.elim0 i₀
    | succ m =>
      obtain rfl : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
      obtain ⟨L, hL⟩ := rawVanEst_eq_fderiv F v i₀
      rw [hL (X + Y), hL X, hL Y, map_add]
  map_update_smul' := by
    intro inst v i₀ c X
    cases k with
    | zero => exact Fin.elim0 i₀
    | succ m =>
      obtain rfl : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
      obtain ⟨L, hL⟩ := rawVanEst_eq_fderiv F v i₀
      rw [hL (c • X), hL X, map_smul, RingHom.id_apply]

/-- The **Van Est cochain map** in degree `k`, sending a smooth group cochain
`F : SmoothCochain I G V k` to the alternating Chevalley–Eilenberg `k`-cochain obtained by
antisymmetrizing the `k`-th mixed partial derivative of
`(t₀, …, t_{k - 1}) ↦ F (lieExp (t₀ • v₀), …, lieExp (t_{k - 1} • v_{k - 1}))` at `0`. -/
def vanEstMap (ρ : SmoothRep I G V) (k : ℕ) :
    SmoothCochain I G V k →ₗ[ℝ]
      (LeftInvariantDerivation I G [⋀^Fin k]→ₗ[ℝ] ρ.LieModuleCarrier) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  { toFun F :=
      MultilinearMap.alternatization
        (ρ.equiv.symm.toLinearMap.compMultilinearMap (rawVanEstMultilinear k F))
    map_add' F₁ F₂ := by
      ext v; apply ρ.equiv.injective
      simp only [add_apply, map_add, MultilinearMap.alternatization_apply,
        LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply, map_sum,
        Units.smul_def, map_zsmul, LinearEquiv.coe_toLinearMap, ρ.equiv.apply_symm_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← zsmul_add]
      exact congrArg _ (iteratedPartialAtZero_add k (contDiff_eval_lieExp F₁ (v ∘ σ))
        (contDiff_eval_lieExp F₂ (v ∘ σ)))
    map_smul' c F := by
      ext v; apply ρ.equiv.injective
      simp only [RingHom.id_apply, smul_apply, map_smul, MultilinearMap.alternatization_apply,
        LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply, map_sum,
        Units.smul_def, map_zsmul, LinearEquiv.coe_toLinearMap, ρ.equiv.apply_symm_apply,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [smul_comm c]
      exact congrArg _ (iteratedPartialAtZero_smul c k (contDiff_eval_lieExp F (v ∘ σ))) }

/-- Explicit alternating partial-derivative formula for `SmoothRep.vanEstMap`. -/
theorem vanEstMap_apply (ρ : SmoothRep I G V) (k : ℕ)
    (F : SmoothCochain I G V k) (v : Fin k → LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ρ.equiv (ρ.vanEstMap k F v) = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
      iteratedPartialAtZero k
        (fun t : Fin k → ℝ ↦ F (fun i ↦ lieExp (I := I) (t i • v (σ i)))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; dsimp only
  change ρ.equiv (MultilinearMap.alternatization
    (ρ.equiv.symm.toLinearMap.compMultilinearMap (rawVanEstMultilinear k F)) v) = _
  rw [MultilinearMap.alternatization_apply, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, map_zsmul, MultilinearMap.domDomCongr_apply,
    LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
    ρ.equiv.apply_symm_apply]; rfl

/-- In degree `0`, `SmoothRep.vanEstMap` evaluates the `0`-cochain on the empty tuple. -/
@[simp]
theorem vanEstMap_zero_apply (ρ : SmoothRep I G V) (F : SmoothCochain I G V 0)
    (v : Fin 0 → LeftInvariantDerivation I G) :
    ρ.equiv (ρ.vanEstMap 0 F v) = F ![] := by
  have hv := ρ.vanEstMap_apply 0 F v; dsimp only at hv; rw [hv]
  simp only [Finset.univ_unique, Equiv.Perm.default_eq, Equiv.Perm.sign_one, Units.val_one,
    one_smul, Finset.sum_singleton, iteratedPartialAtZero_zero]
  exact congrArg F (Subsingleton.elim _ ![])

/-- In degree `1`, `SmoothRep.vanEstMap` differentiates `t ↦ F ![lieExp (t • v 0)]` at `t = 0`. -/
theorem vanEstMap_one_apply (ρ : SmoothRep I G V) (F : SmoothCochain I G V 1)
    (v : Fin 1 → LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ρ.equiv (ρ.vanEstMap 1 F v) = deriv (fun t : ℝ ↦ F ![lieExp (I := I) (t • v 0)]) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; dsimp only
  have hv := ρ.vanEstMap_apply 1 F v; dsimp only at hv; rw [hv]
  simp only [Finset.univ_unique, Equiv.Perm.default_eq, Equiv.Perm.sign_one, Units.val_one,
    one_smul, Finset.sum_singleton, Equiv.Perm.one_apply, iteratedPartialAtZero_one]
  refine congrArg (fun h ↦ deriv h 0) (funext fun _ ↦ congrArg F (funext fun i ↦ ?_))
  fin_cases i; rfl

private lemma contMDiff_tuple_lieExp [T2Space G] {k : ℕ}
    (w : Fin k → LeftInvariantDerivation I G) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) (ModelWithCorners.pi fun _ : Fin k ↦ I) ∞
      (fun t : Fin k → ℝ ↦ fun r : Fin k ↦ lieExp (I := I) (t r • w r)) :=
  contMDiff_pi_iff.2 fun r ↦ (contMDiff_lieExp_smul_apply (w r)).comp
    (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) r : ContDiff ℝ ∞ _).contMDiff

private lemma contDiff_faceZero_lieExp [T2Space G] (ρ : SmoothRep I G V) {n : ℕ}
    (F : SmoothCochain I G V (n + 1)) (w : Fin (n + 2) → LeftInvariantDerivation I G) :
    ContDiff ℝ ∞ (fun t : Fin (n + 2) → ℝ ↦
      ρ (lieExp (I := I) (t 0 • w 0)) (F (Fin.tail (fun r ↦ lieExp (I := I) (t r • w r))))) := by
  have h0 : ContMDiff 𝓘(ℝ, Fin (n + 2) → ℝ) I ∞
      (fun t : Fin (n + 2) → ℝ ↦ lieExp (I := I) (t 0 • w 0)) :=
    (contMDiff_lieExp_smul_apply (w 0)).comp
      (contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) 0 : ContDiff ℝ ∞ _).contMDiff
  have htail := (F.contMDiff.comp (contMDiff_faceZero (I := I) (G := G) (n + 1))).comp
    (contMDiff_tuple_lieExp w)
  exact contMDiff_iff_contDiff.mp ((ρ.contMDiff.comp h0).clm_apply htail)

private lemma contDiff_faceMul_lieExp [T2Space G] {n : ℕ} (m : Fin (n + 1))
    (F : SmoothCochain I G V (n + 1)) (w : Fin (n + 2) → LeftInvariantDerivation I G) :
    ContDiff ℝ ∞ (fun t : Fin (n + 2) → ℝ ↦
      F (faceMul m (fun r ↦ lieExp (I := I) (t r • w r)))) :=
  contMDiff_iff_contDiff.mp
    ((F.contMDiff.comp (contMDiff_faceMul (I := I) (G := G) m)).comp (contMDiff_tuple_lieExp w))

private lemma contDiff_faceLast_lieExp [T2Space G] {n : ℕ}
    (F : SmoothCochain I G V (n + 1)) (w : Fin (n + 2) → LeftInvariantDerivation I G) :
    ContDiff ℝ ∞ (fun t : Fin (n + 2) → ℝ ↦
      F (Fin.init (fun r ↦ lieExp (I := I) (t r • w r)))) :=
  contMDiff_iff_contDiff.mp
    ((F.contMDiff.comp (contMDiff_faceLast (I := I) (G := G) (n + 1))).comp
      (contMDiff_tuple_lieExp w))

private lemma vanEst_faceLast_eq_zero [T2Space G] {n : ℕ}
    (F : SmoothCochain I G V (n + 1)) (w : Fin (n + 2) → LeftInvariantDerivation I G) :
    iteratedPartialAtZero (n + 2)
      (fun t : Fin (n + 2) → ℝ ↦ F (Fin.init (fun r ↦ lieExp (I := I) (t r • w r)))) = 0 := by
  let g : (Fin (n + 1) → ℝ) → V := fun u ↦ F (fun j ↦ lieExp (I := I) (u j • w j.castSucc))
  have heq : (fun t : Fin (n + 2) → ℝ ↦ F (Fin.init (fun r ↦ lieExp (I := I) (t r • w r)))) =
      fun t ↦ g ((Fin.last (n + 1)).removeNth t) :=
    funext fun t ↦ congrArg F (funext fun j ↦ by
      simp only [Fin.init, Fin.removeNth_apply,
        Fin.succAbove_of_castSucc_lt (Fin.last (n + 1)) j (Fin.castSucc_lt_last j)])
  rw [heq]
  exact iteratedPartialAtZero_eq_zero_of_indep (Fin.last (n + 1)) g

variable [FiniteDimensional ℝ V]

private lemma vanEst_faceZero_sum [T2Space G] (ρ : SmoothRep I G V) {n : ℕ}
    (F : SmoothCochain I G V (n + 1)) (v : Fin (n + 2) → LeftInvariantDerivation I G) :
    ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) •
        iteratedPartialAtZero (n + 2) (fun t : Fin (n + 2) → ℝ ↦
          ρ (lieExp (I := I) (t 0 • v (σ 0)))
            (F (Fin.tail (fun r ↦ lieExp (I := I) (t r • v (σ r)))))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ρ.lieRep (v i) (ρ.equiv (ρ.vanEstMap (n + 1) F (i.removeNth v))) := by
  have hterm (σ : Equiv.Perm (Fin (n + 2))) :
      iteratedPartialAtZero (n + 2) (fun t : Fin (n + 2) → ℝ ↦
        ρ (lieExp (I := I) (t 0 • v (σ 0)))
          (F (Fin.tail (fun r ↦ lieExp (I := I) (t r • v (σ r)))))) =
        ρ.lieRep (v (σ 0)) (iteratedPartialAtZero (n + 1)
          (fun w : Fin (n + 1) → ℝ ↦ F (fun j ↦ lieExp (I := I) (w j • v (σ j.succ))))) := by
    rw [iteratedPartialAtZero_succ]
    let W : V := iteratedPartialAtZero (n + 1)
      (fun w : Fin (n + 1) → ℝ ↦ F (fun j ↦ lieExp (I := I) (w j • v (σ j.succ))))
    refine (congrArg (fun h ↦ deriv h 0) (funext fun u ↦ ?_)).trans
      (ρ.hasDerivAt_comp_lieExp (v (σ 0)) W).deriv
    refine (congrArg (iteratedPartialAtZero (n + 1)) (funext fun w ↦ ?_)).trans
      (map_iteratedPartialAtZero (ρ (lieExp (I := I) (u • v (σ 0)))) (n + 1)
        (contDiff_eval_lieExp F (fun j ↦ v (σ j.succ)))).symm
    simp only [Fin.cons_zero]
    exact congrArg (ρ (lieExp (I := I) (u • v (σ 0))))
      (congrArg F (funext fun j ↦ by simp [Fin.tail]))
  simp only [hterm]
  rw [← (insertPermEquiv (n + 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv := ρ.vanEstMap_apply (n + 1) F (i.removeNth v); dsimp only at hv
  rw [hv, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [insertPermEquiv_apply, sign_insertPerm, insertPerm_zero]
  simp only [insertPerm_succ, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, map_zsmul, mul_smul]
  rfl

private lemma faceMul_eq_insertNth_pairPerm {G₀ : Type*} [Mul G₀] {n : ℕ} (m : Fin (n + 1))
    (a : Fin (n + 2) → G₀) :
    faceMul m a = m.insertNth (α := fun _ ↦ G₀) (a (pairPerm m m 1 0) * a (pairPerm m m 1 1))
      (fun l : Fin n ↦ a (pairPerm m m 1 l.succ.succ)) := by
  ext q; refine m.succAboveCases ?_ (fun l ↦ ?_) q
  · rw [Fin.insertNth_apply_same, faceMul_apply_self, pairPerm_zero, pairPerm_one le_rfl]
  · rw [Fin.insertNth_apply_succAbove, pairPerm_succ_succ, Equiv.Perm.one_apply]
    rcases lt_or_ge l.castSucc m with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt m l hlt,
        Fin.succAbove_of_castSucc_lt m.castSucc l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt),
        faceMul_apply_lt hlt]
    · have hlt' : m < l.succ := Fin.lt_def.mpr (by
        have := Fin.le_def.mp hge; simp at this ⊢; omega)
      rw [Fin.succAbove_of_le_castSucc m l hge,
        Fin.succAbove_of_le_castSucc m.castSucc l.succ (Fin.castSucc_le_castSucc_iff.mpr hlt'.le),
        faceMul_apply_gt hlt']

private lemma vanEst_faceMul_fixed_m [T2Space G] {n : ℕ} (m : Fin (n + 1))
    (F : SmoothCochain I G V (n + 1)) (v : Fin (n + 2) → LeftInvariantDerivation I G) :
    ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) •
        iteratedPartialAtZero (n + 2) (fun t : Fin (n + 2) → ℝ ↦
          F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r))))) =
      ∑ ρ₀ ∈ Finset.univ.filter (fun ρ₀ : Equiv.Perm (Fin (n + 2)) ↦ ρ₀ 0 < ρ₀ 1),
        (Equiv.Perm.sign ρ₀ : ℤ) • iteratedPartialAtZero (n + 1) (fun s : Fin (n + 1) → ℝ ↦
          F (fun q ↦ lieExp (I := I)
            (s q • m.insertNth (α := fun _ ↦ LeftInvariantDerivation I G) ⁅v (ρ₀ 0), v (ρ₀ 1)⁆
              (fun l : Fin n ↦ v (ρ₀ l.succ.succ)) q))) := by
  let αm : Equiv.Perm (Fin (n + 2)) := pairPerm m m 1
  have hsign_αm : Equiv.Perm.sign αm = 1 := by
    rw [sign_pairPerm, Equiv.Perm.sign_one, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow]
  let term : Equiv.Perm (Fin (n + 2)) → V := fun ρ₀ ↦
    (Equiv.Perm.sign ρ₀ : ℤ) • iteratedPartialAtZero (n + 2) (fun t : Fin (n + 2) → ℝ ↦
      F (m.insertNth (α := fun _ ↦ G)
          (lieExp (I := I) (Fin.init t (Fin.last n) • v (ρ₀ 0)) *
            lieExp (I := I) (t (Fin.last (n + 1)) • v (ρ₀ 1)))
        (fun l : Fin n ↦ lieExp (I := I) (Fin.init (Fin.init t) l • v (ρ₀ l.succ.succ)))))
  have hreidx : (∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) •
        iteratedPartialAtZero (n + 2) (fun t ↦
          F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r)))))) = ∑ ρ₀, term ρ₀ := by
    rw [← Equiv.sum_comp (Equiv.mulRight αm⁻¹)]; refine Finset.sum_congr rfl fun ρ₀ _ ↦ ?_
    have hsgn : Equiv.Perm.sign (ρ₀ * αm⁻¹) = Equiv.Perm.sign ρ₀ := by
      rw [map_mul, Equiv.Perm.sign_inv, hsign_αm, mul_one]
    change (Equiv.Perm.sign (ρ₀ * αm⁻¹) : ℤ) • iteratedPartialAtZero (n + 2)
      (fun t ↦ F (faceMul m (fun r ↦ lieExp (I := I) (t r • v ((ρ₀ * αm⁻¹) r))))) = term ρ₀
    dsimp only [term]; rw [hsgn]; congr 1
    let κ : Equiv.Perm (Fin (n + 2)) := shiftTwoPerm n * αm⁻¹
    rw [← iteratedPartialAtZero_perm κ (contDiff_faceMul_lieExp m F (fun r ↦ v ((ρ₀ * αm⁻¹) r)))]
    congr 1; funext t; rw [faceMul_eq_insertNth_pairPerm m]
    have hα0 : (ρ₀ * αm⁻¹) (αm 0) = ρ₀ 0 := by simp
    have hα1 : (ρ₀ * αm⁻¹) (αm 1) = ρ₀ 1 := by simp
    have hαl (l : Fin n) : (ρ₀ * αm⁻¹) (αm l.succ.succ) = ρ₀ l.succ.succ := by simp
    have hk0 : κ (αm 0) = (Fin.last n).castSucc := by simp [κ, shiftTwoPerm_zero]
    have hk1 : κ (αm 1) = Fin.last (n + 1) := by simp [κ, shiftTwoPerm_one]
    have hkl (l : Fin n) : κ (αm l.succ.succ) = l.castSucc.castSucc := by
      simp [κ, shiftTwoPerm_succ_succ]
    simp only [Function.comp_apply, αm, hα0, hα1, hαl, hk0, hk1, hkl, Fin.init]
  rw [hreidx, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ρ₀ : Equiv.Perm (Fin (n + 2)) ↦ ρ₀ 0 < ρ₀ 1)]
  let sw : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hbij : (∑ ρ₀ ∈ Finset.univ.filter (fun ρ₀ : Equiv.Perm (Fin (n + 2)) ↦ ¬ ρ₀ 0 < ρ₀ 1),
        term ρ₀) = ∑ ρ₀ ∈ Finset.univ.filter (fun ρ₀ ↦ ρ₀ 0 < ρ₀ 1), term (ρ₀ * sw) := by
    refine (Finset.sum_nbij (fun ρ₀ : Equiv.Perm (Fin (n + 2)) ↦ ρ₀ * sw) (fun ρ₀ hρ₀ ↦ ?_)
      (fun ρ₁ _ ρ₂ _ h ↦ mul_right_cancel h)
      (fun ρ₀ hρ₀ ↦ ⟨ρ₀ * sw, ?_, by simp [sw, mul_assoc]⟩) (fun _ _ ↦ rfl)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, not_lt] at hρ₀ ⊢; exact hρ₀.le
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, sw,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hρ₀ ⊢
      exact lt_of_le_of_ne hρ₀ (fun h ↦ h01 (ρ₀.injective h.symm))
  rw [hbij, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ρ₀ _ ↦ ?_
  let Ψ : G × (Fin n → ℝ) → V := fun p ↦
    F (m.insertNth (α := fun _ ↦ G) p.1
      (fun l : Fin n ↦ lieExp (I := I) (p.2 l • v (ρ₀ l.succ.succ))))
  have hΨ : ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, V) ∞ Ψ := by
    refine F.contMDiff.comp (contMDiff_pi_iff.2 fun q ↦ m.succAboveCases ?_ (fun l ↦ ?_) q)
    · simpa only [Fin.insertNth_apply_same] using contMDiff_fst
    · simp only [Fin.insertNth_apply_succAbove]
      exact (contMDiff_lieExp_smul_apply (v (ρ₀ l.succ.succ))).comp
        ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l : ContDiff ℝ ∞ _).contMDiff.comp contMDiff_snd)
  have hsw_sgn : Equiv.Perm.sign (ρ₀ * sw) = -Equiv.Perm.sign ρ₀ := by
    rw [map_mul, Equiv.Perm.sign_swap h01, mul_neg_one]
  have hsw_l (l : Fin n) : (ρ₀ * sw) l.succ.succ = ρ₀ l.succ.succ := by
    have hne1 : l.succ.succ ≠ 1 := by
      rw [← Fin.succ_zero_eq_one]; exact (Fin.succ_injective _).ne (Fin.succ_ne_zero l)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]
  have hpair : term ρ₀ + term (ρ₀ * sw) = (Equiv.Perm.sign ρ₀ : ℤ) •
      iteratedPartialAtZero (n + 1) (fun s : Fin (n + 1) → ℝ ↦
        Ψ (lieExp (I := I) (s (Fin.last n) • ⁅v (ρ₀ 0), v (ρ₀ 1)⁆), Fin.init s)) := by
    dsimp only [term]
    have h0 : (ρ₀ * sw) 0 = ρ₀ 1 := by simp [sw]
    have h1 : (ρ₀ * sw) 1 = ρ₀ 0 := by simp [sw]
    simp only [hsw_sgn, Units.val_neg, h0, h1, hsw_l, neg_smul, ← sub_eq_add_neg, ← zsmul_sub]
    exact congrArg _ (iteratedPartialAtZero_lieExp_mul_comm_param n hΨ (v (ρ₀ 0)) (v (ρ₀ 1)))
  rw [hpair]; congr 1
  let wVec := m.insertNth (α := fun _ ↦ LeftInvariantDerivation I G) ⁅v (ρ₀ 0), v (ρ₀ 1)⁆
    (fun l : Fin n ↦ v (ρ₀ l.succ.succ))
  rw [← iteratedPartialAtZero_perm (moveToLastPerm m) (contDiff_eval_lieExp F wVec)]
  congr 1; funext s; dsimp only [Ψ, wVec]
  refine congrArg F (funext fun q ↦ m.succAboveCases ?_ (fun l ↦ ?_) q)
  · simp [moveToLastPerm_self]
  · simp [moveToLastPerm_succAbove, Fin.init]

private lemma vanEst_faceMul_sum [T2Space G] (ρ : SmoothRep I G V) {n : ℕ}
    (F : SmoothCochain I G V (n + 1)) (v : Fin (n + 2) → LeftInvariantDerivation I G) :
    ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) •
        ∑ m : Fin (n + 1), (-1 : ℝ) ^ (m.val + 1) •
          iteratedPartialAtZero (n + 2) (fun t : Fin (n + 2) → ℝ ↦
            F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r))))) =
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i.val + j.val + 1) •
        ρ.equiv (ρ.vanEstMap (n + 1) F
          (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)))) := by
  have hcast {m : ℕ} (x : V) : (-1 : ℝ) ^ m • x = ((-1 : ℤ) ^ m) • x := by
    rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
  simp_rw [hcast, Finset.smul_sum]; rw [Finset.sum_comm]
  have hm_pull : (∑ m : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) • ((-1 : ℤ) ^ (m.val + 1)) •
          iteratedPartialAtZero (n + 2) (fun t ↦
            F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r)))))) =
      ∑ m : Fin (n + 1), ((-1 : ℤ) ^ (m.val + 1)) • ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) • iteratedPartialAtZero (n + 2) (fun t ↦
          F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r))))) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [hm_pull]; simp_rw [vanEst_faceMul_fixed_m _ F v, Finset.smul_sum]; rw [Finset.sum_comm]
  let S : Finset ((Fin (n + 1) × Fin (n + 1)) × Equiv.Perm (Fin n)) :=
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≤ p.2) ×ˢ Finset.univ
  let Φ : (Fin (n + 1) × Fin (n + 1)) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 2)) :=
    fun x ↦ pairPerm x.1.1 x.1.2 x.2.symm
  let Gterm (ρ₀ : Equiv.Perm (Fin (n + 2))) : V :=
    ∑ m : Fin (n + 1), ((-1 : ℤ) ^ (m.val + 1)) • (Equiv.Perm.sign ρ₀ : ℤ) •
      iteratedPartialAtZero (n + 1) (fun s : Fin (n + 1) → ℝ ↦
        F (fun q ↦ lieExp (I := I)
          (s q • m.insertNth (α := fun _ ↦ LeftInvariantDerivation I G) ⁅v (ρ₀ 0), v (ρ₀ 1)⁆
            (fun l : Fin n ↦ v (ρ₀ l.succ.succ)) q)))
  change ∑ ρ₀ ∈ Finset.univ.filter (fun ρ₀ : Equiv.Perm (Fin (n + 2)) ↦ ρ₀ 0 < ρ₀ 1),
    Gterm ρ₀ = _
  have hbij : (∑ ρ₀ ∈ Finset.univ.filter (fun ρ₀ : Equiv.Perm (Fin (n + 2)) ↦ ρ₀ 0 < ρ₀ 1),
        Gterm ρ₀) = ∑ x ∈ S, Gterm (Φ x) := by
    symm; refine Finset.sum_nbij Φ
      (fun x hx ↦ by
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ, pairPerm_zero, pairPerm_one hx]
        exact Fin.lt_def.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hx)))
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hx₁ hx₂
        have hi : x₁.1.1 = x₂.1.1 := Fin.castSucc_injective (n + 1) <| by
          simpa only [Φ, pairPerm_zero] using congrArg (fun π : Equiv.Perm (Fin (n + 2)) ↦ π 0) h
        have hj : x₁.1.2 = x₂.1.2 := Fin.succ_injective (n + 1) <| by
          simpa only [Φ, pairPerm_one hx₁, pairPerm_one hx₂] using
            congrArg (fun π : Equiv.Perm (Fin (n + 2)) ↦ π 1) h
        refine Prod.ext (Prod.ext hi hj) (Equiv.symm_bijective.injective (Equiv.ext fun l ↦ ?_))
        have hl := congrArg (fun π : Equiv.Perm (Fin (n + 2)) ↦ π l.succ.succ) h
        simp only [Φ, pairPerm_succ_succ, hi, hj] at hl
        exact Fin.succAbove_right_injective (Fin.succAbove_right_injective hl))
      (fun ρ₀ hρ₀ ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ₀
        let p₁ := (insertPermEquiv (n + 1)).symm ρ₀
        have hp₁ : insertPerm p₁.1 p₁.2 = ρ₀ := (insertPermEquiv (n + 1)).apply_symm_apply ρ₀
        let p₂ := (insertPermEquiv n).symm p₁.2
        have hp₂ : insertPerm p₂.1 p₂.2 = p₁.2 := (insertPermEquiv n).apply_symm_apply p₁.2
        have hρ0 : ρ₀ 0 = p₁.1 := by rw [← hp₁, insertPerm_zero]
        have hρ1 : ρ₀ 1 = p₁.1.succAbove p₂.1 := by
          change ρ₀ (0 : Fin (n + 1)).succ = _; rw [← hp₁, insertPerm_succ, ← hp₂, insertPerm_zero]
        rw [hρ0, hρ1] at hρ₀
        have hle_cs : p₁.1 ≤ p₂.1.castSucc := by
          by_contra hlt; rw [not_le] at hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hρ₀; exact lt_asymm hρ₀ hlt
        have hne_last : p₁.1 ≠ Fin.last (n + 1) := fun hlast ↦
          not_le_of_gt (Fin.castSucc_lt_last p₂.1) (hlast ▸ hle_cs)
        let i : Fin (n + 1) := p₁.1.castPred hne_last
        have hi : i.castSucc = p₁.1 := Fin.castSucc_castPred p₁.1 hne_last
        refine ⟨((i, p₂.1), p₂.2.symm), by simp [S, Fin.castSucc_le_castSucc_iff.mp (hi ▸ hle_cs)],
          ?_⟩
        dsimp only [Φ, pairPerm]; rw [Equiv.symm_symm, hi, hp₂, hp₁])
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_product, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hIci : (∑ j : Fin (n + 1),
        if i ≤ j then ∑ τ : Equiv.Perm (Fin n), Gterm (Φ ((i, j), τ)) else 0) =
      ∑ j ≥ i, ∑ τ : Equiv.Perm (Fin n), Gterm (Φ ((i, j), τ)) := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  rw [hIci]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≤ j := Finset.mem_Ici.mp hj
  dsimp only [Gterm]; rw [Finset.sum_comm]
  let wIJ : Fin (n + 1) → LeftInvariantDerivation I G :=
    Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))
  have hv := ρ.vanEstMap_apply (n + 1) F wIJ; dsimp only at hv; rw [hv, Finset.smul_sum]
  let eInv := (insertPermEquiv n).trans (Equiv.inv (Equiv.Perm (Fin (n + 1))))
  rw [← eInv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsgn_Φ : Equiv.Perm.sign (Φ ((i, j), τ)) = (-1) ^ (i.val + j.val) * Equiv.Perm.sign τ := by
    dsimp only [Φ]; rw [sign_pairPerm]; congr 1; exact Equiv.Perm.sign_inv τ
  have hsgn_π : Equiv.Perm.sign (eInv (m, τ)) = (-1) ^ m.val * Equiv.Perm.sign τ := by
    change Equiv.Perm.sign (insertPerm m τ)⁻¹ = _; rw [Equiv.Perm.sign_inv, sign_insertPerm]
  have hcoef : ((-1 : ℤ) ^ (m.val + 1)) * (Equiv.Perm.sign (Φ ((i, j), τ)) : ℤ) =
      ((-1 : ℤ) ^ (i.val + j.val + 1)) * (Equiv.Perm.sign (eInv (m, τ)) : ℤ) := by
    rw [hsgn_Φ, hsgn_π]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; ring
  rw [smul_smul, smul_smul, hcoef]
  congr 1; congr 1; funext s; refine congrArg F (funext fun q ↦ ?_); congr 1; congr 1
  refine m.succAboveCases ?_ (fun l ↦ ?_) q
  · have hπm : eInv (m, τ) m = 0 := (insertPerm m τ).symm_apply_eq.mpr (insertPerm_zero m τ).symm
    simp [Φ, pairPerm_zero, pairPerm_one hij, wIJ, hπm]
  · have hπl : eInv (m, τ) (m.succAbove l) = (τ.symm l).succ :=
      (insertPerm m τ).symm_apply_eq.mpr
        ((insertPerm_succ m τ (τ.symm l)).trans (congrArg _ (τ.apply_symm_apply l))).symm
    simp [Φ, pairPerm_succ_succ, wIJ, hπl, Fin.removeNth_apply]

/-- **The Van Est map is a cochain map.** In every degree `k`, `SmoothRep.vanEstMap` intertwines
the smooth group coboundary `ρ.coboundary k` with the Chevalley–Eilenberg differential
`TauCeti.LieModule.Cohomology.d` on `ρ.LieModuleCarrier`. -/
theorem vanEstMap_coboundary (ρ : SmoothRep I G V) (k : ℕ) (F : SmoothCochain I G V k) :
    ρ.vanEstMap (k + 1) (ρ.coboundary k F) =
      TauCeti.LieModule.Cohomology.d ℝ (LeftInvariantDerivation I G) ρ.LieModuleCarrier k
        (ρ.vanEstMap k F) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  cases k with
  | zero =>
    ext v; apply ρ.equiv.injective
    have hv := ρ.vanEstMap_one_apply (ρ.coboundary 0 F) v; dsimp only at hv
    rw [hv, TauCeti.LieModule.Cohomology.d_zero_apply, ρ.equiv_lie,
      ρ.vanEstMap_zero_apply]
    have hF : F = SmoothCochain.zeroEquiv.symm (F ![]) :=
      (SmoothCochain.zeroEquiv.symm_apply_apply F).symm
    have hcurve : (fun t : ℝ ↦ ρ.coboundary 0 F ![lieExp (I := I) (t • v 0)]) =
        fun t : ℝ ↦ ρ (lieExp (I := I) (t • v 0)) (F ![]) - F ![] := by
      funext t; conv_lhs => rw [hF]
      exact ρ.coboundary_zero_apply (F ![]) (lieExp (I := I) (t • v 0))
    rw [hcurve]; exact ((ρ.hasDerivAt_comp_lieExp (v 0) (F ![])).sub_const (F ![])).deriv
  | succ n =>
    ext v; apply ρ.equiv.injective
    have hv := ρ.vanEstMap_apply (n + 2) (ρ.coboundary (n + 1) F) v; dsimp only at hv
    rw [hv, TauCeti.LieModule.Cohomology.d_succ_apply, map_add, map_sum, map_sum]
    have hsplit (σ : Equiv.Perm (Fin (n + 2))) :
        iteratedPartialAtZero (n + 2)
          (fun t ↦ ρ.coboundary (n + 1) F (fun r ↦ lieExp (I := I) (t r • v (σ r)))) =
          iteratedPartialAtZero (n + 2)
            (fun t ↦ ρ (lieExp (I := I) (t 0 • v (σ 0)))
              (F (Fin.tail (fun r ↦ lieExp (I := I) (t r • v (σ r)))))) +
          ∑ m : Fin (n + 1), (-1 : ℝ) ^ (m.val + 1) • iteratedPartialAtZero (n + 2)
            (fun t ↦ F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r))))) := by
      simp_rw [ρ.coboundary_apply (n + 1) F]
      have hsm0 : ContDiff ℝ ∞ (fun t : Fin (n + 2) → ℝ ↦
          ρ (lieExp (I := I) (t 0 • v (σ 0)))
            (F (Fin.tail (fun r ↦ lieExp (I := I) (t r • v (σ r)))))) :=
        contDiff_faceZero_lieExp ρ F (fun r ↦ v (σ r))
      have hsmM : ContDiff ℝ ∞ (fun t : Fin (n + 2) → ℝ ↦
          ∑ m : Fin (n + 1), (-1 : ℝ) ^ (m.val + 1) •
            F (faceMul m (fun r ↦ lieExp (I := I) (t r • v (σ r))))) :=
        ContDiff.sum fun m _ ↦ (contDiff_faceMul_lieExp m F (fun r ↦ v (σ r))).const_smul _
      have hsmL : ContDiff ℝ ∞ (fun t : Fin (n + 2) → ℝ ↦
          (-1 : ℝ) ^ (n + 2) • F (Fin.init (fun r ↦ lieExp (I := I) (t r • v (σ r))))) :=
        (contDiff_faceLast_lieExp F (fun r ↦ v (σ r))).const_smul _
      rw [iteratedPartialAtZero_add (n + 2) (hsm0.add hsmM) hsmL,
        iteratedPartialAtZero_add (n + 2) hsm0 hsmM,
        iteratedPartialAtZero_smul ((-1 : ℝ) ^ (n + 2)) (n + 2)
          (contDiff_faceLast_lieExp F (fun r ↦ v (σ r))),
        vanEst_faceLast_eq_zero F (fun r ↦ v (σ r)), smul_zero, add_zero,
        iteratedPartialAtZero_sum Finset.univ
          (fun m _ ↦ (contDiff_faceMul_lieExp m F (fun r ↦ v (σ r))).const_smul _)]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦
        iteratedPartialAtZero_smul _ (n + 2) (contDiff_faceMul_lieExp m F (fun r ↦ v (σ r)))
    simp_rw [hsplit, zsmul_add, Finset.sum_add_distrib]
    rw [vanEst_faceZero_sum ρ F v, vanEst_faceMul_sum ρ F v]; rfl

/-- The Van Est cochain map packaged as a morphism of `ℕ`-indexed cochain complexes of real
vector spaces from `ρ.cochainComplex` to the Chevalley–Eilenberg cochain complex of
`ρ.LieModuleCarrier`. -/
@[expose] def vanEstCochainMap (ρ : SmoothRep I G V) :
    ρ.cochainComplex ⟶
      TauCeti.LieModule.Cohomology.cochainComplex ℝ (LeftInvariantDerivation I G)
        ρ.LieModuleCarrier where
  f k := ModuleCat.ofHom (ρ.vanEstMap k)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    rw [cochainComplex_d_succ, TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    apply ModuleCat.hom_ext; ext F : 1; exact (ρ.vanEstMap_coboundary i F).symm

@[simp]
theorem vanEstCochainMap_f (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.vanEstCochainMap.f k = ModuleCat.ofHom (ρ.vanEstMap k) := by rfl

/-- The **Van Est map on cohomology** in degree `k`, induced on homology by
`SmoothRep.vanEstCochainMap`. -/
@[expose] def vanEstCohomologyMap (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.cohomology k ⟶
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        ρ.LieModuleCarrier k :=
  HomologicalComplex.homologyMap ρ.vanEstCochainMap k

theorem vanEstCohomologyMap_eq (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.vanEstCohomologyMap k = HomologicalComplex.homologyMap ρ.vanEstCochainMap k := by rfl

end VanEstMap

end SmoothRep

/-! ### 3. Crossed-homomorphism Van Est map -/

namespace SmoothCrossedHom

section VanEst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H] [T2Space H]
  {Θ : SmoothAutHom I G J H}

/-- Degree-`k` Van Est cochain map for a smooth crossed homomorphism `D : SmoothCrossedHom Θ`,
landing in Chevalley–Eilenberg cochains with values in `D.lieCrossedHom.TwistedModule`. -/
@[expose] def vanEstMap (D : SmoothCrossedHom Θ) (k : ℕ) :
    SmoothCochain I G (LeftInvariantDerivation J H) k →ₗ[ℝ]
      (LeftInvariantDerivation I G [⋀^Fin k]→ₗ[ℝ] D.lieCrossedHom.TwistedModule) :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  (D.twistedLieModuleEquiv.toLinearEquiv.alternatingMapCongrRight (ι := Fin k)).toLinearMap.comp
    (D.twistedSmoothRep.vanEstMap k)

/-- Evaluating `D.vanEstMap k F v` in `LeftInvariantDerivation J H` agrees with
`D.twistedSmoothRep.vanEstMap k F v`. -/
@[simp]
theorem vanEstMap_apply (D : SmoothCrossedHom Θ) (k : ℕ)
    (F : SmoothCochain I G (LeftInvariantDerivation J H) k)
    (v : Fin k → LeftInvariantDerivation I G) :
    D.lieCrossedHom.twistedModuleEquiv (D.vanEstMap k F v) =
      D.twistedSmoothRep.equiv (D.twistedSmoothRep.vanEstMap k F v) := by rfl

/-- The **Van Est cochain map** of a smooth crossed homomorphism `D`, sending `D.cochainComplex`
to the Chevalley–Eilenberg cochain complex of `D.lieCrossedHom.TwistedModule`. -/
@[expose] def vanEstCochainMap (D : SmoothCrossedHom Θ) :
    D.cochainComplex ⟶
      TauCeti.LieModule.Cohomology.cochainComplex ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  D.twistedSmoothRep.vanEstCochainMap ≫ D.twistedCEComplexIso.hom

@[simp]
theorem vanEstCochainMap_f (D : SmoothCrossedHom Θ) (k : ℕ) :
    (D.vanEstCochainMap.f k).hom = D.vanEstMap k := by rfl

/-- The **Van Est map on cohomology** for a smooth crossed homomorphism `D` in degree `k`. -/
@[expose] def vanEstCohomologyMap (D : SmoothCrossedHom Θ) (k : ℕ) :
    D.cohomology k ⟶
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule k :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  D.twistedSmoothRep.vanEstCohomologyMap k ≫ (D.twistedCECohomologyIso k).hom

/-- `SmoothCrossedHom.vanEstCohomologyMap` agrees with the homology map induced by
`D.vanEstCochainMap`. -/
@[simp]
theorem vanEstCohomologyMap_eq (D : SmoothCrossedHom Θ) (k : ℕ) :
    D.vanEstCohomologyMap k = HomologicalComplex.homologyMap D.vanEstCochainMap k := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact (HomologicalComplex.homologyMap_comp D.twistedSmoothRep.vanEstCochainMap
    D.twistedCEComplexIso.hom k).symm

end VanEst

end SmoothCrossedHom

/-! ### 4. Base case and sharpness witnesses under standard Lean axioms -/

section Witnesses

private lemma ce_d_zero_trivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] :
    TauCeti.LieModule.Cohomology.d ℝ (LeftInvariantDerivation I G)
      (SmoothRep.trivial (I := I) (G := G) (V := ℝ)).LieModuleCarrier 0 = 0 := by
  ext η v; apply (SmoothRep.trivial (I := I) (G := G) (V := ℝ)).equiv.injective
  simp [TauCeti.LieModule.Cohomology.d_zero_apply]

private lemma ce_d_one_trivial_of_abelian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
    [IsLieAbelian (LeftInvariantDerivation I G)] :
    TauCeti.LieModule.Cohomology.d ℝ (LeftInvariantDerivation I G)
      (SmoothRep.trivial (I := I) (G := G) (V := ℝ)).LieModuleCarrier 1 = 0 := by
  ext η v; apply (SmoothRep.trivial (I := I) (G := G) (V := ℝ)).equiv.injective
  suffices η (Matrix.vecCons 0 (Fin.tail (Fin.tail v))) = 0 by
    simpa [TauCeti.LieModule.Cohomology.d_succ_apply, trivial_lie_zero] using this
  have hvec : Matrix.vecCons (0 : LeftInvariantDerivation I G) (Fin.tail (Fin.tail v)) = ![0] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [hvec, ← TauCeti.LieModule.Cohomology.oneCochainEquiv_apply, map_zero]

private lemma kerHomologyClass_bijective_of_d_zero {K : CochainComplex (ModuleCat ℝ) ℕ}
    (hd0 : K.d 0 1 = 0) :
    Function.Bijective (K.moduleCatKerHomologyClass (CochainComplex.next ℕ 1)) := by
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff _ |>.2 fun z hz ↦ ?_),
    K.moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ 1)⟩
  obtain ⟨⟨_, y, hy⟩, rfl⟩ := (K.exact_inclusion_moduleCatKerHomologyClass
    (CochainComplex.next ℕ 1) (CochainComplex.prev_nat_succ 0) z).1 (LinearMap.mem_ker.mp hz)
  ext; simpa [hd0] using hy.symm

/-- **Additive base case of the Van Est isomorphism in degree `1`.** For the contractible Lie group
`G = Multiplicative ℝ` and the trivial real representation `V = ℝ`, the degree-`1` Van Est
cohomology map is bijective. -/
theorem vanEstCohomologyMap_one_bijective_multiplicative_real :
    Function.Bijective
      ((SmoothRep.trivial (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ) (V := ℝ)).vanEstCohomologyMap
        1) := by
  let _ : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let ρ := SmoothRep.trivial (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ) (V := ℝ)
  let L := LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ)
  let _ : IsLieAbelian L :=
    isLieAbelian_of_isMulCommutative (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)
  let K := ρ.cochainComplex
  let CE := TauCeti.LieModule.Cohomology.cochainComplex ℝ L ρ.LieModuleCarrier
  have hcob0 : ρ.coboundary 0 = 0 := by
    ext β a
    have hβ : β = SmoothCochain.zeroEquiv.symm (β ![]) :=
      (SmoothCochain.zeroEquiv.symm_apply_apply β).symm
    have ha : a = ![a 0] := funext fun i ↦ by fin_cases i; rfl
    rw [ha, hβ, ρ.coboundary_zero_apply]; simp [ρ]
  have hKd0 : K.d 0 1 = 0 := by rw [SmoothRep.cochainComplex_d_succ, hcob0]; rfl
  have hCEd0 : CE.d 0 1 = 0 := by
    rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ, ce_d_zero_trivial]; rfl
  have hπK := kerHomologyClass_bijective_of_d_zero hKd0
  have hπCE := kerHomologyClass_bijective_of_d_zero hCEd0
  let vKer : LinearMap.ker (K.d 1 2).hom → LinearMap.ker (CE.d 1 2).hom := fun z ↦
    ⟨(ρ.vanEstCochainMap.f 1) z.val,
      ρ.vanEstCochainMap.d_apply_eq_zero_of_d_apply_eq_zero 1 2 z.val z.property⟩
  have hcomm (z : LinearMap.ker (K.d 1 2).hom) :
      ρ.vanEstCohomologyMap 1 (K.moduleCatKerHomologyClass (CochainComplex.next ℕ 1) z) =
        CE.moduleCatKerHomologyClass (CochainComplex.next ℕ 1) (vKer z) :=
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass
      (CochainComplex.next ℕ 1) ρ.vanEstCochainMap z
  suffices hvKer : Function.Bijective vKer by
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := hπK.2 a₁; obtain ⟨z₂, rfl⟩ := hπK.2 a₂
      rw [hcomm, hcomm] at ha; exact congrArg _ (hvKer.1 (hπCE.1 ha))
    · obtain ⟨w, rfl⟩ := hπCE.2 b; obtain ⟨z, rfl⟩ := hvKer.2 w
      exact ⟨K.moduleCatKerHomologyClass (CochainComplex.next ℕ 1) z, hcomm z⟩
  let X₀ : L := (oneParameterSubgroupEquiv (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)).symm
    (ContinuousMonoidHom.id (Multiplicative ℝ))
  have hexpX₀ (t : ℝ) : lieExp (I := 𝓘(ℝ, ℝ)) (t • X₀) = Multiplicative.ofAdd t := by
    have h := DFunLike.congr_fun
      ((oneParameterSubgroupEquiv (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)).apply_symm_apply
        (ContinuousMonoidHom.id _)) (Multiplicative.ofAdd t)
    rw [oneParameterSubgroupEquiv_apply, oneParameterSubgroup_apply] at h
    exact h
  let eR : L ≃ₗ[ℝ] ℝ := leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toLinearEquiv
  have heRX₀ : eR X₀ ≠ 0 := fun h0 ↦ by
    have h1 := hexpX₀ 1
    rw [eR.injective (h0.trans (map_zero eR).symm), smul_zero, lieExp_zero] at h1
    exact one_ne_zero (Multiplicative.ofAdd.injective h1.symm)
  have hspan (Y : L) : Y = (eR Y / eR X₀) • X₀ :=
    eR.injective (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ heRX₀])
  have hd12 : (K.d 1 2).hom = ρ.coboundary 1 :=
    congrArg ModuleCat.Hom.hom (ρ.cochainComplex_d_succ 1)
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
  · let F : SmoothCochain 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ 1 := z₁.val - z₂.val
    have hdiff : ρ.vanEstMap 1 F = 0 := by
      have hz' : ρ.vanEstMap 1 z₁.val = ρ.vanEstMap 1 z₂.val := congrArg Subtype.val hz
      exact (map_sub (ρ.vanEstMap 1) z₁.val z₂.val).trans (sub_eq_zero.mpr hz')
    have hF_coc : ∀ a b : Multiplicative ℝ, F ![a * b] = F ![a] + F ![b] := by
      have hker : F ∈ ρ.cocycles 1 := by
        rw [ρ.mem_cocycles_iff]
        have h2 : (K.d 1 2).hom F = 0 :=
          (map_sub (K.d 1 2).hom z₁.val z₂.val).trans
            (sub_eq_zero.mpr (z₁.property.trans z₂.property.symm))
        exact (congrFun (congrArg DFunLike.coe hd12.symm) F).trans h2
      simpa [ρ] using (ρ.mem_cocycles_one_iff F).mp hker
    let φ : ContinuousMonoidHom (Multiplicative ℝ) (Multiplicative ℝ) :=
      { toFun a := Multiplicative.ofAdd (F ![a])
        map_one' := by
          have h1 := hF_coc 1 1; rw [mul_one] at h1
          exact congrArg Multiplicative.ofAdd (by linarith)
        map_mul' a b := by rw [hF_coc a b, ofAdd_add]
        continuous_toFun := (SmoothCochain.oneEquiv F).contMDiff.continuous }
    let Y := (oneParameterSubgroupEquiv (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)).symm φ
    let c : ℝ := eR Y / eR X₀
    have hF_lin (t : ℝ) : F ![Multiplicative.ofAdd t] = t * c := by
      have h := DFunLike.congr_fun
        ((oneParameterSubgroupEquiv (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)).apply_symm_apply φ)
        (Multiplicative.ofAdd t)
      rw [oneParameterSubgroupEquiv_apply, oneParameterSubgroup_apply] at h
      change lieExp (I := 𝓘(ℝ, ℝ)) (t • Y) = φ (Multiplicative.ofAdd t) at h
      rw [show Y = c • X₀ from hspan Y, smul_smul, hexpX₀] at h
      exact Multiplicative.ofAdd.injective h.symm
    have hc0 : c = 0 := by
      have hv0 : ρ.equiv (ρ.vanEstMap 1 F ![X₀]) = 0 := by rw [hdiff]; simp
      have hv := ρ.vanEstMap_one_apply F ![X₀]; dsimp only at hv
      rw [hv, Matrix.cons_val_zero] at hv0
      have hfun : (fun t : ℝ ↦ F ![lieExp (I := 𝓘(ℝ, ℝ)) (t • X₀)]) = fun t ↦ t * c :=
        funext fun t ↦ by rw [hexpX₀, hF_lin]
      rwa [hfun, show deriv (fun t : ℝ ↦ t * c) 0 = 1 * c from
        ((hasDerivAt_id (0 : ℝ)).mul_const c).deriv, one_mul] at hv0
    apply Subtype.ext; apply sub_eq_zero.mp
    exact ContMDiffMap.ext fun x ↦ by
      have hx : x = ![Multiplicative.ofAdd (Multiplicative.toAdd (x 0))] :=
        funext fun i ↦ by fin_cases i; simp
      change F x = 0; rw [hx, hF_lin, hc0, mul_zero]
  · let ηw : L [⋀^Fin 1]→ₗ[ℝ] ρ.LieModuleCarrier := w.val
    let c : ℝ := ρ.equiv (ηw ![X₀])
    let Fc : SmoothCochain 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ 1 :=
      SmoothCochain.oneEquiv.symm
        ⟨fun a : Multiplicative ℝ ↦ Multiplicative.toAdd a * c,
          (contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun t : ℝ ↦ t * c).contMDiff⟩
    have hFc_ker : (Fc : K.X 1) ∈ LinearMap.ker (K.d 1 2).hom := by
      change (K.d 1 2).hom Fc = 0
      suffices Fc ∈ ρ.cocycles 1 by
        exact (congrFun (congrArg DFunLike.coe hd12) Fc).trans ((ρ.mem_cocycles_iff 1 Fc).mp this)
      rw [ρ.mem_cocycles_one_iff]
      intro a b
      change Multiplicative.toAdd (a * b) * c = Multiplicative.toAdd a * c +
        Multiplicative.toAdd b * c
      rw [toAdd_mul, add_mul]
    refine ⟨⟨Fc, hFc_ker⟩, Subtype.ext ?_⟩
    change ρ.vanEstMap 1 Fc = ηw
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, hspan (v 0)]
    have hsmul (η : L [⋀^Fin 1]→ₗ[ℝ] ρ.LieModuleCarrier) (r : ℝ) :
        η ![r • X₀] = r • η ![X₀] := by
      simpa only [TauCeti.LieModule.Cohomology.oneCochainEquiv_apply] using
        (TauCeti.LieModule.Cohomology.oneCochainEquiv ℝ L ρ.LieModuleCarrier η).map_smul r X₀
    rw [hsmul, hsmul]; congr 1; apply ρ.equiv.injective
    have hv1 := ρ.vanEstMap_one_apply Fc ![X₀]; dsimp only at hv1
    rw [hv1, Matrix.cons_val_zero]
    have hfun : (fun t : ℝ ↦ Fc ![lieExp (I := 𝓘(ℝ, ℝ)) (t • X₀)]) = fun t ↦ t * c :=
      funext fun t ↦ by rw [hexpX₀]; rfl
    rw [hfun, show deriv (fun t : ℝ ↦ t * c) 0 = 1 * c from
      ((hasDerivAt_id (0 : ℝ)).mul_const c).deriv, one_mul]

/-- **Sharpness of connectivity in the Van Est isomorphism.** For the compact connected (not simply
connected) Lie group `G = Circle` and the trivial real representation `V = ℝ`, the degree-`1`
Van Est cohomology map is not bijective: `H^1_{\mathrm{sm}}(S^1; ℝ) = 0` by Haar averaging, whereas
`H^1(\mathfrak{so}(2); ℝ) ≅ ℝ` is nontrivial. -/
theorem not_vanEstCohomologyMap_one_bijective_circle :
    ¬ Function.Bijective
      ((SmoothRep.trivial (I := 𝓡 1) (G := Circle) (V := ℝ)).vanEstCohomologyMap 1) := by
  intro hbij
  let ρ := SmoothRep.trivial (I := 𝓡 1) (G := Circle) (V := ℝ)
  let L := LeftInvariantDerivation (𝓡 1) Circle
  let _ : IsLieAbelian L := isLieAbelian_of_isMulCommutative (I := 𝓡 1) (G := Circle)
  let CE := TauCeti.LieModule.Cohomology.cochainComplex ℝ L ρ.LieModuleCarrier
  have _ : Subsingleton (ρ.cohomology 1) := ρ.subsingleton_cohomology_one_of_compact
  have hCEd0 : CE.d 0 1 = 0 := by
    rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ, ce_d_zero_trivial]; rfl
  have hCEd1 : CE.d 1 2 = 0 := by
    rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ, ce_d_one_trivial_of_abelian]; rfl
  have hπCE := kerHomologyClass_bijective_of_d_zero hCEd0
  let η₀ : L [⋀^Fin 1]→ₗ[ℝ] ρ.LieModuleCarrier :=
    (TauCeti.LieModule.Cohomology.oneCochainEquiv ℝ L ρ.LieModuleCarrier).symm
      (ρ.equiv.symm.toLinearMap.comp circleLieAlgebraEquiv.toLinearMap)
  have hη₀_ker : (η₀ : CE.X 1) ∈ LinearMap.ker (CE.d 1 2).hom := by
    change (CE.d 1 2).hom η₀ = 0; rw [hCEd1]; rfl
  let c₀ : CE.homology 1 :=
    CE.moduleCatKerHomologyClass (CochainComplex.next ℕ 1) ⟨η₀, hη₀_ker⟩
  obtain ⟨x, hx⟩ := hbij.2 c₀
  rw [Subsingleton.elim x 0, map_zero] at hx
  have hz0 : (⟨η₀, hη₀_ker⟩ : LinearMap.ker (CE.d 1 2).hom) = 0 :=
    hπCE.1 (hx.symm.trans (map_zero _).symm)
  have hη₀ : η₀ = 0 := congrArg Subtype.val hz0
  have hval := congrArg
    (fun η : L [⋀^Fin 1]→ₗ[ℝ] ρ.LieModuleCarrier ↦ ρ.equiv (η ![circleExpGenerator])) hη₀
  exact circleExpGenerator_ne_zero (by simpa [η₀] using hval)

end Witnesses

end LieCohomology
