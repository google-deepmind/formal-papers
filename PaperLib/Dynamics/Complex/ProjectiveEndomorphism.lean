/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Holomorphic Endomorphisms of Complex Projective Space and Post-Critical Algebraicity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
holomorphic endomorphisms of $\mathbb{CP}^n$ (`TauCeti.ComplexProjectiveSpace n`) induced by
nondegenerate homogeneous polynomial maps on $\mathbb{C}^{n+1}$, affine chart differentials,
critical and post-critical sets, projective hypersurfaces, post-critically algebraic
endomorphisms, and the periodic-eigenvalue conjecture.

## Main definitions

* `PaperLib.Dynamics.ProjectivePolyEndo`: degree-$d$ homogeneous polynomial endomorphisms of
  $\mathbb{CP}^n$, with `CoeFun`, `affineLift`, `toProjectivizationMap`, `id`, `comp`, `iterate`.
* `PaperLib.Dynamics.IsProjectiveHypersurface`: projective hypersurface predicate on
  $\mathbb{CP}^n$.
* `PaperLib.Dynamics.ProjectivePolyEndo.chartRep`,
  `PaperLib.Dynamics.ProjectivePolyEndo.chartDeriv`: affine chart representations and their
  complex Fréchet derivatives.
* `PaperLib.Dynamics.ProjectivePolyEndo.criticalSet`,
  `PaperLib.Dynamics.ProjectivePolyEndo.postCriticalSet`,
  `PaperLib.Dynamics.ProjectivePolyEndo.IsPostcriticallyAlgebraic`,
  `PaperLib.Dynamics.ProjectivePolyEndo.HasPeriodicEigenvalue`: critical and post-critical loci,
  post-critical algebraicity, and periodic multipliers.
* `PaperLib.Dynamics.PostcriticallyAlgebraicPeriodicEigenvalueConjecture`: open periodic-eigenvalue
  conjecture for post-critically algebraic endomorphisms of $\mathbb{CP}^n$ ($n, d \ge 2$).
* `PaperLib.Dynamics.powerProjectiveEndo`: coordinate-power endomorphisms
  $[z_0 : \dots : z_n] \mapsto [z_0^d : \dots : z_n^d]$.

## Main results

* `PaperLib.Dynamics.ProjectivePolyEndo.one_le_degree`,
  `PaperLib.Dynamics.ProjectivePolyEndo.differentiable_affineLift`,
  `PaperLib.Dynamics.ProjectivePolyEndo.continuous`,
  `PaperLib.Dynamics.ProjectivePolyEndo.coe_comp`,
  `PaperLib.Dynamics.ProjectivePolyEndo.coe_iterate`: basic algebraic, analytic, and
  topological functoriality properties.
* `PaperLib.Dynamics.ProjectivePolyEndo.differentiableAt_chartRep`,
  `PaperLib.Dynamics.ProjectivePolyEndo.bijective_chartDeriv_iff`,
  `PaperLib.Dynamics.ProjectivePolyEndo.hasEigenvalue_chartDeriv_iff`,
  `PaperLib.Dynamics.ProjectivePolyEndo.mem_criticalSet_iff_chart`,
  `PaperLib.Dynamics.ProjectivePolyEndo.hasPeriodicEigenvalue_iff_chart`: local holomorphicity
  and chart invariance of critical points and periodic multipliers.
* `PaperLib.Dynamics.ProjectivePolyEndo.fderiv_affineLift_self`,
  `PaperLib.Dynamics.ProjectivePolyEndo.fderiv_affineLift_smul_apply_smul`,
  `PaperLib.Dynamics.ProjectivePolyEndo.mem_criticalSet_iff_not_bijective_fderiv`,
  `PaperLib.Dynamics.ProjectivePolyEndo.mem_postCriticalSet_iff_affineLift`,
  `PaperLib.Dynamics.ProjectivePolyEndo.exists_affineLift_fixed_of_fixed`,
  `PaperLib.Dynamics.ProjectivePolyEndo.hasEigenvalue_affineLift_of_hasPeriodicEigenvalue_one`,
  `PaperLib.Dynamics.ProjectivePolyEndo.exists_iterate_fixed_hasEigenvalue`: Euler radial
  identity, affine cone correspondences, and periodic-eigenvalue bridges.
* `PaperLib.Dynamics.isPostcriticallyAlgebraic_powerProjectiveEndo`,
  `PaperLib.Dynamics.postCriticalSet_powerProjectiveEndo_nonempty`,
  `PaperLib.Dynamics.eq_zero_or_one_lt_norm_of_powerProjectiveEndo`: verification of
  post-critical algebraicity and periodic-eigenvalue expansion/vanishing for
  `powerProjectiveEndo`.

## References

* J. E. Fornæss and N. Sibony, *Complex dynamics in higher dimensions*, in *Complex Potential
  Theory*, NATO ASI Ser. C, Vol. 439, Springer, Dordrecht, 1994, 131–186,
  `doi:10.1007/978-94-011-0934-5_4`.
* T. Ueda, *Fatou sets in complex dynamics on projective spaces*, J. Math. Soc. Japan **46**
  (1994), no. 3, 545–555, `doi:10.2969/jmsj/04630545`.
* S. Koch, *Teichmüller theory and critically finite endomorphisms*, Adv. Math. **248** (2013),
  573–617, `doi:10.1016/j.aim.2013.08.019`.
* V. T. Le, *Periodic eigenvalues of post-critically algebraic endomorphisms*, Conform. Geom.
  Dyn. **26** (2022), 95–118 (and PhD thesis, Université de Toulouse, 2020).
* Van Tu Le, *Fixed points of Koch's maps*, arXiv:2110.09340 (2021) (source licensed under CC BY
  4.0).

## Tags

complex projective space, holomorphic endomorphism, critical set, post-critical set,
post-critically algebraic, periodic eigenvalue, Euler identity
-/

public section
noncomputable section

open MvPolynomial Set Topology TauCeti
open TauCeti.ComplexProjectiveSpace (affineChart affineChart_projectivizationPiHomeomorph
  affineChart_source affineChart_symm_apply affineOpen affineParam continuous_affineParam
  continuous_ofNeZero exists_mem_affineOpen isOpen_affineOpen
  isOpenQuotientMap_ofNeZeroSubtype ofNeZero ofNeZeroSubtype ofNeZeroSubtype_apply
  projectivizationPiHomeomorph projectivizationPiHomeomorph_affineParam
  projectivizationPiHomeomorph_mem_affineOpen_iff)
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Dynamics

/-! ### 1. Nondegenerate homogeneous polynomial endomorphisms -/

/-- A degree-$d$ algebraic/holomorphic endomorphism of $\mathbb{CP}^n$, given by $(n + 1)$
homogeneous polynomials of degree $d$ whose only common complex zero is the origin. -/
@[ext] structure ProjectivePolyEndo (n d : ℕ) where
  /-- The $(n + 1)$ homogeneous coordinate polynomials defining the endomorphism. -/
  poly : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ
  /-- Every coordinate polynomial is homogeneous of degree $d$. -/
  isHomogeneous : ∀ i, (poly i).IsHomogeneous d
  /-- Nondegeneracy: the coordinate polynomials vanish simultaneously only at $0$. -/
  eq_zero_iff : ∀ v : Fin (n + 1) → ℂ, (∀ i, MvPolynomial.eval v (poly i) = 0) ↔ v = 0

/-- A subset $S \subseteq \mathbb{CP}^n$ is a projective hypersurface if its image in
$\mathbb{P}_{\mathbb{C}}(\mathbb{C}^{n+1})$ is the projective zero locus of a nonzero homogeneous
polynomial of degree at least $1$. -/
@[expose] def IsProjectiveHypersurface {n : ℕ} (S : Set (ComplexProjectiveSpace n)) : Prop :=
  ∃ (deg : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ), 1 ≤ deg ∧ H ≠ 0 ∧ H.IsHomogeneous deg ∧
    projectivizationPiHomeomorph n '' S = H.projectiveZeroSet ℂ

/-- Definitional unfolding of `PaperLib.Dynamics.IsProjectiveHypersurface`. -/
theorem isProjectiveHypersurface_def {n : ℕ} (S : Set (ComplexProjectiveSpace n)) :
    IsProjectiveHypersurface S = ∃ (deg : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ), 1 ≤ deg ∧ H ≠ 0 ∧
      H.IsHomogeneous deg ∧ projectivizationPiHomeomorph n '' S = H.projectiveZeroSet ℂ := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsProjectiveHypersurface`. -/
@[grind =]
theorem isProjectiveHypersurface_iff {n : ℕ} {S : Set (ComplexProjectiveSpace n)} :
    IsProjectiveHypersurface S ↔ ∃ (deg : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ), 1 ≤ deg ∧ H ≠ 0 ∧
      H.IsHomogeneous deg ∧ projectivizationPiHomeomorph n '' S = H.projectiveZeroSet ℂ := Iff.rfl

namespace ProjectivePolyEndo
section Basic
variable {n d d₁ d₂ : ℕ}

private lemma differentiable_eval_mvPoly (p : MvPolynomial (Fin (n + 1)) ℂ) :
    Differentiable ℂ (fun v : Fin (n + 1) → ℂ ↦ MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.eval_C]
  | add p q hp hq =>
    intro v
    have hadd : (fun w ↦ MvPolynomial.eval w (p + q)) =
        fun w ↦ MvPolynomial.eval w p + MvPolynomial.eval w q :=
      funext fun _ ↦ map_add _ p q
    rw [hadd]
    exact (hp v).add (hq v)
  | mul_X p i hp =>
    intro v
    have hmul : (fun w ↦ MvPolynomial.eval w (p * MvPolynomial.X i)) =
        fun w ↦ MvPolynomial.eval w p * w i :=
      funext fun _ ↦ by simp
    rw [hmul]
    exact (hp v).mul (differentiableAt_apply i v)

private noncomputable def cpowRoot (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z / (k : ℂ))

private lemma cpowRoot_ne_zero (k : ℕ) (z : ℂ) : cpowRoot k z ≠ 0 :=
  Complex.exp_ne_zero _

private lemma cpowRoot_pow {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (cpowRoot k z) ^ k = z := by
  have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [cpowRoot, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hk_c, Complex.exp_log hz]

/-- The homogeneous polynomial lift $\widetilde{F} : \mathbb{C}^{n+1} \to \mathbb{C}^{n+1}$. -/
@[expose] def affineLift (F : ProjectivePolyEndo n d) (v : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ :=
  fun i ↦ MvPolynomial.eval v (F.poly i)

/-- Definitional unfolding of `ProjectivePolyEndo.affineLift`. -/
theorem affineLift_def (F : ProjectivePolyEndo n d) :
    F.affineLift = fun v i ↦ MvPolynomial.eval v (F.poly i) := rfl

/-- Coordinatewise evaluation of `ProjectivePolyEndo.affineLift`. -/
@[grind =] theorem affineLift_apply (F : ProjectivePolyEndo n d) (v : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) : F.affineLift v i = MvPolynomial.eval v (F.poly i) := rfl

/-- Two degree-$d$ projective polynomial endomorphisms are equal if their affine lifts agree. -/
theorem ext_affineLift {F G : ProjectivePolyEndo n d} (h : F.affineLift = G.affineLift) :
    F = G := by
  ext1; funext i
  exact (F.isHomogeneous i).funext (G.isHomogeneous i) fun v ↦ congrFun (congrFun h v) i

/-- Homogeneity of the affine polynomial lift: $\widetilde{F}(c v) = c^d \widetilde{F}(v)$. -/
@[simp] theorem affineLift_smul (F : ProjectivePolyEndo n d) (c : ℂ) (v : Fin (n + 1) → ℂ) :
    F.affineLift (c • v) = (c ^ d) • F.affineLift v := by
  ext i; exact (F.isHomogeneous i).eval_smul c v

/-- Nondegeneracy of the affine lift: $\widetilde{F}(v) = 0$ if and only if $v = 0$. -/
@[simp] theorem affineLift_eq_zero_iff (F : ProjectivePolyEndo n d) {v : Fin (n + 1) → ℂ} :
    F.affineLift v = 0 ↔ v = 0 := funext_iff.trans (F.eq_zero_iff v)

/-- The affine lift maps the origin to the origin. -/
@[simp] theorem affineLift_zero (F : ProjectivePolyEndo n d) : F.affineLift 0 = 0 :=
  F.affineLift_eq_zero_iff.mpr rfl

/-- Nonvanishing criterion for the affine polynomial lift outside the origin. -/
theorem affineLift_ne_zero (F : ProjectivePolyEndo n d) {v : Fin (n + 1) → ℂ} :
    F.affineLift v ≠ 0 ↔ v ≠ 0 := F.affineLift_eq_zero_iff.not

private lemma affineLift_iterate_zero (F : ProjectivePolyEndo n d) (m : ℕ) :
    F.affineLift^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

/-- Every nondegenerate homogeneous polynomial endomorphism of $\mathbb{CP}^n$ has $d \ge 1$. -/
theorem one_le_degree (F : ProjectivePolyEndo n d) : 1 ≤ d := by
  by_contra hd; obtain rfl : d = 0 := by omega
  have hsmul := F.affineLift_smul 0 (Pi.single 0 1)
  simp only [zero_smul, affineLift_zero, pow_zero, one_smul] at hsmul
  exact F.affineLift_ne_zero.mpr (Pi.single_ne_zero_iff.mpr one_ne_zero) hsmul.symm

/-- The affine polynomial lift $\widetilde{F}$ is complex differentiable everywhere. -/
@[fun_prop] theorem differentiable_affineLift (F : ProjectivePolyEndo n d) :
    Differentiable ℂ F.affineLift :=
  differentiable_pi.mpr fun i ↦ differentiable_eval_mvPoly (F.poly i)

/-- The endomorphism of $\mathbb{P}_{\mathbb{C}}(\mathbb{C}^{n+1})$ induced by $F$. -/
def toProjectivizationMap (F : ProjectivePolyEndo n d) :
    ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.lift
    (fun v ↦ Projectivization.mk ℂ (F.affineLift v.val) (F.affineLift_ne_zero.mpr v.property))
    (fun _ _ t hab ↦ (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨t ^ d, by rw [hab, F.affineLift_smul]⟩)

/-- Action of `toProjectivizationMap` on homogeneous coordinate representatives. -/
@[simp, grind =] theorem toProjectivizationMap_mk (F : ProjectivePolyEndo n d)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) : F.toProjectivizationMap (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (F.affineLift v) (F.affineLift_ne_zero.mpr hv) :=
  Projectivization.lift_mk _ _ v hv

/-- The induced map on `TauCeti.ComplexProjectiveSpace n` via `projectivizationPiHomeomorph n`. -/
@[expose] def toFun (F : ProjectivePolyEndo n d) (p : ComplexProjectiveSpace n) :
    ComplexProjectiveSpace n :=
  (projectivizationPiHomeomorph n).symm
    (F.toProjectivizationMap (projectivizationPiHomeomorph n p))

/-- Function coercion evaluating a `ProjectivePolyEndo n d` on `ComplexProjectiveSpace n`. -/
instance instCoeFun : CoeFun (ProjectivePolyEndo n d)
    (fun _ ↦ ComplexProjectiveSpace n → ComplexProjectiveSpace n) := ⟨toFun⟩

/-- Definitional unfolding of coercion of a `ProjectivePolyEndo` to a function. -/
theorem coe_def (F : ProjectivePolyEndo n d) : ⇑F = fun p ↦ (projectivizationPiHomeomorph n).symm
    (F.toProjectivizationMap (projectivizationPiHomeomorph n p)) := rfl

/-- Compatibility of `⇑F` with `toProjectivizationMap` via `projectivizationPiHomeomorph`. -/
@[simp, grind =] theorem projectivizationPiHomeomorph_apply (F : ProjectivePolyEndo n d)
    (p : ComplexProjectiveSpace n) : projectivizationPiHomeomorph n (F p) =
      F.toProjectivizationMap (projectivizationPiHomeomorph n p) :=
  (projectivizationPiHomeomorph n).apply_symm_apply _

/-- Every projective polynomial endomorphism induces a continuous self-map of $\mathbb{CP}^n$. -/
@[fun_prop] theorem continuous (F : ProjectivePolyEndo n d) : Continuous ⇑F := by
  rw [(isOpenQuotientMap_ofNeZeroSubtype (n := n)).isQuotientMap.continuous_iff]
  have hcomp : (⇑F ∘ ofNeZeroSubtype n) =
      fun x : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} ↦
        ofNeZero (WithLp.toLp 2 (F.affineLift (WithLp.ofLp x.val)))
          ((WithLp.toLp_eq_zero 2).not.2
            (F.affineLift_ne_zero.mpr ((WithLp.ofLp_eq_zero 2).not.2 x.property))) := by
    ext x; simp [coe_def, ofNeZeroSubtype_apply]
  rw [hcomp]
  exact continuous_ofNeZero ((PiLp.continuous_toLp 2 _).comp
    (F.differentiable_affineLift.continuous.comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _

/-- The identity projective polynomial endomorphism of degree $1$ on $\mathbb{CP}^n$. -/
@[expose] def id : ProjectivePolyEndo n 1 :=
  ⟨MvPolynomial.X, MvPolynomial.isHomogeneous_X ℂ, fun _ ↦ by simp [funext_iff]⟩

/-- The affine lift of the identity endomorphism `id` is the identity map. -/
@[simp] theorem affineLift_id : (id (n := n)).affineLift = _root_.id := by
  ext v i; simp [affineLift_apply, id]

/-- The induced map of the identity endomorphism `id` on $\mathbb{CP}^n$ is the identity. -/
@[simp] theorem coe_id : ⇑(id (n := n)) = _root_.id := by
  ext p; refine (projectivizationPiHomeomorph n).injective ?_
  have hq := Projectivization.ind (K := ℂ) (V := Fin (n + 1) → ℂ)
    (P := fun q ↦ (id (n := n)).toProjectivizationMap q = q) fun v hv ↦ by simp
  simp [hq]

/-- Composition of projective polynomial endomorphisms of degrees $d_1$ and $d_2$. -/
@[expose] def comp (F : ProjectivePolyEndo n d₁) (G : ProjectivePolyEndo n d₂) :
    ProjectivePolyEndo n (d₁ * d₂) where
  poly i := MvPolynomial.aeval G.poly (F.poly i)
  isHomogeneous i := Nat.mul_comm d₂ d₁ ▸ (F.isHomogeneous i).aeval G.poly G.isHomogeneous
  eq_zero_iff v := by
    have heval : ∀ i, MvPolynomial.eval v (MvPolynomial.aeval G.poly (F.poly i)) =
        F.affineLift (G.affineLift v) i := fun i ↦ by
      have hcomp := congrArg (· (F.poly i))
        (MvPolynomial.comp_aeval G.poly (MvPolynomial.aeval v))
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] at hcomp
      exact hcomp
    simp_rw [heval]
    rw [← funext_iff]
    exact F.affineLift_eq_zero_iff.trans G.affineLift_eq_zero_iff

/-- The affine lift of `F.comp G` equals `F.affineLift ∘ G.affineLift`. -/
@[simp] theorem affineLift_comp (F : ProjectivePolyEndo n d₁) (G : ProjectivePolyEndo n d₂) :
    (F.comp G).affineLift = F.affineLift ∘ G.affineLift := by
  ext v i
  have hcomp := congrArg (· (F.poly i)) (MvPolynomial.comp_aeval G.poly (MvPolynomial.aeval v))
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] at hcomp
  exact hcomp

/-- Composition `F.comp G` induces functional composition `⇑F ∘ ⇑G` on $\mathbb{CP}^n$. -/
@[simp] theorem coe_comp (F : ProjectivePolyEndo n d₁) (G : ProjectivePolyEndo n d₂) :
    ⇑(F.comp G) = ⇑F ∘ ⇑G := by
  ext p; refine (projectivizationPiHomeomorph n).injective ?_
  have hq : ∀ q : ℙ ℂ (Fin (n + 1) → ℂ),
      (F.comp G).toProjectivizationMap q = F.toProjectivizationMap (G.toProjectivizationMap q) :=
    Projectivization.ind fun v hv ↦ by simp
  simp [hq]

/-- The $m$-th iterate of a degree-$d$ projective polynomial endomorphism, of degree $d^m$. -/
@[expose] def iterate (F : ProjectivePolyEndo n d) : ∀ m : ℕ, ProjectivePolyEndo n (d ^ m)
  | 0 => id
  | m + 1 => (F.iterate m).comp F

/-- The $0$-th iterate of a `ProjectivePolyEndo` is the identity endomorphism. -/
@[simp] theorem iterate_zero (F : ProjectivePolyEndo n d) : F.iterate 0 = id := rfl

/-- The affine lift of `F.iterate m` equals `F.affineLift^[m]`. -/
@[simp] theorem affineLift_iterate (F : ProjectivePolyEndo n d) (m : ℕ) :
    (F.iterate m).affineLift = F.affineLift^[m] := by
  induction m with
  | zero => exact affineLift_id
  | succ m ih =>
    change ((F.iterate m).comp F).affineLift = F.affineLift^[m + 1]
    rw [affineLift_comp, ih, Function.iterate_succ]

/-- The induced map of `F.iterate m` on $\mathbb{CP}^n$ agrees with `(⇑F)^[m]`. -/
@[simp] theorem coe_iterate (F : ProjectivePolyEndo n d) (m : ℕ) : ⇑(F.iterate m) = (⇑F)^[m] := by
  induction m with
  | zero => exact coe_id
  | succ m ih =>
    change ⇑((F.iterate m).comp F) = (⇑F)^[m + 1]; rw [coe_comp, ih, Function.iterate_succ]

end Basic

/-! ### 2. Affine charts, differentials, critical sets, and affine-to-projective bridges -/

section ChartsAndBridge
variable {n d : ℕ}

private def insertZeroCLM (k : Fin (n + 1)) : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Fin.insertNth (α := fun _ ↦ ℂ) k 0
      map_add' := fun x y ↦ by
        ext i; rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩ <;> simp
      map_smul' := fun c x ↦ by
        ext i; rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩ <;> simp }

private lemma insertZeroCLM_apply (k : Fin (n + 1)) (u : Fin n → ℂ) :
    insertZeroCLM k u = Fin.insertNth (α := fun _ ↦ ℂ) k 0 u := rfl

private lemma insertZeroCLM_injective (k : Fin (n + 1)) :
    Function.Injective (insertZeroCLM k) := fun _ _ huv ↦
  funext fun j ↦ by simpa [insertZeroCLM_apply] using congrFun huv (k.succAbove j)

private def succAboveCLM (l : Fin (n + 1)) : (Fin (n + 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℂ) (l.succAbove j)

private lemma hasFDerivAt_insertNth_one (k : Fin (n + 1)) (z : Fin n → ℂ) :
    HasFDerivAt (fun y : Fin n → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 y)
      (insertZeroCLM k) z := by
  have heq : (fun y : Fin n → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 y) =
      fun y ↦ Pi.single k (1 : ℂ) + insertZeroCLM k y := by
    ext y i; rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩ <;>
      simp [insertZeroCLM_apply]
  rw [heq]
  simpa using (insertZeroCLM k).hasFDerivAt.const_add (Pi.single k (1 : ℂ))

private lemma affineChart_symm_apply_of_mem {k : Fin (n + 1)} {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen k) : (affineChart k).symm (affineChart k p) = p :=
  (affineChart k).left_inv ((affineChart_source k).symm ▸ hp)

private lemma continuous_affineChart_symm (k : Fin (n + 1)) :
    Continuous (affineChart k).symm := by
  rw [funext (affineChart_symm_apply k)]; exact continuous_affineParam k

private lemma rep_eq_smul_insertNth {p : ComplexProjectiveSpace n} {v : Fin (n + 1) → ℂ}
    (hv : v ≠ 0) (hp : projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv)
    {k : Fin (n + 1)} (hvk : v k ≠ 0) :
    v = (v k) • Fin.insertNth (α := fun _ ↦ ℂ) k 1 (affineChart k p) := by
  have hx : affineChart k p = fun j ↦ v (k.succAbove j) / v k := by
    rw [← affineChart_projectivizationPiHomeomorph, hp, Projectivization.affineChart_mk]
  ext i; rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩ <;>
    simp [hx, mul_div_cancel₀ _ hvk]

/-- Representation of $F$ from the $k$-th affine chart to the $l$-th affine chart. -/
@[expose] def chartRep (F : ProjectivePolyEndo n d) (k l : Fin (n + 1)) :
    (Fin n → ℂ) → (Fin n → ℂ) :=
  affineChart l ∘ ⇑F ∘ (affineChart k).symm

/-- Definitional unfolding of `ProjectivePolyEndo.chartRep`. -/
theorem chartRep_def (F : ProjectivePolyEndo n d) (k l : Fin (n + 1)) :
    F.chartRep k l = affineChart l ∘ ⇑F ∘ (affineChart k).symm := rfl

/-- Pointwise evaluation of `ProjectivePolyEndo.chartRep`. -/
@[grind =] theorem chartRep_apply (F : ProjectivePolyEndo n d) (k l : Fin (n + 1))
    (z : Fin n → ℂ) : F.chartRep k l z = affineChart l (F ((affineChart k).symm z)) := rfl

/-- Explicit rational formula for `F.chartRep k l` in terms of `F.affineLift`. -/
theorem chartRep_eq_div (F : ProjectivePolyEndo n d) (k l : Fin (n + 1)) (z : Fin n → ℂ) :
    F.chartRep k l z = fun j ↦
      F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) (l.succAbove j) /
        F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) l := by
  have hmk : projectivizationPiHomeomorph n (F ((affineChart k).symm z)) =
      Projectivization.mk ℂ (F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z))
        (F.affineLift_ne_zero.mpr (Fin.insertNth_one_ne_zero k z)) := by
    rw [projectivizationPiHomeomorph_apply, affineChart_symm_apply,
      projectivizationPiHomeomorph_affineParam, Projectivization.affineChart_symm_apply,
      toProjectivizationMap_mk]
  rw [chartRep_apply, ← affineChart_projectivizationPiHomeomorph, hmk,
    Projectivization.affineChart_mk]

/-- Criterion for `F ((affineChart k).symm z) ∈ affineOpen l` via the $l$-th lift coordinate. -/
theorem apply_affineChart_symm_mem_affineOpen_iff (F : ProjectivePolyEndo n d)
    (k l : Fin (n + 1)) (z : Fin n → ℂ) : F ((affineChart k).symm z) ∈ affineOpen l ↔
      F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) l ≠ 0 := by
  rw [← projectivizationPiHomeomorph_mem_affineOpen_iff, projectivizationPiHomeomorph_apply,
    affineChart_symm_apply, projectivizationPiHomeomorph_affineParam,
    Projectivization.affineChart_symm_apply, toProjectivizationMap_mk,
    Projectivization.mk_mem_affineOpen_iff]

/-- `F.chartRep k l` is complex differentiable on the domain where `F` lands in `affineOpen l`. -/
@[fun_prop] theorem differentiableAt_chartRep (F : ProjectivePolyEndo n d) (k l : Fin (n + 1))
    {x : Fin n → ℂ}
    (hx : x ∈ (affineChart k).target ∩ ((affineChart k).symm ⁻¹' (⇑F ⁻¹' affineOpen l))) :
    DifferentiableAt ℂ (F.chartRep k l) x := by
  have hcoord := differentiable_pi.mp
    (F.differentiable_affineLift.comp fun z ↦ (hasFDerivAt_insertNth_one k z).differentiableAt)
  have hrep : F.chartRep k l = fun z j ↦
      F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) (l.succAbove j) *
        (F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) l)⁻¹ := by
    ext z j; rw [congrFun (F.chartRep_eq_div k l z) j, div_eq_mul_inv]
  rw [hrep, differentiableAt_pi]
  exact fun j ↦ (hcoord (l.succAbove j) x).mul
    ((hcoord l x).inv ((F.apply_affineChart_symm_mem_affineOpen_iff k l x).mp hx.2))

/-- The complex Fréchet derivative of `F.chartRep k l` at `x : Fin n → ℂ`. -/
@[expose] def chartDeriv (F : ProjectivePolyEndo n d) (k l : Fin (n + 1)) (x : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fderiv ℂ (F.chartRep k l) x

/-- Definitional unfolding of `ProjectivePolyEndo.chartDeriv`. -/
theorem chartDeriv_def (F : ProjectivePolyEndo n d) (k l : Fin (n + 1)) (x : Fin n → ℂ) :
    F.chartDeriv k l x = fderiv ℂ (F.chartRep k l) x := rfl

/-- The chart differential of the first iterate equals that of `F`. -/
@[simp] theorem chartDeriv_iterate_one (F : ProjectivePolyEndo n d) (k l : Fin (n + 1))
    (x : Fin n → ℂ) : (F.iterate 1).chartDeriv k l x = F.chartDeriv k l x := by
  have h : (F.iterate 1).chartRep k l = F.chartRep k l := by ext z; simp [chartRep_apply]
  simp [chartDeriv_def, h]

private lemma chartDeriv_comp_apply {d₁ d₂ : ℕ} (F : ProjectivePolyEndo n d₁)
    (G : ProjectivePolyEndo n d₂) (k m l : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen k) (hGp : G p ∈ affineOpen m) (hFGp : F (G p) ∈ affineOpen l) :
    (F.comp G).chartDeriv k l (affineChart k p) =
      (F.chartDeriv m l (affineChart m (G p))).comp (G.chartDeriv k m (affineChart k p)) := by
  have h_open : IsOpen ((affineChart k).symm ⁻¹' (⇑G ⁻¹' affineOpen m)) :=
    ((isOpen_affineOpen m).preimage G.continuous).preimage (continuous_affineChart_symm k)
  have hmem : affineChart k p ∈ (affineChart k).symm ⁻¹' (⇑G ⁻¹' affineOpen m) := by
    change G ((affineChart k).symm (affineChart k p)) ∈ affineOpen m
    rwa [affineChart_symm_apply_of_mem hp]
  have hev : (F.comp G).chartRep k l =ᶠ[𝓝 (affineChart k p)] F.chartRep m l ∘ G.chartRep k m := by
    filter_upwards [h_open.mem_nhds hmem] with z hz
    simp only [chartRep_apply, coe_comp, Function.comp_apply, affineChart_symm_apply_of_mem hz]
  have hGx : G.chartRep k m (affineChart k p) = affineChart m (G p) := by
    rw [chartRep_apply, affineChart_symm_apply_of_mem hp]
  have hF_diff : DifferentiableAt ℂ (F.chartRep m l) (G.chartRep k m (affineChart k p)) := by
    rw [hGx]; refine F.differentiableAt_chartRep m l ⟨by simp, ?_⟩
    change F ((affineChart m).symm (affineChart m (G p))) ∈ affineOpen l
    rwa [affineChart_symm_apply_of_mem hGp]
  rw [chartDeriv_def, chartDeriv_def, chartDeriv_def, hev.fderiv_eq,
    fderiv_comp _ hF_diff (G.differentiableAt_chartRep k m ⟨by simp, hmem⟩), hGx]

private lemma chartDeriv_id_comp_id (k₁ k₂ : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp₁ : p ∈ affineOpen k₁) (hp₂ : p ∈ affineOpen k₂) (u : Fin n → ℂ) :
    (id (n := n)).chartDeriv k₂ k₁ (affineChart k₂ p)
      ((id (n := n)).chartDeriv k₁ k₂ (affineChart k₁ p) u) = u := by
  have hid : (id (n := n)).chartDeriv k₁ k₁ (affineChart k₁ p) =
      ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    have hev : (id (n := n)).chartRep k₁ k₁ =ᶠ[𝓝 (affineChart k₁ p)] fun z ↦ z :=
      Filter.Eventually.of_forall fun z ↦ by
        simp only [chartRep_apply, coe_id, _root_.id]; exact (affineChart k₁).right_inv (by simp)
    rw [chartDeriv_def, hev.fderiv_eq, fderiv_fun_id]
  have hcomp := chartDeriv_comp_apply (id (n := n)) (id (n := n)) k₁ k₂ k₁ hp₁
    (by simpa using hp₂) (by simpa using hp₁)
  rw [ext_affineLift (by simp : ((id (n := n)).comp id).affineLift = id.affineLift), hid] at hcomp
  simpa using ContinuousLinearMap.ext_iff.mp hcomp.symm u

private lemma hasEigenvalue_chartDeriv_of_fixed (F : ProjectivePolyEndo n d)
    {k₁ k₂ : Fin (n + 1)} {p : ComplexProjectiveSpace n} (hFp : F p = p)
    (hp₁ : p ∈ affineOpen k₁) (hp₂ : p ∈ affineOpen k₂) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((F.chartDeriv k₁ k₁ (affineChart k₁ p)).toLinearMap) μ) :
    Module.End.HasEigenvalue ((F.chartDeriv k₂ k₂ (affineChart k₂ p)).toLinearMap) μ := by
  have hF_id := chartDeriv_comp_apply F (id (n := n)) k₁ k₂ k₂ hp₁
    (by simpa using hp₂) (by simpa [hFp] using hp₂)
  have hid_F := chartDeriv_comp_apply (id (n := n)) F k₁ k₁ k₂ hp₁
    (by simpa [hFp] using hp₁) (by simpa [hFp] using hp₂)
  have hrep : (F.comp (id (n := n))).chartDeriv k₁ k₂ (affineChart k₁ p) =
      ((id (n := n)).comp F).chartDeriv k₁ k₂ (affineChart k₁ p) := by
    have hr : (F.comp (id (n := n))).chartRep k₁ k₂ = ((id (n := n)).comp F).chartRep k₁ k₂ := by
      ext z; simp [chartRep_apply]
    simp [chartDeriv_def, hr]
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hu
  let J := (id (n := n)).chartDeriv k₁ k₂ (affineChart k₁ p)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := J u) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun hJu ↦
    hu.2 (by simpa [J, hJu] using (chartDeriv_id_comp_id k₁ k₂ hp₁ hp₂ u).symm)⟩
  have hint := ContinuousLinearMap.ext_iff.mp (hF_id.symm.trans (hrep.trans hid_F)) u
  simp only [coe_id, _root_.id, hFp, ContinuousLinearMap.comp_apply] at hint
  change F.chartDeriv k₂ k₂ (affineChart k₂ p) (J u) = μ • J u
  have hu_eig : F.chartDeriv k₁ k₁ (affineChart k₁ p) u = μ • u := hu.1
  rw [hint, hu_eig, map_smul]

/-- Chart-independence of eigenvalues of `F.chartDeriv k k (affineChart k p)` at a fixed point. -/
theorem hasEigenvalue_chartDeriv_iff (F : ProjectivePolyEndo n d)
    {k₁ k₂ : Fin (n + 1)} {p : ComplexProjectiveSpace n} (hFp : F p = p)
    (hp₁ : p ∈ affineOpen k₁) (hp₂ : p ∈ affineOpen k₂) (μ : ℂ) :
    Module.End.HasEigenvalue ((F.chartDeriv k₁ k₁ (affineChart k₁ p)).toLinearMap) μ ↔
      Module.End.HasEigenvalue ((F.chartDeriv k₂ k₂ (affineChart k₂ p)).toLinearMap) μ :=
  ⟨hasEigenvalue_chartDeriv_of_fixed F hFp hp₁ hp₂,
    hasEigenvalue_chartDeriv_of_fixed F hFp hp₂ hp₁⟩

/-- Euler's homogeneous differential identity: $D\widetilde{F}_v(v) = d \widetilde{F}(v)$. -/
theorem fderiv_affineLift_self (F : ProjectivePolyEndo n d) (v : Fin (n + 1) → ℂ) :
    fderiv ℂ F.affineLift v v = (d : ℂ) • F.affineLift v := by
  have hF1 : HasFDerivAt F.affineLift (fderiv ℂ F.affineLift v) ((1 : ℂ) • v) := by
    simpa only [one_smul] using (F.differentiable_affineLift v).hasFDerivAt
  have hcomp : HasFDerivAt (F.affineLift ∘ fun t : ℂ ↦ t • v)
      ((fderiv ℂ F.affineLift v).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight v)) (1 : ℂ) :=
    hF1.comp (1 : ℂ) ((hasFDerivAt_id (1 : ℂ)).smul_const v)
  have hhom : (F.affineLift ∘ fun t : ℂ ↦ t • v) = fun t : ℂ ↦ (t ^ d) • F.affineLift v :=
    funext fun t ↦ F.affineLift_smul t v
  rw [hhom] at hcomp
  simpa using ContinuousLinearMap.ext_iff.mp
    (hcomp.unique ((hasDerivAt_pow d (1 : ℂ)).hasFDerivAt.smul_const (F.affineLift v))) (1 : ℂ)

/-- Scale covariance of the derivative: $D\widetilde{F}_{c v}(c w) = c^d D\widetilde{F}_v(w)$. -/
theorem fderiv_affineLift_smul_apply_smul (F : ProjectivePolyEndo n d) (c : ℂ)
    (v w : Fin (n + 1) → ℂ) :
    fderiv ℂ F.affineLift (c • v) (c • w) = (c ^ d) • fderiv ℂ F.affineLift v w := by
  let Lc : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    c • ContinuousLinearMap.id ℂ (Fin (n + 1) → ℂ)
  have hcomp := (F.differentiable_affineLift (Lc v)).hasFDerivAt.comp v Lc.hasFDerivAt
  have hhom : (F.affineLift ∘ Lc) = fun x ↦ (c ^ d) • F.affineLift x :=
    funext fun x ↦ F.affineLift_smul c x
  rw [hhom] at hcomp
  simpa [Lc] using ContinuousLinearMap.ext_iff.mp
    (hcomp.unique ((F.differentiable_affineLift v).hasFDerivAt.const_smul (c ^ d))) w

private lemma bijective_clm_iff_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (L : V →L[ℂ] V) : Function.Bijective ⇑L ↔ Function.Injective ⇑L :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩

private lemma bijective_fderiv_affineLift_of_smul (F : ProjectivePolyEndo n d) {c : ℂ}
    (hc : c ≠ 0) (v : Fin (n + 1) → ℂ)
    (h : Function.Bijective (fderiv ℂ F.affineLift (c • v))) :
    Function.Bijective (fderiv ℂ F.affineLift v) := by
  rw [bijective_clm_iff_injective] at h ⊢; intro u₁ u₂ hu
  have hcov := F.fderiv_affineLift_smul_apply_smul c v (u₁ - u₂)
  rw [show fderiv ℂ F.affineLift v (u₁ - u₂) = 0 by simpa [map_sub, sub_eq_zero] using hu,
    smul_zero] at hcov
  exact sub_eq_zero.mp ((smul_eq_zero.mp (h (by simpa using hcov))).resolve_left hc)

private lemma bijective_fderiv_affineLift_smul_iff (F : ProjectivePolyEndo n d) {c : ℂ}
    (hc : c ≠ 0) (v : Fin (n + 1) → ℂ) :
    Function.Bijective (fderiv ℂ F.affineLift (c • v)) ↔
      Function.Bijective (fderiv ℂ F.affineLift v) :=
  ⟨F.bijective_fderiv_affineLift_of_smul hc v, fun h ↦
    F.bijective_fderiv_affineLift_of_smul (inv_ne_zero hc) (c • v)
      (by simpa [inv_smul_smul₀ hc] using h)⟩

private lemma fderiv_affineLift_insertZeroCLM (F : ProjectivePolyEndo n d) (k l : Fin (n + 1))
    {x : Fin n → ℂ} (hWl : F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 x) l ≠ 0)
    (u : Fin n → ℂ) :
    let w := Fin.insertNth (α := fun _ ↦ ℂ) k 1 x; let W := F.affineLift w
    fderiv ℂ F.affineLift w (insertZeroCLM k u) = (W l) • insertZeroCLM l (F.chartDeriv k l x u) +
      (fderiv ℂ F.affineLift w (insertZeroCLM k u) l / W l) • W := by
  intro w W
  let g : (Fin n → ℂ) → (Fin (n + 1) → ℂ) :=
    F.affineLift ∘ fun z ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 z
  have hg := (F.differentiable_affineLift w).hasFDerivAt.comp x (hasFDerivAt_insertNth_one k x)
  have hx_open := (F.apply_affineChart_symm_mem_affineOpen_iff k l x).mpr hWl
  have hLHS := ((ContinuousLinearMap.proj (R := ℂ) l).hasFDerivAt.comp x hg).smul
    (F.differentiableAt_chartRep k l ⟨by simp, hx_open⟩).hasFDerivAt
  have hopen : IsOpen ((affineChart k).symm ⁻¹' (⇑F ⁻¹' affineOpen l)) :=
    ((isOpen_affineOpen l).preimage F.continuous).preimage (continuous_affineChart_symm k)
  have hev : (fun z : Fin n → ℂ ↦ ((ContinuousLinearMap.proj (R := ℂ) l) ∘ g) z •
      F.chartRep k l z) =ᶠ[𝓝 x] (succAboveCLM l ∘ g) := by
    filter_upwards [hopen.mem_nhds hx_open] with z hz; ext j
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
      succAboveCLM, ContinuousLinearMap.pi_apply, g, congrFun (F.chartRep_eq_div k l z) j,
      mul_div_cancel₀ _ ((F.apply_affineChart_symm_mem_affineOpen_iff k l z).mp hz)]
  have hu_eq := ContinuousLinearMap.ext_iff.mp
    ((hLHS.congr_of_eventuallyEq hev.symm).unique ((succAboveCLM l).hasFDerivAt.comp x hg)) u
  ext i; rcases Fin.eq_self_or_eq_succAbove l i with rfl | ⟨j, rfl⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, insertZeroCLM_apply,
      Fin.insertNth_apply_same, mul_zero, zero_add]; exact (div_mul_cancel₀ _ hWl).symm
  · have hj := congrFun hu_eq j
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
      succAboveCLM, ContinuousLinearMap.pi_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      congrFun (F.chartRep_eq_div k l x) j] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, insertZeroCLM_apply,
      Fin.insertNth_apply_succAbove]
    change fderiv ℂ F.affineLift w (insertZeroCLM k u) (l.succAbove j) = W l *
      F.chartDeriv k l x u j + fderiv ℂ F.affineLift w (insertZeroCLM k u) l / W l *
        W (l.succAbove j)
    rw [← hj]
    change W l * F.chartDeriv k l x u j +
      fderiv ℂ F.affineLift w (insertZeroCLM k u) l * (W (l.succAbove j) / W l) = _
    ring

private lemma fderiv_affineLift_radial_add_insertZeroCLM (F : ProjectivePolyEndo n d)
    (k l : Fin (n + 1)) {x : Fin n → ℂ}
    (hWl : F.affineLift (Fin.insertNth (α := fun _ ↦ ℂ) k 1 x) l ≠ 0)
    (a : ℂ) (u : Fin n → ℂ) :
    let w := Fin.insertNth (α := fun _ ↦ ℂ) k 1 x
    let W := F.affineLift w
    let β := fderiv ℂ F.affineLift w (insertZeroCLM k u) l / W l
    fderiv ℂ F.affineLift w (a • w + insertZeroCLM k u) =
      (a * (d : ℂ) + β) • W + (W l) • insertZeroCLM l (F.chartDeriv k l x u) := by
  intro w W β
  rw [map_add, map_smul, F.fderiv_affineLift_self w, F.fderiv_affineLift_insertZeroCLM k l hWl u]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma bijective_chartDeriv_iff_fderiv (F : ProjectivePolyEndo n d)
    {k l : Fin (n + 1)} {p : ComplexProjectiveSpace n} (hp_open : p ∈ affineOpen k)
    (hFp_open : F p ∈ affineOpen l) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hp : projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv) :
    Function.Bijective (F.chartDeriv k l (affineChart k p)) ↔
      Function.Bijective (fderiv ℂ F.affineLift v) := by
  -- Step 1: Pass to the normalized chart representative `w` via scale covariance and injectivity.
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp F.one_le_degree)
  have hvk : v k ≠ 0 := by
    rwa [← Projectivization.mk_mem_affineOpen_iff (hv := hv), ← hp,
      projectivizationPiHomeomorph_mem_affineOpen_iff]
  let x := affineChart k p
  let w := Fin.insertNth (α := fun _ ↦ ℂ) k 1 x
  rw [rep_eq_smul_insertNth hv hp hvk, F.bijective_fderiv_affineLift_smul_iff hvk w]
  have hWl : F.affineLift w l ≠ 0 := by
    rwa [← F.apply_affineChart_symm_mem_affineOpen_iff k l x,
      affineChart_symm_apply_of_mem hp_open]
  change Function.Bijective ⇑(F.chartDeriv k l x) ↔ Function.Bijective ⇑(fderiv ℂ F.affineLift w)
  rw [bijective_clm_iff_injective, bijective_clm_iff_injective]
  let W := F.affineLift w
  constructor
  -- Step 2: Injectivity of `chartDeriv k l x` implies injectivity of `D\tilde{F}_w`.
  · intro hinj z₁ z₂ hz
    let z := z₁ - z₂
    have hz0 : fderiv ℂ F.affineLift w z = 0 := by simpa [z, map_sub, sub_eq_zero] using hz
    let u : Fin n → ℂ := fun j ↦ z (k.succAbove j) - z k * x j
    have hz_decomp : z = (z k) • w + insertZeroCLM k u := by
      ext i; rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩ <;>
        simp [w, u, insertZeroCLM_apply]
    let β := fderiv ℂ F.affineLift w (insertZeroCLM k u) l / W l
    have hz0' : (z k * (d : ℂ) + β) • W + (W l) • insertZeroCLM l (F.chartDeriv k l x u) = 0 := by
      rw [← F.fderiv_affineLift_radial_add_insertZeroCLM k l hWl (z k) u, ← hz_decomp, hz0]
    have hcoeff : z k * (d : ℂ) + β = 0 := by
      have hl : (z k * (d : ℂ) + β) * W l = 0 := by
        simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, insertZeroCLM_apply,
          Fin.insertNth_apply_same, mul_zero, add_zero] using congrFun hz0' l
      exact (mul_eq_zero.mp hl).resolve_right hWl
    rw [hcoeff, zero_smul, zero_add] at hz0'
    have hu0 : u = 0 := hinj (by
      rw [map_zero]; exact insertZeroCLM_injective l
        (by rw [map_zero]; exact (smul_eq_zero.mp hz0').resolve_left hWl))
    rw [show β = 0 by simp [β, hu0], add_zero] at hcoeff
    rw [(mul_eq_zero.mp hcoeff).resolve_right hd_ne, hu0, zero_smul, map_zero, add_zero]
      at hz_decomp
    exact sub_eq_zero.mp hz_decomp
  -- Step 3: Injectivity of `D\tilde{F}_w` implies injectivity of `chartDeriv k l x`.
  · intro hinj u₁ u₂ hu
    let u := u₁ - u₂
    have hu0 : F.chartDeriv k l x u = 0 := by simpa [u, map_sub, sub_eq_zero] using hu
    let β := fderiv ℂ F.affineLift w (insertZeroCLM k u) l / W l
    let a : ℂ := -β / (d : ℂ)
    have ha : a * (d : ℂ) + β = 0 := by simp [a, div_mul_cancel₀ _ hd_ne]
    have hDF : fderiv ℂ F.affineLift w (a • w + insertZeroCLM k u) = 0 := by
      rw [F.fderiv_affineLift_radial_add_insertZeroCLM k l hWl a u, ha, hu0]
      simp
    have hvec0 : a • w + insertZeroCLM k u = 0 := hinj (by simpa using hDF)
    rw [show a = 0 by simpa [w, insertZeroCLM_apply] using congrFun hvec0 k, zero_smul,
      zero_add] at hvec0
    exact sub_eq_zero.mp (insertZeroCLM_injective k (by rw [map_zero]; exact hvec0))

/-- Chart-independence of bijectivity of the chart differential `F.chartDeriv`. -/
theorem bijective_chartDeriv_iff (F : ProjectivePolyEndo n d)
    {k₁ k₂ l₁ l₂ : Fin (n + 1)} {p : ComplexProjectiveSpace n} (hp₁ : p ∈ affineOpen k₁)
    (hp₂ : p ∈ affineOpen k₂) (hFp₁ : F p ∈ affineOpen l₁) (hFp₂ : F p ∈ affineOpen l₂) :
    Function.Bijective (F.chartDeriv k₁ l₁ (affineChart k₁ p)) ↔
      Function.Bijective (F.chartDeriv k₂ l₂ (affineChart k₂ p)) :=
  (F.bijective_chartDeriv_iff_fderiv hp₁ hFp₁ (projectivizationPiHomeomorph n p).rep_ne_zero
    (projectivizationPiHomeomorph n p).mk_rep.symm).trans
    (F.bijective_chartDeriv_iff_fderiv hp₂ hFp₂ (projectivizationPiHomeomorph n p).rep_ne_zero
      (projectivizationPiHomeomorph n p).mk_rep.symm).symm

/-- The critical set $C_F \subseteq \mathbb{CP}^n$ of points where the chart differential is not
bijective. -/
@[expose] def criticalSet (F : ProjectivePolyEndo n d) : Set (ComplexProjectiveSpace n) :=
  {p | ∃ k l, p ∈ affineOpen k ∧ F p ∈ affineOpen l ∧
    ¬ Function.Bijective (F.chartDeriv k l (affineChart k p))}

/-- Definitional unfolding of `ProjectivePolyEndo.criticalSet`. -/
theorem criticalSet_def (F : ProjectivePolyEndo n d) :
    F.criticalSet = {p | ∃ k l, p ∈ affineOpen k ∧ F p ∈ affineOpen l ∧
      ¬ Function.Bijective (F.chartDeriv k l (affineChart k p))} := rfl

/-- Membership in `F.criticalSet` tested in any pair of charts containing $p$ and $F(p)$. -/
theorem mem_criticalSet_iff_chart (F : ProjectivePolyEndo n d) {p : ComplexProjectiveSpace n}
    {k l : Fin (n + 1)} (hp : p ∈ affineOpen k) (hFp : F p ∈ affineOpen l) :
    p ∈ F.criticalSet ↔ ¬ Function.Bijective (F.chartDeriv k l (affineChart k p)) :=
  ⟨fun ⟨_, _, hp', hFp', hnot⟩ ↦ mt (F.bijective_chartDeriv_iff hp hp' hFp hFp').mp hnot,
    fun h ↦ ⟨k, l, hp, hFp, h⟩⟩

/-- Critical cone correspondence: for any nonzero vector $v$ representing $p \in \mathbb{CP}^n$,
$p \in C_F$ if and only if $D\widetilde{F}_v$ is not bijective. -/
theorem mem_criticalSet_iff_not_bijective_fderiv (F : ProjectivePolyEndo n d)
    {p : ComplexProjectiveSpace n} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hp : projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv) :
    p ∈ F.criticalSet ↔ ¬ Function.Bijective (fderiv ℂ F.affineLift v) := by
  obtain ⟨k, hp_open⟩ := exists_mem_affineOpen p
  obtain ⟨l, hFp_open⟩ := exists_mem_affineOpen (F p)
  rw [F.mem_criticalSet_iff_chart hp_open hFp_open]
  exact not_congr (F.bijective_chartDeriv_iff_fderiv hp_open hFp_open hv hp)

/-- The strict post-critical set $\mathrm{PC}(F) := \bigcup_{j \ge 1} F^j(C_F)$. -/
@[expose] def postCriticalSet (F : ProjectivePolyEndo n d) : Set (ComplexProjectiveSpace n) :=
  ⋃ j ≥ 1, (⇑F)^[j] '' F.criticalSet

/-- Definitional unfolding of `ProjectivePolyEndo.postCriticalSet`. -/
theorem postCriticalSet_def (F : ProjectivePolyEndo n d) :
    F.postCriticalSet = ⋃ j ≥ 1, (⇑F)^[j] '' F.criticalSet := rfl

/-- Membership characterization for `ProjectivePolyEndo.postCriticalSet`. -/
@[grind =] theorem mem_postCriticalSet_iff (F : ProjectivePolyEndo n d)
    {p : ComplexProjectiveSpace n} :
    p ∈ F.postCriticalSet ↔ ∃ j ≥ 1, ∃ q ∈ F.criticalSet, (⇑F)^[j] q = p := by
  simp [postCriticalSet_def]

/-- Post-critical cone correspondence: $p \in \mathrm{PC}(F)$ iff every nonzero representative $v$
of $p$ lies in $\bigcup_{j \ge 1} \widetilde{F}^j(\{w \mid D\widetilde{F}_w \text{ not
bijective}\})$. -/
theorem mem_postCriticalSet_iff_affineLift (F : ProjectivePolyEndo n d)
    {p : ComplexProjectiveSpace n} :
    p ∈ F.postCriticalSet ↔ ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv →
        v ∈ ⋃ j ≥ 1,
          F.affineLift^[j] '' {w | ¬ Function.Bijective (fderiv ℂ F.affineLift w)} := by
  constructor
  -- Step 1: Extract a critical preimage `[w₀]` and rescale by a `(d^j)`-th root of unity factor.
  · intro hp_pc v hv hp
    obtain ⟨j, hj, q, hq_crit, hFjq⟩ := F.mem_postCriticalSet_iff.mp hp_pc
    have hd_pos : 1 ≤ d ^ j := Nat.one_le_pow j d F.one_le_degree
    let w₀ := (projectivizationPiHomeomorph n q).rep
    have hw₀ : w₀ ≠ 0 := (projectivizationPiHomeomorph n q).rep_ne_zero
    have hq_rep := (projectivizationPiHomeomorph n q).mk_rep.symm
    have hw₀_crit := (F.mem_criticalSet_iff_not_bijective_fderiv hw₀ hq_rep).mp hq_crit
    have hw₀F : (F.iterate j).affineLift w₀ ≠ 0 := (F.iterate j).affineLift_ne_zero.mpr hw₀
    have hp_mk : Projectivization.mk ℂ ((F.iterate j).affineLift w₀) hw₀F =
        Projectivization.mk ℂ v hv := by
      rw [← hp, ← hFjq, ← F.coe_iterate j, (F.iterate j).projectivizationPiHomeomorph_apply,
        hq_rep, toProjectivizationMap_mk]
    obtain ⟨u, hu⟩ :=
      (Projectivization.mk_eq_mk_iff ℂ ((F.iterate j).affineLift w₀) v hw₀F hv).mp hp_mk
    let c : ℂ := (u⁻¹ : ℂˣ)
    have hv_eq : v = c • F.affineLift^[j] w₀ := by
      have hu' : (u : ℂ) • v = (F.iterate j).affineLift w₀ := by simpa [Units.smul_def] using hu
      rw [← F.affineLift_iterate j, ← hu', smul_smul]; simp [c]
    let t : ℂ := cpowRoot (d ^ j) c
    have ht_pow : t ^ (d ^ j) = c := cpowRoot_pow (by omega) (Units.ne_zero u⁻¹)
    refine Set.mem_iUnion₂.mpr ⟨j, hj, t • w₀, fun hbij ↦ hw₀_crit
      ((F.bijective_fderiv_affineLift_smul_iff (cpowRoot_ne_zero (d ^ j) c) w₀).mp hbij), ?_⟩
    rw [← F.affineLift_iterate j, (F.iterate j).affineLift_smul, F.affineLift_iterate j,
      ht_pow, ← hv_eq]
  -- Step 2: Project an affine preimage `w` back to `[w] ∈ C_F` mapping to `p`.
  · intro hall
    let v := (projectivizationPiHomeomorph n p).rep
    have hv : v ≠ 0 := (projectivizationPiHomeomorph n p).rep_ne_zero
    have hp := (projectivizationPiHomeomorph n p).mk_rep.symm
    obtain ⟨j, hj, w, hw_crit, hwv⟩ := by
      simpa only [Set.mem_iUnion, Set.mem_image, mem_ofPred_eq, exists_prop] using hall v hv hp
    have hw : w ≠ 0 := by rintro rfl; rw [F.affineLift_iterate_zero j] at hwv; exact hv hwv.symm
    let q := (projectivizationPiHomeomorph n).symm (Projectivization.mk ℂ w hw)
    have hq_rep := (projectivizationPiHomeomorph n).apply_symm_apply (Projectivization.mk ℂ w hw)
    refine F.mem_postCriticalSet_iff.mpr
      ⟨j, hj, q, (F.mem_criticalSet_iff_not_bijective_fderiv hw hq_rep).mpr hw_crit, ?_⟩
    apply (projectivizationPiHomeomorph n).injective
    rw [← F.coe_iterate j, (F.iterate j).projectivizationPiHomeomorph_apply, hq_rep,
      toProjectivizationMap_mk, hp]
    congr 1; rw [F.affineLift_iterate j, hwv]

/-- A projective polynomial endomorphism is post-critically algebraic if its post-critical set is
a projective hypersurface in $\mathbb{CP}^n$. -/
@[expose] def IsPostcriticallyAlgebraic (F : ProjectivePolyEndo n d) : Prop :=
  IsProjectiveHypersurface F.postCriticalSet

/-- Definitional unfolding of `ProjectivePolyEndo.IsPostcriticallyAlgebraic`. -/
theorem isPostcriticallyAlgebraic_def (F : ProjectivePolyEndo n d) :
    F.IsPostcriticallyAlgebraic = IsProjectiveHypersurface F.postCriticalSet := rfl

/-- Characterization of `ProjectivePolyEndo.IsPostcriticallyAlgebraic`. -/
@[grind =] theorem isPostcriticallyAlgebraic_iff (F : ProjectivePolyEndo n d) :
    F.IsPostcriticallyAlgebraic ↔ IsProjectiveHypersurface F.postCriticalSet := Iff.rfl

/-- `F.HasPeriodicEigenvalue m p μ` means $m \ge 1$, $F^m(p) = p$, and $\mu$ is an eigenvalue of
the complex differential $D(F^m)_p$ in an affine chart around $p$. -/
@[expose] def HasPeriodicEigenvalue (F : ProjectivePolyEndo n d) (m : ℕ)
    (p : ComplexProjectiveSpace n) (μ : ℂ) : Prop :=
  1 ≤ m ∧ (⇑F)^[m] p = p ∧ ∃ k, p ∈ affineOpen k ∧
    Module.End.HasEigenvalue (((F.iterate m).chartDeriv k k (affineChart k p)).toLinearMap) μ

/-- Definitional unfolding of `ProjectivePolyEndo.HasPeriodicEigenvalue`. -/
theorem hasPeriodicEigenvalue_def (F : ProjectivePolyEndo n d) (m : ℕ)
    (p : ComplexProjectiveSpace n) (μ : ℂ) :
    F.HasPeriodicEigenvalue m p μ = (1 ≤ m ∧ (⇑F)^[m] p = p ∧ ∃ k, p ∈ affineOpen k ∧
      Module.End.HasEigenvalue
        (((F.iterate m).chartDeriv k k (affineChart k p)).toLinearMap) μ) := rfl

/-- Chart-independent characterization of `HasPeriodicEigenvalue` in any chart containing $p$. -/
theorem hasPeriodicEigenvalue_iff_chart (F : ProjectivePolyEndo n d) {m : ℕ}
    {p : ComplexProjectiveSpace n} {k : Fin (n + 1)} (hp : p ∈ affineOpen k) (μ : ℂ) :
    F.HasPeriodicEigenvalue m p μ ↔ 1 ≤ m ∧ (⇑F)^[m] p = p ∧
      Module.End.HasEigenvalue
        (((F.iterate m).chartDeriv k k (affineChart k p)).toLinearMap) μ := by
  refine ⟨fun ⟨hm, hper, _, hp', hμ⟩ ↦ ⟨hm, hper, ?_⟩, fun ⟨hm, hper, hμ⟩ ↦ ⟨hm, hper, k, hp, hμ⟩⟩
  exact ((F.iterate m).hasEigenvalue_chartDeriv_iff (by simpa using hper) hp hp' μ).mpr hμ

/-- Reduction of period-$m$ eigenvalues of $F$ to fixed-point eigenvalues of `F.iterate m`. -/
theorem hasPeriodicEigenvalue_iterate_one_iff (F : ProjectivePolyEndo n d)
    {m : ℕ} (hm : 1 ≤ m) {p : ComplexProjectiveSpace n} {μ : ℂ} :
    F.HasPeriodicEigenvalue m p μ ↔ (F.iterate m).HasPeriodicEigenvalue 1 p μ := by
  obtain ⟨k, hp⟩ := exists_mem_affineOpen p
  rw [F.hasPeriodicEigenvalue_iff_chart hp, (F.iterate m).hasPeriodicEigenvalue_iff_chart hp]
  simp [hm]

/-- Affine fixed-point lift: for $d \ge 2$, every fixed point $F(p) = p$ in $\mathbb{CP}^n$ lifts
to a nonzero fixed point $\widetilde{F}(v) = v$ in $\mathbb{C}^{n+1}$. -/
theorem exists_affineLift_fixed_of_fixed (F : ProjectivePolyEndo n d) (hd : 2 ≤ d)
    {p : ComplexProjectiveSpace n} (hFp : F p = p) :
    ∃ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv ∧ F.affineLift v = v := by
  let w := (projectivizationPiHomeomorph n p).rep
  have hw : w ≠ 0 := (projectivizationPiHomeomorph n p).rep_ne_zero
  have hp := (projectivizationPiHomeomorph n p).mk_rep.symm
  have hwF : F.affineLift w ≠ 0 := F.affineLift_ne_zero.mpr hw
  have hmk : Projectivization.mk ℂ (F.affineLift w) hwF = Projectivization.mk ℂ w hw := by
    rw [← F.toProjectivizationMap_mk hw, ← hp, ← F.projectivizationPiHomeomorph_apply, hFp]
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ (F.affineLift w) w hwF hw).mp hmk
  let c : ℂ := u; have hc : c ≠ 0 := Units.ne_zero u
  have hFw : F.affineLift w = c • w := by simpa [c, Units.smul_def] using hu.symm
  let t : ℂ := cpowRoot (d - 1) c⁻¹
  have ht : t ≠ 0 := cpowRoot_ne_zero (d - 1) c⁻¹
  have ht_pow : t ^ (d - 1) = c⁻¹ := cpowRoot_pow (by omega) (inv_ne_zero hc)
  have ht_eq : t ^ d * c = t := by
    rw [(Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, pow_succ, ht_pow, mul_right_comm,
      inv_mul_cancel₀ hc, one_mul]
  exact ⟨t • w, smul_ne_zero ht hw, hp.trans <| (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨t⁻¹, inv_smul_smul₀ ht w⟩, by rw [F.affineLift_smul, hFw, smul_smul, ht_eq]⟩

/-- Projective fixed-point eigenvalues embed into affine lift eigenvalues: if $v \ne 0$ represents
$p$ and $\widetilde{F}(v) = v$, every `F.HasPeriodicEigenvalue 1 p μ` is an eigenvalue of
$D\widetilde{F}_v$. -/
theorem hasEigenvalue_affineLift_of_hasPeriodicEigenvalue_one (F : ProjectivePolyEndo n d)
    {p : ComplexProjectiveSpace n} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hp : projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv)
    (hFv : F.affineLift v = v) {μ : ℂ} (hμ : F.HasPeriodicEigenvalue 1 p μ) :
    Module.End.HasEigenvalue ((fderiv ℂ F.affineLift v).toLinearMap) μ := by
  by_cases hμd : μ = (d : ℂ)
  -- Step 1: When `μ = d`, Euler's radial identity exhibits `v` directly as an eigenvector.
  · subst hμd; refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by simpa [hFv] using F.fderiv_affineLift_self v, hv⟩
  -- Step 2: When `μ ≠ d`, transport a chart eigenvector `u` at `p ∈ U_k` to `U = c • E_k u`.
  · obtain ⟨k, hvk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    have hp_open : p ∈ affineOpen k := by
      rwa [← projectivizationPiHomeomorph_mem_affineOpen_iff, hp,
        Projectivization.mk_mem_affineOpen_iff]
    obtain ⟨_, _, hμ_chart⟩ := (F.hasPeriodicEigenvalue_iff_chart hp_open μ).mp hμ
    rw [F.chartDeriv_iterate_one] at hμ_chart; obtain ⟨u, hu⟩ := hμ_chart.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hu
    let x := affineChart k p; let w := Fin.insertNth (α := fun _ ↦ ℂ) k 1 x; let c := v k
    have hv_eq : v = c • w := rep_eq_smul_insertNth hv hp hvk; let W := F.affineLift w
    have hcdW : (c ^ d) • W = v := by rw [← F.affineLift_smul, ← hv_eq, hFv]
    have hWk_mul : c ^ d * W k = c := by simpa [c] using congrFun hcdW k
    have hWk : W k ≠ 0 := fun h0 ↦ hvk (by simpa [c, h0] using hWk_mul.symm)
    let U : Fin (n + 1) → ℂ := c • insertZeroCLM k u
    let β : ℂ := fderiv ℂ F.affineLift w (insertZeroCLM k u) k / W k
    have hDF_U : fderiv ℂ F.affineLift v U = μ • U + β • v := by
      have hcov : fderiv ℂ F.affineLift v U =
          (c ^ d) • fderiv ℂ F.affineLift w (insertZeroCLM k u) := by
        simpa [U, hv_eq] using F.fderiv_affineLift_smul_apply_smul c w (insertZeroCLM k u)
      have hu_eig : F.chartDeriv k k x u = μ • u := hu.1
      rw [hcov, F.fderiv_affineLift_insertZeroCLM k k hWk u, hu_eig, map_smul, smul_add, smul_smul,
        hWk_mul, smul_comm c μ, ← smul_assoc, smul_comm (c ^ d) β, hcdW]
    -- Step 3: Add the radial correction `(β / (μ - d)) • v` and check it is nonzero.
    have hsub_ne : μ - (d : ℂ) ≠ 0 := sub_ne_zero.mpr hμd
    let γ : ℂ := β / (μ - (d : ℂ))
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := U + γ • v) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, fun hzero ↦ ?_⟩
    · change fderiv ℂ F.affineLift v (U + γ • v) = μ • (U + γ • v)
      rw [(fderiv ℂ F.affineLift v).map_add U (γ • v),
        (fderiv ℂ F.affineLift v).map_smul γ v, hDF_U, F.fderiv_affineLift_self v, hFv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hγ : β + γ * (d : ℂ) = μ * γ := by dsimp only [γ]; field_simp [hsub_ne]; ring
      linear_combination v i * hγ
    · have hk := congrFun hzero k
      simp only [U, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, insertZeroCLM_apply,
        Fin.insertNth_apply_same, mul_zero, zero_add] at hk
      rw [(mul_eq_zero.mp hk).resolve_right hvk, zero_smul, add_zero] at hzero
      exact hu.2 (insertZeroCLM_injective k
        (by rw [map_zero]; exact (smul_eq_zero.mp hzero).resolve_left hvk))

/-- Affine periodic-eigenvalue bridge: for $d \ge 2$, every period-$m$ eigenvalue lifts to a
nonzero vector $v$ representing $p$ with $\widetilde{F}^m(v) = v$ and eigenvalue $\mu$ of
$D(\widetilde{F}^m)_v$. -/
theorem exists_iterate_fixed_hasEigenvalue (F : ProjectivePolyEndo n d) (hd : 2 ≤ d)
    {m : ℕ} {p : ComplexProjectiveSpace n} {μ : ℂ} (hμ : F.HasPeriodicEigenvalue m p μ) :
    ∃ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      projectivizationPiHomeomorph n p = Projectivization.mk ℂ v hv ∧ F.affineLift^[m] v = v ∧
        Module.End.HasEigenvalue ((fderiv ℂ (F.affineLift^[m]) v).toLinearMap) μ := by
  have hm : 1 ≤ m := hμ.1
  have hdm : 2 ≤ d ^ m :=
    le_trans (by simpa using hd : 2 ≤ d ^ 1) (Nat.pow_le_pow_right (by omega) hm)
  have hμ1 := (F.hasPeriodicEigenvalue_iterate_one_iff hm).mp hμ
  obtain ⟨v, hv, hp, hFv⟩ :=
    (F.iterate m).exists_affineLift_fixed_of_fixed hdm (by simpa using hμ1.2.1)
  have heig := (F.iterate m).hasEigenvalue_affineLift_of_hasPeriodicEigenvalue_one hv hp hFv hμ1
  rw [F.affineLift_iterate m] at hFv heig; exact ⟨v, hv, hp, hFv, heig⟩

end ChartsAndBridge
end ProjectivePolyEndo

/-! ### 3. Periodic-eigenvalue conjecture and coordinate-power witness -/

/-- The periodic-eigenvalue conjecture for post-critically algebraic endomorphisms of
$\mathbb{CP}^n$ (V. T. Le, *Dynamique des endomorphismes post-critiquement algébriques*, PhD
thesis, Université de Toulouse, 2020; *Conform. Geom. Dyn.* 26 (2022), 95–118): for $n \ge 2$,
$d \ge 2$, and post-critically algebraic $F \in \mathrm{End}_d(\mathbb{CP}^n)$, every periodic
eigenvalue $\mu$ of $F$ satisfies $\mu = 0$ or $\lVert \mu \rVert > 1$. -/
@[expose] def PostcriticallyAlgebraicPeriodicEigenvalueConjecture : Prop :=
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d → ∀ (F : ProjectivePolyEndo n d), F.IsPostcriticallyAlgebraic →
    ∀ (m : ℕ) (p : ComplexProjectiveSpace n) (μ : ℂ),
      F.HasPeriodicEigenvalue m p μ → μ = 0 ∨ 1 < ‖μ‖

/-- Definitional unfolding of `PostcriticallyAlgebraicPeriodicEigenvalueConjecture`. -/
theorem postcriticallyAlgebraicPeriodicEigenvalueConjecture_def :
    PostcriticallyAlgebraicPeriodicEigenvalueConjecture =
      ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d → ∀ (F : ProjectivePolyEndo n d), F.IsPostcriticallyAlgebraic →
        ∀ (m : ℕ) (p : ComplexProjectiveSpace n) (μ : ℂ),
          F.HasPeriodicEigenvalue m p μ → μ = 0 ∨ 1 < ‖μ‖ := rfl

/-- Universal expansion/vanishing formulation of
`PostcriticallyAlgebraicPeriodicEigenvalueConjecture`. -/
@[grind =] theorem postcriticallyAlgebraicPeriodicEigenvalueConjecture_iff :
    PostcriticallyAlgebraicPeriodicEigenvalueConjecture ↔
      ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d → ∀ (F : ProjectivePolyEndo n d), F.IsPostcriticallyAlgebraic →
        ∀ (m : ℕ) (p : ComplexProjectiveSpace n) (μ : ℂ),
          F.HasPeriodicEigenvalue m p μ → μ = 0 ∨ 1 < ‖μ‖ := Iff.rfl

section PowerEndo

/-- The degree-$d$ coordinate-power endomorphism $[z_0 : \dots : z_n] \mapsto
[z_0^d : \dots : z_n^d]$ on $\mathbb{CP}^n$ for $d \ge 1$. -/
@[expose] def powerProjectiveEndo (n d : ℕ) [NeZero d] : ProjectivePolyEndo n d where
  poly i := MvPolynomial.X i ^ d
  isHomogeneous i := MvPolynomial.isHomogeneous_X_pow i d
  eq_zero_iff _ := by simp [funext_iff, pow_eq_zero_iff (NeZero.ne d)]

/-- The $i$-th defining coordinate polynomial of `powerProjectiveEndo n d` is `X i ^ d`. -/
@[simp, grind =] theorem powerProjectiveEndo_poly (n d : ℕ) [NeZero d] (i : Fin (n + 1)) :
    (powerProjectiveEndo n d).poly i = MvPolynomial.X i ^ d := rfl

/-- Evaluation of the affine lift of `powerProjectiveEndo n d` raises each coordinate to $d$. -/
theorem powerProjectiveEndo_affineLift_apply (n d : ℕ) [NeZero d]
    (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (powerProjectiveEndo n d).affineLift v i = (v i) ^ d := by
  simp [ProjectivePolyEndo.affineLift_apply]

private def coordProdPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∏ i : Fin (n + 1), MvPolynomial.X i

private lemma isHomogeneous_coordProdPoly (n : ℕ) :
    (coordProdPoly n).IsHomogeneous (n + 1) := by
  simpa [coordProdPoly] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin (n + 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X ℂ i)

private lemma powerProjectiveEndo_affineLift_iterate (n d : ℕ) [NeZero d] (m : ℕ) :
    (powerProjectiveEndo n d).affineLift^[m] = fun v i ↦ (v i) ^ (d ^ m) := by
  induction m with
  | zero => ext v i; simp
  | succ m ih =>
    ext v i
    rw [Function.iterate_succ_apply', ih, powerProjectiveEndo_affineLift_apply, ← pow_mul]; rfl

private lemma fderiv_powerProjectiveEndo_affineLift (n d : ℕ) [NeZero d]
    (v u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    fderiv ℂ (powerProjectiveEndo n d).affineLift v u i = (d : ℂ) * (v i) ^ (d - 1) * u i := by
  let proj_j (j : Fin (n + 1)) : (Fin (n + 1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) j
  have hpow : ∀ j : Fin (n + 1), HasFDerivAt
      (fun w : Fin (n + 1) → ℂ ↦ (powerProjectiveEndo n d).affineLift w j)
      (((ContinuousLinearMap.toSpanSingleton ℂ ((d : ℂ) * (v j) ^ (d - 1))).comp (proj_j j))) v :=
    fun j ↦ by
      rw [show (fun w : Fin (n + 1) → ℂ ↦ (powerProjectiveEndo n d).affineLift w j) =
        ((fun z : ℂ ↦ z ^ d) ∘ proj_j j) from
          funext fun w ↦ powerProjectiveEndo_affineLift_apply n d w j]
      exact (hasDerivAt_pow d (v j)).hasFDerivAt.comp v (proj_j j).hasFDerivAt
  rw [(hasFDerivAt_pi.mpr hpow).fderiv]; simp [proj_j, mul_comm]

private lemma not_bijective_fderiv_powerProjectiveEndo_iff {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (v : Fin (n + 1) → ℂ) :
    ¬ Function.Bijective (fderiv ℂ (powerProjectiveEndo n d).affineLift v) ↔ ∃ i, v i = 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1_ne : d - 1 ≠ 0 := by omega
  rw [ProjectivePolyEndo.bijective_clm_iff_injective]; constructor
  · intro hnot; by_contra! hall
    refine hnot fun u₁ u₂ hu ↦ funext fun i ↦ ?_
    have hi := congrFun hu i
    rw [fderiv_powerProjectiveEndo_affineLift, fderiv_powerProjectiveEndo_affineLift] at hi
    exact mul_left_cancel₀ (mul_ne_zero hd_ne (pow_ne_zero (d - 1) (hall i))) hi
  · rintro ⟨i, hvi⟩ hinj
    have hbasis : fderiv ℂ (powerProjectiveEndo n d).affineLift v (Pi.single i 1) = 0 := by
      ext j; rw [fderiv_powerProjectiveEndo_affineLift]
      by_cases hij : j = i
      · subst hij; simp [hvi, zero_pow hd1_ne]
      · simp [Pi.single_eq_of_ne hij]
    exact Pi.single_ne_zero_iff.mpr one_ne_zero (hinj (by simpa using hbasis))

private lemma postCriticalSet_powerProjectiveEndo_image (n d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    projectivizationPiHomeomorph n '' (powerProjectiveEndo n d).postCriticalSet =
      (coordProdPoly n).projectiveZeroSet ℂ := by
  ext q; refine Projectivization.ind (fun v hv ↦ ?_) q
  rw [(isHomogeneous_coordProdPoly n).mem_projectiveZeroSet_mk_iff hv,
    show MvPolynomial.aeval v (coordProdPoly n) = ∏ i : Fin (n + 1), v i by simp [coordProdPoly],
    Finset.prod_eq_zero_iff]
  simp only [Set.mem_image, Finset.mem_univ, true_and]; constructor
  -- Step 1: Forward critical iterates preserve vanishing of at least one coordinate.
  · rintro ⟨p, hp_pc, hp_eq⟩
    have hv_mem :=
      (powerProjectiveEndo n d).mem_postCriticalSet_iff_affineLift.mp hp_pc v hv hp_eq
    obtain ⟨j, _, w, hw_crit, hwv⟩ := by
      simpa only [Set.mem_iUnion, Set.mem_image, mem_ofPred_eq, exists_prop] using hv_mem
    obtain ⟨i, hwi⟩ := (not_bijective_fderiv_powerProjectiveEndo_iff hd w).mp hw_crit
    have hiter := congrFun hwv i
    simp only [powerProjectiveEndo_affineLift_iterate, hwi,
      zero_pow (pow_ne_zero j (NeZero.ne d))] at hiter; exact ⟨i, hiter.symm⟩
  -- Step 2: Construct a critical `d`-th-root preimage whenever a coordinate vanishes.
  · rintro ⟨i₀, hvi₀⟩
    refine ⟨(projectivizationPiHomeomorph n).symm (Projectivization.mk ℂ v hv), ?_,
      (projectivizationPiHomeomorph n).apply_symm_apply _⟩
    rw [(powerProjectiveEndo n d).mem_postCriticalSet_iff_affineLift]; intro v' hv' hp'
    have hmk : Projectivization.mk ℂ v hv = Projectivization.mk ℂ v' hv' := by
      rw [← hp', (projectivizationPiHomeomorph n).apply_symm_apply]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ v v' hv hv').mp hmk
    have hv'i₀ : v' i₀ = 0 := by
      have hi₀ := congrFun hc i₀; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hi₀
      exact (mul_eq_zero.mp (hi₀.trans hvi₀)).resolve_left c.ne_zero
    let w : Fin (n + 1) → ℂ := fun i ↦ if v' i = 0 then 0 else ProjectivePolyEndo.cpowRoot d (v' i)
    refine Set.mem_iUnion₂.mpr ⟨1, le_rfl, w, ?_, ?_⟩
    · change ¬ Function.Bijective (fderiv ℂ (powerProjectiveEndo n d).affineLift w)
      rw [not_bijective_fderiv_powerProjectiveEndo_iff hd w]; exact ⟨i₀, by simp [w, hv'i₀]⟩
    · ext i; rw [Function.iterate_one, powerProjectiveEndo_affineLift_apply]
      by_cases h0 : v' i = 0
      · simp [w, h0, zero_pow (NeZero.ne d)]
      · simp [w, h0, ProjectivePolyEndo.cpowRoot_pow (NeZero.ne d) h0]

/-- For $d \ge 2$, `powerProjectiveEndo n d` is post-critically algebraic, with post-critical
hypersurface $X_0 \cdots X_n = 0$. -/
theorem isPostcriticallyAlgebraic_powerProjectiveEndo (n d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    (powerProjectiveEndo n d).IsPostcriticallyAlgebraic := by
  rw [ProjectivePolyEndo.isPostcriticallyAlgebraic_iff, isProjectiveHypersurface_iff]
  have hH_ne : coordProdPoly n ≠ 0 := fun h0 ↦ by
    have hev : MvPolynomial.eval (fun _ ↦ (1 : ℂ)) (coordProdPoly n) = 0 := by rw [h0, map_zero]
    simp [coordProdPoly] at hev
  exact ⟨n + 1, coordProdPoly n, by omega, hH_ne, isHomogeneous_coordProdPoly n,
    postCriticalSet_powerProjectiveEndo_image n d hd⟩

/-- For $n \ge 1$ and $d \ge 2$, the post-critical set of `powerProjectiveEndo n d` is
nonempty. -/
theorem postCriticalSet_powerProjectiveEndo_nonempty {n d : ℕ} [NeZero d]
    (hn : 1 ≤ n) (hd : 2 ≤ d) : (powerProjectiveEndo n d).postCriticalSet.Nonempty := by
  have hv : (Pi.single 0 1 : Fin (n + 1) → ℂ) ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hmemH : Projectivization.mk ℂ (Pi.single 0 1) hv ∈
      (coordProdPoly n).projectiveZeroSet ℂ := by
    rw [(isHomogeneous_coordProdPoly n).mem_projectiveZeroSet_mk_iff hv,
      show MvPolynomial.aeval (Pi.single 0 (1 : ℂ)) (coordProdPoly n) =
        ∏ i : Fin (n + 1), (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i by simp [coordProdPoly],
      Finset.prod_eq_zero_iff]
    exact ⟨⟨1, by omega⟩, Finset.mem_univ _,
      Pi.single_eq_of_ne (fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)) 1⟩
  rw [← postCriticalSet_powerProjectiveEndo_image n d hd] at hmemH
  obtain ⟨p, hp, _⟩ := hmemH; exact ⟨p, hp⟩

/-- Every periodic eigenvalue $\mu$ of `powerProjectiveEndo n d` ($d \ge 2$) unconditionally
satisfies $\mu = 0$ or $\lVert \mu \rVert > 1$. -/
theorem eq_zero_or_one_lt_norm_of_powerProjectiveEndo (n d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {m : ℕ} {p : ComplexProjectiveSpace n} {μ : ℂ}
    (hμ : (powerProjectiveEndo n d).HasPeriodicEigenvalue m p μ) : μ = 0 ∨ 1 < ‖μ‖ := by
  -- Step 1: Lift the periodic eigenvalue to an affine fixed point and diagonalize coordinatewise.
  obtain ⟨v, _, _, hFv, heig⟩ :=
    (powerProjectiveEndo n d).exists_iterate_fixed_hasEigenvalue hd hμ
  let D := d ^ m
  have hD : 2 ≤ D :=
    le_trans (by simpa using hd : 2 ≤ d ^ 1) (Nat.pow_le_pow_right (by omega) hμ.1)
  have hlift_eq : (powerProjectiveEndo n d).affineLift^[m] =
      (powerProjectiveEndo n D).affineLift := by
    rw [powerProjectiveEndo_affineLift_iterate]; ext w i
    exact (powerProjectiveEndo_affineLift_apply n D w i).symm
  rw [hlift_eq] at hFv heig; obtain ⟨u, hu⟩ := heig.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hu
  obtain ⟨i, hui⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu.2
  have hu_coord : (D : ℂ) * (v i) ^ (D - 1) * u i = μ * u i := by
    simpa [fderiv_powerProjectiveEndo_affineLift] using congrFun hu.1 i
  have hμ_eq : μ = (D : ℂ) * (v i) ^ (D - 1) := mul_right_cancel₀ hui hu_coord.symm
  -- Step 2: Separate `v i = 0` (`μ = 0`) from `v i ≠ 0` (`‖v i‖ = 1` and `‖μ‖ = D ≥ 2`).
  by_cases hvi : v i = 0
  · left; simp [hμ_eq, hvi, zero_pow (by omega : D - 1 ≠ 0)]
  · right
    have hvi_pow : (v i) ^ D = v i := by
      have hi := congrFun hFv i; rwa [powerProjectiveEndo_affineLift_apply] at hi
    have hnorm_pow : ‖v i‖ ^ (D - 1) = 1 := by
      have hnorm : ‖v i‖ ^ D = ‖v i‖ := by simpa [norm_pow] using congrArg norm hvi_pow
      rw [(Nat.sub_add_cancel (by omega : 1 ≤ D)).symm, pow_succ] at hnorm
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hvi) (by simpa using hnorm)
    rw [hμ_eq, norm_mul, norm_pow, hnorm_pow, mul_one, Complex.norm_natCast]; exact_mod_cast hD

end PowerEndo
end PaperLib.Dynamics
