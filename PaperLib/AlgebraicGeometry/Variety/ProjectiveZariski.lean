/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Classical Projective Zariski Topology, Nullstellensatz, and Binomial Irreducibility

Built directly on `Projectivization.affineCone`, `Projectivization.projZariskiClosure`,
`Projectivization.projDim`, `Projectivization.zeroLocus`, `MvPolynomial.hypersurfaceLocus`, and
`AlgebraicGeometry.affineZariskiTopology`, this module defines the projective vanishing ideal
`Projectivization.projVanishingIdeal` and the non-instance classical projective Zariski topology
`Projectivization.projZariskiTopology` on `ℙ K (ι → K)`, proves the homogeneous projective
Nullstellensatz, characterizes irreducible projective hypersurfaces algebraically and via
`Projectivization.projDim`, and establishes an exact irreducibility criterion for homogeneous
binomials.

## Main declarations

* **Projective vanishing ideal and cone–locus identities**: `Projectivization.projVanishingIdeal`,
  `projVanishingIdeal_def`, `mem_projVanishingIdeal_iff`, `projVanishingIdeal_anti_mono`,
  `projVanishingIdeal_projZariskiClosure`, `projVanishingIdeal_union`, `projVanishingIdeal_iUnion`,
  `projVanishingIdeal_empty`, `projVanishingIdeal_univ`,
  `homogeneousComponent_mem_projVanishingIdeal`, `affineCone_zeroLocus_of_isHomogeneous`,
  `affineCone_hypersurfaceLocus`, `projZariskiClosure_zeroLocus`,
  `projZariskiClosure_hypersurfaceLocus`, `projZariskiClosure_union`,
  `projZariskiClosure_biUnion_finset`, `projZariskiClosure_univ`, `projZariskiClosure_singleton`.
* **Classical projective Zariski topology and irreducibility**:
  `Projectivization.projZariskiTopology`, `isClosed_projZariski_iff`,
  `isClosed_projZariski_iff_isClosed_affineCone`, `isClosed_projZariski_zeroLocus`,
  `isClosed_projZariski_hypersurfaceLocus`, `isClosed_projZariski_singleton`,
  `isClosed_projZariski_projZariskiClosure`, `closure_projZariski_eq_projZariskiClosure`,
  `isClosed_projZariski_image_map_linearEquiv`,
  `isIrreducible_projZariski_iff_isPrime_projVanishingIdeal`,
  `isIrreducible_projZariski_iff_isIrreducible_affineCone`, `isIrreducible_projZariski_closure`,
  `isIrreducible_projZariski_image_map_linearEquiv`,
  `exists_subset_of_isIrreducible_projZariski_subset_biUnion`.
* **Projective Nullstellensatz and hypersurfaces**:
  `Projectivization.projVanishingIdeal_zeroLocus_eq_radical`,
  `projVanishingIdeal_hypersurfaceLocus_eq_span`, `hypersurfaceLocus_nonempty_of_isHomogeneous`,
  `isIrreducible_projZariski_hypersurfaceLocus`, `hypersurfaceLocus_subset_iff_dvd`,
  `hypersurfaceLocus_eq_iff_exists_C_mul`, `IsProjectiveHypersurface`, `IsIrreducibleHypersurface`,
  `isIrreducibleHypersurface_of_isProjectiveHypersurface_of_isIrreducible`,
  `eq_of_isIrreducibleHypersurface_subset_of_isIrreducible`,
  `isIrreducibleHypersurface_iff_projDim`.
* **Homogeneous binomial irreducibility**: `MvPolynomial.irreducible_monomial_sub_monomial`,
  `MvPolynomial.disjoint_and_gcd_eq_one_of_irreducible_monomial_sub_monomial`,
  `MvPolynomial.irreducible_monomial_sub_monomial_iff`.
* **Complex witnesses on `Fin 3`**: `Projectivization.isIrreducibleHypersurface_line_complex`,
  `MvPolynomial.not_irreducible_x0_sq_sub_x1_sq_complex`,
  `Projectivization.isIrreducibleHypersurface_quadric_binomial_complex`.

## References

* Cristiano Bocci, Enrico Carlini, *Hadamard products of hypersurfaces*, arXiv:2109.09548 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Part 1: Projective vanishing ideal, homogeneity, and cone–locus identities -/

section VanishingIdeal

variable {K ι : Type*} [Field K]

variable (K) in
/-- The projective vanishing ideal `I_+(X) = I(C(X))` of `X ⊆ ℙ K (ι → K)`. -/
noncomputable def projVanishingIdeal (X : Set (ℙ K (ι → K))) : Ideal (MvPolynomial ι K) :=
  MvPolynomial.vanishingIdeal K (affineCone X)

/-- Definitional unfolding of `Projectivization.projVanishingIdeal`. -/
theorem projVanishingIdeal_def (X : Set (ℙ K (ι → K))) :
    projVanishingIdeal K X = MvPolynomial.vanishingIdeal K (affineCone X) := rfl

/-- Membership characterization for `Projectivization.projVanishingIdeal`. -/
@[simp, grind =]
theorem mem_projVanishingIdeal_iff {X : Set (ℙ K (ι → K))} {f : MvPolynomial ι K} :
    f ∈ projVanishingIdeal K X ↔ ∀ v ∈ affineCone X, MvPolynomial.eval v f = 0 := by
  rw [projVanishingIdeal_def, MvPolynomial.mem_vanishingIdeal_iff]
  simp_rw [MvPolynomial.aeval_eq_eval]

private lemma affineCone_union (X Y : Set (ℙ K (ι → K))) :
    affineCone (X ∪ Y) = affineCone X ∪ affineCone Y := by
  ext v; by_cases hv : v = 0 <;> simp [hv, mem_affineCone_iff_mk_mem]

private lemma affineCone_iUnion {κ : Sort*} [Nonempty κ] (X : κ → Set (ℙ K (ι → K))) :
    affineCone (⋃ i, X i) = ⋃ i, affineCone (X i) := by
  ext v; by_cases hv : v = 0
  · obtain ⟨i₀⟩ := ‹Nonempty κ›; subst hv
    simp only [zero_mem_affineCone, mem_iUnion, true_iff]; exact ⟨i₀, trivial⟩
  · simp [mem_affineCone_iff_mk_mem hv]

private lemma affineCone_univ : affineCone (Set.univ : Set (ℙ K (ι → K))) = Set.univ := by
  ext v; by_cases hv : v = 0 <;> simp [hv, mem_affineCone_iff_mk_mem]

/-- `projVanishingIdeal` is order-reversing in `X`. -/
theorem projVanishingIdeal_anti_mono {X Y : Set (ℙ K (ι → K))} (hXY : X ⊆ Y) :
    projVanishingIdeal K Y ≤ projVanishingIdeal K X :=
  MvPolynomial.vanishingIdeal_anti_mono (affineCone_mono hXY)

/-- A subset and its projective Zariski closure share the same projective vanishing ideal. -/
@[simp] theorem projVanishingIdeal_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    projVanishingIdeal K (projZariskiClosure X) = projVanishingIdeal K X :=
  vanishingIdeal_affineCone_projZariskiClosure X

/-- The projective vanishing ideal of a binary union is the intersection of vanishing ideals. -/
theorem projVanishingIdeal_union (X Y : Set (ℙ K (ι → K))) :
    projVanishingIdeal K (X ∪ Y) = projVanishingIdeal K X ⊓ projVanishingIdeal K Y := by
  rw [projVanishingIdeal_def, affineCone_union, MvPolynomial.vanishingIdeal_union]; rfl

/-- For nonempty `κ`, `projVanishingIdeal` turns an indexed union into an infimum of ideals. -/
theorem projVanishingIdeal_iUnion {κ : Sort*} [Nonempty κ] (X : κ → Set (ℙ K (ι → K))) :
    projVanishingIdeal K (⋃ i, X i) = ⨅ i, projVanishingIdeal K (X i) := by
  rw [projVanishingIdeal_def, affineCone_iUnion, MvPolynomial.vanishingIdeal_iUnion]; rfl

/-- The projective vanishing ideal of `∅` is the irrelevant ideal generated by all variables. -/
theorem projVanishingIdeal_empty :
    projVanishingIdeal K (∅ : Set (ℙ K (ι → K))) = Ideal.span (Set.range MvPolynomial.X) := by
  change _ = MvPolynomial.idealOfVars ι K
  ext f
  rw [← pow_one (MvPolynomial.idealOfVars ι K), MvPolynomial.mem_pow_idealOfVars_iff']
  simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, Finsupp.degree_eq_zero_iff]

/-- Over an infinite field `K`, only `0` vanishes on all of `ℙ K (ι → K)`. -/
@[simp] theorem projVanishingIdeal_univ [Infinite K] :
    projVanishingIdeal K (Set.univ : Set (ℙ K (ι → K))) = ⊥ := by
  rw [projVanishingIdeal_def, affineCone_univ, MvPolynomial.vanishingIdeal_univ]

/-- Over an infinite field `K`, every homogeneous component of `f ∈ projVanishingIdeal K X` lies
in `projVanishingIdeal K X`. -/
theorem homogeneousComponent_mem_projVanishingIdeal [Infinite K] {X : Set (ℙ K (ι → K))}
    {f : MvPolynomial ι K} (hf : f ∈ projVanishingIdeal K X) (d : ℕ) :
    MvPolynomial.homogeneousComponent d f ∈ projVanishingIdeal K X := by
  rw [mem_projVanishingIdeal_iff] at hf ⊢; intro v hv
  by_cases hd : d ≤ f.totalDegree
  · let P : Polynomial K := ∑ k ∈ Finset.range (f.totalDegree + 1),
      Polynomial.monomial k (MvPolynomial.eval v (MvPolynomial.homogeneousComponent k f))
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
      Set.infinite_univ.mono fun t _ ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, show P.eval t = MvPolynomial.eval (t • v) f by
          conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
          rw [map_sum, show P.eval t = Polynomial.evalRingHom t P from rfl, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
            (MvPolynomial.homogeneousComponent_isHomogeneous k f).eval_smul, mul_comm]]
        exact hf _ (smul_mem_affineCone t hv)
    have hcoeff : P.coeff d = MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) := by
      classical
      rw [show P.coeff d = Polynomial.lcoeff K d P from rfl, map_sum, Finset.sum_eq_single d]
      · simp
      · intro b _ hbd
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, ite_eq_right hbd.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).elim
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  · rw [MvPolynomial.homogeneousComponent_eq_zero d f (Nat.lt_of_not_ge hd), map_zero]

/-- For a positive-degree homogeneous family `p`, `affineCone (zeroLocus p)` equals the affine
zero locus of `Ideal.span (Set.range p)`. -/
theorem affineCone_zeroLocus_of_isHomogeneous {κ : Type*} {p : κ → MvPolynomial ι K}
    {d : κ → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k)) (hd : ∀ k, 1 ≤ d k) :
    affineCone (zeroLocus p) = MvPolynomial.zeroLocus K (Ideal.span (Set.range p)) := by
  ext v; rw [MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, MvPolynomial.aeval_eq_eval]
  by_cases hv : v = 0
  · subst hv; simp only [zero_mem_affineCone, true_iff, MvPolynomial.eval_zero]
    exact fun k ↦ (hp k).constantCoeff_eq_zero (by have := hd k; omega)
  · rw [mem_affineCone_iff_mk_mem hv, mk_mem_zeroLocus_iff hp]

/-- For `f.IsHomogeneous d` with `1 ≤ d`, `affineCone f.hypersurfaceLocus` equals the affine zero
locus of `Ideal.span {f}`. -/
theorem affineCone_hypersurfaceLocus {d : ℕ} {f : MvPolynomial ι K}
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d) :
    affineCone f.hypersurfaceLocus = MvPolynomial.zeroLocus K (Ideal.span {f}) := by
  rw [MvPolynomial.hypersurfaceLocus_def,
    affineCone_zeroLocus_of_isHomogeneous (d := fun _ : Unit ↦ d) (fun _ ↦ hf) (fun _ ↦ hd)]
  simp

/-- Every projective zero locus `zeroLocus p` of an arbitrary family `p` is closed under
`projZariskiClosure`. -/
@[simp]
theorem projZariskiClosure_zeroLocus {κ : Type*} (p : κ → MvPolynomial ι K) :
    projZariskiClosure (zeroLocus p) = zeroLocus p := by
  refine subset_antisymm ?_ (subset_projZariskiClosure _)
  by_cases hemp : zeroLocus p = ∅
  · rw [hemp, projZariskiClosure_empty]
  · obtain ⟨L₀, hL₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
    have hzero (k : κ) : MvPolynomial.eval (0 : ι → K) (p k) = 0 :=
      mem_zeroLocus_iff.mp hL₀ k 0 (Submodule.zero_mem _)
    intro L hL
    rw [← L.mk_rep, mk_mem_projZariskiClosure_iff L.rep_ne_zero] at hL
    rw [← L.mk_rep, mk_mem_zeroLocus_iff_forall_smul]; intro k c
    let q : MvPolynomial ι K :=
      MvPolynomial.aeval (fun i ↦ MvPolynomial.C c * MvPolynomial.X i) (p k)
    have hq_eval (v : ι → K) : MvPolynomial.eval v q = MvPolynomial.eval (c • v) (p k) := by
      have h := AlgHom.congr_fun
        (MvPolynomial.comp_aeval (fun i : ι ↦ MvPolynomial.C c * MvPolynomial.X i)
          (MvPolynomial.aeval v)) (p k)
      simpa [q, AlgHom.comp_apply, MvPolynomial.aeval_eq_eval, Pi.smul_def, smul_eq_mul] using h
    have hq_mem : ∀ v ∈ affineCone (zeroLocus p), MvPolynomial.aeval v q = 0 := fun v hv ↦ by
      rw [MvPolynomial.aeval_eq_eval, hq_eval]
      by_cases hv0 : v = 0
      · subst hv0; simpa using hzero k
      · exact (mk_mem_zeroLocus_iff_forall_smul v hv0).mp
          ((mem_affineCone_iff_mk_mem hv0).mp hv) k c
    have hrep := MvPolynomial.mem_zariskiClosure_iff.mp hL q hq_mem
    rwa [MvPolynomial.aeval_eq_eval, hq_eval] at hrep

/-- Every hypersurface locus `f.hypersurfaceLocus` is closed under `projZariskiClosure`. -/
@[simp]
theorem projZariskiClosure_hypersurfaceLocus (f : MvPolynomial ι K) :
    projZariskiClosure f.hypersurfaceLocus = f.hypersurfaceLocus := by
  rw [MvPolynomial.hypersurfaceLocus_def]; exact projZariskiClosure_zeroLocus _

/-- `projZariskiClosure` distributes over binary unions. -/
theorem projZariskiClosure_union (X Y : Set (ℙ K (ι → K))) :
    projZariskiClosure (X ∪ Y) = projZariskiClosure X ∪ projZariskiClosure Y :=
  affineCone_injective <| by
    rw [affineCone_projZariskiClosure, affineCone_union, affineCone_union,
      affineCone_projZariskiClosure, affineCone_projZariskiClosure,
      MvPolynomial.zariskiClosure_union]

/-- `projZariskiClosure` distributes over finite unions indexed by a `Finset`. -/
theorem projZariskiClosure_biUnion_finset {α : Type*} (s : Finset α)
    (X : α → Set (ℙ K (ι → K))) :
    projZariskiClosure (⋃ a ∈ s, X a) = ⋃ a ∈ s, projZariskiClosure (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, projZariskiClosure_union, ih]

/-- The whole projective space is closed under `projZariskiClosure`. -/
@[simp]
theorem projZariskiClosure_univ :
    projZariskiClosure (Set.univ : Set (ℙ K (ι → K))) = Set.univ :=
  Set.eq_univ_of_subset (subset_projZariskiClosure _) rfl

/-- Every singleton `{x}` in `ℙ K (ι → K)` is closed under `projZariskiClosure`. -/
@[simp]
theorem projZariskiClosure_singleton (x : ℙ K (ι → K)) :
    projZariskiClosure ({x} : Set (ℙ K (ι → K))) = {x} := by
  refine subset_antisymm ?_ (subset_projZariskiClosure _)
  intro y hy
  rw [← y.mk_rep, mk_mem_projZariskiClosure_iff y.rep_ne_zero] at hy
  rw [Set.mem_singleton_iff]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp x.rep_ne_zero; simp only [Pi.zero_apply] at hi₀
  have hrel (j : ι) : x.rep i₀ * y.rep j = x.rep j * y.rep i₀ := by
    let L : MvPolynomial ι K :=
      MvPolynomial.C (x.rep i₀) * MvPolynomial.X j - MvPolynomial.C (x.rep j) * MvPolynomial.X i₀
    have hL_mem : ∀ v ∈ affineCone ({x} : Set (ℙ K (ι → K))), MvPolynomial.aeval v L = 0 := by
      intro v hv; rw [MvPolynomial.aeval_eq_eval]
      by_cases hv0 : v = 0
      · subst hv0; simp [L]
      · have hmk : mk K v hv0 = x :=
          Set.mem_singleton_iff.mp ((mem_affineCone_iff_mk_mem hv0).mp hv)
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (hmk.trans x.mk_rep.symm)
        have hcj : v j = c * x.rep j := by simpa using congrFun hc.symm j
        have hci : v i₀ = c * x.rep i₀ := by simpa using congrFun hc.symm i₀
        simp only [L, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hcj, hci]; ring
    have heval := MvPolynomial.mem_zariskiClosure_iff.mp hy L hL_mem
    rw [MvPolynomial.aeval_eq_eval] at heval; simpa [L, sub_eq_zero] using heval
  rw [← y.mk_rep, ← x.mk_rep, mk_eq_mk_iff']
  refine ⟨y.rep i₀ * (x.rep i₀)⁻¹, funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    y.rep i₀ * (x.rep i₀)⁻¹ * x.rep j = (x.rep j * y.rep i₀) * (x.rep i₀)⁻¹ := by ring
    _ = (x.rep i₀ * y.rep j) * (x.rep i₀)⁻¹ := by rw [← hrel j]
    _ = y.rep j := by field_simp [hi₀]

end VanishingIdeal

/-! ### Part 2: Classical projective Zariski topology and irreducibility -/

section ProjectiveZariskiTopology

variable (K ι : Type*) [Field K]

/-- The classical projective Zariski topology on `ℙ K (ι → K)`, whose closed sets are the fixed
points of `projZariskiClosure`. Intentionally non-instance so it never collides with Euclidean or
quotient topologies on `ℙ ℝ` or `ℙ ℂ`. -/
@[instance_reducible]
def projZariskiTopology : TopologicalSpace (ℙ K (ι → K)) :=
  TopologicalSpace.ofClosed
    {S : Set (ℙ K (ι → K)) | projZariskiClosure S = S}
    projZariskiClosure_empty
    (fun A hA ↦ by
      simp only [Set.mem_ofPred_eq] at hA ⊢
      exact subset_antisymm
        (fun x hx S hSA ↦ (hA hSA) ▸ projZariskiClosure_mono (sInter_subset_of_mem hSA) hx)
        (subset_projZariskiClosure _))
    (fun S hS T hT ↦ by
      simp only [Set.mem_ofPred_eq] at hS hT ⊢; rw [projZariskiClosure_union, hS, hT])

end ProjectiveZariskiTopology

section ProjectiveZariskiAPI

variable {K ι : Type*} [Field K]

/-- A subset of `ℙ K (ι → K)` is closed in `projZariskiTopology K ι` iff it equals its projective
Zariski closure. -/
@[simp]
theorem isClosed_projZariski_iff {S : Set (ℙ K (ι → K))} :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) S ↔ projZariskiClosure S = S := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈ {T : Set (ℙ K (ι → K)) | projZariskiClosure T = T} ↔ _
  rw [compl_compl]; rfl

/-- A subset of `ℙ K (ι → K)` is closed in `projZariskiTopology K ι` iff its affine cone is closed
in `AlgebraicGeometry.affineZariskiTopology K ι`. -/
theorem isClosed_projZariski_iff_isClosed_affineCone {S : Set (ℙ K (ι → K))} :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) S ↔
      @IsClosed (ι → K) (AlgebraicGeometry.affineZariskiTopology K ι) (affineCone S) := by
  rw [isClosed_projZariski_iff, AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure,
    ← affineCone_projZariskiClosure]
  exact ⟨fun h ↦ congrArg affineCone h, fun h ↦ affineCone_injective h⟩

/-- Every projective zero locus `zeroLocus p` is closed in `projZariskiTopology K ι`. -/
theorem isClosed_projZariski_zeroLocus {κ : Type*} (p : κ → MvPolynomial ι K) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (zeroLocus p) :=
  isClosed_projZariski_iff.2 (projZariskiClosure_zeroLocus p)

/-- Every hypersurface locus `f.hypersurfaceLocus` is closed in `projZariskiTopology K ι`. -/
theorem isClosed_projZariski_hypersurfaceLocus (f : MvPolynomial ι K) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) f.hypersurfaceLocus :=
  isClosed_projZariski_iff.2 (projZariskiClosure_hypersurfaceLocus f)

/-- Every singleton `{x}` is closed in `projZariskiTopology K ι`. -/
theorem isClosed_projZariski_singleton (x : ℙ K (ι → K)) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) ({x} : Set (ℙ K (ι → K))) :=
  isClosed_projZariski_iff.2 (projZariskiClosure_singleton x)

/-- Every `projZariskiClosure X` is closed in `projZariskiTopology K ι`. -/
theorem isClosed_projZariski_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (projZariskiClosure X) :=
  isClosed_projZariski_iff.2 (projZariskiClosure_idem X)

/-- The topological closure in `projZariskiTopology K ι` agrees with `projZariskiClosure`. -/
@[simp]
theorem closure_projZariski_eq_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    @closure (ℙ K (ι → K)) (projZariskiTopology K ι) X = projZariskiClosure X := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  refine subset_antisymm
    (closure_minimal (subset_projZariskiClosure X) (isClosed_projZariski_projZariskiClosure X)) ?_
  exact (isClosed_projZariski_iff.1 (isClosed_closure (s := X))) ▸
    projZariskiClosure_mono subset_closure

/-- Over finitely many coordinates, linear equivalences preserve projective Zariski closedness. -/
theorem isClosed_projZariski_image_map_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    {X : Set (ℙ K (ι → K))} (hX : @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) X) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι)
      (Projectivization.map e.toLinearMap e.injective '' X) := by
  rw [isClosed_projZariski_iff] at hX ⊢; rw [projZariskiClosure_image_map_linearEquiv, hX]

private lemma exists_max_homogeneousComponent_notMem {I : Ideal (MvPolynomial ι K)}
    {f : MvPolynomial ι K} (hf : f ∉ I) :
    ∃ d : ℕ, d ≤ f.totalDegree ∧ MvPolynomial.homogeneousComponent d f ∉ I ∧
      ∀ a, d < a → MvPolynomial.homogeneousComponent a f ∈ I := by
  classical
  let S := (Finset.range (f.totalDegree + 1)).filter (MvPolynomial.homogeneousComponent · f ∉ I)
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf; rw [← MvPolynomial.sum_homogeneousComponent f]
    refine I.sum_mem fun d hd ↦ ?_; by_contra hmem
    have : d ∈ S := Finset.mem_filter.mpr ⟨hd, hmem⟩; simp [hemp] at this
  let d := S.max' hS_ne
  have hd_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  refine ⟨d, Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem.1), hd_mem.2, fun a ha ↦ ?_⟩
  by_cases hlt : a < f.totalDegree + 1
  · by_contra hmem
    exact (not_le_of_gt ha) (Finset.le_max' S a
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩))
  · rw [MvPolynomial.homogeneousComponent_eq_zero a f (by omega)]; exact I.zero_mem

private lemma homogeneousComponent_mul_of_max_notMem {I : Ideal (MvPolynomial ι K)}
    {f g : MvPolynomial ι K} {df dg : ℕ} (hdf : df ≤ f.totalDegree) (hdg : dg ≤ g.totalDegree)
    (hf_hi : ∀ a, df < a → MvPolynomial.homogeneousComponent a f ∈ I)
    (hg_hi : ∀ b, dg < b → MvPolynomial.homogeneousComponent b g ∈ I)
    (hprod : MvPolynomial.homogeneousComponent (df + dg) (f * g) ∈ I) :
    MvPolynomial.homogeneousComponent df f * MvPolynomial.homogeneousComponent dg g ∈ I := by
  classical
  let P := Finset.range (f.totalDegree + 1) ×ˢ Finset.range (g.totalDegree + 1)
  have hcomp : MvPolynomial.homogeneousComponent (df + dg) (f * g) =
      ∑ p ∈ P, if df + dg = p.1 + p.2 then
        MvPolynomial.homogeneousComponent p.1 f * MvPolynomial.homogeneousComponent p.2 g
      else 0 := by
    have hfg : f * g = ∑ p ∈ P,
        MvPolynomial.homogeneousComponent p.1 f * MvPolynomial.homogeneousComponent p.2 g := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f,
        ← MvPolynomial.sum_homogeneousComponent g]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_product' _ _ _).symm
    rw [hfg, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ MvPolynomial.homogeneousComponent_of_mem <|
      (MvPolynomial.homogeneousComponent_isHomogeneous p.1 f).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous p.2 g)
  have hpair : (df, dg) ∈ P :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hrest : ∑ p ∈ P.erase (df, dg), (if df + dg = p.1 + p.2 then
      MvPolynomial.homogeneousComponent p.1 f * MvPolynomial.homogeneousComponent p.2 g
    else 0) ∈ I := I.sum_mem fun ⟨a, b⟩ hp ↦ by
    have hne : (a, b) ≠ (df, dg) := Finset.ne_of_mem_erase hp
    split_ifs with hab
    · by_cases ha : df < a
      · exact I.mul_mem_right _ (hf_hi a ha)
      · have hb : dg < b := by
          have : a ≠ df ∨ b ≠ dg := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          omega
        exact I.mul_mem_left _ (hg_hi b hb)
    · exact I.zero_mem
  have hsub := I.sub_mem hprod hrest
  rw [hcomp, ← Finset.add_sum_erase _ _ hpair, ite_eq_left rfl, add_sub_cancel_right] at hsub
  exact hsub

/-- Over an infinite field `K`, a nonempty subset `X ⊆ ℙ K (ι → K)` is irreducible in
`projZariskiTopology K ι` iff `projVanishingIdeal K X` is prime. -/
theorem isIrreducible_projZariski_iff_isPrime_projVanishingIdeal [Infinite K]
    {X : Set (ℙ K (ι → K))} (hX : X.Nonempty) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) X ↔
      (projVanishingIdeal K X).IsPrime := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  constructor
  · intro hirr; rw [Ideal.isPrime_iff]
    refine ⟨fun htop ↦ ?_, fun {f g} hfg ↦ ?_⟩
    · have h0 := (mem_projVanishingIdeal_iff.mp (htop ▸ Submodule.mem_top :
        (1 : MvPolynomial ι K) ∈ projVanishingIdeal K X)) 0 (zero_mem_affineCone X)
      simp at h0
    · by_contra hnot; rw [not_or] at hnot
      obtain ⟨df, hdf_le, hdf_not, hf_hi⟩ := exists_max_homogeneousComponent_notMem hnot.1
      obtain ⟨dg, hdg_le, hdg_not, hg_hi⟩ := exists_max_homogeneousComponent_notMem hnot.2
      have hmul_mem := homogeneousComponent_mul_of_max_notMem hdf_le hdg_le hf_hi hg_hi
        (homogeneousComponent_mem_projVanishingIdeal hfg (df + dg))
      have hdf_pos : 1 ≤ df := by
        by_contra h0; have hdf0 : df = 0 := by omega
        rw [hdf0, MvPolynomial.homogeneousComponent_zero] at hmul_mem hdf_not
        have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hdf_not (by simp [hc])
        have hmul' := (projVanishingIdeal K X).mul_mem_left (MvPolynomial.C (f.coeff 0)⁻¹) hmul_mem
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at hmul'
        exact hdg_not hmul'
      have hdg_pos : 1 ≤ dg := by
        by_contra h0; have hdg0 : dg = 0 := by omega
        rw [hdg0, MvPolynomial.homogeneousComponent_zero] at hmul_mem hdg_not
        have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hdg_not (by simp [hc])
        have hmul' := (projVanishingIdeal K X).mul_mem_right (MvPolynomial.C (g.coeff 0)⁻¹) hmul_mem
        rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one] at hmul'
        exact hdf_not hmul'
      have hmem_of_sub {d : ℕ} {h : MvPolynomial ι K} (hd1 : 1 ≤ d) (hh : h.IsHomogeneous d)
          (hsub : X ⊆ h.hypersurfaceLocus) : h ∈ projVanishingIdeal K X := by
        rw [mem_projVanishingIdeal_iff]; intro v hv
        by_cases hv0 : v = 0
        · subst hv0; rw [MvPolynomial.eval_zero]; exact hh.constantCoeff_eq_zero (by omega)
        · exact (MvPolynomial.mk_mem_hypersurfaceLocus_iff hh v hv0).mp
            (hsub ((mem_affineCone_iff_mk_mem hv0).mp hv))
      have hcov : X ⊆ (MvPolynomial.homogeneousComponent df f).hypersurfaceLocus ∪
          (MvPolynomial.homogeneousComponent dg g).hypersurfaceLocus := fun x hx ↦ by
        have heval := (mem_projVanishingIdeal_iff.mp hmul_mem) x.rep (rep_mem_affineCone_iff.mpr hx)
        rw [map_mul, mul_eq_zero] at heval
        exact heval.elim
          (fun h ↦ Or.inl ((MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep
            (MvPolynomial.homogeneousComponent_isHomogeneous df f) x).mpr h))
          (fun h ↦ Or.inr ((MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep
            (MvPolynomial.homogeneousComponent_isHomogeneous dg g) x).mpr h))
      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible)
          _ _ (isClosed_projZariski_hypersurfaceLocus _)
          (isClosed_projZariski_hypersurfaceLocus _) hcov with hsubf | hsubg
      · exact hdf_not (hmem_of_sub hdf_pos
          (MvPolynomial.homogeneousComponent_isHomogeneous df f) hsubf)
      · exact hdg_not (hmem_of_sub hdg_pos
          (MvPolynomial.homogeneousComponent_isHomogeneous dg g) hsubg)
  · intro hprime
    let _ : TopologicalSpace (ι → K) := AlgebraicGeometry.affineZariskiTopology K ι
    have hcone :=
      AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mpr hprime
    refine ⟨hX, isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hsub ↦ ?_⟩
    have hcone_sub : affineCone X ⊆ affineCone Z₁ ∪ affineCone Z₂ := by
      rw [← affineCone_union]; exact affineCone_mono hsub
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hcone.2)
        _ _ (isClosed_projZariski_iff_isClosed_affineCone.mp hZ₁)
        (isClosed_projZariski_iff_isClosed_affineCone.mp hZ₂) hcone_sub with h1 | h2
    · exact Or.inl fun x hx ↦ rep_mem_affineCone_iff.mp (h1 (rep_mem_affineCone_iff.mpr hx))
    · exact Or.inr fun x hx ↦ rep_mem_affineCone_iff.mp (h2 (rep_mem_affineCone_iff.mpr hx))

/-- Over an infinite field `K`, a nonempty `X ⊆ ℙ K (ι → K)` is irreducible in
`projZariskiTopology K ι` iff its affine cone is irreducible in
`AlgebraicGeometry.affineZariskiTopology K ι`. -/
theorem isIrreducible_projZariski_iff_isIrreducible_affineCone [Infinite K]
    {X : Set (ℙ K (ι → K))} (hX : X.Nonempty) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) X ↔
      @IsIrreducible (ι → K) (AlgebraicGeometry.affineZariskiTopology K ι) (affineCone X) := by
  rw [isIrreducible_projZariski_iff_isPrime_projVanishingIdeal hX, projVanishingIdeal_def,
    AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal]

/-- The projective Zariski closure of a projective Zariski-irreducible set is irreducible. -/
theorem isIrreducible_projZariski_closure {X : Set (ℙ K (ι → K))}
    (hX : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) X) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) (projZariskiClosure X) := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  rw [← closure_projZariski_eq_projZariskiClosure]; exact hX.closure

/-- Over finitely many coordinates, linear equivalences preserve projective Zariski irreducibility.
-/
theorem isIrreducible_projZariski_image_map_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    {X : Set (ℙ K (ι → K))}
    (hX : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) X) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι)
      (Projectivization.map e.toLinearMap e.injective '' X) := by
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  let f : ℙ K (ι → K) → ℙ K (ι → K) := Projectivization.map e.toLinearMap e.injective
  let g : ℙ K (ι → K) → ℙ K (ι → K) := Projectivization.map e.symm.toLinearMap e.symm.injective
  have hfg : Function.LeftInverse g f := fun x ↦ by
    rw [← x.mk_rep]; dsimp only [f, g]; rw [map_mk, map_mk]; simp
  have hgf : Function.RightInverse g f := fun x ↦ by
    rw [← x.mk_rep]; dsimp only [f, g]; rw [map_mk, map_mk]; simp
  have hcont : Continuous f := continuous_iff_isClosed.mpr fun Z hZ ↦ by
    have hpre : f ⁻¹' Z = g '' Z := by
      ext x; exact ⟨fun hx ↦ ⟨f x, hx, hfg x⟩, by rintro ⟨y, hy, rfl⟩; simpa [hgf y] using hy⟩
    rw [hpre]; exact isClosed_projZariski_image_map_linearEquiv e.symm hZ
  exact hX.image f hcont.continuousOn

/-- A projective Zariski-irreducible set covered by finitely many closed sets lies in one of them.
-/
theorem exists_subset_of_isIrreducible_projZariski_subset_biUnion {α : Type*} {s : Finset α}
    {X : Set (ℙ K (ι → K))} {Z : α → Set (ℙ K (ι → K))}
    (hX : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) X)
    (hZ : ∀ a ∈ s, @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) (Z a))
    (hsub : X ⊆ ⋃ a ∈ s, Z a) :
    ∃ a ∈ s, X ⊆ Z a := by
  classical
  let _ : TopologicalSpace (ℙ K (ι → K)) := projZariskiTopology K ι
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hX.nonempty; exact absurd (hsub hx) (by simp)
  | insert a t _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hsub
    have hZt : IsClosed (⋃ b ∈ t, Z b) :=
      isClosed_biUnion_finset fun b hb ↦ hZ b (Finset.mem_insert_of_mem hb)
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hX.isPreirreducible)
        _ _ (hZ a (Finset.mem_insert_self a t)) hZt hsub with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨b, hbt, hXb⟩ := ih (fun b hb ↦ hZ b (Finset.mem_insert_of_mem hb)) h2
      exact ⟨b, Finset.mem_insert_of_mem hbt, hXb⟩

end ProjectiveZariskiAPI

/-! ### Part 3: Projective Nullstellensatz and projective hypersurfaces -/

section HypersurfaceDefs

variable {K ι : Type*} [Field K]

/-- A subset `V ⊆ ℙ K (ι → K)` is a projective hypersurface if it is cut out by a nonzero
homogeneous polynomial of positive degree. -/
def IsProjectiveHypersurface (V : Set (ℙ K (ι → K))) : Prop :=
  ∃ (d : ℕ) (f : MvPolynomial ι K), 1 ≤ d ∧ f ≠ 0 ∧ f.IsHomogeneous d ∧ V = f.hypersurfaceLocus

/-- Definitional unfolding of `Projectivization.IsProjectiveHypersurface`. -/
theorem isProjectiveHypersurface_def (V : Set (ℙ K (ι → K))) :
    IsProjectiveHypersurface V = (∃ (d : ℕ) (f : MvPolynomial ι K),
      1 ≤ d ∧ f ≠ 0 ∧ f.IsHomogeneous d ∧ V = f.hypersurfaceLocus) := rfl

/-- Characterization of `Projectivization.IsProjectiveHypersurface`. -/
@[simp, grind =]
theorem isProjectiveHypersurface_iff {V : Set (ℙ K (ι → K))} :
    IsProjectiveHypersurface V ↔ ∃ (d : ℕ) (f : MvPolynomial ι K),
      1 ≤ d ∧ f ≠ 0 ∧ f.IsHomogeneous d ∧ V = f.hypersurfaceLocus := Iff.rfl

/-- A subset `V ⊆ ℙ K (ι → K)` is an irreducible projective hypersurface if it is cut out by an
irreducible homogeneous polynomial of positive degree. -/
def IsIrreducibleHypersurface (V : Set (ℙ K (ι → K))) : Prop :=
  ∃ (d : ℕ) (f : MvPolynomial ι K),
    1 ≤ d ∧ f.IsHomogeneous d ∧ Irreducible f ∧ V = f.hypersurfaceLocus

/-- Definitional unfolding of `Projectivization.IsIrreducibleHypersurface`. -/
theorem isIrreducibleHypersurface_def (V : Set (ℙ K (ι → K))) :
    IsIrreducibleHypersurface V = (∃ (d : ℕ) (f : MvPolynomial ι K),
      1 ≤ d ∧ f.IsHomogeneous d ∧ Irreducible f ∧ V = f.hypersurfaceLocus) := rfl

/-- Characterization of `Projectivization.IsIrreducibleHypersurface`. -/
@[simp, grind =]
theorem isIrreducibleHypersurface_iff {V : Set (ℙ K (ι → K))} :
    IsIrreducibleHypersurface V ↔ ∃ (d : ℕ) (f : MvPolynomial ι K),
      1 ≤ d ∧ f.IsHomogeneous d ∧ Irreducible f ∧ V = f.hypersurfaceLocus := Iff.rfl

/-- Every irreducible projective hypersurface is a projective hypersurface. -/
theorem IsIrreducibleHypersurface.isProjectiveHypersurface {V : Set (ℙ K (ι → K))}
    (hV : IsIrreducibleHypersurface V) : IsProjectiveHypersurface V := by
  obtain ⟨d, f, hd, hhom, hirr, hEq⟩ := hV; exact ⟨d, f, hd, hirr.ne_zero, hhom, hEq⟩

/-- Every projective hypersurface is closed in `projZariskiTopology K ι`. -/
theorem IsProjectiveHypersurface.isClosed_projZariski {V : Set (ℙ K (ι → K))}
    (hV : IsProjectiveHypersurface V) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) V := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hV; exact isClosed_projZariski_hypersurfaceLocus _

/-- Every irreducible projective hypersurface is closed in `projZariskiTopology K ι`. -/
theorem IsIrreducibleHypersurface.isClosed_projZariski {V : Set (ℙ K (ι → K))}
    (hV : IsIrreducibleHypersurface V) :
    @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) V :=
  hV.isProjectiveHypersurface.isClosed_projZariski

private lemma not_isUnit_of_isHomogeneous_pos {d : ℕ} {f : MvPolynomial ι K}
    (hd : 1 ≤ d) (hf0 : f ≠ 0) (hf : f.IsHomogeneous d) : ¬ IsUnit f := fun hu ↦ by
  obtain ⟨c, -, hfc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have hdeg := hf.totalDegree hf0; rw [hfc, MvPolynomial.totalDegree_C] at hdeg; omega

private lemma one_le_totalDegree_of_irreducible {f : MvPolynomial ι K} (hf : Irreducible f) :
    1 ≤ f.totalDegree := by
  by_contra h0; have hd0 : f.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
  have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf.ne_zero (by rw [hd0, hc, map_zero])
  exact hf.not_isUnit (hd0 ▸ isUnit_iff_exists_inv.mpr
    ⟨MvPolynomial.C (f.coeff 0)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)

private lemma isHomogeneous_of_span_singleton_homogeneous {f : MvPolynomial ι K} (hf0 : f ≠ 0)
    (hhom : ∀ k, MvPolynomial.homogeneousComponent k f ∈ Ideal.span {f}) :
    f.IsHomogeneous f.totalDegree := by
  have hzero (k : ℕ) (hk : k ≠ f.totalDegree) : MvPolynomial.homogeneousComponent k f = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hhom k)
    have hq0 : q ≠ 0 := fun h0 ↦ hne (by simp [hq, h0])
    have hdeg_eq := congrArg MvPolynomial.totalDegree hq
    rw [(MvPolynomial.homogeneousComponent_isHomogeneous k f).totalDegree hne,
      MvPolynomial.totalDegree_mul_of_isDomain hf0 hq0] at hdeg_eq
    have hle : k ≤ f.totalDegree := by
      by_contra hlt
      exact hne (MvPolynomial.homogeneousComponent_eq_zero k f (Nat.lt_of_not_ge hlt))
    omega
  have hfeq : f = MvPolynomial.homogeneousComponent f.totalDegree f := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    rw [Finset.sum_eq_single f.totalDegree]
    · intro k _ hk; exact hzero k hk
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  have hcomp := MvPolynomial.homogeneousComponent_isHomogeneous f.totalDegree f
  rwa [← hfeq] at hcomp

end HypersurfaceDefs

section ProjectiveNullstellensatz

variable {K ι : Type*} [Field K] [IsAlgClosed K] [Finite ι]

/-- **Projective Nullstellensatz.** Over an algebraically closed field `K` and finitely many
coordinates, `projVanishingIdeal K (zeroLocus p) = (Ideal.span (Set.range p)).radical` for any
positive-degree homogeneous family `p`. -/
theorem projVanishingIdeal_zeroLocus_eq_radical {κ : Type*} {p : κ → MvPolynomial ι K}
    {d : κ → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k)) (hd : ∀ k, 1 ≤ d k) :
    projVanishingIdeal K (zeroLocus p) = (Ideal.span (Set.range p)).radical := by
  rw [projVanishingIdeal_def, affineCone_zeroLocus_of_isHomogeneous hp hd,
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

/-- Over an algebraically closed field `K` and finitely many coordinates, the projective vanishing
ideal of an irreducible positive-degree hypersurface locus `f.hypersurfaceLocus` is
`Ideal.span {f}`. -/
theorem projVanishingIdeal_hypersurfaceLocus_eq_span {d : ℕ} {f : MvPolynomial ι K}
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d) (hf_irr : Irreducible f) :
    projVanishingIdeal K f.hypersurfaceLocus = Ideal.span {f} := by
  rw [MvPolynomial.hypersurfaceLocus_def,
    projVanishingIdeal_zeroLocus_eq_radical (d := fun _ : Unit ↦ d) (fun _ ↦ hf) (fun _ ↦ hd)]
  have hprime : (Ideal.span {f}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr)
  simpa using hprime.radical

/-- Over an algebraically closed field `K` and finitely many coordinates with `[Nontrivial ι]`,
every nonzero positive-degree homogeneous polynomial has nonempty projective hypersurface locus. -/
theorem hypersurfaceLocus_nonempty_of_isHomogeneous [Nontrivial ι] {d : ℕ}
    {f : MvPolynomial ι K} (hd : 1 ≤ d) (hf0 : f ≠ 0) (hf : f.IsHomogeneous d) :
    f.hypersurfaceLocus.Nonempty := by
  classical
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hrad : Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι K)) =
      (Ideal.span {f}).radical := by
    have h1 := projVanishingIdeal_zeroLocus_eq_radical (K := K) (p := fun _ : Unit ↦ f)
      (d := fun _ ↦ d) (fun _ ↦ hf) (fun _ ↦ hd)
    rw [← MvPolynomial.hypersurfaceLocus_def, hemp, projVanishingIdeal_empty] at h1
    simpa using h1
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hrad ▸ Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hrad ▸ Ideal.subset_span (Set.mem_range_self j))
  rw [Ideal.mem_span_singleton] at hm hn
  obtain ⟨p, hp_irr, hpf⟩ :=
    WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_isHomogeneous_pos hd hf0 hf) hf0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hpXi : p ∣ MvPolynomial.X i := hp.dvd_of_dvd_pow (hpf.trans hm)
  have hpXj : p ∣ MvPolynomial.X j := hp.dvd_of_dvd_pow (hpf.trans hn)
  obtain ⟨q, hq⟩ := hpXi
  obtain ⟨u, rfl⟩ := (MvPolynomial.prime_X.irreducible.isUnit_or_isUnit hq).resolve_left
    hp_irr.not_isUnit
  have hp_eq : p = MvPolynomial.X i * (u⁻¹ : (MvPolynomial ι K)ˣ).val := by
    rw [hq, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨r, hr⟩ := (dvd_mul_right (MvPolynomial.X i) _).trans (hp_eq ▸ hpXj)
  have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : K))) hr
  simp [Pi.single_eq_of_ne hij] at hev

/-- Over an algebraically closed field `K` and finitely many coordinates with `[Nontrivial ι]`, the
hypersurface locus of an irreducible positive-degree homogeneous polynomial is irreducible in
`projZariskiTopology K ι`. -/
theorem isIrreducible_projZariski_hypersurfaceLocus [Nontrivial ι] {d : ℕ}
    {f : MvPolynomial ι K} (hd : 1 ≤ d) (hf : f.IsHomogeneous d) (hf_irr : Irreducible f) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) f.hypersurfaceLocus := by
  have hne := hypersurfaceLocus_nonempty_of_isHomogeneous hd hf_irr.ne_zero hf
  rw [isIrreducible_projZariski_iff_isPrime_projVanishingIdeal hne,
    projVanishingIdeal_hypersurfaceLocus_eq_span hd hf hf_irr]
  exact Ideal.isPrime_span_singleton_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr)

/-- Over an algebraically closed field `K` and finitely many coordinates with `[Nontrivial ι]`,
every irreducible projective hypersurface is nonempty. -/
theorem IsIrreducibleHypersurface.nonempty [Nontrivial ι] {V : Set (ℙ K (ι → K))}
    (hV : IsIrreducibleHypersurface V) : V.Nonempty := by
  obtain ⟨_, _, hd, hhom, hirr, rfl⟩ := hV
  exact hypersurfaceLocus_nonempty_of_isHomogeneous hd hirr.ne_zero hhom

/-- Over an algebraically closed field `K` and finitely many coordinates with `[Nontrivial ι]`,
every irreducible projective hypersurface is irreducible in `projZariskiTopology K ι`. -/
theorem IsIrreducibleHypersurface.isIrreducible_projZariski [Nontrivial ι]
    {V : Set (ℙ K (ι → K))} (hV : IsIrreducibleHypersurface V) :
    @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V := by
  obtain ⟨_, _, hd, hhom, hirr, rfl⟩ := hV
  exact isIrreducible_projZariski_hypersurfaceLocus hd hhom hirr

/-- Over an algebraically closed field `K` and finitely many coordinates, containment
`f.hypersurfaceLocus ⊆ g.hypersurfaceLocus` for irreducible positive-degree homogeneous `f` and
positive-degree homogeneous `g` is equivalent to `f ∣ g`. -/
theorem hypersurfaceLocus_subset_iff_dvd {df dg : ℕ} {f g : MvPolynomial ι K}
    (hdf : 1 ≤ df) (hf : f.IsHomogeneous df) (hf_irr : Irreducible f)
    (hdg : 1 ≤ dg) (hg : g.IsHomogeneous dg) :
    f.hypersurfaceLocus ⊆ g.hypersurfaceLocus ↔ f ∣ g := by
  constructor
  · intro hsub
    have hg_mem : g ∈ projVanishingIdeal K g.hypersurfaceLocus := by
      rw [mem_projVanishingIdeal_iff]; intro v hv
      by_cases hv0 : v = 0
      · subst hv0; rw [MvPolynomial.eval_zero]; exact hg.constantCoeff_eq_zero (by omega)
      · exact (MvPolynomial.mk_mem_hypersurfaceLocus_iff hg v hv0).mp
          ((mem_affineCone_iff_mk_mem hv0).mp hv)
    exact Ideal.mem_span_singleton.mp
      (projVanishingIdeal_hypersurfaceLocus_eq_span hdf hf hf_irr ▸
        projVanishingIdeal_anti_mono hsub hg_mem)
  · rintro ⟨q, rfl⟩ x hx
    rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hg]
    rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf] at hx; simp [hx]

/-- Over an algebraically closed field `K` and finitely many coordinates, two irreducible
positive-degree homogeneous polynomials cut out the same projective hypersurface iff they differ by
a nonzero scalar multiple. -/
theorem hypersurfaceLocus_eq_iff_exists_C_mul {df dg : ℕ} {f g : MvPolynomial ι K}
    (hdf : 1 ≤ df) (hdg : 1 ≤ dg) (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg)
    (hf_irr : Irreducible f) (hg_irr : Irreducible g) :
    f.hypersurfaceLocus = g.hypersurfaceLocus ↔ ∃ c : K, c ≠ 0 ∧ g = MvPolynomial.C c * f := by
  constructor
  · intro hEq
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd
      ((hypersurfaceLocus_subset_iff_dvd hdf hf hf_irr hdg hg).mp hEq.subset)
      ((hypersurfaceLocus_subset_iff_dvd hdg hg hg_irr hdf hf).mp hEq.symm.subset)
    obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    exact ⟨c, hc.ne_zero, by rw [← hu, mul_comm, huc]⟩
  · rintro ⟨c, hc, rfl⟩; ext x
    rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf,
      MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hg]; simp [hc]

private lemma exists_mem_of_multiset_prod_mem_isPrime {R : Type*} [CommRing R] {P : Ideal R}
    (hP : P.IsPrime) (t : Multiset R) (ht : t.prod ∈ P) : ∃ p ∈ t, p ∈ P := by
  induction t using Multiset.induction_on with
  | empty => exact (hP.ne_top (Ideal.eq_top_of_isUnit_mem _ ht isUnit_one)).elim
  | cons a t ih =>
    rw [Multiset.prod_cons] at ht
    rcases hP.mem_or_mem ht with ha | htp
    · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
    · obtain ⟨p, hp, hpm⟩ := ih htp; exact ⟨p, Multiset.mem_cons_of_mem hp, hpm⟩

/-- Over an algebraically closed field `K` and finitely many coordinates, a projective hypersurface
that is irreducible in `projZariskiTopology K ι` is an irreducible projective hypersurface. -/
theorem isIrreducibleHypersurface_of_isProjectiveHypersurface_of_isIrreducible
    {V : Set (ℙ K (ι → K))} (hV_hyp : IsProjectiveHypersurface V)
    (hV_irr : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V) :
    IsIrreducibleHypersurface V := by
  obtain ⟨d, f, hd, hf0, hf_hom, rfl⟩ := hV_hyp
  have hP_prime : (projVanishingIdeal K f.hypersurfaceLocus).IsPrime :=
    (isIrreducible_projZariski_iff_isPrime_projVanishingIdeal hV_irr.1).mp hV_irr
  have hP_rad : projVanishingIdeal K f.hypersurfaceLocus = (Ideal.span {f}).radical := by
    rw [MvPolynomial.hypersurfaceLocus_def,
      projVanishingIdeal_zeroLocus_eq_radical (d := fun _ : Unit ↦ d) (fun _ ↦ hf_hom)
        (fun _ ↦ hd)]; simp
  have hf_mem : f ∈ projVanishingIdeal K f.hypersurfaceLocus :=
    hP_rad ▸ Ideal.le_radical (Ideal.subset_span rfl)
  obtain ⟨s, hs_prime, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf0
  have hs_prod_mem : s.prod ∈ projVanishingIdeal K f.hypersurfaceLocus := by
    have hmul : s.prod * (u : MvPolynomial ι K) * (u⁻¹ : (MvPolynomial ι K)ˣ).val ∈
        projVanishingIdeal K f.hypersurfaceLocus := by
      rw [hu]; exact (projVanishingIdeal K f.hypersurfaceLocus).mul_mem_right _ hf_mem
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmul
  obtain ⟨p, hps, hp_mem⟩ := exists_mem_of_multiset_prod_mem_isPrime hP_prime s hs_prod_mem
  have hp_irr : Irreducible p := (hs_prime p hps).irreducible
  obtain ⟨q, hq⟩ := (Multiset.dvd_prod hps).trans (hu ▸ dvd_mul_right _ _)
  have hp_hom : p.IsHomogeneous p.totalDegree :=
    (hq ▸ hf_hom).of_mul_left (right_ne_zero_of_mul (hq ▸ hf0 : p * q ≠ 0))
  have hp_deg : 1 ≤ p.totalDegree := one_le_totalDegree_of_irreducible hp_irr
  have hloc : f.hypersurfaceLocus = p.hypersurfaceLocus := by
    refine subset_antisymm ?_
      ((hypersurfaceLocus_subset_iff_dvd hp_deg hp_hom hp_irr hd hf_hom).mpr ⟨q, hq⟩)
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hP_rad ▸ hp_mem)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
    intro x hx
    rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hp_hom]
    rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf_hom] at hx
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow, hr, map_mul, hx, zero_mul] :
      (MvPolynomial.eval x.rep p) ^ m = 0)
  exact ⟨p.totalDegree, p, hp_deg, hp_hom, hp_irr, hloc⟩

/-- Over an algebraically closed field `K` and finitely many coordinates, an irreducible projective
hypersurface `W` is maximal among proper closed irreducible subsets of `ℙ K (ι → K)`: if `W ⊆ V`
with `V` closed, irreducible, and `V ≠ Set.univ`, then `V = W`. -/
theorem eq_of_isIrreducibleHypersurface_subset_of_isIrreducible {W V : Set (ℙ K (ι → K))}
    (hW : IsIrreducibleHypersurface W)
    (hV_closed : @IsClosed (ℙ K (ι → K)) (projZariskiTopology K ι) V)
    (hV_irr : @IsIrreducible (ℙ K (ι → K)) (projZariskiTopology K ι) V)
    (hWV : W ⊆ V) (hV_ne : V ≠ Set.univ) :
    V = W := by
  obtain ⟨d, f, hd, hf_hom, hf_irr, rfl⟩ := hW
  have hQ_prime : (projVanishingIdeal K V).IsPrime :=
    (isIrreducible_projZariski_iff_isPrime_projVanishingIdeal hV_irr.1).mp hV_irr
  have hQ_le : projVanishingIdeal K V ≤ Ideal.span {f} :=
    projVanishingIdeal_hypersurfaceLocus_eq_span hd hf_hom hf_irr ▸
      projVanishingIdeal_anti_mono hWV
  have hQ_ne_bot : projVanishingIdeal K V ≠ ⊥ := fun hbot ↦ hV_ne <| affineCone_injective <| by
    rw [← isClosed_projZariski_iff.mp hV_closed, affineCone_projZariskiClosure,
      MvPolynomial.zariskiClosure_apply, ← projVanishingIdeal_def, hbot, MvPolynomial.zeroLocus_bot,
      Set.top_eq_univ, affineCone_univ]
  have hf_mem : f ∈ projVanishingIdeal K V := by
    have haux : ∀ n : ℕ, ∀ g ∈ projVanishingIdeal K V, g ≠ 0 → g.totalDegree ≤ n →
        f ∈ projVanishingIdeal K V := fun n ↦ by
      induction n with
      | zero =>
        intro g hg hg0 hdeg; obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (hQ_le hg)
        have hsum := congrArg MvPolynomial.totalDegree hh
        rw [MvPolynomial.totalDegree_mul_of_isDomain hf_irr.ne_zero
          (fun h0 ↦ hg0 (by simp [hh, h0])), hf_hom.totalDegree hf_irr.ne_zero] at hsum; omega
      | succ n ih =>
        intro g hg hg0 hdeg; obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (hQ_le hg)
        have hh0 : h ≠ 0 := fun h0 ↦ hg0 (by simp [hh, h0])
        rcases hQ_prime.mem_or_mem (hh ▸ hg) with hfQ | hhQ
        · exact hfQ
        · have hsum := congrArg MvPolynomial.totalDegree hh
          rw [MvPolynomial.totalDegree_mul_of_isDomain hf_irr.ne_zero hh0,
            hf_hom.totalDegree hf_irr.ne_zero] at hsum
          exact ih h hhQ hh0 (by omega)
    obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).mp hQ_ne_bot
    exact haux g.totalDegree g hg hg0 le_rfl
  have hQ_eq : projVanishingIdeal K V = projVanishingIdeal K f.hypersurfaceLocus :=
    le_antisymm (projVanishingIdeal_anti_mono hWV)
      (projVanishingIdeal_hypersurfaceLocus_eq_span hd hf_hom hf_irr ▸
        (Ideal.span_singleton_le_iff_mem _).mpr hf_mem)
  exact affineCone_injective <| by
    rw [← isClosed_projZariski_iff.mp hV_closed, ← projZariskiClosure_hypersurfaceLocus f,
      affineCone_projZariskiClosure, affineCone_projZariskiClosure,
      MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply,
      ← projVanishingIdeal_def, ← projVanishingIdeal_def, hQ_eq]

end ProjectiveNullstellensatz

section DimensionCharacterization

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Dimension characterization of irreducible projective hypersurfaces.** Over an algebraically
closed field `K` and `n ≥ 1`, a closed irreducible subset `V ⊆ ℙ K (Fin (n + 1) → K)` is an
irreducible projective hypersurface iff `projDim K V = n - 1`. -/
theorem isIrreducibleHypersurface_iff_projDim {n : ℕ} (hn : 1 ≤ n)
    {V : Set (ℙ K (Fin (n + 1) → K))}
    (hV_closed : @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) V)
    (hV_irr : @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) V) :
    IsIrreducibleHypersurface V ↔ projDim K V = n - 1 := by
  let P : Ideal (MvPolynomial (Fin (n + 1)) K) := projVanishingIdeal K V
  have hP_prime : P.IsPrime :=
    (isIrreducible_projZariski_iff_isPrime_projVanishingIdeal hV_irr.1).mp hV_irr
  have hdim_sum : (P.height : WithBot ℕ∞) + (affineConeDim K V : WithBot ℕ∞) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
    have h1 := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
    rw [show ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ P) =
        (affineConeDim K V : WithBot ℕ∞) from
      ringKrullDim_quotient_vanishingIdeal_affineCone V,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact h1
  have hproj_add : projDim K V + 1 = affineConeDim K V :=
    projDim_add_one_eq_affineConeDim hV_irr.1
  constructor
  · rintro ⟨d, f, hd, hf_hom, hf_irr, rfl⟩
    have hht : P.height = 1 := by
      rw [show P = Ideal.span {f} from
        projVanishingIdeal_hypersurfaceLocus_eq_span hd hf_hom hf_irr]
      exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hf_irr.ne_zero) hf_irr.not_isUnit
    rw [hht] at hdim_sum
    have hcast : ((1 + affineConeDim K f.hypersurfaceLocus : ℕ) : WithBot ℕ∞) =
        ((n + 1 : ℕ) : WithBot ℕ∞) := by simpa [Nat.cast_add] using hdim_sum
    have := Nat.cast_injective (R := WithBot ℕ∞) hcast; omega
  · intro hdim
    have hcone_eq : affineConeDim K V = n := by omega
    rw [hcone_eq] at hdim_sum
    have hht : P.height = 1 := by
      cases hP : P.height with
      | top =>
        rw [hP] at hdim_sum
        change ((⊤ : ℕ∞) : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞) =
          ((n + 1 : ℕ) : WithBot ℕ∞) at hdim_sum
        rw [← WithBot.coe_add, top_add] at hdim_sum
        exact absurd (WithBot.coe_inj.mp hdim_sum) (ENat.top_ne_natCast _)
      | coe k =>
        rw [hP] at hdim_sum
        have hcast : ((k + n : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using hdim_sum
        have := Nat.cast_injective (R := WithBot ℕ∞) hcast; simp [show k = 1 by omega]
    obtain ⟨f, hf_span : P = Ideal.span {f}⟩ :=
      UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hht
    have hf0 : f ≠ 0 := fun h0 ↦ Ideal.ne_bot_of_height_eq_one hht (by simp [hf_span, h0])
    have hf_irr : Irreducible f :=
      ((Ideal.span_singleton_prime hf0).mp (hf_span ▸ hP_prime)).irreducible
    have hf_mem : f ∈ projVanishingIdeal K V := by
      change f ∈ P; rw [hf_span]; exact Ideal.subset_span rfl
    have hf_hom : f.IsHomogeneous f.totalDegree :=
      isHomogeneous_of_span_singleton_homogeneous hf0 fun k ↦ by
        rw [← hf_span]
        exact homogeneousComponent_mem_projVanishingIdeal hf_mem k
    have hf_deg : 1 ≤ f.totalDegree := one_le_totalDegree_of_irreducible hf_irr
    have hV_eq : V = f.hypersurfaceLocus := affineCone_injective <| by
      rw [← isClosed_projZariski_iff.mp hV_closed, affineCone_projZariskiClosure,
        MvPolynomial.zariskiClosure_apply, ← projVanishingIdeal_def,
        show projVanishingIdeal K V = Ideal.span {f} from hf_span,
        affineCone_hypersurfaceLocus hf_deg hf_hom]
    exact ⟨f.totalDegree, f, hf_deg, hf_hom, hf_irr, hV_eq⟩

end DimensionCharacterization

end Projectivization

/-! ### Part 4: Irreducibility of homogeneous binomials -/

namespace MvPolynomial

section BinomialIrreducibility

private lemma exists_finset_sum_mul_eq_gcd {α : Type*} (s : Finset α) (w : α → ℤ) :
    ∃ c : α → ℤ, ∑ i ∈ s, c i * w i = ((s.gcd (fun i ↦ (w i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
    obtain ⟨ct, hct⟩ := ih
    let gt : ℕ := t.gcd (fun i ↦ (w i).natAbs)
    refine ⟨fun i ↦ if i = a then Int.gcdA (w a) (gt : ℤ) else Int.gcdB (w a) (gt : ℤ) * ct i, ?_⟩
    rw [Finset.sum_insert ha]; dsimp only; rw [ite_eq_left rfl, Finset.gcd_insert]
    have hsum : ∑ i ∈ t, (if i = a then Int.gcdA (w a) (gt : ℤ)
        else Int.gcdB (w a) (gt : ℤ) * ct i) * w i = Int.gcdB (w a) (gt : ℤ) * (gt : ℤ) := by
      calc
        _ = ∑ i ∈ t, Int.gcdB (w a) (gt : ℤ) * (ct i * w i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            rw [ite_eq_right hne, mul_assoc]
        _ = Int.gcdB (w a) (gt : ℤ) * ∑ i ∈ t, ct i * w i := (Finset.mul_sum ..).symm
        _ = Int.gcdB (w a) (gt : ℤ) * (gt : ℤ) := by rw [hct]
    rw [hsum]
    change _ = ((Nat.gcd (w a).natAbs gt : ℕ) : ℤ)
    have hbez := Int.gcd_eq_gcd_ab (w a) (gt : ℤ)
    have hgcd_eq : Int.gcd (w a) (gt : ℤ) = Nat.gcd (w a).natAbs gt := by simp [Int.gcd_def]
    rw [← hgcd_eq, hbez]; ring

private lemma support_card_le_one_of_isUnit_addMonoidAlgebra {K G : Type*} [Field K]
    [AddCommGroup G] [TwoUniqueSums G] {p : AddMonoidAlgebra K G} (hp : IsUnit p) :
    p.coeff.support.card ≤ 1 := by
  classical
  obtain ⟨q, hpq⟩ := isUnit_iff_exists_inv.mp hp
  by_contra hgt
  have hp_gt : 1 < p.coeff.support.card := Nat.lt_of_not_ge hgt
  have hq_pos : 0 < q.coeff.support.card := Finset.card_pos.mpr <|
    Finsupp.support_nonempty_iff.mpr fun hq0 ↦ by
      have : q = 0 := AddMonoidAlgebra.coeff_eq_zero.mp hq0; simp [this] at hpq
  obtain ⟨⟨a₁, b₁⟩, hp₁, ⟨a₂, b₂⟩, hp₂, hne, hu₁, hu₂⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card
    (lt_of_lt_of_le hp_gt (Nat.le_mul_of_pos_right _ hq_pos))
  rw [Finset.mem_product] at hp₁ hp₂
  have hne_sum : a₁ + b₁ ≠ a₂ + b₂ := fun hsum ↦ by
    obtain ⟨rfl, rfl⟩ := hu₁ hp₂.1 hp₂.2 hsum.symm; exact hne rfl
  have h1 : (p * q).coeff (a₁ + b₁) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu₁]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₁.1) (Finsupp.mem_support_iff.mp hp₁.2)
  have h2 : (p * q).coeff (a₂ + b₂) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu₂]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₂.1) (Finsupp.mem_support_iff.mp hp₂.2)
  rw [hpq] at h1 h2
  have heq0 (x : G) (hx : (1 : AddMonoidAlgebra K G).coeff x ≠ 0) : x = 0 := by
    by_contra h0; exact hx (by simp [AddMonoidAlgebra.one_def, Ne.symm h0])
  exact hne_sum ((heq0 _ h1).trans (heq0 _ h2).symm)

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {J : σ →₀ ℕ} (h : J.degree = 0) : J = 0 := by
  ext i
  have hsum : ∑ j ∈ J.support, J j = 0 := by simpa [Finsupp.degree_apply, Finsupp.sum] using h
  by_cases hi : i ∈ J.support
  · exact (Finset.sum_eq_zero_iff.mp hsum) i hi
  · exact Finsupp.notMem_support_iff.mp hi

private lemma prime_laurent_binomial {K σ : Type*} [Field K] {v : σ →₀ ℤ}
    {φ : (σ →₀ ℤ) →+ ℤ} (hφv : φ v = 1) {c : K} (hc0 : c ≠ 0) :
    Prime (AddMonoidAlgebra.single v (1 : K) - AddMonoidAlgebra.single (0 : σ →₀ ℤ) c) := by
  classical
  let H : AddSubgroup (σ →₀ ℤ) := φ.ker
  have : UniqueSums H :=
    UniqueSums.of_injective_addHom H.subtype.toAddHom H.subtype_injective inferInstance
  let projH (w : σ →₀ ℤ) : H :=
    ⟨w - φ w • v, by simp [H, AddMonoidHom.mem_ker, map_sub, map_zsmul, hφv]⟩
  have hprojH_add (w₁ w₂ : σ →₀ ℤ) : projH (w₁ + w₂) = projH w₁ + projH w₂ := by
    ext i; simp [projH, map_add, add_smul]; ring
  have hprojH_zero : projH 0 = 0 := by ext i; simp [projH]
  let gHom : Multiplicative (σ →₀ ℤ) →* AddMonoidAlgebra K H :=
    { toFun := fun w ↦ AddMonoidAlgebra.single (projH (Multiplicative.toAdd w))
        (c ^ φ (Multiplicative.toAdd w))
      map_one' := by simp [hprojH_zero, AddMonoidAlgebra.one_def]
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, hprojH_add, map_add,
          zpow_add₀ hc0] }
  let Ψ : AddMonoidAlgebra K (σ →₀ ℤ) →+* AddMonoidAlgebra K H :=
    AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom gHom
      (fun _ _ ↦ Commute.all _ _)
  have hΨ_single (w : σ →₀ ℤ) (a : K) :
      Ψ (AddMonoidAlgebra.single w a) = AddMonoidAlgebra.single (projH w) (a * c ^ φ w) := by
    dsimp only [Ψ]
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    dsimp only [gHom]
    change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single (projH w) (c ^ φ w) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
  let t : AddMonoidAlgebra K (σ →₀ ℤ) := AddMonoidAlgebra.single v (1 : K)
  let lin : AddMonoidAlgebra K (σ →₀ ℤ) := t - AddMonoidAlgebra.single 0 c
  have hΨ_lin : Ψ lin = 0 := by
    simp only [lin, t, map_sub, hΨ_single, hφv, map_zero, zpow_one, zpow_zero, one_mul, mul_one]
    rw [show projH v = projH 0 by ext i; simp [projH, hφv], sub_self]
  have hker : RingHom.ker Ψ = Ideal.span {lin} := by
    refine le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hΨ_lin)
    intro p hp
    rw [Ideal.mem_span_singleton]
    let N : ℕ := p.coeff.support.sup fun w ↦ (-φ w).toNat
    let q : AddMonoidAlgebra K (σ →₀ ℤ) := t ^ N * p
    have htN_unit : IsUnit (t ^ N) :=
      (isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-v) (1 : K), by
        simp [t, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]⟩).pow N
    suffices hlin_q : lin ∣ q by
      obtain ⟨r, hr⟩ := hlin_q; obtain ⟨uN, huN⟩ := isUnit_iff_exists_inv.mp htN_unit
      exact ⟨uN * r, by calc
        p = (uN * t ^ N) * p := by rw [mul_comm uN, huN, one_mul]
        _ = uN * q := by rw [mul_assoc]
        _ = lin * (uN * r) := by rw [hr]; ring⟩
    have hq_nonneg : ∀ w ∈ q.coeff.support, 0 ≤ φ w := fun w hw ↦ by
      have hq_eq : q = AddMonoidAlgebra.single (N • v) (1 : K) * p := by
        simp [q, t, AddMonoidAlgebra.single_pow]
      rw [hq_eq] at hw
      obtain ⟨b, hb, rfl⟩ :=
        Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset p 1 (N • v) hw)
      rw [map_add, map_nsmul, hφv, nsmul_eq_mul, mul_one]
      have hle : (-φ b).toNat ≤ N := Finset.le_sup (f := fun w ↦ (-φ w).toNat) hb; omega
    have hΨq : Ψ q = 0 := by rw [map_mul, RingHom.mem_ker.mp hp, mul_zero]
    let Q : Polynomial (AddMonoidAlgebra K H) :=
      q.coeff.sum fun w a ↦ Polynomial.monomial (φ w).toNat (AddMonoidAlgebra.single (projH w) a)
    have hQ_root : Q.IsRoot (AddMonoidAlgebra.single 0 c) := by
      rw [Polynomial.IsRoot.def, ← hΨq]
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single q]
      rw [show Q.eval _ = Polynomial.evalRingHom _ Q from rfl]
      simp only [Q, Finsupp.sum, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        hΨ_single, AddMonoidAlgebra.single_pow, smul_zero, AddMonoidAlgebra.single_mul_single,
        add_zero]
      exact Finset.sum_congr rfl fun w hw ↦ by
        rw [← zpow_natCast, Int.toNat_of_nonneg (hq_nonneg w hw)]
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
    let ev : Polynomial (AddMonoidAlgebra K H) →+* AddMonoidAlgebra K (σ →₀ ℤ) :=
      Polynomial.eval₂RingHom (AddMonoidAlgebra.mapDomainRingHom K H.subtype) t
    have hev_Q : ev Q = q := by
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single q]
      simp only [Q, Finsupp.sum, map_sum, ev, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_monomial, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddSubgroup.coe_subtype, t,
        AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
      refine Finset.sum_congr rfl fun w hw ↦ ?_; congr 1
      change (w - φ w • v) + (φ w).toNat • v = w
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hq_nonneg w hw), sub_add_cancel]
    have hev_lin : ev (Polynomial.X - Polynomial.C (AddMonoidAlgebra.single 0 c)) = lin := by
      simp [ev, lin, t, AddMonoidAlgebra.mapDomain_single]
    exact ⟨ev R, by rw [← hev_Q, hR, map_mul, hev_lin]⟩
  have hlin_ne : lin ≠ 0 := fun h0 ↦ by
    have hv0 : v ≠ 0 := fun hv ↦ by simp [hv] at hφv
    have := congrArg (fun x : AddMonoidAlgebra K (σ →₀ ℤ) ↦ x.coeff v) h0
    simp only [lin, t, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
      sub_apply, Finsupp.single_apply, ↓reduceIte, ite_eq_right hv0,
      sub_zero, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  exact (Ideal.span_singleton_prime hlin_ne).mp (hker ▸ RingHom.ker_isPrime Ψ)

/-- **Sufficiency for irreducibility of a homogeneous binomial.** Over an arbitrary field `K` and
arbitrary variable index type `σ`, if `α₁, α₂ ≠ 0`, `I₁ ≠ I₂` have equal positive degree `d ≥ 1`,
disjoint supports, and overall exponent gcd `1`, then `monomial I₁ α₁ - monomial I₂ α₂` is
irreducible in `MvPolynomial σ K`. -/
theorem irreducible_monomial_sub_monomial {K σ : Type*} [Field K] {d : ℕ}
    {I₁ I₂ : σ →₀ ℕ} {α₁ α₂ : K}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hI : I₁ ≠ I₂)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) (hd : 1 ≤ d)
    (hdisj : Disjoint I₁.support I₂.support)
    (hgcd : Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂) = 1) :
    Irreducible (monomial I₁ α₁ - monomial I₂ α₂) := by
  classical
  let f : MvPolynomial σ K := monomial I₁ α₁ - monomial I₂ α₂
  have hf_hom : f.IsHomogeneous d :=
    (isHomogeneous_monomial α₁ hdeg₁).sub (isHomogeneous_monomial α₂ hdeg₂)
  have hf_coeff₁ : f.coeff I₁ = α₁ := by simp [f, coeff_monomial, hI]
  have hf_coeff₂ : f.coeff I₂ = -α₂ := by simp [f, coeff_monomial, hI.symm]
  have hf0 : f ≠ 0 := fun h0 ↦ hα₁ (by rw [← hf_coeff₁, h0]; simp)
  have hf_not_unit : ¬ IsUnit f := fun hu ↦ by
    obtain ⟨c, -, hfc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have htd := hf_hom.totalDegree hf0; rw [hfc, totalDegree_C] at htd; omega
  let toZ : (σ →₀ ℕ) →+ (σ →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have htoZ_inj : Function.Injective toZ := fun a b hab ↦ by
    ext i; simpa [toZ] using congrArg (fun x : σ →₀ ℤ ↦ x i) hab
  let ιL : MvPolynomial σ K →+* AddMonoidAlgebra K (σ →₀ ℤ) :=
    AddMonoidAlgebra.mapDomainRingHom K toZ
  have hιL_monomial (I : σ →₀ ℕ) (a : K) :
      ιL (monomial I a) = AddMonoidAlgebra.single (toZ I) a := by
    change AddMonoidAlgebra.mapDomain toZ (AddMonoidAlgebra.single I a) = _
    exact AddMonoidAlgebra.mapDomain_single
  have hιL_support_card (p : MvPolynomial σ K) : (ιL p).coeff.support.card = p.support.card := by
    rw [← finsupp_support_eq_support, show (ιL p).coeff = Finsupp.mapDomain toZ p.coeff from rfl,
      Finsupp.mapDomain_support_of_injective htoZ_inj, Finset.card_image_of_injective _ htoZ_inj]
  let v : σ →₀ ℤ := toZ I₁ - toZ I₂
  let S : Finset σ := I₁.support ∪ I₂.support
  have hv_gcd : S.gcd (fun i ↦ (v i).natAbs) = 1 := by
    rw [show S = I₁.support ∪ I₂.support from rfl, Finset.gcd_union]
    have h1 : I₁.support.gcd (fun i ↦ (v i).natAbs) = I₁.support.gcd I₁ :=
      Finset.gcd_congr rfl fun i hi ↦ by
        simp [v, toZ, Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hi)]
    have h2 : I₂.support.gcd (fun i ↦ (v i).natAbs) = I₂.support.gcd I₂ :=
      Finset.gcd_congr rfl fun i hi ↦ by
        simp [v, toZ, Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hi)]
    rw [h1, h2]; exact hgcd
  obtain ⟨cvec, hcvec⟩ := exists_finset_sum_mul_eq_gcd S (fun i ↦ v i)
  rw [hv_gcd, Nat.cast_one] at hcvec
  let φ : (σ →₀ ℤ) →+ ℤ := (Finsupp.linearCombination ℤ cvec).toAddMonoidHom
  have hφv : φ v = 1 := by
    have hv_supp : v.support ⊆ S := fun i hi ↦ by
      rw [Finsupp.mem_support_iff] at hi; by_contra hnot
      simp only [S, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hnot
      exact hi (by simp [v, toZ, hnot.1, hnot.2])
    change (Finsupp.linearCombination ℤ cvec) v = 1
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset v hv_supp _ (fun _ _ ↦ by simp)]
    simpa [smul_eq_mul, mul_comm] using hcvec
  have hιLf_eq : ιL f = AddMonoidAlgebra.single (toZ I₂) α₁ *
      (AddMonoidAlgebra.single v 1 - AddMonoidAlgebra.single 0 (α₂ / α₁)) := by
    simp only [f, map_sub, hιL_monomial, mul_sub, AddMonoidAlgebra.single_mul_single,
      mul_one, add_zero, mul_div_cancel₀ _ hα₁, show toZ I₂ + v = toZ I₁ from add_sub_cancel _ _]
  have hu₂ : IsUnit (AddMonoidAlgebra.single (toZ I₂) α₁ : AddMonoidAlgebra K (σ →₀ ℤ)) :=
    isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-toZ I₂) α₁⁻¹, by
      simp [AddMonoidAlgebra.single_mul_single, mul_inv_cancel₀ hα₁, AddMonoidAlgebra.one_def]⟩
  have hιLf_prime : Prime (ιL f) := by
    rw [hιLf_eq]
    exact (associated_unit_mul_left _ _ hu₂).symm.prime
      (prime_laurent_binomial hφv (div_ne_zero hα₂ hα₁))
  refine ⟨hf_not_unit, fun g h hgh ↦ ?_⟩
  have hunit_of_dvd : ∀ a b : MvPolynomial σ K, f = a * b → ιL f ∣ ιL a → IsUnit b := by
    intro a b hab ⟨u, hu⟩
    have hbu : IsUnit (ιL b) := isUnit_iff_exists_inv.mpr ⟨u, by
      rw [mul_comm]
      exact (mul_left_cancel₀ hιLf_prime.ne_zero (by
        rw [mul_one, ← mul_assoc, ← hu, ← map_mul, ← hab])).symm⟩
    have hcard : b.support.card ≤ 1 :=
      hιL_support_card b ▸ support_card_le_one_of_isUnit_addMonoidAlgebra hbu
    have hb0 : b ≠ 0 := fun h0 ↦ hf0 (by simp [hab, h0])
    obtain ⟨J, hJ⟩ := Finset.card_eq_one.mp
      (le_antisymm hcard (Finset.one_le_card.mpr (support_nonempty.mpr hb0)))
    have hb_eq : b = monomial J (b.coeff J) := by
      conv_lhs => rw [b.as_sum, hJ, Finset.sum_singleton]
    have hbJ : b.coeff J ≠ 0 := mem_support_iff.mp (hJ ▸ Finset.mem_singleton_self J)
    have hJ0 : J = 0 := by
      by_contra hJne
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hJne
      have hJadd : Finsupp.single i 1 + (J - Finsupp.single i 1) = J := by
        ext k
        by_cases hki : k = i
        · subst hki
          have hpos : 1 ≤ J k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [Ne.symm hki]
      have hXi_dvd_b : X i ∣ b := ⟨monomial (J - Finsupp.single i 1) (b.coeff J), by
        rw [X, monomial_mul_monomial, one_mul, hJadd, ← hb_eq]⟩
      have hbf : b ∣ f := ⟨a, by rw [hab, mul_comm]⟩
      obtain ⟨r, hr⟩ := hXi_dvd_b.trans hbf
      have hdiv_mem (M : σ →₀ ℕ) (hM : f.coeff M ≠ 0) : i ∈ M.support := by
        by_contra hiM; exact hM (by rw [hr, coeff_X_mul', ite_eq_right hiM])
      exact Finset.disjoint_left.mp hdisj (hdiv_mem I₁ (hf_coeff₁ ▸ hα₁))
        (hdiv_mem I₂ (hf_coeff₂ ▸ neg_ne_zero.mpr hα₂))
    subst hJ0; rw [hb_eq, monomial_zero']
    exact isUnit_iff_exists_inv.mpr
      ⟨C (b.coeff 0)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hbJ, map_one]⟩
  have hdvd_prod : ιL f ∣ ιL g * ιL h := ⟨1, by rw [mul_one, ← map_mul, ← hgh]⟩
  rcases hιLf_prime.dvd_or_dvd hdvd_prod with hg | hh
  · exact Or.inr (hunit_of_dvd g h hgh hg)
  · exact Or.inl (hunit_of_dvd h g (mul_comm g h ▸ hgh) hh)

private lemma disjoint_support_of_irreducible_monomial_sub_monomial {K σ : Type*} [Field K]
    {d : ℕ} {I₁ I₂ : σ →₀ ℕ} {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hI : I₁ ≠ I₂)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) (hd : 1 ≤ d)
    (hirr : Irreducible (monomial I₁ α₁ - monomial I₂ α₂)) :
    Disjoint I₁.support I₂.support := by
  classical
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  have h1 : 1 ≤ I₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₁)
  have h2 : 1 ≤ I₂ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₂)
  let J₁ : σ →₀ ℕ := I₁ - Finsupp.single i 1
  let J₂ : σ →₀ ℕ := I₂ - Finsupp.single i 1
  have hadd₁ : Finsupp.single i 1 + J₁ = I₁ := by
    ext k; by_cases hki : k = i
    · subst hki; simp [J₁]; omega
    · simp [J₁, hki]
  have hadd₂ : Finsupp.single i 1 + J₂ = I₂ := by
    ext k; by_cases hki : k = i
    · subst hki; simp [J₂]; omega
    · simp [J₂, hki]
  have hfac : monomial I₁ α₁ - monomial I₂ α₂ = X i * (monomial J₁ α₁ - monomial J₂ α₂) := by
    rw [mul_sub, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, hadd₁, hadd₂]
  have hJne : J₁ ≠ J₂ := fun h ↦ hI (by rw [← hadd₁, ← hadd₂, h])
  have hdegJ₁ : J₁.degree = d - 1 := by
    have := congrArg Finsupp.degree hadd₁
    rw [map_add, Finsupp.degree_single, hdeg₁] at this; omega
  have hdegJ₂ : J₂.degree = d - 1 := by
    have := congrArg Finsupp.degree hadd₂
    rw [map_add, Finsupp.degree_single, hdeg₂] at this; omega
  have hJ₁_ne0 : J₁ ≠ 0 := fun h0 ↦ by
    have hd1 : d = 1 := by simp [h0] at hdegJ₁; omega
    exact hJne (h0.trans (eq_zero_of_degree_eq_zero (by omega)).symm)
  have hq_nu : ¬ IsUnit (monomial J₁ α₁ - monomial J₂ α₂) := fun hu ↦ by
    obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hcoeff : (monomial J₁ α₁ - monomial J₂ α₂).coeff J₁ = α₁ := by
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial, coeff_monomial,
        ite_eq_left rfl, ite_eq_right hJne, sub_zero]
    rw [hc, coeff_C, ite_eq_right hJ₁_ne0] at hcoeff; exact hα₁ hcoeff.symm
  exact (hirr.isUnit_or_isUnit hfac).elim MvPolynomial.prime_X.not_isUnit hq_nu

/-- **Necessity for irreducibility of a homogeneous binomial.** Over an algebraically closed field
`K`, if `monomial I₁ α₁ - monomial I₂ α₂` (`α₁ ≠ 0`, `I₁ ≠ I₂`, `I₁.degree = I₂.degree = d`,
`1 ≤ d`) is irreducible, then `I₁` and `I₂` have disjoint supports and overall exponent gcd `1`. -/
theorem disjoint_and_gcd_eq_one_of_irreducible_monomial_sub_monomial {K σ : Type*}
    [Field K] [IsAlgClosed K] {d : ℕ} {I₁ I₂ : σ →₀ ℕ} {α₁ α₂ : K}
    (hα₁ : α₁ ≠ 0) (hI : I₁ ≠ I₂)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) (hd : 1 ≤ d)
    (hirr : Irreducible (monomial I₁ α₁ - monomial I₂ α₂)) :
    Disjoint I₁.support I₂.support ∧ Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂) = 1 := by
  classical
  refine ⟨disjoint_support_of_irreducible_monomial_sub_monomial hα₁ hI hdeg₁ hdeg₂ hd hirr, ?_⟩
  let g : ℕ := Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂)
  have hI₁_ne : I₁ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg₁; omega
  have hg_pos : 1 ≤ g := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hI₁_ne
    exact Nat.pos_of_ne_zero fun hg0 ↦ (Finsupp.mem_support_iff.mp hi)
      (zero_dvd_iff.mp (hg0 ▸ (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd hi)))
  by_contra hg1
  have hdiv₁ (i : σ) : g ∣ I₁ i := by
    by_cases hi : i ∈ I₁.support
    · exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd hi)
    · rw [Finsupp.notMem_support_iff.mp hi]; exact dvd_zero g
  have hdiv₂ (i : σ) : g ∣ I₂ i := by
    by_cases hi : i ∈ I₂.support
    · exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hi)
    · rw [Finsupp.notMem_support_iff.mp hi]; exact dvd_zero g
  let J₁ : σ →₀ ℕ := I₁.mapRange (· / g) (Nat.zero_div g)
  let J₂ : σ →₀ ℕ := I₂.mapRange (· / g) (Nat.zero_div g)
  have hgJ₁ : g • J₁ = I₁ := by ext i; simp [J₁, Nat.mul_div_cancel' (hdiv₁ i)]
  have hgJ₂ : g • J₂ = I₂ := by ext i; simp [J₂, Nat.mul_div_cancel' (hdiv₂ i)]
  have hJne : J₁ ≠ J₂ := fun h ↦ hI (by rw [← hgJ₁, ← hgJ₂, h])
  have hdegJ₁ : 1 ≤ J₁.degree := by
    have h := congrArg Finsupp.degree hgJ₁; rw [map_nsmul, smul_eq_mul, hdeg₁] at h
    by_contra h0; have hJ0 : J₁.degree = 0 := by omega
    rw [hJ0, mul_zero] at h; exact absurd h.symm (by omega)
  have hdegJ₂ : J₂.degree = J₁.degree := by
    have h1 := congrArg Finsupp.degree hgJ₁; have h2 := congrArg Finsupp.degree hgJ₂
    rw [map_nsmul, smul_eq_mul, hdeg₁] at h1; rw [map_nsmul, smul_eq_mul, hdeg₂] at h2
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (h2.trans h1.symm)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (α₂ / α₁) (by omega : 1 ≤ g)
  let u : MvPolynomial σ K := monomial J₁ 1; let v : MvPolynomial σ K := monomial J₂ c
  let W : MvPolynomial σ K := ∑ k ∈ Finset.range g, u ^ k * v ^ (g - 1 - k)
  have hfac : monomial I₁ α₁ - monomial I₂ α₂ = (C α₁ * (u - v)) * W := by
    rw [mul_assoc, show (u - v) * W = u ^ g - v ^ g by rw [mul_comm]; exact geom_sum₂_mul u v g,
      show u ^ g = monomial I₁ 1 by rw [monomial_pow, one_pow, hgJ₁],
      show v ^ g = monomial I₂ (α₂ / α₁) by rw [monomial_pow, hc, hgJ₂],
      mul_sub, C_mul_monomial, C_mul_monomial, mul_one, mul_div_cancel₀ _ hα₁]
  have hf1_nu : ¬ IsUnit (C α₁ * (u - v)) := fun hu ↦ by
    obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hcoeff : (C α₁ * (u - v)).coeff J₁ = α₁ := by
      dsimp only [u, v]
      rw [mul_sub, C_mul_monomial, C_mul_monomial, AddMonoidAlgebra.coeff_sub, sub_apply,
        coeff_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_right hJne, mul_one,
        sub_zero]
    have hJ₁_ne0 : J₁ ≠ 0 := fun h0 ↦ by simp [h0] at hdegJ₁
    rw [ha, coeff_C, ite_eq_right hJ₁_ne0] at hcoeff; exact hα₁ hcoeff.symm
  have hW_hom : W.IsHomogeneous ((g - 1) * J₁.degree) :=
    IsHomogeneous.sum _ _ _ fun k hk ↦ by
      have hkg : k < g := Finset.mem_range.mp hk
      have hu_h : (u ^ k).IsHomogeneous (k * J₁.degree) := by
        simpa [mul_comm] using
          (isHomogeneous_monomial (1 : K) rfl : u.IsHomogeneous J₁.degree).pow k
      have hv_h : (v ^ (g - 1 - k)).IsHomogeneous ((g - 1 - k) * J₁.degree) := by
        simpa [mul_comm] using
          (isHomogeneous_monomial c hdegJ₂ : v.IsHomogeneous J₁.degree).pow (g - 1 - k)
      have hmul := hu_h.mul hv_h
      rwa [show k * J₁.degree + (g - 1 - k) * J₁.degree = (g - 1) * J₁.degree by
        rw [← add_mul]; congr 1; omega] at hmul
  have hW0 : W ≠ 0 := fun h0 ↦ hα₁ <| by
    have h := congrArg (fun p : MvPolynomial σ K ↦ p.coeff I₁) (by rw [hfac, h0, mul_zero] :
      monomial I₁ α₁ - monomial I₂ α₂ = 0)
    simpa [coeff_monomial, hI] using h
  have hW_nu : ¬ IsUnit W := fun hu ↦ by
    obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have htd := hW_hom.totalDegree hW0; rw [ha, totalDegree_C] at htd
    have hpos : 0 < (g - 1) * J₁.degree := Nat.mul_pos (by omega) (by omega); omega
  exact (hirr.isUnit_or_isUnit hfac).elim hf1_nu hW_nu

/-- **Irreducibility criterion for homogeneous binomials.** Over an algebraically closed field `K`,
a homogeneous binomial `monomial I₁ α₁ - monomial I₂ α₂` (`α₁, α₂ ≠ 0`, `I₁ ≠ I₂`,
`I₁.degree = I₂.degree = d`, `1 ≤ d`) is irreducible iff `I₁` and `I₂` have disjoint supports and
overall exponent gcd `1`. -/
theorem irreducible_monomial_sub_monomial_iff {K σ : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} {I₁ I₂ : σ →₀ ℕ} {α₁ α₂ : K}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hI : I₁ ≠ I₂)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) (hd : 1 ≤ d) :
    Irreducible (monomial I₁ α₁ - monomial I₂ α₂) ↔
      Disjoint I₁.support I₂.support ∧ Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂) = 1 :=
  ⟨disjoint_and_gcd_eq_one_of_irreducible_monomial_sub_monomial hα₁ hI hdeg₁ hdeg₂ hd,
    fun ⟨hdisj, hgcd⟩ ↦
      irreducible_monomial_sub_monomial hα₁ hα₂ hI hdeg₁ hdeg₂ hd hdisj hgcd⟩

end BinomialIrreducibility

end MvPolynomial

/-! ### Part 5: Concrete positive and negative complex witnesses on `Fin 3` -/

namespace Projectivization

section ComplexWitnesses

/-- Positive witness: `Z(X 0 - X 1) ⊆ ℙ ℂ (Fin 3 → ℂ)` is an irreducible projective hypersurface
with `projDim = 1`. -/
theorem isIrreducibleHypersurface_line_complex :
    IsIrreducibleHypersurface
        ((MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1 :
          MvPolynomial (Fin 3) ℂ).hypersurfaceLocus) ∧
      projDim ℂ
        ((MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1 :
          MvPolynomial (Fin 3) ℂ).hypersurfaceLocus) = 1 := by
  let I₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1; let I₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1
  have hI : I₁ ≠ I₂ := fun h ↦ by simpa [I₁, I₂] using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0) h
  have hirr : Irreducible (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1 :
      MvPolynomial (Fin 3) ℂ) := by
    simpa [I₁, I₂, MvPolynomial.X] using
      MvPolynomial.irreducible_monomial_sub_monomial (K := ℂ) (d := 1) (α₁ := (1 : ℂ))
        (α₂ := (1 : ℂ)) one_ne_zero one_ne_zero hI (by simp [I₁]) (by simp [I₂]) le_rfl
        (by simp [I₁, I₂]) (by simp [I₁, I₂])
  have hV : IsIrreducibleHypersurface
      ((MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℂ).hypersurfaceLocus) :=
    ⟨1, MvPolynomial.X 0 - MvPolynomial.X 1, le_rfl,
      (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).sub (MvPolynomial.isHomogeneous_X ℂ 1),
      hirr, rfl⟩
  exact ⟨hV, by simpa using (isIrreducibleHypersurface_iff_projDim (K := ℂ)
    (n := 2) (by omega) hV.isClosed_projZariski hV.isIrreducible_projZariski).mp hV⟩

/-- Positive quadric witness: `Z(X 0 * X 2 - X 1 ^ 2) ⊆ ℙ ℂ (Fin 3 → ℂ)` is an irreducible
projective hypersurface. -/
theorem isIrreducibleHypersurface_quadric_binomial_complex :
    IsIrreducibleHypersurface
      ((MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 3) ℂ).hypersurfaceLocus) := by
  let I₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let I₂ : Fin 3 →₀ ℕ := Finsupp.single 1 2
  have hI₁_supp : I₁.support = {0, 2} := by ext i; fin_cases i <;> simp [I₁]
  have hI₂_supp : I₂.support = {1} := by simp [I₂]
  have hI : I₁ ≠ I₂ := fun h ↦ by simpa [I₁, I₂] using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0) h
  have hirr : Irreducible (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 3) ℂ) := by
    rw [show (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial I₁ 1 - MvPolynomial.monomial I₂ 1 by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]]
    exact MvPolynomial.irreducible_monomial_sub_monomial (d := 2) one_ne_zero one_ne_zero hI
      (by simp [I₁, map_add]) (by simp [I₂]) (by omega)
      (by rw [hI₁_supp, hI₂_supp]; decide) (by rw [hI₁_supp, hI₂_supp]; simp [I₁, I₂])
  exact ⟨2, MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2, by omega,
    ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul (MvPolynomial.isHomogeneous_X ℂ 2)).sub
      ((MvPolynomial.isHomogeneous_X ℂ 1).pow 2), hirr, rfl⟩

end ComplexWitnesses

end Projectivization

namespace MvPolynomial

section ComplexWitnesses

/-- Negative witness: `X 0 ^ 2 - X 1 ^ 2` in `MvPolynomial (Fin 3) ℂ` is not irreducible. -/
theorem not_irreducible_x0_sq_sub_x1_sq_complex :
    ¬ Irreducible (X (0 : Fin 3) ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) := by
  let I₁ : Fin 3 →₀ ℕ := Finsupp.single 0 2; let I₂ : Fin 3 →₀ ℕ := Finsupp.single 1 2
  have hI : I₁ ≠ I₂ := fun h ↦ by simpa [I₁, I₂] using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0) h
  rw [show (X (0 : Fin 3) ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) =
      monomial I₁ 1 - monomial I₂ 1 by
    simp [I₁, I₂, X_pow_eq_monomial]]
  intro hirr
  have hgcd := (disjoint_and_gcd_eq_one_of_irreducible_monomial_sub_monomial
    (K := ℂ) (d := 2) (α₁ := (1 : ℂ)) (α₂ := (1 : ℂ)) one_ne_zero hI
    (by simp [I₁]) (by simp [I₂]) (by omega) hirr).2
  simp [I₁, I₂] at hgcd

end ComplexWitnesses

end MvPolynomial
