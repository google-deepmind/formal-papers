module

public import PaperLib.Geometry.HypersurfaceRigidity.TorsionDeficit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicMinkowski
import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicSecondMinkowski
import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWulff
import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.EuclideanHeintzeKarcher
import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.GaussMapIsoperimetric

/-!
# The Heintze–Karcher–Ros Inequality, Almgren's Principle, and Alexandrov's Theorem

Standard Lean axioms Ros–Reilly torsion rigidity (`isOpenBall_of_satisfiesRosReillyEquality`), base
cases, and hypothesis-sharpness counterexamples, together with standard Lean axioms proofs of the
Minkowski flux identities, the Heintze–Karcher–Ros inequality and ball rigidity
(`heintze_karcher_ros`), Almgren's mean-curvature isoperimetric principle
(`almgren_isoperimetric_principle`), and their consequences (Alexandrov's soap bubble theorem,
zero-deficit characterization `δ(Ω, H) = 0 ↔ IsOpenBall Ω`, the embedded Hopf conjecture, and
normalized Almgren principle).

## Main declarations

* `HypersurfaceRigidity.SatisfiesRosReillyEquality`,
  `HypersurfaceRigidity.satisfiesRosReillyEquality_ball`,
  `HypersurfaceRigidity.not_satisfiesRosReillyEquality_zero`,
  `HypersurfaceRigidity.isOpenBall_of_satisfiesRosReillyEquality`,
  `HypersurfaceRigidity.exists_torsion_satisfiesRosReillyEquality_iff_isOpenBall`:
  standard Lean axioms Ros–Reilly torsion characterization of open Euclidean balls.
* `HypersurfaceRigidity.heintzeKarcher_eq_of_isOpenBall`,
  `HypersurfaceRigidity.almgren_equality_unitBall`,
  `HypersurfaceRigidity.almgren_strict_ineq_large_ball`,
  `HypersurfaceRigidity.exists_small_ball_perimeter_lt_unitBallPerimeter`,
  `HypersurfaceRigidity.two_disjoint_balls_heintzeKarcher_eq_not_isOpenBall`,
  `HypersurfaceRigidity.almgren_equality_counterexample_dim_zero`:
  base-case (under standard Lean axioms) witnesses and connectedness/dimension sharpness
  counterexamples.
* `HypersurfaceRigidity.heintze_karcher_ros`,
  `HypersurfaceRigidity.almgren_isoperimetric_principle`:
  standard Lean axioms proofs of the Minkowski identities / Heintze–Karcher–Ros rigidity and
  Almgren's mean-curvature isoperimetric principle.
* `HypersurfaceRigidity.minkowski_first_identity`,
  `HypersurfaceRigidity.minkowski_second_identity`,
  `HypersurfaceRigidity.heintzeKarcher_inequality`,
  `HypersurfaceRigidity.heintzeKarcher_eq_iff_isOpenBall`,
  `HypersurfaceRigidity.heintzeKarcher_eq_iff_exists_torsion_rosReilly`,
  `HypersurfaceRigidity.heintzeKarcherDeficit_nonneg`,
  `HypersurfaceRigidity.heintzeKarcherDeficit_eq_zero_iff_isOpenBall`,
  `HypersurfaceRigidity.alexandrov_soap_bubble_rigidity`,
  `HypersurfaceRigidity.alexandrov_soap_bubble`,
  `HypersurfaceRigidity.const_meanCurvature_iff_isOpenBall`,
  `HypersurfaceRigidity.cmcDeficit_eq_zero_iff_isOpenBall`,
  `HypersurfaceRigidity.isEmbeddedSphereImage_of_const_meanCurvature`,
  `HypersurfaceRigidity.almgren_isoperimetric_normalized`:
  Minkowski, Alexandrov, Hopf, and normalized Almgren consequences under standard Lean axioms.

## Source correspondence

* Literature:
  - E. Heintze and H. Karcher, *A general comparison theorem with applications to volume estimates
    for submanifolds*, Ann. Sci. Éc. Norm. Supér. (4) 11 (1978), 451–470.
  - A. Ros, *Compact hypersurfaces with constant higher order mean curvatures*, Rev. Mat. Iberoam.
    3 (1987), 447–452.
  - A. D. Alexandrov, *A characteristic property of spheres*, Ann. Mat. Pura Appl. (4) 58 (1962),
    303–315.
  - F. J. Almgren, Jr., *Optimal isoperimetric inequalities*, Invent. Math. 84 (1986), 29–73,
    Corollary p. 58.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Auxiliary topological and disjoint-union lemmas (standard Lean axioms only) -/

private lemma subset_of_isPreconnected_disjoint_frontier {E : Type*} [TopologicalSpace E]
    {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsPreconnected S) (hdisj : Disjoint S (frontier Ω))
    (hne : (S ∩ Ω).Nonempty) : S ⊆ Ω := by
  classical
  intro x hx; by_contra hxΩ
  have hcl : ∀ y ∈ S, y ∉ Ω → y ∈ (closure Ω)ᶜ := fun y hy hyΩ h ↦
    Set.disjoint_left.mp hdisj hy ⟨h, hΩ.interior_eq.symm ▸ hyΩ⟩
  rcases hS Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
    (fun y hy ↦ if hyΩ : y ∈ Ω then Or.inl hyΩ else Or.inr (hcl y hy hyΩ))
    hne ⟨x, hx, hcl x hx hxΩ⟩ with ⟨_, _, hyΩ, hycl⟩
  exact hycl (subset_closure hyΩ)

private lemma frontier_union_of_disjoint_closure {E : Type*} [TopologicalSpace E]
    {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint (closure A) (closure B)) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  ext x
  simp only [frontier, (hA.union hB).interior_eq, hA.interior_eq, hB.interior_eq,
    closure_union, Set.mem_sdiff, mem_union]
  refine ⟨fun ⟨h, hnot⟩ ↦ h.elim (fun hxA ↦ Or.inl ⟨hxA, fun h' ↦ hnot (Or.inl h')⟩)
      (fun hxB ↦ Or.inr ⟨hxB, fun h' ↦ hnot (Or.inr h')⟩), ?_⟩
  rintro (⟨hxA, hnotA⟩ | ⟨hxB, hnotB⟩)
  · exact ⟨Or.inl hxA, fun h ↦ h.elim hnotA fun hxB ↦
      Set.disjoint_left.mp hdisj hxA (subset_closure hxB)⟩
  · exact ⟨Or.inr hxB, fun h ↦ h.elim (fun hxA ↦
      Set.disjoint_left.mp hdisj (subset_closure hxA) hxB) hnotB⟩

private lemma isC2BoundedOpen_union_of_disjoint_closure {n : ℕ} {A B : Set Euc[n + 1]}
    (hA : IsC2BoundedOpen n A) (hB : IsC2BoundedOpen n B)
    (hdisj : Disjoint (closure A) (closure B)) :
    IsC2BoundedOpen n (A ∪ B) := by
  rcases (isC2BoundedOpen_iff n A).mp hA with ⟨hAopen, hAbdd, hAne, hAreg⟩
  rcases (isC2BoundedOpen_iff n B).mp hB with ⟨hBopen, hBbdd, -, hBreg⟩
  have hfr := frontier_union_of_disjoint_closure hAopen hBopen hdisj
  refine (isC2BoundedOpen_iff n (A ∪ B)).mpr
    ⟨hAopen.union hBopen, hAbdd.union hBbdd, hAne.mono subset_union_left, fun x hx ↦ ?_⟩
  rcases hfr ▸ hx with hxA | hxB
  · have hxnotB : x ∉ closure B :=
      fun h ↦ Set.disjoint_left.mp hdisj (frontier_subset_closure hxA) h
    rcases hAreg x hxA with ⟨U, hUopen, hxU, φ, hφcd, hφA, hφfr, hg⟩
    refine ⟨U ∩ (closure B)ᶜ, hUopen.inter isClosed_closure.isOpen_compl, ⟨hxU, hxnotB⟩, φ,
      hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hg⟩
    · exact ⟨fun h ↦ (hφA y hy.1).mp (h.resolve_right fun hBy ↦ hy.2 (subset_closure hBy)),
        fun h ↦ Or.inl ((hφA y hy.1).mpr h)⟩
    · rw [hfr]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_right fun hBy ↦
          hy.2 (frontier_subset_closure hBy)),
        fun h ↦ Or.inl ((hφfr y hy.1).mpr h)⟩
  · have hxnotA : x ∉ closure A :=
      fun h ↦ Set.disjoint_left.mp hdisj h (frontier_subset_closure hxB)
    rcases hBreg x hxB with ⟨U, hUopen, hxU, φ, hφcd, hφB, hφfr, hg⟩
    refine ⟨U ∩ (closure A)ᶜ, hUopen.inter isClosed_closure.isOpen_compl, ⟨hxU, hxnotA⟩, φ,
      hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hg⟩
    · exact ⟨fun h ↦ (hφB y hy.1).mp (h.resolve_left fun hAy ↦ hy.2 (subset_closure hAy)),
        fun h ↦ Or.inr ((hφB y hy.1).mpr h)⟩
    · rw [hfr]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_left fun hAy ↦
          hy.2 (frontier_subset_closure hAy)),
        fun h ↦ Or.inr ((hφfr y hy.1).mpr h)⟩

private lemma hasMeanCurvature_union_of_disjoint_closure {n : ℕ} {A B : Set Euc[n + 1]}
    {ν₁ ν₂ : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint (closure A) (closure B))
    (h1 : HasMeanCurvature A ν₁ H) (h2 : HasMeanCurvature B ν₂ H) :
    ∃ ν, HasMeanCurvature (A ∪ B) ν H := by
  classical
  let ν : Euc[n + 1] → Euc[n + 1] := fun x ↦ if x ∈ closure A then ν₁ x else ν₂ x
  have hfr := frontier_union_of_disjoint_closure hA hB hdisj
  have hloc : ∀ {P Q : Set Euc[n + 1]} {νP : Euc[n + 1] → Euc[n + 1]} {x},
      P ∪ Q = A ∪ B → frontier (A ∪ B) = frontier P ∪ frontier Q →
      Disjoint (closure P) (closure Q) → x ∈ frontier P →
      (∀ y ∈ frontier P, ν y = νP y) → HasMeanCurvature P νP H →
      (‖ν x‖ = 1 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ A ∪ B ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier (A ∪ B) ↔ φ y = 0) ∧
        gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x) ∧
      (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ νExt : Euc[n + 1] → Euc[n + 1],
        ContDiffOn ℝ 1 νExt U ∧ (∀ y ∈ U ∩ frontier (A ∪ B), νExt y = ν y) ∧
        H x = (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ νExt x e[i]) e[i]) -
          inner ℝ (fderiv ℝ νExt x (ν x)) (ν x)) := by
    intro P Q νP x hPQ hfrPQ hdisjPQ hx hνP hP
    have hP' := (hasMeanCurvature_iff _ _ _).mp hP
    have hxnotQ : x ∉ closure Q :=
      fun h ↦ Set.disjoint_left.mp hdisjPQ (frontier_subset_closure hx) h
    rcases (isOutwardUnitNormal_iff _ _).mp hP'.1 x hx with
      ⟨hnorm, U, hUopen, hxU, φ, hφcd, hφP, hφfr, hgrad, hνeq⟩
    rcases hP'.2 x hx with ⟨V, hVopen, hxV, νExt, hνcd, hνagree, hHeq⟩
    refine ⟨⟨hνP x hx ▸ hnorm, U ∩ (closure Q)ᶜ, hUopen.inter isClosed_closure.isOpen_compl,
      ⟨hxU, hxnotQ⟩, φ, hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hgrad,
      (hνP x hx).trans hνeq⟩,
      V ∩ (closure Q)ᶜ, hVopen.inter isClosed_closure.isOpen_compl, ⟨hxV, hxnotQ⟩, νExt,
      hνcd.mono inter_subset_left, fun y hy ↦ ?_, (hνP x hx).symm ▸ hHeq⟩
    · rw [← hPQ]
      exact ⟨fun h ↦ (hφP y hy.1).mp (h.resolve_right fun hQ ↦ hy.2 (subset_closure hQ)),
        fun h ↦ Or.inl ((hφP y hy.1).mpr h)⟩
    · rw [hfrPQ]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_right fun hQ ↦ hy.2 (frontier_subset_closure hQ)),
        fun h ↦ Or.inl ((hφfr y hy.1).mpr h)⟩
    · have hyP : y ∈ frontier P :=
        (hfrPQ ▸ hy.2).resolve_right fun hQ ↦ hy.1.2 (frontier_subset_closure hQ)
      exact (hνagree y ⟨hy.1.1, hyP⟩).trans (hνP y hyP).symm
  have hνA : ∀ y ∈ frontier A, ν y = ν₁ y := fun y hy ↦ by simp [ν, frontier_subset_closure hy]
  have hνB : ∀ y ∈ frontier B, ν y = ν₂ y := fun y hy ↦ by
    have hnot : y ∉ closure A := fun h ↦ Set.disjoint_left.mp hdisj h (frontier_subset_closure hy)
    simp [ν, hnot]
  refine ⟨ν, (hasMeanCurvature_iff _ _ _).mpr ⟨(isOutwardUnitNormal_iff _ _).mpr fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩⟩
  · exact (hfr ▸ hx).elim (fun hxA ↦ (hloc rfl hfr hdisj hxA hνA h1).1)
      (fun hxB ↦ (hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hνB h2).1)
  · exact (hfr ▸ hx).elim (fun hxA ↦ (hloc rfl hfr hdisj hxA hνA h1).2)
      (fun hxB ↦ (hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hνB h2).2)

/-! ### 1. Ros–Reilly Torsion Characterization and Base Cases (under standard Lean axioms) -/

/-- Ros–Reilly equality conditions for a torsion potential `f` on `Ω`:
`∇²f = (n + 1)⁻¹ Id` inside `Ω`, and `‖∇f‖ = n / ((n + 1) H₀(Ω))` along `frontier Ω`. -/
def SatisfiesRosReillyEquality (n : ℕ) (Ω : Set Euc[n + 1]) (f : Euc[n + 1] → ℝ) : Prop :=
  (∀ x ∈ Ω, fderiv ℝ (gradient f) x = (n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1]) ∧
    (∀ x ∈ frontier Ω, ‖gradient f x‖ = (n : ℝ) / ((n + 1 : ℝ) * referenceMeanCurvature n Ω))

/-- Definitional unfolding of `SatisfiesRosReillyEquality`. -/
@[simp] lemma satisfiesRosReillyEquality_iff (n : ℕ) (Ω : Set Euc[n + 1]) (f : Euc[n + 1] → ℝ) :
    SatisfiesRosReillyEquality n Ω f ↔
      (∀ x ∈ Ω, fderiv ℝ (gradient f) x = (n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1]) ∧
        (∀ x ∈ frontier Ω,
          ‖gradient f x‖ = (n : ℝ) / ((n + 1 : ℝ) * referenceMeanCurvature n Ω)) := Iff.rfl

/-- The explicit ball torsion potential satisfies `SatisfiesRosReillyEquality` on `Metric.ball c r`
for all `n ≥ 1` and `r > 0`. -/
theorem satisfiesRosReillyEquality_ball (n : ℕ) (hn : 1 ≤ n) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    SatisfiesRosReillyEquality n (ball c r) (ballTorsionPotential n c r) := by
  refine ⟨fun x _ ↦ fderiv_gradient_ballTorsionPotential n c r x, fun x hx ↦ ?_⟩
  rw [frontier_ball c hr.ne'] at hx
  rw [norm_gradient_ballTorsionPotential_on_sphere n c hx, referenceMeanCurvature_ball n c hr]
  field_simp [(Nat.cast_pos.mpr hn).ne', (by positivity : (n + 1 : ℝ) ≠ 0), hr.ne']

/-- The zero function fails `SatisfiesRosReillyEquality` on every open ball of positive radius. -/
theorem not_satisfiesRosReillyEquality_zero (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    ¬ SatisfiesRosReillyEquality n (ball c r) 0 := by
  intro h
  have h0 := h.1 c (mem_ball_self hr)
  have hgrad0 : gradient (0 : Euc[n + 1] → ℝ) = fun _ ↦ 0 := funext fun y ↦ by
    change gradient (fun _ : Euc[n + 1] ↦ (0 : ℝ)) y = 0
    rw [gradient, fderiv_const_apply]; simp
  rw [hgrad0, fderiv_const_apply] at h0
  have heval := congrArg (fun L : Euc[n + 1] →L[ℝ] Euc[n + 1] ↦ L e[(0 : Fin (n + 1))]) h0
  simp only [zero_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at heval
  have hne : e[(0 : Fin (n + 1))] ≠ 0 := fun hzero ↦ by
    have hcoord := congrArg (fun v : Euc[n + 1] ↦ v 0) hzero; simp at hcoord
  exact (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0))
    ((smul_eq_zero.mp heval.symm).resolve_right hne)

/-- Standard Lean axioms Ros–Reilly torsion rigidity: if `Ω ⊆ ℝ^{n+1}` is a `C^2` bounded connected
  domain and
`f` is a torsion potential on `Ω` satisfying `SatisfiesRosReillyEquality n Ω f`, then `Ω` is an
open Euclidean ball. -/
theorem isOpenBall_of_satisfiesRosReillyEquality {n : ℕ} {Ω : Set Euc[n + 1]}
    {f : Euc[n + 1] → ℝ} (hΩ : IsC2BoundedDomain n Ω) (hf : IsTorsionPotential Ω f)
    (hrr : SatisfiesRosReillyEquality n Ω f) : IsOpenBall Ω := by
  rcases (isC2BoundedDomain_iff n Ω).mp hΩ with ⟨hopen, hbdd, ⟨x₀, hx₀⟩, hconn, -⟩
  rcases (isTorsionPotential_iff Ω f).mp hf with ⟨hf_cd, hf_cont, -, hf_fr⟩
  have hrr_hess := ((satisfiesRosReillyEquality_iff n Ω f).mp hrr).1
  have hgrad_cd : ContDiffOn ℝ 1 (gradient f) Ω :=
    (InnerProductSpace.toDual ℝ Euc[n + 1]).symm.contDiff.comp_contDiffOn
      (hf_cd.fderiv_of_isOpen hopen (by norm_num))
  have hgrad_diff : DifferentiableOn ℝ (gradient f) Ω := fun x hx ↦
    ((hgrad_cd.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero).differentiableWithinAt
  let g₁ : Euc[n + 1] → Euc[n + 1] := fun x ↦ (n + 1 : ℝ)⁻¹ • x
  have hg₁_fd : ∀ x : Euc[n + 1],
      HasFDerivAt g₁ ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1]) x :=
    fun x ↦ (hasFDerivAt_id x).const_smul (n + 1 : ℝ)⁻¹
  rcases hopen.exists_eq_add_of_fderiv_eq hconn hgrad_diff
    (fun x _ ↦ (hg₁_fd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hrr_hess x hx).trans (hg₁_fd x).fderiv.symm) with ⟨v₀, hv₀⟩
  let c : Euc[n + 1] := -((n + 1 : ℝ) • v₀)
  have hgrad_eq : ∀ x ∈ Ω, gradient f x = (n + 1 : ℝ)⁻¹ • (x - c) := fun x hx ↦ by
    rw [hv₀ hx]; dsimp [g₁, c]
    rw [sub_neg_eq_add, smul_add, inv_smul_smul₀ (by positivity : (n + 1 : ℝ) ≠ 0)]
  let q : Euc[n + 1] → ℝ := ballTorsionPotential n c 0
  have hq_cd : ContDiff ℝ 2 q := by
    dsimp [q]; rw [ballTorsionPotential_def]
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _
  have hf_diff : DifferentiableOn ℝ f Ω := fun x hx ↦
    ((hf_cd.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)).differentiableWithinAt
  rcases hopen.exists_eq_add_of_fderiv_eq hconn hf_diff
    (hq_cd.differentiable (by norm_num)).differentiableOn
    (fun x hx ↦ by
      rw [← toDual_gradient, hgrad_eq x hx,
        ← gradient_ballTorsionPotential n c 0 x, toDual_gradient]) with ⟨K, hKΩ⟩
  have hKcl : EqOn f (fun x ↦ q x + K) (closure Ω) :=
    hKΩ.of_subset_closure hf_cont (hq_cd.continuous.add continuous_const).continuousOn
      subset_closure Subset.rfl
  rcases (isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).exists_isMaxOn
    ⟨x₀, subset_closure hx₀⟩ (continuous_id.sub (continuous_const (y := c))).norm.continuousOn
      with ⟨y₀, hy₀_cl, hy₀_max⟩
  let r : ℝ := ‖y₀ - c‖
  have hr_pos : 0 < r := by
    rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨δ, hδ, hball_x₀⟩
    by_cases hxc : x₀ = c
    · let p : Euc[n + 1] := x₀ + (δ / 2) • e[(0 : Fin (n + 1))]
      have hp_norm : ‖p - x₀‖ = δ / 2 := by
        rw [show p - x₀ = (δ / 2) • e[(0 : Fin (n + 1))] by simp [p], norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]; simp [PiLp.norm_single]
      have hle : ‖p - c‖ ≤ r := hy₀_max (subset_closure (hball_x₀ (by
        rw [mem_ball, dist_eq_norm, hp_norm]; linarith)))
      rw [← hxc, hp_norm] at hle
      linarith
    · exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxc)) (hy₀_max (subset_closure hx₀))
  have hout : ∀ z : Euc[n + 1], r ≤ ‖z - c‖ → z ∉ Ω := fun z hz hzΩ ↦ by
    rcases Metric.isOpen_iff.mp hopen z hzΩ with ⟨ε, hε, hball_z⟩
    have hz_pos : 0 < ‖z - c‖ := lt_of_lt_of_le hr_pos hz
    let u : Euc[n + 1] := ‖z - c‖⁻¹ • (z - c)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']
    let w : Euc[n + 1] := z + (ε / 2) • u
    have hw_le : ‖w - c‖ ≤ r := hy₀_max (subset_closure (hball_z (by
      rw [mem_ball, dist_eq_norm, show w - z = (ε / 2) • u by simp [w], norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hε), hu, mul_one]; linarith)))
    have hwc : w - c = (‖z - c‖ + ε / 2) • u := by
      dsimp [w]; rw [add_sub_right_comm, add_smul]; simp [u, smul_smul, hz_pos.ne']
    rw [hwc, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu, mul_one] at hw_le
    linarith
  have hy₀_fr : y₀ ∈ frontier Ω := ⟨hy₀_cl, fun hi ↦ hout y₀ le_rfl (interior_subset hi)⟩
  have hK_eq : K = -(r ^ 2 / (2 * (n + 1 : ℝ))) := by
    have h0 : f y₀ = 0 := hf_fr y₀ hy₀_fr
    have hcl0 := hKcl hy₀_cl
    dsimp only [q] at hcl0
    rw [h0, ballTorsionPotential_apply, zero_pow two_ne_zero, sub_zero] at hcl0
    linarith
  have hsub : Ω ⊆ ball c r := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm]
    exact lt_of_not_ge fun hge ↦ hout x hge hx
  have hdisj : Disjoint (ball c r) (frontier Ω) := Set.disjoint_left.mpr fun y hyb hyfr ↦ by
    rw [mem_ball, dist_eq_norm] at hyb
    have hfy : f y = 0 := hf_fr y hyfr
    have hcly := hKcl (frontier_subset_closure hyfr)
    dsimp only [q] at hcly
    rw [hfy, ballTorsionPotential_apply, zero_pow two_ne_zero, sub_zero, hK_eq,
      ← sub_eq_add_neg, ← sub_div] at hcly
    have h2pos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have hsq : ‖y - c‖ ^ 2 = r ^ 2 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp hcly.symm).resolve_right h2pos.ne')
    nlinarith [norm_nonneg (y - c)]
  exact ⟨c, r, hr_pos, Subset.antisymm hsub (subset_of_isPreconnected_disjoint_frontier hopen
    (convex_ball c r).isPreconnected hdisj ⟨x₀, hsub hx₀, hx₀⟩)⟩

/-- On a `C^2` bounded connected domain `Ω ⊆ ℝ^{n+1}` (`n ≥ 1`), existence of a torsion potential
satisfying `SatisfiesRosReillyEquality` is equivalent under standard Lean axioms to `Ω` being an
open ball. -/
theorem exists_torsion_satisfiesRosReillyEquality_iff_isOpenBall {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedDomain n Ω) :
    (∃ f, IsTorsionPotential Ω f ∧ SatisfiesRosReillyEquality n Ω f) ↔ IsOpenBall Ω := by
  refine ⟨fun ⟨f, hf, hrr⟩ ↦ isOpenBall_of_satisfiesRosReillyEquality hΩ hf hrr, ?_⟩
  rintro ⟨c, r, hr, rfl⟩
  exact ⟨ballTorsionPotential n c r, isTorsionPotential_ballTorsionPotential n c hr,
    satisfiesRosReillyEquality_ball n hn c hr⟩

/-- Base case (under standard Lean axioms) of Heintze–Karcher equality: on any open Euclidean ball
  `Ω` (`n ≥ 1`) with
mean curvature `H`, `(n + 1) |Ω| = ∫_{∂Ω} (n / H) dℋ^n` and `heintzeKarcherDeficit n Ω H = 0`. -/
theorem heintzeKarcher_eq_of_isOpenBall {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hball : IsOpenBall Ω) (hH : HasMeanCurvature Ω ν H) :
    ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H ∧
      heintzeKarcherDeficit n Ω H = 0 := by
  rcases (isOpenBall_iff Ω).mp hball with ⟨c, r, hr, rfl⟩
  have hHeq : ∀ x ∈ frontier (ball c r), H x = (n : ℝ) / r := hasMeanCurvature_ball_unique n c hr hH
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hI : ((n : ℝ) + 1) * euclideanVolume n (ball c r) =
      heintzeKarcherIntegral n (ball c r) H := by
    rw [heintzeKarcherIntegral_def, setIntegral_congr_fun isClosed_frontier.measurableSet
      (fun x hx ↦ by rw [hHeq x hx]), div_div_cancel₀ hn_pos.ne', setIntegral_const,
      Measure.real_def, smul_eq_mul, ← euclideanPerimeter_def, euclideanPerimeter_ball_eq n c hr,
      unitBallPerimeter_eq_succ_mul_unitBallVolume, euclideanVolume_ball_eq n c hr, pow_succ]
    ring
  refine ⟨hI, ?_⟩
  rw [heintzeKarcherDeficit_def, ← hI,
    div_self (mul_pos (by positivity) (euclideanVolume_ball_pos n c hr)).ne', sub_self]

/-- Base case (under standard Lean axioms) of Almgren's equality on any unit Euclidean ball
  `Metric.ball c 1`. -/
theorem almgren_equality_unitBall (n : ℕ) (c : Euc[n + 1]) :
    IsC2BoundedOpen n (ball c 1) ∧
      HasNormalizedMeanCurvature n (ball c 1) (fun x ↦ x - c) (fun _ ↦ 1) ∧
      (∀ x ∈ frontier (ball c 1), (1 : ℝ) ≤ 1) ∧
      euclideanPerimeter n (ball c 1) = unitBallPerimeter n :=
  ⟨isC2BoundedOpen_ball n c one_pos, hasNormalizedMeanCurvature_unitBall n c, fun _ _ ↦ le_rfl,
    by simpa using euclideanPerimeter_ball_eq n c one_pos⟩

/-- Standard Lean axioms strict-inequality witness for Almgren's principle on large balls (`1 < r`,
  `n ≥ 1`):
`Metric.ball c r` satisfies normalized curvature `r⁻¹ ≤ 1` and `P(B_1) < P(B_r(c))`. -/
theorem almgren_strict_ineq_large_ball {n : ℕ} (hn : 1 ≤ n) (c : Euc[n + 1]) {r : ℝ} (hr : 1 < r) :
    IsC2BoundedOpen n (ball c r) ∧
      HasNormalizedMeanCurvature n (ball c r) (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ r⁻¹) ∧
      (∀ x ∈ frontier (ball c r), r⁻¹ ≤ 1) ∧
      unitBallPerimeter n < euclideanPerimeter n (ball c r) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  refine ⟨isC2BoundedOpen_ball n c hrpos, hasNormalizedMeanCurvature_ball n c hrpos,
    fun _ _ ↦ inv_le_one_of_one_le₀ hr.le, ?_⟩
  rw [euclideanPerimeter_ball_eq n c hrpos]
  have hpow : (1 : ℝ) < r ^ n := one_lt_pow₀ hr (Nat.pos_iff_ne_zero.mp hn)
  simpa using mul_lt_mul_of_pos_right hpow (unitBallPerimeter_pos n)

/-- Sharpness witness (under standard Lean axioms) for the upper bound `H ≤ 1` in Almgren's
  principle (`0 < r < 1`,
`n ≥ 1`): `Metric.ball c r` has normalized curvature `r⁻¹ > 1` and `P(B_r(c)) < P(B_1)`. -/
theorem exists_small_ball_perimeter_lt_unitBallPerimeter {n : ℕ} (hn : 1 ≤ n) (c : Euc[n + 1])
    {r : ℝ} (hrpos : 0 < r) (hrlt : r < 1) :
    IsC2BoundedOpen n (ball c r) ∧
      HasNormalizedMeanCurvature n (ball c r) (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ r⁻¹) ∧
      1 < r⁻¹ ∧ euclideanPerimeter n (ball c r) < unitBallPerimeter n := by
  refine ⟨isC2BoundedOpen_ball n c hrpos, hasNormalizedMeanCurvature_ball n c hrpos,
    (one_lt_inv₀ hrpos).mpr hrlt, ?_⟩
  rw [euclideanPerimeter_ball_eq n c hrpos]
  have hpow : r ^ n < 1 := pow_lt_one₀ hrpos.le hrlt (Nat.pos_iff_ne_zero.mp hn)
  simpa using mul_lt_mul_of_pos_right hpow (unitBallPerimeter_pos n)

/-! ### 2. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

/-- Connectedness sharpness for Heintze–Karcher equality rigidity and Alexandrov's theorem:
for `n ≥ 1`, the union of two disjoint unit balls `Ω := B_1(-3 e₀) ∪ B_1(3 e₀)` is a `C^2` bounded
open set with constant positive mean curvature `H ≡ n` and `(n + 1) |Ω| = ∫_{∂Ω} (n / H) dℋ^n`,
yet `Ω` is not an open Euclidean ball. -/
theorem two_disjoint_balls_heintzeKarcher_eq_not_isOpenBall {n : ℕ} (hn : 1 ≤ n) :
    let e₀ : Euc[n + 1] := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    let Ω : Set Euc[n + 1] := ball (-(3 : ℝ) • e₀) 1 ∪ ball ((3 : ℝ) • e₀) 1
    IsC2BoundedOpen n Ω ∧
      (∃ ν, HasMeanCurvature Ω ν (fun _ ↦ (n : ℝ))) ∧
      (∀ x ∈ frontier Ω, 0 < (n : ℝ)) ∧
      ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω (fun _ ↦ (n : ℝ)) ∧
      ¬ IsOpenBall Ω := by
  intro e₀ Ω
  let c₁ : Euc[n + 1] := -(3 : ℝ) • e₀
  let c₂ : Euc[n + 1] := (3 : ℝ) • e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hc_dist : dist c₁ c₂ = 6 := by
    rw [dist_eq_norm, show c₁ - c₂ = (-6 : ℝ) • e₀ by dsimp [c₁, c₂]; module,
      norm_smul, Real.norm_eq_abs, he₀]; norm_num
  have hdisj_cl : Disjoint (closure (ball c₁ 1)) (closure (ball c₂ 1)) := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, Set.disjoint_left]
    intro y hy₁ hy₂; rw [mem_closedBall] at hy₁ hy₂
    have htri := dist_triangle c₁ y c₂
    rw [dist_comm c₁ y, hc_dist] at htri; linarith
  have hc2 : IsC2BoundedOpen n Ω := isC2BoundedOpen_union_of_disjoint_closure
    (isC2BoundedOpen_ball n c₁ one_pos) (isC2BoundedOpen_ball n c₂ one_pos) hdisj_cl
  have hmc : ∃ ν, HasMeanCurvature Ω ν (fun _ ↦ (n : ℝ)) := by
    simpa [div_one] using hasMeanCurvature_union_of_disjoint_closure isOpen_ball isOpen_ball
      hdisj_cl (hasMeanCurvature_ball n c₁ one_pos) (hasMeanCurvature_ball n c₂ one_pos)
  have hvol : euclideanVolume n Ω = 2 * unitBallVolume n := by
    have hdisj_b : Disjoint (ball c₁ 1) (ball c₂ 1) :=
      hdisj_cl.mono subset_closure subset_closure
    rw [euclideanVolume_def, measure_union hdisj_b measurableSet_ball,
      ENNReal.toReal_add measure_ball_lt_top.ne measure_ball_lt_top.ne, ← euclideanVolume_def,
      ← euclideanVolume_def, euclideanVolume_ball_eq n c₁ one_pos,
      euclideanVolume_ball_eq n c₂ one_pos]
    ring
  have hper : euclideanPerimeter n Ω = 2 * unitBallPerimeter n := by
    have hfr := frontier_union_of_disjoint_closure isOpen_ball isOpen_ball hdisj_cl
    have hdisj_fr : Disjoint (frontier (ball c₁ 1)) (frontier (ball c₂ 1)) :=
      hdisj_cl.mono frontier_subset_closure frontier_subset_closure
    rw [euclideanPerimeter_def, hfr, measure_union hdisj_fr isClosed_frontier.measurableSet,
      ENNReal.toReal_add (measure_frontier_ball_ne_top n c₁ one_pos)
        (measure_frontier_ball_ne_top n c₂ one_pos),
      ← euclideanPerimeter_def, ← euclideanPerimeter_def, euclideanPerimeter_ball_eq n c₁ one_pos,
      euclideanPerimeter_ball_eq n c₂ one_pos]
    ring
  have hhk : ((n : ℝ) + 1) * euclideanVolume n Ω =
      heintzeKarcherIntegral n Ω (fun _ ↦ (n : ℝ)) := by
    rw [heintzeKarcherIntegral_def, div_self (Nat.cast_pos.mpr hn).ne', setIntegral_const,
      Measure.real_def, smul_eq_mul, mul_one, ← euclideanPerimeter_def, hper, hvol,
      unitBallPerimeter_eq_succ_mul_unitBallVolume]
    ring
  have hnot_ball : ¬ IsOpenBall Ω := by
    rintro ⟨c, r, -, hEq⟩
    have hconn : IsPreconnected Ω := hEq ▸ (convex_ball c r).isPreconnected
    rcases hconn (ball c₁ 1) (ball c₂ 1) isOpen_ball isOpen_ball Subset.rfl
      ⟨c₁, Or.inl (mem_ball_self one_pos), mem_ball_self one_pos⟩
      ⟨c₂, Or.inr (mem_ball_self one_pos), mem_ball_self one_pos⟩ with ⟨y, -, hy₁, hy₂⟩
    exact Set.disjoint_left.mp hdisj_cl (subset_closure hy₁) (subset_closure hy₂)
  exact ⟨hc2, hmc, fun _ _ ↦ Nat.cast_pos.mpr hn, hhk, hnot_ball⟩

/-- Dimension sharpness for Almgren's equality characterization: in dimension `n = 0` (`ℝ^1`), the
open ball `Ω := Metric.ball 0 (1 / 2)` is a `C^2` bounded domain with mean curvature `H ≡ 0 ≤ 0`
and `euclideanPerimeter 0 Ω = unitBallPerimeter 0`, yet `Ω ≠ Metric.ball c 1` for every `c`. -/
theorem almgren_equality_counterexample_dim_zero :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 (1 / 2)
    IsC2BoundedDomain 0 Ω ∧
      HasMeanCurvature Ω (fun x ↦ (1 / 2 : ℝ)⁻¹ • x) (fun _ ↦ 0) ∧
      (∀ x ∈ frontier Ω, (0 : ℝ) ≤ (0 : ℕ)) ∧
      euclideanPerimeter 0 Ω = unitBallPerimeter 0 ∧
      ∀ c : EuclideanSpace ℝ (Fin 1), Ω ≠ ball c 1 := by
  intro Ω; dsimp only [Ω]
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨isC2BoundedDomain_ball 0 0 hr, by simpa using hasMeanCurvature_ball 0 0 hr,
    fun _ _ ↦ by simp, by simpa using euclideanPerimeter_ball_eq 0 (0 : Euc[1]) hr,
    fun c heq ↦ ?_⟩
  have hvol := congrArg (euclideanVolume 0) heq
  rw [euclideanVolume_ball_eq 0 (0 : Euc[1]) hr, euclideanVolume_ball_eq 0 c one_pos] at hvol
  linarith [unitBallVolume_pos 0]

/-! ### 3. Minkowski Identities, Heintze–Karcher–Ros, and Almgren's Principle -/

/-- **Minkowski Flux Identities and the Heintze–Karcher–Ros Inequality**
(Heintze–Karcher 1978, *Ann. Sci. Éc. Norm. Supér.* 11, 451–470; Ros 1987, *Rev. Mat. Iberoam.* 3,
447–453): for `n ≥ 1` and any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with outward unit normal `ν`
and unnormalized mean curvature `H`,
1. `(n + 1) |Ω| = ∫_{∂Ω} ⟨x, ν(x)⟩ dℋ^n`,
2. `n P(Ω) = ∫_{∂Ω} H(x) ⟨x, ν(x)⟩ dℋ^n`, and
3. if `H > 0` on `∂Ω`, then `(n + 1) |Ω| ≤ ∫_{∂Ω} (n / H(x)) dℋ^n`, with equality on connected
   domains forcing `Ω` to be an open Euclidean ball. -/
theorem heintze_karcher_ros {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H) :
    (((n : ℝ) + 1) * euclideanVolume n Ω =
      ∫ x in frontier Ω, inner ℝ x (ν x) ∂μHE[n]) ∧
    ((n : ℝ) * euclideanPerimeter n Ω =
      ∫ x in frontier Ω, H x * inner ℝ x (ν x) ∂μHE[n]) ∧
    ((∀ x ∈ frontier Ω, 0 < H x) →
      ((n : ℝ) + 1) * euclideanVolume n Ω ≤ heintzeKarcherIntegral n Ω H ∧
      (IsPreconnected Ω →
        ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H →
        IsOpenBall Ω)) := by
  refine ⟨first_minkowski_c2BoundedOpen hn hΩ hH.1, ?_,
    fun hH_pos ↦ PaperLib.HypersurfaceRigidity.heintze_karcher_ros_core hn hΩ hH hH_pos⟩
  have h2 := second_anisotropic_minkowski_c2BoundedOpen hn
    (isAnisotropicNorm_norm (E := Euc[n + 1]))
    (isUniformlyConvexSq_norm (E := Euc[n + 1]))
    hΩ (hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature hH)
  rwa [(hΩ.anisotropicPerimeter_norm_eq hH.1).1] at h2

/-- **Almgren's Mean-Curvature Isoperimetric Principle** (Almgren 1986, *Indiana Univ. Math. J.*
35, 451–547; Kleiner 1992, *Invent. Math.* 108, 37–47): for `n ≥ 1` and any `C^2` bounded open set
`Ω ⊆ ℝ^{n+1}` whose unnormalized mean curvature satisfies `H(x) ≤ n` for all `x ∈ ∂Ω`, one has
`P(B_1) ≤ P(Ω)`, with equality if and only if `Ω = B_1(c)` for some `c ∈ ℝ^{n+1}`. -/
theorem almgren_isoperimetric_principle {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_le : ∀ x ∈ frontier Ω, H x ≤ (n : ℝ)) :
    unitBallPerimeter n ≤ euclideanPerimeter n Ω ∧
      (euclideanPerimeter n Ω = unitBallPerimeter n ↔
        ∃ c : EuclideanSpace ℝ (Fin (n + 1)), Ω = Metric.ball c 1) :=
  PaperLib.HypersurfaceRigidity.almgren_isoperimetric_core hn hΩ hH hH_le

/-! ### 4. Consequences: Minkowski, Alexandrov, Hopf, and Almgren -/

/-- First Minkowski / position-divergence identity `(n + 1) |Ω| = ∫_{∂Ω} ⟨x, ν(x)⟩ dℋ^n` on any
`C^2` bounded open set (`n ≥ 1`). -/
theorem minkowski_first_identity {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) (hν : IsOutwardUnitNormal Ω ν) :
    ((n : ℝ) + 1) * euclideanVolume n Ω = ∫ x in frontier Ω, inner ℝ x (ν x) ∂μHE[n] := by
  rcases hΩ.exists_hasMeanCurvature with ⟨ν', H', hH'⟩
  exact (heintze_karcher_ros hn hΩ hH').1.trans
    (setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
      rw [hH'.1.eqOn_frontier hν hx])

/-- Second Minkowski identity `n P(Ω) = ∫_{∂Ω} H(x) ⟨x, ν(x)⟩ dℋ^n` on any `C^2` bounded open set
(`n ≥ 1`). -/
theorem minkowski_second_identity {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H) :
    (n : ℝ) * euclideanPerimeter n Ω = ∫ x in frontier Ω, H x * inner ℝ x (ν x) ∂μHE[n] :=
  (heintze_karcher_ros hn hΩ hH).2.1

/-- The Heintze–Karcher–Ros inequality `(n + 1) |Ω| ≤ ∫_{∂Ω} (n / H) dℋ^n` on any `C^2` bounded
open set (`n ≥ 1`) with `H > 0` on `∂Ω`. -/
theorem heintzeKarcher_inequality {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_pos : ∀ x ∈ frontier Ω, 0 < H x) :
    ((n : ℝ) + 1) * euclideanVolume n Ω ≤ heintzeKarcherIntegral n Ω H :=
  ((heintze_karcher_ros hn hΩ hH).2.2 hH_pos).1

/-- Heintze–Karcher–Ros equality characterization: on a `C^2` bounded connected domain (`n ≥ 1`)
with `H > 0` on `∂Ω`, `(n + 1) |Ω| = ∫_{∂Ω} (n / H) dℋ^n` holds if and only if `Ω` is an open
Euclidean ball. -/
theorem heintzeKarcher_eq_iff_isOpenBall {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_pos : ∀ x ∈ frontier Ω, 0 < H x) :
    ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H ↔ IsOpenBall Ω :=
  ⟨((heintze_karcher_ros hn (isC2BoundedOpen_of_isC2BoundedDomain hΩ) hH).2.2 hH_pos).2 hΩ.2.2.2.1,
    fun hball ↦ (heintzeKarcher_eq_of_isOpenBall hn hball hH).1⟩

/-- Equivalence of Heintze–Karcher equality and existence of a torsion potential satisfying the
Ros–Reilly equality conditions on any `C^2` bounded connected domain (`n ≥ 1`) with `H > 0`. -/
theorem heintzeKarcher_eq_iff_exists_torsion_rosReilly {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_pos : ∀ x ∈ frontier Ω, 0 < H x) :
    ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H ↔
      ∃ f, IsTorsionPotential Ω f ∧ SatisfiesRosReillyEquality n Ω f :=
  (heintzeKarcher_eq_iff_isOpenBall hn hΩ hH hH_pos).trans
    (exists_torsion_satisfiesRosReillyEquality_iff_isOpenBall hn hΩ).symm

/-- Nonnegativity of the Heintze–Karcher deficit `0 ≤ η(Ω)` on any `C^2` bounded open set (`n ≥ 1`)
with positive mean curvature `H > 0` on `∂Ω`. -/
theorem heintzeKarcherDeficit_nonneg {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_pos : ∀ x ∈ frontier Ω, 0 < H x) :
    0 ≤ heintzeKarcherDeficit n Ω H := by
  have hle := heintzeKarcher_inequality hn hΩ hH hH_pos
  have hpos : 0 < heintzeKarcherIntegral n Ω H :=
    lt_of_lt_of_le (mul_pos (by positivity) hΩ.euclideanVolume_pos) hle
  exact (heintzeKarcherDeficit_nonneg_iff n hpos).mpr hle

/-- Zero Heintze–Karcher deficit characterization on `C^2` bounded connected domains (`n ≥ 1`,
`H > 0`): `η(Ω) = 0` holds if and only if `Ω` is an open Euclidean ball. -/
theorem heintzeKarcherDeficit_eq_zero_iff_isOpenBall {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_pos : ∀ x ∈ frontier Ω, 0 < H x) :
    heintzeKarcherDeficit n Ω H = 0 ↔ IsOpenBall Ω := by
  have hΩ' := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  have hpos : 0 < heintzeKarcherIntegral n Ω H :=
    lt_of_lt_of_le (mul_pos (by positivity) hΩ'.euclideanVolume_pos)
      (heintzeKarcher_inequality hn hΩ' hH hH_pos)
  rw [heintzeKarcherDeficit_eq_zero_iff n hpos, eq_comm]
  exact heintzeKarcher_eq_iff_isOpenBall hn hΩ hH hH_pos

/-- **Alexandrov's Soap Bubble Rigidity** (Alexandrov 1962, Ros 1987): every `C^2` bounded
connected domain `Ω ⊆ ℝ^{n+1}` (`n ≥ 1`) with constant mean curvature on `∂Ω` (with no a priori
sign hypothesis) is an open Euclidean ball. -/
theorem alexandrov_soap_bubble_rigidity {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H)
    (hconst : ∃ c : ℝ, ∀ x ∈ frontier Ω, H x = c) : IsOpenBall Ω := by
  have hΩ' : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  rcases hconst with ⟨c, hc⟩
  rcases hΩ'.exists_pos_meanCurvature hn hH with ⟨x₀, hx₀, hx₀_pos⟩
  have hc_pos : 0 < c := hc x₀ hx₀ ▸ hx₀_pos
  have hH_pos : ∀ x ∈ frontier Ω, 0 < H x := fun x hx ↦ (hc x hx).symm ▸ hc_pos
  have hm1 := minkowski_first_identity hn hΩ' hH.1
  have hm2 := minkowski_second_identity hn hΩ' hH
  have hm2' : (n : ℝ) * euclideanPerimeter n Ω = c * (((n : ℝ) + 1) * euclideanVolume n Ω) := by
    rw [hm2, setIntegral_congr_fun isClosed_frontier.measurableSet (fun x hx ↦ by rw [hc x hx]),
      integral_const_mul, ← hm1]
  have hhk : ((n : ℝ) + 1) * euclideanVolume n Ω = heintzeKarcherIntegral n Ω H := by
    rw [heintzeKarcherIntegral_def, setIntegral_congr_fun isClosed_frontier.measurableSet
      (fun x hx ↦ by rw [hc x hx]), setIntegral_const, Measure.real_def, smul_eq_mul,
      ← euclideanPerimeter_def]
    field_simp [hc_pos.ne']
    linarith [hm2']
  exact (heintzeKarcher_eq_iff_isOpenBall hn hΩ hH hH_pos).mp hhk

/-- Alexandrov's soap bubble characterization: a `C^2` bounded connected domain `Ω ⊆ ℝ^{n+1}`
(`n ≥ 1`) admits constant mean curvature along `∂Ω` if and only if `Ω` is an open Euclidean
ball. -/
theorem alexandrov_soap_bubble {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedDomain n Ω) :
    (∃ ν H, HasMeanCurvature Ω ν H ∧ ∃ c : ℝ, ∀ x ∈ frontier Ω, H x = c) ↔ IsOpenBall Ω :=
  ⟨fun ⟨_, _, hH, hconst⟩ ↦ alexandrov_soap_bubble_rigidity hn hΩ hH hconst,
    fun hball ↦ (exists_const_hasMeanCurvature_of_isOpenBall hball).2.2⟩

/-- Fixed-`(ν, H)` Alexandrov characterization: for any `C^2` bounded connected domain
`Ω ⊆ ℝ^{n+1}` (`n ≥ 1`) with `HasMeanCurvature Ω ν H`, `H` is constant on `∂Ω` if and only if `Ω`
is an open Euclidean ball. -/
theorem const_meanCurvature_iff_isOpenBall {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H) :
    (∃ c : ℝ, ∀ x ∈ frontier Ω, H x = c) ↔ IsOpenBall Ω := by
  refine ⟨alexandrov_soap_bubble_rigidity hn hΩ hH, ?_⟩
  rintro ⟨c, r, hr, rfl⟩
  exact ⟨(n : ℝ) / r, hasMeanCurvature_ball_unique n c hr hH⟩

/-- Spherical-frontier Alexandrov characterization: for any `C^2` bounded connected domain
`Ω ⊆ ℝ^{n+1}` (`n ≥ 1`) with `HasMeanCurvature Ω ν H`, `H` is constant on `∂Ω` if and only if
`frontier Ω` is a Euclidean sphere. -/
theorem const_meanCurvature_iff_isSphere_frontier {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H) :
    (∃ c : ℝ, ∀ x ∈ frontier Ω, H x = c) ↔ IsSphere (frontier Ω) :=
  (const_meanCurvature_iff_isOpenBall hn hΩ hH).trans
    ⟨isSphere_frontier_of_isOpenBall, isOpenBall_of_isC2BoundedDomain_of_isSphere_frontier hΩ⟩

/-- Zero almost-CMC deficit characterization: for any `C^2` bounded connected domain `Ω ⊆ ℝ^{n+1}`
(`n ≥ 1`) with `HasMeanCurvature Ω ν H`, one has `cmcDeficit n Ω H = 0` if and only if `Ω` is an
open Euclidean ball. -/
theorem cmcDeficit_eq_zero_iff_isOpenBall {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H) :
    cmcDeficit n Ω H = 0 ↔ IsOpenBall Ω := by
  rw [(isC2BoundedOpen_of_isC2BoundedDomain hΩ).cmcDeficit_eq_zero_iff hn hH]
  refine ⟨fun hconst ↦ alexandrov_soap_bubble_rigidity hn hΩ hH ⟨_, hconst⟩, ?_⟩
  rintro ⟨c, r, hr, rfl⟩
  rw [referenceMeanCurvature_ball n c hr]
  exact hasMeanCurvature_ball_unique n c hr hH

/-- Embedded case of Hopf's conjecture via Alexandrov's soap bubble theorem: if `e : M ≃ₜ ∂Ω`
parametrizes the boundary of a `C^2` bounded connected domain `Ω ⊆ ℝ^{n+1}` (`n ≥ 1`) with constant
mean curvature, then `Subtype.val ∘ e` is an embedded Euclidean sphere image. -/
theorem isEmbeddedSphereImage_of_const_meanCurvature {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [TopologicalSpace M] {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]}
    {H : Euc[n + 1] → ℝ} (hΩ : IsC2BoundedDomain n Ω) (hH : HasMeanCurvature Ω ν H)
    (e : M ≃ₜ frontier Ω) (hconst : ∃ c : ℝ, ∀ p : M, H (e p : Euc[n + 1]) = c) :
    IsEmbeddedSphereImage (fun p : M ↦ (e p : Euc[n + 1])) := by
  rcases hconst with ⟨c, hc⟩
  have hfr_const : ∀ x ∈ frontier Ω, H x = c := fun x hx ↦ by simpa using hc (e.symm ⟨x, hx⟩)
  have hrange : range (fun p : M ↦ (e p : Euc[n + 1])) = frontier Ω := by
    ext x; simp only [mem_range]
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (e p).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨Subtype.val_injective.comp e.injective, ?_⟩
  rw [hrange]
  exact isSphere_frontier_of_isOpenBall (alexandrov_soap_bubble_rigidity hn hΩ hH ⟨c, hfr_const⟩)

/-- Normalized mean-curvature formulation of Almgren's isoperimetric principle: for `n ≥ 1` and any
`C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with normalized mean curvature `H ≤ 1` on `∂Ω`, one has
`P(B_1) ≤ P(Ω)`, with equality if and only if `Ω = B_1(c)` for some `c ∈ ℝ^{n+1}`. -/
theorem almgren_isoperimetric_normalized {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasNormalizedMeanCurvature n Ω ν H)
    (hH_le : ∀ x ∈ frontier Ω, H x ≤ 1) :
    unitBallPerimeter n ≤ euclideanPerimeter n Ω ∧
      (euclideanPerimeter n Ω = unitBallPerimeter n ↔ ∃ c : Euc[n + 1], Ω = ball c 1) := by
  rw [hasNormalizedMeanCurvature_iff] at hH
  exact almgren_isoperimetric_principle hn hΩ hH fun x hx ↦ by
    simpa using mul_le_mul_of_nonneg_left (hH_le x hx) (Nat.cast_nonneg n)

end HypersurfaceRigidity
