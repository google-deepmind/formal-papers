module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.StandardGNS

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Central Support, Generalized Projection Comparison, and Abelian Projections in MASAs

This module develops the projection-algebra and corner-reduction machinery needed for Popa's
intertwining-by-bimodules MASA reduction without matrix algebras or Gelfand theory:

## Main declarations

* `PaperLib.Analysis.OperatorAlgebraClassification.centralSupport`: the central support projection
  `z(e) ∈ Z(N)` of an element
  `e ∈ N`, together with its characterization, monotonicity, and Murray–von Neumann invariance.
* `VonNeumannAlgebra.generalized_projection_comparison`: for any two projections `e, f ∈ N`,
  there exists a central projection `z ∈ Z(N)` with `z e ≾ z f` and `(1 - z) f ≾ (1 - z) e`.
* `VonNeumannAlgebra.centralSupport_mul_abelian_eq` and
  `VonNeumannAlgebra.murrayVonNeumannEquiv_of_abelian_centralSupport`: any two abelian projections
  with `z(r) ≤ z(q₀)` satisfy `r ~ z(r) q₀`.
* `VonNeumannAlgebra.exists_masa_of_isAbelian`: every abelian von Neumann subalgebra of `N`
  extends to a MASA of `N`.
* `VonNeumannAlgebra.exists_abelian_proj_in_masa_of_abelian_sum`: if `N` carries a faithful
  tracial positive linear functional and `1` is a finite sum of abelian projections, then every
  MASA of `N` contains a nonzero abelian projection of `N`.
* `VonNeumannAlgebra.exists_central_sum_abelian_of_abelian_proj`: given a faithful tracial
  positive linear functional and a nonzero abelian projection `q₀ ∈ N`, there is a nonzero central
  projection `z ≤ z(q₀)` that is a finite sum of abelian projections.
* `VonNeumannAlgebra.exists_partialIsometry_from_abelian_to_masa`: given a faithful tracial
  positive linear functional, a nonzero abelian projection `q₀ ∈ N`, and a MASA `B₁ ≤ N`, there
  exists a nonzero partial isometry `u ∈ N` with `u u⋆ ≤ q₀` and `u⋆ u ∈ B₁`.
-/

@[expose] public section
open scoped InnerProductSpace ComplexOrder Pointwise
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Central Support, Generalized Comparison, and Abelian Projections -/

section CentralSupportAndComparison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma isStarProjection_coe_val' {N : VonNeumannAlgebra H} {p : N}
    (hp : IsStarProjection p) : IsStarProjection (p : H →L[ℂ] H) :=
  ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩

/-- In a concrete von Neumann algebra `N`, `u` is a partial isometry if `star u * u` is a
`*`-projection. -/
lemma isPartialIsometry_of_isStarProjection_star_mul_self {N : VonNeumannAlgebra H} {u : N}
    (h : IsStarProjection (star u * u)) : IsStarPartialIsometry u :=
  isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr h
private lemma isStarProjection_mul_central {N : VonNeumannAlgebra H} {z p : N}
    (hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    IsStarProjection (z * p) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc p z p, hz.mul_comm p, mul_assoc z p p,
      ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq, hp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_mul, hp.isSelfAdjoint.star_eq,
      hz.isStarProjection.isSelfAdjoint.star_eq, hz.mul_comm p]⟩
private lemma isCentralStarProjection_one_sub {N : VonNeumannAlgebra H} {z : N}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun a ↦ by
    rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm a]⟩
private lemma isCentralStarProjection_mul {N : VonNeumannAlgebra H} {z₁ z₂ : N}
    (hz₁ : StarProjection.IsCentralStarProjection z₁)
    (hz₂ : StarProjection.IsCentralStarProjection z₂) :
    StarProjection.IsCentralStarProjection (z₁ * z₂) :=
  ⟨isStarProjection_mul_central hz₁ hz₂.isStarProjection, fun a ↦ by
    rw [← mul_assoc, hz₁.mul_comm a, mul_assoc, hz₂.mul_comm a, ← mul_assoc]⟩
private lemma projLe_antisymm' {N : VonNeumannAlgebra H} {p q : N}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : StarProjection.ProjLe p q) (hqp : StarProjection.ProjLe q p) : p = q := by
  have h1 : p * q = p := hpq.mul_eq
  have h2 : p * q = q := hqp.mul_eq_right hq hp
  exact h1.symm.trans h2
private lemma projLe_mul_central {N : VonNeumannAlgebra H} {z p : N}
    (_hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    StarProjection.ProjLe (z * p) p := by
  rw [StarProjection.projLe_iff, mul_assoc, hp.isIdempotentElem.eq]
private lemma projLe_mul_central_left {N : VonNeumannAlgebra H} {z p : N}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.ProjLe (z * p) z := by
  rw [StarProjection.projLe_iff, mul_assoc, hz.mul_comm p, ← mul_assoc,
    hz.isStarProjection.isIdempotentElem.eq]
private lemma murrayVonNeumannSubequiv_mul_central {N : VonNeumannAlgebra H} {z e f : N}
    (hz : StarProjection.IsCentralStarProjection z)
    (h : StarProjection.MurrayVonNeumannSubequiv e f) :
    StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f) := by
  obtain ⟨r, hr, hrf, ⟨v, hv1, hv2⟩⟩ := h
  refine ⟨z * r, isStarProjection_mul_central hz hr, ?_, ⟨z * v, ?_, ?_⟩⟩
  · rw [StarProjection.projLe_iff, mul_assoc z r, ← mul_assoc r z f, hz.mul_comm r,
      mul_assoc z r f, ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq, hrf.mul_eq]
  · rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc z z v,
      hz.isStarProjection.isIdempotentElem.eq, ← mul_assoc, hz.mul_comm (star v), mul_assoc, hv1]
  · rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq, mul_assoc z v,
      ← mul_assoc v (star v) z, hz.mul_comm (v * star v), ← mul_assoc,
      hz.isStarProjection.isIdempotentElem.eq, hv2]

/-- The closed linear span of `{a e x | a ∈ N, x ∈ H}` defining the central support of `e ∈ N`. -/
def centralSupportSubspace (N : VonNeumannAlgebra H) (e : N) : Submodule ℂ H :=
  (Submodule.span ℂ {v : H | ∃ a : N, ∃ x : H, v = a.val (e.val x)}).topologicalClosure

/-- Completeness of the closed central-support subspace `centralSupportSubspace N e`. -/
instance instCompleteSpaceCentralSupportSubspace (N : VonNeumannAlgebra H) (e : N) :
    CompleteSpace (centralSupportSubspace N e) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Existence of the orthogonal projection onto `centralSupportSubspace N e`. -/
instance instHasOrthogonalProjectionCentralSupportSubspace (N : VonNeumannAlgebra H)
    (e : N) : (centralSupportSubspace N e).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (centralSupportSubspace N e)

/-- The orthogonal projection onto `centralSupportSubspace N e` lies in `N` and in `N'`. -/
lemma centralSupportSubspace_starProjection_mem (N : VonNeumannAlgebra H) (e : N) :
    (centralSupportSubspace N e).starProjection ∈ N ∧
      (centralSupportSubspace N e).starProjection ∈ N.commutant := by
  let S₀ : Set H := {v | ∃ a : N, ∃ x : H, v = a.val (e.val x)}
  let K : Submodule ℂ H := centralSupportSubspace N e
  have hcl {T : H →L[ℂ] H} (hS : ∀ y ∈ S₀, T y ∈ Submodule.span ℂ S₀) :
      K ∈ Module.End.invtSubmodule (T : Module.End ℂ H) := (Module.End.mem_invtSubmodule _).mpr <|
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun y hy ↦ (Submodule.span ℂ S₀).le_topologicalClosure (hS y hy))
      ((Submodule.span ℂ S₀).isClosed_topologicalClosure.preimage T.continuous)
  have hinvN {T : H →L[ℂ] H} (hTN : T ∈ N) := hcl (T := T) fun _ ⟨a, v, hv⟩ ↦
    hv ▸ Submodule.subset_span ⟨⟨T, hTN⟩ * a, v, rfl⟩
  have hinvC {B : H →L[ℂ] H} (hB : B ∈ N.commutant) := hcl (T := B) fun _ ⟨a, v, hv⟩ ↦
    hv ▸ Submodule.subset_span ⟨a, B v,
      (show B (a.val (e.val v)) = a.val (B (e.val v)) from
        (DFunLike.congr_fun (mem_commutant_iff.mp hB a.val a.property) (e.val v)).symm).trans
        (congrArg a.val (DFunLike.congr_fun (mem_commutant_iff.mp hB e.val e.property) v).symm)⟩
  let Z : H →L[ℂ] H := K.starProjection
  have hred {T : H →L[ℂ] H} (h1 : K ∈ Module.End.invtSubmodule (T : Module.End ℂ H))
      (h2 : K ∈ Module.End.invtSubmodule ((star T : H →L[ℂ] H) : Module.End ℂ H)) :
      T * Z = Z * T := (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨h1, by simpa [← ContinuousLinearMap.star_eq_adjoint] using h2⟩)).eq.symm
  have hZc : Z ∈ N.commutant := mem_commutant_iff.mpr fun _ hT ↦
    hred (hinvN hT) (hinvN (star_mem hT))
  have hZn : Z ∈ N := N.commutant_commutant ▸ mem_commutant_iff.mpr fun _ hB ↦
    hred (hinvC hB) (hinvC (star_mem hB))
  exact ⟨hZn, hZc⟩

/-- The **central support** `z(e) ∈ Z(N)` of an element `e` in a concrete von Neumann algebra `N`:
the orthogonal projection onto the closed linear span of `{a e x | a ∈ N, x ∈ H}`. -/
noncomputable def _root_.PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
  (N : VonNeumannAlgebra H) (e : N) : N :=
  ⟨(centralSupportSubspace N e).starProjection,
    (centralSupportSubspace_starProjection_mem N e).1⟩

/-- The central support `centralSupport N e` is a central `*`-projection of `N`. -/
theorem isCentralStarProjection_centralSupport (N : VonNeumannAlgebra H) (e : N) :
    StarProjection.IsCentralStarProjection
      (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e) :=
  ⟨⟨Subtype.ext
      (isStarProjection_starProjection (U := centralSupportSubspace N e)).isIdempotentElem.eq,
    Subtype.ext
      (isStarProjection_starProjection (U := centralSupportSubspace N e)).isSelfAdjoint.star_eq⟩,
    fun a ↦ Subtype.ext (mem_commutant_iff.mp
      (centralSupportSubspace_starProjection_mem N e).2 a.val a.property)⟩

/-- Every element `e ∈ N` is fixed by left multiplication by its central support `z(e)`. -/
theorem mul_centralSupport_eq_self (N : VonNeumannAlgebra H) (e : N) :
    PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e * e = e := by
  apply Subtype.ext
  ext x
  change (centralSupportSubspace N e).starProjection (e.val x) = e.val x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, x, by simp⟩))

/-- Every `*`-projection `e ∈ N` satisfies `e ≤_proj centralSupport N e`. -/
theorem projLe_centralSupport (N : VonNeumannAlgebra H) {e : N} (_he : IsStarProjection e) :
    StarProjection.ProjLe e (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e) :=
      by
  rw [StarProjection.projLe_iff, (isCentralStarProjection_centralSupport N e).mul_comm e]
  exact mul_centralSupport_eq_self N e

/-- If a projection `f ∈ N` satisfies `f * a * e = 0` for all `a ∈ N`, then
`f * centralSupport N e = 0`. -/
theorem mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero (N : VonNeumannAlgebra H)
    {e f : N} (hf : IsStarProjection f) (hzero : ∀ a : N, f * a * e = 0) :
    f * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e = 0 := by
  rw [(isCentralStarProjection_centralSupport N e).mul_comm f]
  apply Subtype.ext
  ext y
  change (centralSupportSubspace N e).starProjection (f.val y) = 0
  have hfy : f.val y ∈ (centralSupportSubspace N e)ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun u hu ↦
    closure_minimal (fun v hv ↦ Submodule.span_induction (p := fun w _ ↦ ⟪w, f.val y⟫_ℂ = 0)
      (by rintro _ ⟨a, x, rfl⟩
          rw [← (isStarProjection_coe_val' hf).isSelfAdjoint.star_eq,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          change ⟪(f * a * e).val x, y⟫_ℂ = 0
          rw [congrArg Subtype.val (hzero a)]; simp)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c _ _ hw ↦ by rw [inner_smul_left, hw, mul_zero]) hv)
      (isClosed_singleton.preimage (continuous_id.inner continuous_const)) hu
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (centralSupportSubspace N e).zero_mem
    fun w hw ↦ by rw [sub_zero]; exact (Submodule.mem_orthogonal' _ _).mp hfy w hw

/-- The central support of `e` vanishes if and only if `e = 0`. -/
theorem _root_.PaperLib.Analysis.OperatorAlgebraClassification.centralSupport_eq_zero_iff
  (N : VonNeumannAlgebra H) (e : N) :
    PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e = 0 ↔ e = 0 := by
  constructor
  · intro h0
    rw [← mul_centralSupport_eq_self N e, h0, zero_mul]
  · intro he0
    subst he0
    have hsub : centralSupportSubspace N (0 : N) = ⊥ := by
      refine le_antisymm ?_ bot_le
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) isClosed_singleton
      rintro _ ⟨a, x, rfl⟩
      simp
    apply Subtype.ext
    ext x
    have hx : (centralSupportSubspace N (0 : N)).starProjection x ∈ (⊥ : Submodule ℂ H) :=
      hsub.le (Submodule.starProjection_apply_mem _ x)
    exact (Submodule.mem_bot ℂ).mp hx

/-- Any central projection `z` fixing `e` (`z * e = e`) dominates `centralSupport N e`. -/
theorem projLe_central_of_mul_eq_self (N : VonNeumannAlgebra H) {e z : N}
    (hz : StarProjection.IsCentralStarProjection z) (hze : z * e = e) :
    StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e) z :=
      by
  rw [StarProjection.projLe_iff]
  apply Subtype.ext
  change (centralSupportSubspace N e).starProjection * z.val =
    (centralSupportSubspace N e).starProjection
  rw [← starProjection_cornerSubspace_eq (isStarProjection_coe_val' hz.isStarProjection)]
  refine (Submodule.projLe_starProjection_iff.mpr ?_).mul_eq
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_cornerSubspace z.val)
  rintro _ ⟨a, x, rfl⟩
  rw [SetLike.mem_coe, mem_cornerSubspace_iff]
  have hcomm : z.val (a.val (e.val x)) = a.val (z.val (e.val x)) :=
    (DFunLike.congr_fun (congrArg Subtype.val (hz.mul_comm a)) (e.val x)).symm
  rw [hcomm]
  exact congrArg a.val (DFunLike.congr_fun (congrArg Subtype.val hze) x)

/-- Central support is monotone with respect to projection order. -/
theorem centralSupport_mono_projLe (N : VonNeumannAlgebra H) {e f : N}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hle : StarProjection.ProjLe e f) :
    StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e)
      (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f) := by
  refine projLe_central_of_mul_eq_self N (isCentralStarProjection_centralSupport N f) ?_
  calc PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f * e
      = PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f * (f * e) := by
        rw [hle.mul_eq_right he hf]
    _ = (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f * f) * e := by
      rw [mul_assoc]
    _ = f * e := by rw [mul_centralSupport_eq_self N f]
    _ = e := hle.mul_eq_right he hf

/-- Murray–von Neumann equivalent projections have the same central support. -/
theorem centralSupport_eq_of_murrayVonNeumannEquiv (N : VonNeumannAlgebra H) {e f : N}
    (_he : IsStarProjection e) (_hf : IsStarProjection f)
    (heq : StarProjection.MurrayVonNeumannEquiv e f) :
    PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e
      = PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f := by
  have hle_dir : ∀ {p q : N}, StarProjection.MurrayVonNeumannEquiv p q →
      StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q)
        (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N p) := by
    rintro p q ⟨v, rfl, rfl⟩
    let z : N := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N (star v * v)
    have hz : StarProjection.IsCentralStarProjection z :=
      isCentralStarProjection_centralSupport N (star v * v)
    have h1z : StarProjection.IsCentralStarProjection (1 - z) :=
      isCentralStarProjection_one_sub hz
    have h0 : star ((1 - z) * v) * ((1 - z) * v) = 0 := by
      calc star ((1 - z) * v) * ((1 - z) * v)
          = star v * ((1 - z) * (1 - z)) * v := by
            rw [star_mul, h1z.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = (1 - z) * (star v * v) := by
            rw [h1z.isStarProjection.isIdempotentElem.eq, h1z.mul_comm (star v), mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, mul_centralSupport_eq_self, sub_self]
    have hv : (1 - z) * v = 0 := star_mul_self_eq_zero.mp h0
    have hzv : z * v = v := by
      have : v - z * v = 0 := by simpa [sub_mul] using hv
      exact (sub_eq_zero.mp this).symm
    refine projLe_central_of_mul_eq_self N hz ?_
    rw [← mul_assoc, hzv]
  exact projLe_antisymm' (isCentralStarProjection_centralSupport N e).isStarProjection
    (isCentralStarProjection_centralSupport N f).isStarProjection
    (hle_dir heq.symm) (hle_dir heq)

/-- Central support commutes with multiplication by a central projection:
`z(z₀ e) = z₀ z(e)`. -/
theorem centralSupport_mul_central (N : VonNeumannAlgebra H) {z e : N}
    (hz : StarProjection.IsCentralStarProjection z) :
    PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N (z * e) = z
      * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e := by
  have hzc := isCentralStarProjection_mul hz (isCentralStarProjection_centralSupport N e)
  have hle1 : StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
    N (z * e)) (z * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e) := by
    refine projLe_central_of_mul_eq_self N hzc ?_
    rw [mul_assoc,
      ← mul_assoc (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e) z e,
      hz.mul_comm (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e),
        mul_assoc z (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e) e,
      ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq, mul_centralSupport_eq_self N e]
  have
    hle2 : StarProjection.ProjLe (z * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
    N e) (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N (z * e)) := by
    let c : N := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N (z * e)
    have hc : StarProjection.IsCentralStarProjection c :=
      isCentralStarProjection_centralSupport N (z * e)
    have hf : IsStarProjection (z * (1 - c)) :=
      isStarProjection_mul_central hz hc.isStarProjection.one_sub
    have hzero : ∀ a : N, (z * (1 - c)) * a * e = 0 := fun a ↦ by
      have h1c : StarProjection.IsCentralStarProjection (1 - c) :=
        isCentralStarProjection_one_sub hc
      calc (z * (1 - c)) * a * e
          = a * ((1 - c) * (z * e)) := by
            rw [mul_assoc z (1 - c) a, ← h1c.mul_comm a, ← mul_assoc z a (1 - c),
              ← hz.mul_comm a, mul_assoc a z, mul_assoc a, h1c.mul_comm z, mul_assoc (1 - c)]
        _ = a * 0 := by rw [sub_mul, one_mul, mul_centralSupport_eq_self N (z * e), sub_self]
        _ = 0 := mul_zero a
    have hprod := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero N hf hzero
    rw [StarProjection.projLe_iff]
    have hsub : z * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e - z * c
      * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e = 0 := by
      simpa [mul_sub, sub_mul, mul_assoc] using hprod
    have heq := sub_eq_zero.mp hsub
    rw [mul_assoc,
      ← hc.mul_comm (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N e), ←
      mul_assoc] at heq
    exact heq.symm
  exact projLe_antisymm' (isCentralStarProjection_centralSupport N (z * e)).isStarProjection
    hzc.isStarProjection hle1 hle2

/-- **Generalized Murray–von Neumann projection comparison** in any concrete von Neumann algebra
`N`: for any two `*`-projections `e, f ∈ N`, there exists a central `*`-projection `z ∈ Z(N)` with
`z * e ≾ z * f` and `(1 - z) * f ≾ (1 - z) * e`. -/
theorem generalized_projection_comparison (N : VonNeumannAlgebra H) {e f : N}
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    ∃ z : N, StarProjection.IsCentralStarProjection z ∧
      StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f) ∧
      StarProjection.MurrayVonNeumannSubequiv ((1 - z) * f) ((1 - z) * e) := by
  let P : Set (Set N) := {S | (∀ v ∈ S, IsStarPartialIsometry v ∧
      StarProjection.ProjLe (star v * v) e ∧ StarProjection.ProjLe (v * star v) f) ∧
    S.Pairwise fun v w ↦ (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hpiS : ∀ v ∈ S, IsStarPartialIsometry v := fun v hv ↦ (hSP.1 v hv).1
  let W : N := sotSumPartialIsometry hpiS hSP.2
  obtain ⟨hW_pi, hW_sum, hW_src_sum, hW_rng_sum, hW_mul_src, hW_rng_mul, _, _⟩ :=
    sotSumPartialIsometry_spec hpiS hSP.2
  have hW_le_e : StarProjection.ProjLe (star W * W) e := by
    rw [StarProjection.projLe_iff]
    apply Subtype.ext
    ext x
    have h1 : HasSum (fun v : S ↦ (star v.val.val * v.val.val) (e.val x))
        ((star W * W).val (e.val x)) := hW_src_sum (e.val x)
    have h2 : HasSum (fun v : S ↦ (star v.val.val * v.val.val) x)
        ((star W * W).val x) := hW_src_sum x
    have hterm : ∀ v : S,
        (star v.val.val * v.val.val) (e.val x) = (star v.val.val * v.val.val) x := fun v ↦
      DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.val v.property).2.1.mul_eq) x
    simp_rw [hterm] at h1
    exact h1.unique h2
  have hW_le_f : StarProjection.ProjLe (W * star W) f := by
    rw [StarProjection.projLe_iff]
    apply Subtype.ext
    ext x
    have h1 : HasSum (fun v : S ↦ (v.val.val * star v.val.val) (f.val x))
        ((W * star W).val (f.val x)) := hW_rng_sum (f.val x)
    have h2 : HasSum (fun v : S ↦ (v.val.val * star v.val.val) x)
        ((W * star W).val x) := hW_rng_sum x
    have hterm : ∀ v : S,
        (v.val.val * star v.val.val) (f.val x) = (v.val.val * star v.val.val) x := fun v ↦
      DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.val v.property).2.2.mul_eq) x
    simp_rw [hterm] at h1
    exact h1.unique h2
  have hv_le_src (v : S) : (star W * W) * (star v.val * v.val) = star v.val * v.val := by
    have h := congrArg (star W * ·) (hW_mul_src v)
    have hs : star W * v.val = star v.val * v.val := by
      have h1 := congrArg star (hW_rng_mul v)
      simp only [star_mul,
        (hSP.1 v.val v.property).1.isStarProjection_mul_star_self.isSelfAdjoint.star_eq] at h1
      calc star W * v.val = (star W * (v.val * star v.val)) * v.val := by
            rw [mul_assoc, (hSP.1 v.val v.property).1.mul_star_mul_self]
        _ = star v.val * v.val := by rw [h1]
    simpa [mul_assoc, hs] using h
  have hv_le_rng (v : S) : (W * star W) * (v.val * star v.val) = v.val * star v.val := by
    have h1 := congrArg star (hW_rng_mul v)
    simp only [star_mul,
      (hSP.1 v.val v.property).1.isStarProjection_mul_star_self.isSelfAdjoint.star_eq] at h1
    calc (W * star W) * (v.val * star v.val)
        = W * (star W * (v.val * star v.val)) := mul_assoc _ _ _
      _ = W * star v.val := by rw [h1]
      _ = W * ((star v.val * v.val) * star v.val) := by
          have h2 := congrArg star (hSP.1 v.val v.property).1.mul_star_mul_self
          simpa [star_mul, mul_assoc] using congrArg (W * ·) h2.symm
      _ = (W * (star v.val * v.val)) * star v.val := (mul_assoc _ _ _).symm
      _ = v.val * star v.val := by rw [hW_mul_src v]
  let e' : N := e - star W * W
  let f' : N := f - W * star W
  have he' : IsStarProjection e' :=
    hW_le_e.isStarProjection_sub hW_pi.isStarProjection_star_mul_self he
  have hf' : IsStarProjection f' :=
    hW_le_f.isStarProjection_sub hW_pi.isStarProjection_mul_star_self hf
  have hzero : ∀ a : N, f' * a * e' = 0 := fun a ↦ by
    by_contra ha
    let T : N := f' * a * e'
    let u : N := ⟨T.val.polarFactor, N.polarFactor_mem T.property⟩
    have hu_src_eq : (star u * u).val = T.val.kerᗮ.starProjection := by
      change star T.val.polarFactor * T.val.polarFactor = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        T.val.adjoint_polarFactor_comp_polarFactor]
    have hu_rng_eq : (u * star u).val = T.val.range.topologicalClosure.starProjection := by
      change T.val.polarFactor * star T.val.polarFactor = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        T.val.polarFactor_comp_adjoint_polarFactor]
    have hu_pi : IsStarPartialIsometry u :=
      isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr ⟨Subtype.ext <| by
        change (star u * u).val * (star u * u).val = (star u * u).val
        rw [hu_src_eq]; exact isStarProjection_starProjection.isIdempotentElem.eq,
        Subtype.ext <| by
        change star (star u * u).val = (star u * u).val
        rw [hu_src_eq]; exact isStarProjection_starProjection.isSelfAdjoint.star_eq⟩
    have hu_ne : u ≠ 0 := fun hu0 ↦ ha <| Subtype.ext <| by
      have hu0' : T.val.polarFactor = 0 := congrArg Subtype.val hu0
      rw [T.val.polarFactor_comp_modulus.symm, hu0']; simp
    have hu_src : StarProjection.ProjLe (star u * u) e' := by
      rw [StarProjection.projLe_iff]; apply Subtype.ext
      rw [MulMemClass.coe_mul, hu_src_eq,
        ← starProjection_cornerSubspace_eq (isStarProjection_coe_val' he')]
      refine T.val.kerᗮ.starProjection_comp_starProjection_of_le ?_
      have horth := Submodule.orthogonal_le (show (cornerSubspace e'.val)ᗮ ≤ T.val.ker from
        fun x hx ↦ by
          have he'x : e'.val x = 0 := by
            rw [← starProjection_cornerSubspace_eq (isStarProjection_coe_val' he')]
            exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
              (cornerSubspace e'.val).zero_mem fun y hy ↦ by
                rw [sub_zero]; exact (Submodule.mem_orthogonal' _ _).mp hx y hy
          change (f'.val * a.val) (e'.val x) = 0; rw [he'x, map_zero])
      rwa [Submodule.orthogonal_orthogonal_eq_closure,
        (isClosed_cornerSubspace e'.val).submodule_topologicalClosure_eq] at horth
    have hu_rng : StarProjection.ProjLe (u * star u) f' := by
      rw [StarProjection.projLe_iff]; apply Subtype.ext
      rw [MulMemClass.coe_mul, hu_rng_eq,
        ← starProjection_cornerSubspace_eq (isStarProjection_coe_val' hf')]
      refine T.val.range.topologicalClosure.starProjection_comp_starProjection_of_le
        (closure_minimal ?_ (isClosed_cornerSubspace f'.val))
      rintro _ ⟨x, rfl⟩; change T.val x ∈ cornerSubspace f'.val; rw [mem_cornerSubspace_iff]
      change (f'.val * (f'.val * a.val * e'.val)) x = (f'.val * a.val * e'.val) x
      rw [← mul_assoc, ← mul_assoc, (isStarProjection_coe_val' hf').isIdempotentElem.eq]
    have hsrc0 : (star u * u) * (star W * W) = 0 := by
      rw [← hu_src.mul_eq, mul_assoc, hW_le_e.sub_mul hW_pi.isStarProjection_star_mul_self he,
        mul_zero]
    have hrng0 : (u * star u) * (W * star W) = 0 := by
      rw [← hu_rng.mul_eq, mul_assoc, hW_le_f.sub_mul hW_pi.isStarProjection_mul_star_self hf,
        mul_zero]
    have horth_uv (v : S) :
        (star u * u) * (star v.val * v.val) = 0 ∧ (u * star u) * (v.val * star v.val) = 0 :=
      ⟨by rw [← hv_le_src v, ← mul_assoc, hsrc0, zero_mul],
       by rw [← hv_le_rng v, ← mul_assoc, hrng0, zero_mul]⟩
    have hu_not_mem : u ∉ S := fun huS ↦ by
      have h0 := (horth_uv ⟨u, huS⟩).1
      rw [hu_pi.isStarProjection_star_mul_self.isIdempotentElem.eq] at h0
      exact hu_ne (star_mul_self_eq_zero.mp h0)
    have hinsP : insert u S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro v (rfl | hvS)
        · exact ⟨hu_pi, hu_src.trans (by
              rw [StarProjection.projLe_iff, sub_mul, he.isIdempotentElem.eq, hW_le_e.mul_eq]),
            hu_rng.trans (by
              rw [StarProjection.projLe_iff, sub_mul, hf.isIdempotentElem.eq, hW_le_f.mul_eq])⟩
        · exact hSP.1 v hvS
      · rintro v (rfl | hv) w (rfl | hw) hne
        · exact absurd rfl hne
        · exact horth_uv ⟨w, hw⟩
        · have h := horth_uv ⟨v, hv⟩
          exact ⟨StarProjection.mul_eq_zero_symm_of_isStarProjection
            hu_pi.isStarProjection_star_mul_self (hSP.1 v hv).1.isStarProjection_star_mul_self h.1,
            StarProjection.mul_eq_zero_symm_of_isStarProjection
            hu_pi.isStarProjection_mul_star_self (hSP.1 v hv).1.isStarProjection_mul_star_self h.2⟩
        · exact hSP.2 hv hw hne
    exact hu_not_mem (hSmax hinsP (Set.subset_insert u S) (Set.mem_insert u S))
  let z : N := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f'
  have hz : StarProjection.IsCentralStarProjection z := isCentralStarProjection_centralSupport N f'
  have h1z : StarProjection.IsCentralStarProjection (1 - z) := isCentralStarProjection_one_sub hz
  have hzero' : ∀ a : N, e' * a * f' = 0 := fun a ↦ by
    have h := congrArg star (hzero (star a))
    simpa [star_mul, he'.isSelfAdjoint.star_eq, hf'.isSelfAdjoint.star_eq, mul_assoc] using h
  have he'z : z * e' = 0 := by
    rw [← hz.mul_comm e']
    exact mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero N he' hzero'
  have hf'1z : (1 - z) * f' = 0 := by
    rw [sub_mul, one_mul, mul_centralSupport_eq_self N f', sub_self]
  have hze_eq : z * e = z * (star W * W) := by
    have h : z * e - z * (star W * W) = 0 := by simpa [e', mul_sub] using he'z
    exact sub_eq_zero.mp h
  have h1zf_eq : (1 - z) * f = (1 - z) * (W * star W) := by
    have h : (1 - z) * f - (1 - z) * (W * star W) = 0 := by simpa [f', mul_sub] using hf'1z
    exact sub_eq_zero.mp h
  refine ⟨z, hz, ?_, ?_⟩
  · rw [hze_eq]
    have hsub : StarProjection.MurrayVonNeumannSubequiv (star W * W) f :=
      ⟨W * star W, hW_pi.isStarProjection_mul_star_self, hW_le_f, ⟨W, rfl, rfl⟩⟩
    exact murrayVonNeumannSubequiv_mul_central hz hsub
  · rw [h1zf_eq]
    have hsub : StarProjection.MurrayVonNeumannSubequiv (W * star W) e :=
      ⟨star W * W, hW_pi.isStarProjection_star_mul_self, hW_le_e, ⟨star W, by simp, by simp⟩⟩
    exact murrayVonNeumannSubequiv_mul_central h1z hsub

/-- Any subprojection of an abelian projection is abelian. -/
theorem isAbelianProjection_of_projLe {N : VonNeumannAlgebra H} {p q : N}
    (hp : StarProjection.IsAbelianProjection p) (hq : IsStarProjection q)
    (hle : StarProjection.ProjLe q p) : StarProjection.IsAbelianProjection q := by
  refine ⟨hq, fun x y ↦ ?_⟩
  have hqp : p * q = q := hle.mul_eq_right hq hp.isStarProjection
  have hqx : q * x * q = p * (q * x * q) * p := by
    rw [← mul_assoc p, ← mul_assoc p q, hqp, mul_assoc (q * x) q p, hle.mul_eq]
  have hqy : q * y * q = p * (q * y * q) * p := by
    rw [← mul_assoc p, ← mul_assoc p q, hqp, mul_assoc (q * y) q p, hle.mul_eq]
  rw [hqx, hqy]
  exact hp.corner_mul_comm (q * x * q) (q * y * q)

/-- Any projection Murray–von Neumann equivalent to an abelian projection is abelian. -/
theorem isAbelianProjection_of_murrayVonNeumannEquiv {N : VonNeumannAlgebra H} {p q : N}
    (hp : StarProjection.IsAbelianProjection p) (hq : IsStarProjection q)
    (heq : StarProjection.MurrayVonNeumannEquiv q p) : StarProjection.IsAbelianProjection q := by
  obtain ⟨v, hvq, hvp⟩ := heq
  have hv_pi : IsStarPartialIsometry v :=
    isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (hvq ▸ hq)
  have hqv : v * q = v := by rw [← hvq, ← mul_assoc, hv_pi.mul_star_mul_self]
  have hvq_star : q * star v = star v := by
    have h := congrArg star hqv
    simpa [star_mul, hq.isSelfAdjoint.star_eq] using h
  refine ⟨hq, fun x y ↦ ?_⟩
  have hrewrite : ∀ a : N, q * a * q = star v * (p * (v * a * star v) * p) * v := fun a ↦ by
    symm
    calc star v * (p * (v * a * star v) * p) * v
        = (star v * (v * star v)) * (v * a * star v) * ((v * star v) * v) := by
          rw [← hvp]; simp only [mul_assoc]
      _ = star v * (v * a * star v) * v := by
          have h1 : star v * (v * star v) = star v := by
            have h := congrArg star hv_pi.mul_star_mul_self
            simpa [star_mul, mul_assoc] using h
          rw [h1, hv_pi.mul_star_mul_self]
      _ = (star v * v) * a * (star v * v) := by simp only [mul_assoc]
      _ = q * a * q := by rw [hvq]
  have hvpv : v * star v = p := hvp
  calc (q * x * q) * (q * y * q)
      = (star v * (p * (v * x * star v) * p) * v) *
          (star v * (p * (v * y * star v) * p) * v) := by rw [hrewrite x, hrewrite y]
    _ = star v * ((p * (v * x * star v) * p) * (v * star v) *
          (p * (v * y * star v) * p)) * v := by simp only [mul_assoc]
    _ = star v * ((p * (v * x * star v) * p) * (p * (v * y * star v) * p)) * v := by
        rw [hvpv, mul_assoc (p * (v * x * star v)) p p, hp.isStarProjection.isIdempotentElem.eq]
    _ = star v * ((p * (v * y * star v) * p) * (p * (v * x * star v) * p)) * v := by
        rw [hp.corner_mul_comm (v * x * star v) (v * y * star v)]
    _ = star v * ((p * (v * y * star v) * p) * (v * star v) *
          (p * (v * x * star v) * p)) * v := by
        rw [hvpv, mul_assoc (p * (v * y * star v)) p p, hp.isStarProjection.isIdempotentElem.eq]
    _ = (star v * (p * (v * y * star v) * p) * v) *
          (star v * (p * (v * x * star v) * p) * v) := by simp only [mul_assoc]
    _ = (q * y * q) * (q * x * q) := by rw [← hrewrite x, ← hrewrite y]

/-- Any projection Murray–von Neumann subequivalent to an abelian projection is abelian. -/
theorem isAbelianProjection_of_murrayVonNeumannSubequiv {N : VonNeumannAlgebra H} {p q : N}
    (hp : StarProjection.IsAbelianProjection p) (hq : IsStarProjection q)
    (hsub : StarProjection.MurrayVonNeumannSubequiv q p) :
    StarProjection.IsAbelianProjection q := by
  obtain ⟨r, hr, hrp, hqr⟩ := hsub
  exact isAbelianProjection_of_murrayVonNeumannEquiv
    (isAbelianProjection_of_projLe hp hr hrp) hq hqr

/-- Every subprojection `q' ≤ q₀` of an abelian projection `q₀` is cut out by its central support:
`centralSupport N q' * q₀ = q'`. -/
theorem centralSupport_mul_abelian_eq (N : VonNeumannAlgebra H) {q₀ q' : N}
    (hq₀ : StarProjection.IsAbelianProjection q₀) (hq' : IsStarProjection q')
    (hle : StarProjection.ProjLe q' q₀) :
    PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q' * q₀ = q' := by
  let c := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q'
  have hc := isCentralStarProjection_centralSupport N q'
  have hcq₀ : IsStarProjection (c * q₀) := isStarProjection_mul_central hc hq₀.isStarProjection
  have hq'_le : StarProjection.ProjLe q' (c * q₀) := by
    rw [StarProjection.projLe_iff, ← mul_assoc, (projLe_centralSupport N hq').mul_eq, hle.mul_eq]
  let r : N := c * q₀ - q'
  have hr : IsStarProjection r := hq'_le.isStarProjection_sub hq' hcq₀
  have hr_le : StarProjection.ProjLe r q₀ := by
    rw [StarProjection.projLe_iff, sub_mul, mul_assoc, hq₀.isStarProjection.isIdempotentElem.eq,
      hle.mul_eq]
  have hrq' : r * q' = 0 := by
    dsimp [r]
    rw [sub_mul, mul_assoc, hle.mul_eq_right hq' hq₀.isStarProjection,
      mul_centralSupport_eq_self N q', hq'.isIdempotentElem.eq, sub_self]
  have hzero : ∀ a : N, r * a * q' = 0 := fun a ↦ by
    have hq₀r : q₀ * r * q₀ = r := by
      rw [hr_le.mul_eq_right hr hq₀.isStarProjection, hr_le.mul_eq]
    have hq₀q' : q₀ * q' * q₀ = q' := by
      rw [hle.mul_eq_right hq' hq₀.isStarProjection, hle.mul_eq]
    calc r * a * q'
        = (q₀ * r * q₀) * (q₀ * a * q₀) * (q₀ * q' * q₀) := by
          rw [hq₀r, hq₀q', ← mul_assoc r (q₀ * a) q₀, ← mul_assoc r q₀ a, hr_le.mul_eq,
            mul_assoc (r * a) q₀ q', hle.mul_eq_right hq' hq₀.isStarProjection]
      _ = (q₀ * r * q₀) * ((q₀ * a * q₀) * (q₀ * q' * q₀)) := mul_assoc _ _ _
      _ = (q₀ * r * q₀) * ((q₀ * q' * q₀) * (q₀ * a * q₀)) := by rw [hq₀.corner_mul_comm a q']
      _ = (r * q') * (q₀ * a * q₀) := by rw [hq₀r, hq₀q', ← mul_assoc]
      _ = 0 := by rw [hrq', zero_mul]
  have hrc : r * c = 0 := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero N hr hzero
  have hrc_eq : r * c = r := by
    dsimp [r]
    rw [sub_mul, mul_assoc, hc.mul_comm q₀, ← mul_assoc, hc.isStarProjection.isIdempotentElem.eq,
      (projLe_centralSupport N hq').mul_eq]
  rw [hrc_eq] at hrc
  exact sub_eq_zero.mp hrc

/-- If `q₀` and `r` are abelian projections in `N` with `centralSupport N r ≤ centralSupport N q₀`,
then `r ~ centralSupport N r * q₀`. -/
theorem murrayVonNeumannEquiv_of_abelian_centralSupport (N : VonNeumannAlgebra H) {q₀ r : N}
    (hq₀ : StarProjection.IsAbelianProjection q₀) (hr : StarProjection.IsAbelianProjection r)
    (hle : StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N
      r) (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀)) :
    StarProjection.MurrayVonNeumannEquiv
      r (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N r * q₀) := by
  obtain ⟨z, hz, h1, h2⟩ :=
    generalized_projection_comparison N hr.isStarProjection hq₀.isStarProjection
  have h1z := isCentralStarProjection_one_sub hz
  let cr := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N r
  have hcr := isCentralStarProjection_centralSupport N r
  obtain ⟨q₁, hq₁, hq₁_le, ⟨v₁, hv₁_src, hv₁_rng⟩⟩ := h1
  have hq₁_eq : q₁ = z * (cr * q₀) := by
    have hq₁_le_q₀ : StarProjection.ProjLe q₁ q₀ :=
      hq₁_le.trans (projLe_mul_central hz hq₀.isStarProjection)
    have hcs : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₁ = z * cr := by
      rw [← centralSupport_eq_of_murrayVonNeumannEquiv N
            (isStarProjection_mul_central hz hr.isStarProjection) hq₁ ⟨v₁, hv₁_src, hv₁_rng⟩,
        centralSupport_mul_central N hz]
    rw [← centralSupport_mul_abelian_eq N hq₀ hq₁ hq₁_le_q₀, hcs, mul_assoc]
  obtain ⟨r₁, hr₁, hr₁_le, ⟨v₂, hv₂_src, hv₂_rng⟩⟩ := h2
  have hr₁_eq : r₁ = (1 - z) * r := by
    have hr₁_le_r : StarProjection.ProjLe r₁ r :=
      hr₁_le.trans (projLe_mul_central h1z hr.isStarProjection)
    have hcs : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N r₁ = (1 - z)
      * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀ := by
      rw [← centralSupport_eq_of_murrayVonNeumannEquiv N
            (isStarProjection_mul_central h1z hq₀.isStarProjection) hr₁ ⟨v₂, hv₂_src, hv₂_rng⟩,
        centralSupport_mul_central N h1z]
    rw [← centralSupport_mul_abelian_eq N hr hr₁ hr₁_le_r, hcs, mul_assoc]
    have hcq₀r : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀ * r = r := by
      calc PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀ * r
          = PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀ * (cr * r) := by
            rw [mul_centralSupport_eq_self N r]
        _ = (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀ * cr) * r :=
          (mul_assoc _ _ _).symm
        _ = cr * r := by
            rw [hle.mul_eq_right hcr.isStarProjection
              (isCentralStarProjection_centralSupport N q₀).isStarProjection]
        _ = r := mul_centralSupport_eq_self N r
    rw [hcq₀r]
  let w₁ : N := z * v₁
  let w₂ : N := (1 - z) * cr * star v₂
  have hw₁_src : star w₁ * w₁ = z * r := by
    have hz_idem : z * (z * r) = z * r := by
      rw [← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
    calc star w₁ * w₁ = z * (star v₁ * v₁) := by
          dsimp [w₁]
          rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc z z,
            hz.isStarProjection.isIdempotentElem.eq, ← mul_assoc, hz.mul_comm (star v₁),
            mul_assoc]
      _ = z * r := by rw [hv₁_src, hz_idem]
  have hw₁_rng : w₁ * star w₁ = z * (cr * q₀) := by
    calc w₁ * star w₁ = z * (v₁ * star v₁) := by
          dsimp [w₁]
          rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq, mul_assoc z v₁,
            ← mul_assoc v₁ (star v₁) z, hz.mul_comm (v₁ * star v₁), ← mul_assoc,
            hz.isStarProjection.isIdempotentElem.eq]
      _ = z * (cr * q₀) := by
          rw [hv₁_rng, hq₁_eq, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
  have hw₂_src : star w₂ * w₂ = (1 - z) * r := by
    have hcz : StarProjection.IsCentralStarProjection ((1 - z) * cr) :=
      isCentralStarProjection_mul h1z hcr
    calc star w₂ * w₂
        = ((1 - z) * cr) * (v₂ * star v₂) := by
          dsimp [w₂]
          rw [star_mul, hcz.isStarProjection.isSelfAdjoint.star_eq, star_star, mul_assoc,
            ← mul_assoc ((1 - z) * cr) ((1 - z) * cr), hcz.isStarProjection.isIdempotentElem.eq,
            ← mul_assoc, hcz.mul_comm v₂, mul_assoc]
      _ = ((1 - z) * cr) * ((1 - z) * r) := by rw [hv₂_rng, hr₁_eq]
      _ = (1 - z) * r := by
          rw [mul_assoc (1 - z) cr, ← mul_assoc cr (1 - z) r, h1z.mul_comm cr,
            mul_assoc (1 - z) cr r, ← mul_assoc (1 - z) (1 - z),
            h1z.isStarProjection.isIdempotentElem.eq, mul_centralSupport_eq_self N r]
  have hw₂_rng : w₂ * star w₂ = (1 - z) * (cr * q₀) := by
    have hcz : StarProjection.IsCentralStarProjection ((1 - z) * cr) :=
      isCentralStarProjection_mul h1z hcr
    calc w₂ * star w₂
        = ((1 - z) * cr) * (star v₂ * v₂) := by
          dsimp [w₂]
          rw [star_mul, hcz.isStarProjection.isSelfAdjoint.star_eq, star_star,
            mul_assoc ((1 - z) * cr) (star v₂), ← mul_assoc (star v₂) v₂ ((1 - z) * cr),
            hcz.mul_comm (star v₂ * v₂), ← mul_assoc, hcz.isStarProjection.isIdempotentElem.eq]
      _ = ((1 - z) * cr) * ((1 - z) * q₀) := by rw [hv₂_src]
      _ = (1 - z) * (cr * q₀) := by
          rw [mul_assoc (1 - z) cr, ← mul_assoc cr (1 - z) q₀, h1z.mul_comm cr,
            mul_assoc (1 - z) cr q₀, ← mul_assoc (1 - z) (1 - z),
            h1z.isStarProjection.isIdempotentElem.eq]
  have hz1z : z * (1 - z) = 0 := by
    rw [mul_sub, mul_one, hz.isStarProjection.isIdempotentElem.eq, sub_self]
  have h1zz : (1 - z) * z = 0 := by
    rw [sub_mul, one_mul, hz.isStarProjection.isIdempotentElem.eq, sub_self]
  have hcross1 : star w₁ * w₂ = 0 := by
    dsimp [w₁, w₂]
    rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq]
    calc (star v₁ * z) * ((1 - z) * cr * star v₂)
        = star v₁ * ((z * (1 - z)) * (cr * star v₂)) := by simp only [mul_assoc]
      _ = 0 := by rw [hz1z, zero_mul, mul_zero]
  have hcross2 : star w₂ * w₁ = 0 := by
    have h := congrArg star hcross1
    simpa [star_mul] using h
  have hcross3 : w₁ * star w₂ = 0 := by
    dsimp [w₁, w₂]
    have hcz : StarProjection.IsCentralStarProjection ((1 - z) * cr) :=
      isCentralStarProjection_mul h1z hcr
    rw [star_mul, hcz.isStarProjection.isSelfAdjoint.star_eq, star_star]
    calc z * v₁ * (v₂ * ((1 - z) * cr))
        = z * ((v₁ * v₂) * ((1 - z) * cr)) := by simp only [mul_assoc]
      _ = z * (((1 - z) * cr) * (v₁ * v₂)) := by rw [hcz.mul_comm (v₁ * v₂)]
      _ = ((z * (1 - z)) * cr) * (v₁ * v₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hz1z, zero_mul, zero_mul]
  have hcross4 : w₂ * star w₁ = 0 := by
    have h := congrArg star hcross3
    simpa [star_mul] using h
  refine ⟨w₁ + w₂, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, hw₁_src, hw₂_src, hcross1, hcross2, add_zero, zero_add,
      ← add_mul, add_sub_cancel, one_mul]
  · rw [star_add, add_mul, mul_add, mul_add, hw₁_rng, hw₂_rng, hcross3, hcross4, add_zero, zero_add,
      ← add_mul, add_sub_cancel, one_mul]

end CentralSupportAndComparison

/-! ### Section 2: MASAs, Finite Abelian Sums, and Abelian-to-MASA Partial Isometries -/

section MasaAbelianCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every abelian von Neumann subalgebra `A₀ ≤ N` extends to a MASA `D` of `N`. -/
theorem exists_masa_of_isAbelian {N A₀ : VonNeumannAlgebra H}
    (hA₀N : A₀ ≤ N) (hA₀ : A₀.IsAbelian) :
    ∃ D : VonNeumannAlgebra H, A₀ ≤ D ∧ IsMaximalAbelianSubalgebra N D := by
  let 𝒮 : Set (Set (H →L[ℂ] H)) :=
    {S | (A₀ : Set (H →L[ℂ] H)) ⊆ S ∧ S ⊆ (N : Set (H →L[ℂ] H)) ∧
      (∀ x ∈ S, star x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y = y * x)}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ S ∈ c, S ⊆ ub := fun c hc htot ↦ by
    by_cases hne : c.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne
      refine ⟨⋃₀ c, ⟨(hc hS₀).1.trans (Set.subset_sUnion_of_mem hS₀),
        Set.sUnion_subset fun S hS ↦ (hc hS).2.1,
        fun x ⟨S, hS, hx⟩ ↦ Set.mem_sUnion.mpr ⟨S, hS, (hc hS).2.2.1 x hx⟩,
        fun x ⟨S₁, hS₁, hx⟩ y ⟨S₂, hS₂, hy⟩ ↦ (htot.total hS₁ hS₂).elim
          (fun h ↦ (hc hS₂).2.2.2 x (h hx) y hy) (fun h ↦ (hc hS₁).2.2.2 x hx y (h hy))⟩,
        fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨(A₀ : Set (H →L[ℂ] H)), ⟨Set.Subset.rfl, hA₀N, fun x hx ↦ star_mem hx,
        fun x hx y hy ↦ hA₀.comm hx hy⟩, fun _ h ↦ h.elim⟩
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset 𝒮 hchain
  let D : VonNeumannAlgebra H := adjoin S
  have hA₀D : A₀ ≤ D := fun x hx ↦ subset_adjoin S (hS_mem.1 hx)
  have hDN : D ≤ N := adjoin_le_iff.mpr hS_mem.2.1
  have hS_star : star S ⊆ S := fun x hx ↦ by simpa using hS_mem.2.2.1 (star x) hx
  have hD_ab : D.IsAbelian := by
    rw [isAbelian_iff, adjoin_le_iff]
    intro x hx
    rw [coe_commutant_adjoin, Set.union_eq_left.mpr hS_star]
    exact fun y hy ↦ (hS_mem.2.2.2 x hx y hy).symm
  have hD_sub_S : (D : Set (H →L[ℂ] H)) ⊆ S := by
    have hD_in : (D : Set (H →L[ℂ] H)) ∈ 𝒮 :=
      ⟨hA₀D, hDN, fun x hx ↦ star_mem hx, fun x hx y hy ↦ hD_ab.comm hx hy⟩
    exact hS_max hD_in (subset_adjoin S)
  refine ⟨D, hA₀D, hDN, le_antisymm ?_ (le_inf hDN hD_ab)⟩
  intro x hx
  have hxN : x ∈ N := (mem_relCommutant_iff.mp hx).1
  have hxC : x ∈ D.commutant := (mem_relCommutant_iff.mp hx).2
  have hsa_mem : ∀ h : H →L[ℂ] H, h ∈ relCommutant N D → IsSelfAdjoint h → h ∈ D := by
    intro h hh hhsa
    have hhN : h ∈ N := (mem_relCommutant_iff.mp hh).1
    have hhC : h ∈ D.commutant := (mem_relCommutant_iff.mp hh).2
    have hins : insert h S ∈ 𝒮 := by
      refine ⟨hS_mem.1.trans (Set.subset_insert h S),
        Set.insert_subset hhN hS_mem.2.1, ?_, ?_⟩
      · rintro y (hy | hy)
        · subst hy; rw [hhsa.star_eq]; exact Set.mem_insert y S
        · exact Set.mem_insert_of_mem h (hS_mem.2.2.1 y hy)
      · rintro y (rfl | hy) z (rfl | hz)
        · rfl
        · exact (mem_commutant_iff.mp hhC z (subset_adjoin S hz)).symm
        · exact mem_commutant_iff.mp hhC y (subset_adjoin S hy)
        · exact hS_mem.2.2.2 y hy z hz
    have hhS : h ∈ S := hS_max hins (Set.subset_insert h S) (Set.mem_insert h S)
    exact subset_adjoin S hhS
  let half : ℂ := (2 : ℂ)⁻¹
  have hhalf_conj : starRingEnd ℂ half = half := by dsimp [half]; rw [map_inv₀, map_ofNat]
  let x₁ : H →L[ℂ] H := half • (x + star x)
  let x₂ : H →L[ℂ] H := (-(half * Complex.I)) • (x - star x)
  have hx₁_mem : x₁ ∈ relCommutant N D :=
    SMulMemClass.smul_mem _ (add_mem hx (star_mem hx))
  have hx₂_mem : x₂ ∈ relCommutant N D :=
    SMulMemClass.smul_mem _ (sub_mem hx (star_mem hx))
  have hx₁_sa : IsSelfAdjoint x₁ := by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, hhalf_conj, star_add, star_star, add_comm]
  have hx₂_sa : IsSelfAdjoint x₂ := by
    dsimp [x₂]
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, map_neg, map_mul, hhalf_conj,
      Complex.conj_I, star_sub, star_star, mul_neg, neg_neg, ← neg_smul_neg, neg_sub]
  have hx_eq : x = x₁ + Complex.I • x₂ := by
    have hc : Complex.I * (-(half * Complex.I)) = half := by
      rw [mul_neg, ← mul_assoc, mul_comm Complex.I half, mul_assoc, Complex.I_mul_I, mul_neg_one,
        neg_neg]
    have hh : half + half = 1 := by norm_num [half]
    calc x = (half + half) • x := by rw [hh, one_smul]
      _ = half • x + half • star x + (half • x - half • star x) := by rw [add_smul]; abel
      _ = x₁ + Complex.I • x₂ := by dsimp [x₁, x₂]; rw [smul_smul, hc, smul_add, smul_sub]
  rw [hx_eq]
  exact add_mem (hsa_mem x₁ hx₁_mem hx₁_sa)
    (SMulMemClass.smul_mem Complex.I (hsa_mem x₂ hx₂_mem hx₂_sa))
private lemma tracial_re_pos_of_proj_ne_zero {N : VonNeumannAlgebra H} {Φ : N →ₚ[ℂ] ℂ}
    (hΦ_faith : Φ.IsFaithful) {p : N} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    0 < (Φ p).re := by
  have ⟨hnn, him⟩ := positiveLinearMap_map_proj_nonneg_im_zero Φ hp
  refine lt_of_le_of_ne hnn fun h0 ↦ hp0 ?_
  have hΦ0 : Φ (star p * p) = 0 := by
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    exact Complex.ext h0.symm him
  exact hΦ_faith p hΦ0
private lemma tracial_re_eq_of_murrayVonNeumannEquiv {N : VonNeumannAlgebra H} {Φ : N →ₚ[ℂ] ℂ}
    (hΦ_tr : ∀ x y : N, Φ (x * y) = Φ (y * x)) {p q : N}
    (heq : StarProjection.MurrayVonNeumannEquiv p q) :
    (Φ p).re = (Φ q).re := by
  obtain ⟨v, rfl, rfl⟩ := heq
  exact congrArg Complex.re (hΦ_tr (star v) v)
private lemma tracial_re_le_of_murrayVonNeumannSubequiv {N : VonNeumannAlgebra H} {Φ : N →ₚ[ℂ] ℂ}
    (hΦ_tr : ∀ x y : N, Φ (x * y) = Φ (y * x)) {p q : N} (hq : IsStarProjection q)
    (hsub : StarProjection.MurrayVonNeumannSubequiv p q) :
    (Φ p).re ≤ (Φ q).re := by
  obtain ⟨r, hr, hrq, hpr⟩ := hsub
  rw [tracial_re_eq_of_murrayVonNeumannEquiv hΦ_tr hpr]
  exact positiveLinearMap_re_le_of_projLe Φ hr hq hrq

/-- **MASA abelian projection theorem:** if a nontrivial concrete von Neumann algebra `N` carries
a faithful tracial positive linear functional `Φ` and `1` is a finite sum of abelian projections,
then every MASA `D` of `N` contains a nonzero abelian projection of `N`. -/
theorem exists_abelian_proj_in_masa_of_abelian_sum {N D : VonNeumannAlgebra H} [Nontrivial N]
    {Φ : N →ₚ[ℂ] ℂ} (hΦ_tr : ∀ x y : N, Φ (x * y) = Φ (y * x)) (hΦ_faith : Φ.IsFaithful)
    {n : ℕ} (e : Fin n → N) (he : ∀ i, StarProjection.IsAbelianProjection (e i))
    (hsum_e : ∑ i : Fin n, e i = 1) (hD : IsMaximalAbelianSubalgebra N D) :
    ∃ P : N, P.val ∈ D ∧ StarProjection.IsAbelianProjection P ∧ P ≠ 0 := by
  by_contra hno
  push Not at hno
  have hD_ab : D.IsAbelian := hD.isAbelian
  have hZ_sub_D : ∀ z : N, StarProjection.IsCentralStarProjection z → z.val ∈ D := fun z hz ↦ by
    rw [← hD.2, mem_relCommutant_iff]
    refine ⟨z.property, mem_commutant_iff.mpr fun d hd ↦ ?_⟩
    exact congrArg Subtype.val (hz.mul_comm ⟨d, hD.le hd⟩)
  have hsplit : ∀ P : N, IsStarProjection P → P.val ∈ D → P ≠ 0 →
      ∃ R' S' : N, IsStarProjection R' ∧ R'.val ∈ D ∧ R' ≠ 0 ∧ StarProjection.ProjLe R' P ∧
        IsStarProjection S' ∧ S'.val ∈ D ∧ StarProjection.ProjLe S' P ∧
        R' * S' = 0 ∧ StarProjection.MurrayVonNeumannSubequiv R' S' := by
    intro P hP hPD hP0
    have hnot_ab : ¬ StarProjection.IsAbelianProjection P := fun hab ↦ hP0 (hno P hPD hab)
    rw [StarProjection.isAbelianProjection_iff] at hnot_ab
    push Not at hnot_ab
    obtain ⟨x, y, hxy⟩ := hnot_ab hP
    have hnot_both : (P * x * P).val ∉ D ∨ (P * y * P).val ∉ D := by
      by_contra hboth
      push Not at hboth
      exact hxy (Subtype.ext (hD_ab.comm hboth.1 hboth.2))
    obtain ⟨w, hPwP, hw_notD⟩ : ∃ w : N, P * w * P = w ∧ w.val ∉ D := by
      rcases hnot_both with hxD | hyD
      · refine ⟨P * x * P, ?_, hxD⟩
        simp only [← mul_assoc, hP.isIdempotentElem.eq]
        rw [mul_assoc (P * x) P P, hP.isIdempotentElem.eq]
      · refine ⟨P * y * P, ?_, hyD⟩
        simp only [← mul_assoc, hP.isIdempotentElem.eq]
        rw [mul_assoc (P * y) P P, hP.isIdempotentElem.eq]
    have hw_notC : w.val ∉ D.commutant := fun hC ↦ hw_notD <| by
      rw [← hD.2, mem_relCommutant_iff]; exact ⟨w.property, hC⟩
    have hne_proj : ∃ q₀ : D, IsStarProjection q₀ ∧ ¬ Commute w.val q₀.val := by
      by_contra hall
      push Not at hall
      exact hw_notC (commute_of_forall_starProjection hall)
    obtain ⟨q₀, hq₀, hnot_comm⟩ := hne_proj
    let q₀N : N := inclusion hD.le q₀
    have hq₀N : IsStarProjection q₀N :=
      ⟨by rw [IsIdempotentElem, ← map_mul, hq₀.isIdempotentElem.eq],
       by rw [IsSelfAdjoint, ← map_star, hq₀.isSelfAdjoint.star_eq]⟩
    have hcomm_Pq₀ : P * q₀N = q₀N * P := Subtype.ext (hD_ab.comm hPD q₀.property)
    let q₁ : N := P * q₀N
    let q₂ : N := P - q₁
    have hq₁ : IsStarProjection q₁ :=
      ⟨by dsimp [q₁]; rw [IsIdempotentElem, mul_assoc, ← mul_assoc q₀N P, ← hcomm_Pq₀,
            mul_assoc P, hq₀N.isIdempotentElem.eq, ← mul_assoc, hP.isIdempotentElem.eq],
       by dsimp [q₁]; rw [IsSelfAdjoint, star_mul, hq₀N.isSelfAdjoint.star_eq,
            hP.isSelfAdjoint.star_eq, hcomm_Pq₀]⟩
    have hq₁_le : StarProjection.ProjLe q₁ P := by
      rw [StarProjection.projLe_iff]; dsimp [q₁]
      rw [mul_assoc, ← hcomm_Pq₀, ← mul_assoc, hP.isIdempotentElem.eq]
    have hq₂ : IsStarProjection q₂ := hq₁_le.isStarProjection_sub hq₁ hP
    have hq₂_le : StarProjection.ProjLe q₂ P := by
      rw [StarProjection.projLe_iff]; dsimp [q₂]
      rw [sub_mul, hP.isIdempotentElem.eq, hq₁_le.mul_eq]
    have hq₁D : q₁.val ∈ D := mul_mem hPD q₀.property
    have hq₂D : q₂.val ∈ D := sub_mem hPD hq₁D
    have hq₁q₂ : q₁ * q₂ = 0 := hq₁_le.mul_sub hq₁
    have hq₂q₁ : q₂ * q₁ = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection hq₁ hq₂ hq₁q₂
    have hcross_ne : q₁ * w * q₂ ≠ 0 ∨ q₂ * w * q₁ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hdecomp : w = q₁ * w * q₁ + q₂ * w * q₂ := by
        calc w = P * w * P := hPwP.symm
          _ = (q₁ + q₂) * w * (q₁ + q₂) := by simp [q₂]
          _ = q₁ * w * q₁ + q₁ * w * q₂ + (q₂ * w * q₁ + q₂ * w * q₂) := by
              simp only [add_mul, mul_add]; abel
          _ = q₁ * w * q₁ + q₂ * w * q₂ := by rw [hboth.1, hboth.2, add_zero, zero_add]
      have hq₀q₁ : q₀N * q₁ = q₁ := by
        dsimp [q₁]; rw [← mul_assoc, ← hcomm_Pq₀, mul_assoc, hq₀N.isIdempotentElem.eq]
      have hq₁q₀ : q₁ * q₀N = q₁ := by
        dsimp [q₁]; rw [mul_assoc, hq₀N.isIdempotentElem.eq]
      have hq₀q₂ : q₀N * q₂ = 0 := by
        dsimp [q₂]; rw [mul_sub, hq₀q₁, ← hcomm_Pq₀, sub_self]
      have hq₂q₀ : q₂ * q₀N = 0 := by
        dsimp [q₂]; rw [sub_mul, hq₁q₀, sub_self]
      have hcomm_w : w * q₀N = q₀N * w := by
        rw [hdecomp, add_mul, mul_add]
        simp only [mul_assoc, hq₁q₀, hq₂q₀, mul_zero, add_zero]
        simp only [← mul_assoc, hq₀q₁, hq₀q₂, zero_mul, add_zero]
      exact hnot_comm (congrArg Subtype.val hcomm_w)
    obtain ⟨a₁, a₂, ha₁, ha₂, ha₁D, ha₂D, ha₁P, ha₂P, ha₁₂, hne⟩ :
        ∃ a₁ a₂ : N, IsStarProjection a₁ ∧ IsStarProjection a₂ ∧ a₁.val ∈ D ∧ a₂.val ∈ D ∧
          StarProjection.ProjLe a₁ P ∧ StarProjection.ProjLe a₂ P ∧ a₁ * a₂ = 0 ∧
          a₁ * w * a₂ ≠ 0 := by
      rcases hcross_ne with h12 | h21
      · exact ⟨q₁, q₂, hq₁, hq₂, hq₁D, hq₂D, hq₁_le, hq₂_le, hq₁q₂, h12⟩
      · exact ⟨q₂, q₁, hq₂, hq₁, hq₂D, hq₁D, hq₂_le, hq₁_le, hq₂q₁, h21⟩
    obtain ⟨z, hz, hsub1, hsub2⟩ := generalized_projection_comparison N ha₁ ha₂
    have h1z := isCentralStarProjection_one_sub hz
    have hzD : z.val ∈ D := hZ_sub_D z hz
    have h1zD : (1 - z).val ∈ D := sub_mem D.one_mem hzD
    have hsplit_w : a₁ * w * a₂ =
        (z * a₁) * w * (z * a₂) + ((1 - z) * a₁) * w * ((1 - z) * a₂) := by
      have hz_term : (z * a₁) * w * (z * a₂) = z * (a₁ * w * a₂) := by
        calc (z * a₁) * w * (z * a₂)
            = z * (a₁ * w * z) * a₂ := by simp only [mul_assoc]
          _ = z * (z * (a₁ * w)) * a₂ := by rw [hz.mul_comm (a₁ * w)]
          _ = z * (a₁ * w * a₂) := by
              simp only [← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
      have h1z_term : ((1 - z) * a₁) * w * ((1 - z) * a₂) = (1 - z) * (a₁ * w * a₂) := by
        calc ((1 - z) * a₁) * w * ((1 - z) * a₂)
            = (1 - z) * (a₁ * w * (1 - z)) * a₂ := by simp only [mul_assoc]
          _ = (1 - z) * ((1 - z) * (a₁ * w)) * a₂ := by rw [h1z.mul_comm (a₁ * w)]
          _ = (1 - z) * (a₁ * w * a₂) := by
              simp only [← mul_assoc, h1z.isStarProjection.isIdempotentElem.eq]
      rw [hz_term, h1z_term, ← add_mul, add_sub_cancel, one_mul]
    by_cases hza₁ : z * a₁ ≠ 0
    · refine ⟨z * a₁, z * a₂, isStarProjection_mul_central hz ha₁, mul_mem hzD ha₁D, hza₁,
        (projLe_mul_central hz ha₁).trans ha₁P, isStarProjection_mul_central hz ha₂,
        mul_mem hzD ha₂D, (projLe_mul_central hz ha₂).trans ha₂P, ?_, hsub1⟩
      rw [mul_assoc z a₁, ← mul_assoc a₁ z a₂, hz.mul_comm a₁, mul_assoc z a₁ a₂,
        ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq, ha₁₂, mul_zero]
    · push Not at hza₁
      have h1za₂ : (1 - z) * a₂ ≠ 0 := fun h0 ↦ hne <| by
        rw [hsplit_w, hza₁, zero_mul, zero_mul, zero_add, h0, mul_zero]
      refine ⟨(1 - z) * a₂, (1 - z) * a₁, isStarProjection_mul_central h1z ha₂, mul_mem h1zD ha₂D,
        h1za₂, (projLe_mul_central h1z ha₂).trans ha₂P, isStarProjection_mul_central h1z ha₁,
        mul_mem h1zD ha₁D, (projLe_mul_central h1z ha₁).trans ha₁P, ?_, hsub2⟩
      have ha₂₁ : a₂ * a₁ = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection ha₁ ha₂ ha₁₂
      rw [mul_assoc (1 - z) a₂, ← mul_assoc a₂ (1 - z) a₁, h1z.mul_comm a₂,
        mul_assoc (1 - z) a₂ a₁, ← mul_assoc (1 - z) (1 - z),
        h1z.isStarProjection.isIdempotentElem.eq, ha₂₁, mul_zero]
  let Elem := {P : N // IsStarProjection P ∧ P.val ∈ D ∧ P ≠ 0}
  have hstep : ∀ P : Elem, ∃ Q : Elem × N,
      StarProjection.ProjLe Q.1.val P.val ∧ IsStarProjection Q.2 ∧ Q.2.val ∈ D ∧
        StarProjection.ProjLe Q.2 P.val ∧ Q.1.val * Q.2 = 0 ∧
        StarProjection.MurrayVonNeumannSubequiv Q.1.val Q.2 := fun P ↦ by
    obtain ⟨R', S', hR', hR'D, hR'0, hR'P, hS', hS'D, hS'P, hRS, hsub⟩ :=
      hsplit P.val P.property.1 P.property.2.1 P.property.2.2
    exact ⟨(⟨R', hR', hR'D, hR'0⟩, S'), hR'P, hS', hS'D, hS'P, hRS, hsub⟩
  let next : Elem → Elem × N := fun P ↦ (hstep P).choose
  have hnext : ∀ P : Elem,
      StarProjection.ProjLe (next P).1.val P.val ∧ IsStarProjection (next P).2 ∧
          (next P).2.val ∈ D ∧
        StarProjection.ProjLe (next P).2 P.val ∧ (next P).1.val * (next P).2 = 0 ∧
        StarProjection.MurrayVonNeumannSubequiv (next P).1.val (next P).2 :=
    fun P ↦ (hstep P).choose_spec
  let R : ℕ → Elem := Nat.rec ⟨1, .one N, D.one_mem, one_ne_zero⟩ fun _ prev ↦ (next prev).1
  let S : ℕ → N := fun k ↦ (next (R k)).2
  have hR_le : ∀ j k : ℕ, j ≤ k → StarProjection.ProjLe (R k).val (R j).val := by
    intro j k hjk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    clear hjk
    induction d with
    | zero => exact StarProjection.projLe_refl (R j).property.1
    | succ d ih => exact (hnext (R (j + d))).1.trans ih
  let f₀ : N := (R n).val
  have hf₀_proj : IsStarProjection f₀ := (R n).property.1
  have hf₀_D : f₀.val ∈ D := (R n).property.2.1
  have hf₀_ne : f₀ ≠ 0 := (R n).property.2.2
  have hg_ex : ∀ k : Fin n, ∃ g : N, IsStarProjection g ∧ StarProjection.ProjLe g (S k.val) ∧
      StarProjection.MurrayVonNeumannEquiv f₀ g := fun k ↦ by
    have hle : StarProjection.ProjLe f₀ (R (k.val + 1)).val := hR_le (k.val + 1) n k.isLt
    obtain ⟨r, hr, hrS, hRq⟩ := (hnext (R k.val)).2.2.2.2.2
    obtain ⟨v, hv1, hv2⟩ := hRq
    let g : N := v * f₀ * star v
    have hvf : star v * v * f₀ = f₀ := by
      rw [hv1]; exact hle.mul_eq_right hf₀_proj (R (k.val + 1)).property.1
    have hfv : f₀ * (star v * v) = f₀ := by rw [hv1]; exact hle.mul_eq
    have hg_equiv : StarProjection.MurrayVonNeumannEquiv f₀ g := by
      refine ⟨v * f₀, ?_, ?_⟩
      · rw [star_mul, hf₀_proj.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc f₀, hfv,
          hf₀_proj.isIdempotentElem.eq]
      · dsimp [g]; rw [star_mul, hf₀_proj.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc f₀ f₀,
          hf₀_proj.isIdempotentElem.eq, mul_assoc]
    have hg_proj : IsStarProjection g := by
      refine ⟨?_, ?_⟩
      · dsimp [g]; rw [IsIdempotentElem]
        calc v * f₀ * star v * (v * f₀ * star v)
            = v * f₀ * ((star v * v) * f₀) * star v := by simp only [mul_assoc]
          _ = v * (f₀ * f₀) * star v := by rw [hvf]; simp only [mul_assoc]
          _ = v * f₀ * star v := by rw [hf₀_proj.isIdempotentElem.eq]
      · dsimp [g]; rw [IsSelfAdjoint, star_mul, star_mul, star_star, hf₀_proj.isSelfAdjoint.star_eq,
          mul_assoc]
    have hg_le_r : StarProjection.ProjLe g r := by
      rw [StarProjection.projLe_iff, ← hv2]; dsimp [g]
      calc v * f₀ * star v * (v * star v)
          = v * (f₀ * (star v * v)) * star v := by simp only [mul_assoc]
        _ = v * f₀ * star v := by rw [hfv]
    exact ⟨g, hg_proj, hg_le_r.trans hrS, hg_equiv⟩
  choose g hg_proj hg_le_S hg_equiv using hg_ex
  have hf₀_orth_g : ∀ k : Fin n, f₀ * g k = 0 := fun k ↦ by
    have h1 : StarProjection.ProjLe f₀ (R (k.val + 1)).val := hR_le (k.val + 1) n k.isLt
    calc f₀ * g k = (f₀ * (R (k.val + 1)).val) * (S k.val * g k) := by
          rw [h1.mul_eq, (hg_le_S k).mul_eq_right (hg_proj k) (hnext (R k.val)).2.1]
      _ = f₀ * ((R (k.val + 1)).val * S k.val) * g k := by simp only [mul_assoc]
      _ = 0 := by rw [(hnext (R k.val)).2.2.2.2.1, mul_zero, zero_mul]
  have hg_orth : ∀ j k : Fin n, j ≠ k → g j * g k = 0 := by
    have hlt : ∀ j k : Fin n, j.val < k.val → g k * g j = 0 := fun j k hjk ↦ by
      have h1 : StarProjection.ProjLe (g k) (R (j.val + 1)).val :=
        (hg_le_S k).trans ((hnext (R k.val)).2.2.2.1.trans (hR_le (j.val + 1) k.val hjk))
      calc g k * g j = (g k * (R (j.val + 1)).val) * (S j.val * g j) := by
            rw [h1.mul_eq, (hg_le_S j).mul_eq_right (hg_proj j) (hnext (R j.val)).2.1]
        _ = g k * ((R (j.val + 1)).val * S j.val) * g j := by simp only [mul_assoc]
        _ = 0 := by rw [(hnext (R j.val)).2.2.2.2.1, mul_zero, zero_mul]
    intro j k hjk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hg_proj k) (hg_proj j) (hlt j k h)
    · exact hlt k j h
  let z : N := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N f₀
  have hz : StarProjection.IsCentralStarProjection z := isCentralStarProjection_centralSupport N f₀
  have hze_le : ∀ i : Fin n, (Φ (z * e i)).re ≤ (Φ f₀).re := fun i ↦ by
    obtain ⟨zi, hzi, hsub1, hsub2⟩ :=
      generalized_projection_comparison N (he i).isStarProjection hf₀_proj
    have h1zi := isCentralStarProjection_one_sub hzi
    have hab : StarProjection.IsAbelianProjection ((1 - zi) * f₀) :=
      isAbelianProjection_of_murrayVonNeumannSubequiv
        (isAbelianProjection_of_projLe (he i)
          (isStarProjection_mul_central h1zi (he i).isStarProjection)
          (projLe_mul_central h1zi (he i).isStarProjection))
        (isStarProjection_mul_central h1zi hf₀_proj)
        hsub2
    have hzero : (1 - zi) * f₀ = 0 := by
      by_contra hne
      exact hne (hno ((1 - zi) * f₀) (mul_mem (hZ_sub_D (1 - zi) h1zi) hf₀_D) hab)
    have hzif₀ : zi * f₀ = f₀ := by
      have h : f₀ - zi * f₀ = 0 := by simpa [sub_mul] using hzero
      exact (sub_eq_zero.mp h).symm
    have hzzi : StarProjection.ProjLe z zi := projLe_central_of_mul_eq_self N hzi hzif₀
    have hsub_z : StarProjection.MurrayVonNeumannSubequiv (z * e i) f₀ := by
      have h := murrayVonNeumannSubequiv_mul_central hz hsub1
      rw [← mul_assoc, hzzi.mul_eq, ← mul_assoc, hzzi.mul_eq, mul_centralSupport_eq_self N f₀] at h
      exact h
    exact tracial_re_le_of_murrayVonNeumannSubequiv hΦ_tr hf₀_proj hsub_z
  have hΦz_le : (Φ z).re ≤ (n : ℝ) * (Φ f₀).re := by
    have hz_sum : z = ∑ i : Fin n, z * e i := by
      rw [← Finset.mul_sum, hsum_e, mul_one]
    rw [hz_sum, map_sum, Complex.re_sum]
    calc ∑ i : Fin n, (Φ (z * e i)).re
        ≤ ∑ _i : Fin n, (Φ f₀).re := Finset.sum_le_sum fun i _ ↦ hze_le i
      _ = (n : ℝ) * (Φ f₀).re := by simp
  have hsum_g_proj : IsStarProjection (∑ k : Fin n, g k) :=
    (isStarProjection_finset_sum_of_pairwise_mul_eq_zero g hg_proj hg_orth Finset.univ).1
  have hf₀_mul_sum_g : f₀ * (∑ k : Fin n, g k) = 0 := by
    rw [Finset.mul_sum, Finset.sum_eq_zero fun k _ ↦ hf₀_orth_g k]
  have htot_proj : IsStarProjection (f₀ + ∑ k : Fin n, g k) := by
    have hcomm : (∑ k : Fin n, g k) * f₀ = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection hf₀_proj hsum_g_proj hf₀_mul_sum_g
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, add_mul, mul_add, mul_add, hf₀_proj.isIdempotentElem.eq,
        hsum_g_proj.isIdempotentElem.eq, hf₀_mul_sum_g, hcomm, add_zero, zero_add]
    · rw [IsSelfAdjoint, star_add, hf₀_proj.isSelfAdjoint.star_eq,
        hsum_g_proj.isSelfAdjoint.star_eq]
  have htot_le_z : StarProjection.ProjLe (f₀ + ∑ k : Fin n, g k) z := by
    rw [StarProjection.projLe_iff, add_mul, (projLe_centralSupport N hf₀_proj).mul_eq,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcs : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N (g k) = z :=
      (centralSupport_eq_of_murrayVonNeumannEquiv N hf₀_proj (hg_proj k) (hg_equiv k)).symm
    rw [← hcs]
    exact (projLe_centralSupport N (hg_proj k)).mul_eq
  have hΦz_ge : ((n : ℝ) + 1) * (Φ f₀).re ≤ (Φ z).re := by
    have hle := positiveLinearMap_re_le_of_projLe Φ htot_proj hz.isStarProjection htot_le_z
    rw [map_add, Complex.add_re, map_sum, Complex.re_sum] at hle
    have hgs : ∑ k : Fin n, (Φ (g k)).re = (n : ℝ) * (Φ f₀).re := by
      calc ∑ k : Fin n, (Φ (g k)).re
          = ∑ _k : Fin n, (Φ f₀).re := Finset.sum_congr rfl fun k _ ↦
              (tracial_re_eq_of_murrayVonNeumannEquiv hΦ_tr (hg_equiv k)).symm
        _ = (n : ℝ) * (Φ f₀).re := by simp
    linarith
  have hpos : 0 < (Φ f₀).re := tracial_re_pos_of_proj_ne_zero hΦ_faith hf₀_proj hf₀_ne
  linarith

/-- Given a faithful tracial positive linear functional `Φ` on `N` and a nonzero abelian projection
`q₀ ∈ N`, there exists a nonzero central projection `z ≤ centralSupport N q₀` that is a finite sum
of abelian projections `e i ≤ z`. -/
theorem exists_central_sum_abelian_of_abelian_proj {N : VonNeumannAlgebra H}
    {Φ : N →ₚ[ℂ] ℂ} (hΦ_tr : ∀ x y : N, Φ (x * y) = Φ (y * x)) (hΦ_faith : Φ.IsFaithful)
    {q₀ : N} (hq₀ : StarProjection.IsAbelianProjection q₀) (hq₀0 : q₀ ≠ 0) :
    ∃ (z : N) (m : ℕ) (e : Fin m → N),
      StarProjection.IsCentralStarProjection z ∧
      StarProjection.ProjLe z (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀)
        ∧
      z ≠ 0 ∧
      (∀ i : Fin m, StarProjection.IsAbelianProjection (e i)) ∧
      (∀ i : Fin m, StarProjection.ProjLe (e i) z) ∧
      ∑ i : Fin m, e i = z := by
  let c₀ : N := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀
  have hc₀ : StarProjection.IsCentralStarProjection c₀ :=
    isCentralStarProjection_centralSupport N q₀
  have ha_pos : 0 < (Φ q₀).re := tracial_re_pos_of_proj_ne_zero hΦ_faith hq₀.isStarProjection hq₀0
  let P : ℕ → Prop := fun k ↦ ∃ e : Fin k → N,
    (∀ i, IsStarProjection (e i)) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hbound : ∀ k, P k → (k : ℝ) * (Φ q₀).re ≤ (Φ 1).re := by
    rintro k ⟨e, he, horth, heq⟩
    have hsum_proj : IsStarProjection (∑ i : Fin k, e i) :=
      (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth Finset.univ).1
    have hle := positiveLinearMap_re_le_of_projLe Φ hsum_proj (.one N)
      (StarProjection.projLe_one_right _)
    rw [map_sum, Complex.re_sum] at hle
    have hval : ∑ i : Fin k, (Φ (e i)).re = (k : ℝ) * (Φ q₀).re := by
      calc ∑ i : Fin k, (Φ (e i)).re
          = ∑ _i : Fin k, (Φ q₀).re := Finset.sum_congr rfl fun i _ ↦
              tracial_re_eq_of_murrayVonNeumannEquiv hΦ_tr (heq i)
        _ = (k : ℝ) * (Φ q₀).re := by simp
    linarith
  have hex_not : ∃ K : ℕ, ¬ P K := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((Φ 1).re / (Φ q₀).re)
    refine ⟨K, fun hPK ↦ ?_⟩
    have hb := hbound K hPK
    have hlt : (Φ 1).re < (K : ℝ) * (Φ q₀).re := (div_lt_iff₀ ha_pos).mp hK
    linarith
  let K₀ : ℕ := @Nat.find (fun K ↦ ¬ P K) (Classical.decPred _) hex_not
  have hK₀_not : ¬ P K₀ := @Nat.find_spec (fun K ↦ ¬ P K) (Classical.decPred _) hex_not
  have hK₀_pos : 0 < K₀ := Nat.pos_of_ne_zero fun h0 ↦ hK₀_not (h0 ▸ hP0)
  let k : ℕ := K₀ - 1
  have hk_lt : k < K₀ := Nat.sub_lt hK₀_pos one_pos
  have hPk : P k := by
    by_contra h
    exact (@Nat.find_min (fun K ↦ ¬ P K) (Classical.decPred _) hex_not k hk_lt) h
  have hPk1_not : ¬ P (k + 1) := by rwa [Nat.sub_add_cancel hK₀_pos]
  obtain ⟨e, he, horth, heq⟩ := hPk
  let S : N := ∑ i : Fin k, e i
  have hS_proj : IsStarProjection S :=
    (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth Finset.univ).1
  have he_le_c₀ : ∀ i : Fin k, StarProjection.ProjLe (e i) c₀ := fun i ↦ by
    have hcs : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N (e i) = c₀ :=
      centralSupport_eq_of_murrayVonNeumannEquiv N (he i) hq₀.isStarProjection (heq i)
    rw [← hcs]
    exact projLe_centralSupport N (he i)
  have hS_le_c₀ : StarProjection.ProjLe S c₀ := by
    rw [StarProjection.projLe_iff]; dsimp [S]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (he_le_c₀ i).mul_eq
  let rem : N := c₀ - S
  have hrem_proj : IsStarProjection rem :=
    hS_le_c₀.isStarProjection_sub hS_proj hc₀.isStarProjection
  have hrem_le_c₀ : StarProjection.ProjLe rem c₀ := by
    rw [StarProjection.projLe_iff]; dsimp [rem]
    rw [sub_mul, hc₀.isStarProjection.isIdempotentElem.eq, hS_le_c₀.mul_eq]
  obtain ⟨z₁, hz₁, hsub1, hsub2⟩ :=
    generalized_projection_comparison N hq₀.isStarProjection hrem_proj
  have h1z₁ := isCentralStarProjection_one_sub hz₁
  let z : N := (1 - z₁) * c₀
  have hz : StarProjection.IsCentralStarProjection z := isCentralStarProjection_mul h1z₁ hc₀
  have hz_le_c₀ : StarProjection.ProjLe z c₀ := projLe_mul_central h1z₁ hc₀.isStarProjection
  have hz_ne : z ≠ 0 := fun hz0 ↦ hPk1_not <| by
    have hz₁c₀ : z₁ * c₀ = c₀ := by
      have h : c₀ - z₁ * c₀ = 0 := by simpa [z, sub_mul] using hz0
      exact (sub_eq_zero.mp h).symm
    have hz₁q₀ : z₁ * q₀ = q₀ := by
      calc z₁ * q₀ = z₁ * (c₀ * q₀) := by rw [mul_centralSupport_eq_self N q₀]
        _ = (z₁ * c₀) * q₀ := (mul_assoc _ _ _).symm
        _ = c₀ * q₀ := by rw [hz₁c₀]
        _ = q₀ := mul_centralSupport_eq_self N q₀
    have hz₁rem : z₁ * rem = rem := by
      calc z₁ * rem = z₁ * (c₀ * rem) := by
            rw [hrem_le_c₀.mul_eq_right hrem_proj hc₀.isStarProjection]
        _ = (z₁ * c₀) * rem := (mul_assoc _ _ _).symm
        _ = c₀ * rem := by rw [hz₁c₀]
        _ = rem := hrem_le_c₀.mul_eq_right hrem_proj hc₀.isStarProjection
    rw [hz₁q₀, hz₁rem] at hsub1
    obtain ⟨r, hr, hr_le, hqr⟩ := hsub1
    have hrem_orth : ∀ i : Fin k, rem * e i = 0 := fun i ↦ by
      have hSe : S * e i = e i := by
        dsimp [S]; rw [Finset.sum_mul, Finset.sum_eq_single i]
        · exact (he i).isIdempotentElem.eq
        · intro j _ hji; exact horth j i hji
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      dsimp [rem]
      rw [sub_mul, (he_le_c₀ i).mul_eq_right (he i) hc₀.isStarProjection, hSe, sub_self]
    have hr_orth : ∀ i : Fin k, r * e i = 0 := fun i ↦ by
      calc r * e i = (r * rem) * e i := by rw [hr_le.mul_eq]
        _ = r * (rem * e i) := mul_assoc _ _ _
        _ = 0 := by rw [hrem_orth i, mul_zero]
    let e' : Fin (k + 1) → N := Fin.snoc e r
    refine ⟨e', ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [e'] using hr
      · simpa [e'] using he j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact absurd rfl hij
      · simpa [e'] using hr_orth j'
      · simpa [e'] using StarProjection.mul_eq_zero_symm_of_isStarProjection hr (he i') (hr_orth i')
      · simp only [e', Fin.snoc_castSucc]
        exact horth i' j' fun h ↦ hij (congrArg Fin.castSucc h)
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [e'] using hqr.symm
      · simpa [e'] using heq j
  have hz_rem_ab : StarProjection.IsAbelianProjection (z * rem) := by
    have hsub_z : StarProjection.MurrayVonNeumannSubequiv (z * rem) (z * q₀) := by
      have h := murrayVonNeumannSubequiv_mul_central hc₀ hsub2
      rwa [← mul_assoc, ← mul_assoc, h1z₁.mul_comm c₀] at h
    exact isAbelianProjection_of_murrayVonNeumannSubequiv
      (isAbelianProjection_of_projLe hq₀ (isStarProjection_mul_central hz hq₀.isStarProjection)
        (projLe_mul_central hz hq₀.isStarProjection))
      (isStarProjection_mul_central hz hrem_proj)
      hsub_z
  let f : Fin (k + 1) → N := Fin.snoc (fun i ↦ z * e i) (z * rem)
  refine ⟨z, k + 1, f, hz, hz_le_c₀, hz_ne, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [f] using hz_rem_ab
    · simp only [f, Fin.snoc_castSucc]
      exact isAbelianProjection_of_projLe
        (isAbelianProjection_of_murrayVonNeumannEquiv hq₀ (he j) (heq j))
        (isStarProjection_mul_central hz (he j))
        (projLe_mul_central hz (he j))
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [f] using projLe_mul_central_left hz (p := rem)
    · simpa [f] using projLe_mul_central_left hz (p := e j)
  · rw [Fin.sum_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
    change z * S + z * rem = z
    rw [← mul_add]
    dsimp [rem]
    rw [add_sub_cancel, hz_le_c₀.mul_eq]
private lemma corner_isStarProjection_of_projLe {N : VonNeumannAlgebra H} {z p : N}
    (hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p)
    (hpz : StarProjection.ProjLe p z) :
    IsStarProjection (⟨compressOp z.val p.val,
      compressOp_mem_cornerVonNeumannAlgebra z.property
          (isStarProjection_coe_val' hz.isStarProjection)
        p.property⟩ : cornerVonNeumannAlgebra N z.property
            (isStarProjection_coe_val' hz.isStarProjection)) := by
  have hz' := isStarProjection_coe_val' hz.isStarProjection
  have hzp : z.val * p.val * z.val = p.val := by
    have h1 := congrArg Subtype.val (hpz.mul_eq_right hp hz.isStarProjection)
    have h2 := congrArg Subtype.val hpz.mul_eq
    change z.val * p.val = p.val at h1
    change p.val * z.val = p.val at h2
    rw [h1, h2]
  have hlift : liftCornerOp z.val (compressOp z.val p.val) = p.val := by
    rw [liftCornerOp_compressOp hz', hzp]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    change liftCornerOp z.val (compressOp z.val p.val * compressOp z.val p.val) =
      liftCornerOp z.val (compressOp z.val p.val)
    rw [liftCornerOp_mul, hlift, (isStarProjection_coe_val' hp).isIdempotentElem.eq]
  · apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    change liftCornerOp z.val (star (compressOp z.val p.val)) =
        liftCornerOp z.val (compressOp z.val p.val)
    rw [liftCornerOp_star, hlift, (isStarProjection_coe_val' hp).isSelfAdjoint.star_eq]

/-- **Abelian-to-MASA partial isometry theorem:** given a concrete von Neumann algebra `N` with a
faithful tracial positive linear functional `Φ`, a nonzero abelian projection `q₀ ∈ N`, and a
MASA `B₁ ≤ N`, there exists a nonzero partial isometry `u ∈ N` with `u * star u ≤ q₀` and
`(star u * u).1 ∈ B₁`. -/
theorem exists_partialIsometry_from_abelian_to_masa {N B₁ : VonNeumannAlgebra H}
    {Φ : N →ₚ[ℂ] ℂ} (hΦ_tr : ∀ x y : N, Φ (x * y) = Φ (y * x)) (hΦ_faith : Φ.IsFaithful)
    {q₀ : N} (hq₀ : StarProjection.IsAbelianProjection q₀) (hq₀0 : q₀ ≠ 0)
    (hB₁ : IsMaximalAbelianSubalgebra N B₁) :
    ∃ u : N, IsStarPartialIsometry u ∧ u ≠ 0 ∧
      StarProjection.ProjLe (u * star u) q₀ ∧ (star u * u).val ∈ B₁ := by
  obtain ⟨z, m, e, hz, hz_le, hz0, he_ab, he_le_z, hsum_e⟩ :=
    exists_central_sum_abelian_of_abelian_proj hΦ_tr hΦ_faith hq₀ hq₀0
  have hz' : IsStarProjection z.val := isStarProjection_coe_val' hz.isStarProjection
  have hzB₁ : z.val ∈ B₁ := by
    rw [← hB₁.2, mem_relCommutant_iff]
    refine ⟨z.property, mem_commutant_iff.mpr fun b hb ↦ ?_⟩
    exact congrArg Subtype.val (hz.mul_comm ⟨b, hB₁.le hb⟩)
  let Nz := cornerVonNeumannAlgebra N z.property hz'
  let Dz := cornerVonNeumannAlgebra B₁ hzB₁ hz'
  have hlift_z : ∀ S : cornerSubspace z.val →L[ℂ] cornerSubspace z.val,
      z.val * liftCornerOp z.val S = liftCornerOp z.val S ∧
      liftCornerOp z.val S * z.val = liftCornerOp z.val S := fun S ↦
    ⟨Eq.trans (congrArg (· * _) (liftCornerOp_one hz').symm) (by rw [← liftCornerOp_mul, one_mul]),
     Eq.trans (congrArg (_ * ·) (liftCornerOp_one hz').symm) (by rw [← liftCornerOp_mul, mul_one])⟩
  have _ : Nontrivial Nz := ⟨⟨1, 0, fun h ↦ hz0 <| Subtype.ext <| by
    have h1 := congrArg (fun x : Nz ↦ liftCornerOp z.val x.val) h
    simpa [liftCornerOp_one hz', liftCornerOp_zero] using h1⟩⟩
  have hDz_masa : IsMaximalAbelianSubalgebra Nz Dz := by
    have hDz_le : Dz ≤ Nz := fun S hS ↦ hB₁.le hS
    refine ⟨hDz_le, le_antisymm ?_ (le_inf hDz_le ?_)⟩
    · intro S hS
      have hSN : S ∈ Nz := (mem_relCommutant_iff.mp hS).1
      have hSC : S ∈ Dz.commutant := (mem_relCommutant_iff.mp hS).2
      change liftCornerOp z.val S ∈ B₁
      rw [← hB₁.2, mem_relCommutant_iff]
      refine ⟨hSN, mem_commutant_iff.mpr fun b hb ↦ ?_⟩
      let bC : cornerSubspace z.val →L[ℂ] cornerSubspace z.val := compressOp z.val b
      have hbC : bC ∈ Dz := compressOp_mem_cornerVonNeumannAlgebra hzB₁ hz' hb
      have hcommC : bC * S = S * bC := mem_commutant_iff.mp hSC bC hbC
      have hliftC := congrArg (liftCornerOp z.val) hcommC
      rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hz'] at hliftC
      have hzb : z.val * b = b * z.val :=
        congrArg Subtype.val (hz.mul_comm ⟨b, hB₁.le hb⟩).symm
      have hlhs : z.val * b * z.val * liftCornerOp z.val S = b * liftCornerOp z.val S := by
        rw [mul_assoc (z.val * b), (hlift_z S).1, hzb, mul_assoc, (hlift_z S).1]
      have hrhs : liftCornerOp z.val S * (z.val * b * z.val) = liftCornerOp z.val S * b := by
        rw [← mul_assoc, ← mul_assoc, (hlift_z S).2, mul_assoc, ← hzb, ← mul_assoc, (hlift_z S).2]
      rw [hlhs, hrhs] at hliftC
      exact hliftC
    · intro S hS
      rw [mem_commutant_iff]
      intro T hT
      apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
      rw [liftCornerOp_mul, liftCornerOp_mul]
      exact hB₁.isAbelian.comm hT hS
  let liftM (S : Nz) : N := ⟨liftCornerOp z.val S.val, S.property⟩
  have hliftM_zero : liftM 0 = 0 := Subtype.ext (liftCornerOp_zero z.val)
  have hliftM_add : ∀ S₁ S₂ : Nz, liftM (S₁ + S₂) = liftM S₁ + liftM S₂ := fun S₁ S₂ ↦
    Subtype.ext (liftCornerOp_add z.val S₁.val S₂.val)
  have hliftM_smul : ∀ (c : ℂ) (S : Nz), liftM (c • S) = c • liftM S := fun c S ↦
    Subtype.ext (liftCornerOp_smul z.val c S.val)
  have hliftM_mul : ∀ S₁ S₂ : Nz, liftM (S₁ * S₂) = liftM S₁ * liftM S₂ := fun S₁ S₂ ↦
    Subtype.ext (liftCornerOp_mul z.val S₁.val S₂.val)
  have hliftM_star : ∀ S : Nz, liftM (star S) = star (liftM S) := fun S ↦
    Subtype.ext (liftCornerOp_star z.val S.val)
  have hliftM_sub : ∀ S₁ S₂ : Nz, liftM (S₁ - S₂) = liftM S₁ - liftM S₂ := fun S₁ S₂ ↦
    Subtype.ext <| by
      change liftCornerOp z.val (S₁.val - S₂.val) =
          liftCornerOp z.val S₁.val - liftCornerOp z.val S₂.val
      rw [sub_eq_add_neg, sub_eq_add_neg, liftCornerOp_add, ← neg_one_smul ℂ S₂.val,
        liftCornerOp_smul, neg_one_smul]
  have hliftM_mono : Monotone liftM := fun S₁ S₂ hS ↦ by
    rw [← sub_nonneg, ← hliftM_sub]
    have hpos : 0 ≤ S₂.val - S₁.val := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hS)
    rw [← Subtype.coe_le_coe]
    change (0 : H →L[ℂ] H) ≤ liftCornerOp z.val (S₂.val - S₁.val)
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hpos ⊢
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
      rw [isSelfAdjoint_iff, ← liftCornerOp_star]
      exact congrArg (liftCornerOp z.val)
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hpos.1)),
      fun v ↦ ?_⟩
    have hinner : ⟪liftCornerOp z.val (S₂.val - S₁.val) v, v⟫_ℂ =
        ⟪(S₂.val - S₁.val) ((cornerSubspace z.val).orthogonalProjectionOnto v),
          (cornerSubspace z.val).orthogonalProjectionOnto v⟫_ℂ := by
      let Pz := (cornerSubspace z.val).orthogonalProjectionOnto
      have hv_split : v = (Pz v : H) + (v - (Pz v : H)) := by abel
      have horth_v : v - (Pz v : H) ∈ (cornerSubspace z.val)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal v
      rw [liftCornerOp_apply]
      calc ⟪((S₂.val - S₁.val) (Pz v) : H), v⟫_ℂ
          = ⟪((S₂.val - S₁.val) (Pz v) : H), (Pz v : H) + (v - (Pz v : H))⟫_ℂ := by
            rw [← hv_split]
        _ = ⟪((S₂.val - S₁.val) (Pz v) : H), (Pz v : H)⟫_ℂ +
              ⟪((S₂.val - S₁.val) (Pz v) : H), v - (Pz v : H)⟫_ℂ := inner_add_right _ _ _
        _ = ⟪(S₂.val - S₁.val) (Pz v), Pz v⟫_ℂ := by
            rw [(Submodule.mem_orthogonal (cornerSubspace z.val) (v - (Pz v : H))).mp horth_v _
              ((S₂.val - S₁.val) (Pz v)).property, add_zero]; rfl
    rw [hinner]
    exact hpos.2 _
  let Φz : Nz →ₚ[ℂ] ℂ :=
    { toFun := fun S ↦ Φ (liftM S)
      map_add' := fun S₁ S₂ ↦ by rw [hliftM_add, map_add]
      map_smul' := fun c S ↦ by rw [hliftM_smul, map_smul]; rfl
      monotone' := fun S₁ S₂ hS ↦ OrderHomClass.mono Φ (hliftM_mono hS) }
  have hΦz_tr : ∀ S₁ S₂ : Nz, Φz (S₁ * S₂) = Φz (S₂ * S₁) := fun S₁ S₂ ↦ by
    change Φ (liftM (S₁ * S₂)) = Φ (liftM (S₂ * S₁))
    rw [hliftM_mul, hliftM_mul, hΦ_tr]
  have hΦz_faith : Φz.IsFaithful := fun S h0 ↦ by
    have h1 : Φ (star (liftM S) * liftM S) = 0 := by
      change Φ (liftM (star S * S)) = 0 at h0
      rwa [hliftM_mul, hliftM_star] at h0
    have h2 : liftM S = 0 := hΦ_faith (liftM S) h1
    apply Subtype.ext
    exact Function.LeftInverse.injective (compressOp_liftCornerOp z.val) <| by
      simpa [liftM, liftCornerOp_zero] using congrArg Subtype.val h2
  let ez : Fin m → Nz := fun i ↦
    ⟨compressOp z.val (e i).val, compressOp_mem_cornerVonNeumannAlgebra z.property hz'
        (e i).property⟩
  have hez_lift : ∀ i : Fin m, liftM (ez i) = e i := fun i ↦ Subtype.ext <| by
    change liftCornerOp z.val (compressOp z.val (e i).val) = (e i).val
    rw [liftCornerOp_compressOp hz']
    have h1 := congrArg Subtype.val
      ((he_le_z i).mul_eq_right (he_ab i).isStarProjection hz.isStarProjection)
    have h2 := congrArg Subtype.val (he_le_z i).mul_eq
    change z.val * (e i).val = (e i).val at h1
    change (e i).val * z.val = (e i).val at h2
    rw [h1, h2]
  have hez_ab : ∀ i : Fin m, StarProjection.IsAbelianProjection (ez i) := fun i ↦ by
    refine ⟨corner_isStarProjection_of_projLe hz (he_ab i).isStarProjection (he_le_z i),
      fun x y ↦ ?_⟩
    apply Subtype.ext
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    have h := (he_ab i).corner_mul_comm (liftM x) (liftM y)
    have hval := congrArg Subtype.val h
    have hlift_e : liftCornerOp z.val (ez i).val = (e i).val := congrArg Subtype.val (hez_lift i)
    simpa [liftM, hlift_e, liftCornerOp_mul] using hval
  have hez_sum : ∑ i : Fin m, ez i = 1 := by
    have hlift_sum : ∀ s : Finset (Fin m), liftM (∑ i ∈ s, ez i) = ∑ i ∈ s, e i := fun s ↦ by
      refine Finset.induction_on s ?_ fun i s' hi ih ↦ ?_
      · rw [Finset.sum_empty, Finset.sum_empty, hliftM_zero]
      · rw [Finset.sum_insert hi, Finset.sum_insert hi, hliftM_add, hez_lift i, ih]
    have hsum1 : liftM (∑ i : Fin m, ez i) = z := (hlift_sum Finset.univ).trans hsum_e
    apply Subtype.ext
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    have h1 : liftCornerOp z.val (1 : Nz).val = z.val := liftCornerOp_one hz'
    exact (congrArg Subtype.val hsum1).trans h1.symm
  obtain ⟨Pz, hPzD, hPz_ab, hPz0⟩ :=
    exists_abelian_proj_in_masa_of_abelian_sum hΦz_tr hΦz_faith ez hez_ab hez_sum hDz_masa
  let r : N := liftM Pz
  have hrB₁ : r.val ∈ B₁ := hPzD
  have hr_ne : r ≠ 0 := fun h0 ↦ hPz0 <| Subtype.ext <|
    Function.LeftInverse.injective (compressOp_liftCornerOp z.val) <| by
      simpa [r, liftM, liftCornerOp_zero] using congrArg Subtype.val h0
  have hr_proj : IsStarProjection r :=
    ⟨by rw [IsIdempotentElem, ← hliftM_mul, hPz_ab.isStarProjection.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, ← hliftM_star, hPz_ab.isStarProjection.isSelfAdjoint.star_eq]⟩
  have hr_le_z : StarProjection.ProjLe r z := by
    rw [StarProjection.projLe_iff]
    exact Subtype.ext (hlift_z Pz.val).2
  have hr_ab : StarProjection.IsAbelianProjection r := by
    refine ⟨hr_proj, fun x y ↦ ?_⟩
    let xC : Nz := ⟨compressOp z.val x.val, compressOp_mem_cornerVonNeumannAlgebra z.property hz'
        x.property⟩
    let yC : Nz := ⟨compressOp z.val y.val, compressOp_mem_cornerVonNeumannAlgebra z.property hz'
        y.property⟩
    have hrc (w : N) : r * w * r =
        liftM (Pz * ⟨compressOp z.val w.val,
          compressOp_mem_cornerVonNeumannAlgebra z.property hz' w.property⟩ * Pz) :=
      Subtype.ext <| by
        change liftCornerOp z.val Pz.val * w.val * liftCornerOp z.val Pz.val =
          liftCornerOp z.val (Pz.val * compressOp z.val w.val * Pz.val)
        rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hz',
          ← mul_assoc (liftCornerOp z.val Pz.val) (z.val * w.val) z.val,
          ← mul_assoc (liftCornerOp z.val Pz.val) z.val w.val, (hlift_z Pz.val).2,
          mul_assoc (liftCornerOp z.val Pz.val * w.val) z.val, (hlift_z Pz.val).1]
    rw [hrc x, hrc y, ← hliftM_mul, ← hliftM_mul, hPz_ab.corner_mul_comm xC yC]
  have
    hcs_r_le : StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
    N r) (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport N q₀) := by
    have h1 : StarProjection.ProjLe (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
      N r) z :=
      projLe_central_of_mul_eq_self N hz (hr_le_z.mul_eq_right hr_proj hz.isStarProjection)
    exact h1.trans hz_le
  obtain ⟨u, hu_src, hu_rng⟩ :=
    murrayVonNeumannEquiv_of_abelian_centralSupport N hq₀ hr_ab hcs_r_le
  have hu_pi : IsStarPartialIsometry u :=
    isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (hu_src ▸ hr_proj)
  have hu_ne : u ≠ 0 := fun h0 ↦ hr_ne <| by rw [← hu_src, h0, mul_zero]
  refine ⟨u, hu_pi, hu_ne, ?_, by rwa [hu_src]⟩
  rw [hu_rng]
  exact projLe_mul_central (isCentralStarProjection_centralSupport N r) hq₀.isStarProjection

end MasaAbelianCorner

end VonNeumannAlgebra
