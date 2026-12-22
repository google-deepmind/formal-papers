module

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Adjoints of Unbounded Resolvents and Complex-Linear Hilbert-Space Semigroup Adjoints

This module develops Hilbert-space adjoint theory for unbounded partial linear operators
(`LinearPMap`) and their resolvents, together with complex-linear adjoint semigroups and complex
generators extending `TauCeti.Semigroups.StronglyContinuousSemigroup.hilbertAdjoint`.

## Main definitions

Within `PaperLib.Semigroups`:

* `upperTriangularWithLp`, `lowerTriangularWithLp`: explicit $2 \times 2$ triangular operators on
  `WithLp 2 (ℂ × ℂ)`.

## Main results

* `PaperLib.LinearPMap.adjoint_neg`: negation law `(-T)† = -T†` for unbounded operators.
* `PaperLib.LinearPMap.conj_mem_resolventSet_adjoint`,
  `PaperLib.LinearPMap.IsClosed.conj_mem_resolventSet_adjoint_iff`,
  `PaperLib.LinearPMap.adjoint_resolvent_eq_resolvent_adjoint`,
  `PaperLib.LinearPMap.norm_resolvent_adjoint_conj`:
  resolvent duality `R(z*, A†) = R(z, A)†` and operator-norm preservation for adjoints.
* `PaperLib.Semigroups.StronglyContinuousSemigroup` adjoint complex-linearity and generator results:
  `IsComplexLinear.hilbertAdjoint`, `hilbertAdjoint_complexLinearOperator`,
  `hilbertAdjoint_complexGenerator`,
  `conj_mem_resolventSet_hilbertAdjoint_complexGenerator_iff`,
  `resolvent_hilbertAdjoint_complexGenerator`, and
  `norm_resolvent_hilbertAdjoint_complexGenerator`.
* Concrete non-self-adjoint examples on `ℂ` and `WithLp 2 (ℂ × ℂ)` (`upperTriangularWithLp`,
  `lowerTriangularWithLp`).

## References

* Jan van Neerven, *The Adjoint of a Semigroup of Linear Operators*, Lecture Notes in Mathematics,
  Springer, 1992, DOI `10.1007/bfb0085008`.
* R. S. Phillips, *The adjoint semi-group*, Pacific J. Math. **5** (1955), no. 2, 269–283,
  DOI `10.2140/pjm.1955.5.269`.
* Klaus-Jochen Engel and Rainer Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics, Springer, 2000, DOI `10.1007/b97696`.
* Loris Arnold, *Behavior of Kreiss bounded $C_0$-semigroups on a Hilbert space*,
  arXiv:2206.10426 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace NNReal

namespace PaperLib.LinearPMap

open _root_.LinearPMap

/-! ### 1. Algebraic and resolvent properties of `LinearPMap.adjoint` -/

section LinearPMapAdjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Negating an unbounded partial linear map negates its Hilbert-space adjoint: `(-T)† = -T†`. -/
theorem adjoint_neg (T : E →ₗ.[𝕜] F) : (-T).adjoint = -(T.adjoint) := by
  classical
  have hdom : (-T).adjoint.domain = (-(T.adjoint)).domain := by
    ext y
    rw [_root_.LinearPMap.neg_domain, mem_adjoint_domain_iff, mem_adjoint_domain_iff]
    have h_eq : ⇑((innerₛₗ 𝕜 y).comp (-T).toFun) =
        fun x : T.domain ↦ -((innerₛₗ 𝕜 y).comp T.toFun) x :=
      funext fun x ↦ by simp [_root_.LinearPMap.neg_apply]
    constructor <;> intro hy
    · rw [h_eq] at hy
      have hneg := hy.neg
      convert hneg using 1
      ext x
      simp
    · rw [h_eq]
      exact hy.neg
  refine _root_.LinearPMap.ext hdom fun y hy₁ hy₂ ↦ ?_
  have hyT : y ∈ T.adjoint.domain := by simpa [_root_.LinearPMap.neg_domain] using hy₂
  by_cases hd : Dense (T.domain : Set E)
  · have hd' : Dense ((-T).domain : Set E) := by
      simpa [_root_.LinearPMap.neg_domain] using hd
    have hval : (-T).adjoint ⟨y, hy₁⟩ = -(T.adjoint ⟨y, hyT⟩) := by
      refine adjoint_apply_eq hd' ⟨y, hy₁⟩ fun x ↦ ?_
      have hfa := adjoint_isFormalAdjoint hd ⟨y, hyT⟩ ⟨(x : E), x.property⟩
      rw [inner_neg_left, hfa]
      change -⟪y, T ⟨(x : E), x.property⟩⟫_𝕜 = ⟪y, (-T) x⟫_𝕜
      rw [← inner_neg_right]
      rfl
    simpa [_root_.LinearPMap.neg_apply] using hval
  · have hd' : ¬Dense ((-T).domain : Set E) := by
      simpa [_root_.LinearPMap.neg_domain] using hd
    rw [adjoint_apply_of_not_dense hd' ⟨y, hy₁⟩, _root_.LinearPMap.neg_apply,
      adjoint_apply_of_not_dense hd ⟨y, hyT⟩, neg_zero]

end LinearPMapAdjoint

section ResolventAdjoint

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma isResolventAt_adjoint {A : E →ₗ.[𝕜] E} (hd : Dense (A.domain : Set E))
    {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    A†.IsResolventAt ((starRingEnd 𝕜) z) (A.resolvent z).adjoint := by
  set R := A.resolvent z
  have hpair : ∀ (y : E) (x : A.domain),
      ⟪(starRingEnd 𝕜) z • R.adjoint y - y, (x : E)⟫_𝕜 = ⟪R.adjoint y, A x⟫_𝕜 := fun y x ↦ by
    have hx_left : R (z • (x : E) - A x) = (x : E) := resolvent_smul_sub_apply hz x
    calc ⟪(starRingEnd 𝕜) z • R.adjoint y - y, (x : E)⟫_𝕜
        = z * ⟪R.adjoint y, (x : E)⟫_𝕜 - ⟪y, (x : E)⟫_𝕜 := by
          simp only [inner_sub_left, inner_smul_left, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
      _ = z * ⟪R.adjoint y, (x : E)⟫_𝕜 - ⟪y, R (z • (x : E) - A x)⟫_𝕜 := by
          conv_lhs => rhs; rw [← hx_left]
      _ = z * ⟪R.adjoint y, (x : E)⟫_𝕜 - ⟪R.adjoint y, z • (x : E) - A x⟫_𝕜 := by
          rw [← _root_.ContinuousLinearMap.adjoint_inner_left R (z • (x : E) - A x) y]
      _ = ⟪R.adjoint y, A x⟫_𝕜 := by
          simp only [inner_sub_right, inner_smul_right]
          ring
  have hmem : ∀ y : E, R.adjoint y ∈ A†.domain := fun y ↦
    mem_adjoint_domain_of_exists (R.adjoint y) ⟨(starRingEnd 𝕜) z • R.adjoint y - y, hpair y⟩
  refine ⟨hmem, fun y ↦ ?_, fun w ↦ ?_⟩
  · have hAadj : A† ⟨R.adjoint y, hmem y⟩ = (starRingEnd 𝕜) z • R.adjoint y - y :=
      adjoint_apply_eq hd ⟨R.adjoint y, hmem y⟩ (hpair y)
    rw [hAadj, sub_sub_cancel]
  · refine ext_inner_left 𝕜 fun u ↦ ?_
    have hRu_mem : R u ∈ A.domain := resolvent_mem_domain hz u
    have hformal : ⟪A ⟨R u, hRu_mem⟩, (w : E)⟫_𝕜 = ⟪R u, A† w⟫_𝕜 :=
      (adjoint_isFormalAdjoint hd).symm ⟨R u, hRu_mem⟩ w
    have hRu_eq : A ⟨R u, hRu_mem⟩ = z • R u - u := apply_resolvent hz u
    calc ⟪u, R.adjoint ((starRingEnd 𝕜) z • (w : E) - A† w)⟫_𝕜
        = ⟪R u, (starRingEnd 𝕜) z • (w : E) - A† w⟫_𝕜 :=
          _root_.ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = (starRingEnd 𝕜) z * ⟪R u, (w : E)⟫_𝕜 - ⟪A ⟨R u, hRu_mem⟩, (w : E)⟫_𝕜 := by
          rw [inner_sub_right, inner_smul_right, hformal]
      _ = (starRingEnd 𝕜) z * ⟪R u, (w : E)⟫_𝕜 - ⟪z • R u - u, (w : E)⟫_𝕜 := by
          rw [hRu_eq]
      _ = ⟪u, (w : E)⟫_𝕜 := by
          simp only [inner_sub_left, inner_smul_left]
          ring

/-- If `A : E →ₗ.[𝕜] E` is densely defined on a Hilbert space and
`z ∈ A.continuousResolventSet`, then `(starRingEnd 𝕜) z ∈ A†.continuousResolventSet`. -/
theorem conj_mem_resolventSet_adjoint {A : E →ₗ.[𝕜] E} (hd : Dense (A.domain : Set E))
    {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    (starRingEnd 𝕜) z ∈ A†.continuousResolventSet :=
  (isResolventAt_adjoint hd hz).mem_continuousResolventSet

/-- **Adjoint resolvent identity**: for a densely defined operator `A` on a Hilbert space and
`z ∈ A.continuousResolventSet`, `A†.resolvent ((starRingEnd 𝕜) z) = (A.resolvent z).adjoint`. -/
theorem adjoint_resolvent_eq_resolvent_adjoint {A : E →ₗ.[𝕜] E} (hd : Dense (A.domain : Set E))
    {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    A†.resolvent ((starRingEnd 𝕜) z) = (A.resolvent z).adjoint :=
  resolvent_eq_of_isResolventAt (isResolventAt_adjoint hd hz)

/-- For a closed densely defined operator `A` on a Hilbert space,
`(starRingEnd 𝕜) z ∈ A†.continuousResolventSet ↔ z ∈ A.continuousResolventSet`. -/
theorem IsClosed.conj_mem_resolventSet_adjoint_iff {A : E →ₗ.[𝕜] E} (hc : A.IsClosed)
    (hd : Dense (A.domain : Set E)) {z : 𝕜} :
    (starRingEnd 𝕜) z ∈ A†.continuousResolventSet ↔ z ∈ A.continuousResolventSet := by
  refine ⟨fun hconj ↦ ?_, conj_mem_resolventSet_adjoint hd⟩
  have hdouble := conj_mem_resolventSet_adjoint (dense_adjoint_domain hc.isClosable) hconj
  simpa only [_root_.LinearPMap.adjoint_adjoint hc hd, starRingEnd_self_apply] using hdouble

/-- Norm preservation of the adjoint resolvent:
`‖A†.resolvent ((starRingEnd 𝕜) z)‖ = ‖A.resolvent z‖`. -/
theorem norm_resolvent_adjoint_conj {A : E →ₗ.[𝕜] E} (hd : Dense (A.domain : Set E))
    {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    ‖A†.resolvent ((starRingEnd 𝕜) z)‖ = ‖A.resolvent z‖ := by
  rw [adjoint_resolvent_eq_resolvent_adjoint hd hz, LinearIsometryEquiv.norm_map]

end ResolventAdjoint

end PaperLib.LinearPMap

/-! ### 2. Complex-linear Hilbert-space adjoint semigroups and complex generators -/

namespace PaperLib.Semigroups

open TauCeti.Semigroups

section ComplexHilbertAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace StronglyContinuousSemigroup

/-- If a `C₀`-semigroup `S` on a complex Hilbert space `H` is complex-linear, then its
Hilbert-space adjoint `S.hilbertAdjoint` (for `InnerProductSpace.rclikeToReal ℂ H`) is also
complex-linear. -/
theorem IsComplexLinear.hilbertAdjoint {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    S.hilbertAdjoint.IsComplexLinear := by
  intro _
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.hilbertAdjoint_apply,
    ← S.complexLinearOperator_restrictScalars hS t,
    _root_.ContinuousLinearMap.adjoint_restrictScalars,
    _root_.ContinuousLinearMap.coe_restrictScalars']
  exact (_root_.ContinuousLinearMap.adjoint (S.complexLinearOperator hS t)).map_smul z x

/-- At each time `t : ℝ≥0`, the complex-linear operator of `S.hilbertAdjoint` is the complex
Hilbert adjoint of `S.complexLinearOperator hS t`. -/
theorem hilbertAdjoint_complexLinearOperator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (t : ℝ≥0) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    S.hilbertAdjoint.complexLinearOperator (IsComplexLinear.hilbertAdjoint hS) t =
      (S.complexLinearOperator hS t).adjoint := by
  intro _
  ext x
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.hilbertAdjoint_apply_apply,
    ← S.complexLinearOperator_restrictScalars hS t,
    _root_.ContinuousLinearMap.adjoint_restrictScalars,
    _root_.ContinuousLinearMap.coe_restrictScalars']

omit [CompleteSpace H] in
private lemma complex_inner_I_smul_left (u v : H) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ⟪Complex.I • u, v⟫_ℝ = (⟪u, v⟫_ℂ).im := by
  intro _
  rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, inner_smul_left]
  simp

/-- **Complex adjoint generator theorem**: for a complex-linear `C₀`-semigroup `S` on a complex
Hilbert space `H` (equipped with `InnerProductSpace.rclikeToReal ℂ H`), the complex generator of
`S.hilbertAdjoint` equals `(S.complexGenerator hS).adjoint`. -/
theorem hilbertAdjoint_complexGenerator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    S.hilbertAdjoint.complexGenerator (IsComplexLinear.hilbertAdjoint hS) =
      (S.complexGenerator hS).adjoint := by
  intro _
  let A := S.complexGenerator hS
  let Sadj := S.hilbertAdjoint
  have hSadj : Sadj.IsComplexLinear := IsComplexLinear.hilbertAdjoint hS
  have hpair : ∀ (x : A.domain) {y w : H},
      (∀ (u : H) (hu : u ∈ S.domain),
        ⟪S.generator ⟨u, S.generator_domain.symm ▸ hu⟩, y⟫_ℝ = ⟪u, w⟫_ℝ) →
      ⟪w, (x : H)⟫_ℂ = ⟪y, A x⟫_ℂ := fun x y w hw ↦ by
    have hxA : (x : H) ∈ S.complexDomain hS := by
      rw [← S.complexGenerator_domain hS]; exact x.property
    have hxS : (x : H) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp hxA
    have hIxA : Complex.I • (x : H) ∈ A.domain := A.domain.smul_mem Complex.I x.property
    have hIxC : Complex.I • (x : H) ∈ S.complexDomain hS := by
      rw [← S.complexGenerator_domain hS]; exact hIxA
    have hIxS : Complex.I • (x : H) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp hIxC
    have hAx_eq : A x = S.generator ⟨(x : H), S.generator_domain.symm ▸ hxS⟩ :=
      S.complexGenerator_apply hS x
    have hAIx_eq : S.generator ⟨Complex.I • (x : H), S.generator_domain.symm ▸ hIxS⟩ =
        Complex.I • A x := by
      rw [← S.complexGenerator_apply hS ⟨Complex.I • (x : H), hIxA⟩]
      exact A.map_smul Complex.I x
    have hre : (⟪w, (x : H)⟫_ℂ).re = (⟪y, A x⟫_ℂ).re := by
      rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner ℂ, real_inner_comm,
        ← hw (x : H) hxS, ← hAx_eq, real_inner_eq_re_inner ℂ, RCLike.re_to_complex,
        ← inner_conj_symm y (A x), Complex.conj_re]
    have him : (⟪w, (x : H)⟫_ℂ).im = (⟪y, A x⟫_ℂ).im := by
      have him1 : (⟪w, (x : H)⟫_ℂ).im = -(⟪(x : H), w⟫_ℂ).im := by
        rw [← inner_conj_symm (x : H) w, Complex.conj_im, neg_neg]
      have him2 : (⟪(x : H), w⟫_ℂ).im = ⟪Complex.I • (x : H), w⟫_ℝ :=
        (complex_inner_I_smul_left (x : H) w).symm
      have him3 : ⟪S.generator ⟨Complex.I • (x : H), S.generator_domain.symm ▸ hIxS⟩, y⟫_ℝ =
          (⟪Complex.I • A x, y⟫_ℂ).re := by
        rw [hAIx_eq, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
      have him4 : (⟪Complex.I • A x, y⟫_ℂ).re = (⟪A x, y⟫_ℂ).im := by
        rw [inner_smul_left]; simp
      have him5 : (⟪A x, y⟫_ℂ).im = -(⟪y, A x⟫_ℂ).im := by
        rw [← inner_conj_symm (A x) y, Complex.conj_im]
      rw [him1, him2, ← hw (Complex.I • (x : H)) hIxS, him3, him4, him5, neg_neg]
    exact Complex.ext hre him
  have hdenseA : Dense (A.domain : Set H) := by
    rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS
  have hdom : (Sadj.complexGenerator hSadj).domain = A.adjoint.domain := by
    ext y
    rw [Sadj.complexGenerator_domain hSadj, Sadj.mem_complexDomain_iff hSadj,
      S.mem_hilbertAdjoint_domain_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hy ↦ ?_⟩
    · exact _root_.LinearPMap.mem_adjoint_domain_of_exists y ⟨w, fun x ↦ hpair x hw⟩
    · refine ⟨A.adjoint ⟨y, hy⟩, fun u hu ↦ ?_⟩
      have huA : u ∈ A.domain := by
        rw [S.complexGenerator_domain hS]; exact (S.mem_complexDomain_iff hS u).mpr hu
      have hform := _root_.LinearPMap.adjoint_isFormalAdjoint hdenseA ⟨y, hy⟩ ⟨u, huA⟩
      have hAu : A ⟨u, huA⟩ = S.generator ⟨u, S.generator_domain.symm ▸ hu⟩ :=
        S.complexGenerator_apply hS ⟨u, huA⟩
      have hre := congrArg Complex.re hform
      dsimp only at hre
      rw [hAu, ← RCLike.re_to_complex, ← real_inner_eq_re_inner ℂ,
        ← RCLike.re_to_complex, ← real_inner_eq_re_inner ℂ,
        real_inner_comm u (A.adjoint ⟨y, hy⟩),
        real_inner_comm (S.generator ⟨u, S.generator_domain.symm ▸ hu⟩) y] at hre
      exact hre.symm
  refine _root_.LinearPMap.ext hdom fun y hy₁ hy₂ ↦ ?_
  have hyC : y ∈ Sadj.complexDomain hSadj := by
    rw [← Sadj.complexGenerator_domain hSadj]; exact hy₁
  have hyS : y ∈ Sadj.domain := (Sadj.mem_complexDomain_iff hSadj y).mp hyC
  have hgen_eq : Sadj.complexGenerator hSadj ⟨y, hy₁⟩ =
      Sadj.generator ⟨y, Sadj.generator_domain.symm ▸ hyS⟩ :=
    Sadj.complexGenerator_apply hSadj ⟨y, hy₁⟩
  have hinner : ∀ (u : H) (hu : u ∈ S.domain),
      ⟪S.generator ⟨u, S.generator_domain.symm ▸ hu⟩, y⟫_ℝ =
        ⟪u, Sadj.generator ⟨y, Sadj.generator_domain.symm ▸ hyS⟩⟫_ℝ := fun u hu ↦
    S.hilbertAdjoint_generator_inner hu hyS
  have hadj_eq : A.adjoint ⟨y, hy₂⟩ =
      Sadj.generator ⟨y, Sadj.generator_domain.symm ▸ hyS⟩ := by
    refine _root_.LinearPMap.adjoint_apply_eq hdenseA ⟨y, hy₂⟩ fun x ↦ ?_
    exact hpair x hinner
  exact hgen_eq.trans hadj_eq.symm

/-- For a complex-linear `C₀`-semigroup `S` on a complex Hilbert space `H`,
`starRingEnd ℂ z ∈
(S.hilbertAdjoint.complexGenerator (IsComplexLinear.hilbertAdjoint hS)).continuousResolventSet ↔
z ∈ (S.complexGenerator hS).continuousResolventSet`. -/
theorem conj_mem_resolventSet_hilbertAdjoint_complexGenerator_iff
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {z : ℂ} :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    starRingEnd ℂ z ∈
        (S.hilbertAdjoint.complexGenerator
          (IsComplexLinear.hilbertAdjoint hS)).continuousResolventSet ↔
      z ∈ (S.complexGenerator hS).continuousResolventSet := by
  intro _
  rw [hilbertAdjoint_complexGenerator S hS]
  have hdense : Dense ((S.complexGenerator hS).domain : Set H) := by
    rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS
  exact PaperLib.LinearPMap.IsClosed.conj_mem_resolventSet_adjoint_iff
    (S.isClosed_complexGenerator hS) hdense

/-- Resolvent formula for the complex adjoint generator:
`(S.hilbertAdjoint.complexGenerator (IsComplexLinear.hilbertAdjoint hS)).resolvent
(starRingEnd ℂ z) = ((S.complexGenerator hS).resolvent z).adjoint`. -/
theorem resolvent_hilbertAdjoint_complexGenerator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {z : ℂ}
    (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    (S.hilbertAdjoint.complexGenerator (IsComplexLinear.hilbertAdjoint hS)).resolvent
        (starRingEnd ℂ z) =
      ((S.complexGenerator hS).resolvent z).adjoint := by
  intro _
  rw [hilbertAdjoint_complexGenerator S hS]
  have hdense : Dense ((S.complexGenerator hS).domain : Set H) := by
    rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS
  exact PaperLib.LinearPMap.adjoint_resolvent_eq_resolvent_adjoint hdense hz

/-- Norm preservation for the complex adjoint generator resolvent:
`‖(S.hilbertAdjoint.complexGenerator (IsComplexLinear.hilbertAdjoint hS)).resolvent
(starRingEnd ℂ z)‖ = ‖(S.complexGenerator hS).resolvent z‖`. -/
theorem norm_resolvent_hilbertAdjoint_complexGenerator (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {z : ℂ}
    (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ‖(S.hilbertAdjoint.complexGenerator (IsComplexLinear.hilbertAdjoint hS)).resolvent
        (starRingEnd ℂ z)‖ =
      ‖(S.complexGenerator hS).resolvent z‖ := by
  intro _
  rw [resolvent_hilbertAdjoint_complexGenerator S hS hz, LinearIsometryEquiv.norm_map]

end StronglyContinuousSemigroup

end ComplexHilbertAdjoint

/-! ### 3. Nontrivial examples on `ℂ` and `WithLp 2 (ℂ × ℂ)` -/

section Examples

private theorem ofBounded_complex_isComplexLinear {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) :
    (StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)).IsComplexLinear := by
  refine StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (A := (B : H →ₗ[ℂ] H).toPMap ⊤) ?_
  rw [StronglyContinuousSemigroup.ofBounded_generator]
  refine LinearPMap.ext (by ext x; simp) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.restrictScalars_apply]
  rfl

private theorem ofBounded_complexGenerator {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) :
    (StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)).complexGenerator
        (ofBounded_complex_isComplexLinear B) =
      (B : H →ₗ[ℂ] H).toPMap ⊤ := by
  refine StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
  rw [StronglyContinuousSemigroup.ofBounded_generator]
  refine LinearPMap.ext (by ext x; simp) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.restrictScalars_apply]
  rfl

/- **Nontrivial complex example on `ℂ`**: `S = ofBounded ((-I) • id)` has complex generator
`(-I) • id` while its Hilbert-space adjoint semigroup `S.hilbertAdjoint` has complex generator
`I • id ≠ (-I) • id`. -/
example :
    let B : ℂ →L[ℂ] ℂ := (-Complex.I) • ContinuousLinearMap.id ℂ ℂ
    let S := StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)
    let hS : S.IsComplexLinear := StronglyContinuousSemigroup.isComplexLinear_of_I_smul _ fun t x ↦
      by
        have hcomm : Commute ((t : ℝ) • B.restrictScalars ℝ)
            ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) := by
          ext w
          simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars', smul_apply,
            ContinuousLinearMap.id_apply, map_smul]
        have hexp := hcomm.exp_left
        simpa [S, StronglyContinuousSemigroup.ofBounded_apply] using DFunLike.congr_fun hexp x
    S.hilbertAdjoint.complexGenerator
        (StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS) =
        (((Complex.I • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) ∧
      S.hilbertAdjoint.complexGenerator
          (StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS) ≠
        S.complexGenerator hS := by
  intro B S hS
  have hS_eq : hS = ofBounded_complex_isComplexLinear B := Subsingleton.elim _ _
  have hadjB : ContinuousLinearMap.adjoint B = Complex.I • ContinuousLinearMap.id ℂ ℂ := by
    ext1
    refine ext_inner_right ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [B, mul_comm]
  have hgen_adj :
      S.hilbertAdjoint.complexGenerator
          (StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS) =
        (((Complex.I • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) := by
    rw [StronglyContinuousSemigroup.hilbertAdjoint_complexGenerator S hS, hS_eq,
      ofBounded_complexGenerator B,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_univ, hadjB]
  refine ⟨hgen_adj, fun hne ↦ ?_⟩
  have heq :
      (((Complex.I • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) =
        (B : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := by
    rw [← hgen_adj, hne, hS_eq, ofBounded_complexGenerator B]
  have h1 := LinearPMap.congr_fun heq (x := (1 : ℂ)) (by simp) (by simp)
  have him := congrArg Complex.im h1
  simp [B] at him
  linarith

/-- Upper-triangular $2 \times 2$ operator `[[1, c], [0, 0]]` on `WithLp 2 (ℂ × ℂ)`. -/
def upperTriangularWithLp (c : ℂ) :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm :
      ℂ × ℂ →L[ℂ] WithLp 2 (ℂ × ℂ)).comp
    (((ContinuousLinearMap.fst ℂ ℂ ℂ + c • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (0 : ℂ × ℂ →L[ℂ] ℂ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ :
        WithLp 2 (ℂ × ℂ) →L[ℂ] ℂ × ℂ))

/-- Unfolding equation for `PaperLib.Semigroups.upperTriangularWithLp`. -/
theorem upperTriangularWithLp_def (c : ℂ) :
    upperTriangularWithLp c =
      ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm :
          ℂ × ℂ →L[ℂ] WithLp 2 (ℂ × ℂ)).comp
        (((ContinuousLinearMap.fst ℂ ℂ ℂ + c • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
          (0 : ℂ × ℂ →L[ℂ] ℂ)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ :
            WithLp 2 (ℂ × ℂ) →L[ℂ] ℂ × ℂ)) := by
  rw [upperTriangularWithLp]

/-- Evaluation of `PaperLib.Semigroups.upperTriangularWithLp`. -/
@[simp, grind =]
theorem upperTriangularWithLp_apply (c : ℂ) (p : WithLp 2 (ℂ × ℂ)) :
    upperTriangularWithLp c p = WithLp.toLp 2 (p.fst + c * p.snd, 0) := by
  simp [upperTriangularWithLp]

/-- Lower-triangular $2 \times 2$ operator `[[1, 0], [c, 0]]` on `WithLp 2 (ℂ × ℂ)`. -/
def lowerTriangularWithLp (c : ℂ) :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm :
      ℂ × ℂ →L[ℂ] WithLp 2 (ℂ × ℂ)).comp
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (c • ContinuousLinearMap.fst ℂ ℂ ℂ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ :
        WithLp 2 (ℂ × ℂ) →L[ℂ] ℂ × ℂ))

/-- Unfolding equation for `PaperLib.Semigroups.lowerTriangularWithLp`. -/
theorem lowerTriangularWithLp_def (c : ℂ) :
    lowerTriangularWithLp c =
      ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm :
          ℂ × ℂ →L[ℂ] WithLp 2 (ℂ × ℂ)).comp
        (((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          (c • ContinuousLinearMap.fst ℂ ℂ ℂ)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ :
            WithLp 2 (ℂ × ℂ) →L[ℂ] ℂ × ℂ)) := by
  rw [lowerTriangularWithLp]

/-- Evaluation of `PaperLib.Semigroups.lowerTriangularWithLp`. -/
@[simp, grind =]
theorem lowerTriangularWithLp_apply (c : ℂ) (p : WithLp 2 (ℂ × ℂ)) :
    lowerTriangularWithLp c p = WithLp.toLp 2 (p.fst, c * p.fst) := by
  simp [lowerTriangularWithLp]

/- **Non-normal $2 \times 2$ example on `WithLp 2 (ℂ × ℂ)`**: the semigroup generated by the
upper-triangular operator `[[1, I], [0, 0]]` has adjoint generator `[[1, 0], [-I, 0]]`, reversing
and conjugating the off-diagonal entry. -/
example :
    let _ : InnerProductSpace ℝ (WithLp 2 (ℂ × ℂ)) :=
      InnerProductSpace.rclikeToReal ℂ (WithLp 2 (ℂ × ℂ))
    let B : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := upperTriangularWithLp Complex.I
    let Badj : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := lowerTriangularWithLp (-Complex.I)
    let S := StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)
    let hS : S.IsComplexLinear := StronglyContinuousSemigroup.isComplexLinear_of_I_smul _ fun t x ↦
      by
        have hcomm : Commute ((t : ℝ) • B.restrictScalars ℝ)
            ((Complex.I • ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × ℂ))).restrictScalars ℝ) := by
          ext p; simp [B]
        have hexp := hcomm.exp_left
        simpa [S, StronglyContinuousSemigroup.ofBounded_apply] using DFunLike.congr_fun hexp x
    S.hilbertAdjoint.complexGenerator
        (StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS) =
        (Badj : WithLp 2 (ℂ × ℂ) →ₗ[ℂ] WithLp 2 (ℂ × ℂ)).toPMap ⊤ ∧
      S.hilbertAdjoint.complexGenerator
          (StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS) ≠
        S.complexGenerator hS := by
  intro _ B Badj S hS
  have hS_eq : hS = ofBounded_complex_isComplexLinear B := Subsingleton.elim _ _
  have hadjB : ContinuousLinearMap.adjoint B = Badj := by
    ext p
    refine ext_inner_right ℂ fun q ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [B, Badj]
    ring
  have hgen_adj :
      S.hilbertAdjoint.complexGenerator
          (StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS) =
        (Badj : WithLp 2 (ℂ × ℂ) →ₗ[ℂ] WithLp 2 (ℂ × ℂ)).toPMap ⊤ := by
    rw [StronglyContinuousSemigroup.hilbertAdjoint_complexGenerator S hS, hS_eq,
      ofBounded_complexGenerator B,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_univ, hadjB]
  refine ⟨hgen_adj, fun hne ↦ ?_⟩
  let e₁ : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
  have heq : (Badj : WithLp 2 (ℂ × ℂ) →ₗ[ℂ] WithLp 2 (ℂ × ℂ)).toPMap ⊤ =
      (B : WithLp 2 (ℂ × ℂ) →ₗ[ℂ] WithLp 2 (ℂ × ℂ)).toPMap ⊤ := by
    rw [← hgen_adj, hne, hS_eq, ofBounded_complexGenerator B]
  have h1 := LinearPMap.congr_fun heq (by simp) (by simp) (x := e₁)
  have hsnd := congrArg (fun p : WithLp 2 (ℂ × ℂ) ↦ p.snd) h1
  simp [Badj, B, e₁] at hsnd

end Examples

end PaperLib.Semigroups

end
