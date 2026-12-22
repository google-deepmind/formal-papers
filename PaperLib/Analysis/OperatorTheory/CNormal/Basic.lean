module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.InnerProductSpace.RankOne

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# $C$-Normal and Generalized Complex Symmetric Operators

This module develops $C$-normal bounded linear operators (`PaperLib.ContinuousLinearMap.IsCNormal`)
and the class $\mathcal{GS}(H)$ of generalized complex symmetric operators
(`PaperLib.ContinuousLinearMap.IsGenComplexSymmetric`) on complete complex Hilbert spaces:

1. **Definitions and equivalences**: $T \in \mathcal{B}(H)$ is $C$-normal if
   $C T^* T C = T T^*$, equivalently $C \lvert T \rvert C = \lvert T^* \rvert$ when $C$ is a
   conjugation (`PaperLib.ContinuousLinearMap.isCNormal_iff_conjOp_modulus`).
2. **Permanence and algebraic laws**: every $C$-symmetric operator is $C$-normal, $C$-normality is
   preserved under adjoints (`PaperLib.ContinuousLinearMap.IsCNormal.adjoint`), modulus powers
   (`PaperLib.ContinuousLinearMap.IsCNormal.conjOp_pow_modulus`), unitary equivalence
   (`PaperLib.ContinuousLinearMap.IsCNormal.unitaryConj`), orthogonal block sums
   (`PaperLib.ContinuousLinearMap.isGenComplexSymmetric_blockDiag`,
   `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_lp_mapCLM`), and rank-one perturbations
   satisfying conjugation alignment (`PaperLib.ContinuousLinearMap.IsCNormal.add_smul_rankOne`).
3. **Hilbert-basis transpose characterization and rank-one decomposition**: $T \in \mathcal{GS}(H)$
   iff $(T^* T)_{j i} = (T T^*)_{i j}$ in some orthonormal `HilbertBasis`
   (`PaperLib.ContinuousLinearMap.isGenComplexSymmetric_iff_exists_hilbertBasis`), together with
   `PaperLib.ContinuousLinearMap.rank_eq_one_iff_exists_rankOne` and
   `PaperLib.InnerProductSpace.conjOp_rankOne`.

## Main definitions

- `PaperLib.ContinuousLinearMap.IsCNormal`: predicate for $C$-normality $C T^* T C = T T^*$.
- `PaperLib.ContinuousLinearMap.IsGenComplexSymmetric`: predicate for membership in
  $\mathcal{GS}(H)$ (existence of a conjugation $C$ making $T$ $C$-normal).

## Main results

- `PaperLib.ContinuousLinearMap.isCNormal_def`, `PaperLib.ContinuousLinearMap.isCNormal_iff`,
  `PaperLib.ContinuousLinearMap.isCNormal_iff_conjOp_modulus`,
  `PaperLib.InnerProductSpace.IsConjugation.isCNormal_one`,
  `PaperLib.InnerProductSpace.IsConjugation.isCNormal_iff_conjOp_self_comp_adjoint`.
- `PaperLib.ContinuousLinearMap.IsCNormal.adjoint`,
  `PaperLib.ContinuousLinearMap.IsCNormal.conjOp_pow_modulus`,
  `PaperLib.ContinuousLinearMap.IsCNormal.norm_apply_eq`,
  `PaperLib.ContinuousLinearMap.IsCNormal.mem_ker_iff`,
  `PaperLib.ContinuousLinearMap.IsCNormal.mem_ker_adjoint_comp_self_sub_iff`.
- `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_def`,
  `PaperLib.ContinuousLinearMap.IsComplexSymmetric.isGenComplexSymmetric`,
  `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_unitaryConj_iff`,
  `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_blockDiag`,
  `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_lp_mapCLM`,
  `PaperLib.ContinuousLinearMap.isGenComplexSymmetric_iff_exists_hilbertBasis`.
- `PaperLib.InnerProductSpace.conjOp_rankOne`,
  `PaperLib.ContinuousLinearMap.IsCNormal.add_smul_rankOne`,
  `PaperLib.ContinuousLinearMap.rank_eq_one_iff_exists_rankOne`.

## References

- C. Wang, J. Zhao, and S. Zhu, *Remarks on the structure of $C$-normal operators*,
  Linear and Multilinear Algebra (2020), DOI: `10.1080/03081087.2020.1771254`.
- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*,
  Trans. Amer. Math. Soc. (2005), DOI: `10.1090/s0002-9947-05-03742-6`.
- S. R. Garcia and W. R. Wogen, *Complex symmetric partial isometries*,
  J. Funct. Anal. (2009), DOI: `10.1016/j.jfa.2009.04.005`.
* Zouheir Amara, Mourad Oudghiri, *$C$-normality of rank-one perturbations of normal operators*,
  arXiv:2202.00614 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal InnerProduct InnerProductSpace lp

namespace PaperLib

namespace InnerProductSpace

open _root_.InnerProductSpace
open _root_.ContinuousLinearMap

section RankOneConjOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugating a rank-one operator `u ⊗ v` by a conjugation `C` yields `(C u) ⊗ (C v)`. -/
@[simp]
theorem conjOp_rankOne {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (u v : H) :
    conjOp C (rankOne ℂ u v) = rankOne ℂ (C u) (C v) := by
  ext x
  simp only [conjOp_apply, rankOne_apply, map_smulₛₗ]
  congr 1
  calc
    starRingEnd ℂ ⟪v, C x⟫_ℂ = ⟪C x, v⟫_ℂ := inner_conj_symm _ _
    _ = ⟪C v, x⟫_ℂ := hC.inner_left x v

end RankOneConjOp

end InnerProductSpace

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace PaperLib.InnerProductSpace

section RankOneChar

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every bounded operator of rank `1` between Hilbert spaces (with complete domain) has the
form `rankOne 𝕜 u v` for nonzero vectors `u : F`, `v : E`. -/
theorem rank_eq_one_iff_exists_rankOne {R : E →L[𝕜] F} :
    (R : E →ₗ[𝕜] F).rank = 1 ↔
      ∃ (u : F) (v : E), u ≠ 0 ∧ v ≠ 0 ∧ R = rankOne 𝕜 u v := by
  constructor
  · intro hrank
    have hfin : Module.finrank 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) = 1 := by
      have hcard : (1 : Cardinal) = ((1 : ℕ) : Cardinal) := by simp
      rw [LinearMap.rank] at hrank
      exact Module.finrank_eq_of_rank_eq (hrank.trans hcard)
    obtain ⟨u, hu0, hspan⟩ := finrank_eq_one_iff'.mp hfin
    have hu_ne : (u : F) ≠ 0 := fun h0 ↦ hu0 (Subtype.ext h0)
    have hnorm_pos : 0 < ‖(u : F)‖ := norm_pos_iff.mpr hu_ne
    let u₀ : F := ((‖(u : F)‖⁻¹ : ℝ) : 𝕜) • (u : F)
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    let f : StrongDual 𝕜 E := (innerSL 𝕜 u₀).comp R
    let v : E := (_root_.InnerProductSpace.toDual 𝕜 E).symm f
    have hR : R = rankOne 𝕜 u₀ v := by
      ext x
      have hx_mem : R x ∈ LinearMap.range (R : E →ₗ[𝕜] F) := LinearMap.mem_range_self _ x
      obtain ⟨c, hc⟩ := hspan ⟨R x, hx_mem⟩
      have hRx_eq : R x = c • (u : F) := congrArg Subtype.val hc.symm
      have hc' : R x = (c * (‖(u : F)‖ : 𝕜)) • u₀ := by
        rw [hRx_eq]
        dsimp only [u₀]
        rw [smul_smul, mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
          RCLike.ofReal_one, mul_one]
      have hinner : ⟪v, x⟫_𝕜 = c * (‖(u : F)‖ : 𝕜) := by
        rw [_root_.InnerProductSpace.toDual_symm_apply]
        simp only [f, comp_apply, innerSL_apply_apply, hc', inner_smul_right,
          inner_self_eq_norm_sq_to_K, hu₀_norm, one_pow, RCLike.ofReal_one, mul_one]
      rw [rankOne_apply, hinner, hc']
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0, map_zero] at hR
      have h0rank : (R : E →ₗ[𝕜] F).rank = 0 := by
        rw [hR, toLinearMap_zero]
        simp
      rw [h0rank] at hrank
      exact zero_ne_one hrank
    exact ⟨u₀, v, hu₀_ne, hv_ne, hR⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact _root_.InnerProductSpace.rank_rankOne hu hv

end RankOneChar

section CNormal

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A bounded linear operator `T : H →L[ℂ] H` is *$C$-normal* with respect to
`C : H ≃ₗᵢ⋆[ℂ] H` if $C T^* T C = T T^*$ (`conjOp C (T.adjoint ∘L T) = T ∘L T.adjoint`). -/
@[expose] def IsCNormal (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  conjOp C (T.adjoint ∘L T) = T ∘L T.adjoint

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsCNormal`. -/
theorem isCNormal_def (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    IsCNormal C T = (conjOp C (T.adjoint ∘L T) = T ∘L T.adjoint) := rfl

/-- Pointwise characterization of `PaperLib.ContinuousLinearMap.IsCNormal`. -/
@[grind =]
theorem isCNormal_iff {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} :
    IsCNormal C T ↔ ∀ x : H, C (T.adjoint (T (C x))) = T (T.adjoint x) :=
  _root_.ContinuousLinearMap.ext_iff

/-- Applying `conjOp C (T† ∘L T)` equals applying `T ∘L T†`. -/
theorem IsCNormal.apply {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} (hT : IsCNormal C T) (x : H) :
    C (T.adjoint (T (C x))) = T (T.adjoint x) :=
  isCNormal_iff.mp hT x

/-- Star-algebra characterization of `IsCNormal`: `conjOp C (star T * T) = T * star T`. -/
theorem isCNormal_iff_star {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} :
    IsCNormal C T ↔ conjOp C (star T * T) = T * star T := by
  simp only [IsCNormal, star_eq_adjoint, mul_def]

/-- `0` is $C$-normal for every `C`. -/
@[simp]
theorem isCNormal_zero (C : H ≃ₗᵢ⋆[ℂ] H) : IsCNormal C (0 : H →L[ℂ] H) := by
  ext x
  simp

/-- Every $C$-symmetric operator (for a conjugation `C`) is $C$-normal. -/
theorem IsCSymmetric.isCNormal {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) : IsCNormal C T := by
  rw [isCNormal_iff]
  intro x
  have h1 : T.adjoint (T (C x)) = C (T (C (T (C x)))) := by
    have hTadj := (hT.adjoint hC).apply (T (C x))
    rwa [adjoint_adjoint] at hTadj
  have h2 : C (T (C x)) = T.adjoint x := by
    have hTx := (hC.isCSymmetric_iff_intertwine.mp hT) x
    rw [hTx, hC (T.adjoint x)]
  calc
    C (T.adjoint (T (C x))) = C (C (T (C (T (C x))))) := by rw [h1]
    _ = T (C (T (C x))) := hC _
    _ = T (T.adjoint x) := congrArg T h2

private lemma conjOp_isPositive {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {P : H →L[ℂ] H} (hP : P.IsPositive) : (conjOp C P).IsPositive := by
  have hsymm : (conjOp C P).IsSymmetric := by
    intro x y
    calc
      ⟪conjOp C P x, y⟫_ℂ = ⟪C (P (C x)), C (C y)⟫_ℂ := by rw [hC y]; rfl
      _ = ⟪C y, P (C x)⟫_ℂ := inner_conjLinearIsometryEquiv C _ _
      _ = ⟪P (C y), C x⟫_ℂ := (hP.isSelfAdjoint.isSymmetric (C y) (C x)).symm
      _ = ⟪C (C x), C (P (C y))⟫_ℂ := (inner_conjLinearIsometryEquiv C _ _).symm
      _ = ⟪x, conjOp C P y⟫_ℂ := by rw [hC x]; rfl
  refine (isPositive_iff _).mpr ⟨hsymm, fun x ↦ ?_⟩
  have hpos := hP.inner_nonneg_left (C x)
  have heq : ⟪conjOp C P x, x⟫_ℂ = ⟪C x, P (C x)⟫_ℂ := by
    calc
      ⟪conjOp C P x, x⟫_ℂ = ⟪C (P (C x)), C (C x)⟫_ℂ := by rw [hC x]; rfl
      _ = ⟪C x, P (C x)⟫_ℂ := inner_conjLinearIsometryEquiv C _ _
  rw [heq]
  have hsym : ⟪C x, P (C x)⟫_ℂ = ⟪P (C x), C x⟫_ℂ :=
    (hP.isSelfAdjoint.isSymmetric (C x) (C x)).symm
  rwa [hsym]

/-- **Modulus characterization of $C$-normality**: for a conjugation `C`, `T` is $C$-normal if and
only if $C \lvert T \rvert C = \lvert T^* \rvert$. -/
theorem isCNormal_iff_conjOp_modulus {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} :
    IsCNormal C T ↔ conjOp C T.modulus = T.adjoint.modulus := by
  have hsq : conjOp C T.modulus ∘L conjOp C T.modulus = conjOp C (T.adjoint ∘L T) := by
    rw [← mul_def, ← hC.conjOp_mul, mul_def, T.modulus_comp_modulus]
  constructor
  · intro hT
    refine eq_modulus_iff.mpr ⟨conjOp_isPositive hC T.isPositive_modulus, ?_⟩
    rw [hsq, hT, adjoint_adjoint]
  · intro hmod
    rw [IsCNormal, ← hsq, hmod, T.adjoint.modulus_comp_modulus, adjoint_adjoint]

end CNormal

end ContinuousLinearMap

namespace InnerProductSpace

open _root_.InnerProductSpace _root_.ContinuousLinearMap PaperLib.ContinuousLinearMap

section CNormalConjugation

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `1` is $C$-normal for every conjugation `C`. -/
theorem IsConjugation.isCNormal_one {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) : IsCNormal C (1 : H →L[ℂ] H) := by
  rw [IsCNormal, show (1 : H →L[ℂ] H).adjoint = 1 from _root_.ContinuousLinearMap.adjoint_id]
  ext x
  simpa using hC x

/-- Equivalent form of `isCNormal_iff`: for a conjugation `C`, `IsCNormal C T` iff
`C (T (T† (C x))) = T† (T x)`. -/
theorem IsConjugation.isCNormal_iff_conjOp_self_comp_adjoint
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H} :
    IsCNormal C T ↔ conjOp C (T ∘L T.adjoint) = T.adjoint ∘L T := by
  constructor
  · intro hT
    ext x
    have hx := congrArg C (isCNormal_iff.mp hT (C x))
    rw [hC (T.adjoint (T (C (C x)))), hC x] at hx
    exact hx.symm
  · intro hT
    ext x
    calc
      C ((T.adjoint ∘L T) (C x)) = C (C ((T ∘L T.adjoint) (C (C x)))) := by
        rw [← DFunLike.congr_fun hT (C x), conjOp_apply]
      _ = (T ∘L T.adjoint) (C (C x)) := hC _
      _ = (T ∘L T.adjoint) x := by rw [hC x]

end CNormalConjugation

end InnerProductSpace

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace PaperLib.InnerProductSpace
open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply)

section CNormal

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- If `T` is $C$-normal with respect to a conjugation `C`, then `T.adjoint` is also $C$-normal. -/
theorem IsCNormal.adjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsCNormal C T) : IsCNormal C T.adjoint := by
  rw [IsCNormal, adjoint_adjoint]
  exact (PaperLib.InnerProductSpace.IsConjugation.isCNormal_iff_conjOp_self_comp_adjoint hC).mp hT

/-- For a $C$-normal operator `T` with conjugation `C`,
$C \lvert T \rvert^m C = \lvert T^* \rvert^m$ for every $m \in \mathbb{N}$. -/
theorem IsCNormal.conjOp_pow_modulus {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsCNormal C T) (m : ℕ) :
    conjOp C (T.modulus ^ m) = T.adjoint.modulus ^ m := by
  rw [hC.conjOp_pow, (isCNormal_iff_conjOp_modulus hC).mp hT]

/-- For a conjugation `C` and $C$-normal `T`,
$C(\lvert T \rvert^m - \lvert T^* \rvert^m) C + (\lvert T \rvert^m - \lvert T^* \rvert^m)^* = 0$.
-/
theorem IsCNormal.conjOp_sub_pow_modulus_add_adjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} (hT : IsCNormal C T) (m : ℕ) :
    conjOp C (T.modulus ^ m - T.adjoint.modulus ^ m) +
      (T.modulus ^ m - T.adjoint.modulus ^ m).adjoint = 0 := by
  have h1 : conjOp C (T.modulus ^ m) = T.adjoint.modulus ^ m := hT.conjOp_pow_modulus hC m
  have h2 : conjOp C (T.adjoint.modulus ^ m) = T.modulus ^ m := by
    have h := (hT.adjoint hC).conjOp_pow_modulus hC m
    rwa [adjoint_adjoint] at h
  have hadj : (T.modulus ^ m - T.adjoint.modulus ^ m).adjoint =
      T.modulus ^ m - T.adjoint.modulus ^ m := by
    rw [map_sub, ← star_eq_adjoint, ← star_eq_adjoint, star_pow, star_pow,
      star_eq_adjoint, star_eq_adjoint, adjoint_modulus, adjoint_modulus]
  ext x
  simp only [add_apply, zero_apply, conjOp_apply, sub_apply, map_sub, hadj]
  have hx1 : C ((T.modulus ^ m) (C x)) = (T.adjoint.modulus ^ m) x := DFunLike.congr_fun h1 x
  have hx2 : C ((T.adjoint.modulus ^ m) (C x)) = (T.modulus ^ m) x := DFunLike.congr_fun h2 x
  rw [hx1, hx2]
  abel

/-- Norm identity `‖T x‖ = ‖T^* (C x)‖` for a $C$-normal operator. -/
theorem IsCNormal.norm_apply_eq {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsCNormal C T) (x : H) :
    ‖T x‖ = ‖T.adjoint (C x)‖ := by
  rw [← T.norm_modulus_apply, ← T.adjoint.norm_modulus_apply]
  have hmod := DFunLike.congr_fun ((isCNormal_iff_conjOp_modulus hC).mp hT) (C x)
  rw [conjOp_apply, hC x] at hmod
  rw [← hmod, C.norm_map]

/-- Kernel intertwining for a $C$-normal operator: `x ∈ ker T ↔ C x ∈ ker T^*`. -/
theorem IsCNormal.mem_ker_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsCNormal C T) (x : H) :
    x ∈ LinearMap.ker (T : H →ₗ[ℂ] H) ↔ C x ∈ LinearMap.ker (T.adjoint : H →ₗ[ℂ] H) := by
  simp only [LinearMap.mem_ker, coe_coe, ← norm_eq_zero (a := T x),
    ← norm_eq_zero (a := T.adjoint (C x)), hT.norm_apply_eq hC x]

/-- Spectral eigenspace intertwining between $T^* T - \mu I$ and $T T^* - \mu I$ for real $\mu$.
-/
theorem IsCNormal.mem_ker_adjoint_comp_self_sub_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} (hT : IsCNormal C T) (μ : ℝ) (x : H) :
    (T.adjoint ∘L T - (μ : ℂ) • ContinuousLinearMap.id ℂ H) x = 0 ↔
      (T ∘L T.adjoint - (μ : ℂ) • ContinuousLinearMap.id ℂ H) (C x) = 0 := by
  have hsub :
      C ((T.adjoint ∘L T - (μ : ℂ) • ContinuousLinearMap.id ℂ H) x) =
        (T ∘L T.adjoint - (μ : ℂ) • ContinuousLinearMap.id ℂ H) (C x) := by
    have h1 := isCNormal_iff.mp hT (C x)
    rw [hC x] at h1
    simp only [sub_apply, comp_apply, smul_apply, id_apply, map_sub, map_smulₛₗ,
      Complex.conj_ofReal, h1]
  constructor
  · intro h
    rw [← hsub, h, map_zero]
  · intro h
    exact C.injective (by rw [hsub, h, map_zero])

/-- Unitary equivalence preserves `IsCNormal` via `conjConjugation`. -/
theorem IsCNormal.unitaryConj {U : H ≃ₗᵢ[ℂ] K} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCNormal C T) :
    IsCNormal (conjConjugation U C) (LinearIsometryEquiv.unitaryConj U T) := by
  rw [isCNormal_iff]
  intro y
  rw [adjoint_unitaryConj]
  have h1 := hT.apply (U.symm y)
  simp only [conjConjugation_apply, unitaryConj_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [h1]

/-- Algebraic rank-one perturbation criterion for $C$-normality: if `M` is $C$-normal for a
conjugation `C` and vectors `a, b : H` satisfy `C b = a` and `C (M a) = M.adjoint b`, then
`M + lam • rankOne ℂ b a` is $C$-normal for every `lam : ℂ`. -/
theorem IsCNormal.add_smul_rankOne {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {M : H →L[ℂ] H}
    (hM : IsCNormal C M) {a b : H} (hCb : C b = a) (hCMa : C (M a) = M.adjoint b) (lam : ℂ) :
    IsCNormal C (M + lam • rankOne ℂ b a) := by
  have hnorm_ab : ⟪a, a⟫_ℂ = ⟪b, b⟫_ℂ := by
    rw [← hCb, inner_conjLinearIsometryEquiv]
  have hconj_M : ∀ y : H, C (M (M.adjoint (C y))) = M.adjoint (M y) := fun y ↦
    DFunLike.congr_fun
      ((PaperLib.InnerProductSpace.IsConjugation.isCNormal_iff_conjOp_self_comp_adjoint hC).mp hM)
      y
  have hadj_pert :
      (M + lam • rankOne ℂ b a).adjoint = M.adjoint + starRingEnd ℂ lam • rankOne ℂ a b := by
    rw [map_add, ContinuousLinearMap.adjoint.map_smulₛₗ, adjoint_rankOne]
  refine (PaperLib.InnerProductSpace.IsConjugation.isCNormal_iff_conjOp_self_comp_adjoint hC).mpr
    ?_
  ext x
  have h1 : starRingEnd ℂ ⟪b, C x⟫_ℂ = ⟪a, x⟫_ℂ := by
    rw [inner_conj_symm, hC.inner_left x b, hCb]
  have h2 : starRingEnd ℂ ⟪a, M.adjoint (C x)⟫_ℂ = ⟪b, M x⟫_ℂ := by
    rw [inner_conj_symm, adjoint_inner_left, hC.inner_left x (M a), hCMa, adjoint_inner_left]
  have h3 : starRingEnd ℂ ⟪a, a⟫_ℂ = ⟪b, b⟫_ℂ := by
    rw [hnorm_ab, inner_self_conj]
  simp only [conjOp_apply, comp_apply, hadj_pert, add_apply, smul_apply, rankOne_apply,
    map_add, map_smul, map_smulₛₗ, Complex.conj_conj]
  rw [hconj_M x, hCMa, hCb, h1, h2, h3]

/-- A bounded linear operator `T : H →L[ℂ] H` belongs to $\mathcal{GS}(H)$ (*generalized complex
symmetric* / *complex $C$-normal*) if there exists a conjugation `C` on `H` such that `T` is
$C$-normal. -/
@[expose] def IsGenComplexSymmetric (T : H →L[ℂ] H) : Prop :=
  ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsCNormal C T

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsGenComplexSymmetric`. -/
theorem isGenComplexSymmetric_def (T : H →L[ℂ] H) :
    IsGenComplexSymmetric T = ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsCNormal C T := rfl

/-- Existential characterization of `PaperLib.ContinuousLinearMap.IsGenComplexSymmetric`. -/
@[grind =]
theorem isGenComplexSymmetric_iff {T : H →L[ℂ] H} :
    IsGenComplexSymmetric T ↔ ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsCNormal C T := Iff.rfl

/-- Every complex symmetric operator is in $\mathcal{GS}(H)$ (`IsGenComplexSymmetric`). -/
theorem IsComplexSymmetric.isGenComplexSymmetric {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) : IsGenComplexSymmetric T := by
  obtain ⟨C, hC, hCT⟩ := hT
  exact ⟨C, hC, IsCSymmetric.isCNormal hC hCT⟩

/-- `0` is in $\mathcal{GS}(H)$. -/
theorem isGenComplexSymmetric_zero : IsGenComplexSymmetric (0 : H →L[ℂ] H) :=
  IsComplexSymmetric.isGenComplexSymmetric isComplexSymmetric_zero

/-- `1` is in $\mathcal{GS}(H)$. -/
theorem isGenComplexSymmetric_one : IsGenComplexSymmetric (1 : H →L[ℂ] H) :=
  IsComplexSymmetric.isGenComplexSymmetric isComplexSymmetric_one

/-- If `T` is in $\mathcal{GS}(H)$, then `T.adjoint` is also in $\mathcal{GS}(H)$. -/
theorem IsGenComplexSymmetric.adjoint {T : H →L[ℂ] H}
    (hT : IsGenComplexSymmetric T) : IsGenComplexSymmetric T.adjoint := by
  obtain ⟨C, hC, hCT⟩ := hT
  exact ⟨C, hC, hCT.adjoint hC⟩

/-- Adjoint invariance of `PaperLib.ContinuousLinearMap.IsGenComplexSymmetric`. -/
@[simp]
theorem isGenComplexSymmetric_adjoint_iff {T : H →L[ℂ] H} :
    IsGenComplexSymmetric T.adjoint ↔ IsGenComplexSymmetric T :=
  ⟨fun h ↦ by simpa using h.adjoint, IsGenComplexSymmetric.adjoint⟩

/-- Unitary equivalence preserves `IsGenComplexSymmetric`. -/
theorem isGenComplexSymmetric_of_unitary_equiv (U : H ≃ₗᵢ[ℂ] K) {T : H →L[ℂ] H}
    (hT : IsGenComplexSymmetric T) :
    IsGenComplexSymmetric (unitaryConj U T) := by
  obtain ⟨C, hC, hCT⟩ := hT
  exact ⟨conjConjugation U C, hC.conjConjugation, hCT.unitaryConj⟩

/-- Unitary equivalence characterization of `IsGenComplexSymmetric`. -/
theorem isGenComplexSymmetric_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    IsGenComplexSymmetric (unitaryConj U T) ↔ IsGenComplexSymmetric T := by
  refine ⟨fun h ↦ ?_, isGenComplexSymmetric_of_unitary_equiv U⟩
  have h' := isGenComplexSymmetric_of_unitary_equiv U.symm h
  convert h' using 1
  ext x
  simp

/-- Binary block-diagonal orthogonal direct sum of two operators in $\mathcal{GS}$ lies in
$\mathcal{GS}(H \oplus_2 K)$. -/
theorem isGenComplexSymmetric_blockDiag {T₁ : H →L[ℂ] H} {T₂ : K →L[ℂ] K}
    (h₁ : IsGenComplexSymmetric T₁) (h₂ : IsGenComplexSymmetric T₂) :
    IsGenComplexSymmetric (ContinuousLinearMap.blockOp T₁ 0 0 T₂) := by
  obtain ⟨C₁, hC₁, hT₁⟩ := h₁
  obtain ⟨C₂, hC₂, hT₂⟩ := h₂
  refine ⟨prodConjEquiv C₁ C₂, hC₁.prod hC₂, isCNormal_iff.mpr fun x ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_blockOp]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [ContinuousLinearMap.blockOp_def, hT₁.apply x.fst]
  · simp [ContinuousLinearMap.blockOp_def, hT₂.apply x.snd]

/-- Arbitrary $\ell^2$-Hilbert direct sum `lp.mapCLM 2 T hM hTM` of uniformly bounded operators in
$\mathcal{GS}$ lies in $\mathcal{GS}$. -/
theorem isGenComplexSymmetric_lp_mapCLM {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (T : ∀ i, E i →L[ℂ] E i) {M : ℝ} (hM : 0 ≤ M) (hTM : ∀ i, ‖T i‖ ≤ M)
    (hT : ∀ i, IsGenComplexSymmetric (T i)) :
    IsGenComplexSymmetric (lp.mapCLM 2 T hM hTM) := by
  choose C hC hCT using hT
  have hTM' : ∀ i, ‖(T i).adjoint‖ ≤ M := fun i ↦ by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hTM i
  refine ⟨lpConjEquiv C, IsConjugation.lp hC, isCNormal_iff.mpr fun x ↦ ?_⟩
  rw [lp.adjoint_mapCLM T hM hTM hM hTM']
  ext i
  simp [(hCT i).apply (x i)]

/-- On $\ell^2(\iota, \mathbb{C})$, `S` is `l2CoordConj ι`-normal if and only if the matrices of
`S† ∘L S` and `S ∘L S†` are transposes in the standard basis. -/
theorem isCNormal_l2CoordConj_iff {ι : Type*} [DecidableEq ι] (S : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    IsCNormal (l2CoordConj ι) S ↔
      ∀ i j : ι,
        ⟪lp.single 2 j (1 : ℂ), (S.adjoint ∘L S) (lp.single 2 i 1)⟫_ℂ =
          ⟪lp.single 2 i (1 : ℂ), (S ∘L S.adjoint) (lp.single 2 j 1)⟫_ℂ := by
  have hcoord : ∀ (v : ℓ²(ι, ℂ)) (k : ι), ⟪lp.single 2 k (1 : ℂ), v⟫_ℂ = v k := by
    intro v k
    rw [lp.inner_eq_tsum, tsum_eq_single k]
    · simp
    · intro m hm; simp [Pi.single_eq_of_ne hm]
  constructor
  · intro hS i j
    have hconj := DFunLike.congr_fun hS (lp.single 2 j (1 : ℂ))
    have hi := congrArg (fun v : ℓ²(ι, ℂ) ↦ v i) hconj
    rw [conjOp_apply, l2CoordConj_single, map_one, l2CoordConj_apply, ← hcoord, ← hcoord] at hi
    have hsl :
        starRingEnd ℂ ⟪lp.single 2 i (1 : ℂ), (S.adjoint ∘L S) (lp.single 2 j 1)⟫_ℂ =
          ⟪lp.single 2 j (1 : ℂ), (S.adjoint ∘L S) (lp.single 2 i 1)⟫_ℂ := by
      rw [inner_conj_symm]
      simp only [comp_apply, adjoint_inner_left, adjoint_inner_right]
    rw [← hi, hsl]
  · intro hmat
    rw [IsCNormal]
    refine lp.ext_continuousLinearMap (by norm_num) fun j ↦ ContinuousLinearMap.ext_ring ?_
    ext i
    have hi : ⟪lp.single 2 i (1 : ℂ), conjOp (l2CoordConj ι) (S.adjoint ∘L S)
        (lp.single 2 j 1)⟫_ℂ =
        ⟪lp.single 2 i (1 : ℂ), (S ∘L S.adjoint) (lp.single 2 j 1)⟫_ℂ := by
      rw [hcoord, conjOp_apply, l2CoordConj_single, map_one, l2CoordConj_apply, ← hcoord,
        inner_conj_symm]
      have hsym : ⟪(S.adjoint ∘L S) (lp.single 2 j 1), lp.single 2 i (1 : ℂ)⟫_ℂ =
          ⟪lp.single 2 j (1 : ℂ), (S.adjoint ∘L S) (lp.single 2 i 1)⟫_ℂ := by
        simp only [comp_apply, adjoint_inner_left, adjoint_inner_right]
      rw [hsym, hmat i j, hcoord]
    simp only [comp_apply, lp.singleContinuousLinearMap_apply]
    rwa [hcoord, hcoord] at hi

/-- **Hilbert-basis transpose matrix characterization of $\mathcal{GS}(H)$**: `T : H →L[ℂ] H` is
in $\mathcal{GS}(H)$ if and only if there exists an orthonormal `HilbertBasis` `b` of `H` relative
to which the matrices of `T† ∘L T` and `T ∘L T†` are transposes:
$\langle b_j, T^* T b_i \rangle = \langle b_i, T T^* b_j \rangle$ for all $i, j$. -/
theorem isGenComplexSymmetric_iff_exists_hilbertBasis (T : H →L[ℂ] H) :
    IsGenComplexSymmetric T ↔
      ∃ (ι : Type u) (b : HilbertBasis ι ℂ H),
        ∀ i j : ι,
          ⟪b j, (T.adjoint ∘L T) (b i)⟫_ℂ = ⟪b i, (T ∘L T.adjoint) (b j)⟫_ℂ := by
  classical
  constructor
  · rintro ⟨C, hC, hCT⟩
    obtain ⟨w, b, hfix, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hC
    refine ⟨w, b, fun i j ↦ ?_⟩
    have h1 := DFunLike.congr_fun hCT (b j)
    have h2 : ⟪b i, conjOp C (T.adjoint ∘L T) (b j)⟫_ℂ =
        ⟪b i, (T ∘L T.adjoint) (b j)⟫_ℂ := congrArg (inner ℂ (b i)) h1
    have h3 : ⟪b i, conjOp C (T.adjoint ∘L T) (b j)⟫_ℂ =
        ⟪b j, (T.adjoint ∘L T) (b i)⟫_ℂ := by
      calc
        ⟪b i, conjOp C (T.adjoint ∘L T) (b j)⟫_ℂ
            = ⟪C (b i), C ((T.adjoint ∘L T) (C (b j)))⟫_ℂ := by
              rw [conjOp_apply, hfix i]
        _ = ⟪(T.adjoint ∘L T) (C (b j)), b i⟫_ℂ := inner_conjLinearIsometryEquiv C _ _
        _ = ⟪(T.adjoint ∘L T) (b j), b i⟫_ℂ := by rw [hfix j]
        _ = ⟪b j, (T.adjoint ∘L T) (b i)⟫_ℂ := by
            simp only [comp_apply, adjoint_inner_left, adjoint_inner_right]
    exact h3.symm.trans h2
  · rintro ⟨ι, b, hmat⟩
    have hS : IsCNormal (l2CoordConj ι) (unitaryConj b.repr T) := by
      rw [isCNormal_l2CoordConj_iff]
      intro i j
      have hadj : (unitaryConj b.repr T).adjoint = unitaryConj b.repr T.adjoint :=
        adjoint_unitaryConj b.repr T
      have hcomp1 :
          ((unitaryConj b.repr T).adjoint ∘L unitaryConj b.repr T) (lp.single 2 i 1) =
            b.repr ((T.adjoint ∘L T) (b i)) := by
        simp only [ContinuousLinearMap.comp_apply, hadj, unitaryConj_apply, b.repr_symm_single,
          LinearIsometryEquiv.symm_apply_apply]
      have hcomp2 :
          (unitaryConj b.repr T ∘L (unitaryConj b.repr T).adjoint) (lp.single 2 j 1) =
            b.repr ((T ∘L T.adjoint) (b j)) := by
        simp only [ContinuousLinearMap.comp_apply, hadj, unitaryConj_apply, b.repr_symm_single,
          LinearIsometryEquiv.symm_apply_apply]
      rw [hcomp1, hcomp2, ← b.repr_self j, ← b.repr_self i,
        b.repr.inner_map_map, b.repr.inner_map_map, hmat i j]
    exact (isGenComplexSymmetric_unitaryConj_iff b.repr T).mp
      ⟨l2CoordConj ι, isConjugation_l2CoordConj ι, hS⟩

/- Concrete non-vacuity witnesses for `IsCNormal` and `IsGenComplexSymmetric` on
$\ell^2(\mathbb{N}, \mathbb{C})$: the identity is $C$-normal, whereas the unilateral shift
is not in $\mathcal{GS}(\ell^2(\mathbb{N}, \mathbb{C}))$. -/
example :
    (IsGenComplexSymmetric (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))) ∧
      ∃ S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ¬ IsGenComplexSymmetric S := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hv : Orthonormal ℂ (b ∘ Nat.succ) := b.orthonormal.comp Nat.succ Nat.succ_injective
  let S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := hv.orthogonalFamily.linearIsometry.toContinuousLinearMap
  refine ⟨isGenComplexSymmetric_one, S, ?_⟩
  rintro ⟨C, hC, hS⟩
  have hSS : S.adjoint ∘L S = 1 := by
    ext x : 1
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
    exact hv.orthogonalFamily.linearIsometry.inner_map_map x y
  have hSadj_e0 : S.adjoint (b 0) = 0 := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [inner_zero_left, adjoint_inner_left]
    refine ((hv.orthogonalFamily.hasSum_linearIsometry y).map (innerSL ℂ (b 0))
      (innerSL ℂ (b 0)).continuous).unique ?_
    convert hasSum_zero (α := ℂ) (β := ℕ) using 1
    ext i
    change ⟪b 0, LinearIsometry.toSpanSingleton ℂ _ (hv.1 i) (y i)⟫_ℂ = 0
    rw [LinearIsometry.toSpanSingleton_apply, inner_smul_right]
    dsimp only [Function.comp_apply]
    rw [b.orthonormal.2 (Nat.zero_ne_add_one i), mul_zero]
  have heq : conjOp C (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = S ∘L S.adjoint := by
    rwa [← hSS]
  rw [hC.conjOp_one] at heq
  have h1 := DFunLike.congr_fun heq (b 0)
  simp only [one_apply_eq_self, comp_apply, hSadj_e0, map_zero] at h1
  exact b.orthonormal.ne_zero 0 h1

end CNormal

end ContinuousLinearMap

end PaperLib
