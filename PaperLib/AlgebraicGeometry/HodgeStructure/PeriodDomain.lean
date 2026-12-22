module

public import PaperLib.LinearAlgebra.HodgeStructure.Level
public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Geometry.Hodge.InternalHom.Basic
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Period Domains, Arithmetic Isotropy, and Griffiths Horizontality

This module develops the arithmetic group action on period domains, finiteness of polarized
integral automorphism stabilizers, the weight-zero Lie algebra sub-Hodge structure of infinitesimal
isometries, Griffiths's horizontal tangent space, the curvature commutator identity, and
unconditional horizontal commutator rigidity for pure Hodge structures.

1. **Arithmetic isometry action on period domains**: for a finitely generated free `ℤ`-module `V`
   with complexification `hℂ : IsBaseChange ℂ ιℂ`, integral bilinear form `Qint`, weight `n : ℤ`,
   and `htype : HodgeType`, `PeriodDomain.Point.instMulAction` defines the left group action of
   `LinearMap.isometryGroup Qint` on `PeriodDomain.Point hℂ n Qint htype` transporting
   `D.hs` along `g_ℂ := integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap` via
   `(g • D).hs.F p = (D.hs.F p).map g_ℂ`.
2. **Finiteness of polarized integral automorphism groups**: an arithmetic isometry `g` fixes `D`
   if and only if `g_ℂ` is a morphism of pure Hodge structures on `D.hs`; every stabilizer element
   acts unitarily for `(Polarization.mk Qint D.pol).hodgeForm`; and
   `MulAction.stabilizer (LinearMap.isometryGroup Qint) D` is finite via compactness of
   the Euclidean unit sphere bounding lattice coordinates under `x ↦ (h_D(ιℂ x, ιℂ x)).re`.
3. **Weight-zero Lie algebra sub-Hodge structure and horizontal tangent space**: without any
   finite-dimensionality assumption on `V` or `Vℂ`, for any `P : Polarization hℂ hs`,
   `P.infinitesimalIsometries` is closed under `⁅X, Y⁆` (`P.infinitesimalIsometriesLieSubalgebra`)
   and forms a weight-`0` sub-Hodge structure of `HodgeStructureOn.internalHom hs hs`, decomposing
   internally into `P.liePiece r`, with `P.horizontalQuotientEquiv` identifying
   `P.horizontalSubspace := P.liePiece (-1)` with `P.transversalSubspace ⧸ P.flagStabilizer`.
4. **Griffiths curvature identity, horizontal rigidity, and infinitesimal variations**: without
   finite-dimensionality, every `ξ ∈ P.horizontalSubspace` anticommutes with `hs.weilOperator`, has
   conjugate in `P.liePiece 1`, and has `P.hodgeForm`-adjoint equal to its conjugate, giving the
   commutator identity, top-step negativity (`hs.F (p + 1) = ⊥`), unconditional rigidity
   `⁅ξ, conjEnd ξ⁆ = 0 ↔ ξ = 0`, `P.IsInfinitesimalVHS`, and `StandardWeightOne (Fin 1)` witnesses.

## Main declarations

- `TauCeti.Hodge.PeriodDomain.Point.instMulAction`,
  `TauCeti.Hodge.PeriodDomain.Point.mem_stabilizer_iff_isMorphism`,
  `TauCeti.Hodge.PeriodDomain.Point.hodgeForm_apply_of_mem_stabilizer`,
  `TauCeti.Hodge.PeriodDomain.Point.finite_stabilizer`.
- `TauCeti.Hodge.Polarization.infinitesimalIsometries`,
  `TauCeti.Hodge.Polarization.infinitesimalIsometriesLieSubalgebra`,
  `TauCeti.Hodge.Polarization.isSubstructure_infinitesimalIsometries`,
  `TauCeti.Hodge.Polarization.liePiece`, `TauCeti.Hodge.Polarization.isInternal_liePiece`,
  `TauCeti.Hodge.Polarization.flagStabilizer`, `TauCeti.Hodge.Polarization.transversalSubspace`,
  `TauCeti.Hodge.Polarization.horizontalSubspace`,
  `TauCeti.Hodge.Polarization.horizontalQuotientEquiv`.
- `TauCeti.Hodge.Polarization.weilOperator_comp_of_mem_horizontalSubspace`,
  `TauCeti.Hodge.Polarization.hodgeForm_apply_of_mem_horizontalSubspace`,
  `TauCeti.Hodge.Polarization.hodgeForm_lie_conj_self_of_mem_horizontalSubspace`,
  `TauCeti.Hodge.Polarization.hodgeForm_lie_conj_self_nonpos_of_F_succ_eq_bot`,
  `TauCeti.Hodge.Polarization.lie_conj_eq_zero_iff_of_mem_horizontalSubspace`,
  `TauCeti.Hodge.Polarization.IsInfinitesimalVHS`,
  `TauCeti.Hodge.standardWeightOneHorizontalSubmodule`.

## References

* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open IsBaseChange Matrix
open scoped ComplexOrder DirectSum

namespace TauCeti.Hodge

/-! ### 1. Arithmetic Isometry Action and Finite Isotropy on Period Domains -/

section PeriodActionHelpers

universe u v

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ}

/-- Complexification of an integral linear automorphism `e : V ≃ₗ[ℤ] V` on an abstract complex
base-change model `hℂ : IsBaseChange ℂ ιℂ`. -/
noncomputable def integralEquivToComplex (hℂ : IsBaseChange ℂ ιℂ) (e : V ≃ₗ[ℤ] V) :
    Vℂ ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofLinearMap (integralMapToComplex hℂ ιℂ e.toLinearMap)
    (integralMapToComplex hℂ ιℂ e.symm.toLinearMap)
    (by rw [← integralMapToComplex_comp hℂ hℂ ιℂ, show e.toLinearMap ∘ₗ e.symm.toLinearMap =
      LinearMap.id from LinearMap.ext e.apply_symm_apply, integralMapToComplex_id])
    (by rw [← integralMapToComplex_comp hℂ hℂ ιℂ, show e.symm.toLinearMap ∘ₗ e.toLinearMap =
      LinearMap.id from LinearMap.ext e.symm_apply_apply, integralMapToComplex_id])

/-- Unfolding identity for `(integralEquivToComplex hℂ e).toLinearMap`. -/
theorem integralEquivToComplex_def (hℂ : IsBaseChange ℂ ιℂ) (e : V ≃ₗ[ℤ] V) :
    (integralEquivToComplex hℂ e).toLinearMap = integralMapToComplex hℂ ιℂ e.toLinearMap := by rfl

/-- Evaluation of `integralEquivToComplex hℂ e` at `x : Vℂ`. -/
@[simp, grind =]
theorem integralEquivToComplex_apply (hℂ : IsBaseChange ℂ ιℂ) (e : V ≃ₗ[ℤ] V) (x : Vℂ) :
    integralEquivToComplex hℂ e x = integralMapToComplex hℂ ιℂ e.toLinearMap x := by rfl

/-- The inverse of `integralEquivToComplex hℂ e` is `integralEquivToComplex hℂ e.symm`. -/
@[simp]
theorem integralEquivToComplex_symm (hℂ : IsBaseChange ℂ ιℂ) (e : V ≃ₗ[ℤ] V) :
    (integralEquivToComplex hℂ e).symm = integralEquivToComplex hℂ e.symm := by ext x; rfl

/-- Complexifying the identity automorphism `LinearEquiv.refl ℤ V` yields
`LinearEquiv.refl ℂ Vℂ`. -/
@[simp]
theorem integralEquivToComplex_refl (hℂ : IsBaseChange ℂ ιℂ) :
    integralEquivToComplex hℂ (LinearEquiv.refl ℤ V) = LinearEquiv.refl ℂ Vℂ := by
  ext x; simp [integralEquivToComplex_apply]

/-- Complexifying a composite of integral linear equivalences agrees with composing their
complexifications. -/
theorem integralEquivToComplex_trans (hℂ : IsBaseChange ℂ ιℂ) (e₁ e₂ : V ≃ₗ[ℤ] V) :
    integralEquivToComplex hℂ (e₁.trans e₂) =
      (integralEquivToComplex hℂ e₁).trans (integralEquivToComplex hℂ e₂) := by
  ext x
  change integralMapToComplex hℂ ιℂ (e₂.toLinearMap ∘ₗ e₁.toLinearMap) x = _
  rw [integralMapToComplex_comp hℂ hℂ ιℂ]; rfl

/-- The complexified automorphism `integralEquivToComplex hℂ e` commutes with conjugation. -/
theorem integralEquivToComplex_commutes_conj (hℂ : IsBaseChange ℂ ιℂ) (e : V ≃ₗ[ℤ] V) (x : Vℂ) :
    integralEquivToComplex hℂ e ((latticeConjugation hℂ).toEquiv x) =
      (latticeConjugation hℂ).toEquiv (integralEquivToComplex hℂ e x) := by
  simpa only [integralEquivToComplex_apply, latticeConjugation_toEquiv_apply] using
    integralMapToComplex_commutes_conj hℂ hℂ e.toLinearMap x

private theorem bilinForm_integralEquivToComplex_isometry (hℂ : IsBaseChange ℂ ιℂ)
    {Qint : LinearMap.BilinForm ℤ V} (g : LinearMap.isometryGroup Qint) (x y : Vℂ) :
    bilinForm hℂ Qint (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V) x)
        (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V) y) = bilinForm hℂ Qint x y := by
  let f := (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V)).toLinearMap
  have heq : (bilinForm hℂ Qint).comp f f = bilinForm hℂ Qint := by
    refine bilinForm_unique hℂ Qint ((bilinForm hℂ Qint).comp f f) fun u v ↦ ?_
    simp only [LinearMap.BilinForm.comp_apply, f, integralEquivToComplex_def,
      integralMapToComplex_apply_ι, bilinForm_apply]
    exact congrArg (algebraMap ℤ ℂ) ((LinearMap.mem_isometryGroup_iff.mp g.property) u v)
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

private lemma finite_setOf_quad_le {ι : Type*} [Finite ι]
    (q : EuclideanSpace ℝ ι → ℝ) (hq_cont : Continuous q)
    (hq_pos : ∀ t : EuclideanSpace ℝ ι, t ≠ 0 → 0 < q t)
    (hq_smul : ∀ (r : ℝ) (t : EuclideanSpace ℝ ι), q (r • t) = r ^ 2 * q t) (B : ℝ) :
    {z : ι → ℤ | q (WithLp.toLp 2 fun j ↦ (z j : ℝ)) ≤ B}.Finite := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hι : Nonempty ι
  · obtain ⟨j₀⟩ := hι
    let u₀ : EuclideanSpace ℝ ι := EuclideanSpace.single j₀ 1
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
      ⟨u₀, by simp [u₀]⟩ hq_cont.continuousOn
    have hc_pos : 0 < q t₀ := hq_pos t₀ (fun h0 ↦ by simp [h0] at ht₀_mem)
    have hbound : ∀ t : EuclideanSpace ℝ ι, q t₀ * ‖t‖ ^ 2 ≤ q t := fun t ↦ by
      rcases eq_or_ne t 0 with rfl | ht
      · have h0 : q 0 = 0 := by simpa using hq_smul 0 0
        simp [h0]
      · have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht
        have hs : (‖t‖⁻¹ • t) ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn,
            inv_mul_cancel₀ hn.ne']
        have hmin : q t₀ ≤ q (‖t‖⁻¹ • t) := ht₀_min hs
        rwa [hq_smul, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hn 2)] at hmin
    let M : ℤ := max 0 ⌈Real.sqrt (max 0 B / q t₀)⌉
    refine (Set.Finite.pi' fun _ : ι ↦ Set.finite_Icc (-M) M).subset fun z hz j ↦ ?_
    simp only [Set.mem_ofPred_eq] at hz
    let tz : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (z i : ℝ)
    have hcoord : (z j : ℝ) ^ 2 ≤ ‖tz‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖tz i‖) (Finset.mem_univ j)).trans_eq' ?_
      simp [tz]
    have hle2 : (z j : ℝ) ^ 2 ≤ max 0 B / q t₀ := by
      rw [le_div_iff₀ hc_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_left hcoord hc_pos.le).trans
        ((hbound tz).trans (hz.trans (le_max_right 0 B)))
    have hceil : |(z j : ℝ)| ≤ (M : ℝ) :=
      ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hle2)).trans
        ((Int.le_ceil _).trans (by exact_mod_cast le_max_right 0 _))
    rw [← Int.cast_abs] at hceil; exact abs_le.mp (by exact_mod_cast hceil)
  · have : Subsingleton (ι → ℤ) := by rw [not_nonempty_iff] at hι; infer_instance
    exact Set.toFinite _

private lemma finite_setOf_hodgeForm_re_le [Module.Free ℤ V] [Module.Finite ℤ V]
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}
    (P : Polarization hℂ hs) (B : ℝ) :
    {x : V | (P.hodgeForm (ιℂ x) (ιℂ x)).re ≤ B}.Finite := by
  classical
  let b := Module.Free.chooseBasis ℤ V
  let bℂ := hℂ.basis b
  let emb : EuclideanSpace ℝ (Module.Free.ChooseBasisIndex ℤ V) → Vℂ :=
    fun t ↦ ∑ j, ((t.ofLp j : ℂ)) • ιℂ (b j)
  let q : EuclideanSpace ℝ (Module.Free.ChooseBasisIndex ℤ V) → ℝ :=
    fun t ↦ (P.hodgeForm (emb t) (emb t)).re
  have hemb_smul : ∀ (r : ℝ) t, emb (r • t) = (r : ℂ) • emb t := fun r t ↦ by
    simp only [emb, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Finset.smul_sum, mul_smul]
  have hq_expand : ∀ t, q t = ∑ i, ∑ j,
      t.ofLp i * t.ofLp j * (P.hodgeForm (ιℂ (b i)) (ιℂ (b j))).re := fun t ↦ by
    have h1 : P.hodgeForm (emb t) (emb t) =
        ∑ i, ∑ j, ((t.ofLp i : ℂ) * (t.ofLp j : ℂ)) * P.hodgeForm (ιℂ (b i)) (ιℂ (b j)) := by
      simp only [emb, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
        Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [q, h1, Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hq_cont : Continuous q := by rw [funext hq_expand]; fun_prop
  have hq_pos : ∀ t, t ≠ 0 → 0 < q t := fun t ht ↦ by
    have hemb_ne : emb t ≠ 0 := fun h0 ↦ by
      have hb_eq : emb t = bℂ.equivFun.symm (fun j ↦ (t.ofLp j : ℂ)) := by
        rw [bℂ.equivFun_symm_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hℂ.basis_apply b j]
      rw [hb_eq, LinearEquiv.map_eq_zero_iff] at h0
      exact ht (by ext j; exact Complex.ofReal_injective (congrFun h0 j))
    exact (Complex.pos_iff.mp (P.hodgeForm_self_pos hemb_ne)).1
  have hq_smul : ∀ (r : ℝ) t, q (r • t) = r ^ 2 * q t := fun r t ↦ by
    have h1 : P.hodgeForm (emb (r • t)) (emb (r • t)) =
        ((r ^ 2 : ℝ) : ℂ) * P.hodgeForm (emb t) (emb t) := by
      simp only [hemb_smul, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal,
        RingHom.id_apply, smul_eq_mul, Complex.ofReal_pow]; ring
    simp only [q, h1, Complex.re_ofReal_mul]
  refine Set.Finite.of_finite_image (f := b.equivFun) ?_ b.equivFun.injective.injOn
  refine (finite_setOf_quad_le q hq_cont hq_pos hq_smul B).subset ?_
  rintro _ ⟨x, hx, rfl⟩; simp only [Set.mem_ofPred_eq] at hx ⊢
  have heq : emb (WithLp.toLp 2 fun j ↦ ((b.equivFun x j : ℤ) : ℝ)) = ιℂ x := by
    simp only [emb, Complex.ofReal_intCast]; conv_rhs => rw [← b.sum_equivFun x]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, Int.cast_smul_eq_zsmul]
  simpa only [q, heq] using hx

end PeriodActionHelpers

namespace PeriodDomain.Point

section Action

universe u v

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
variable {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}

/-- Scalar action of an arithmetic isometry `g ∈ Aut(V, Qint)` on a period-domain point `D`,
transporting `D.hs.F` along `integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap`. -/
noncomputable instance instSMul :
    SMul (LinearMap.isometryGroup Qint) (PeriodDomain.Point hℂ n Qint htype) where
  smul g D :=
    { hs := D.hs.comap (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V).symm)
        (integralEquivToComplex_commutes_conj hℂ (g : V ≃ₗ[ℤ] V).symm)
      htype_weight := D.htype_weight
      pol :=
        { symm_weight := D.pol.symm_weight
          nondegenerate := D.pol.nondegenerate
          orthogonal := fun p x hx y hy ↦ by
            rw [HodgeStructureOn.comap_F, Submodule.mem_comap] at hx hy
            rw [← bilinForm_integralEquivToComplex_isometry hℂ g⁻¹ x y]
            exact D.pol.orthogonal p _ hx _ hy
          positive := fun p x hx hx0 ↦ by
            rw [HodgeStructureOn.comap_piece, Submodule.mem_comap] at hx
            have hx'0 := (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V).symm).map_ne_zero_iff.mpr hx0
            have hpos := D.pol.positive p _ hx hx'0
            have hconj :=
              (integralMapToComplex_commutes_conj hℂ hℂ (g : V ≃ₗ[ℤ] V).symm.toLinearMap x).symm
            change 0 < Complex.I ^ (2 * p - n) *
              bilinForm hℂ Qint (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).symm.toLinearMap x)
                (latticeConj hℂ
                  (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).symm.toLinearMap x)) at hpos
            rw [hconj] at hpos
            exact (congrArg (Complex.I ^ (2 * p - n) * ·)
              (bilinForm_integralEquivToComplex_isometry hℂ g⁻¹ x (latticeConj hℂ x))) ▸ hpos }
      hodge_numbers := fun p ↦ by
        rw [HodgeStructureOn.hodgeNumber_def, HodgeStructureOn.comap_piece,
          Submodule.comap_equiv_eq_map_symm, integralEquivToComplex_symm, LinearEquiv.symm_symm,
          LinearEquiv.finrank_map_eq, ← HodgeStructureOn.hodgeNumber_def, D.hodge_numbers p] }

/-- Explicit filtration description of the underlying Hodge structure of `g • D`. -/
theorem smul_hs_def (g : LinearMap.isometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) :
    (g • D).hs.F = fun p ↦
      (D.hs.F p).map (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap) := by
  funext p; change (D.hs.comap (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V).symm) _).F p = _
  rw [HodgeStructureOn.comap_F, Submodule.comap_equiv_eq_map_symm, integralEquivToComplex_symm,
    LinearEquiv.symm_symm, integralEquivToComplex_def]

/-- Action of an arithmetic isometry on the `p`-th step of the Hodge filtration of `D`. -/
@[simp, grind =]
theorem smul_hs_F (g : LinearMap.isometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) (p : ℤ) :
    (g • D).hs.F p =
      (D.hs.F p).map (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap) :=
  congrFun (smul_hs_def g D) p

/-- Action of an arithmetic isometry on the `p`-th step of the conjugate Hodge filtration of `D`. -/
@[simp, grind =]
theorem smul_hs_conjF (g : LinearMap.isometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) (p : ℤ) :
    (g • D).hs.conjF p =
      (D.hs.conjF p).map (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap) := by
  change (D.hs.comap (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V).symm) _).conjF p = _
  rw [HodgeStructureOn.comap_conjF, Submodule.comap_equiv_eq_map_symm, integralEquivToComplex_symm,
    LinearEquiv.symm_symm, integralEquivToComplex_def]

/-- Action of an arithmetic isometry on the `p`-th Hodge component `H^{p, n-p}` of `D`. -/
@[simp, grind =]
theorem smul_hs_piece (g : LinearMap.isometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) (p : ℤ) :
    (g • D).hs.piece p =
      (D.hs.piece p).map (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap) := by
  change (D.hs.comap (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V).symm) _).piece p = _
  rw [HodgeStructureOn.comap_piece, Submodule.comap_equiv_eq_map_symm, integralEquivToComplex_symm,
    LinearEquiv.symm_symm, integralEquivToComplex_def]

/-- Left group action of the arithmetic isometry group `Aut(V, Qint)` on the period domain
`PeriodDomain.Point hℂ n Qint htype`. -/
noncomputable instance instMulAction :
    MulAction (LinearMap.isometryGroup Qint) (PeriodDomain.Point hℂ n Qint htype) where
  one_smul D := by
    ext1; refine HodgeStructureOn.ext (funext fun p ↦ ?_)
    rw [smul_hs_F]; change (D.hs.F p).map (integralMapToComplex hℂ ιℂ LinearMap.id) = D.hs.F p
    rw [integralMapToComplex_id, Submodule.map_id]
  mul_smul g₁ g₂ D := by
    ext1; refine HodgeStructureOn.ext (funext fun p ↦ ?_)
    rw [smul_hs_F, smul_hs_F, smul_hs_F, ← Submodule.map_comp,
      ← integralMapToComplex_comp hℂ hℂ ιℂ]; rfl

/-- An arithmetic isometry `g ∈ Aut(V, Qint)` stabilizes a period-domain point `D` if and only if
its complexification `integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap` is a morphism of
pure Hodge structures from `D.hs` to `D.hs`. -/
theorem mem_stabilizer_iff_isMorphism (D : PeriodDomain.Point hℂ n Qint htype)
    (g : LinearMap.isometryGroup Qint) :
    g ∈ MulAction.stabilizer (LinearMap.isometryGroup Qint) D ↔
      HodgeStructureOn.IsMorphism D.hs D.hs
        (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap) := by
  rw [MulAction.mem_stabilizer_iff, PeriodDomain.Point.ext_iff, HodgeStructureOn.ext_iff,
    funext_iff]
  simp only [smul_hs_F]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun p ↦ (h p).le⟩, fun h p ↦ ?_⟩
  · simpa only [latticeConjugation_toEquiv_apply] using
      integralMapToComplex_commutes_conj hℂ hℂ (g : V ≃ₗ[ℤ] V).toLinearMap x
  · have hsurj : Function.Surjective (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap) :=
      (integralEquivToComplex hℂ (g : V ≃ₗ[ℤ] V)).surjective
    have hstrict := h.range_inf_F p
    rw [LinearMap.range_eq_top.mpr hsurj, top_inf_eq] at hstrict; exact hstrict.symm

/-- Every arithmetic isometry in the stabilizer of `D` acts unitarily with respect to the
positive-definite Hermitian Hodge form `(Polarization.mk Qint D.pol).hodgeForm`. -/
theorem hodgeForm_apply_of_mem_stabilizer (D : PeriodDomain.Point hℂ n Qint htype)
    {g : LinearMap.isometryGroup Qint}
    (hg : g ∈ MulAction.stabilizer (LinearMap.isometryGroup Qint) D) (u v : Vℂ) :
    (Polarization.mk Qint D.pol).hodgeForm
        (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap u)
        (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap v) =
      (Polarization.mk Qint D.pol).hodgeForm u v := by
  have hmorph := (mem_stabilizer_iff_isMorphism D g).mp hg
  let f : HodgeStructure.Hom D.hs D.hs :=
    { toIntLinearMap := (g : V ≃ₗ[ℤ] V).toLinearMap
      map_mem_F := fun p x hx ↦ hmorph.map_F_le p ⟨x, hx, rfl⟩ }
  have hf_eq : (f : Vℂ → Vℂ) = integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap :=
    funext fun x ↦ DFunLike.congr_fun f.toLinearMap_def x
  have hf_weil : ∀ w,
      D.hs.weilOperator (integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap w) =
        integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap (D.hs.weilOperator w) :=
    fun w ↦ by simpa only [hf_eq] using (f.commutes_weilOperator w).symm
  rw [Polarization.hodgeForm_apply, Polarization.hodgeForm_apply,
    ← integralMapToComplex_commutes_conj hℂ hℂ (g : V ≃ₗ[ℤ] V).toLinearMap u,
    hf_weil, Polarization.Q_def]
  exact bilinForm_integralEquivToComplex_isometry hℂ g (D.hs.weilOperator (latticeConj hℂ u)) v

/-- The stabilizer in `Aut(V, Qint)` of any period-domain point `D` is finite. -/
theorem finite_stabilizer (D : PeriodDomain.Point hℂ n Qint htype) :
    Finite (MulAction.stabilizer (LinearMap.isometryGroup Qint) D) := by
  classical
  let P : Polarization hℂ D.hs := Polarization.mk Qint D.pol
  let b := Module.Free.chooseBasis ℤ V
  let S : Module.Free.ChooseBasisIndex ℤ V → Set V :=
    fun i ↦ {x : V | (P.hodgeForm (ιℂ x) (ιℂ x)).re ≤ (P.hodgeForm (ιℂ (b i)) (ιℂ (b i))).re}
  have hS_fin : ∀ i, Finite (S i) := fun i ↦ (finite_setOf_hodgeForm_re_le P _).to_subtype
  let evalBasis : MulAction.stabilizer (LinearMap.isometryGroup Qint) D → ∀ i, S i :=
    fun g i ↦ ⟨(g.val : V ≃ₗ[ℤ] V) (b i), by
      have hunit := hodgeForm_apply_of_mem_stabilizer D g.property (ιℂ (b i)) (ιℂ (b i))
      rw [integralMapToComplex_apply_ι] at hunit; exact le_of_eq (congrArg Complex.re hunit)⟩
  refine Finite.of_injective evalBasis fun g₁ g₂ h12 ↦ ?_
  ext x; exact DFunLike.congr_fun (b.ext fun i ↦ congrArg Subtype.val (congrFun h12 i)) x

/-- Typeclass instance witnessing finiteness of the arithmetic isotropy group of a period-domain
point. -/
instance instFiniteStabilizer (D : PeriodDomain.Point hℂ n Qint htype) :
    Finite (MulAction.stabilizer (LinearMap.isometryGroup Qint) D) :=
  finite_stabilizer D

end Action

end PeriodDomain.Point

/-! ### 2. Weight-Zero Lie Algebra Sub-Hodge Structure and Horizontal Tangent Space -/

namespace Polarization

section LieHorizontal

universe u v

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}

/-- The `ℂ`-linear subspace `𝔤_ℂ ⊆ End_ℂ(Vℂ)` of infinitesimal isometries of the complexified
polarizing form `P.Q`, cut out by `P.Q (X u) v + P.Q u (X v) = 0` for all `u, v : Vℂ`. -/
noncomputable def infinitesimalIsometries (P : Polarization hℂ hs) :
    Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) where
  carrier := {X | ∀ u v : Vℂ, P.Q (X u) v + P.Q u (X v) = 0}
  add_mem' {X Y} hX hY u v := by
    simp only [LinearMap.add_apply, map_add, LinearMap.add_apply]
    linear_combination hX u v + hY u v
  zero_mem' u v := by simp
  smul_mem' c {X} hX u v := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_add, hX u v, mul_zero]

/-- Carrier-set unfolding identity for `P.infinitesimalIsometries`. -/
theorem infinitesimalIsometries_def (P : Polarization hℂ hs) :
    (P.infinitesimalIsometries : Set (Vℂ →ₗ[ℂ] Vℂ)) =
      {X | ∀ u v : Vℂ, P.Q (X u) v + P.Q u (X v) = 0} := by rfl

/-- Membership criterion for `P.infinitesimalIsometries`. -/
@[simp, grind =]
theorem mem_infinitesimalIsometries_iff (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ P.infinitesimalIsometries ↔ ∀ u v : Vℂ, P.Q (X u) v + P.Q u (X v) = 0 := by rfl

/-- Skew-symmetry `P.Q (X u) v = -P.Q u (X v)` for an infinitesimal isometry `X`. -/
theorem Q_apply_left_of_mem_infinitesimalIsometries (P : Polarization hℂ hs)
    {X : Vℂ →ₗ[ℂ] Vℂ} (hX : X ∈ P.infinitesimalIsometries) (u v : Vℂ) :
    P.Q (X u) v = -P.Q u (X v) :=
  eq_neg_of_add_eq_zero_left (hX u v)

/-- Closure of `P.infinitesimalIsometries` under the commutator bracket
`⁅X, Y⁆ = X ∘ₗ Y - Y ∘ₗ X`. -/
theorem lie_mem_infinitesimalIsometries (P : Polarization hℂ hs) {X Y : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ P.infinitesimalIsometries) (hY : Y ∈ P.infinitesimalIsometries) :
    ⁅X, Y⁆ ∈ P.infinitesimalIsometries := fun u v ↦ by
  have h1 := hX (Y u) v; have h2 := hY u (X v)
  have h3 := hY (X u) v; have h4 := hX u (Y v)
  change P.Q ((X ∘ₗ Y - Y ∘ₗ X) u) v + P.Q u ((X ∘ₗ Y - Y ∘ₗ X) v) = 0
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  linear_combination h1 - h2 - h3 + h4

section LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The infinitesimal `P.Q`-isometries packaged as a `ℂ`-Lie subalgebra of `Module.End ℂ Vℂ`
with respect to the associative commutator bracket. -/
noncomputable def infinitesimalIsometriesLieSubalgebra (P : Polarization hℂ hs) :
    LieSubalgebra ℂ (Module.End ℂ Vℂ) :=
  { P.infinitesimalIsometries with lie_mem' := P.lie_mem_infinitesimalIsometries }

/-- The underlying `ℂ`-submodule of `P.infinitesimalIsometriesLieSubalgebra` is
`P.infinitesimalIsometries`. -/
theorem infinitesimalIsometriesLieSubalgebra_def (P : Polarization hℂ hs) :
    P.infinitesimalIsometriesLieSubalgebra.toSubmodule = P.infinitesimalIsometries := by rfl

/-- Membership criterion for `P.infinitesimalIsometriesLieSubalgebra`. -/
@[simp, grind =]
theorem mem_infinitesimalIsometriesLieSubalgebra_iff (P : Polarization hℂ hs)
    {X : Module.End ℂ Vℂ} :
    X ∈ P.infinitesimalIsometriesLieSubalgebra ↔ X ∈ P.infinitesimalIsometries := by rfl

end LieSubalgebra

private theorem Q_orthogonal_piece (P : Polarization hℂ hs) {p p' : ℤ} (hpp : p + p' ≠ n)
    {x y : Vℂ} (hx : x ∈ hs.piece p) (hy : y ∈ hs.piece p') : P.Q x y = 0 := by
  rw [P.Q_def]; exact P.isPolarization.orthogonal_piece hpp hx hy

private theorem Q_proj_single (P : Polarization hℂ hs) {p q : ℤ} (w : Vℂ) {v : Vℂ}
    (hv : v ∈ hs.piece q) (hpq : p + q = n) :
    P.Q w v = P.Q (hs.proj p w) v := by
  conv_lhs => rw [← hs.sum_proj_hodgeSupport w]
  rw [map_sum, LinearMap.sum_apply]
  by_cases hmem : p ∈ hs.hodgeSupport
  · refine Finset.sum_eq_single p (fun a _ hap ↦ ?_) (fun h ↦ absurd hmem h)
    exact P.Q_orthogonal_piece (by omega) (hs.proj_mem a w) hv
  · rw [Finset.sum_eq_zero fun a ha ↦ ?_]
    · have hp0 : hs.proj p w = 0 := by
        have hm := hs.proj_mem p w
        rwa [hs.notMem_hodgeSupport_iff.mp hmem, Submodule.mem_bot] at hm
      simp [hp0]
    · have hap : a ≠ p := fun heq ↦ hmem (heq ▸ ha)
      exact P.Q_orthogonal_piece (by omega) (hs.proj_mem a w) hv

/-- The subspace `P.infinitesimalIsometries` of infinitesimal `P.Q`-isometries is a pure sub-Hodge
structure of the weight-`0` internal-hom Hodge structure `HodgeStructureOn.internalHom hs hs`
(without assuming finite-dimensionality of `V` or `Vℂ`). -/
theorem isSubstructure_infinitesimalIsometries (P : Polarization hℂ hs) :
    (HodgeStructureOn.internalHom hs hs).IsSubstructure P.infinitesimalIsometries := by
  refine HodgeStructureOn.isSubstructure_of_proj_mem (fun X hX u v ↦ ?_) (fun r X hX ↦ ?_)
  · simp only [Conjugation.internalHom_toEquiv_apply_apply, latticeConjugation_toEquiv_apply]
    have h := congrArg (starRingEnd ℂ) (hX (latticeConj hℂ u) (latticeConj hℂ v))
    simpa only [map_add, map_zero, ← P.Q_conj, latticeConj_apply_apply] using h
  · have hpair : ((P.Q ∘ₗ (HodgeStructureOn.internalHom hs hs).proj r X) +
        (P.Q.compl₂ ((HodgeStructureOn.internalHom hs hs).proj r X))) = 0 := by
      refine hs.addHom_ext_of_piece fun p u hu ↦ hs.addHom_ext_of_piece fun q v hv ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
        LinearMap.zero_apply, hs.internalHom_proj_apply_apply hs X hu,
        hs.internalHom_proj_apply_apply hs X hv]
      by_cases hsum : p + q + r = n
      · have hleft : P.Q (hs.proj (p + r) (X u)) v = P.Q (X u) v :=
          (P.Q_proj_single (X u) hv (by omega)).symm
        have hright : P.Q u (hs.proj (q + r) (X v)) = P.Q u (X v) := by
          rw [P.Q_symm_weight (hs.proj (q + r) (X v)) u, P.Q_symm_weight (X v) u,
            ← P.Q_proj_single (X v) hu (by omega)]
        rw [hleft, hright, hX u v]
      · rw [P.Q_orthogonal_piece (by omega) (hs.proj_mem (p + r) (X u)) hv,
          P.Q_orthogonal_piece (by omega) hu (hs.proj_mem (q + r) (X v)), add_zero]
    intro u v
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      LinearMap.zero_apply] using DFunLike.congr_fun (DFunLike.congr_fun hpair u) v

/-- The `(r, -r)`-Hodge piece `𝔤^{r, -r} = 𝔤_ℂ ∩ ℰ^{r, -r}` of the Lie algebra of infinitesimal
isometries. -/
noncomputable def liePiece (P : Polarization hℂ hs) (r : ℤ) : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) :=
  P.infinitesimalIsometries ⊓ (HodgeStructureOn.internalHom hs hs).piece r

/-- Unfolding identity for `P.liePiece r`. -/
theorem liePiece_def (P : Polarization hℂ hs) (r : ℤ) :
    P.liePiece r = P.infinitesimalIsometries ⊓ (HodgeStructureOn.internalHom hs hs).piece r := by
  rfl

/-- Membership criterion for `P.liePiece r`. -/
@[simp, grind =]
theorem mem_liePiece_iff (P : Polarization hℂ hs) {r : ℤ} {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ P.liePiece r ↔
      X ∈ P.infinitesimalIsometries ∧ X ∈ (HodgeStructureOn.internalHom hs hs).piece r := by rfl

/-- Inclusion of each `(r, -r)`-piece `P.liePiece r` into `P.infinitesimalIsometries`. -/
theorem liePiece_le_infinitesimalIsometries (P : Polarization hℂ hs) (r : ℤ) :
    P.liePiece r ≤ P.infinitesimalIsometries :=
  inf_le_left

/-- Internal direct-sum decomposition `𝔤_ℂ = ⨁_{r ∈ ℤ} 𝔤^{r, -r}` of `P.infinitesimalIsometries`
into the `(r, -r)`-pieces `(P.liePiece r).submoduleOf P.infinitesimalIsometries`. -/
theorem isInternal_liePiece (P : Polarization hℂ hs) :
    DirectSum.IsInternal fun r : ℤ ↦ (P.liePiece r).submoduleOf P.infinitesimalIsometries := by
  have heq : (fun r : ℤ ↦ (P.liePiece r).submoduleOf P.infinitesimalIsometries) =
      P.isSubstructure_infinitesimalIsometries.hodgeStructure.piece := by
    ext r X; simp [liePiece, Submodule.submoduleOf, Submodule.mem_comap]
  rw [heq]; exact P.isSubstructure_infinitesimalIsometries.hodgeStructure.isInternal_piece

/-- Supremum recovery `⨆ r, P.liePiece r = P.infinitesimalIsometries` in the ambient endomorphism
space. -/
theorem iSup_liePiece_eq (P : Polarization hℂ hs) :
    ⨆ r : ℤ, P.liePiece r = P.infinitesimalIsometries :=
  P.isSubstructure_infinitesimalIsometries.eq_iSup_inf_piece.symm

/-- Lattice independence of the family `P.liePiece : ℤ → Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)`. -/
theorem iSupIndep_liePiece (P : Polarization hℂ hs) : iSupIndep P.liePiece :=
  ((HodgeStructureOn.internalHom hs hs).piece_iSupIndep).mono fun _ ↦ inf_le_right

/-- The parabolic flag-stabilizing subalgebra `𝔣_F = 𝔤_ℂ ∩ F^0 ℰ` preserving every filtration step
`hs.F p`. -/
noncomputable def flagStabilizer (P : Polarization hℂ hs) : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) :=
  P.infinitesimalIsometries ⊓ (HodgeStructureOn.internalHom hs hs).F 0

/-- Unfolding identity for `P.flagStabilizer`. -/
theorem flagStabilizer_def (P : Polarization hℂ hs) :
    P.flagStabilizer = P.infinitesimalIsometries ⊓ (HodgeStructureOn.internalHom hs hs).F 0 := by
  rfl

/-- Membership criterion for `P.flagStabilizer`. -/
@[simp, grind =]
theorem mem_flagStabilizer_iff (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ P.flagStabilizer ↔
      X ∈ P.infinitesimalIsometries ∧ X ∈ (HodgeStructureOn.internalHom hs hs).F 0 := by rfl

/-- The Griffiths-transversal subspace `𝔤_ℂ ∩ F^{-1} ℰ` of infinitesimal `P.Q`-isometries shifting
`hs.F p` into `hs.F (p - 1)`. -/
noncomputable def transversalSubspace (P : Polarization hℂ hs) : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) :=
  P.infinitesimalIsometries ⊓ (HodgeStructureOn.internalHom hs hs).F (-1)

/-- Unfolding identity for `P.transversalSubspace`. -/
theorem transversalSubspace_def (P : Polarization hℂ hs) :
    P.transversalSubspace =
      P.infinitesimalIsometries ⊓ (HodgeStructureOn.internalHom hs hs).F (-1) := by rfl

/-- Membership criterion for `P.transversalSubspace`. -/
@[simp, grind =]
theorem mem_transversalSubspace_iff (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ P.transversalSubspace ↔
      X ∈ P.infinitesimalIsometries ∧ X ∈ (HodgeStructureOn.internalHom hs hs).F (-1) := by rfl

/-- Griffiths's horizontal tangent space `𝔤^{-1, 1} = 𝔤_ℂ ∩ ℰ^{-1, 1}`. -/
noncomputable def horizontalSubspace (P : Polarization hℂ hs) : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) :=
  P.liePiece (-1)

/-- Unfolding identity for `P.horizontalSubspace`. -/
theorem horizontalSubspace_def (P : Polarization hℂ hs) :
    P.horizontalSubspace = P.liePiece (-1) := by rfl

/-- Membership criterion for `P.horizontalSubspace`. -/
@[simp, grind =]
theorem mem_horizontalSubspace_iff (P : Polarization hℂ hs) {X : Vℂ →ₗ[ℂ] Vℂ} :
    X ∈ P.horizontalSubspace ↔
      X ∈ P.infinitesimalIsometries ∧ X ∈ (HodgeStructureOn.internalHom hs hs).piece (-1) := by rfl

/-- Griffiths's horizontal tangent space `𝔤^{-1, 1}` lies in the transversal subspace
`𝔤_ℂ ∩ F^{-1} ℰ`. -/
theorem horizontalSubspace_le_transversalSubspace (P : Polarization hℂ hs) :
    P.horizontalSubspace ≤ P.transversalSubspace :=
  inf_le_inf_left _ ((HodgeStructureOn.internalHom hs hs).piece_le_F (-1))

/-- The parabolic flag stabilizer `𝔣_F = 𝔤_ℂ ∩ F^0 ℰ` lies in the transversal subspace
`𝔤_ℂ ∩ F^{-1} ℰ`. -/
theorem flagStabilizer_le_transversalSubspace (P : Polarization hℂ hs) :
    P.flagStabilizer ≤ P.transversalSubspace :=
  inf_le_inf_left _ ((HodgeStructureOn.internalHom hs hs).F_antitone (by omega))

private noncomputable def transversalToHorizontal (P : Polarization hℂ hs) :
    P.transversalSubspace →ₗ[ℂ] P.horizontalSubspace where
  toFun X := ⟨(HodgeStructureOn.internalHom hs hs).proj (-1) X.val,
    ⟨P.isSubstructure_infinitesimalIsometries.proj_mem X.property.1 (-1),
      (HodgeStructureOn.internalHom hs hs).proj_mem (-1) X.val⟩⟩
  map_add' X Y := Subtype.ext (map_add _ X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul _ c X.val)

/-- Canonical `ℂ`-linear isomorphism `𝔤^{-1, 1} ≃ₗ[ℂ] (𝔤_ℂ ∩ F^{-1} ℰ) ⧸ 𝔣_F` identifying
Griffiths's horizontal tangent space with the transversal tangent space modulo the parabolic
flag-stabilizing subalgebra. -/
noncomputable def horizontalQuotientEquiv (P : Polarization hℂ hs) :
    P.horizontalSubspace ≃ₗ[ℂ]
      (P.transversalSubspace ⧸ P.flagStabilizer.submoduleOf P.transversalSubspace) where
  toLinearMap := (P.flagStabilizer.submoduleOf P.transversalSubspace).mkQ ∘ₗ
    Submodule.inclusion P.horizontalSubspace_le_transversalSubspace
  invFun := (P.flagStabilizer.submoduleOf P.transversalSubspace).liftQ (transversalToHorizontal P)
    (fun X hX ↦ LinearMap.mem_ker.mpr <| Subtype.ext <|
      (HodgeStructureOn.internalHom hs hs).proj_eq_zero_of_mem_F_of_lt hX.2 (by omega))
  left_inv X := Subtype.ext <| (HodgeStructureOn.internalHom hs hs).proj_apply_of_mem X.property.2
  right_inv z := Submodule.Quotient.induction_on _ z fun X ↦ by
    change Submodule.Quotient.mk ⟨(HodgeStructureOn.internalHom hs hs).proj (-1) X.val, _⟩ =
      Submodule.Quotient.mk X
    rw [Submodule.Quotient.eq]
    change (HodgeStructureOn.internalHom hs hs).proj (-1) X.val - X.val ∈ P.flagStabilizer
    refine ⟨P.infinitesimalIsometries.sub_mem
      (P.isSubstructure_infinitesimalIsometries.proj_mem X.property.1 (-1)) X.property.1, ?_⟩
    have hsub := (HodgeStructureOn.internalHom hs hs).sub_proj_mem_F_succ X.property.2
    rw [show (-1 : ℤ) + 1 = 0 by ring] at hsub
    have hneg := ((HodgeStructureOn.internalHom hs hs).F 0).neg_mem hsub
    rwa [neg_sub] at hneg

/-- Explicit underlying linear map of `P.horizontalQuotientEquiv`. -/
theorem horizontalQuotientEquiv_def (P : Polarization hℂ hs) :
    P.horizontalQuotientEquiv.toLinearMap =
      (P.flagStabilizer.submoduleOf P.transversalSubspace).mkQ ∘ₗ
        Submodule.inclusion P.horizontalSubspace_le_transversalSubspace := by rfl

/-- Evaluation of `P.horizontalQuotientEquiv` as the quotient class of the included horizontal
element. -/
@[simp, grind =]
theorem horizontalQuotientEquiv_apply (P : Polarization hℂ hs) (X : P.horizontalSubspace) :
    P.horizontalQuotientEquiv X =
      Submodule.Quotient.mk ⟨X.val, P.horizontalSubspace_le_transversalSubspace X.property⟩ := by
          rfl

/-- Underlying endomorphism of `(P.horizontalQuotientEquiv).symm` on a quotient class
`Submodule.Quotient.mk X` via `(HodgeStructureOn.internalHom hs hs).proj (-1)`. -/
@[simp, grind =]
theorem coe_horizontalQuotientEquiv_symm_mk (P : Polarization hℂ hs) (X : P.transversalSubspace) :
    (P.horizontalQuotientEquiv.symm (Submodule.Quotient.mk X) : Vℂ →ₗ[ℂ] Vℂ) =
      (HodgeStructureOn.internalHom hs hs).proj (-1) X.val := by rfl

/-- Subtype-valued inverse formula for `P.horizontalQuotientEquiv` on quotient classes. -/
theorem horizontalQuotientEquiv_symm_mk (P : Polarization hℂ hs) (X : P.transversalSubspace) :
    P.horizontalQuotientEquiv.symm (Submodule.Quotient.mk X) =
      ⟨(HodgeStructureOn.internalHom hs hs).proj (-1) X.val,
        P.mem_horizontalSubspace_iff.mpr
          ⟨P.isSubstructure_infinitesimalIsometries.proj_mem
              ((P.mem_transversalSubspace_iff.mp X.property).1) (-1),
            (HodgeStructureOn.internalHom hs hs).proj_mem (-1) X.val⟩⟩ :=
  Subtype.ext (P.coe_horizontalQuotientEquiv_symm_mk X)

/-! ### 3. Griffiths Curvature Identity, Horizontal Rigidity, and Infinitesimal Variations -/

private theorem weilOperator_comp_of_odd_piece {r : ℤ} (hr : Odd r) {ξ : Vℂ →ₗ[ℂ] Vℂ}
    (hξ : ξ ∈ (HodgeStructureOn.internalHom hs hs).piece r) :
    hs.weilOperator ∘ₗ ξ = -(ξ ∘ₗ hs.weilOperator) := by
  refine hs.addHom_ext_of_piece fun p u hu ↦ ?_
  have hξu : ξ u ∈ hs.piece (p + r) := hs.map_mem_piece_of_mem_internalHom_piece hs hξ hu
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, hs.weilOperator_apply_of_mem hξu,
    hs.weilOperator_apply_of_mem hu, map_smul, ← neg_smul]
  congr 1; obtain ⟨k, rfl⟩ := hr
  have hexp : 2 * (p + (2 * k + 1)) - n = (2 * p - n) + 2 * (2 * k + 1) := by ring
  rw [hexp, zpow_add₀ Complex.I_ne_zero, _root_.zpow_mul,
    show Complex.I ^ (2 : ℤ) = -1 by simp, (Odd.neg_one_zpow ⟨k, rfl⟩), mul_neg_one]

/-- Every horizontal infinitesimal isometry `ξ ∈ P.horizontalSubspace` anticommutes with the Weil
operator `hs.weilOperator`. -/
theorem weilOperator_comp_of_mem_horizontalSubspace (P : Polarization hℂ hs) {ξ : Vℂ →ₗ[ℂ] Vℂ}
    (hξ : ξ ∈ P.horizontalSubspace) :
    hs.weilOperator ∘ₗ ξ = -(ξ ∘ₗ hs.weilOperator) :=
  weilOperator_comp_of_odd_piece ⟨-1, by ring⟩ hξ.2

/-- Pointwise anticommutation `hs.weilOperator (ξ u) = -ξ (hs.weilOperator u)` for
`ξ ∈ P.horizontalSubspace`. -/
theorem weilOperator_apply_of_mem_horizontalSubspace (P : Polarization hℂ hs) {ξ : Vℂ →ₗ[ℂ] Vℂ}
    (hξ : ξ ∈ P.horizontalSubspace) (u : Vℂ) :
    hs.weilOperator (ξ u) = -ξ (hs.weilOperator u) :=
  DFunLike.congr_fun (P.weilOperator_comp_of_mem_horizontalSubspace hξ) u

/-- Conjugation maps a horizontal infinitesimal isometry `ξ ∈ P.horizontalSubspace` (`𝔤^{-1, 1}`)
into `P.liePiece 1` (`𝔤^{1, -1}`). -/
theorem conj_mem_liePiece_one_of_mem_horizontalSubspace (P : Polarization hℂ hs)
    {ξ : Vℂ →ₗ[ℂ] Vℂ} (hξ : ξ ∈ P.horizontalSubspace) :
    ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ ∈ P.liePiece 1 := by
  refine ⟨P.isSubstructure_infinitesimalIsometries.conj_mem ξ hξ.1, ?_⟩
  have hconj := (HodgeStructureOn.internalHom hs hs).conj_mem_piece hξ.2
  rwa [show n - n - (-1 : ℤ) = 1 by ring] at hconj

/-- For every `ξ ∈ P.horizontalSubspace`, the `P.hodgeForm`-Hermitian adjoint of `ξ` equals its
internal-hom conjugate `((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ`. -/
theorem hodgeForm_apply_of_mem_horizontalSubspace (P : Polarization hℂ hs) {ξ : Vℂ →ₗ[ℂ] Vℂ}
    (hξ : ξ ∈ P.horizontalSubspace) (u v : Vℂ) :
    P.hodgeForm (ξ u) v =
      P.hodgeForm u
        (((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ v) := by
  let conjξ := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ
  have hconjξ : conjξ ∈ P.liePiece 1 := P.conj_mem_liePiece_one_of_mem_horizontalSubspace hξ
  have hanti : hs.weilOperator (conjξ (latticeConj hℂ u)) =
      -conjξ (hs.weilOperator (latticeConj hℂ u)) :=
    DFunLike.congr_fun (weilOperator_comp_of_odd_piece odd_one hconjξ.2) (latticeConj hℂ u)
  have hconj_eval : latticeConj hℂ (ξ u) = conjξ (latticeConj hℂ u) := by
    simp [conjξ, Conjugation.internalHom_toEquiv_apply_apply, latticeConjugation_toEquiv_apply]
  rw [P.hodgeForm_apply, P.hodgeForm_apply, hconj_eval, hanti, map_neg, LinearMap.neg_apply,
    P.Q_apply_left_of_mem_infinitesimalIsometries hconjξ.1, neg_neg]

/-- Symmetric adjoint relation `h_P(conjEnd ξ u, v) = h_P(u, ξ v)` for
`ξ ∈ P.horizontalSubspace`. -/
theorem hodgeForm_conj_apply_of_mem_horizontalSubspace (P : Polarization hℂ hs) {ξ : Vℂ →ₗ[ℂ] Vℂ}
    (hξ : ξ ∈ P.horizontalSubspace) (u v : Vℂ) :
    P.hodgeForm
        (((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ u) v =
      P.hodgeForm u (ξ v) := by
  apply (starRingEnd ℂ).injective
  rw [P.isSymm_hodgeForm.eq, ← P.hodgeForm_apply_of_mem_horizontalSubspace hξ v u,
    P.isSymm_hodgeForm.eq]

/-- **Griffiths commutator identity**: for `ξ ∈ P.horizontalSubspace` and `u : Vℂ`,
`h_P(⁅ξ, conjEnd ξ⁆ u, u) = h_P(conjEnd ξ u, conjEnd ξ u) - h_P(ξ u, ξ u)`. -/
theorem hodgeForm_lie_conj_self_of_mem_horizontalSubspace (P : Polarization hℂ hs)
    {ξ : Vℂ →ₗ[ℂ] Vℂ} (hξ : ξ ∈ P.horizontalSubspace) (u : Vℂ) :
    P.hodgeForm
        (⁅ξ, ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ⁆ u) u =
      P.hodgeForm
          (((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ u)
          (((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ u) -
        P.hodgeForm (ξ u) (ξ u) := by
  let conjξ := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ
  change P.hodgeForm ((ξ ∘ₗ conjξ - conjξ ∘ₗ ξ) u) u =
    P.hodgeForm (conjξ u) (conjξ u) - P.hodgeForm (ξ u) (ξ u)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, LinearMap.sub_apply]
  rw [P.hodgeForm_apply_of_mem_horizontalSubspace hξ (conjξ u) u,
    P.hodgeForm_conj_apply_of_mem_horizontalSubspace hξ (ξ u) u]

/-- **Top-step Griffiths curvature formula**: if `ξ ∈ P.horizontalSubspace` and `u ∈ hs.piece p` at
an index `p` with `hs.F (p + 1) = ⊥`, then `h_P(⁅ξ, conjEnd ξ⁆ u, u) = -h_P(ξ u, ξ u)`. -/
theorem hodgeForm_lie_conj_self_of_F_succ_eq_bot (P : Polarization hℂ hs)
    {ξ : Vℂ →ₗ[ℂ] Vℂ} (hξ : ξ ∈ P.horizontalSubspace) {p : ℤ} (hbot : hs.F (p + 1) = ⊥)
    {u : Vℂ} (hu : u ∈ hs.piece p) :
    P.hodgeForm
        (⁅ξ, ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ⁆ u) u =
      -P.hodgeForm (ξ u) (ξ u) := by
  let conjξ := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ
  have hconjξ : conjξ ∈ P.liePiece 1 := P.conj_mem_liePiece_one_of_mem_horizontalSubspace hξ
  have hmem : conjξ u ∈ hs.F (p + 1) :=
    hs.piece_le_F (p + 1) (hs.map_mem_piece_of_mem_internalHom_piece hs hconjξ.2 hu)
  rw [hbot, Submodule.mem_bot] at hmem
  rw [P.hodgeForm_lie_conj_self_of_mem_horizontalSubspace hξ u, hmem, map_zero, zero_sub]

/-- **Top-step Griffiths negativity**: if `ξ ∈ P.horizontalSubspace` and `u ∈ hs.piece p` at an
index `p` with `hs.F (p + 1) = ⊥`, then `h_P(⁅ξ, conjEnd ξ⁆ u, u) ≤ 0`. -/
theorem hodgeForm_lie_conj_self_nonpos_of_F_succ_eq_bot (P : Polarization hℂ hs)
    {ξ : Vℂ →ₗ[ℂ] Vℂ} (hξ : ξ ∈ P.horizontalSubspace) {p : ℤ} (hbot : hs.F (p + 1) = ⊥)
    {u : Vℂ} (hu : u ∈ hs.piece p) :
    P.hodgeForm
        (⁅ξ, ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ⁆ u) u ≤ 0 := by
  rw [P.hodgeForm_lie_conj_self_of_F_succ_eq_bot hξ hbot hu, neg_nonpos]
  exact P.hodgeForm_self_nonneg (ξ u)

/-- **Unconditional horizontal commutator rigidity**: without assuming finite-dimensionality of `V`
or `Vℂ`, an element `ξ ∈ P.horizontalSubspace` satisfies `⁅ξ, conjEnd ξ⁆ = 0` if and only if
`ξ = 0`. -/
theorem lie_conj_eq_zero_iff_of_mem_horizontalSubspace (P : Polarization hℂ hs)
    {ξ : Vℂ →ₗ[ℂ] Vℂ} (hξ : ξ ∈ P.horizontalSubspace) :
    ⁅ξ, ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ⁆ = 0 ↔ ξ = 0 := by
  let conjξ := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv ξ
  refine ⟨fun hcomm ↦ ?_, fun h0 ↦ ?_⟩
  · have hcomm_apply : ∀ u : Vℂ, ξ (conjξ u) = conjξ (ξ u) := fun u ↦
      sub_eq_zero.mp (DFunLike.congr_fun hcomm u)
    have hconjξ : conjξ ∈ P.liePiece 1 := P.conj_mem_liePiece_one_of_mem_horizontalSubspace hξ
    obtain ⟨b, hb⟩ := hs.F_bot
    have hvanish_k : ∀ (k : ℕ) (u : Vℂ), u ∈ hs.piece (b - (k : ℤ)) → ξ u = 0 := by
      intro k; induction k with
      | zero =>
        intro u hu
        rw [Nat.cast_zero, sub_zero, hs.piece_eq_bot_of_F_eq_bot hb le_rfl, Submodule.mem_bot] at hu
        rw [hu, map_zero]
      | succ k ih =>
        intro u hu
        have hcu : conjξ u ∈ hs.piece (b - (k : ℤ)) := by
          have hm := hs.map_mem_piece_of_mem_internalHom_piece hs hconjξ.2 hu
          rwa [show b - ((k + 1 : ℕ) : ℤ) + 1 = b - (k : ℤ) by push_cast; ring] at hm
        have h2 : conjξ (ξ u) = 0 := (hcomm_apply u).symm.trans (ih (conjξ u) hcu)
        have hnorm : P.hodgeForm (ξ u) (ξ u) = 0 := by
          rw [P.hodgeForm_apply_of_mem_horizontalSubspace hξ u (ξ u), h2, map_zero]
        exact P.hodgeForm_self_eq_zero_iff.mp hnorm
    refine hs.addHom_ext_of_piece (g := 0) fun p u hu ↦ ?_
    rcases le_or_gt b p with hbp | hpb
    · rw [hs.piece_eq_bot_of_F_eq_bot hb hbp, Submodule.mem_bot] at hu; simp [hu]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, p = b - (k : ℤ) := ⟨(b - p).toNat, by omega⟩
      rw [hk] at hu; simpa using hvanish_k k u hu
  · subst h0; simp only [map_zero]; exact sub_self 0

/-- An **infinitesimal variation of Hodge structure** at `(hs, P)` is a `ℂ`-linear subspace
`a ⊆ P.horizontalSubspace` whose elements pairwise commute under the endomorphism commutator
bracket. -/
def IsInfinitesimalVHS (P : Polarization hℂ hs) (a : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) : Prop :=
  a ≤ P.horizontalSubspace ∧ ∀ ξ ∈ a, ∀ η ∈ a, ⁅ξ, η⁆ = 0

/-- Unfolding characterization of `P.IsInfinitesimalVHS a`. -/
@[simp, grind =]
theorem isInfinitesimalVHS_iff (P : Polarization hℂ hs) {a : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)} :
    P.IsInfinitesimalVHS a ↔ a ≤ P.horizontalSubspace ∧ ∀ ξ ∈ a, ∀ η ∈ a, ⁅ξ, η⁆ = 0 := by rfl

/-- The trivial subspace `⊥` is an infinitesimal variation of Hodge structure. -/
theorem isInfinitesimalVHS_bot (P : Polarization hℂ hs) :
    P.IsInfinitesimalVHS (⊥ : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) :=
  ⟨bot_le, fun ξ hξ η _ ↦ by
    rw [(Submodule.mem_bot ℂ).mp hξ]
    change (0 : Vℂ →ₗ[ℂ] Vℂ) ∘ₗ η - η ∘ₗ 0 = 0; simp⟩

/-- Any subspace of an infinitesimal variation of Hodge structure is again an infinitesimal
variation of Hodge structure. -/
theorem IsInfinitesimalVHS.mono (P : Polarization hℂ hs)
    {a b : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)} (hb : P.IsInfinitesimalVHS b) (hab : a ≤ b) :
    P.IsInfinitesimalVHS a :=
  ⟨hab.trans hb.1, fun ξ hξ η hη ↦ hb.2 ξ (hab hξ) η (hab hη)⟩

end LieHorizontal

end Polarization

/-! ### 4. Standard Weight-One Contrast and Non-Vacuity Witnesses on `ℤ²` -/

section StandardWeightOneWitnesses

private lemma stdJ_apply_inl (u : StandardWeightOne.ComplexSpace (Fin 1)) :
    (J (Fin 1) ℂ).mulVecLin u (.inl 0) = -u (.inr 0) := by
  simp [J, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec]

private lemma stdJ_apply_inr (u : StandardWeightOne.ComplexSpace (Fin 1)) :
    (J (Fin 1) ℂ).mulVecLin u (.inr 0) = u (.inl 0) := by
  simp [J, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec]

private lemma stdQ_apply (u v : StandardWeightOne.ComplexSpace (Fin 1)) :
    (StandardWeightOne.polarization (Fin 1)).Q u v =
      u (.inr 0) * v (.inl 0) - u (.inl 0) * v (.inr 0) := by
  rw [StandardWeightOne.polarization_Q]
  simp only [toBilin'_apply', J, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec,
    zero_add, add_zero, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Function.comp_apply]; ring

/-- On the standard polarized weight-one Hodge structure on `ℤ²` (`StandardWeightOne (Fin 1)`), the
Weil operator lies in `𝔤^{0, 0}` (`liePiece 0`). -/
theorem standardWeightOneWeil_mem_liePiece_zero :
    (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator ∈
      (StandardWeightOne.polarization (Fin 1)).liePiece 0 := by
  rw [Polarization.mem_liePiece_iff]; refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [StandardWeightOne.hodgeStructure_weilOperator, stdQ_apply, stdQ_apply,
      stdJ_apply_inl, stdJ_apply_inr, stdJ_apply_inl, stdJ_apply_inr]; ring
  · rw [HodgeStructureOn.mem_internalHom_piece_iff]; intro a x hx; rw [add_zero]
    exact (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator_mem_piece hx

/-- The Weil operator of `StandardWeightOne (Fin 1)` is nonzero. -/
theorem standardWeightOneWeil_ne_zero :
    (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator ≠ 0 := fun h0 ↦ by
  have h1 : (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator (fun _ ↦ 1) (.inr 0) = 0 := by
    rw [h0, LinearMap.zero_apply, Pi.zero_apply]
  rw [StandardWeightOne.hodgeStructure_weilOperator, stdJ_apply_inr] at h1
  exact one_ne_zero h1

/-- The Weil operator `X` of `StandardWeightOne (Fin 1)` commutes with its internal-hom conjugate:
`⁅X, conjEnd X⁆ = 0`. -/
theorem standardWeightOneWeil_lie_conj_eq_zero :
    ⁅(StandardWeightOne.hodgeStructure (Fin 1)).weilOperator,
      ((latticeConjugation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))).internalHom
        (latticeConjugation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))).toEquiv
        (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator⁆ = 0 := by
  have hfix :
      ((latticeConjugation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))).internalHom
        (latticeConjugation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))).toEquiv
        (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator =
        (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator :=
    (Conjugation.internalHom_toEquiv_eq_self_iff _ _ _).mpr fun x ↦
      ((StandardWeightOne.hodgeStructure (Fin 1)).conj_weilOperator x).symm
  rw [hfix]; exact sub_self _

/-- **Contrast witness in `𝔤^{0, 0}` on `ℤ²`**: horizontal commutator rigidity fails in bidegree
`(0, 0)`, as the nonzero Weil operator on `StandardWeightOne (Fin 1)` lies in `liePiece 0` and
satisfies `⁅X, conjEnd X⁆ = 0`. -/
theorem exists_mem_standardWeightOne_liePiece_zero_ne_zero_lie_conj_eq_zero :
    ∃ X ∈ (StandardWeightOne.polarization (Fin 1)).liePiece 0,
      X ≠ 0 ∧
        ⁅X,
          ((latticeConjugation
              (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))).internalHom
            (latticeConjugation
              (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))).toEquiv X⁆ = 0 :=
  ⟨(StandardWeightOne.hodgeStructure (Fin 1)).weilOperator,
    standardWeightOneWeil_mem_liePiece_zero, standardWeightOneWeil_ne_zero,
    standardWeightOneWeil_lie_conj_eq_zero⟩

/-- Explicit nonzero horizontal infinitesimal isometry on `StandardWeightOne (Fin 1)` given in
coordinates by the block matrix `[[1, i], [i, -1]]`. -/
noncomputable def standardWeightOneHorizontalElem :
    StandardWeightOne.ComplexSpace (Fin 1) →ₗ[ℂ] StandardWeightOne.ComplexSpace (Fin 1) :=
  toLin' (fromBlocks 1 (Complex.I • 1) (Complex.I • 1) (-1))

/-- Unfolding identity for `standardWeightOneHorizontalElem`. -/
theorem standardWeightOneHorizontalElem_def :
    standardWeightOneHorizontalElem =
      toLin' (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) (Complex.I • 1) (Complex.I • 1) (-1)) := by
  rfl

private lemma standardWeightOneHorizontalElem_inl (u : StandardWeightOne.ComplexSpace (Fin 1)) :
    standardWeightOneHorizontalElem u (.inl 0) = u (.inl 0) + Complex.I * u (.inr 0) := by
  simp [standardWeightOneHorizontalElem, fromBlocks_mulVec, neg_mulVec, one_mulVec, smul_mulVec]

private lemma standardWeightOneHorizontalElem_inr (u : StandardWeightOne.ComplexSpace (Fin 1)) :
    standardWeightOneHorizontalElem u (.inr 0) = Complex.I * u (.inl 0) - u (.inr 0) := by
  simp [standardWeightOneHorizontalElem, fromBlocks_mulVec, neg_mulVec, one_mulVec, smul_mulVec]
  ring

/-- `standardWeightOneHorizontalElem` is nonzero. -/
theorem standardWeightOneHorizontalElem_ne_zero : standardWeightOneHorizontalElem ≠ 0 := fun h0 ↦ by
  have h1 := standardWeightOneHorizontalElem_inl (fun _ ↦ 1)
  rw [h0, LinearMap.zero_apply, Pi.zero_apply] at h1
  have hre := congrArg Complex.re h1; norm_num at hre

/-- `standardWeightOneHorizontalElem` belongs to the horizontal subspace `𝔤^{-1, 1}` of
`StandardWeightOne (Fin 1)`. -/
theorem standardWeightOneHorizontalElem_mem_horizontalSubspace :
    standardWeightOneHorizontalElem ∈
      (StandardWeightOne.polarization (Fin 1)).horizontalSubspace := by
  rw [Polarization.mem_horizontalSubspace_iff]; refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [stdQ_apply, stdQ_apply, standardWeightOneHorizontalElem_inl,
      standardWeightOneHorizontalElem_inr, standardWeightOneHorizontalElem_inl,
      standardWeightOneHorizontalElem_inr]; ring
  · rw [HodgeStructureOn.mem_internalHom_piece_iff]; intro a x hx
    rcases eq_or_ne a 1 with rfl | ha1
    · rw [StandardWeightOne.hodgeStructure_piece_one, Module.End.mem_eigenspace_iff] at hx
      have h0 : (1 : ℤ) + (-1) = 0 := by ring
      rw [h0, StandardWeightOne.hodgeStructure_piece_zero, Module.End.mem_eigenspace_iff]
      have hJx : x (.inr 0) = -Complex.I * x (.inl 0) := by
        have h0' := congrFun hx (.inl 0)
        rw [stdJ_apply_inl, Pi.smul_apply, smul_eq_mul] at h0'; linear_combination -h0'
      ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0]
      · rw [stdJ_apply_inl, Pi.smul_apply, smul_eq_mul, standardWeightOneHorizontalElem_inr,
          standardWeightOneHorizontalElem_inl, hJx]
        linear_combination (-Complex.I) * x (.inl 0) * Complex.I_sq
      · rw [stdJ_apply_inr, Pi.smul_apply, smul_eq_mul, standardWeightOneHorizontalElem_inl,
          standardWeightOneHorizontalElem_inr, hJx]
        linear_combination x (.inl 0) * Complex.I_sq
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [StandardWeightOne.hodgeStructure_piece_zero, Module.End.mem_eigenspace_iff] at hx
        have hJx : x (.inr 0) = Complex.I * x (.inl 0) := by
          have h0' := congrFun hx (.inl 0)
          rw [stdJ_apply_inl, Pi.smul_apply, smul_eq_mul] at h0'; linear_combination -h0'
        have hzero : standardWeightOneHorizontalElem x = 0 := by
          ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0]
          · rw [standardWeightOneHorizontalElem_inl, Pi.zero_apply, hJx]
            linear_combination x (.inl 0) * Complex.I_sq
          · rw [standardWeightOneHorizontalElem_inr, Pi.zero_apply, hJx]; ring
        rw [hzero]; exact Submodule.zero_mem _
      · rw [StandardWeightOne.hodgeStructure_piece_eq_bot (Fin 1) ha0 ha1, Submodule.mem_bot] at hx
        rw [hx, map_zero]; exact Submodule.zero_mem _

/-- One-dimensional `ℂ`-subspace of `End_ℂ(ℂ²)` spanned by `standardWeightOneHorizontalElem`,
giving a nontrivial infinitesimal variation of Hodge structure on `StandardWeightOne (Fin 1)`. -/
noncomputable def standardWeightOneHorizontalSubmodule :
    Submodule ℂ
      (StandardWeightOne.ComplexSpace (Fin 1) →ₗ[ℂ] StandardWeightOne.ComplexSpace (Fin 1)) :=
  Submodule.span ℂ {standardWeightOneHorizontalElem}

/-- Unfolding identity for `standardWeightOneHorizontalSubmodule`. -/
theorem standardWeightOneHorizontalSubmodule_def :
    standardWeightOneHorizontalSubmodule = Submodule.span ℂ {standardWeightOneHorizontalElem} := by
  rfl

/-- The witness subspace `standardWeightOneHorizontalSubmodule` is nontrivial. -/
instance standardWeightOneHorizontalSubmodule_nontrivial :
    Nontrivial standardWeightOneHorizontalSubmodule :=
  ⟨⟨0, Submodule.zero_mem _⟩, ⟨standardWeightOneHorizontalElem, Submodule.subset_span rfl⟩,
    fun h ↦ standardWeightOneHorizontalElem_ne_zero (congrArg Subtype.val h).symm⟩

/-- Positive non-vacuity witness: `standardWeightOneHorizontalSubmodule` is a nontrivial
infinitesimal variation of Hodge structure on `StandardWeightOne (Fin 1)`. -/
theorem isInfinitesimalVHS_standardWeightOneHorizontalSubmodule :
    (StandardWeightOne.polarization (Fin 1)).IsInfinitesimalVHS
      standardWeightOneHorizontalSubmodule := by
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    standardWeightOneHorizontalElem_mem_horizontalSubspace), fun ξ hξ η hη ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hξ
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hη
  refine LinearMap.ext fun x ↦ ?_
  change ((a • standardWeightOneHorizontalElem) ∘ₗ (b • standardWeightOneHorizontalElem) -
    (b • standardWeightOneHorizontalElem) ∘ₗ (a • standardWeightOneHorizontalElem)) x = 0
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
    mul_comm a b, sub_self]

/-- Negative non-vacuity witness: the full endomorphism space `⊤` on `StandardWeightOne (Fin 1)` is
nontrivial and is not an infinitesimal variation of Hodge structure. -/
theorem not_isInfinitesimalVHS_top_standardWeightOne :
    ¬ (StandardWeightOne.polarization (Fin 1)).IsInfinitesimalVHS ⊤ := fun h ↦ by
  have hmem : (LinearMap.id :
      StandardWeightOne.ComplexSpace (Fin 1) →ₗ[ℂ] StandardWeightOne.ComplexSpace (Fin 1)) ∈
      (StandardWeightOne.polarization (Fin 1)).horizontalSubspace :=
    h.1 Submodule.mem_top
  let u : StandardWeightOne.ComplexSpace (Fin 1) := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let v : StandardWeightOne.ComplexSpace (Fin 1) := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hQ : (StandardWeightOne.polarization (Fin 1)).Q u v +
      (StandardWeightOne.polarization (Fin 1)).Q u v = 0 :=
    (Polarization.mem_horizontalSubspace_iff _).mp hmem |>.1 u v
  rw [stdQ_apply] at hQ; simp [u, v] at hQ

/-- Non-vacuity witness inside `infinitesimalIsometries`: the `(0, 0)`-piece `liePiece 0` on
`StandardWeightOne (Fin 1)` is nontrivial and fails `IsInfinitesimalVHS`. -/
theorem exists_nontrivial_submodule_not_isInfinitesimalVHS_standardWeightOne :
    ∃ a : Submodule ℂ
        (StandardWeightOne.ComplexSpace (Fin 1) →ₗ[ℂ] StandardWeightOne.ComplexSpace (Fin 1)),
      Nontrivial a ∧ a ≤ (StandardWeightOne.polarization (Fin 1)).infinitesimalIsometries ∧
        ¬ (StandardWeightOne.polarization (Fin 1)).IsInfinitesimalVHS a := by
  let P₁ := StandardWeightOne.polarization (Fin 1)
  refine ⟨P₁.liePiece 0, ?_, inf_le_left, fun h ↦ ?_⟩
  · exact ⟨⟨0, Submodule.zero_mem _⟩,
      ⟨(StandardWeightOne.hodgeStructure (Fin 1)).weilOperator,
        standardWeightOneWeil_mem_liePiece_zero⟩,
      fun heq ↦ standardWeightOneWeil_ne_zero (congrArg Subtype.val heq).symm⟩
  · have hmem0 : (StandardWeightOne.hodgeStructure (Fin 1)).weilOperator ∈ P₁.liePiece 0 :=
      standardWeightOneWeil_mem_liePiece_zero
    have hle : P₁.liePiece (-1) ≤ ⨆ (r : ℤ) (_ : r ≠ 0), P₁.liePiece r :=
      le_iSup₂_of_le (-1 : ℤ) (by decide : (-1 : ℤ) ≠ 0) le_rfl
    have hdisj := (P₁.iSupIndep_liePiece 0).le_bot ⟨hmem0, hle (h.1 hmem0)⟩
    exact standardWeightOneWeil_ne_zero ((Submodule.mem_bot ℂ).mp hdisj)

end StandardWeightOneWitnesses

end TauCeti.Hodge
